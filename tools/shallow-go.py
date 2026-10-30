#!/usr/bin/env python3
"""Generate the shallow Lean reference for fiat's `p256Mul` from its
normalized Go body, and the evaluator tree the same body lowers to.

THE REFERENCE IS GENERATED, NEVER HAND-WRITTEN. It is the right-hand side of
the symbolic `p256Mul` measurement, so a hand-typed copy could hide a
mistranscription behind a proof that succeeds. This script reads the
`<prefix>Src` strings that tools/normalize-go.py writes into
GoFips140Lean/Phase1/NistecFiatSrc.lean (which `normalize-go.py --check`
keeps current against the sha256-pinned fiat files) and translates them
statement by statement, in source order.

    tools/shallow-go.py --emit     # (re)write GoFips140Lean/Phase1/P256MulRef.lean
    tools/shallow-go.py --check    # fail if that file is not what --emit writes,
                                   # or if the scaffolding bodies in
                                   # Tests/MeasureP256Mul.lean are not what
                                   # --lower prints
    tools/shallow-go.py --print    # print the generated module
    tools/shallow-go.py --lower    # print the evaluator trees (`List GoStmt`) of
                                   # the same bodies, as Lean text

## What is generated

For `p256CmovznzU64` a function `p256CmovznzU64Ref (arg1 arg2 arg3 : UInt64)
: UInt64`, and for `p256Mul` a function

    p256MulRefWith (cmovznz : UInt64 → UInt64 → UInt64 → UInt64)
        (a b : Vector UInt64 4) : Vector UInt64 4

with `p256MulRef a b := p256MulRefWith Go.Arith.cmov a b`. Each is a `let`
chain over `Go.Arith.mul64`, `add64` and `sub64`, one `let` per Go statement:

  * `x := arg1[k]`               -> `let x := a[k]`   (`arg2` is `b`)
  * `x := e`                     -> `let x := e'`
  * `h, l = bits.Mul64(p, q)`    -> `let (h, l) := mul64 p' q'`
  * `s, c = bits.Add64(p, q, r)` -> `let (s, c) := add64 p' q' r'`, `Sub64` alike;
                                    `_` stays `_`
  * `p256CmovznzU64(&x, c, p, q)` -> `let x := cmovznz c' p' q'`
  * `out1[k] = x`                -> element `k` of the result, `#v[...]`
  * `*out1 = x`                  -> the result (`p256CmovznzU64`)
  * `var x uint64`               -> nothing. Each such variable is assigned by
                                    the very next tuple statement before it is
                                    read; the script checks this and refuses
                                    otherwise, so the zero value is never
                                    observable.

`p256MulRefWith` takes the conditional move as a parameter. Fiat's
`p256CmovznzU64` computes a mask (`p256CmovznzU64Ref`), while piece 4 states
its results with `Go.Arith.cmov`; the two agree for a condition of 0 or 1,
which is a lemma, not a definitional equality. With the parameter, the
evaluator's result is compared with `p256MulRefWith p256CmovznzU64Ref` by
evaluation alone, and `p256MulRef` follows by that lemma.

To keep that lemma small, `p256MulRefWith` is emitted in two parts, still
one `let` per Go statement in source order: `p256MulHead`, every statement
before the final `Sub64`, returning the variables the rest reads, and
`p256MulTail`, the final `Sub64`, the four moves and the result. The
condition of every move is the borrow of that final `Sub64`, which is 0 or 1
whatever its inputs, so the lemma is about `p256MulTail` alone and never
unfolds the head.

Expressions: identifiers, hexadecimal and decimal constants, parentheses,
binary `+ * & |` and unary `^`, and the conversions `uint64(e)` and
`p256Uint1(e)`. `p256Uint1` is a named type whose underlying type is
`uint64`, so both conversions are the identity on the value. In Lean, `&` is
`&&&`, `|` is `|||` and unary `^` is `~~~`.

ANY OTHER STATEMENT OR EXPRESSION FORM IS REFUSED, naming the statement. The
script never guesses.

## `--lower`

Prints the same two bodies as evaluator trees (`List GoStmt`), statement by
statement: `arg1[k]` is a load through the pointer `arg1`, `out1[k] = x` a
store through `out1`, `bits.F(...)` a `tuple`, a call a `call` with `&x` as
`addr`. `p256Uint1(e)` is lowered as `uint64(e)`, the conversion to its
underlying type, since the evaluator does not model named types yet. The
measurement test pastes this output as scaffolding until the lowering from
the surface tree covers these constructs.
"""

import argparse
import hashlib
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC_MODULE = os.path.join(ROOT, "GoFips140Lean", "Phase1", "NistecFiatSrc.lean")
OUT = os.path.join(ROOT, "GoFips140Lean", "Phase1", "P256MulRef.lean")
# The test file that carries the `--lower` output as scaffolding, between
# these two marker lines; `--check` compares that region too.
SCAFFOLD = os.path.join(ROOT, "Tests", "MeasureP256Mul.lean")
BEGIN = "-- BEGIN output of tools/shallow-go.py --lower"
END = "-- END output of tools/shallow-go.py --lower"
NAMESPACE = "Go.Phase1.NistecFiat.Ref"

# The functions translated, with how their parameters map to Lean.
#   ptr_in:  pointer-to-array inputs, read as `name[k]`, renamed in Lean
#   scalars: scalar parameters, kept by name
#   out:     the output pointer
CMOV = "p256CmovznzU64"
MUL = "p256Mul"
FUNCS = {
    CMOV: {"ptr_in": {}, "scalars": ["arg1", "arg2", "arg3"], "out": "out1"},
    MUL: {"ptr_in": {"arg1": "a", "arg2": "b"}, "scalars": [], "out": "out1", "limbs": 4},
}

# `bits.F` and its Lean stand-in.
BITS = {"Mul64": ("mul64", 2), "Add64": ("add64", 3), "Sub64": ("sub64", 3)}

# Named conversions that are the identity on a uint64 value.
IDENTITY_CONV = {"uint64", "p256Uint1"}


class Refused(Exception):
    pass


def refuse(fn, stmt, why):
    raise Refused("shallow-go: %s: refusing statement %r: %s" % (fn, stmt, why))


# ---------------------------------------------------------------------------
# Reading the normalized bodies.

def lean_string(lit):
    """Decode the body of a Lean string literal (without the quotes)."""
    out, i = [], 0
    esc = {"n": "\n", "t": "\t", "\\": "\\", '"': '"', "r": "\r"}
    while i < len(lit):
        c = lit[i]
        if c == "\\":
            nxt = lit[i + 1]
            if nxt not in esc:
                sys.exit("shallow-go: unsupported escape \\%s in a Src string" % nxt)
            out.append(esc[nxt])
            i += 2
        else:
            out.append(c)
            i += 1
    return "".join(out)


def read_src(prefix):
    """The normalized body `<prefix>Src` from NistecFiatSrc.lean."""
    with open(SRC_MODULE, encoding="utf-8") as f:
        text = f.read()
    m = re.search(r'^def %sSrc : String :=\n  "((?:[^"\\]|\\.)*)"$' % re.escape(prefix),
                  text, re.M)
    if not m:
        sys.exit("shallow-go: no %sSrc in %s" % (prefix, SRC_MODULE))
    return lean_string(m.group(1))


def statements(fn, body):
    stmts = body.split(";\n")
    for s in stmts:
        if "\n" in s or ";" in s:
            refuse(fn, s, "a statement must be one line, separated by ';\\n'")
    return stmts


# ---------------------------------------------------------------------------
# Expressions: a tokenizer and a precedence parser into a small tree.
#   ("id", name) ("lit", n) ("idx", name, k) ("conv", t, e) ("un", "^", e)
#   ("bin", op, l, r)

TOKEN = re.compile(r"\s*(0x[0-9a-fA-F]+|[0-9]+|[A-Za-z_][A-Za-z0-9_]*|[()\[\]+*&|^,])")

# Go precedences: `*` and `&` bind tighter than `+`, `|` and binary `^`.
PREC = {"*": 5, "&": 5, "+": 4, "|": 4}


def tokenize(fn, stmt, s):
    toks, i = [], 0
    while i < len(s):
        if s[i:].strip() == "":
            break
        m = TOKEN.match(s, i)
        if not m:
            refuse(fn, stmt, "unknown token at %r" % s[i:])
        toks.append(m.group(1))
        i = m.end()
    return toks


def parse_expr(fn, stmt, s):
    toks = tokenize(fn, stmt, s)
    pos = [0]

    def peek():
        return toks[pos[0]] if pos[0] < len(toks) else None

    def take(want=None):
        t = peek()
        if t is None or (want is not None and t != want):
            refuse(fn, stmt, "expected %r, found %r" % (want, t))
        pos[0] += 1
        return t

    def primary():
        t = peek()
        if t == "(":
            take("(")
            e = binary(0)
            take(")")
            return e
        if t == "^":
            take("^")
            return ("un", "^", primary())
        if t is not None and re.fullmatch(r"0x[0-9a-fA-F]+|[0-9]+", t):
            take()
            return ("lit", int(t, 0))
        if t is not None and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", t):
            take()
            if peek() == "(":
                if t not in IDENTITY_CONV:
                    refuse(fn, stmt, "unknown call or conversion %s(...)" % t)
                take("(")
                e = binary(0)
                take(")")
                return ("conv", t, e)
            if peek() == "[":
                take("[")
                k = take()
                if not re.fullmatch(r"[0-9]+", k):
                    refuse(fn, stmt, "an index must be a decimal constant")
                take("]")
                return ("idx", t, int(k))
            return ("id", t)
        refuse(fn, stmt, "unexpected %r" % t)

    def binary(minp):
        lhs = primary()
        while peek() in PREC and PREC[peek()] > minp:
            op = take()
            rhs = binary(PREC[op])
            lhs = ("bin", op, lhs, rhs)
        return lhs

    e = binary(0)
    if peek() is not None:
        refuse(fn, stmt, "trailing tokens from %r" % peek())
    return e


def split_args(fn, stmt, s):
    """Split a comma-separated argument list at depth 0."""
    args, depth, cur = [], 0, ""
    for c in s:
        if c in "([":
            depth += 1
        elif c in ")]":
            depth -= 1
        if c == "," and depth == 0:
            args.append(cur.strip())
            cur = ""
        else:
            cur += c
    if cur.strip():
        args.append(cur.strip())
    return args


# ---------------------------------------------------------------------------
# Statements, parsed once into a list of tagged tuples, then rendered twice.

IDENT = r"[A-Za-z_][A-Za-z0-9_]*"


def parse_body(fn):
    spec = FUNCS[fn]
    out = []
    for s in statements(fn, read_src(fn)):
        m = re.fullmatch(r"var (%s) uint64" % IDENT, s)
        if m:
            out.append(("var", m.group(1)))
            continue
        m = re.fullmatch(r"(%s|_), (%s|_) = bits\.(\w+)\((.*)\)" % (IDENT, IDENT), s)
        if m:
            f = m.group(3)
            if f not in BITS:
                refuse(fn, s, "unknown function bits.%s" % f)
            args = [parse_expr(fn, s, a) for a in split_args(fn, s, m.group(4))]
            if len(args) != BITS[f][1]:
                refuse(fn, s, "bits.%s takes %d arguments" % (f, BITS[f][1]))
            out.append(("tuple", m.group(1), m.group(2), f, args))
            continue
        m = re.fullmatch(r"(%s)\(&(%s), (.*)\)" % (IDENT, IDENT), s)
        if m:
            if m.group(1) != CMOV:
                refuse(fn, s, "the only call translated is %s" % CMOV)
            args = [parse_expr(fn, s, a) for a in split_args(fn, s, m.group(3))]
            if len(args) != 3:
                refuse(fn, s, "%s takes an output pointer and 3 arguments" % CMOV)
            out.append(("cmov", m.group(2), args))
            continue
        m = re.fullmatch(r"(%s)\[([0-9]+)\] = (%s)" % (IDENT, IDENT), s)
        if m:
            if m.group(1) != spec["out"]:
                refuse(fn, s, "an element store must be to %s" % spec["out"])
            out.append(("outidx", int(m.group(2)), m.group(3)))
            continue
        m = re.fullmatch(r"\*(%s) = (%s)" % (IDENT, IDENT), s)
        if m:
            if m.group(1) != spec["out"]:
                refuse(fn, s, "a store through a pointer must be to %s" % spec["out"])
            out.append(("outptr", m.group(2)))
            continue
        m = re.fullmatch(r"(%s) := (.*)" % IDENT, s)
        if m:
            out.append(("define", m.group(1), parse_expr(fn, s, m.group(2))))
            continue
        refuse(fn, s, "unknown statement form")
    check_vars(fn, out)
    return out


def check_vars(fn, body):
    """Every `var x uint64` is assigned by the next statement, a tuple that
    names `x` on its left, so its zero value is never read."""
    for k, st in enumerate(body):
        if st[0] != "var":
            continue
        # Skip the run of declarations this one belongs to.
        j = k
        while j < len(body) and body[j][0] == "var":
            j += 1
        nxt = body[j] if j < len(body) else None
        if nxt is None:
            refuse(fn, "var %s uint64" % st[1], "nothing follows the declaration")
        assigned = (nxt[1:3] if nxt[0] == "tuple" else
                    (nxt[1],) if nxt[0] == "cmov" else ())
        if st[1] not in assigned:
            refuse(fn, "var %s uint64" % st[1],
                   "the next statement does not assign it, so its zero value "
                   "could be read")


# ---------------------------------------------------------------------------
# Rendering the shallow Lean reference.

def lean_expr(fn, e, spec):
    tag = e[0]
    if tag == "id":
        if e[1] in spec["ptr_in"] or e[1] == spec["out"]:
            refuse(fn, e[1], "a pointer parameter used as a value")
        return e[1]
    if tag == "lit":
        return "(0x%x : UInt64)" % e[1]
    if tag == "idx":
        if e[1] not in spec["ptr_in"]:
            refuse(fn, e[1], "only an input array is indexed")
        return "%s[%d]" % (spec["ptr_in"][e[1]], e[2])
    if tag == "conv":
        return lean_expr(fn, e[2], spec)
    if tag == "un":
        return "(~~~%s)" % lean_expr(fn, e[2], spec)
    if tag == "bin":
        op = {"+": "+", "*": "*", "&": "&&&", "|": "|||"}[e[1]]
        return "(%s %s %s)" % (lean_expr(fn, e[2], spec), op, lean_expr(fn, e[3], spec))
    raise AssertionError(e)


def expr_ids(e):
    """The identifiers an expression reads, in order."""
    if e[0] == "id":
        return [e[1]]
    if e[0] in ("lit", "idx"):
        return []
    if e[0] in ("conv", "un"):
        return expr_ids(e[2])
    return expr_ids(e[2]) + expr_ids(e[3])


def split_mul(fn):
    """`p256Mul`'s statements split before the final subtraction: the head is
    everything up to the last `bits` call before the first conditional move,
    the tail is that call, the moves and the stores. Returns (head, tail,
    live), where `live` lists the head's variables the tail reads, in the
    order the tail first reads them."""
    body = [st for st in parse_body(fn) if st[0] != "var"]
    first_cmov = next((k for k, st in enumerate(body) if st[0] == "cmov"), None)
    if first_cmov is None:
        refuse(fn, fn, "no conditional move to split at")
    cut = max((k for k in range(first_cmov) if body[k][0] == "tuple"), default=None)
    if cut is None:
        refuse(fn, fn, "no bits call before the first conditional move")
    head, tail = body[:cut], body[cut:]
    defined, live = set(), []
    for st in tail:
        reads = []
        if st[0] == "tuple":
            reads = [i for a in st[4] for i in expr_ids(a)]
        elif st[0] == "cmov":
            reads = [i for a in st[2] for i in expr_ids(a)]
        elif st[0] == "define":
            reads = expr_ids(st[2])
        elif st[0] in ("outidx", "outptr"):
            reads = [st[-1]]
        for i in reads:
            if i not in defined and i not in live:
                live.append(i)
        if st[0] == "tuple":
            defined.update(t for t in st[1:3] if t != "_")
        elif st[0] in ("cmov", "define"):
            defined.add(st[1])
    if any(st[0] in ("cmov", "outidx", "outptr") for st in head):
        refuse(fn, fn, "the head must not move or store")
    return head, tail, live


def lean_lines(fn, stmts, cmov_name):
    """One `let` per statement; returns (lines, element stores, pointer store)."""
    spec = FUNCS[fn]
    lines, outs, result = [], {}, None
    for st in stmts:
        if st[0] == "var":
            continue
        if st[0] == "define":
            lines.append("  let %s := %s" % (st[1], lean_expr(fn, st[2], spec)))
        elif st[0] == "tuple":
            f, n = BITS[st[3]]
            args = " ".join(lean_expr(fn, a, spec) for a in st[4])
            lines.append("  let (%s, %s) := %s %s" % (st[1], st[2], f, args))
        elif st[0] == "cmov":
            args = " ".join(lean_expr(fn, a, spec) for a in st[2])
            lines.append("  let %s := %s %s" % (st[1], cmov_name, args))
        elif st[0] == "outidx":
            if st[1] in outs:
                refuse(fn, "%s[%d]" % (spec["out"], st[1]), "written twice")
            outs[st[1]] = st[2]
        elif st[0] == "outptr":
            if result is not None:
                refuse(fn, "*" + spec["out"], "written twice")
            result = st[1]
    return lines, outs, result


def lean_body(fn, cmov_name):
    """A whole body as one `let` chain ending in its result."""
    spec = FUNCS[fn]
    lines, outs, result = lean_lines(fn, parse_body(fn), cmov_name)
    if "limbs" in spec:
        if sorted(outs) != list(range(spec["limbs"])):
            refuse(fn, spec["out"], "every limb must be written exactly once")
        lines.append("  #v[%s]" % ", ".join(outs[k] for k in range(spec["limbs"])))
    else:
        if result is None or outs:
            refuse(fn, spec["out"], "a scalar result is written once through *%s" % spec["out"])
        lines.append("  %s" % result)
    return "\n".join(lines)


def lean_mul_parts(fn):
    """`p256Mul` as a head (a `let` chain ending in the tuple of its live
    variables) and a tail (a `let` chain from those variables to the result)."""
    spec = FUNCS[fn]
    head, tail, live = split_mul(fn)
    hl, ho, hr = lean_lines(fn, head, "cmovznz")
    hl.append("  (%s)" % ", ".join(live))
    tl, outs, tr = lean_lines(fn, tail, "cmovznz")
    if sorted(outs) != list(range(spec["limbs"])) or tr is not None:
        refuse(fn, spec["out"], "every limb must be written exactly once")
    tl.append("  #v[%s]" % ", ".join(outs[k] for k in range(spec["limbs"])))
    return "\n".join(hl), "\n".join(tl), live


def src_sha(prefix):
    return hashlib.sha256(read_src(prefix).encode("utf-8")).hexdigest()


def render_module():
    return """/-
  AUTO-GENERATED by tools/shallow-go.py -- do not edit by hand.

  The shallow references for fiat's `p256CmovznzU64` and `p256Mul`
  (crypto/internal/fips140/nistec/fiat/p256_fiat64.go at go1.24.7),
  translated one statement at a time, in source order, from the normalized
  bodies `p256CmovznzU64Src` and `p256MulSrc` in
  GoFips140Lean/Phase1/NistecFiatSrc.lean. Regenerate with
  `tools/shallow-go.py --emit`; `--check` fails if this file is not what the
  script writes now.

    p256CmovznzU64Src  sha256 %s
    p256MulSrc         sha256 %s

  Each `bits.Mul64`, `Add64` and `Sub64` is `Go.Arith.mul64`, `add64` and
  `sub64`, the functions the evaluator's declared stand-ins are bound to. A
  `var x uint64` produces no `let`: the script checks that the next statement
  assigns `x`. `p256MulRefWith` takes the conditional move as a parameter,
  and is split into a head and a tail at the final subtraction; see
  tools/shallow-go.py for why.
-/
import GoFips140Lean.Arith.Word

namespace %s

open Go.Arith

/-- fiat's `p256CmovznzU64`: `arg2` when `arg1` is 0 and `arg3` when it is 1,
    by a mask. -/
def p256CmovznzU64Ref (arg1 arg2 arg3 : UInt64) : UInt64 :=
%s

set_option maxRecDepth 10000 in
/-- fiat's `p256Mul`, every statement before the final subtraction, ending
    in the variables the rest reads. -/
def p256MulHead (a b : Vector UInt64 4) : %s :=
%s

/-- fiat's `p256Mul` from the final subtraction on, with the conditional move
    `cmovznz` in place of `p256CmovznzU64`. -/
def p256MulTail (cmovznz : UInt64 → UInt64 → UInt64 → UInt64)
    (%s : UInt64) : Vector UInt64 4 :=
%s

/-- fiat's `p256Mul` on the limbs of its two inputs, with the conditional
    move `cmovznz` in place of `p256CmovznzU64`. -/
def p256MulRefWith (cmovznz : UInt64 → UInt64 → UInt64 → UInt64)
    (a b : Vector UInt64 4) : Vector UInt64 4 :=
  let (%s) := p256MulHead a b
  p256MulTail cmovznz %s

/-- fiat's `p256Mul`, with piece 4's `cmov` as the conditional move. -/
def p256MulRef (a b : Vector UInt64 4) : Vector UInt64 4 :=
  p256MulRefWith cmov a b

end %s
""" % ((src_sha(CMOV), src_sha(MUL), NAMESPACE, lean_body(CMOV, None))
       + mul_args() + (NAMESPACE,))


def mul_args():
    head, tail, live = lean_mul_parts(MUL)
    return (" × ".join(["UInt64"] * len(live)), head, " ".join(live), tail,
            ", ".join(live), " ".join(live))


# ---------------------------------------------------------------------------
# Rendering the evaluator trees.

def go_expr(fn, e, spec):
    tag = e[0]
    if tag == "id":
        return '(.var "%s")' % e[1]
    if tag == "lit":
        return "(.lit 0x%x)" % e[1]
    if tag == "idx":
        return '(.load (.idx (.deref (.var "%s")) (.lit %d)))' % (e[1], e[2])
    if tag == "conv":
        return "(.conv .uint64 %s)" % go_expr(fn, e[2], spec)
    if tag == "un":
        return "(.bnot %s)" % go_expr(fn, e[2], spec)
    if tag == "bin":
        op = {"+": ".add", "*": ".mul", "&": ".and", "|": ".or"}[e[1]]
        return "(.bin %s %s %s)" % (op, go_expr(fn, e[2], spec), go_expr(fn, e[3], spec))
    raise AssertionError(e)


def go_target(t):
    return "none" if t == "_" else 'some (.var "%s")' % t


def go_body(fn):
    spec = FUNCS[fn]
    items = []
    for st in parse_body(fn):
        if st[0] == "var":
            items.append('.varDecl "%s" .uint64' % st[1])
        elif st[0] == "define":
            items.append('.define "%s" %s' % (st[1], go_expr(fn, st[2], spec)))
        elif st[0] == "tuple":
            args = ", ".join(go_expr(fn, a, spec) for a in st[4])
            items.append(".tuple [%s, %s] .%s [%s]"
                         % (go_target(st[1]), go_target(st[2]), BITS[st[3]][0], args))
        elif st[0] == "cmov":
            args = ", ".join(go_expr(fn, a, spec) for a in st[2])
            items.append('.call "%s" [.addr (.var "%s"), %s]' % (CMOV, st[1], args))
        elif st[0] == "outidx":
            items.append('.store (.idx (.deref (.var "%s")) (.lit %d)) (.var "%s")'
                         % (spec["out"], st[1], st[2]))
        elif st[0] == "outptr":
            items.append('.store (.deref (.var "%s")) (.var "%s")' % (spec["out"], st[1]))
    return "  [ " + "\n  , ".join(items) + " ]"


def render_lower():
    return ("/-- `p256CmovznzU64`'s body, lowered by `tools/shallow-go.py --lower`. -/\n"
            "def p256CmovznzU64Body : List GoStmt :=\n%s\n\n"
            "set_option maxRecDepth 100000 in\n"
            "/-- `p256Mul`'s body, lowered by `tools/shallow-go.py --lower`. -/\n"
            "def p256MulBody : List GoStmt :=\n%s\n" % (go_body(CMOV), go_body(MUL)))


def check_scaffold():
    """The lowered bodies in the measurement test are exactly `--lower`'s
    output, between the marker lines."""
    rel = os.path.relpath(SCAFFOLD, ROOT)
    try:
        with open(SCAFFOLD, encoding="utf-8") as f:
            have = f.read()
    except FileNotFoundError:
        sys.exit("shallow-go: %s is missing" % rel)
    if have.count(BEGIN + "\n") != 1 or have.count(END + "\n") != 1:
        sys.exit("shallow-go: %s must hold the markers %r and %r once each"
                 % (rel, BEGIN, END))
    region = have.split(BEGIN + "\n", 1)[1].split(END + "\n", 1)[0]
    try:
        want = render_lower()
    except Refused as e:
        sys.exit(str(e))
    if region != want:
        sys.exit("shallow-go: the scaffolding in %s is not what --lower prints; "
                 "replace the region between the markers with its output" % rel)
    print("shallow-go: the scaffolding in %s matches --lower" % rel)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--emit", action="store_true")
    g.add_argument("--check", action="store_true")
    g.add_argument("--print", action="store_true")
    g.add_argument("--lower", action="store_true")
    a = ap.parse_args()
    try:
        if a.lower:
            sys.stdout.write(render_lower())
            return
        text = render_module()
    except Refused as e:
        sys.exit(str(e))
    if a.print:
        sys.stdout.write(text)
    elif a.emit:
        with open(OUT, "w", encoding="utf-8") as f:
            f.write(text)
        print("shallow-go: wrote %s" % os.path.relpath(OUT, ROOT))
    else:
        try:
            with open(OUT, encoding="utf-8") as f:
                have = f.read()
        except FileNotFoundError:
            sys.exit("shallow-go: %s is missing; run tools/shallow-go.py --emit"
                     % os.path.relpath(OUT, ROOT))
        if have != text:
            sys.exit("shallow-go: %s is stale; run tools/shallow-go.py --emit"
                     % os.path.relpath(OUT, ROOT))
        print("shallow-go: %s is current" % os.path.relpath(OUT, ROOT))
        check_scaffold()


if __name__ == "__main__":
    main()
