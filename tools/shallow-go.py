#!/usr/bin/env python3
"""Generate the shallow Lean references for fiat's P-256 field functions from
their normalized Go bodies.

THE REFERENCES ARE GENERATED, NEVER HAND-WRITTEN. They are the right-hand
sides of the symbolic measurements, so a hand-typed copy could hide a
mistranscription behind a proof that succeeds. This script reads the
`<prefix>Src` strings that tools/normalize-go.py writes into
GoFips140Lean/Phase1/NistecFiatSrc.lean (which `normalize-go.py --check`
keeps current against the sha256-pinned fiat files) and translates them
statement by statement, in source order.

    tools/shallow-go.py --emit     # (re)write GoFips140Lean/Phase1/P256Ref.lean
    tools/shallow-go.py --check    # fail if that file is not what --emit writes
    tools/shallow-go.py --print    # print the generated module

Both `--emit` and `--check` also print the result of the shape and
read-before-write checks below, one line per function.

## What is generated

For `p256CmovznzU64` a function `p256CmovznzU64Ref (arg1 arg2 arg3 : UInt64)
: UInt64`. For `p256Add`, `p256Sub` and `p256Selectznz` a function
`p256AddRefWith (cmovznz) (a b)` (and `p256SubRefWith`,
`p256SelectznzRefWith cmovznz c x y`), and `p256AddRef` and so on with
`Go.Arith.cmov` as the conditional move. `p256Mul` is split into Montgomery
rows, see below, and `p256Square` is checked to be the same rows on `(a, a)`.
Each function body is a `let` chain over `Go.Arith.mul64`, `add64` and
`sub64`, one `let` per Go statement:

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

The conditional move is a parameter. Fiat's `p256CmovznzU64` computes a mask
(`p256CmovznzU64Ref`), while the generic arithmetic states its results with
`Go.Arith.cmov`; the two agree for a condition of 0 or 1, which is a lemma,
not a definitional equality. With the parameter, the evaluator's result is
compared with the `...RefWith p256CmovznzU64Ref` form by evaluation alone.

## Montgomery rows

The body of `p256Mul` is

  * a prefix `x := arg1[k]`, one per limb, naming the limbs of `arg1`;
  * row 0, from `bits.Mul64(x0, arg2[3])`, where `x0` is the variable for
    `arg1[0]`; rows 1 to 3 likewise from the next limb variable;
  * the tail, from the first `bits.Sub64`.

Each row leaves exactly five variables live for the next segment, which the
script orders by when the next segment first reads them: four limbs and a top
word, the `lo` and `hi` of an `Acc 4`. `p256MulRow0 a b` is row 0,
`p256MulRow acc ai b` is row 1 with the accumulator and limb as parameters, and
`p256MulTail cmovznz r` is the tail. The script checks that rows 1, 2 and 3 are
the same statement sequence up to renaming: the limb variable, the five
accumulator inputs, the five outputs and every other variable are renamed by
position and the statements compared. It refuses if they differ, and likewise
if a row reads a variable other than its limb, `arg2` and the previous row's
outputs. `p256Square` must have the same prefix, rows and tail as `p256Mul`
after renaming, with `arg1` in the place of `arg2`.

`p256MulRef a b` is the tail applied to the four rows in order.

## Read before write

For each function the script checks that no read of `arg1`, `arg2` or `arg3`
(an element of an input array, or a scalar parameter) comes after the first
store to `out1`, and that a conditional move's arguments do not read the
variable it writes. This is what makes a call with the output aliasing an
input, as in `e.Mul(e, e)`, give the result of the distinct form. It
refuses otherwise.

Expressions: identifiers, hexadecimal and decimal constants, parentheses,
binary `+ * & |` and unary `^`, and the conversions `uint64(e)` and
`p256Uint1(e)`. `p256Uint1` is a named type whose underlying type is
`uint64`, so both conversions are the identity on the value. In Lean, `&` is
`&&&`, `|` is `|||` and unary `^` is `~~~`.

ANY OTHER STATEMENT OR EXPRESSION FORM IS REFUSED, naming the statement. The
script never guesses.
"""

import argparse
import hashlib
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC_MODULE = os.path.join(ROOT, "GoFips140Lean", "Phase1", "NistecFiatSrc.lean")
OUT = os.path.join(ROOT, "GoFips140Lean", "Phase1", "P256Ref.lean")
NAMESPACE = "Go.Phase1.P256Ref"

# The functions translated, with how their parameters map to Lean.
#   ptr_in:  pointer-to-array inputs, read as `name[k]`, renamed in Lean
#   scalars: scalar parameters and their names in Lean
#   out:     the output pointer
#   row_a, row_b: for a Montgomery multiplication, the array whose limbs
#            start the rows and the array every row multiplies it by
CMOV = "p256CmovznzU64"
MUL = "p256Mul"
SQUARE = "p256Square"
ADD = "p256Add"
SUB = "p256Sub"
SELECT = "p256Selectznz"
CHECKED = [CMOV, MUL, SQUARE, ADD, SUB, SELECT]
FUNCS = {
    CMOV: {"ptr_in": {}, "scalars": {"arg1": "arg1", "arg2": "arg2", "arg3": "arg3"},
           "out": "out1"},
    MUL: {"ptr_in": {"arg1": "a", "arg2": "b"}, "scalars": {}, "out": "out1", "limbs": 4,
          "row_a": "arg1", "row_b": "arg2"},
    SQUARE: {"ptr_in": {"arg1": "a"}, "scalars": {}, "out": "out1", "limbs": 4,
             "row_a": "arg1", "row_b": "arg1"},
    ADD: {"ptr_in": {"arg1": "a", "arg2": "b"}, "scalars": {}, "out": "out1", "limbs": 4},
    SUB: {"ptr_in": {"arg1": "a", "arg2": "b"}, "scalars": {}, "out": "out1", "limbs": 4},
    SELECT: {"ptr_in": {"arg2": "x", "arg3": "y"}, "scalars": {"arg1": "c"},
             "out": "out1", "limbs": 4},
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
        return spec["scalars"].get(e[1], e[1])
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


def stmt_reads(st):
    """The identifiers a statement reads, in order."""
    if st[0] == "tuple":
        return [i for a in st[4] for i in expr_ids(a)]
    if st[0] == "cmov":
        return [i for a in st[2] for i in expr_ids(a)]
    if st[0] == "define":
        return expr_ids(st[2])
    if st[0] in ("outidx", "outptr"):
        return [st[-1]]
    return []


def stmt_defs(st):
    if st[0] == "tuple":
        return [t for t in st[1:3] if t != "_"]
    if st[0] in ("cmov", "define"):
        return [st[1]]
    return []


def expr_indexed(e):
    """The input arrays an expression reads, as (name, index)."""
    if e[0] == "idx":
        return [(e[1], e[2])]
    if e[0] in ("id", "lit"):
        return []
    if e[0] in ("conv", "un"):
        return expr_indexed(e[2])
    return expr_indexed(e[2]) + expr_indexed(e[3])


def stmt_exprs(st):
    if st[0] == "tuple":
        return st[4]
    if st[0] == "cmov":
        return st[2]
    if st[0] == "define":
        return [st[2]]
    return []


# ---------------------------------------------------------------------------
# The read-before-write check.

def check_read_before_write(fn):
    """Every read of an input (an element of an input array, or a scalar
    parameter) comes before the first store to the output, so the function
    gives the same result when the output aliases an input. Refuses
    otherwise. The output itself is never read: `lean_expr` refuses it.
    A conditional move writes a local that none of its own arguments read."""
    spec = FUNCS[fn]
    body = parse_body(fn)
    written = None
    for st in body:
        if st[0] in ("outidx", "outptr"):
            if written is None:
                written = st
            continue
        if st[0] == "cmov" and st[1] in [i for a in st[2] for i in expr_ids(a)]:
            refuse(fn, st, "the call reads %s, the variable it writes" % st[1])
        if written is not None:
            ins = [n for e in stmt_exprs(st) for (n, _) in expr_indexed(e)]
            ins += [i for i in stmt_reads(st) if i in spec["scalars"]]
            if ins:
                refuse(fn, st, "reads %s after a store to %s (%r)"
                       % (", ".join(ins), spec["out"], written))
    if written is None:
        refuse(fn, spec["out"], "never written")
    return "%s: reads complete before first write to %s" % (fn, spec["out"])


# ---------------------------------------------------------------------------
# Montgomery rows. `p256Mul` is
#
#   x_i := arg1[j]                 the limb variables, in any order
#   row 0   from `bits.Mul64(x_0, arg2[3])`
#   row 1   from `bits.Mul64(x_1, arg2[3])`   (x_i is the variable for arg1[i])
#   row 2, row 3 likewise
#   tail    from the first `bits.Sub64`
#
# A row reads its limb variable, `arg2`, and the five variables the previous
# row leaves live: four limbs and a top word, in the order the next segment
# first reads them. A row therefore is a function from an `Acc 4` (and, for
# rows 1-3, a limb of arg1) to an `Acc 4`, and the tail a function from an
# `Acc 4`.

def rename_expr(e, mp, bname):
    if e[0] == "id":
        return ("id", mp.get(e[1], e[1]))
    if e[0] == "lit":
        return e
    if e[0] == "idx":
        return ("idx", "B" if e[1] == bname else e[1], e[2])
    if e[0] == "conv":
        # The conversions are the identity on the value (and are dropped in
        # the Lean text), so row 1's `uint64(p256Uint1(x38))`, a carry bit,
        # and row 2's plain `x83` compare equal.
        return rename_expr(e[2], mp, bname)
    if e[0] == "un":
        return (e[0], e[1], rename_expr(e[2], mp, bname))
    return ("bin", e[1], rename_expr(e[2], mp, bname), rename_expr(e[3], mp, bname))


def rename_stmt(st, mp, bname):
    if st[0] == "tuple":
        return ("tuple", mp.get(st[1], st[1]), mp.get(st[2], st[2]), st[3],
                [rename_expr(a, mp, bname) for a in st[4]])
    if st[0] == "cmov":
        return ("cmov", mp.get(st[1], st[1]), [rename_expr(a, mp, bname) for a in st[2]])
    if st[0] == "define":
        return ("define", mp.get(st[1], st[1]), rename_expr(st[2], mp, bname))
    if st[0] == "outidx":
        return ("outidx", st[1], mp.get(st[2], st[2]))
    if st[0] == "outptr":
        return ("outptr", mp.get(st[1], st[1]))
    return st


def canonical(seg, acc_in, ai, acc_out, bname):
    """A segment with `ai`, the accumulator inputs and the other variables it
    defines renamed by position: two segments equal after this are the same
    statement sequence up to renaming."""
    mp = {}
    if ai is not None:
        mp[ai] = "ai"
    for j, v in enumerate(acc_in):
        mp[v] = "c%d" % j
    n = 0
    for st in seg:
        for d in stmt_defs(st):
            if d not in mp:
                mp[d] = "v%d" % n
                n += 1
    return ([rename_stmt(st, mp, bname) for st in seg], [mp[v] for v in acc_out])


def split_rows(fn):
    """Split a Montgomery multiplication body into its limb prefix, four rows
    and tail, with the accumulator variables at each boundary. Refuses if the
    body does not have that shape."""
    spec = FUNCS[fn]
    body = [st for st in parse_body(fn) if st[0] != "var"]
    first_in, other_in = spec["row_a"], spec["row_b"]
    # The limb variables: one `x := arg1[k]` per limb, before any other statement.
    limb, k = {}, 0
    while (k < len(body) and body[k][0] == "define" and body[k][2][0] == "idx"
           and body[k][2][1] == first_in):
        if body[k][2][2] in limb:
            refuse(fn, body[k], "limb %d read twice" % body[k][2][2])
        limb[body[k][2][2]] = body[k][1]
        k += 1
    if sorted(limb) != [0, 1, 2, 3]:
        refuse(fn, fn, "the prefix must read each of the four limbs of %s once" % first_in)
    prefix_order = [st[2][2] for st in body[:k]]
    # Row starts.
    starts, pos = [], k
    for i in range(4):
        j = next((j for j in range(pos, len(body))
                  if body[j][0] == "tuple" and body[j][3] == "Mul64"
                  and body[j][4][0] == ("id", limb[i])), None)
        if j is None:
            refuse(fn, fn, "no row starts at bits.Mul64(%s, ...)" % limb[i])
        starts.append(j)
        pos = j + 1
    if starts[0] != k:
        refuse(fn, body[k], "row 0 must follow the limb prefix directly")
    tail_start = next((j for j in range(starts[3], len(body))
                       if body[j][0] == "tuple" and body[j][3] == "Sub64"), None)
    if tail_start is None:
        refuse(fn, fn, "no bits.Sub64 for the tail")
    segs = [body[starts[i]:starts[i + 1]] for i in range(3)]
    segs.append(body[starts[3]:tail_start])
    tail = body[tail_start:]
    allsegs = segs + [tail]
    # Single assignment, so a name means one value.
    seen = set(st[1] for st in body[:k])
    for seg in allsegs:
        for st in seg:
            for d in stmt_defs(st):
                if d in seen:
                    refuse(fn, st, "%s is assigned twice" % d)
                seen.add(d)
    for seg in segs:
        if any(st[0] in ("cmov", "outidx", "outptr") for st in seg):
            refuse(fn, fn, "a row must not move or store")
    for st in segs[0] + segs[1] + segs[2] + segs[3]:
        for (n, _) in [x for e in stmt_exprs(st) for x in expr_indexed(e)]:
            if n != other_in:
                refuse(fn, st, "a row may read only %s, not %s" % (other_in, n))
    # Live variables at each boundary, in the order the next segment reads them.
    defs = [set(d for st in seg for d in stmt_defs(st)) for seg in allsegs]
    outs = []
    for i in range(4):
        later = [v for seg in allsegs[i + 1:] for st in seg for v in stmt_reads(st)]
        live = defs[i] & set(later)
        nxt = [r for st in allsegs[i + 1] for r in stmt_reads(st)]
        ordered = []
        for r in nxt:
            if r in defs[i] and r not in ordered:
                ordered.append(r)
        if set(ordered) != set(live) or len(ordered) != 5:
            refuse(fn, fn, "row %d must leave exactly 5 variables live for the next "
                   "segment (found %s; later segments read %s)"
                   % (i, ordered, sorted(set(live) - set(ordered))))
        outs.append(ordered)
    # Each row reads nothing but its limb variable, `arg2` and the live-in.
    ins = []
    for i in range(4):
        local = set()
        free = []
        for st in allsegs[i]:
            for r in stmt_reads(st):
                if r not in local and r not in free:
                    free.append(r)
            local.update(stmt_defs(st))
        want = [limb[i]] + (outs[i - 1] if i > 0 else [])
        if set(free) != set(want):
            refuse(fn, fn, "row %d reads %s, expected its limb variable %s%s"
                   % (i, sorted(free), limb[i], " and the previous row's outputs" if i else ""))
        ins.append(outs[i - 1] if i > 0 else [])
    tfree = []
    local = set()
    for st in tail:
        for r in stmt_reads(st):
            if r not in local and r not in tfree:
                tfree.append(r)
        local.update(stmt_defs(st))
    if tfree != outs[3]:
        refuse(fn, fn, "the tail reads %s, expected row 3's outputs %s in that order"
               % (tfree, outs[3]))
    return {"limb": limb, "prefix_order": prefix_order, "rows": segs[:4], "tail": tail,
            "outs": outs, "ins": ins, "bname": other_in}


def shape(fn, rows):
    """Canonical forms of the prefix, rows and tail."""
    b = rows["bname"]
    out = {"prefix": rows["prefix_order"]}
    for i in range(4):
        ai = rows["limb"][i]
        out["row%d" % i] = canonical(rows["rows"][i], rows["ins"][i], ai, rows["outs"][i], b)
    out["tail"] = canonical(rows["tail"], rows["outs"][3], None, [], b)
    return out


def check_rows(fn):
    """Rows 1, 2 and 3 are one statement sequence up to renaming. Returns the
    split and a one-line description for the report."""
    rows = split_rows(fn)
    sh = shape(fn, rows)
    for i in (2, 3):
        if sh["row%d" % i] != sh["row1"]:
            refuse(fn, fn, "row %d is not row 1 up to renaming" % i)
    starts = ", ".join("row %d: %d statements" % (i, len(rows["rows"][i])) for i in range(4))
    return rows, sh, ("%s: rows 1-3 are the same statement sequence up to renaming "
                      "(%s; tail: %d statements)" % (fn, starts, len(rows["tail"])))


def lean_acc_lets(names, src):
    """`let n := src.lo[j]` for the four limbs, then `let n := src.hi`."""
    lines = ["  let %s := %s.lo[%d]" % (names[j], src, j) for j in range(4)]
    lines.append("  let %s := %s.hi" % (names[4], src))
    return lines


def lean_acc_result(names):
    return "  { lo := #v[%s], hi := %s }" % (", ".join(names[:4]), names[4])


def lean_row(fn, rows, i):
    """Row `i` as a `let` chain. Row 0 reads `a[0]` and `b`; later rows read
    the accumulator `acc`, the limb `ai` and `b`."""
    spec = FUNCS[fn]
    lines, outs, res = lean_lines(fn, rows["rows"][i], "cmovznz")
    pre = []
    if i == 0:
        pre.append("  let %s := a[0]" % rows["limb"][0])
    else:
        pre.append("  let %s := ai" % rows["limb"][i])
        pre += lean_acc_lets(rows["ins"][i], "acc")
    return "\n".join(pre + lines + [lean_acc_result(rows["outs"][i])])


def lean_tail(fn, rows):
    spec = FUNCS[fn]
    lines, outs, res = lean_lines(fn, rows["tail"], "cmovznz")
    if sorted(outs) != list(range(spec["limbs"])) or res is not None:
        refuse(fn, spec["out"], "every limb must be written exactly once")
    pre = lean_acc_lets(rows["outs"][3], "r")
    return "\n".join(pre + lines + ["  #v[%s]" % ", ".join(outs[k] for k in range(spec["limbs"]))])


def src_sha(prefix):
    return hashlib.sha256(read_src(prefix).encode("utf-8")).hexdigest()


def render_module():
    mul_rows, mul_shape, _ = check_rows(MUL)
    sq_rows, sq_shape, _ = check_rows(SQUARE)
    if sq_shape != mul_shape:
        refuse(SQUARE, SQUARE, "p256Square is not p256Mul with arg1 in place of arg2 "
               "(the prefix, rows and tail must agree up to renaming)")
    for fn in CHECKED:
        check_read_before_write(fn)
    def chain(b):
        return ("p256MulRow (p256MulRow (p256MulRow (p256MulRow0 a %s) a[1] %s) a[2] %s) a[3] %s"
                % (b, b, b, b))
    shas = "".join("    %-18s sha256 %s\n" % (fn + "Src", src_sha(fn)) for fn in CHECKED)
    return """/-
  AUTO-GENERATED by tools/shallow-go.py -- do not edit by hand.

  The shallow references for fiat's `p256CmovznzU64`, `p256Mul`, `p256Square`,
  `p256Add`, `p256Sub` and `p256Selectznz`
  (crypto/internal/fips140/nistec/fiat/p256_fiat64.go at go1.24.7),
  translated one statement at a time, in source order, from the normalized
  bodies in GoFips140Lean/Phase1/NistecFiatSrc.lean. Regenerate with
  `tools/shallow-go.py --emit`; `--check` fails if this file is not what the
  script writes now.

%s
  Each `bits.Mul64`, `Add64` and `Sub64` is `Go.Arith.mul64`, `add64` and
  `sub64`, the functions the evaluator's declared stand-ins are bound to. A
  `var x uint64` produces no `let`: the script checks that the next statement
  assigns `x`.

  `p256Mul` is split into four Montgomery rows and a tail. Row 0 is the first
  `bits.Mul64` run up to the next limb of `arg1`; row 1 is emitted once as
  `p256MulRow`, after the script has checked that rows 2 and 3 are the same
  statements up to renaming of variables. A row returns the `Acc 4` that
  fiat's live variables form after it: four limbs (the accumulator after the
  low word is dropped) and a top word. `p256Square` is checked to be
  `p256Mul` with `arg1` in place of `arg2`, and is the same rows on `(a, a)`.

  Every function takes the conditional move as a parameter (`...With`); fiat's
  `p256CmovznzU64` computes a mask, while the generic arithmetic states its
  results with `Go.Arith.cmov`, and the two agree for a condition of 0 or 1.
  The functions without `With` use `cmov`.

  The script also checks, for each function, that every read of an input comes
  before the first store to `out1`, so a call with `out1` aliasing an input
  gives the same result as one without.
-/
import GoFips140Lean.Arith.Montgomery

namespace %s

open Go.Arith

/-- fiat's `p256CmovznzU64`: `arg2` when `arg1` is 0 and `arg3` when it is 1,
    by a mask. -/
def p256CmovznzU64Ref (arg1 arg2 arg3 : UInt64) : UInt64 :=
%s

/-- fiat's `p256Mul`, the first row: the first limb of `a` times `b`, reduced.
    The accumulator is zero. -/
def p256MulRow0 (a b : Vector UInt64 4) : Acc 4 :=
%s

/-- fiat's `p256Mul`, one of the rows for limbs 1 to 3 of `a`: the limb `ai`
    times `b` added into `acc`, reduced, with the low word dropped. -/
def p256MulRow (acc : Acc 4) (ai : UInt64) (b : Vector UInt64 4) : Acc 4 :=
%s

/-- fiat's `p256Mul` from the final subtraction on, with the conditional move
    `cmovznz` in place of `p256CmovznzU64`. -/
def p256MulTail (cmovznz : UInt64 → UInt64 → UInt64 → UInt64)
    (r : Acc 4) : Vector UInt64 4 :=
%s

/-- fiat's `p256Mul` on the limbs of its two inputs, with the conditional
    move `cmovznz` in place of `p256CmovznzU64`. -/
def p256MulRefWith (cmovznz : UInt64 → UInt64 → UInt64 → UInt64)
    (a b : Vector UInt64 4) : Vector UInt64 4 :=
  p256MulTail cmovznz (%s)

/-- fiat's `p256Mul`, with the generic `cmov` as the conditional move. -/
def p256MulRef (a b : Vector UInt64 4) : Vector UInt64 4 :=
  p256MulRefWith cmov a b

/-- fiat's `p256Square`, with the conditional move `cmovznz` in place of
    `p256CmovznzU64`. -/
def p256SquareRefWith (cmovznz : UInt64 → UInt64 → UInt64 → UInt64)
    (a : Vector UInt64 4) : Vector UInt64 4 :=
  p256MulTail cmovznz (%s)

/-- fiat's `p256Square`, with the generic `cmov` as the conditional move. -/
def p256SquareRef (a : Vector UInt64 4) : Vector UInt64 4 :=
  p256SquareRefWith cmov a

/-- fiat's `p256Add`, with the conditional move `cmovznz` in place of
    `p256CmovznzU64`. -/
def p256AddRefWith (cmovznz : UInt64 → UInt64 → UInt64 → UInt64)
    (a b : Vector UInt64 4) : Vector UInt64 4 :=
%s

/-- fiat's `p256Add`, with the generic `cmov` as the conditional move. -/
def p256AddRef (a b : Vector UInt64 4) : Vector UInt64 4 :=
  p256AddRefWith cmov a b

/-- fiat's `p256Sub`, with the conditional move `cmovznz` in place of
    `p256CmovznzU64`. -/
def p256SubRefWith (cmovznz : UInt64 → UInt64 → UInt64 → UInt64)
    (a b : Vector UInt64 4) : Vector UInt64 4 :=
%s

/-- fiat's `p256Sub`, with the generic `cmov` as the conditional move. -/
def p256SubRef (a b : Vector UInt64 4) : Vector UInt64 4 :=
  p256SubRefWith cmov a b

/-- fiat's `p256Selectznz`, with the conditional move `cmovznz` in place of
    `p256CmovznzU64`: `x` when `c` is 0 and `y` when it is 1, limb by limb. -/
def p256SelectznzRefWith (cmovznz : UInt64 → UInt64 → UInt64 → UInt64)
    (c : UInt64) (x y : Vector UInt64 4) : Vector UInt64 4 :=
%s

/-- fiat's `p256Selectznz`, with the generic `cmov` as the conditional move. -/
def p256SelectznzRef (c : UInt64) (x y : Vector UInt64 4) : Vector UInt64 4 :=
  p256SelectznzRefWith cmov c x y

end %s
""" % (shas, NAMESPACE, lean_body(CMOV, None),
       lean_row(MUL, mul_rows, 0), lean_row(MUL, mul_rows, 1), lean_tail(MUL, mul_rows),
       chain("b"), chain("a"),
       lean_body(ADD, "cmovznz"), lean_body(SUB, "cmovznz"), lean_body(SELECT, "cmovznz"),
       NAMESPACE)


def report():
    lines = []
    for fn in (MUL, SQUARE):
        lines.append(check_rows(fn)[2])
    for fn in CHECKED:
        lines.append(check_read_before_write(fn))
    return lines


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--emit", action="store_true")
    g.add_argument("--check", action="store_true")
    g.add_argument("--print", action="store_true")
    a = ap.parse_args()
    try:
        text = render_module()
        lines = report()
    except Refused as e:
        sys.exit(str(e))
    log = sys.stderr if a.print else sys.stdout
    for l in lines:
        print("shallow-go: " + l, file=log)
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


if __name__ == "__main__":
    main()
