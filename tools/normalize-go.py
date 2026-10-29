#!/usr/bin/env python3
"""Normalize the pinned Go source into the text the `go` grammar parses, and
generate GoFips140Lean/Fips140/SubtleSrc.lean from it.

THIS IS THE ONLY PLACE THE EMBEDDED TEXT IS PRODUCED. Task 9's ruling is that
the normalization must be checked-in code that is APPLIED, never performed by
hand, so `SubtleSrc.lean` is generated and `--check` fails if the file on disk
is not what this script would write now.

    tools/normalize-go.py --emit     # (re)generate SubtleSrc.lean
    tools/normalize-go.py --check    # fail if SubtleSrc.lean is stale
    tools/normalize-go.py --print    # show the three texts per function

## Three texts per function, and the difference between them

1. `GoSrc` — the function body, BYTE-EXACT from the pinned file: every byte
   between the outermost braces, tabs and surrounding newlines and all.
   Carried into Lean with `\\t` and `\\n` escapes so the Lean `String` really
   is the file's bytes; a raw tab cannot appear in a Lean string literal.

   **This is the audit anchor.** It is the only artefact in the development
   that advertises byte-exactness against the global constraint "Go source
   text embedded in Lean must be byte-identical to the stdlib file", so it has
   to actually be the bytes. An earlier version stripped the padding here and
   the claim was false for all six functions; worse, it removed the very tab
   that the dedent step exists to remove, which made the `GoSrc = Src` guards
   in `Tests/Derived.lean` tautologies. The padding is now removed by
   `trim_padding`, a named step inside `mechanical`, where it is visible.

2. `Src` — `GoSrc` after MECHANICAL NORMALIZATION, which is exactly three
   steps and nothing else:
     (a) tabs expanded to four spaces;
     (b) DEDENT: the common leading indentation of the non-blank lines is
         removed, so the text starts at column 0;
     (c) `;` inserted as a SEPARATOR between consecutive statements at the
         same nesting level — never before a closing `}`, never after the
         final statement of a block.

   Step (c) is NOT Go's automatic semicolon insertion. ASI terminates every
   statement, the last one in a block included, and the grammar rejects
   precisely that (see Tests/GrammarStmt.lean for the three measured
   positions). Both forms are legal Go with the same meaning; that was checked
   with `go build`, `go vet` and `gofmt -d` rather than argued.

   STEP (b) IS A THIRD STEP THE TASK 9 RULING DID NOT NAME, and it is here
   because the parser forces it. ANY leading whitespace at input position 0 is
   refused, in BOTH the statement and the expression category. Measured, with
   everything else held fixed:

     | input                       | result                                |
     |-----------------------------|---------------------------------------|
     | `"a := b;\n    c = d"`      | parses                                |
     | `"    a := b;\n    c = d"`  | `Syntax error in input: some (expected token)` |
     | `" a := b"`                 | same error                            |
     | `"\na := b"`                | same error                            |
     | `" a + b"` (expression)     | same error                            |
     | `"a := b "` (TRAILING)      | parses                                |

   So interior and trailing whitespace are fine and leading whitespace is not.
   Every body in the pinned file except the three one-liners is indented by a
   tab, so without this step five of six functions fail to parse. The step is
   whitespace-only and the grammar is whitespace-insensitive otherwise
   (Tests/GrammarStmt.lean pins that), so it cannot change a tree — but it is
   an ADDITION to the ruling's two steps and is reported as one.

3. `Fragment` — `Src` after the per-function FRAGMENT REWRITES listed in
   `FRAGMENT_REWRITES` below. These are NOT mechanical and NOT
   meaning-preserving-by-construction: each is a deliberate substitution
   forced by a hole in the `GoExpr` fragment, and each is named, justified and
   reported. Only `ConstantTimeCompare` needs any; for the other five
   `Fragment == Src`, which SubtleSrc.lean asserts in Lean.

The sha256 gate is taken against the ORIGINAL pinned file, never against a
normalized form.

## What this normalizer REFUSES, and why

`insert_separators` works on whole LINES. It tracks brace depth with a
string-literal guard but understands neither Go comments nor raw (backquoted)
strings, so `check_fragment_safe` refuses any body containing `//`, `/*` or a
backtick. The three measured miscompiles are in that function's docstring; the
raw-string one is the dangerous case, because it changes a string's VALUE and
the result still parses. `constant_time.go` reaches none of them, but `xor.go`
is a different file and Task 11 processes it, so this is an explicit refusal
now rather than a silent miscompile later.
"""

import argparse
import hashlib
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "reference", "go1.24.7", "constant_time.go")
OUT = os.path.join(ROOT, "GoFips140Lean", "Fips140", "SubtleSrc.lean")

# The pinned source's sha256. The project's Go version of record is go1.24.7;
# constant_time.go CHANGED after it, so a newer GOROOT will not reproduce this
# file and must not be read instead. See reference/go1.24.7/README.md.
PINNED_SHA256 = "2ff54c8bc9a2c9279df784a255a64d32d298c16d714deedd0457726487fa7aed"

TAB_WIDTH = 4

# Go function name -> (Lean prefix, parameter names in order).
FUNCTIONS = [
    ("ConstantTimeCompare", "compare", ["x", "y"]),
    ("ConstantTimeSelect", "select", ["v", "x", "y"]),
    ("ConstantTimeByteEq", "byteEq", ["x", "y"]),
    ("ConstantTimeEq", "eq", ["x", "y"]),
    ("ConstantTimeCopy", "copy", ["v", "x", "y"]),
    ("ConstantTimeLessOrEq", "lessOrEq", ["x", "y"]),
]

# Per-function substitutions applied to `Src` to reach `Fragment`. Each entry
# is (needle, replacement, tag, why). Applied in order; each needle must occur
# EXACTLY ONCE or the script fails, so a source change cannot silently skip a
# rewrite or apply one twice.
FRAGMENT_REWRITES = {
    "ConstantTimeCompare": [
        (
            "return ConstantTimeByteEq(v, 0)",
            "return int((uint32(v^0) - 1) >> 31)",
            "inline-call",
            "GoExpr has no call constructor, so the tail call is replaced by "
            "ConstantTimeByteEq's own body with x := v and y := 0. Task 6's "
            "hand-built compareBody fixture makes the identical substitution.",
        ),
        (
            "return 0\n",
            "return int(0)\n",
            "typed-zero",
            "A bare `0` is an untyped constant and the fragment has no "
            "defaulting (Task 5's leaf-determined-types rule), so `return 0` "
            "parses to `.ret (.lit 0)` and evalStmts refuses it. The typed "
            "spelling is what Task 6's fixture carries.",
        ),
    ],
}


def read_pinned():
    with open(SRC, "rb") as f:
        raw = f.read()
    got = hashlib.sha256(raw).hexdigest()
    if got != PINNED_SHA256:
        sys.exit(
            "normalize-go: sha256 mismatch on %s\n  expected %s\n  got      %s\n"
            "The pinned go1.24.7 source is the version of record; refusing to "
            "re-baseline." % (SRC, PINNED_SHA256, got)
        )
    return raw.decode("utf-8")


def check_fragment_safe(name, body):
    """Refuse a body this normalizer cannot separate correctly.

    `insert_separators` works on whole LINES and tracks brace depth with a
    string-literal guard only. It does NOT understand Go comments or raw
    (backquoted) strings, so for a body containing either it appends `;` in
    the wrong place. Measured on this very function before the guard existed:

        mechanical("\\ta := b // why\\n\\tc = d")
          -> 'a := b // why;\\nc = d'          -- `;` INSIDE a line comment
        mechanical("\\ts := `line1\\n    line2`\\n\\tc = d")
          -> 's := `line1;\\nline2`;\\nc = d'   -- `;` INJECTED INTO a raw string
        mechanical("\\ta := b /* why\\n\\tmore */\\n\\tc = d")
          -> 'a := b /* why;\\nmore */;\\nc = d'

    The comment cases fail loudly at the grammar today (no rule matches `//`).
    THE RAW-STRING CASE DOES NOT: it changes the string's VALUE and the result
    still parses, which is a silent miscompile — the one outcome this project's
    spec forbids.

    `constant_time.go` reaches none of these: it has no comment and no raw
    string inside any function body. But `xor.go` is a different file and
    Task 11 processes it, so this refuses rather than waits to be found. The
    fix, when a body needs one, is to teach `insert_separators` a real Go
    scanner — not to relax this guard.
    """
    for needle, what in (("//", "a line comment"),
                         ("/*", "a block comment"),
                         ("`", "a raw (backquoted) string")):
        if needle in body:
            sys.exit(
                "normalize-go: %s's body contains %s (%r).\n"
                "  insert_separators works on whole lines and does not understand "
                "Go comments or raw strings,\n"
                "  so it would append ';' inside one. The raw-string case changes a "
                "VALUE and still parses,\n"
                "  which is a silent miscompile. Refusing rather than guessing.\n"
                "  To support this body, give insert_separators a real Go scanner."
                % (name, what, needle)
            )


def extract_body(text, name):
    """The body of `func <name>(...)`, BYTE-EXACT, between its outermost braces.

    Returns `text[i+1:j]` where `i` and `j` are the outermost `{` and `}` —
    every byte between them and nothing else. **No stripping of any kind.**

    An earlier version ended with `if "\\n" not in body: body = body.strip()`
    and also dropped one leading and one trailing newline. That made the
    advertised byte-exactness false for all six functions: `ConstantTimeByteEq`
    came back as `'return int(...)'` where the file holds
    `'\\n\\treturn int(...)\\n'`, and `ConstantTimeSelect` lost the spaces in
    `'{ return ... }'`. Worse, it removed the very tab that the dedent step
    exists to remove, which made the `GoSrc = Src` guards in
    `Tests/Derived.lean` tautologies that asserted nothing.

    `GoSrc` is the only artefact in the development that advertises
    byte-exactness against the global constraint, so it has to actually be the
    audit anchor a reviewer would take it for. The padding that used to be
    removed here is removed by `mechanical`'s own explicit steps instead, where
    it is visible and documented.
    """
    m = re.search(r"^func %s\(" % re.escape(name), text, re.M)
    if not m:
        sys.exit("normalize-go: no func %s in the pinned source" % name)
    i = text.index("{", m.start())
    depth = 0
    in_str = False
    esc = False
    j = i
    while j < len(text):
        c = text[j]
        if in_str:
            if esc:
                esc = False
            elif c == "\\":
                esc = True
            elif c == '"':
                in_str = False
        elif c == '"':
            in_str = True
        elif c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
            if depth == 0:
                break
        j += 1
    if depth != 0:
        sys.exit("normalize-go: unbalanced braces in %s" % name)
    # Every byte between the braces, and nothing else. See the docstring for
    # why nothing is stripped here.
    return text[i + 1 : j]


def net_depth(line):
    """The brace delta of one line, ignoring braces inside string literals."""
    d = 0
    in_str = False
    esc = False
    for c in line:
        if in_str:
            if esc:
                esc = False
            elif c == "\\":
                esc = True
            elif c == '"':
                in_str = False
        elif c == '"':
            in_str = True
        elif c == "{":
            d += 1
        elif c == "}":
            d -= 1
    return d


def insert_separators(lines):
    """Insert `;` between consecutive statements at the same nesting level.

    Operates on a list of lines whose braces are balanced overall. A STATEMENT
    UNIT is a maximal run of lines whose brace depth returns to where it
    started: a simple statement is one line, a compound statement runs from its
    header line to the line whose `}` closes it. A `;` is appended to the last
    line of a unit if and only if another unit follows at the same depth.

    Blank lines belong to no unit and are left alone, so the `;` lands at the
    end of the statement itself rather than after an intervening blank. The
    semicolons already inside a `for` header are inside a single line and are
    never touched.

    Recurses into each compound statement's block, so nesting is handled by the
    same rule at every level and nothing special-cases `for` or `if`.
    """
    # Split into units at this level.
    units = []  # each a list of (index, line)
    cur = None
    depth = 0
    for idx, line in enumerate(lines):
        stripped = line.strip()
        if cur is None:
            if stripped == "":
                units.append(("blank", [(idx, line)]))
                continue
            cur = [(idx, line)]
            depth = net_depth(line)
            if depth == 0:
                units.append(("stmt", cur))
                cur = None
            continue
        cur.append((idx, line))
        depth += net_depth(line)
        if depth == 0:
            units.append(("stmt", cur))
            cur = None
    if cur is not None:
        sys.exit("normalize-go: unbalanced braces while splitting statements")

    out = list(lines)
    stmt_positions = [k for k, (kind, _) in enumerate(units) if kind == "stmt"]
    for n, k in enumerate(stmt_positions):
        _, unit = units[k]
        # Recurse into a compound statement's block: everything strictly
        # between the header line and the closing line.
        if len(unit) > 1:
            inner = [ln for _, ln in unit[1:-1]]
            rewritten = insert_separators(inner)
            for (idx, _), new in zip(unit[1:-1], rewritten):
                out[idx] = new
        # Separator, not terminator: nothing after the last statement.
        if n + 1 < len(stmt_positions):
            last_idx = unit[-1][0]
            out[last_idx] = out[last_idx] + ";"
    return out


def dedent(lines):
    """Remove the common leading indentation of the non-blank lines.

    Forced by the parser: any leading whitespace at input position 0 is a
    syntax error, in both the statement and the expression category. See the
    measured table in this module's docstring. Whitespace-only, so it cannot
    change a tree.
    """
    widths = [len(ln) - len(ln.lstrip(" ")) for ln in lines if ln.strip()]
    if not widths:
        return lines
    cut = min(widths)
    return [ln[cut:] if ln.strip() else ln for ln in lines]


def trim_padding(lines):
    """Drop the brace lines' leftovers and any trailing whitespace.

    `extract_body` now returns every byte between the braces, so a block body
    arrives with a leading empty line (the newline after `{`) and a trailing
    empty line (the indentation before `}`), and a one-line body arrives with
    the spaces inside `{ ... }`. This removes exactly that padding:

      * leading and trailing BLANK lines, which belong to the braces and not
        to any statement — interior blank lines are kept, since `dedent` and
        `insert_separators` both rely on them being where the source put them;
      * trailing whitespace on each line, which is what strips the one-line
        body's closing space.

    It used to happen implicitly inside `extract_body`, which made `GoSrc`'s
    advertised byte-exactness false. It is here instead, as a named step, so
    `GoSrc` is the real bytes and the padding removal is visible.
    """
    out = [ln.rstrip() for ln in lines]
    while out and out[0] == "":
        out.pop(0)
    while out and out[-1] == "":
        out.pop()
    return out


def mechanical(body):
    """Steps (a) tab expansion, (b) dedent, (c) separator insertion.

    `trim_padding` runs between (a) and (b): it removes the brace lines'
    leftovers that `extract_body` deliberately no longer strips. It is not a
    fourth normalization step in its own right — it removes the `{` and `}`
    lines' own whitespace, not any statement's — so the documented three
    steps still describe what happens to the statements themselves.
    """
    expanded = [ln.expandtabs(TAB_WIDTH) for ln in body.split("\n")]
    return "\n".join(insert_separators(dedent(trim_padding(expanded))))


def fragment(name, src):
    """Apply the named per-function rewrites, one at a time, exactly once each."""
    out = src
    applied = []
    for needle, repl, tag, _why in FRAGMENT_REWRITES.get(name, []):
        if out.count(needle) != 1:
            sys.exit(
                "normalize-go: rewrite %r for %s matched %d times, expected 1"
                % (tag, name, out.count(needle))
            )
        out = out.replace(needle, repl)
        applied.append(tag)
    return out, applied


def lean_str(s):
    """A Lean string literal whose value is exactly `s`.

    Tabs and newlines go in as escapes: Lean's tokeniser refuses a raw tab
    inside a string literal outright, and a raw newline inside one is what
    Tests/GrammarStmt.lean relies on for readability but is not safe to emit
    mechanically alongside `\\t`.
    """
    out = ['"']
    for c in s:
        if c == "\\":
            out.append("\\\\")
        elif c == '"':
            out.append('\\"')
        elif c == "\t":
            out.append("\\t")
        elif c == "\n":
            out.append("\\n")
        else:
            out.append(c)
    out.append('"')
    return "".join(out)


HEADER = '''/-
  AUTO-GENERATED by tools/normalize-go.py — do not edit by hand.

  The Go source text the derived definitions in Fips140/SubtleDerived.lean are
  built from, and its parse. Regenerate with:

      tools/normalize-go.py --emit

  and check for drift with `tools/normalize-go.py --check`, which CI runs. A
  hand edit here is a defect by construction: the ruling for Task 9 is that the
  normalization is checked-in code that is APPLIED, never done by hand.

  Provenance
    file     crypto/internal/fips140/subtle/constant_time.go
    go       go1.24.7
    sha256   %s

  The sha256 gate is on the ORIGINAL pinned file. It is NOT recomputed over any
  normalized form, so normalizing cannot launder a source change past it.

  ## The three strings per function

  * `<name>GoSrc` — the function body, BYTE-EXACT from the pinned file: every
    byte between the outermost braces, so a block body carries the newline
    after `{` and the indentation before `}`, and the one-line
    `ConstantTimeSelect` carries the spaces inside `{ ... }`. Tabs and
    newlines are carried as `\\t` and `\\n`, since a raw tab cannot appear in a
    Lean string literal.

    **This is the audit anchor** for the global constraint that embedded Go
    text be byte-identical to the stdlib file, so it really is the bytes and
    not a tidied version of them. `GoSrc ≠ Src` for ALL SIX functions, which
    the guards below assert: the mechanical pass acts on every body, because
    every body is either tab-indented or brace-padded.
  * `<name>Src` — after MECHANICAL normalization, which is three steps:
    tabs expanded to four spaces; the common leading indentation removed; and
    `;` inserted as a SEPARATOR between consecutive statements at the same
    nesting level — never before a closing `}`, never after a block's final
    statement. The separator step is not Go's ASI, which terminates every
    statement and which this grammar rejects; see Tests/GrammarStmt.lean. The
    dedent step is forced by the parser, which refuses ANY leading whitespace
    at input position 0; the generator's docstring has the measured table.
  * `<name>Fragment` — after the per-function FRAGMENT REWRITES, which are
    deliberate substitutions forced by holes in the `GoExpr` fragment rather
    than mechanical steps. Only `ConstantTimeCompare` needs any. The `#guard`s
    below assert which functions have `Fragment = Src` and which do not, so
    the deviation set is CHECKED here and not merely described.

  `<name>Ast` is `<name>Fragment` parsed. `fromExternal` needs a string
  LITERAL, so the literal is repeated in the `Ast` definition rather than
  referring to the `Fragment` definition; both come from one variable in the
  generator, and `--check` is what keeps them together.
-/
import GoFips140Lean.Go.Grammar
import GoFips140Lean.Go.Semantics

namespace Go.Fips140.Subtle.Src
'''

FOOTER = "end Go.Fips140.Subtle.Src\n"


def emit(records):
    out = [HEADER % PINNED_SHA256]
    for name, prefix, params, go_src, src, frag, applied in records:
        out.append("")
        out.append("/-! ### `%s` -/" % name)
        out.append("")
        out.append("/-- `%s`'s body, byte-exact from the pinned file. -/" % name)
        out.append("def %sGoSrc : String :=" % prefix)
        out.append("  " + lean_str(go_src))
        out.append("")
        out.append(
            "/-- `%s`'s body after mechanical normalization (tab expansion, `;`"
            % name
        )
        out.append("    separators). -/")
        out.append("def %sSrc : String :=" % prefix)
        out.append("  " + lean_str(src))
        out.append("")
        if applied:
            out.append("/-- `%s`'s body after the fragment rewrites" % name)
            out.append("    %s. See the generator for each one's" % ", ".join("`%s`" % a for a in applied))
            out.append("    justification; they are NOT mechanical. -/")
        else:
            out.append(
                "/-- `%s` needs no fragment rewrite, so this is `%sSrc`." % (name, prefix)
            )
            out.append("    -/")
        out.append("def %sFragment : String :=" % prefix)
        out.append("  " + lean_str(frag))
        out.append("")
        out.append("/-- `%s`'s body, parsed. -/" % name)
        out.append("def %sAst : List Go.GoStmt :=" % prefix)
        out.append("  fromExternal go " + lean_str(frag))
        out.append("")
        if applied:
            out.append(
                "-- `%s` DOES deviate: the rewrites above are real substitutions."
                % name
            )
            out.append("#guard %sFragment ≠ %sSrc" % (prefix, prefix))
        else:
            out.append(
                "-- `%s` is the mechanically normalized text and nothing more."
                % name
            )
            out.append("#guard %sFragment = %sSrc" % (prefix, prefix))
        out.append("")
        out.append(
            "-- The byte-exact text is NOT the normalized text: the mechanical"
        )
        out.append(
            "-- pass acts on every body in the file. This is what makes `%sGoSrc`"
            % prefix
        )
        out.append("-- an audit anchor rather than a restatement of `%sSrc`." % prefix)
        out.append("#guard %sGoSrc ≠ %sSrc" % (prefix, prefix))
        out.append("")
        out.append("/-- The parameter names `runFn` binds, in Go's order. -/")
        out.append(
            "def %sParams : List String := [%s]"
            % (prefix, ", ".join('"%s"' % p for p in params))
        )
    out.append("")
    out.append(FOOTER)
    return "\n".join(out)


def build():
    text = read_pinned()
    records = []
    for name, prefix, params in FUNCTIONS:
        go_src = extract_body(text, name)
        # Refuse a body the separator pass cannot handle, BEFORE normalizing
        # it. See check_fragment_safe for the three measured miscompiles.
        check_fragment_safe(name, go_src)
        src = mechanical(go_src)
        frag, applied = fragment(name, src)
        records.append((name, prefix, params, go_src, src, frag, applied))
    return records


def main():
    ap = argparse.ArgumentParser()
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--emit", action="store_true")
    g.add_argument("--check", action="store_true")
    g.add_argument("--print", action="store_true", dest="show")
    args = ap.parse_args()

    records = build()

    if args.show:
        for name, prefix, _params, go_src, src, frag, applied in records:
            print("=" * 72)
            print("%s  (%s)" % (name, prefix))
            print("-- GoSrc " + "-" * 62)
            print(go_src.replace("\t", "<TAB>"))
            print("-- Src " + "-" * 64)
            print(src)
            print("-- Fragment  rewrites: %s" % (", ".join(applied) or "none"))
            print(frag)
        return 0

    want = emit(records)

    if args.emit:
        with open(OUT, "w") as f:
            f.write(want)
        print("normalize-go: wrote %s" % OUT)
        print("normalize-go: source sha256 %s" % PINNED_SHA256)
        return 0

    try:
        with open(OUT) as f:
            have = f.read()
    except FileNotFoundError:
        print("normalize-go: FAIL — %s does not exist" % OUT)
        return 1
    if have != want:
        print("normalize-go: FAIL — %s is not what the normalizer emits" % OUT)
        print("normalize-go: run tools/normalize-go.py --emit")
        import difflib

        for line in list(
            difflib.unified_diff(
                have.splitlines(True), want.splitlines(True), "on-disk", "generated"
            )
        )[:40]:
            sys.stdout.write(line)
        return 1
    print("normalize-go: PASS — %s matches the normalizer" % OUT)
    return 0


if __name__ == "__main__":
    sys.exit(main())
