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

1. `GoSrc` — the function body, BYTE-EXACT from the pinned file, tabs and all.
   Carried into Lean with `\\t` escapes so the Lean `String` really is the
   file's bytes; a raw tab cannot appear in a Lean string literal.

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


def extract_body(text, name):
    """The body of `func <name>(...)`, byte-exact, between its outermost braces.

    Returns the text strictly inside `{` ... `}` with one leading and one
    trailing newline stripped when present, so a one-line function body comes
    back without padding and a block body comes back without the brace lines.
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
    body = text[i + 1 : j]
    if body.startswith("\n"):
        body = body[1:]
    if body.endswith("\n"):
        body = body[:-1]
    # A one-line body (`{ return ... }`) comes back with surrounding spaces.
    if "\n" not in body:
        body = body.strip()
    return body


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


def mechanical(body):
    """Steps (a) tab expansion, (b) dedent, (c) separator insertion."""
    expanded = [ln.expandtabs(TAB_WIDTH) for ln in body.split("\n")]
    return "\n".join(insert_separators(dedent(expanded)))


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

  * `<name>GoSrc` — the function body, byte-exact from the pinned file, tabs
    included (carried as `\\t`, since a raw tab cannot appear in a Lean string
    literal).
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
