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
    tools/normalize-go.py --selftest # test the brace/quote scanner (CI runs it)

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
   the manifest (`tools/manifest.toml`). These are NOT mechanical and NOT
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

import manifest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MANIFEST = os.path.join(ROOT, "tools", "manifest.toml")

# What is pinned, what is derived from it, each function's Lean prefix and
# parameter names, and the per-function FRAGMENT REWRITES all live in
# tools/manifest.toml. The project's Go version of record is go1.24.7;
# constant_time.go CHANGED after it, so a newer GOROOT will not reproduce the
# pinned file and must not be read instead. See reference/go1.24.7/README.md.

TAB_WIDTH = 4

def read_pinned(pf, root):
    """The text of a pinned file. The pin itself is verified up front by
    `manifest.verify_pins`, before anything else runs."""
    with open(os.path.join(root, pf.path), "rb") as f:
        return f.read().decode("utf-8")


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


# A Go rune literal: one character or one escape between single quotes. Escapes
# are the single-character ones (`\a \b \f \n \r \t \v \\ \'`), octal `\ooo`,
# and `\xhh`, `\uhhhh`, `\Uhhhhhhhh`. The pattern is deliberately STRICT: a `'`
# that does not start one of these is not skipped over, it is refused.
_RUNE_LITERAL = re.compile(
    r"'(?:[^'\\\n]|\\(?:[abfnrtv\\']|[0-7]{3}|x[0-9A-Fa-f]{2}"
    r"|u[0-9A-Fa-f]{4}|U[0-9A-Fa-f]{8}))'"
)


def rune_end(text, j, where):
    """Index just past the rune literal that starts at `text[j] == "'"`.

    LEDGER-580. `extract_body` and `net_depth` used to guard string literals
    and nothing else, so `'{'` or `'}'` in a body moved the brace count and the
    body was sliced at the wrong place -- the one failure in this pipeline that
    returns WRONG BYTES SILENTLY, and one `--check` cannot see, because
    `--check` re-runs this same generator and diffs. (`'"'` was the same bug
    from the other side: it opened a string that never closed.)

    A stray `'` is REFUSED, not skipped. This scanner still does not understand
    comments, so an apostrophe in one (`// don't`) lands here; treating it as
    the start of a rune literal that never ends would swallow braces just as
    silently as the original bug. `check_fragment_safe` refuses comments for
    the same reason, and the fix is the same: a real Go scanner, not a
    laxer rule.
    """
    m = _RUNE_LITERAL.match(text, j)
    if not m:
        sys.exit(
            "normalize-go: %s: a `'` at offset %d does not start a valid Go rune "
            "literal (context %r).\n"
            "  This scanner tracks rune literals but not comments; refusing rather "
            "than guessing where the literal (or the comment) ends."
            % (where, j, text[max(0, j - 12) : j + 12])
        )
    return m.end()


def extract_body(text, name, source="the pinned source"):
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
        sys.exit("normalize-go: no func %s in %s" % (name, source))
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
        elif c == "'":
            # A rune literal (`'{'`, `'}'`, `'"'`, `'\''`) is skipped whole, so
            # a brace or quote inside one neither changes the depth nor opens a
            # string. See rune_end (LEDGER-580).
            j = rune_end(text, j, name)
            continue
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
    """The brace delta of one line, ignoring braces inside string and rune
    literals (the same two guards `extract_body` has; LEDGER-580)."""
    d = 0
    in_str = False
    esc = False
    k = 0
    while k < len(line):
        c = line[k]
        if in_str:
            if esc:
                esc = False
            elif c == "\\":
                esc = True
            elif c == '"':
                in_str = False
        elif c == '"':
            in_str = True
        elif c == "'":
            k = rune_end(line, k, "net_depth")
            continue
        elif c == "{":
            d += 1
        elif c == "}":
            d -= 1
        k += 1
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


def fragment(fn, src):
    """Apply the function's manifest rewrites, one at a time, exactly once each."""
    out = src
    applied = []
    for rw in fn.rewrites:
        if out.count(rw.needle) != 1:
            sys.exit(
                "normalize-go: rewrite %r for %s matched %d times, expected 1"
                % (rw.tag, fn.name, out.count(rw.needle))
            )
        out = out.replace(rw.needle, rw.replacement)
        applied.append(rw.tag)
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
    file     crypto/internal/fips140/%s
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

namespace %s
'''

FOOTER = "end %s\n"


def emit(pf, records):
    if pf.lean_namespace is None:
        sys.exit("normalize-go: %s has an 'out' but no 'lean_namespace'" % pf.path)
    go_file = "%s/%s" % (pf.package, os.path.basename(pf.path))
    out = [HEADER % (go_file, pf.sha256, pf.lean_namespace)]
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
    out.append(FOOTER % pf.lean_namespace)
    return "\n".join(out)


def build(pf, root):
    """The records for every function the manifest lists for `pf`."""
    text = read_pinned(pf, root)
    records = []
    for fn in pf.functions:
        go_src = extract_body(text, fn.name, pf.path)
        # Refuse a body the separator pass cannot handle, BEFORE normalizing
        # it. See check_fragment_safe for the three measured miscompiles.
        check_fragment_safe(fn.name, go_src)
        src = mechanical(go_src)
        frag, applied = fragment(fn, src)
        records.append((fn.name, fn.prefix, fn.params, go_src, src, frag, applied))
    return records


def selftest():
    """Tests for the scanner, on synthetic Go text (no pinned source needed).

    They exist because NOTHING ELSE can catch a scanner bug: `--check`
    re-runs the generator and diffs, so a mis-sliced body reproduces
    identically and `--check` reports PASS. Run by CI before `--check`.
    """
    failures = []

    def expect(label, got, want):
        if got != want:
            failures.append("%s\n    got  %r\n    want %r" % (label, got, want))

    def refuses(label, thunk):
        try:
            thunk()
        except SystemExit:
            return
        failures.append("%s\n    expected a refusal (SystemExit), got a result" % label)

    # LEDGER-580: a body holding a rune literal that contains a brace.
    # Before the fix the `'}'` closed the function early and the slice
    # silently ended at `if c ==`.
    brace_close = "func F(c byte) int {\n\tif c == '}' {\n\t\treturn 1\n\t}\n\treturn 0\n}\n"
    expect("extract_body: rune '}' in a condition",
           extract_body(brace_close, "F"),
           "\n\tif c == '}' {\n\t\treturn 1\n\t}\n\treturn 0\n")
    brace_open = "func F(c byte) int {\n\tx := '{'\n\treturn int(x)\n}\n"
    expect("extract_body: rune '{' on its own line",
           extract_body(brace_open, "F"), "\n\tx := '{'\n\treturn int(x)\n")
    # A quote, an escaped quote, an escaped backslash and a numeric escape.
    odd = ("func F() int {\n\ta := '\"'\n\tb := '\\''\n\tc := '\\\\'\n"
           "\td := '\\x7d'\n\te := '\\u007d'\n\treturn '}' + '{'\n}\n")
    expect("extract_body: '\"', '\\'', '\\\\', '\\x7d', '\\u007d', '}' '{'",
           extract_body(odd, "F"),
           "\n\ta := '\"'\n\tb := '\\''\n\tc := '\\\\'\n"
           "\td := '\\x7d'\n\te := '\\u007d'\n\treturn '}' + '{'\n")
    # String and rune guards must not interfere: a brace in a string, and a
    # quote-looking rune next to a real string.
    mixed = "func F() string {\n\ts := \"}'{\"\n\tr := '\"'\n\treturn s\n}\n"
    expect("extract_body: string and rune literals together",
           extract_body(mixed, "F"), "\n\ts := \"}'{\"\n\tr := '\"'\n\treturn s\n")

    # net_depth is the same guard, per line.
    expect("net_depth: '{' alone", net_depth("x := '{'"), 0)
    expect("net_depth: '}' in an if header", net_depth("if c == '}' {"), 1)
    expect("net_depth: '\"' does not open a string", net_depth("x := '\"' + y {"), 1)
    expect("net_depth: both braces as runes", net_depth("f('{', '}')"), 0)

    # ... and so insert_separators sees one statement per line, not a block.
    expect("insert_separators: runes holding braces",
           insert_separators(["x := '{'", "y := '}'", "return x"]),
           ["x := '{';", "y := '}';", "return x"])

    # A stray apostrophe (as in a comment) is refused, not skipped.
    refuses("extract_body: apostrophe in a comment",
            lambda: extract_body("func F() {\n\t// don't\n\treturn\n}\n", "F"))
    refuses("extract_body: unterminated rune literal",
            lambda: extract_body("func F() {\n\tx := 'ab'\n}\n", "F"))

    selftest_manifest(failures, expect)

    if failures:
        print("normalize-go: selftest FAIL")
        for f in failures:
            print("  " + f)
        return 1
    print("normalize-go: selftest PASS")
    return 0


def selftest_manifest(failures, expect):
    """Manifest loading, pin verification, and a function the file lacks."""
    import tempfile

    import manifest as mf

    def raises(label, thunk, exc, *fragments):
        try:
            thunk()
        except exc as e:
            text = str(e.code) if isinstance(e, SystemExit) else str(e)
            for frag in fragments:
                if frag not in text:
                    failures.append("%s\n    message %r lacks %r" % (label, text, frag))
            return
        failures.append("%s\n    expected %s, got a result" % (label, exc.__name__))

    def write(d, name, content):
        p = os.path.join(d, name)
        with open(p, "w") as f:
            f.write(content)
        return p

    with tempfile.TemporaryDirectory() as d:
        # selftest_manifest_missing_sha
        p = write(d, "nosha.toml", '[[file]]\npath = "a.go"\npackage = "subtle"\n')
        raises("selftest_manifest_missing_sha",
               lambda: mf.load_manifest(p), mf.ManifestError, "sha256", "a.go")

        # selftest_manifest_bad_pin
        write(d, "a.go", "package subtle\n")
        actual = hashlib.sha256(b"package subtle\n").hexdigest()
        wrong = "0" * 64
        p = write(d, "badpin.toml",
                  '[[file]]\npath = "a.go"\nsha256 = "%s"\npackage = "subtle"\n' % wrong)
        raises("selftest_manifest_bad_pin",
               lambda: mf.verify_pins(mf.load_manifest(p), d),
               mf.ManifestError, "a.go", wrong, actual)

        # selftest_manifest_missing_function
        src_sha = hashlib.sha256(open(
            os.path.join(ROOT, "reference", "go1.24.7", "constant_time.go"), "rb"
        ).read()).hexdigest()
        p = write(d, "nofn.toml",
                  '[[file]]\npath = "reference/go1.24.7/constant_time.go"\n'
                  'sha256 = "%s"\npackage = "subtle"\nout = "x.lean"\n'
                  '[[file.function]]\nname = "ConstantTimeNope"\nprefix = "nope"\n'
                  'params = []\n' % src_sha)
        files = mf.load_manifest(p)
        raises("selftest_manifest_missing_function",
               lambda: build(files[0], ROOT), SystemExit,
               "ConstantTimeNope", "reference/go1.24.7/constant_time.go")

    # selftest_manifest_roundtrip
    files = mf.load_manifest(os.path.join(ROOT, "tools", "manifest.toml"))
    expect("selftest_manifest_roundtrip: file count", len(files), 2)
    expect("selftest_manifest_roundtrip: functions",
           [f.name for f in files[0].functions],
           ["ConstantTimeCompare", "ConstantTimeSelect", "ConstantTimeByteEq",
            "ConstantTimeEq", "ConstantTimeCopy", "ConstantTimeLessOrEq"])
    expect("selftest_manifest_roundtrip: compare rewrites",
           len(files[0].functions[0].rewrites), 2)
    expect("selftest_manifest_roundtrip: xor.go is pinned only",
           (files[1].out, files[1].functions), (None, []))


def main():
    ap = argparse.ArgumentParser()
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--emit", action="store_true")
    g.add_argument("--check", action="store_true")
    g.add_argument("--print", action="store_true", dest="show")
    g.add_argument("--selftest", action="store_true",
                   help="test the brace/quote scanner on synthetic Go text")
    args = ap.parse_args()

    if args.selftest:
        return selftest()

    try:
        files = manifest.load_manifest(MANIFEST)
        manifest.verify_pins(files, ROOT)
    except manifest.ManifestError as e:
        sys.exit("normalize-go: %s" % e)
    derived = [pf for pf in files if pf.out is not None]
    built = [(pf, build(pf, ROOT)) for pf in derived]

    if args.show:
        for pf, records in built:
            print("#" * 72)
            print(pf.path)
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

    if args.emit:
        for pf, records in built:
            out = os.path.join(ROOT, pf.out)
            with open(out, "w") as f:
                f.write(emit(pf, records))
            print("normalize-go: wrote %s" % out)
            print("normalize-go: source sha256 %s" % pf.sha256)
        return 0

    status = 0
    for pf, records in built:
        out = os.path.join(ROOT, pf.out)
        want = emit(pf, records)
        try:
            with open(out) as f:
                have = f.read()
        except FileNotFoundError:
            print("normalize-go: FAIL — %s does not exist" % out)
            status = 1
            continue
        if have != want:
            print("normalize-go: FAIL — %s is not what the normalizer emits" % out)
            print("normalize-go: run tools/normalize-go.py --emit")
            import difflib

            for line in list(
                difflib.unified_diff(
                    have.splitlines(True), want.splitlines(True), "on-disk", "generated"
                )
            )[:40]:
                sys.stdout.write(line)
            status = 1
            continue
        print("normalize-go: PASS — %s matches the normalizer" % out)
    return status


if __name__ == "__main__":
    sys.exit(main())
