#!/usr/bin/env python3
"""Normalize the pinned Go source into the text the `go` grammar parses, and
generate the per-package Lean modules from it: GoFips140Lean/Fips140/
SubtleSrc.lean for `subtle`, and one GoFips140Lean/Phase1/<Pkg>Src.lean for
each Phase 1 package (the `out` of each manifest file).

THIS IS THE ONLY PLACE THE EMBEDDED TEXT IS PRODUCED. The normalization must
be checked-in code that is APPLIED, never performed by hand, so every
generated module is generated and `--check` fails if a file on disk is not
what this script would write now.

    tools/normalize-go.py --emit     # (re)generate the modules and AstTable
    tools/normalize-go.py --check    # fail if any of them is stale
    tools/normalize-go.py --print    # show the three texts per function
    tools/normalize-go.py --selftest # test the scanner and normalizer (CI runs it)
    tools/normalize-go.py --fragments # JSON: each function's signature,
                                      # Fragment, original body and rewrite
                                      # tags, for `go-oracle asts`
    tools/normalize-go.py --check-scope SET  # the manifest is exactly the set
    tools/normalize-go.py --bodies FILE...   # body ranges, for the bodies oracle

`--emit` and `--check` cover TWO kinds of generated file: the per-package
modules (each manifest file's `out`; files that share an `out` share a
module), and GoFips140Lean/Generated/AstTable.lean, the list of
`(GoName, <namespace>.<prefix>Surface)` entries in manifest order that
`lake exe print-asts` prints. Both are generated from the manifest; neither is
hand-written. Neither changes how a derived definition is produced.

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
         final statement of a block. The positions come from goscan's token
         stream by Go's own automatic-semicolon rule (a `;` after a token that
         can end a statement when the next token starts a line), with the
         `;` that would precede a `}` or end the body then dropped.

   Step (c) is Go's automatic semicolon insertion MINUS its trailing
   semicolons. ASI terminates every statement, the last one in a block
   included, and the grammar rejects precisely that (see Tests/GrammarStmt.lean for the three measured
   positions). Both forms are legal Go with the same meaning; that was checked
   with `go build`, `go vet` and `gofmt -d` rather than argued.

   STEP (b) IS A THIRD STEP THE TWO-STEP RULE DID NOT NAME, and it is here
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
   an ADDITION to the two steps and is reported as one.

3. `Fragment` — `Src` after the per-function FRAGMENT REWRITES listed in
   the manifest (`tools/manifest.toml`). These are NOT mechanical and NOT
   meaning-preserving-by-construction: each is a deliberate substitution
   forced by a hole in the `GoExpr` fragment, and each is named, justified and
   reported. Only `ConstantTimeCompare` needs any; for the other five
   `Fragment == Src`, which SubtleSrc.lean asserts in Lean.

The sha256 gate is taken against the ORIGINAL pinned file, never against a
normalized form.

## What this normalizer REFUSES, and why

Go source is read by `tools/goscan.py`, a tokenizer that understands comments,
interpreted and raw strings and rune literals, and finds functions by token
rather than by regex. Comments are STRIPPED before separators are inserted
(`<name>GoSrc` still carries them: it is byte-exact).

`insert_separators` works on goscan's token stream, but a raw (backquoted)
string can span lines and an inserted `;` would change its VALUE while the
result still parses. So `check_fragment_safe` refuses any body containing one,
naming the byte offset. Interpreted strings are fine (they cannot span
lines). `constant_time.go` has no raw string; `xor.go` is a different file
and processing it is future work, so this is an explicit refusal now rather than a
silent miscompile later.
"""

import argparse
import hashlib
import json
import os
import re
import sys
import dataclasses
from dataclasses import dataclass

import goscan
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

    Comments are stripped before `insert_separators` runs (see `mechanical`)
    and an interpreted string cannot span lines, so neither can mislead it. A RAW (backquoted) string can: it may span lines,
    and appending `;` inside one changes the string's VALUE while the result
    still parses, which is a silent miscompile -- the one outcome this
    project's spec forbids. Measured on the earlier line-based pass:

        mechanical("\\ts := `line1\\n    line2`\\n\\tc = d")
          -> 's := `line1;\\nline2`;\\nc = d'   -- `;` INJECTED INTO a raw string

    So a body containing one is refused, naming the offset. `constant_time.go`
    has none. The fix, when a body needs one, is to teach `insert_separators`
    about raw strings, not to relax this guard.
    """
    try:
        goscan.refuse_literals(body.encode("utf-8"), "normalize-go: %s's body" % name)
    except goscan.GoScanError as e:
        sys.exit(
            "%s\n  a raw string is not supported by the separator pass and could "
            "have a ';' placed inside it. Refusing rather than guessing." % e
        )


def extract_body(text, name, source="the pinned source", recv="-"):
    """The body of `func <name>(...)`, BYTE-EXACT, between its outermost braces.

    `recv` is the receiver's base type name for a method (`P256Point` for
    `func (p *P256Point) Add(...)`) and "-" for a plain function, as goscan
    reports it.

    The function is located by `goscan.find_functions`, which tokenizes the
    file (comments, strings, raw strings and rune literals cannot hide or fake
    a brace or a `func`). Returns every byte between the outermost `{` and `}`
    and nothing else. **No stripping of any kind.**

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
    audit anchor a reader would take it for. The padding that used to be
    removed here is removed by `mechanical`'s own explicit steps instead, where
    it is visible and documented.

    A bug (a brace in a rune literal slicing the body at the wrong place,
    silently) is fixed by the tokenizer, not by a rune special case.
    """
    data = text.encode("utf-8")
    try:
        decls = goscan.find_functions(data)
    except goscan.GoScanError as e:
        sys.exit("normalize-go: %s: %s" % (source, e))
    found = [d for d in decls if d.recv == recv and d.name == name]
    what = name if recv == "-" else "(%s).%s" % (recv, name)
    if len(found) > 1:
        sys.exit(
            "normalize-go: %d top-level funcs named %s in %s (byte offsets %s)"
            % (len(found), what, source, ", ".join(str(d.func_offset) for d in found))
        )
    if not found:
        sys.exit("normalize-go: no func %s in %s" % (what, source))
    d = found[0]
    return data[d.body_start : d.body_end].decode("utf-8")


def net_depth(line):
    """The brace delta of one line, ignoring braces inside comments and
    string, raw-string and rune literals."""
    try:
        return goscan.brace_depth_outside_literals(line.encode("utf-8"))
    except goscan.GoScanError as e:
        sys.exit("normalize-go: net_depth: %s" % e)


def insert_separators(lines):
    """Insert `;` between statements, where Go's own rule puts one.

    The rule is the one the Go spec states and the Go lexer applies: a `;`
    follows a token that can end a statement (an identifier, a literal,
    `break` `continue` `fallthrough` `return`, `++` `--`, or a closing
    `)` `]` `}`; `goscan.ends_stmt_at` decides) when the next token starts a new line, or when the input
    ends. `goscan` carries both facts on each token (`ends_stmt`,
    `nl_before`), so the rule is applied to the token stream and not to
    lines. It is purely lexical: it does not look at brackets or braces. gofmt
    never leaves a statement-ending token at the end of a line inside a call or
    a literal (a broken argument or element list ends in a comma, and a broken
    expression ends in an operator), so a multi-line literal, call or
    expression gets no separator inside it.

    One step follows, because the grammar treats a trailing separator as an
    error (Tests/Rejection.lean pins `for ... { v = q; }` as refused): a `;`
    that would land immediately before a closing `}`, or at the very end of the
    body, is dropped. What remains is a separator BETWEEN statements.

    Takes and returns a list of lines. A `;` is appended directly after the
    token it follows, so it never lands in a comment (comments are already
    stripped) or inside a string (a raw string is refused upstream, and an
    interpreted one is a single token).
    """
    text = "\n".join(lines)
    try:
        toks = goscan.tokens(text.encode("utf-8"))
    except goscan.GoScanError as e:
        sys.exit("normalize-go: insert_separators: %s" % e)
    data = text.encode("utf-8")
    cuts = []  # byte offsets after which a `;` goes
    for k, t in enumerate(toks):
        if not goscan.ends_stmt_at(toks, k):
            continue
        if k + 1 < len(toks):
            nxt = toks[k + 1]
            if nxt.nl_before and nxt.text != b"}":
                cuts.append(t.end)
        # k is the last token: the rule would add `;` at end of input, and
        # that trailing separator is dropped.
    out = bytearray()
    prev = 0
    for c in cuts:
        out += data[prev:c] + b";"
        prev = c
    out += data[prev:]
    return out.decode("utf-8").split("\n")


def space_slash_minus(text):
    """Insert one space between a `/` token and a `-` token that touch.

    Lean's whitespace reader opens a block comment at a slash followed by a
    minus sign, wherever the pair occurs, so `a/-b` (gofmt writes it: `x*y/-z`)
    would lose everything up to the next minus-slash. The grammar's lexical
    pre-scan refuses the pair loudly (DSLean change 8 in NOTES.md); this step
    keeps real bodies parseable by writing `a/ -b`, which is the same Go: the
    two tokens are already separate in Go's lexer, so the space changes no
    token and no tree. It works on goscan's tokens, so a `/-` inside a string
    or rune literal (one token) is left alone, and comments are already
    stripped. Like `dedent`, it is whitespace-only, so it is part of the
    mechanical pass and not a fragment rewrite.
    """
    data = text.encode("utf-8")
    try:
        toks = goscan.tokens(data)
    except goscan.GoScanError as e:
        sys.exit("normalize-go: space_slash_minus: %s" % e)
    cuts = [nxt.start for t, nxt in zip(toks, toks[1:])
            if t.kind == "punct" and t.text == b"/" and nxt.kind == "punct"
            and nxt.text == b"-" and t.end == nxt.start]
    out = bytearray()
    prev = 0
    for c in cuts:
        out += data[prev:c] + b" "
        prev = c
    out += data[prev:]
    return out.decode("utf-8")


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

    Comments are removed first (`goscan.strip_comments`), so no `;` can land
    inside one and a comment never counts as a statement. Like `trim_padding`
    this is housekeeping around the three steps, not a fourth one: a comment is
    not part of the program's meaning.

    `trim_padding` runs between (a) and (b): it removes the brace lines'
    leftovers that `extract_body` deliberately no longer strips. It is not a
    fourth normalization step in its own right — it removes the `{` and `}`
    lines' own whitespace, not any statement's — so the documented three
    steps still describe what happens to the statements themselves.

    `space_slash_minus` runs last, as part of step (c)'s whitespace handling:
    it writes `a/-b` as `a/ -b`, a single space that changes no Go token, so
    that Lean does not read a block comment there. None of the six pinned
    bodies contains the pair, so their `Src` strings are unchanged.
    """
    try:
        body = goscan.strip_comments(body.encode("utf-8")).decode("utf-8")
    except goscan.GoScanError as e:
        sys.exit("normalize-go: mechanical: %s" % e)
    expanded = [ln.expandtabs(TAB_WIDTH) for ln in body.split("\n")]
    return space_slash_minus("\n".join(insert_separators(dedent(trim_padding(expanded)))))


def fragment(fn, src, path):
    """Apply the function's manifest rewrites, one at a time, exactly once each.

    `path` is the pinned file, so a failure names file, function and tag."""
    out = src
    applied = []
    for rw in fn.rewrites:
        if out.count(rw.needle) != 1:
            sys.exit(
                "normalize-go: %s: rewrite %r for %s matched %d times, expected 1"
                % (path, rw.tag, fn.name, out.count(rw.needle))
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
  hand edit here is a defect by construction: the rule is that the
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
    than mechanical steps. No function of this file needs one now, which
    the `#guard`s below assert (`Fragment = Src` for each), so the deviation
    set is CHECKED here and not merely described.

  ## The two trees per function

  * `<name>Surface` is `<name>Fragment` parsed into the Go-shaped surface tree
    (`Go/Surface.lean`). `fromExternal` needs a string LITERAL, so the literal
    is repeated in the `Surface` definition rather than referring to the
    `Fragment` definition; both come from one variable in the generator, and
    `--check` is what keeps them together.
  * `<name>Ast` is `<name>Surface` translated by `Go.lower` onto the evaluated
    forms (`Go/Syntax.lean`). The `by decide` is the translation's check, and
    a `#guard (Go.lower …).isOk` before it runs the same claim first: a
    refused translation fails at that guard, at once, and not as a long
    kernel evaluation. Every form the kernel decides (`Go.typeTabled`,
    `Go.sigTabled`, `Go.extTabled`, `Go.pkgOfd`, `Go.loweredFn`,
    `Go.loweredProgFn`) has such a guard before it. `Go.lower` translates no
    call, so a function whose body makes one (`ConstantTimeCompare`, which calls `ConstantTimeByteEq`)
    has no `<name>Ast`; it is translated whole, with its signature
    `<name>Sig`, by `Go.lowerProgFn`, in the section "Linked functions" at
    the end, as are the functions it calls.
-/
import GoFips140Lean.Go.Grammar
import GoFips140Lean.Go.Lower
import GoFips140Lean.Go.Semantics

namespace %s
'''

FOOTER = "end %s\n"


@dataclass(frozen=True)
class Record:
    """One manifest function, read and normalized: the three texts, the
    rewrites applied, whether its `<prefix>Ast` is emitted, and (when it is
    not) the construct `lower` refuses, from tools/refusals.tsv."""
    pf: manifest.PinnedFile
    fn: manifest.Function
    go_src: str
    src: str
    frag: str
    applied: list
    translate: bool
    refusal: str | None
    detail: str | None = None
    sig_src: str | None = None  # the normalized head, for a DECL_PACKAGES function
    whole: bool = False  # translated with its signature into `<prefix>Fn` (`is_whole`)
    link: bool = False  # its `<prefix>Fn` is in the link section (`is_link`)
    sig_applied: tuple = ()  # the rewrites that changed the head (`heads` in REWRITE_FILES)
    renamed: tuple = ()  # (old name, calls renamed in the fragment) per rename of the package

    @property
    def table_name(self):
        """The name in the AST table and in `--fragments`: `<package>.<key>`,
        e.g. `nistec.P256Point.Add`, unique across the manifest."""
        return "%s.%s" % (self.pf.package, self.fn.key)


def emit(pf, records):
    """The Phase 0 form of a generated module: one pinned file, every function
    translated (`<prefix>Ast`), with the fragment guards. `constant_time.go`'s
    SubtleSrc.lean is in this form."""
    # manifest.load_manifest guarantees a derived file has lean_module and
    # lean_namespace; nothing is checked late here.
    go_file = "%s/%s" % (pf.package, os.path.basename(pf.path))
    out = [HEADER % (go_file, pf.sha256, pf.lean_namespace)]
    for r in records:
        name, prefix, params = r.fn.name, r.fn.prefix, r.fn.params
        go_src, src, frag, applied = r.go_src, r.src, r.frag, r.applied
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
        out.append("/-- `%s`'s body, parsed into the surface tree. -/" % name)
        out.append("def %sSurface : List Go.Surface.SStmt :=" % prefix)
        out.append("  fromExternal go " + lean_str(frag))
        out.append("")
        if r.translate:
            out.extend(guard_ok("Go.lower %sSurface" % prefix))
            out.append("/-- `%s`'s body, translated onto the evaluated forms. -/" % name)
            out.append("def %sAst : List Go.GoStmt :=" % prefix)
            out.append("  Go.lowered %sSurface (by decide)" % prefix)
            out.append("")
        else:
            out.append("-- `%s` is translated only whole, with its signature, by" % name)
            out.append("-- `Go.lowerProgFn` into `%sFn` (the section at the end): `Go.lower`," % prefix)
            out.append("-- which translates no call, has no `<prefix>Ast` for it.")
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
        if r.link:
            out.append("")
            out.append("/-- `%s`'s head, from `func` to the body's `{`, after the mechanical" % name)
            out.append("    normalization of a declaration (`decl_text` in tools/normalize-go.py). -/")
            out.append("def %sSigSrc : String :=" % prefix)
            out.append("  " + lean_str(r.sig_src))
            out.append("")
            out.append("/-- `%s`'s signature, parsed by the `go_sig` grammar. -/" % name)
            out.append("def %sSig : Go.Surface.SSig :=" % prefix)
            out.append("  fromExternal go_sig " + lean_str(r.sig_src))
    out.extend(emit_link_fns([(pf, records)]))
    out.append("")
    out.append(FOOTER % pf.lean_namespace)
    return "\n".join(out)


PHASE1_HEADER = '''/-
  AUTO-GENERATED by tools/normalize-go.py — do not edit by hand.

  Package crypto/internal/fips140%s at go1.24.7: the bodies of its Phase 1
  functions (tools/phase1-set.tsv) and their parse into the Go-shaped surface
  tree. Regenerate with `tools/normalize-go.py --emit`; `--check` fails if
  this file is not what the normalizer writes now.

  Provenance: each file is pinned by the sha256 of its ORIGINAL bytes, which
  tools/manifest.py verifies before anything is read.

%s

  Per function, in manifest order:

  * `<prefix>GoSrc` — the body, byte-exact from the pinned file (tabs and
    newlines as `\\t` and `\\n` escapes).
  * `<prefix>Src` — after the mechanical normalization documented in
    tools/normalize-go.py: tabs expanded, comments removed, common
    indentation removed, `;` between statements, and a slash that touches
    a following minus sign spaced apart from it.
    No function in this module has a fragment rewrite, so this is also the
    text that is parsed.
  * `<prefix>Surface` — `<prefix>Src` parsed by the `go` grammar. A body the
    grammar refuses fails to elaborate here, at the definition that names it.
    Each is declared under `set_option maxRecDepth`, for the code generator
    (see `SURFACE_MAX_REC_DEPTH` in tools/normalize-go.py), as is each
    `<prefix>Ast`, for `decide`; an empty body is
    the empty list, since there is no statement to parse.
  * `<prefix>Ast` — only for a function the manifest lists under `translate`:
    `<prefix>Surface` translated by `Go.lower`, checked by `by decide`.
  * `<prefix>Fn` — only for a WHOLE function (`is_whole` in
    tools/normalize-go.py): `<prefix>Sig` and `<prefix>Surface` translated
    together by `Go.lowerFn` into a `Go.GoFunc`, against the package's type
    table. These are at the end of the module; see the section there.

  **A Phase 1 `<prefix>Ast` is a translation of the SYNTAX only.** `lower`
  ignores types and scope: a pointer parameter written through (`*out1 = x`,
  `out1[0] = x` on a `*[N]T`) is read as a local value, a package-level name
  (`sbox0`, a size constant) as an unbound variable, and a receiver as an
  ordinary name. Pointers, package-level names, receivers and types are not
  modelled until the gate semantics. No theorem may rely on these definitions, and none
  does; the six `constant_time.go` translations, which their equality
  theorems pin, are a separate module.

  For every other function, neither translated nor whole, `Go.lower`
  refuses the surface tree today. The
  construct it refuses at and `lower`'s reason are recorded in
  tools/refusals.tsv; the construct is repeated in the table below, both
  are given next to each function, and both are checked by a `#guard`, so a
  change in what `lower` does fails the build here. The table says
  `translated` for a function with a `<prefix>Ast` and `lowerFn` for a whole
  function.

%s
-/
import GoFips140Lean.Go.Grammar
import GoFips140Lean.Go.Lower

namespace %s
'''


# Lean's code generator inlines the builders of a parsed body recursively, about
# once per statement of its left-nested sequencing chain, and the longest fiat
# bodies (`p521Mul` and `p521Square`, 1,509 statements each) exceed Lean's
# default `maxRecDepth` of 512 there ("maximum recursion depth reached in the
# code generator", measured). Every Phase 1 `<prefix>Surface` is therefore
# declared under this limit, and so is every Phase 1 `<prefix>Ast`, whose
# `by decide` unfolds `lower` over the body and exceeds the default on the
# fiat `ToBytes`/`FromBytes` bodies (measured). It does not touch DSLean's own elaboration cap
# (1000, in `elabExternal`), which `Tests/GrammarScale.lean` pins.
SURFACE_MAX_REC_DEPTH = 100000


def guard_ok(call):
    """The `#guard` that goes before every form the kernel decides
    (`Go.lowered`, `Go.typeTabled`, `Go.sigTabled`, `Go.extTabled`,
    `Go.pkgOfd`, `Go.loweredFn`, `Go.loweredProgFn`): the same claim, `call`
    succeeds, run by the compiler instead. A refusal then fails at the guard,
    at once, and not as a long kernel evaluation. `call` may span lines."""
    return ["set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH,
            "#guard (%s).isOk" % call]


def emit_phase1(group):
    """A Phase 1 module: every pinned file of one Go package that shares an
    `out`, in manifest order. `group` is a list of (pf, records)."""
    pf0 = group[0][0]
    pkg = "" if pf0.package == "fips140" else "/" + pf0.package
    prov = "\n".join("    %s\n      sha256 %s" % (pf.path, pf.sha256) for pf, _ in group)
    rows = []
    prog = is_prog_package(group)
    for _pf, records in group:
        for r in records:
            rows.append((r.fn.key, r.fn.prefix,
                         ("lowerProgFn" if prog or r.link else "lowerFn") if r.whole
                         else "translated" if r.translate else r.refusal))
    w1 = max(len("function"), max(len(k) for k, _, _ in rows))
    w2 = max(len("prefix"), max(len(p) for _, p, _ in rows))
    w3 = max(len("lower"), max(len(c) for _, _, c in rows))
    table = ["  | %s | %s | %s |" % ("function".ljust(w1), "prefix".ljust(w2), "lower".ljust(w3)),
             "  |%s|%s|%s|" % ("-" * (w1 + 2), "-" * (w2 + 2), "-" * (w3 + 2))]
    for k, p, c in rows:
        table.append("  | %s | %s | %s |" % (k.ljust(w1), p.ljust(w2), c.ljust(w3)))
    out = [PHASE1_HEADER % (pkg, prov, "\n".join(table), pf0.lean_namespace)]
    extra = link_import_modules(group) + link_with_modules(group)
    if extra:
        out[0] = out[0].replace("import GoFips140Lean.Go.Lower\n", "import GoFips140Lean.Go.Lower\n"
                                + "".join("import %s\n" % m for m in extra))
    if prog:
        # A program package's whole functions are translated by
        # `Go.lowerProgFn`; say so where the header names the translation.
        for old, new in (
                ("together by `Go.lowerFn` into a `Go.GoFunc`, against the package's type\n"
                 "    table. These are at the end of the module; see the section there.",
                 "together by `Go.lowerProgFn` into a `Go.GoFunc`, against the package's\n"
                 "    type table and declarations. These are at the end of the module; see\n"
                 "    the section there."),
                ("`translated` for a function with a `<prefix>Ast` and `lowerFn` for a whole\n"
                 "  function.",
                 "`translated` for a function with a `<prefix>Ast` and `lowerProgFn` for a\n"
                 "  whole function.")):
            if old not in out[0]:
                sys.exit("normalize-go: the Phase 1 header no longer reads as expected")
            out[0] = out[0].replace(old, new)
    if pf0.std:
        # A standard-library package outside fips140: name it by its import
        # path, and say where its function list comes from.
        fips = ("Package crypto/internal/fips140%s at go1.24.7: the bodies of its Phase 1\n"
                "  functions (tools/phase1-set.tsv) and" % pkg)
        if fips not in out[0]:
            sys.exit("normalize-go: the Phase 1 header no longer opens as expected")
        out[0] = out[0].replace(fips, "Package %s at go1.24.7, outside fips140: the bodies of the\n"
                                "  functions the manifest lists for it and" % pf0.package)
    if any("%s\t%s\t%s" % (pf.set_path, r.fn.receiver, r.fn.name)
           in SCOPE_AES_PATH | SCOPE_AES_REFUSED for pf, records in group for r in records):
        # The AES package also holds functions outside the Phase 1 set: the
        # block cipher path and the methods recorded only as refused.
        old = ("  functions (tools/phase1-set.tsv) and their parse into the Go-shaped surface\n"
               "  tree. Regenerate with `tools/normalize-go.py --emit`; `--check` fails if\n"
               "  this file is not what the normalizer writes now.")
        if old not in out[0]:
            sys.exit("normalize-go: the Phase 1 header no longer opens as expected")
        out[0] = out[0].replace(old, (
            "  functions (tools/phase1-set.tsv), of the functions of the AES block cipher\n"
            "  path outside that set and of the methods recorded only as refused\n"
            "  (`SCOPE_AES_PATH` and `SCOPE_AES_REFUSED` in tools/normalize-go.py), and\n"
            "  their parse into the Go-shaped surface tree. Regenerate with\n"
            "  `tools/normalize-go.py --emit`; `--check` fails if this file is not what\n"
            "  the normalizer writes now."))
    if any("%s\t%s\t%s" % (pf.set_path, r.fn.receiver, r.fn.name)
           in SCOPE_GCM_PATH | SCOPE_GCM_REFUSED for pf, records in group for r in records):
        # The gcm package also holds functions outside the Phase 1 set: the
        # GCM core and the functions recorded only as refused.
        old = ("  functions (tools/phase1-set.tsv) and their parse into the Go-shaped surface\n"
               "  tree. Regenerate with `tools/normalize-go.py --emit`; `--check` fails if\n"
               "  this file is not what the normalizer writes now.")
        if old not in out[0]:
            sys.exit("normalize-go: the Phase 1 header no longer opens as expected")
        out[0] = out[0].replace(old, (
            "  functions (tools/phase1-set.tsv), of the functions of the GCM core\n"
            "  outside that set and of the functions recorded only as refused\n"
            "  (`SCOPE_GCM_PATH` and `SCOPE_GCM_REFUSED` in tools/normalize-go.py), and\n"
            "  their parse into the Go-shaped surface tree. Regenerate with\n"
            "  `tools/normalize-go.py --emit`; `--check` fails if this file is not what\n"
            "  the normalizer writes now."))
    if any(pf.path in SIG_FILES for pf, _records in group):
        old = "\n\n  **A Phase 1 `<prefix>Ast` is a translation"
        if old not in out[0]:
            sys.exit("normalize-go: the Phase 1 header no longer reads as expected")
        out[0] = out[0].replace(old, (
            "\n  * `<prefix>SigSrc` and `<prefix>Sig` — also for every function of a file\n"
            "    in `SIG_FILES` (tools/normalize-go.py), whole or not: the head after\n"
            "    the mechanical normalization of a declaration, and its parse by the\n"
            "    `go_sig` grammar, ahead of the function's translation." + old))
    tags = {a for _pf, records in group for r in records for a in r.applied}
    if tags:
        old = ("    No function in this module has a fragment rewrite, so this is also the\n"
               "    text that is parsed.")
        if old not in out[0]:
            sys.exit("normalize-go: the Phase 1 header no longer reads as expected")
        if tags == {CONST_LEN_TAG}:
            new = ("    This is also the text that is parsed, except where `<prefix>Fragment`\n"
                   "    is given: there the one rewrite `%s` (`CONST_LEN_TAG` in\n"
                   "    tools/normalize-go.py) has written a package constant used as an\n"
                   "    array length as its literal value, and `<prefix>Fragment` is parsed."
                   % CONST_LEN_TAG)
        else:
            new = ("    This is also the text that is parsed, except where `<prefix>Fragment`\n"
                   "    is given: there the rewrites named beside it (`REWRITE_FILES` and\n"
                   "    `REWRITE_DOCS` in tools/normalize-go.py) have been applied, and\n"
                   "    `<prefix>Fragment` is parsed.")
        out[0] = out[0].replace(old, new)
    for pf, records in group:
        for r in records:
            key, prefix = r.fn.key, r.fn.prefix
            point = (VAR_SPLIT_TAG, FIELD_QUAL_TAG, DEFINE_SPLIT_TAG, VAR_DEFINE_TAG) \
                if pf.path in REWRITE_FILES else ()
            if (pf.path, r.fn.name) in B_VAR_FUNCS and r.fn.receiver == "-":
                point = point + (B_VAR_TAG,)
            if pf.path in FILE_RENAMES:
                point = point + (RENAME_TAG,)
            if any(a not in point
                   and not (a == CONST_LEN_TAG and (r.link or pf.path in CONST_LEN_FILES))
                   for a in r.applied):
                sys.exit("normalize-go: %s: %s: a Phase 1 module has no fragment rewrites but %s "
                         "in a link function or a function of CONST_LEN_FILES, those of "
                         "REWRITE_FILES, and %s in the functions of B_VAR_FUNCS"
                         % (pf.path, key, CONST_LEN_TAG, B_VAR_TAG))
            out.append("")
            out.append("/-! ### `%s` (%s) -/" % (key, os.path.basename(pf.path)))
            out.append("")
            out.append("/-- `%s`'s body, byte-exact from the pinned file. -/" % key)
            out.append("def %sGoSrc : String :=" % prefix)
            out.append("  " + lean_str(r.go_src))
            out.append("")
            out.append("/-- `%s`'s body after mechanical normalization. -/" % key)
            out.append("def %sSrc : String :=" % prefix)
            out.append("  " + lean_str(r.src))
            out.append("")
            if r.applied and r.frag != r.src and r.applied == [CONST_LEN_TAG]:
                out.append("/-- `%s`'s body after the rewrite `%s`: each package constant used as"
                           % (key, CONST_LEN_TAG))
                out.append("    an array length written as its value. -/")
            elif r.applied and r.frag != r.src:
                out.append("/-- `%s`'s body after the rewrite%s %s:"
                           % (key, "" if len(r.applied) == 1 else "s",
                              ", ".join("`%s`" % a for a in r.applied)))
                out.append("    %s. -/" % "; ".join(rewrite_doc(a, pf.path, r) for a in r.applied))
            if r.applied and r.frag != r.src:
                out.append("def %sFragment : String :=" % prefix)
                out.append("  " + lean_str(r.frag))
                out.append("")
                out.append("-- The rewrite changed the text." if len(r.applied) == 1 else
                           "-- The rewrites changed the text.")
                out.append("#guard %sFragment ≠ %sSrc" % (prefix, prefix))
                out.append("")
            if r.src != "":
                # Before the docstring: `set_option … in` takes the whole
                # declaration, docstring included, and may not follow one.
                out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
            if r.src == "":
                out.append("/-- `%s`'s body is empty: no statement to parse, so its surface tree"
                           % key)
                if r.translate:
                    out.append("    is the empty list. -/")
                elif r.whole:
                    out.append("    is the empty list. `Go.%s` translates it with the signature into"
                               % ("lowerProgFn" if prog or r.link else "lowerFn"))
                    out.append("    `%sFn`, at the end. -/" % prefix)
                else:
                    out.append("    is the empty list. `Go.lower` refuses it at `%s`: %s. -/"
                               % (r.refusal, r.detail))
            elif r.translate:
                out.append("/-- `%s`'s body, parsed into the surface tree. -/" % key)
            elif r.whole:
                if r.applied:
                    out.append("/-- `%s`'s body after the rewrites %s (see `CONST_LEN_TAG` in"
                               % (key, ", ".join("`%s`" % a for a in r.applied)))
                    out.append("    tools/normalize-go.py), parsed into the surface tree. `Go.%s`"
                               % ("lowerProgFn" if prog or r.link else "lowerFn"))
                else:
                    out.append("/-- `%s`'s body, parsed into the surface tree. `Go.%s`"
                               % (key, "lowerProgFn" if prog or r.link else "lowerFn"))
                out.append("    translates it with the signature into `%sFn`, at the end. -/"
                           % prefix)
            elif r.applied:
                out.append("/-- `%s`'s body after the rewrite%s above, parsed into the surface"
                           % (key, "" if len(r.applied) == 1 else "s"))
                out.append("    tree. `Go.lower` refuses it at `%s` (tools/refusals.tsv): %s. -/"
                           % (r.refusal, r.detail))
            else:
                out.append("/-- `%s`'s body, parsed into the surface tree. `Go.lower` refuses"
                           % key)
                out.append("    it at `%s` (tools/refusals.tsv): %s. -/" % (r.refusal, r.detail))
            if r.src == "":
                # An empty body has no statement, and the grammar has no rule
                # for empty input (fromExternal refuses it); its tree is the
                # empty list, which go-oracle prints as `()` too.
                out.append("def %sSurface : List Go.Surface.SStmt := []" % prefix)
            else:
                out.append("def %sSurface : List Go.Surface.SStmt :=" % prefix)
                out.append("  fromExternal go " + lean_str(r.frag))
            if not r.whole:
                out.append("")
            if r.translate:
                # `by decide` unfolds `lower` over the whole body, which for the
                # longest translated bodies (the fiat `ToBytes`/`FromBytes`)
                # exceeds the default limit too (measured).
                out.extend(guard_ok("Go.lower %sSurface" % prefix))
                out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
                out.append("/-- `%s`'s body, translated onto the evaluated forms: a translation"
                           % key)
                out.append("    of the syntax only (pointers, package-level names, receivers and")
                out.append("    types are not modelled; see the module header). -/")
                out.append("def %sAst : List Go.GoStmt :=" % prefix)
                out.append("  Go.lowered %sSurface (by decide)" % prefix)
            elif not r.whole:
                out.append("-- `Go.lower` refuses `%s` at `%s`, as tools/refusals.tsv records:"
                           % (key, r.refusal))
                out.append("-- %s." % r.detail)
                out.append("#guard (match Go.lower %sSurface with" % prefix)
                out.append("  | .error r => some (r.construct, r.detail)")
                out.append("  | .ok _ => none) = some (%s, %s)"
                           % (lean_str(r.refusal), lean_str(r.detail)))
            if r.fn.params is not None:
                out.append("")
                out.append("/-- The parameter names `runFn` binds, in Go's order. -/")
                out.append("def %sParams : List String := [%s]"
                           % (prefix, ", ".join('"%s"' % p for p in r.fn.params)))
            if r.sig_src is not None:
                out.append("")
                out.append("/-- `%s`'s head, from `func` to the body's `{`, after the mechanical"
                           % key)
                if CONST_LEN_TAG in r.applied:
                    out.append("    normalization of a declaration (`decl_text` in tools/normalize-go.py)")
                    out.append("    and the rewrite `%s`. -/" % CONST_LEN_TAG)
                elif r.sig_applied:
                    out.append("    normalization of a declaration (`decl_text` in tools/normalize-go.py)")
                    out.append("    and the rewrite%s %s: %s. -/"
                               % ("" if len(r.sig_applied) == 1 else "s",
                                  ", ".join("`%s`" % a for a in r.sig_applied),
                                  "; ".join(rewrite_doc(a, pf.path, r, head=True)
                                            for a in r.sig_applied)))
                else:
                    out.append("    normalization of a declaration (see the section at the end). -/"
                               if is_decl_package(group) else
                               "    normalization of a declaration (`decl_text` in tools/normalize-go.py). -/")
                out.append("def %sSigSrc : String :=" % prefix)
                out.append("  " + lean_str(r.sig_src))
                out.append("")
                out.append("/-- `%s`'s signature, parsed by the `go_sig` grammar. -/" % key)
                out.append("def %sSig : Go.Surface.SSig :=" % prefix)
                out.append("  fromExternal go_sig " + lean_str(r.sig_src))
    if is_decl_package(group):
        out.extend(emit_package_decls(group))
    out.extend(emit_pending_types(group))
    out.extend(emit_whole_fns(group))
    out.extend(emit_link_fns(group))
    out.append("")
    out.append(FOOTER % pf0.lean_namespace)
    return "\n".join(out)


DECLS_SECTION = '''
/-! ## Declarations

  The package's type declarations and package clause, and (above, beside
  each function) each function's head, for the declaration grammar of
  `Go/Grammar.lean` (`go_typedecl`, `go_package`, `go_sig`).

  Each text is the pinned source after the mechanical normalization of a
  declaration in tools/normalize-go.py (`decl_text`): comments removed, and
  each gap between two tokens made empty if it was empty, `; ` if it holds a
  line break where Go's semicolon rule puts a `;`, and one space otherwise.
  No token changes. `<pkg>TypesSrc` holds every top-level `type` declaration
  of the package's pinned files, in file order (the provenance list above)
  and source order, joined with `; `. Every file has the package clause in
  `<pkg>PackageSrc`; the normalizer refuses files that disagree.
  `tools/oracle-check.sh asts` compares each parse with go/parser's reading
  of the same text, and that text with go/parser's reading of the pinned
  files.
-/'''


PROG_DECLS_SECTION = '''
/-! ## Declarations

  The package's type declarations, package clause and package-level
  constants and variables, and (above, beside each whole function) each
  whole function's head, for the declaration grammar of `Go/Grammar.lean`
  (`go_typedecl`, `go_package`, `go_sig`) and the `go` grammar.

  Each text is the pinned source after the mechanical normalization of a
  declaration in tools/normalize-go.py (`decl_text`): comments removed, and
  each gap between two tokens made empty if it was empty, `; ` if it holds a
  line break where Go's semicolon rule puts a `;`, and one space otherwise.
  No token changes but one: a struct field that declares several names
  (`lo, hi uint64`) is written as one field per name (`lo uint64; hi
  uint64`), the same type by the Go specification (`split_field_names`).
  `<pkg>TypesSrc` holds every top-level `type` declaration
  of the pinned files that have whole functions, or link functions not
  linked with another package, in file order (the
  provenance list above) and source order, joined with `; `; the package's
  other files declare types no such function uses. Every file has the
  package clause in `<pkg>PackageSrc`.

  `<pkg>DeclsSrc` holds the package-level `const` and `var` declarations
  that the whole functions use (`prog_decls` in tools/normalize-go.py),
  joined with `; `. The grammar has no rule for `var x = e`, so each such
  variable is written `x := e`: the one rewrite of a declaration, which
  `Go.pkgOf` reads as the same package variable. `tools/oracle-check.sh
  asts` compares each parse with go/parser's reading of the same text, and
  that text with go/parser's reading of the pinned files, with the
  declaration rewritten the same way.
-/'''


def emit_package_decls(group):
    """The `## Declarations` section of a DECL_PACKAGES module: the package
    clause and the type declarations, each as text and as its parse."""
    pf0 = group[0][0]
    pre = decl_prefix(pf0.package)
    clause, types, _paths = package_decls(group, ROOT)
    types_src = "; ".join(types)
    prog = is_prog_package(group)
    out = [PROG_DECLS_SECTION if prog else DECLS_SECTION, ""]
    if is_linked_prog(group):
        old = ("of the pinned files that have whole functions, or link functions not\n"
               "  linked with another package, in file order")
        if old not in out[0]:
            sys.exit("normalize-go: the declarations section no longer reads as expected")
        out[0] = out[0].replace(old, (
            "of the pinned files that have whole or link functions (a linked\n"
            "  program package, `is_linked_prog` in tools/normalize-go.py), with\n"
            "  the files' rewrites (`REWRITE_FILES`), in file order"))
        old = ("  `<pkg>DeclsSrc` holds the package-level `const` and `var` declarations\n"
               "  that the whole functions use")
        if old not in out[0]:
            sys.exit("normalize-go: the declarations section no longer reads as expected")
        out[0] = out[0].replace(old, (
            "  `<pkg>ProgTypes` is the type declarations of the packages it is\n"
            "  linked with, then its own.\n\n" + old))
    if prog and any(pf.path in SIG_FILES for pf, _records in group):
        old = ("constants and variables, and (above, beside each whole function) each\n"
               "  whole function's head, for")
        if old not in out[0]:
            sys.exit("normalize-go: the declarations section no longer reads as expected")
        out[0] = out[0].replace(old, (
            "constants and variables, and (above, beside each whole function and\n"
            "  each function of a file in `SIG_FILES` in tools/normalize-go.py) each\n"
            "  such function's head, for"))
    out.append("/-- The package clause of every pinned file of the package. -/")
    out.append("def %sPackageSrc : String :=" % pre)
    out.append("  " + lean_str(clause))
    out.append("")
    out.append("/-- The package name, parsed from the clause by the `go_package` grammar. -/")
    out.append("def %sPackage : String :=" % pre)
    out.append("  fromExternal go_package " + lean_str(clause))
    out.append("")
    out.append("-- The parse names the identifier the clause's second token spells.")
    out.append("#guard %sPackage = %s" % (pre, lean_str(clause.split(" ", 1)[1])))
    out.append("")
    out.append("/-- The package's %d type declarations, normalized and joined with `; `. -/"
               % len(types))
    out.append("def %sTypesSrc : String :=" % pre)
    out.append("  " + lean_str(types_src))
    out.append("")
    out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
    out.append("/-- The package's type declarations, parsed by the `go_typedecl` grammar. -/")
    out.append("def %sTypes : List Go.Surface.STypeDecl :=" % pre)
    # `go_typedecl` parses one declaration into an `STypeDecl` and several,
    # separated by `;`, into a list; one is put in a list here.
    if len(types) == 1:
        out.append("  [fromExternal go_typedecl " + lean_str(types_src) + "]")
    else:
        out.append("  fromExternal go_typedecl " + lean_str(types_src))
    if is_linked_prog(group):
        withs = link_with_pkgs(group)
        out.append("")
        out.append("/-- The type declarations the package's functions, whole and link, are"
                   " translated")
        out.append("    against: those of %s, which it is linked with under unqualified names"
                   % ", ".join("`%s`" % p["package"] for p in withs))
        out.append("    (`link_with` in tools/manifest.toml), then the package's own. -/")
        out.append("def %sProgTypes : List Go.Surface.STypeDecl :=" % pre)
        out.append("  " + " ++ ".join(["%s.%sTypes" % (p["namespace"], p["pre"]) for p in withs]
                                      + ["%sTypes" % pre]))
    if prog:
        decls, _vpaths = prog_decls(group, ROOT)
        out.append("")
        out.append("/-- The %d package-level declarations the whole functions use, normalized,"
                   % len(decls))
        out.append("    each `var x = e` written `x := e`, and joined with `; `. -/")
        out.append("def %sDeclsSrc : String :=" % pre)
        out.append("  " + lean_str("; ".join(decls)))
        out.append("")
        if decls:
            out.append("/-- The package-level declarations, parsed by the `go` grammar. -/")
            out.append("def %sDecls : List Go.Surface.SStmt :=" % pre)
            out.append("  fromExternal go " + lean_str("; ".join(decls)))
        else:
            out.append("/-- No whole function uses a package-level declaration, so the list is"
                       " empty. -/")
            out.append("def %sDecls : List Go.Surface.SStmt := []" % pre)
    return out


# The WHOLE functions: those translated with their signature by `Go.lowerFn`
# into a `Go.GoFunc` (`<prefix>Fn`), instead of a `<prefix>Ast` or a refusal.
# They are the functions the evaluator gives a meaning to for the gate curve:
# every function of a `*_fiat64.go` file of nistec/fiat, these five methods
# of its Element types, and the three math/bits functions the fiat code calls
# (`WHOLE_BITS`), whose named results and local constant only `Go.lowerFn`
# translates. Widening the set is a deliberate edit.
WHOLE_FILE_SUFFIX = "_fiat64.go"
WHOLE_METHODS = frozenset({"Add", "Sub", "Mul", "Square", "Select"})
WHOLE_RECEIVERS = frozenset({"P224Element", "P256Element", "P384Element", "P521Element"})
WHOLE_BITS = frozenset({"Add64", "Sub64", "Mul64"})


def is_link(pf, fn):
    """Is `fn` of `pf` a LINK function: one the manifest lists under `link`,
    translated whole by `Go.lowerProgFn` in the module's link section (see
    `emit_link_fns`), for a program linked from several packages?"""
    return pf.link is not None and fn.key in pf.link


def is_whole(pf, fn):
    """Is `fn` of `pf` a whole function (see WHOLE_METHODS, and the
    manifest's `whole` and `link` lists)? A link function is whole: its
    `<prefix>Fn` is emitted, in the link section."""
    if is_link(pf, fn):
        return True
    if pf.whole is not None:
        return fn.key in pf.whole
    if pf.package == "math/bits":
        return fn.receiver == "-" and fn.name in WHOLE_BITS
    if pf.package != "nistec/fiat":
        return False
    if os.path.basename(pf.path).endswith(WHOLE_FILE_SUFFIX):
        return True
    return fn.receiver in WHOLE_RECEIVERS and fn.name in WHOLE_METHODS


def is_prog_package(group):
    """Is the package of `group` (a list of (pf, records)) a PROGRAM package:
    one with a file that has a `whole` list in the manifest? Its whole
    functions are translated by `Go.lowerProgFn`, against the package's
    declarations (`Go.pkgOf`), so that their calls return values and they
    may allocate and read package variables; see `prog_decls`."""
    return any(pf.whole is not None for pf, _records in group)


def is_decl_package(group):
    """Does the module of `group` carry a `## Declarations` section: a
    DECL_PACKAGES package or a program package?"""
    return group[0][0].package in DECL_PACKAGES or is_prog_package(group)


def is_linked_prog(group):
    """Is the package of `group` a LINKED PROGRAM package: a program package
    whose link functions are linked `link_with` another package, under
    unqualified names, and also call into named packages (`link_imports`)?
    aes/gcm, linked with aes and calling `byteorder` and `subtle`. Its type
    declarations are those of every file with whole or link functions
    (`<pkg>Types`), and its functions, whole and link, are translated
    against the declarations of the packages it is linked with followed by
    its own (`<pkg>ProgTypes`); its link section is the plain one
    (`emit_link_fns`), with the linked packages' functions it calls in its
    signature table and its package-level declarations read as a program
    package's are."""
    return is_prog_package(group) and bool(group_link(group, "link_with")) \
        and group_link(group, "link_imports") is not None


# The longest body whose `<prefix>Fn` is checked by `decide +kernel`. Reducing a
# parsed body in the kernel costs time and memory roughly quadratic in its
# length, because the grammar's sequencing is left-nested and each statement is
# reached by descending the whole chain. Measured on the development Mac
# (whole `lean` process, translation included): p256Mul (274 statements) 2 s and
# 2.1 GB; p384Mul (694) 13 s and 5.1 GB; p521FromMontgomery (943) 22 s and
# 7.6 GB; p521Mul (1,510) did not finish in 200,000 heartbeats and reached
# 13.8 GB, and reducing its parse alone (its `length`) took 31 s and 10.8 GB.
# A longer body is checked by `#guard` instead, which runs `Go.lowerFn` in the
# interpreter, not in the kernel.
FN_DECIDE_MAX_STMTS = 700

# The heartbeat budget of each decided `<prefix>Fn`: four times the default,
# within which the longest decided body (p384Mul) was measured to finish.
FN_MAX_HEARTBEATS = 800000


def stmt_count(src):
    """The number of top-level statements of a normalized body (`;` joins them,
    one per line, and no whole function has a nested block)."""
    return 0 if src == "" else len(src.split(";\n"))


def const_stmt_count(src):
    """The number of top-level local `const` declarations of a normalized body.
    `lowerFn` folds each into the statements after it and emits nothing for
    it, so the lowered body has this many statements fewer."""
    return 0 if src == "" else sum(1 for s in src.split(";\n") if s.lstrip().startswith("const "))


def named_result_count(sig_src):
    """The number of named results in a normalized head (`decl_text`), 0 when
    the results are unnamed or absent or the head is not known: in
    `func Add64(x, y, carry uint64) (sum, carryOut uint64)` it is 2. `lowerFn`
    declares each at the start of the body, so the lowered body has this many
    statements more than the source body."""
    if sig_src is None:
        return 0
    groups, depth, start = [], 0, None
    for i, ch in enumerate(sig_src):
        if ch == "(":
            if depth == 0:
                start = i + 1
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                groups.append(sig_src[start:i])
    if sig_src.startswith("func ("):
        groups = groups[1:]  # the receiver
    if len(groups) < 2:
        return 0
    items, depth, cur = [], 0, ""
    for ch in groups[1]:
        depth += {"(": 1, "[": 1, "{": 1, ")": -1, "]": -1, "}": -1}.get(ch, 0)
        if ch == "," and depth == 0:
            items.append(cur.strip())
            cur = ""
        else:
            cur += ch
    items.append(cur.strip())
    # Named exactly when the last item is `name Type`: an identifier that is
    # not a keyword opening a type (`chan int`, `func() int`), then the type.
    last = items[-1].split(None, 1)
    if len(last) < 2 or not last[0].isidentifier() \
            or last[0] in ("chan", "func", "map", "struct", "interface"):
        return 0
    return len(items)


WHOLE_SECTION = '''
/-! ## Whole functions

  Each whole function (`is_whole` in tools/normalize-go.py), translated with
  its signature by `Go.lowerFn` into a `Go.GoFunc`, `<prefix>Fn`, against the
  package's type table `%sTypeTable`, which `Go.typeTable` builds from the
  parsed type declarations above, and its signature table `%sSigTable`,
  which `Go.sigTable` builds from the whole functions' parsed signatures (a
  call needs the callee's parameter types for an untyped constant argument).
  A method's receiver is the function's first parameter.

  A `<prefix>Fn` whose body has at most %d statements is `Go.loweredFn …`,
  with the proof that `lowerFn` succeeds checked `by decide +kernel`: the
  kernel evaluates the translation, and nothing is evaluated outside it. A
  longer body is checked by `#guard` instead (`FN_DECIDE_MAX_STMTS` in
  tools/normalize-go.py gives the measurements): its `<prefix>Fn` is
  `Go.lowerFnOrEmpty …`, which is `lowerFn`'s result whenever `lowerFn`
  succeeds, and the `#guard` beside it, which runs `lowerFn` in the
  interpreter, fails the build when it refuses. No theorem may assume such a
  `<prefix>Fn` is `lowerFn`'s result without that proof.
-/'''


WHOLE_SECTION_NO_DECLS = '''
/-! ## Whole functions

  Each whole function (`is_whole` in tools/normalize-go.py), translated with
  its signature by `Go.lowerFn` into a `Go.GoFunc`, `<prefix>Fn`. The package
  declares no types, so the type table is empty (`%sTypeTable`), and the
  signature table `%sSigTable` is built by `Go.sigTable` from the whole
  functions' parsed signatures. Each `<prefix>Fn` here has at most %d
  statements, so it is `Go.loweredFn …`, with the proof that `lowerFn`
  succeeds checked `by decide +kernel`: the kernel evaluates the
  translation, and nothing is evaluated outside it. A named result is a
  local of the body, read by `Go.resultNames` when the body ends.
-/'''


def emit_whole_fns(group):
    """The `## Whole functions` section of a module: the type table, the
    signature table and a `<prefix>Fn` per whole function, in manifest order.
    A DECL_PACKAGES module's type table is built from its type declarations;
    any other package's is empty."""
    pf0 = group[0][0]
    pre = decl_prefix(pf0.package)
    wholes = [(pf, r) for pf, records in group for r in records if r.whole and not r.link]
    if not wholes:
        return []
    if is_prog_package(group):
        return emit_prog_fns(group, pre, wholes)
    decls = pf0.package in DECL_PACKAGES
    if decls:
        out = [WHOLE_SECTION % (pre, pre, FN_DECIDE_MAX_STMTS), ""]
        out.extend(guard_ok("Go.typeTable %sTypes" % pre))
        out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
        out.append("/-- The package's type table: each declared type name with the type it"
                   " denotes. -/")
        out.append("def %sTypeTable : Go.TypeTable :=" % pre)
        out.append("  Go.typeTabled %sTypes (by decide)" % pre)
    else:
        if any(stmt_count(r.src) > FN_DECIDE_MAX_STMTS for _pf, r in wholes):
            sys.exit("normalize-go: %s: a whole function outside DECL_PACKAGES is longer than "
                     "FN_DECIDE_MAX_STMTS" % pf0.package)
        out = [WHOLE_SECTION_NO_DECLS % (pre, pre, FN_DECIDE_MAX_STMTS), ""]
        out.append("/-- The package's type table: empty, as the package declares no types. -/")
        out.append("def %sTypeTable : Go.TypeTable := []" % pre)
    out.append("")
    out.extend(guard_ok("Go.sigTable %sTypeTable\n"
                        "    [ " % pre + "\n    , ".join("%sSig" % r.fn.prefix for _pf, r in wholes)
                        + " ]"))
    out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
    out.append("/-- The whole functions' signature table: each keyed as `Go.Program` keys it,"
               " with its")
    out.append("    parameter types, the receiver first. -/")
    out.append("def %sSigTable : Go.SigTable :=" % pre)
    out.append("  Go.sigTabled %sTypeTable" % pre)
    out.append("    [ " + "\n    , ".join("%sSig" % r.fn.prefix for _pf, r in wholes) + " ]")
    out.append("    (by decide)")
    for pf, r in wholes:
        key, prefix = r.fn.key, r.fn.prefix
        n = stmt_count(r.src)
        k = named_result_count(r.sig_src)
        c = const_stmt_count(r.src)
        args = "%sTypeTable %sSigTable %sSig %sSurface" % (pre, pre, prefix, prefix)
        out.append("")
        if n <= FN_DECIDE_MAX_STMTS:
            out.extend(guard_ok("Go.lowerFn %s" % args))
            out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
            out.append("set_option maxHeartbeats %d in" % FN_MAX_HEARTBEATS)
            if k == 0 and c == 0:
                out.append("/-- `%s` (%s), translated whole: %d statements. -/"
                           % (key, os.path.basename(pf.path), n))
            else:
                how = []
                if k:
                    how.append("declares the %d named result%s first" % (k, "" if k == 1 else "s"))
                if c:
                    how.append("folds the %d local constant%s away" % (c, "" if c == 1 else "s"))
                out.append("/-- `%s` (%s), translated whole: %d statements in the source body"
                           " and" % (key, os.path.basename(pf.path), n))
                lines = ["    %d in the lowered body, which %s" % (n + k - c, how[0])]
                lines += ["    and %s" % h for h in how[1:]]
                lines[-1] += ". -/"
                out.extend(lines)
            out.append("def %sFn : Go.GoFunc :=" % prefix)
            out.append("  Go.loweredFn %s (by decide +kernel)" % args)
        else:
            out.append("/-- `%s` (%s), translated whole: %d statements, over the %d that"
                       % (key, os.path.basename(pf.path), n, FN_DECIDE_MAX_STMTS))
            out.append("    `decide` checks, so `lowerFn` is checked by the `#guard` below. -/")
            out.append("def %sFn : Go.GoFunc :=" % prefix)
            out.append("  Go.lowerFnOrEmpty %s" % args)
            out.append("")
            out.append("-- `Go.lowerFn` accepts `%s`; `%sFn` is its result, one evaluated" % (key, prefix))
            out.append("-- statement per statement of the body.")
            out.append("#guard (Go.lowerFn %s).isOk" % args)
            out.append("#guard %sFn.body.length = %d" % (prefix, n + k - c))
    return out


PROG_SECTION = '''
/-! ## Whole functions

  Each whole function (the manifest's `whole` lists), translated with its
  signature by `Go.lowerProgFn` into a `Go.GoFunc`, `<prefix>Fn`, against:

  * the package's type table `%sTypeTable`, which `Go.typeTable` builds
    from the parsed type declarations above;
  * its signature table `%sSigTable`, which `Go.sigTable` builds from the
    whole functions' parsed signatures (a call needs the callee's parameter
    types for an untyped constant argument);
  * its package `%sPkg`, which `Go.pkgOf` builds from the same signatures
    (each function's result types, for a call whose value is used) and the
    parsed package-level declarations above (constants, and variables with
    their types).

  `%sGlobals` is the package's variables with their initialisers, in
  declaration order, as `Go.runProgWith` takes them. A method's receiver is
  the function's first parameter. A function with several results returns
  them together as one struct value (see `Go.lowerFnCore`).

  A `<prefix>Fn` whose body has at most %d statements is
  `Go.loweredProgFn …`, with the proof that `lowerProgFn` succeeds checked
  `by decide +kernel`: the kernel evaluates the translation, and nothing is
  evaluated outside it. A longer body would be checked by a `#guard`
  instead, as for nistec/fiat (`FN_DECIDE_MAX_STMTS`); here none is.
-/'''


# The program packages whose `Go.Pkg` (in the whole and link sections) carries
# the package's type declarations as written (`Go.Pkg.withTypes`), so that
# lowering follows a selector through a field of a declared struct type
# (`d.h[0]` on `d *Digest`). The edwards25519 and nistec point sets get theirs
# in their `link_with` sections; the other program packages need none, and
# their tables are unchanged. aes needs them for the promoted field
# `&c.blockExpanded` on `c *Block` and for `c.rounds` on `c *blockExpanded`.
# aes/gcm needs them for `g.cipher`, `g.tagSize` on `g *GCM` and the fields
# of `gcmFieldElement` (its `<pkg>ProgTypes`, with aes's).
# Adding to this set must be a deliberate edit.
TYPED_PKGS = frozenset({"sha512", "aes", "aes/gcm"})


def emit_prog_fns(group, pre, wholes):
    """The `## Whole functions` section of a program package's module
    (`is_prog_package`): the type, signature and package tables and a
    `<prefix>Fn` per whole function, by `Go.lowerProgFn`."""
    pf0 = group[0][0]
    out = [PROG_SECTION % (pre, pre, pre, pre, FN_DECIDE_MAX_STMTS), ""]
    # A linked program package's functions are translated against the
    # declarations of the packages it is linked with too (`<pkg>ProgTypes`).
    types = "%sProgTypes" % pre if is_linked_prog(group) else "%sTypes" % pre
    if is_linked_prog(group):
        old = "from the parsed type declarations above;"
        if old not in out[0]:
            sys.exit("normalize-go: the whole-functions section no longer reads as expected")
        out[0] = out[0].replace(old, "from `%s`, the parsed type declarations\n"
                                "    of the packages it is linked with and its own;" % types)
    out.extend(guard_ok("Go.typeTable %s" % types))
    out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
    out.append("/-- The package's type table: each declared type name with the type it"
               " denotes. -/")
    out.append("def %sTypeTable : Go.TypeTable :=" % pre)
    out.append("  Go.typeTabled %s (by decide)" % types)
    sigs = "    [ " + "\n    , ".join("%sSig" % r.fn.prefix for _pf, r in wholes) + " ]"
    out.append("")
    out.extend(guard_ok("Go.sigTable %sTypeTable\n%s" % (pre, sigs)))
    out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
    out.append("/-- The whole functions' signature table: each keyed as `Go.Program` keys it,"
               " with its")
    out.append("    parameter types, the receiver first. -/")
    out.append("def %sSigTable : Go.SigTable :=" % pre)
    out.append("  Go.sigTabled %sTypeTable" % pre)
    out.append(sigs)
    out.append("    (by decide)")
    out.append("")
    out.extend(guard_ok("Go.pkgOf %sTypeTable\n%s\n    %sDecls" % (pre, sigs, pre)))
    out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
    out.append("/-- The package: the whole functions' result types, and the constants and"
               " variables")
    out.append("    of the declarations above. -/")
    out.append("def %sPkg : Go.Pkg :=" % pre)
    if pf0.package in TYPED_PKGS:
        out.append("  (Go.pkgOfd %sTypeTable" % pre)
        out.append(sigs)
        out.append("    %sDecls (by decide)).withTypes %s" % (pre, types))
    else:
        out.append("  Go.pkgOfd %sTypeTable" % pre)
        out.append(sigs)
        out.append("    %sDecls (by decide)" % pre)
    out.append("")
    out.append("/-- The package variables with their initialisers, in declaration order. -/")
    out.append("def %sGlobals : List (String × Go.GoExpr) := %sPkg.inits" % (pre, pre))
    for pf, r in wholes:
        key, prefix = r.fn.key, r.fn.prefix
        n = stmt_count(r.src)
        if n > FN_DECIDE_MAX_STMTS:
            sys.exit("normalize-go: %s: %s: a whole function of a program package is longer "
                     "than FN_DECIDE_MAX_STMTS" % (pf0.package, key))
        args = "%sPkg %sTypeTable %sSigTable %sSig %sSurface" % (pre, pre, pre, prefix, prefix)
        out.append("")
        out.extend(guard_ok("Go.lowerProgFn %s" % args))
        out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
        out.append("set_option maxHeartbeats %d in" % FN_MAX_HEARTBEATS)
        out.append("/-- `%s` (%s), translated whole by `Go.lowerProgFn`: %d statement%s in the"
                   % (key, os.path.basename(pf.path), n, "" if n == 1 else "s"))
        out.append("    source body. -/")
        out.append("def %sFn : Go.GoFunc :=" % prefix)
        out.append("  Go.loweredProgFn %s (by decide +kernel)" % args)
    return out


# ---------------------------------------------------------------------------
# Link functions: the functions a manifest file lists under `link`, translated
# whole by `Go.lowerProgFn` in a section of their own at the end of the
# module, for a program linked from several packages (`Go.linkFuncs` and
# `Go.runPkgs` in Go/Program.lean).
#
# The section has its own signature table and `Go.Pkg`, so the whole
# functions above it, their tables and the programs built from them are
# unchanged by it. A package with a `link_name` (subtle, byteorder) is named
# with it (`Go.Pkg.withName`): its functions call one another by their
# qualified names, as linking keys them. A package without one (nistec/fiat,
# edwards25519/field) keeps its functions' unqualified names, so its link
# functions join the package's existing program table unchanged, and the
# named packages are linked beside it. A file's `link_imports` names, by
# `link_name`, the packages the link functions call into; each is given to
# `Go.Pkg.withImports` as the parameter and result types of that package's
# link functions (`Go.extTabled`), and the generated module imports theirs.

# The one rewrite of a link function's text: a package constant used as an
# array length, `[p256ElementLen]byte`, written as its value, `[32]byte`. The
# `go` and `go_sig` grammars read an array length as a numeral (the surface
# type holds a number), so the name is replaced by the literal that the
# package's own declaration `const p256ElementLen = 32` gives it, read from
# the pinned files of the package (`package_int_consts`): only a top-level
# `const NAME = <integer literal>`, untyped and ungrouped, is used. The array
# type is the same by the Go specification. It is applied to a link
# function's body and head only, recorded in the function's rewrite tags,
# and `go-oracle asts` resolves the same constants when it reads a pinned
# file's head.
CONST_LEN_TAG = "const-len"

# Set by `emit_outs`: for each `link_name`, the generated module, namespace,
# declaration prefix and link-function prefixes of the package that has it.
LINK_PKGS = {}


def package_int_consts(group, root):
    """{name: literal text} for every top-level `const NAME = <integer
    literal>` of the pinned files of `group`, and every spec `NAME =
    <integer literal>` of a grouped `const ( … )` whose specs are all of the
    form `const_group_specs` splits (an explicit value, no `iota`)."""
    out = {}
    for pf, _records in group:
        text = read_pinned(pf, root)
        key = (pf.path, text)
        if key not in _FILE_CONSTS:
            consts = {}
            data = text.encode("utf-8")
            for kw, toks in _top_level_decls(data, pf.path):
                if kw == "const" and len(toks) == 4 and toks[1].kind == "ident" \
                        and toks[2].text == b"=" and toks[3].kind == "lit" \
                        and toks[3].text[:1].isdigit():
                    consts[toks[1].text.decode("utf-8")] = toks[3].text.decode("utf-8")
                elif kw == "const" and toks[1].kind == "punct" and toks[1].text == b"(":
                    for s in const_group_specs(toks) or []:
                        if len(s) == 3 and s[2].kind == "lit" and s[2].text[:1].isdigit():
                            consts[s[0].text.decode("utf-8")] = s[2].text.decode("utf-8")
            _FILE_CONSTS[key] = consts
        for name, lit in _FILE_CONSTS[key].items():
            # A package declares a name once; two pinned files that give one
            # constant two values (build-tagged variants) are refused, as
            # go-oracle refuses them (`pkgConsts`).
            if name in out and go_int_lit(out[name]) != go_int_lit(lit):
                sys.exit("normalize-go: %s: the constant %s has two values in the package's "
                         "files (%s and %s)" % (pf.path, name, out[name], lit))
            out[name] = lit
    return out


# The constants of each pinned file, by its path and text (`package_int_consts`
# reads every file of a package for each of its files).
_FILE_CONSTS = {}


def go_int_lit(text):
    """The value of a Go integer literal (decimal, `0x`, `0o`, `0b`, legacy
    octal `017`, with `_` separators), or None for anything else."""
    t = text.replace("_", "")
    try:
        if len(t) > 1 and t[0] == "0" and t.isdigit():
            return int(t, 8)
        return int(t, 0)
    except ValueError:
        return None


def const_len_expr(toks, consts):
    """The value of the array length `toks` when it is a constant
    expression of integer literals and names in `consts` joined by `+`, `-`
    and `*` (with parentheses) holding at least one operator, and is not
    negative; None otherwise."""
    pos = [0]

    def peek():
        return toks[pos[0]] if pos[0] < len(toks) else None

    def is_p(t, s):
        return t is not None and t.kind == "punct" and t.text == s

    def atom():
        t = peek()
        if t is None:
            return None
        pos[0] += 1
        if is_p(t, b"("):
            v = expr()
            if v is None or not is_p(peek(), b")"):
                return None
            pos[0] += 1
            return v
        if t.kind == "lit" and t.text[:1].isdigit():
            return go_int_lit(t.text.decode("utf-8"))
        if t.kind == "ident" and t.text.decode("utf-8") in consts:
            return go_int_lit(consts[t.text.decode("utf-8")])
        return None

    def term():
        v = atom()
        while v is not None and is_p(peek(), b"*"):
            pos[0] += 1
            w = atom()
            v = None if w is None else v * w
        return v

    def expr():
        v = term()
        while v is not None and (is_p(peek(), b"+") or is_p(peek(), b"-")):
            op = peek().text
            pos[0] += 1
            w = term()
            v = None if w is None else (v + w if op == b"+" else v - w)
        return v

    if not any(t.kind == "punct" and t.text in (b"+", b"-", b"*") for t in toks):
        return None
    v = expr()
    if v is None or pos[0] != len(toks) or v < 0:
        return None
    return v


def const_len(text, consts):
    """`text` with every `[NAME]` whose NAME is in `consts` written `[k]`,
    and every array length that is a constant expression (`const_len_expr`:
    `[128 + 16]T`, followed by a type) written as its value, `[144]T` (see
    CONST_LEN_TAG), and whether anything changed."""
    data = text.encode("utf-8")
    toks = goscan.tokens(data)
    cuts = []
    for k in range(1, len(toks) - 1):
        t = toks[k]
        if t.kind == "ident" and t.text.decode("utf-8") in consts \
                and toks[k - 1].text == b"[" and toks[k + 1].text == b"]":
            cuts.append((t.start, t.end, consts[t.text.decode("utf-8")]))
            continue
        if t.kind == "punct" and t.text == b"[" and not (toks[k + 1].text == b"]"):
            # The matching `]`, at depth zero of the brackets inside.
            depth, j = 0, k + 1
            while j < len(toks):
                u = toks[j]
                if u.kind == "punct" and u.text in (b"(", b"[", b"{"):
                    depth += 1
                elif u.kind == "punct" and u.text in (b")", b"}"):
                    depth -= 1
                elif u.kind == "punct" and u.text == b"]":
                    if depth == 0:
                        break
                    depth -= 1
                j += 1
            # Only an array type: the `]` is followed by the element type.
            if j + 1 < len(toks) and (toks[j + 1].kind == "ident"
                                      or (toks[j + 1].kind == "punct"
                                          and toks[j + 1].text in (b"[", b"*"))):
                v = const_len_expr(toks[k + 1:j], consts)
                if v is not None:
                    cuts.append((toks[k + 1].start, toks[j - 1].end, str(v)))
    cuts.sort()
    if not cuts:
        return text, False
    out, prev = bytearray(), 0
    for s, e, v in cuts:
        out += data[prev:s] + v.encode("utf-8")
        prev = e
    out += data[prev:]
    return out.decode("utf-8"), True


# The rewrites of the edwards25519 point file (`REWRITE_FILES`), applied to
# every function of the file after its manifest rewrites, each recorded in
# the function's rewrite tags when it changes the text:
#
# * `field-qual` (FIELD_QUAL_TAG): the qualified type `field.Element` is
#   written `Element`, in a body (`var t field.Element`, `new(field.Element)`,
#   `field.Element{}`) and in a type declaration. The point functions are
#   linked with the field's functions under unqualified names, keyed by
#   receiver type (`Element.Multiply`), so the field's type is named as the
#   field package names it. Only the names in the file's entry are rewritten;
#   any other `field.X` is refused, so nothing else of the package is read
#   through the qualifier unnoticed.
# * `var-split` (VAR_SPLIT_TAG): `var a, b, c T` (several names, a type and
#   no value) is written as one declaration per name, `var a T; var b T;
#   var c T`, each on its own line at the original indentation. By the Go
#   specification the two declare the same variables with the same type and
#   zero value.
# * `drop-incomparable` (DROP_INCOMPARABLE_TAG), in the type declarations
#   only: Point's zero-size field `_ incomparable` and the declaration
#   `type incomparable [0]func()` are removed. The field has no storage and
#   no name a program can use; its one effect is that Go refuses `==` on a
#   Point at compile time, and the pinned source never compares two Points,
#   since it would not compile. NOTES.md records this.
#
# `go-oracle asts` renders an original body with the same body rewrites
# made (`stripqual`, `splitvars`, and for the nistec point files below
# `splitdefines` and `vardefines`, set by tools/oracle-check.sh from the
# tags), so these functions are compared with their originals as the
# `const-len` ones are. The `b-var` rewrite of the four nistec `pNNNB`
# replaces a whole body, so those four are not compared.
FIELD_QUAL_TAG = "field-qual"
VAR_SPLIT_TAG = "var-split"
DROP_INCOMPARABLE_TAG = "drop-incomparable"
DEFINE_SPLIT_TAG = "define-split"
VAR_DEFINE_TAG = "var-define"

POINT_FILE = "reference/go1.24.7/edwards25519/edwards25519.go"
TABLES_FILE = "reference/go1.24.7/edwards25519/tables.go"

# The four nistec point files. They get the rewrites of the edwards25519
# point file, with the qualifier `fiat` (`fiat.P256Element` is written
# `P256Element`, in bodies, heads and type declarations: the point
# functions are linked with the fiat field under unqualified names), and
# `define-split` (DEFINE_SPLIT_TAG): `a, b := e1, e2` (as many values as
# names, two or more) is written as one definition per name, `a := e1;
# b := e2`, each on its own line at the original indentation. Go evaluates
# the values left to right and then defines the names, so the two forms
# agree when no value names a defined name and no defined name is declared
# before the statement (in the head or earlier in the body); `define_split`
# refuses the statement otherwise. And `var-define` (VAR_DEFINE_TAG):
# `var x = e` (one name, no type, one value; `p384SqrtCandidate` declares
# its temporaries so) is written `x := e`, which the grammar reads (it has
# no rule for `var x = e`; see `Go/Grammar.lean`). By the Go specification
# a short variable declaration is shorthand for a variable declaration with
# an initializer and no type, so the two declare the same variable with the
# same type and value. A head's qualified types are rewritten too
# (`heads`), and the head's docstring says so. Every point file has the
# same entry, so that the files of one link section agree on it.
NISTEC_POINT_FILES = tuple("reference/go1.24.7/nistec/p%s.go" % c
                           for c in ("224", "256", "384", "521"))
NISTEC_REWRITE = {"qualifier": "fiat",
                  "names": ("P224Element", "P256Element", "P384Element", "P521Element"),
                  "define_split": True, "var_define": True, "heads": True}

# Per file: the qualifier `field-qual` removes, the type names it may stand
# before, the zero-size field `drop-incomparable` removes (struct, field,
# field type), if any, and whether `define-split` and `var-define` apply
# and a head's qualified types are rewritten.
REWRITE_FILES = {
    POINT_FILE: {"qualifier": "field", "names": ("Element",),
                 "incomparable": ("Point", "_", "incomparable")},
}
REWRITE_FILES.update({f: NISTEC_REWRITE for f in NISTEC_POINT_FILES})

# The four gcm files with link functions (docs/design/specs/
# 2026-11-11-phase2-gcm-design.md, decision 3). They are linked with the AES
# block cipher under unqualified names, so `field-qual` writes away the
# qualifier `aes`: before the type `Block` (`aes.Block`, in bodies, heads and
# type declarations) and, through `funcs`, before a call of
# `EncryptBlockInternal` (`aes.EncryptBlockInternal(…)`, a name that may stand
# only as a callee). Any other `aes.X` is refused. They take neither
# `var-split` (VAR_SPLIT_FILES) nor `define-split` and `var-define`.
GCM_FILES = tuple("reference/go1.24.7/aes/gcm/%s" % f
                  for f in ("gcm.go", "gcm_noasm.go", "ghash.go", "gcm_generic.go"))
GCM_REWRITE = {"qualifier": "aes", "names": ("Block",), "funcs": ("EncryptBlockInternal",),
               "heads": True}
REWRITE_FILES.update({f: GCM_REWRITE for f in GCM_FILES})

# The files whose functions take `var-split` (VAR_SPLIT_TAG): the
# edwards25519 and nistec point files. The gcm files' `var H, counter,
# tagMask [16]byte` is read by the grammar as it is.
VAR_SPLIT_FILES = frozenset((POINT_FILE,) + NISTEC_POINT_FILES)

# The files whose every listed function, not only its link functions, takes
# `const-len` (CONST_LEN_TAG): the gcm files, whose refused `GHASH` declares
# `var out [gcmBlockSize]byte`, which the grammar reads only as `[16]byte`.
CONST_LEN_FILES = frozenset(GCM_FILES)

# The manifest rewrite of each nistec `pNNNB()` (B_VAR_TAG): its body, a
# `sync.Once` whose closure sets the package variable `_pNNNB` with the
# field's `SetBytes` on a literal, is replaced by `return _pNNNB`, the
# variable modelled as set when the program loads. The needle is the whole
# body, so it matches exactly once or the normalizer fails. These four
# functions are the only ones that may carry it.
B_VAR_TAG = "b-var"
B_VAR_FUNCS = frozenset({("reference/go1.24.7/nistec/p%s.go" % c, "p%sB" % c)
                         for c in ("224", "256", "384", "521")})

# A function's `rename` (RENAME_TAG; `[[file.function.rename]]` in the
# manifest, with its reason): the function is written under another name, at
# its declaration (its head) and at every call of it, so that it can stand in
# one linked program with another package's function of the same name, both
# unqualified. nistec's helper `p256Square(e, x, n)` and fiat's
# `p256Square(out1, arg1)` are two functions of two packages, and the P-256
# program links both. The discipline of a rewrite holds (`check_renames`,
# `rename_calls`, `rename_head`): the head must start `func old(`; every
# other occurrence of the name in the package's Go files, comments aside,
# must be a call `old(` with no `.` before it, all of them in the bodies of
# the declaring file's manifest functions, and their number must be the
# entry's `calls`, so no call is skipped and none renamed twice; any other
# use of the name is refused. The new name may occur nowhere in the pinned
# Go tree, so it cannot meet another function. `go-oracle asts` reads an
# original body and the pinned head with the same rename made (`renames`,
# set from the entry), so the renamed function and its callers are compared
# with their originals as the other rewrites' are. Only a plain function is
# renamed; a method's key is its receiver's.
RENAME_TAG = "rename"

# The renames of each pinned file, (old, new) in manifest order, recorded by
# `build` for the docstrings and `--fragments`.
FILE_RENAMES = {}

# What each fragment rewrite does, for the docstrings of a generated module.
REWRITE_DOCS = {
    CONST_LEN_TAG: "each package constant used as an array length written as its value",
    FIELD_QUAL_TAG: "the qualified type `field.Element` written `Element`",
    VAR_SPLIT_TAG: "each `var a, b T` written as one declaration per name",
    DROP_INCOMPARABLE_TAG: "Point's zero-size field `_ incomparable` and the declaration "
                           "`type incomparable [0]func()` removed",
    DEFINE_SPLIT_TAG: "each `a, b := e1, e2` written as one definition per name",
    VAR_DEFINE_TAG: "each `var x = e` written `x := e`",
    B_VAR_TAG: "the body, a `sync.Once` that sets the package variable, written as the "
               "return of that variable",
}


def rewrite_doc(tag, path, r=None, head=False):
    """REWRITE_DOCS[tag], for a function of the pinned file `path`: a file
    whose `field-qual` qualifier is not `field` names its own, and a rename
    names the functions it renames. For the record `r`, a rename names only
    those that apply to it: the function itself when it is the renamed one,
    and, for its body (not its `head`), each function whose calls it
    renamed."""
    if tag == RENAME_TAG:
        renames = FILE_RENAMES[path]
        if r is not None:
            own = r.fn.receiver == "-" and RENAME_TAG in r.sig_applied
            called = set() if head else {o for o, c in r.renamed if c}
            renames = [(o, n) for o, n in renames
                       if o in called or (own and o == r.fn.name)]
        return "; ".join("the function `%s` written `%s`, at its declaration and its calls "
                         "(its manifest `rename`)" % (o, n) for o, n in renames)
    rw = REWRITE_FILES.get(path)
    if tag == FIELD_QUAL_TAG and rw is not None and rw.get("funcs"):
        return ("each qualified type `%s.T` written `T`, and each call `%s.F(…)` of %s "
                "written `F(…)`" % (rw["qualifier"], rw["qualifier"],
                                    ", ".join("`%s`" % f for f in rw["funcs"])))
    if tag == FIELD_QUAL_TAG and rw is not None and rw["qualifier"] != "field":
        return "each qualified type `%s.T` written `T`" % rw["qualifier"]
    return REWRITE_DOCS[tag]


def field_qual(text, qualifier, names, where, funcs=()):
    """`text` with every `qualifier.N`, N in `names`, written `N`, and every
    `qualifier.F(`, F in `funcs`, written `F(` (see FIELD_QUAL_TAG), and
    whether anything changed. Any other selector on the qualifier, a name of
    `funcs` that is not called included, is refused, naming `where`."""
    data = text.encode("utf-8")
    toks = goscan.tokens(data)
    q = qualifier.encode("utf-8")
    cuts = []
    for k, t in enumerate(toks):
        if t.kind != "ident" or t.text != q:
            continue
        if k > 0 and toks[k - 1].kind == "punct" and toks[k - 1].text == b".":
            continue  # a field or method named like the qualifier
        if k + 1 < len(toks) and toks[k + 1].kind == "punct" and toks[k + 1].text == b".":
            adjacent = k + 2 < len(toks) and toks[k + 2].kind == "ident" \
                and t.end == toks[k + 1].start and toks[k + 1].end == toks[k + 2].start
            name = toks[k + 2].text.decode("utf-8") if adjacent else None
            if adjacent and name in names:
                cuts.append((t.start, toks[k + 1].end))
                continue
            if adjacent and name in funcs and k + 3 < len(toks) \
                    and toks[k + 3].kind == "punct" and toks[k + 3].text == b"(":
                cuts.append((t.start, toks[k + 1].end))
                continue
            sys.exit("normalize-go: %s: `%s.` before something other than %s is not rewritten "
                     "(%s)" % (where, qualifier,
                               ", ".join(list(names) + ["a call of %s" % f for f in funcs]),
                               FIELD_QUAL_TAG))
    if not cuts:
        return text, False
    out, prev = bytearray(), 0
    for s, e in cuts:
        out += data[prev:s]
        prev = e
    out += data[prev:]
    return out.decode("utf-8"), True


def var_split(text):
    """`text` with every `var a, b, c T` statement (several names, a type and
    no value) written as one declaration per name, each on its own line at
    the original indentation (see VAR_SPLIT_TAG), and whether anything
    changed. A statement starts at the start of the text, after a `;` or
    after a `{`, and ends at the first `;` or `}` outside brackets, or at the
    end of the text."""
    data = text.encode("utf-8")
    toks = goscan.tokens(data)
    cuts = []
    k = 0
    while k < len(toks):
        t = toks[k]
        starts = k == 0 or (toks[k - 1].kind == "punct" and toks[k - 1].text in (b";", b"{"))
        if not (starts and t.kind == "ident" and t.text == b"var"):
            k += 1
            continue
        names, j = [], k + 1
        while j < len(toks) and toks[j].kind == "ident":
            names.append(toks[j].text.decode("utf-8"))
            if j + 1 < len(toks) and toks[j + 1].kind == "punct" and toks[j + 1].text == b",":
                j += 2
            else:
                j += 1
                break
        end, depth, value = j, 0, False
        while end < len(toks):
            u = toks[end]
            if u.kind == "punct" and u.text in (b"(", b"["):
                depth += 1
            elif u.kind == "punct" and u.text in (b")", b"]"):
                depth -= 1
            elif depth == 0 and u.kind == "punct" and u.text in (b";", b"}", b"{"):
                if u.text == b"{" and len(names) >= 2:
                    sys.exit("normalize-go: var_split: `var %s` has a type with braces, which "
                             "this split does not read" % ", ".join(names))
                break
            elif depth == 0 and u.kind == "punct" and u.text == b"=":
                value = True
            end += 1
        if len(names) < 2 or value or end == j:
            k = end
            continue
        ty = data[toks[j].start:toks[end - 1].end].decode("utf-8")
        line_start = data.rfind(b"\n", 0, t.start) + 1
        indent = data[line_start:t.start].decode("utf-8")
        if indent.strip():
            sys.exit("normalize-go: var_split: `var %s` does not start its line" % ", ".join(names))
        new = (";\n" + indent).join("var %s %s" % (n, ty) for n in names)
        cuts.append((t.start, toks[end - 1].end, new))
        k = end
    if not cuts:
        return text, False
    out, prev = bytearray(), 0
    for s, e, new in cuts:
        out += data[prev:s] + new.encode("utf-8")
        prev = e
    out += data[prev:]
    return out.decode("utf-8"), True


def var_define(text):
    """`text` with every `var x = e` statement (one name, no type, one value)
    written `x := e` (see VAR_DEFINE_TAG), and whether anything changed. A
    statement starts at the start of the text, after a `;` or after a `{`.
    Only the tokens `var x =` change; the value is kept as it is."""
    data = text.encode("utf-8")
    toks = goscan.tokens(data)
    cuts = []
    for k, t in enumerate(toks):
        starts = k == 0 or (toks[k - 1].kind == "punct" and toks[k - 1].text in (b";", b"{"))
        if not (starts and t.kind == "ident" and t.text == b"var"):
            continue
        if k + 3 < len(toks) and toks[k + 1].kind == "ident" \
                and toks[k + 2].kind == "punct" and toks[k + 2].text == b"=" \
                and not (toks[k + 3].kind == "punct" and toks[k + 3].text == b"="
                         and toks[k + 3].start == toks[k + 2].end):
            name = toks[k + 1].text.decode("utf-8")
            if name == "_":
                sys.exit("normalize-go: var_define: `var _ = e` is not rewritten")
            cuts.append((t.start, toks[k + 2].end, "%s :=" % name))
    if not cuts:
        return text, False
    out, prev = bytearray(), 0
    for s, e, new in cuts:
        out += data[prev:s] + new.encode("utf-8")
        prev = e
    out += data[prev:]
    return out.decode("utf-8"), True


def define_split(text, head, where):
    """`text` with every `a, b := e1, e2` statement (two or more names, as
    many values) written as one definition per name, each on its own line at
    the original indentation (see DEFINE_SPLIT_TAG), and whether anything
    changed. A statement starts at the start of the text, after a `;` or
    after a `{`, and ends at the first `;` or `}` outside brackets, or at the
    end of the text. The statement is refused, naming `where`, when a value
    names a defined name, when a name is `_` or is defined twice, or when a
    defined name is an identifier of the head `head` or an identifier (not a
    selector's field or method) earlier in the body: in each case the split
    could read or define something other than what Go's statement does."""
    data = text.encode("utf-8")
    toks = goscan.tokens(data)
    head_names = {t.text.decode("utf-8") for t in goscan.tokens(head.encode("utf-8"))
                  if t.kind == "ident"}

    def is_p(t, s):
        return t.kind == "punct" and t.text == s

    cuts = []
    k = 0
    while k < len(toks):
        t = toks[k]
        starts = k == 0 or (toks[k - 1].kind == "punct" and toks[k - 1].text in (b";", b"{"))
        if not (starts and t.kind == "ident"):
            k += 1
            continue
        names, j = [], k
        while j < len(toks) and toks[j].kind == "ident":
            names.append(toks[j].text.decode("utf-8"))
            if j + 1 < len(toks) and is_p(toks[j + 1], b","):
                j += 2
            else:
                j += 1
                break
        # goscan reads `:=` as `:` and `=`, adjacent.
        if len(names) < 2 or j + 1 >= len(toks) or not is_p(toks[j], b":") \
                or not is_p(toks[j + 1], b"=") or toks[j].end != toks[j + 1].start:
            k += 1
            continue
        # The values: split at the commas outside brackets, up to the end of
        # the statement.
        values, start, end, depth = [], j + 2, j + 2, 0
        while end < len(toks):
            u = toks[end]
            if u.kind == "punct" and u.text in (b"(", b"[", b"{"):
                depth += 1
            elif u.kind == "punct" and u.text in (b")", b"]", b"}"):
                if depth == 0:
                    break
                depth -= 1
            elif depth == 0 and is_p(u, b";"):
                break
            elif depth == 0 and is_p(u, b","):
                values.append((start, end))
                start = end + 1
            end += 1
        values.append((start, end))
        if len(values) != len(names):
            k = end
            continue
        if any(s >= e for s, e in values):
            sys.exit("normalize-go: %s: define_split: `%s :=` has an empty value"
                     % (where, ", ".join(names)))
        if "_" in names or len(set(names)) != len(names):
            sys.exit("normalize-go: %s: define_split: `%s :=` defines `_` or a name twice"
                     % (where, ", ".join(names)))
        for s, e in values:
            for q in range(s, e):
                u = toks[q]
                if u.kind == "ident" and u.text.decode("utf-8") in names \
                        and not (q > 0 and is_p(toks[q - 1], b".")):
                    sys.exit("normalize-go: %s: define_split: a value of `%s :=` names %s"
                             % (where, ", ".join(names), u.text.decode("utf-8")))
        earlier = {toks[q].text.decode("utf-8") for q in range(k)
                   if toks[q].kind == "ident" and not (q > 0 and is_p(toks[q - 1], b"."))}
        clash = sorted((set(names) & head_names) | (set(names) & earlier))
        if clash:
            sys.exit("normalize-go: %s: define_split: `%s :=` defines %s, which is declared "
                     "or named before it" % (where, ", ".join(names), ", ".join(clash)))
        line_start = data.rfind(b"\n", 0, t.start) + 1
        indent = data[line_start:t.start].decode("utf-8")
        if indent.strip():
            sys.exit("normalize-go: %s: define_split: `%s :=` does not start its line"
                     % (where, ", ".join(names)))
        new = (";\n" + indent).join(
            "%s := %s" % (n, data[toks[s].start:toks[e - 1].end].decode("utf-8"))
            for n, (s, e) in zip(names, values))
        cuts.append((t.start, toks[end - 1].end, new))
        k = end
    if not cuts:
        return text, False
    out, prev = bytearray(), 0
    for s, e, new in cuts:
        out += data[prev:s] + new.encode("utf-8")
        prev = e
    out += data[prev:]
    return out.decode("utf-8"), True


def check_renames(pf, root, renames, listed=None):
    """Refuse the renames `renames` ({old: manifest.Rename}) of the package
    of the pinned file `pf` unless, in the Go files of its package's
    directory, comments aside, each old name occurs (with no `.` before it)
    exactly once for its declaration (after `func`), as the callee of a call
    `old(` in the body of a function `listed` names exactly `calls` times,
    and as such a callee in the body of any other function exactly
    `calls_unlisted` times, and nowhere else; and unless no new name occurs
    anywhere in the pinned Go tree (see RENAME_TAG). `listed` maps a file's
    base name to the (receiver, name) of its manifest functions; by default,
    those of `pf` alone."""
    if listed is None:
        listed = {os.path.basename(pf.path): {(fn.receiver, fn.name) for fn in pf.functions}}
    pkg_dir = os.path.dirname(os.path.join(root, pf.path))
    seen = {old: [0, 0, 0] for old in renames}  # declaration, listed calls, other calls
    for name in sorted(os.listdir(pkg_dir)):
        if not name.endswith(".go"):
            continue
        with open(os.path.join(pkg_dir, name), "rb") as f:
            data = f.read()
        toks = goscan.tokens(data)
        funcs = goscan.find_functions(data)
        for k, t in enumerate(toks):
            if t.kind != "ident" or t.text.decode("utf-8") not in seen \
                    or (k > 0 and toks[k - 1].kind == "punct" and toks[k - 1].text == b"."):
                continue
            old = t.text.decode("utf-8")
            if k > 0 and toks[k - 1].kind == "ident" and toks[k - 1].text == b"func":
                seen[old][0] += 1
                continue
            body = [d for d in funcs if d.body_start <= t.start < d.body_end]
            call = k + 1 < len(toks) and toks[k + 1].kind == "punct" and toks[k + 1].text == b"("
            if not body or not call:
                sys.exit("normalize-go: %s: rename of %s: %s names it other than as its "
                         "declaration or the callee of a call in a function body (%s)"
                         % (pf.path, old, name, RENAME_TAG))
            d = body[-1]
            seen[old][1 if (d.recv, d.name) in listed.get(name, set()) else 2] += 1
    for old, rn in renames.items():
        decl, calls, others = seen[old]
        if decl != 1 or calls != rn.calls or others != rn.calls_unlisted:
            sys.exit("normalize-go: %s: rename of %s: its package names it %d times (%d "
                     "declaration, %d calls in listed functions, %d in others); the manifest "
                     "wants its declaration and %d calls, and %d calls in functions it does "
                     "not list (%s)"
                     % (pf.path, old, decl + calls + others, decl, calls, others, rn.calls,
                        rn.calls_unlisted, RENAME_TAG))
    tree = os.path.join(root, os.path.dirname(os.path.dirname(pf.path)))
    for dirpath, _dirs, files in os.walk(tree):
        for name in sorted(files):
            if not name.endswith(".go"):
                continue
            with open(os.path.join(dirpath, name), "rb") as f:
                data = f.read()
            for old, rn in renames.items():
                if rn.to.encode("utf-8") in data:
                    sys.exit("normalize-go: %s: rename of %s: the new name %s occurs in %s (%s)"
                             % (pf.path, old, rn.to, os.path.join(dirpath, name), RENAME_TAG))


def rename_calls(text, renames, where):
    """`text` with every call `old(` (no `.` before `old`) of a function in
    `renames` ({old: new}) written `new(`, and the number of calls renamed,
    per old name. Any other use of an old name is refused, naming `where`."""
    data = text.encode("utf-8")
    toks = goscan.tokens(data)
    cuts, counts = [], {old: 0 for old in renames}
    for k, t in enumerate(toks):
        if t.kind != "ident" or t.text.decode("utf-8") not in renames:
            continue
        if k > 0 and toks[k - 1].kind == "punct" and toks[k - 1].text == b".":
            continue  # a field or method named like it
        old = t.text.decode("utf-8")
        if k + 1 < len(toks) and toks[k + 1].kind == "punct" and toks[k + 1].text == b"(":
            cuts.append((t.start, t.end, renames[old]))
            counts[old] += 1
        else:
            sys.exit("normalize-go: %s: %s used other than as the callee of a call is not "
                     "renamed (%s)" % (where, old, RENAME_TAG))
    out, prev = bytearray(), 0
    for st, en, new in cuts:
        out += data[prev:st] + new.encode("utf-8")
        prev = en
    out += data[prev:]
    return out.decode("utf-8"), counts


def rename_head(sig, old, new, where):
    """The head `sig` of the function `old`, which must start `func old(`,
    written with the name `new` (see RENAME_TAG)."""
    pat = "func %s(" % old
    if not sig.startswith(pat):
        sys.exit("normalize-go: %s: the head does not start %r (%s)" % (where, pat, RENAME_TAG))
    return "func %s(" % new + sig[len(pat):]


def drop_incomparable(decls, struct, field, ftype):
    """The normalized type declarations `decls` with the zero-size field
    `field ftype` removed from `struct` and the declaration of `ftype`
    removed (see DROP_INCOMPARABLE_TAG), and whether anything changed. The
    declaration of `ftype` must be `[0]…` (zero size), and nothing else may
    name `ftype`."""
    out, changed = [], False
    prefix = "type %s " % ftype
    for d in decls:
        if d.startswith(prefix):
            if not d[len(prefix):].startswith("[0]"):
                sys.exit("normalize-go: drop_incomparable: %r is not a zero-size type" % d)
            changed = True
            continue
        if d.startswith("type %s struct { " % struct):
            item = "%s %s; " % (field, ftype)
            if d.count(item) != 1:
                sys.exit("normalize-go: drop_incomparable: %r has no field %r" % (d, item))
            d = d.replace(item, "")
            changed = True
        out.append(d)
    for d in out:
        if any(t.kind == "ident" and t.text.decode("utf-8") == ftype
               for t in goscan.tokens(d.encode("utf-8"))):
            sys.exit("normalize-go: drop_incomparable: %r still names %s" % (d, ftype))
    return out, changed


# Variadic functions and their calls. A head `f(xs ...T)` parses, marked
# `SSig.variadic`. Lowering reads the mark: `Go.pkgOf` lists the package's
# variadic functions (`Pkg.variadic`), and a call of one passes its trailing
# arguments as one fresh slice literal, as Go does (`Lower.callArgsP`). A
# call that lowering did not know to be variadic would instead bind `xs` to
# its argument itself, which is not Go's call and need not be refused (the
# evaluator binds a parameter at the value's type, so for `f(xs ...[N]T)` a
# `range xs` would run over the elements of `a`). So no whole or link
# function may be variadic or call a variadic function of its package
# (`variadic_tripwire`, run by `--emit` and `--check`), except one named
# here by its key in the set's format, `file\treceiver\tname`: a variadic
# function whose signature goes into the package's `Pkg` with the rest, and
# whose calls the lowering tests cover (Tests/Lower.lean, "The edwards25519
# points"). Adding to it is a deliberate act. gcm's `ghash(out, H *[16]byte,
# inputs ...[]byte)`, called by `deriveCounterGeneric` and `gcmAuthGeneric`
# with its trailing arguments, is the second.
VARIADIC_LOWERED = frozenset({"fips140/edwards25519/edwards25519.go\t-\tcheckInitialized",
                              "fips140/aes/gcm/ghash.go\t-\tghash"})


def head_is_variadic(head):
    """Does the normalized or original head `head` (from `func` to the
    body's `{`) declare a variadic parameter, `...T`?"""
    toks = goscan.tokens(head.encode("utf-8"))
    return any(toks[k].kind == "punct" and toks[k].text == b"."
               and toks[k + 1].text == b"." and toks[k + 2].text == b"."
               and toks[k].end == toks[k + 1].start and toks[k + 1].end == toks[k + 2].start
               for k in range(len(toks) - 2))


def variadic_offenders(funcs, allowed=None):
    """[(key, why)] for each function of `funcs` that is translated whole
    (whole or link) and is variadic itself or calls, by name, a variadic
    function of the same package, unless the variadic function is in
    `allowed` (VARIADIC_LOWERED). `funcs` is a list of dicts with keys
    `key` (file\treceiver\tname), `package`, `name`, `receiver`, `whole`,
    `head` and `body`, covering every function of the packages concerned.
    A plain function is called as `name(`, a method as `.name(`."""
    if allowed is None:
        allowed = VARIADIC_LOWERED
    variadic = [f for f in funcs if head_is_variadic(f["head"]) and f["key"] not in allowed]
    out = []
    for f in funcs:
        if not f["whole"]:
            continue
        if f in variadic:
            out.append((f["key"], "its head is variadic"))
        toks = goscan.tokens(f["body"].encode("utf-8"))
        for k in range(len(toks) - 1):
            t, nxt = toks[k], toks[k + 1]
            if t.kind != "ident" or nxt.kind != "punct" or nxt.text != b"(":
                continue
            method = k > 0 and toks[k - 1].kind == "punct" and toks[k - 1].text == b"."
            for g in variadic:
                if g["package"] == f["package"] and g["name"] == t.text.decode("utf-8") \
                        and (g["receiver"] != "-") == method:
                    why = "it calls the variadic %s" % g["key"].replace("\t", " ")
                    if (f["key"], why) not in out:
                        out.append((f["key"], why))
    return out


def variadic_tripwire(built, root):
    """Refuse (exit) when a whole or link function of `built` is variadic or
    calls, by name, a variadic function of its own package (see
    VARIADIC_LOWERED and `variadic_offenders`). Every function of every file
    in `built` (the manifest's files, which generate a module) is read,
    listed in the manifest or not; a pinned file that no manifest entry
    names is not read. A call of another package's variadic function is not
    matched here: lowering refuses it, as the package table has no entry for
    a variadic function (`extTableOf`)."""
    funcs = []
    for pf, records in built:
        data = read_pinned(pf, root).encode("utf-8")
        whole = {r.fn.key for r in records if r.whole}
        for d in goscan.find_functions(data):
            key = d.name if d.recv == "-" else "%s.%s" % (d.recv, d.name)
            funcs.append({"key": "%s\t%s\t%s" % (pf.set_path, d.recv, d.name),
                          "package": pf.package, "name": d.name, "receiver": d.recv,
                          "whole": key in whole,
                          "head": data[d.func_offset:d.body_start - 1].decode("utf-8"),
                          "body": data[d.body_start:d.body_end].decode("utf-8")})
    variadic_refuse(funcs)


def variadic_refuse(funcs):
    """Exit, naming each one, when `variadic_offenders(funcs)` is not empty."""
    bad = variadic_offenders(funcs)
    if bad:
        sys.exit("normalize-go: a whole or link function may not be variadic or call a variadic "
                 "function until lowering packs the trailing arguments into a slice "
                 "(VARIADIC_LOWERED in tools/normalize-go.py):\n"
                 + "\n".join("  %s: %s" % (k.replace("\t", " "), why) for k, why in bad))


def link_records(group):
    """[(pf, record)] of the link functions of `group`, in manifest order."""
    return [(pf, r) for pf, records in group for r in records if r.link]


def group_link(group, key):
    """The value of the file key `key` (`link_name` or `link_imports`) for the
    package of `group`: the files that set it must agree."""
    vals = {repr(getattr(pf, key)) for pf, _rs in group if getattr(pf, key) is not None}
    if len(vals) > 1:
        sys.exit("normalize-go: package %s: its files disagree on %s" % (group[0][0].package, key))
    for pf, _rs in group:
        if getattr(pf, key) is not None:
            return getattr(pf, key)
    return None


# The packages a `link_imports` list may name that no pinned file derives: a
# package whose functions are DECLARED, written by hand in a module of their
# own and counted in `DECLARED_COUNT` in tools/check-axioms.sh. Each maps to
# that module and to its package table (`Go.PkgTable`), which the link
# section appends to the derived packages' tables. `fips140` is
# `RecordApproved`, the FIPS service indicator, a no-op on the functional
# state (GoFips140Lean/Phase2/Indicator.lean). Adding to this map must be a
# deliberate edit.
DECLARED_LINK_PKGS = {
    "fips140": {"module": "GoFips140Lean.Phase2.Indicator",
                "table": "Go.Phase2.Indicator.fips140Imports"},
}

# The same, for one importing package only, by its package path: a name of
# its `link_imports` that, for it alone, is a declared package instead of
# the derived one of that `link_name`. aes/gcm calls `subtle.XORBytes`,
# whose declared stand-in (GoFips140Lean/Phase2/XorBytes.lean) is in the
# package table `subtleXorImports` with the derived `ConstantTimeCompare`;
# every other importer of `subtle` keeps the derived package's table.
# Adding to this map must be a deliberate edit.
DECLARED_LINK_PKGS_FOR = {
    "aes/gcm": {"subtle": {"module": "GoFips140Lean.Phase2.XorBytes",
                           "table": "Go.Phase2.XorBytes.subtleXorImports"}},
}

# The link functions of a named package that an importer's package table
# (`<pkg>LinkImports`) lists only when the importer's link functions call
# them, `p.F(`; every other link function of the package is listed for
# every importer, called or not. `byteorder.BEUint64`, which only aes/gcm
# calls, so that the other importers' tables are what they were. Adding to
# this map must be a deliberate edit.
LINK_IMPORT_ON_CALL = {"byteorder": frozenset({"BEUint64"})}


def declared_link_pkg(group, n):
    """The DECLARED_LINK_PKGS_FOR or DECLARED_LINK_PKGS entry for the name
    `n` of `group`'s `link_imports`, or None for a derived package."""
    return DECLARED_LINK_PKGS_FOR.get(group[0][0].package, {}).get(n) \
        or DECLARED_LINK_PKGS.get(n)


def link_calls(group, pkg, name):
    """Does a link function of `group` call `pkg.name(`?"""
    for _pf, r in link_records(group):
        toks = goscan.tokens(r.frag.encode("utf-8"))
        for k in range(len(toks) - 3):
            if toks[k].kind == "ident" and toks[k].text.decode("utf-8") == pkg \
                    and toks[k + 1].text == b"." and toks[k + 2].kind == "ident" \
                    and toks[k + 2].text.decode("utf-8") == name and toks[k + 3].text == b"(":
                return True
    return False


def import_prefixes(group, n):
    """The prefixes of the link functions of the named package `n` that
    `group`'s package table lists (see LINK_IMPORT_ON_CALL)."""
    on_call = LINK_IMPORT_ON_CALL.get(n, frozenset())
    return [p for name, p in LINK_PKGS[n]["names"]
            if name not in on_call or link_calls(group, n, name)]


def read_only_fns(group):
    """[(name as called, the Lean constant of its lowered body, own record or
    None)] for `group`'s `read_only` list. A qualified name `p.F` is a link
    function of a derived package of its `link_imports`, given by its
    `<namespace>.<prefix>Fn`. An unqualified name is a link function of the
    package itself, called by that name (a plain function, not renamed); its
    body for the list is lowered in the link section before the package,
    against the package without the list, as `<pkg>LinkReadOnly<Prefix>Fn`
    (`emit_link_fns`), and a `#guard` holds it equal to its `<prefix>Fn`. Any
    other name is refused."""
    out = []
    for t in group_link(group, "read_only") or []:
        n, _, name = t.partition(".")
        if not name:
            own = [r for _pf, r in link_records(group)
                   if r.fn.receiver == "-" and r.fn.name == t and r.fn.rename is None]
            if len(own) != 1:
                sys.exit("normalize-go: package %s: read_only names %r, which is not a link "
                         "function of the package" % (group[0][0].package, t))
            out.append((t, "%sLinkReadOnly%sFn" % (decl_prefix(group[0][0].package),
                                                   cap_first(own[0].fn.prefix)), own[0]))
            continue
        if declared_link_pkg(group, n) is not None or n not in LINK_PKGS:
            sys.exit("normalize-go: package %s: read_only names %r, which is not a function of "
                     "a derived package" % (group[0][0].package, t))
        found = [p for f, p in LINK_PKGS[n]["names"] if f == name]
        if len(found) != 1:
            sys.exit("normalize-go: package %s: read_only names %r, which is not a link function "
                     "of %s" % (group[0][0].package, t, n))
        out.append((t, "%s.%sFn" % (LINK_PKGS[n]["namespace"], found[0]), None))
    return out


def link_import_modules(group):
    """The generated modules of the packages `group`'s link functions call
    into, for the module's imports (and the declared packages' modules)."""
    out = []
    for n in group_link(group, "link_imports") or []:
        if declared_link_pkg(group, n) is not None:
            out.append(declared_link_pkg(group, n)["module"])
            continue
        if n not in LINK_PKGS:
            sys.exit("normalize-go: package %s: link_imports names %r, which no file's link_name is"
                     % (group[0][0].package, n))
        out.append(LINK_PKGS[n]["module"])
    return out


def link_callees(group):
    """[(pf, record)] of the whole functions of `group` (not link functions)
    whose name a link function's body names: the callees whose signatures
    the link section's tables hold."""
    names = set()
    for _pf, r in link_records(group):
        if r.frag:
            names |= {t.text.decode("utf-8") for t in goscan.tokens(r.frag.encode("utf-8"))
                      if t.kind == "ident"}
    return [(pf, r) for pf, records in group for r in records
            if r.whole and not r.link and r.fn.name in names and r.sig_src is not None]


LINK_SECTION = '''
/-! ## Linked functions

  Each link function (the manifest's `link` lists), translated whole with
  its signature by `Go.lowerProgFn` into a `Go.GoFunc`, `<prefix>Fn`, for a
  program linked from several packages (`Go.linkFuncs`), against:

  * the package's type table, `%(pre)sLinkTypeTable`;
  * the signature table `%(pre)sLinkSigTable`, from the link functions'
    signatures and those of the package's whole functions that they call
    by name (`link_callees` in tools/normalize-go.py);
  * the package `%(pre)sLinkPkg`: `Go.pkgOfd` over the same
    signatures and the package-level declarations `%(pre)sLinkDecls`
    that the package's whole and link functions use.%(named)s%(imports)s

  This section has its own tables, so the whole functions above it and the
  programs built from them do not change. `%(pre)sLinkGlobals` is the
  package's variables with their initialisers, in declaration order. Each
  `<prefix>Fn` is `Go.loweredProgFn …`, with the proof that `lowerProgFn`
  succeeds checked `by decide +kernel`.
-/'''


def link_decls(group, root):
    """The package-level declarations of `group` that its whole and link
    functions use (see `prog_decls`), for the link section; `[]` when the
    package is not a program package and its link functions use none. For
    a package whose link functions are linked `link_with` another, the
    declarations are its whole functions' only: the package variables its
    link functions read are typed in the link section instead (see
    `link_vars`)."""
    return prog_decls(group, root, with_link=not group_link(group, "link_with")
                      or is_linked_prog(group))[0]


def emit_link_fns(group):
    """The `## Linked functions` section of a module (see LINK_SECTION)."""
    links = link_records(group)
    if not links:
        return []
    if group_link(group, "link_with") and not is_linked_prog(group):
        return emit_link_with_fns(group)
    pf0 = group[0][0]
    pre = decl_prefix(pf0.package)
    name = group_link(group, "link_name")
    linked = is_linked_prog(group)
    withs = link_with_pkgs(group) if linked else []
    ro = read_only_fns(group)
    imports = group_link(group, "link_imports") or []
    named = ("\n    It is named `%s` (`Go.Pkg.withName`), so its functions call one\n"
             "    another by their qualified names, as linking keys them." % name) if name else \
        ("\n    It has no name, so its functions keep their unqualified names and\n"
         "    join the package's program table as they are.")
    imp = ("\n    It calls into %s, through `%sLinkImports`."
           % (", ".join("`%s`" % n for n in imports), pre)) if imports else ""
    if linked:
        named = ("\n    It has no name, so its functions keep their unqualified names, and\n"
                 "    it is linked with %s under unqualified names (`link_with`): the\n"
                 "    signature table also holds the signatures of the functions of\n"
                 "    %s that the link functions call (`linked_callees` in\n"
                 "    tools/normalize-go.py), and the type table is the one above, from\n"
                 "    `%sProgTypes`."
                 % tuple([", ".join("`%s`" % p["package"] for p in withs)] * 2 + [pre]))
    if ro:
        imp += ("\n    Lowering is given %s as read-only, each with its lowered body\n"
                "    (`Go.Pkg.withReadOnly`); the `#guard` below checks each body is\n"
                "    read-only (`Go.Analysis.readOnly`), as lowering does."
                % ", ".join("`%s`" % t for t, _f, _r in ro))
    if any(r is not None for _t, _f, r in ro):
        imp += ("\n    A function of the package in that list is lowered first, against\n"
                "    the package without the list (`%sLinkPkgBase`), as\n"
                "    `%sLinkReadOnly<Prefix>Fn`; a `#guard` after its `<prefix>Fn`\n"
                "    holds the two equal." % (pre, pre))
    out = [LINK_SECTION % {"pre": pre, "named": named, "imports": imp}, ""]
    has_types = is_decl_package(group)
    out.append("/-- The package's type table%s. -/"
               % (" (the one above)" if has_types else ": empty, as the package declares no types"))
    out.append("def %sLinkTypeTable : Go.TypeTable := %s"
               % (pre, "%sTypeTable" % pre if has_types else "[]"))
    sigs = ["%sSig" % r.fn.prefix for _pf, r in links] + \
        ["%sSig" % r.fn.prefix for _pf, r in link_callees(group)] + \
        ["%s.%sSig" % (p["namespace"], r.fn.prefix) for p, r in linked_callees(group)]
    sig_list = "    [ " + "\n    , ".join(sigs) + " ]"
    out.append("")
    out.extend(guard_ok("Go.sigTable %sLinkTypeTable\n%s" % (pre, sig_list)))
    out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
    out.append("/-- The link functions' signature table, with the whole functions they call. -/")
    out.append("def %sLinkSigTable : Go.SigTable :=" % pre)
    out.append("  Go.sigTabled %sLinkTypeTable" % pre)
    out.append(sig_list)
    out.append("    (by decide)")
    decls = link_decls(group, ROOT)
    out.append("")
    out.append("/-- The %d package-level declarations the whole and link functions use,"
               % len(decls))
    out.append("    normalized as `%sDeclsSrc` is, and joined with `; `. -/" % pre
               if is_prog_package(group) else
               "    normalized by `decl_text`, each `var x = e` written `x := e`. -/")
    out.append("def %sLinkDeclsSrc : String :=" % pre)
    out.append("  " + lean_str("; ".join(decls)))
    out.append("")
    if decls:
        # Elaborating the parsed declarations recurses through them; aes's
        # eleven tables (2,576 elements) exceed the default limit (measured).
        out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
        out.append("/-- The package-level declarations, parsed by the `go` grammar. -/")
        out.append("def %sLinkDecls : List Go.Surface.SStmt :=" % pre)
        out.append("  fromExternal go " + lean_str("; ".join(decls)))
    else:
        out.append("/-- No whole or link function uses a package-level declaration. -/")
        out.append("def %sLinkDecls : List Go.Surface.SStmt := []" % pre)
    out.append("")
    if imports:
        items = []
        for n in imports:
            if declared_link_pkg(group, n) is not None:
                continue
            lp = LINK_PKGS[n]
            out.extend(guard_ok("Go.extTable %s.%sLinkTypeTable\n      [ %s ]"
                                % (lp["namespace"], lp["pre"],
                                   "\n      , ".join("%s.%sSig" % (lp["namespace"], p)
                                                     for p in import_prefixes(group, n)))))
        out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
        out.append("/-- The packages the link functions call into, each with its link functions'")
        out.append("    parameter and result types. -/")
        out.append("def %sLinkImports : Go.PkgTable :=" % pre)
        for n in imports:
            if declared_link_pkg(group, n) is not None:
                continue
            lp = LINK_PKGS[n]
            items.append('("%s", Go.extTabled %s.%sLinkTypeTable\n      [ %s ]\n      (by decide))'
                         % (n, lp["namespace"], lp["pre"],
                            "\n      , ".join("%s.%sSig" % (lp["namespace"], p)
                                               for p in import_prefixes(group, n))))
        declared = [declared_link_pkg(group, n)["table"] for n in imports
                    if declared_link_pkg(group, n) is not None]
        line = "  [ " + "\n  , ".join(items) + " ]" if items else "  []"
        for t in declared:
            line += "\n  ++ %s" % t
        out.append(line)
        out.append("")
    out.extend(guard_ok("Go.pkgOf %sLinkTypeTable\n%s\n    %sLinkDecls" % (pre, sig_list, pre)))
    out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
    out.append("/-- The package of the link functions. -/")
    out.append("def %sLinkPkg : Go.Pkg :=" % pre)
    body = "Go.pkgOfd %sLinkTypeTable\n%s\n    %sLinkDecls (by decide)" % (pre, sig_list, pre)
    if pf0.package in TYPED_PKGS:
        body = "(%s).withTypes %s%s" % (body, pre, "ProgTypes" if linked else "Types")
    if imports:
        body = "(%s).withImports %sLinkImports" % (body, pre)
    if ro and any(r is not None for _t, _f, r in ro):
        if name:
            sys.exit("normalize-go: package %s: a read_only function of a named package"
                     % pf0.package)
        # The package without its read-only list, against which the
        # package's own read-only functions are lowered first.
        del out[-2:]  # the docstring and head of `<pkg>LinkPkg`, written below
        out.append("/-- The package of the link functions, before its read-only list. -/")
        out.append("def %sLinkPkgBase : Go.Pkg :=" % pre)
        out.append("  " + body)
        for t, f, r in ro:
            if r is None:
                continue
            args = "%sLinkPkgBase %sLinkTypeTable %sLinkSigTable %sSig %sSurface" % (
                pre, pre, pre, r.fn.prefix, r.fn.prefix)
            out.append("")
            out.append("-- `Go.lowerProgFn` accepts `%s` against the package without its" % t)
            out.append("-- read-only list.")
            out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
            out.append("#guard (Go.lowerProgFn %s).isOk" % args)
            out.append("")
            out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
            out.append("set_option maxHeartbeats %d in" % FN_MAX_HEARTBEATS)
            out.append("/-- `%s`, lowered against the package without its read-only list, for"
                       % t)
            out.append("    that list. -/")
            out.append("def %s : Go.GoFunc :=" % f)
            out.append("  Go.loweredProgFn %s (by decide +kernel)" % args)
        out.append("")
        out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
        out.append("/-- The package of the link functions. -/")
        out.append("def %sLinkPkg : Go.Pkg :=" % pre)
        body = "%sLinkPkgBase" % pre
    if ro:
        body = "(%s).withReadOnly\n    [ %s ]" % (body, "\n    , ".join(
            '("%s", %s)' % (t, f) for t, f, _r in ro))
    if name:
        body = "(%s).withName \"%s\"" % (body, name)
    out.append("  " + body)
    out.append("")
    for t, f, _r in ro:
        out.append("-- `%s`'s lowered body, which lowering is given as read-only, is" % t)
        out.append("-- read-only.")
        out.append("#guard Go.Analysis.readOnly %s" % f)
        out.append("")
    if linked:
        out.append("-- The package's variadic functions are exactly those whose signature in the")
        out.append("-- list both tables are built from is variadic.")
        out.append("#guard (%s).filterMap" % sig_list.strip())
        out.append("  (fun s => if s.variadic then (Go.Lower.sigKey s).toOption else none) =")
        out.append("  %sLinkPkg.variadic" % pre)
        out.append("")
    out.append("/-- The package variables with their initialisers, in declaration order. -/")
    out.append("def %sLinkGlobals : List (String × Go.GoExpr) := %sLinkPkg.inits" % (pre, pre))
    for pf, r in links:
        n = stmt_count(r.frag)
        if n > FN_DECIDE_MAX_STMTS:
            sys.exit("normalize-go: %s: %s: a link function is longer than FN_DECIDE_MAX_STMTS"
                     % (pf0.package, r.fn.key))
        args = "%sLinkPkg %sLinkTypeTable %sLinkSigTable %sSig %sSurface" % (
            pre, pre, pre, r.fn.prefix, r.fn.prefix)
        out.append("")
        out.extend(guard_ok("Go.lowerProgFn %s" % args))
        out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
        out.append("set_option maxHeartbeats %d in" % FN_MAX_HEARTBEATS)
        out.append("/-- `%s` (%s), translated whole by `Go.lowerProgFn` for linking: %d statement%s"
                   % (r.fn.key, os.path.basename(pf.path), n, "" if n == 1 else "s"))
        out.append("    in the source body. -/")
        out.append("def %sFn : Go.GoFunc :=" % r.fn.prefix)
        out.append("  Go.loweredProgFn %s (by decide +kernel)" % args)
        for t, f, own in ro:
            if own is r:
                out.append("")
                out.append("-- The body lowering is given as read-only for `%s` is `%sFn`'s:"
                           % (t, r.fn.prefix))
                out.append("-- the package's read-only list does not change its translation.")
                out.append("#guard %sFn.params == %s.params && %sFn.body == %s.body"
                           % (r.fn.prefix, f, r.fn.prefix, f))
    return out


# ---------------------------------------------------------------------------
# Link functions linked WITH another package (`link_with`): the edwards25519
# point functions, which call the field's methods under their unqualified
# names, `v.X.Multiply(…)` being `Element.Multiply`. Their link section reads
# the other package's type declarations and the signatures of the functions
# they call, from its generated module, which the module imports.

# Set by `emit_outs`: for each package without a `link_name` that has whole
# or link functions, its generated module, namespace, declaration prefix and
# records, for a package that names it under `link_with`.
UNQUAL_PKGS = {}

# The name, in `--fragments` and the AST table's type-declaration tables, of
# the entry for a `link_with` package's link files' own type declarations
# (`<pkg>LinkOwnTypes`): the package path and this suffix.
LINK_TYPES_SUFFIX = "#link"

LINK_WITH_SECTION = '''
/-! ## Linked functions

  Each link function (the manifest's `link` list), translated whole with its
  signature by `Go.lowerProgFn` into a `Go.GoFunc`, `<prefix>Fn`, as one
  linked set with the functions of %(with)s, all under their unqualified
  names (`link_with` in tools/manifest.toml): a method is keyed by its
  receiver's type, so `v.X.Multiply(…)` calls `Element.Multiply`. Against:

  * the type declarations `%(pre)sLinkTypes`: those of %(with)s and the
    link files' own, `%(pre)sLinkOwnTypes` (below, normalized as the other
    type declarations are, with the rewrites named there). The one list
    gives both the type table `%(pre)sLinkTypeTable` and the declarations
    the package is given as written (`Go.Pkg.withTypes`), so the two cannot
    disagree;
  * the signatures `%(pre)sLinkSigs`: the link functions' and those of the
    functions of %(with)s that they call by name (`link_with_callees` in
    tools/normalize-go.py). The one list gives both the signature table
    `%(pre)sLinkSigTable` and the package `%(pre)sLinkPkg`, and the
    `#guard` below holds the package's variadic functions to the variadic
    signatures of that list;
  * the package `%(pre)sLinkPkg`: `Go.pkgOfd` over those signatures and no
    declarations, with its types as written, its struct locals whose
    address is taken on the heap (`Go.Pkg.withHeapStructs`), and the
    package variables the link functions read, typed by
    `%(pre)sLinkVarTypes`.

  The package variables are declared with initialisers that call functions
  outside this translation (`SetBytes`), so their declarations are not
  translated. `%(pre)sLinkVarsSrc` holds them, normalized by `decl_text`
  with the file's rewrites; `%(pre)sLinkVarTypes` gives each the type `*T`
  of its initialiser `new(T).M(…)`, and the normalizer holds `M`'s head in
  the pinned files to returning `*T` first (`link_vars`). The bytes each
  `SetBytes` decodes are copied below from the pinned file, token by token
  (`%(pre)sLink<Name>Bytes`), and an initialiser that calls a translated
  function is given as the statement `return e`
  (`%(pre)sLink<Name>InitSurface`). The values are generated from Go in
  GoFips140Lean/Phase1/PointVars.lean and checked against these bytes and
  initialisers by Tests/PointVars.lean.

  This section has its own tables, so the whole functions above it and the
  programs built from them do not change. Each `<prefix>Fn` is
  `Go.loweredProgFn …`, with the proof that `lowerProgFn` succeeds checked
  `by decide +kernel`.
-/'''

LINK_SET_SECTION = '''
/-! ## Linked functions

  The link functions (the manifest's `link` lists) make several linked
  sets, %(sets)s, one per file's `link_set` (tools/manifest.toml): each is
  one program with the functions of %(with)s, all under their unqualified
  names, so `t0.Mul(x, t0)` calls the set's own Element's `Mul`. Each link
  function is translated whole with its signature by `Go.lowerProgFn` into
  a `Go.GoFunc`, `<prefix>Fn`, in its set's subsection below, against that
  set's declarations, named `%(pre)s<Set>Link…`:

  * the type declarations `…LinkTypes`: those of %(with)s, then the
    package's own (`%(pre)sTypes`, above). The one list gives both the type
    table `…LinkTypeTable` and the declarations the package is given as
    written (`Go.Pkg.withTypes`), so the two cannot disagree;
  * the signatures `…LinkSigs`: the set's link functions' and those of the
    methods of %(with)s that they call by name on a type they name
    (`link_with_callees` in tools/normalize-go.py). The one list gives both
    the signature table `…LinkSigTable` and the package `…LinkPkg`, and
    the `#guard` below each holds the package's variadic functions to the
    variadic signatures of that list;
  * the package `…LinkPkg`: `Go.pkgOfd` over those signatures and no
    declarations, with its types as written, its struct locals whose
    address is taken on the heap (`Go.Pkg.withHeapStructs`), and the
    package variables the set's link functions read, typed by
    `…LinkVarTypes`.

  A package variable declared `var x *T`, with no initialiser, is set by
  the `sync.Once` in the body of a function that the rewrite `b-var`
  replaces with `return x`: `x, _ = new(T).SetBytes([]byte{…})`. Its bytes
  are copied below from that body in the pinned file, token by token
  (`…Link<Name>Bytes`), and the normalizer holds `SetBytes`'s head in the
  pinned files to returning `(*T, error)` (`link_vars`). The values are
  generated from Go in GoFips140Lean/Phase1/NistecVars.lean and checked
  against these bytes by Tests/NistecVars.lean.

  Each set has its own tables, so the whole functions above and the
  programs built from them do not change. Each `<prefix>Fn` is
  `Go.loweredProgFn …`, with the proof that `lowerProgFn` succeeds checked
  `by decide +kernel`.
-/'''


def link_with_pkgs(group):
    """The `UNQUAL_PKGS` entries of the packages `group` names under
    `link_with`, in order."""
    out = []
    for n in group_link(group, "link_with") or []:
        if n not in UNQUAL_PKGS:
            sys.exit("normalize-go: package %s: link_with names %r, which is not a package "
                     "without a link_name that has whole or link functions"
                     % (group[0][0].package, n))
        out.append(UNQUAL_PKGS[n])
    return out


def link_with_modules(group):
    """The generated modules of the packages `group` is linked with."""
    return [p["module"] for p in link_with_pkgs(group)]


def link_files(group):
    """The files of `group` that have link functions."""
    return [pf for pf, _records in group if pf.link]


def link_sets(group):
    """[(set, files)] for the linked sets of a package whose link functions
    are linked `link_with` another: `[(None, group)]` when no file names a
    `link_set` (the whole package is one set, as for edwards25519), and
    otherwise one entry per `link_set`, in manifest order, holding the
    (pf, records) of the files that name it. Every link file must then name
    one; a file with no link function belongs to no set."""
    names = [pf.link_set for pf in link_files(group)]
    if all(n is None for n in names):
        return [(None, group)]
    if any(n is None for n in names):
        sys.exit("normalize-go: package %s: some link files name a link_set and some do not"
                 % group[0][0].package)
    sets = {}
    for pf, records in group:
        if pf.link:
            sets.setdefault(pf.link_set, []).append((pf, records))
    return list(sets.items())


def has_link_sets(group):
    """Does the package of `group` make several linked sets (`link_sets`)?
    Their type declarations are the package's own (`<pkg>Types`), so the
    package has no `<pkg>LinkOwnTypes` entry."""
    return link_sets(group)[0][0] is not None


def link_files_rewrite(lfs, root):
    """The one declaration rewrite (`REWRITE_FILES`) of the link files `lfs`,
    or None, for the `#link` entry of `--fragments`: go-oracle reads every
    file of the entry with the entry's rewrites made. The files that have a
    rewrite must have the same one; a file with none (tables.go) is read
    with it too, so it must be one the rewrite leaves unchanged: no
    `<qualifier>.` in it, and no declaration, alone or in a `type ( … )`
    group (`declared_type_names`), of the type or struct the zero-size
    field removal names. A file it would change is refused here,
    and a change missed here would make go-oracle's rendering differ from
    the normalized text, which fails the check."""
    rws = [REWRITE_FILES.get(q.path) for q in lfs]
    some = [rw for rw in rws if rw is not None]
    if any(rw != some[0] for rw in some):
        sys.exit("normalize-go: the link files %s have different rewrites"
                 % ", ".join(q.path for q in lfs))
    if not some:
        return None
    rw = some[0]
    for q, r in zip(lfs, rws):
        if r is not None:
            continue
        toks = goscan.tokens(read_pinned(q, root).encode("utf-8"))
        for a, b in zip(toks, toks[1:]):
            if a.kind == "ident" and a.text.decode("utf-8") == rw["qualifier"] and \
                    b.kind == "punct" and b.text == b".":
                sys.exit("normalize-go: %s: a link file with no rewrite uses the qualifier %s, "
                         "which the other link files' rewrite removes" % (q.path, rw["qualifier"]))
        for name in declared_type_names(toks):
            if rw.get("incomparable") and name in (rw["incomparable"][0], rw["incomparable"][2]):
                sys.exit("normalize-go: %s: a link file with no rewrite declares %s, which the "
                         "other link files' rewrite changes" % (q.path, name))
    return rw


def declared_type_names(toks):
    """The names the type declarations among the tokens `toks` declare, both
    `type T …` and each spec of a group `type ( T …; U … )`: in a group, a
    name is the first token of a spec, at the group's own depth, after the
    `(`, a `;`, or a newline."""
    names = []
    for k, t in enumerate(toks[:-1]):
        if not (t.kind == "ident" and t.text == b"type"):
            continue
        b = toks[k + 1]
        if b.kind == "ident":
            names.append(b.text.decode("utf-8"))
            continue
        if not (b.kind == "punct" and b.text == b"("):
            continue
        depth, start = 0, True
        for c in toks[k + 2:]:
            if c.kind == "punct" and c.text in (b"(", b"[", b"{"):
                depth, start = depth + 1, False
                continue
            if c.kind == "punct" and c.text in (b")", b"]", b"}"):
                if depth == 0:
                    break
                depth -= 1
                continue
            if depth == 0 and c.kind == "punct" and c.text == b";":
                start = True
                continue
            if depth == 0 and c.kind == "ident" and (start or c.nl_before):
                names.append(c.text.decode("utf-8"))
            start = False
    return names


def link_own_types(group, root):
    """The normalized type declarations of the link files of `group`, with
    their files' declaration rewrites (`extract_type_decls`)."""
    out = []
    for pf in link_files(group):
        out.extend(extract_type_decls(read_pinned(pf, root), pf.path))
    return out


# The forms of package-variable declaration `link_vars` reads, after
# `decl_text` and `field-qual`: `var x, _ = new(T).SetBytes([]byte{…})`,
# `var x = new(T).M(a, …)`, and `var x *T` (LINK_VAR_PTR, below).
LINK_VAR_BYTES = re.compile(r"^var (\w+), _ = new\((\w+)\)\.SetBytes\(\[\]byte\{([^{}]*)\}\)$")
LINK_VAR_INIT = re.compile(r"^var (\w+) = new\((\w+)\)\.(\w+)\(([\w, ]*)\)$")
INT_LIT = re.compile(r"^(0x[0-9a-fA-F]+|0|[1-9][0-9]*)$")

# The third form: `var x *T`, no initialiser, set by the `sync.Once` of a
# function whose body the `b-var` rewrite replaces (B_VAR_FUNCS), as
# `x, _ = new(T).SetBytes([]byte{…})`. The bytes are read from that body,
# after `field-qual`; the assignment must occur exactly once among the
# bodies of the package's `b-var` functions, with the declared `T`.
LINK_VAR_PTR = re.compile(r"^var (\w+) \*(\w+)$")
B_VAR_SET = re.compile(r"\b(\w+), _ = new\((\w+)\)\.SetBytes\(\[\]byte\{([^{}]*)\}\)")


def b_var_bytes(group, name, ty):
    """The byte literals, as written, that the `sync.Once` of a `b-var`
    function of `group` gives the package variable `name` of type `*ty`
    (see LINK_VAR_PTR)."""
    found = []
    for pf, records in group:
        rw = REWRITE_FILES.get(pf.path)
        for r in records:
            if B_VAR_TAG not in r.applied:
                continue
            src = r.src
            if rw is not None:
                src = field_qual(src, rw["qualifier"], rw["names"],
                                 "%s: %s" % (pf.path, r.fn.key))[0]
            for m in B_VAR_SET.finditer(src):
                if m.group(1) == name:
                    found.append((m.group(2), [b.strip() for b in m.group(3).split(",")
                                               if b.strip()]))
    if len(found) != 1:
        sys.exit("normalize-go: package %s: the package variable %s is set %d times by the "
                 "bodies of the b-var functions; want once" % (group[0][0].package, name,
                                                                len(found)))
    if found[0][0] != ty:
        sys.exit("normalize-go: %s is declared *%s but set with new(%s).SetBytes"
                 % (name, ty, found[0][0]))
    return found[0][1]


def method_head(files, recv, name, root):
    """The normalized head (`decl_text`, with the file's `field-qual`) of the
    one method `recv.name` among the pinned files `files`."""
    found = []
    for pf in files:
        data = read_pinned(pf, root).encode("utf-8")
        for d in goscan.find_functions(data):
            if d.recv == recv and d.name == name:
                head = data[d.func_offset:d.body_start - 1]
                text = decl_text(head, goscan.tokens(head))
                rw = REWRITE_FILES.get(pf.path)
                if rw is not None:
                    text = field_qual(text, rw["qualifier"], rw["names"], pf.path)[0]
                found.append(text)
    if len(found) != 1:
        sys.exit("normalize-go: %d methods %s.%s in the pinned files of the linked set"
                 % (len(found), recv, name))
    return found[0]


def link_vars(group, root):
    """[(name, T, bytes or None, init or None, text)] for each package
    variable the link functions of `group` read, in file and source order:
    those their bodies name, and those the initialisers of these name. Each
    is declared `var x, _ = new(T).SetBytes([]byte{b…})`, 32 integer
    literals, or `var x = new(T).M(a…)`; any other form is refused. Its type
    is `*T`, and `M`'s head (`SetBytes`'s, or the initialiser's method's) in
    the pinned files of the package and of the packages it is linked with
    must return `*T` first, as `(*T, error)` for `SetBytes` and `*T` for
    `M`. `bytes` is the literals' texts, as written; `init` the initialiser
    after the rewrites, `new(T).M(a…)`; `text` the declaration, normalized."""
    used = set()
    for _pf, r in link_records(group):
        used |= body_names(r.frag)
    decls = []
    for pf, _records in group:
        data = read_pinned(pf, root).encode("utf-8")
        rw = REWRITE_FILES.get(pf.path)
        for kw, toks in _top_level_decls(data, pf.path):
            if kw != "var":
                continue
            text = decl_text(data, toks)
            if rw is not None:
                text = field_qual(text, rw["qualifier"], rw["names"], pf.path)[0]
            names = []
            for t in toks[1:]:
                if t.kind == "punct" and t.text == b"=":
                    break
                if t.kind == "ident":
                    names.append(t.text.decode("utf-8"))
            decls.append((names, text))
    files = [pf for pf, _rs in group] + [q for p in link_with_pkgs(group) for q in p["files"]]
    changed = True
    picked = {}
    while changed:
        changed = False
        for names, text in decls:
            if not set(names) & used or text in picked:
                continue
            m, k = LINK_VAR_BYTES.match(text), LINK_VAR_INIT.match(text)
            q = LINK_VAR_PTR.match(text)
            if m:
                picked[text] = (m.group(1), m.group(2), [b.strip() for b in m.group(3).split(",")
                                                         if b.strip()], None, text)
            elif q:
                picked[text] = (q.group(1), q.group(2), b_var_bytes(group, q.group(1), q.group(2)),
                                None, text)
            elif k:
                args = [a.strip() for a in k.group(4).split(",") if a.strip()]
                init = "new(%s).%s(%s)" % (k.group(2), k.group(3), ", ".join(args))
                picked[text] = (k.group(1), k.group(2), None, init, text)
                used |= set(args)
            else:
                sys.exit("normalize-go: package %s: the package variable %s, which a link "
                         "function reads, is declared %r; only `var x, _ = new(T).SetBytes("
                         "[]byte{…})`, `var x = new(T).M(a, …)` and `var x *T` (set by a "
                         "b-var function) are read"
                         % (group[0][0].package, "/".join(names), text))
            changed = True
    out = []
    for names, text in decls:
        if text not in picked:
            continue
        name, ty, bs, init, _ = picked[text]
        if bs is not None:
            # 32 for the edwards25519 initialisers; the length of the
            # element's encoding for a `b-var` variable (28 to 66).
            want = len(bs) if LINK_VAR_PTR.match(text) else 32
            if len(bs) != want or not bs or \
                    not all(INT_LIT.match(b) and int(b, 0) < 256 for b in bs):
                sys.exit("normalize-go: %s: want %d byte literals, got %r" % (name, want, bs))
            head = method_head(files, ty, "SetBytes", root)
            if not head.endswith(") (*%s, error)" % ty):
                sys.exit("normalize-go: %s: %s.SetBytes does not return (*%s, error): %r"
                         % (name, ty, ty, head))
        else:
            meth = init.split(").", 1)[1].split("(", 1)[0]
            head = method_head(files, ty, meth, root)
            if not head.endswith(") *%s" % ty):
                sys.exit("normalize-go: %s: %s.%s does not return *%s: %r"
                         % (name, ty, meth, ty, head))
        out.append((name, ty, bs, init, text))
    return out


def link_with_callees(group):
    """[(UNQUAL_PKGS entry, record)] of the whole and link functions of the
    packages `group` is linked with whose name the link functions' bodies or
    the package variables' initialisers name (`link_vars`): the callees whose
    signatures the link section's tables hold, in those packages' manifest
    order. Unlike `link_callees`, the group's own whole functions are not
    included: the link functions call only one another and these. A method
    is a callee only when its receiver's type is named too, in those texts
    or in the link functions' heads: the fiat package has a `Mul` for each
    of four Element types, and a curve's set calls its own."""
    names = set()

    def idents(text):
        return {t.text.decode("utf-8") for t in goscan.tokens(text.encode("utf-8"))
                if t.kind == "ident"}
    for _pf, r in link_records(group):
        names |= idents(r.frag)
    for _n, _t, _b, init, _x in link_vars(group, ROOT):
        if init is not None:
            names |= idents(init)
    types = set(names)
    for _pf, r in link_records(group):
        if r.sig_src is not None:
            types |= idents(r.sig_src)
    return [(p, r) for p in link_with_pkgs(group) for r in p["records"]
            if r.whole and r.fn.receiver != "-" and r.fn.name in names
            and r.fn.receiver in types and r.sig_src is not None]


def linked_callees(group):
    """[(UNQUAL_PKGS entry, record)] of the whole and link functions of the
    packages a linked program package (`is_linked_prog`) is linked with that
    its link functions call, in those packages' manifest order: a plain
    function called by name, `F(` with no `.` before it, and a method `.M(`
    whose receiver's type a link function's head or body names. `[]` for
    any other package."""
    if not is_linked_prog(group):
        return []
    plain, methods, types = set(), set(), set()
    for _pf, r in link_records(group):
        for text in (r.frag, r.sig_src or ""):
            toks = goscan.tokens(text.encode("utf-8"))
            types |= {t.text.decode("utf-8") for t in toks if t.kind == "ident"}
            for k in range(len(toks) - 1):
                if toks[k].kind != "ident" or toks[k + 1].text != b"(":
                    continue
                dot = k > 0 and toks[k - 1].kind == "punct" and toks[k - 1].text == b"."
                (methods if dot else plain).add(toks[k].text.decode("utf-8"))
    return [(p, r) for p in link_with_pkgs(group) for r in p["records"]
            if r.whole and r.sig_src is not None
            and ((r.fn.receiver == "-" and r.fn.name in plain)
                 or (r.fn.receiver != "-" and r.fn.name in methods and r.fn.receiver in types))]


def cap_first(s):
    return s[:1].upper() + s[1:]


def emit_link_with_fns(group):
    """The `## Linked functions` section of a module whose link functions are
    linked `link_with` other packages: one set (see LINK_WITH_SECTION), or
    one subsection per linked set (`link_sets`; see LINK_SET_SECTION)."""
    sets = link_sets(group)
    if sets[0][0] is None:
        return emit_link_with_set(group, None)
    pf0 = group[0][0]
    if not is_decl_package(group):
        sys.exit("normalize-go: package %s: linked sets need the package's type declarations "
                 "(DECL_PACKAGES)" % pf0.package)
    pre = decl_prefix(pf0.package)
    withs = link_with_pkgs(group)
    out = [LINK_SET_SECTION % {"pre": pre, "with": ", ".join("`%s`" % p["package"]
                                                              for p in withs),
                               "sets": ", ".join("`%s`" % n for n, _sub in sets)}]
    for name, sub in sets:
        out.append("")
        out.append("/-! ### The linked set `%s` (%s) -/"
                   % (name, ", ".join(os.path.basename(pf.path) for pf, _rs in sub)))
        out.append("")
        out.extend(emit_link_with_set(sub, name))
    return out


def emit_link_with_set(group, set_name):
    """One linked set's part of the `## Linked functions` section: the whole
    package (`set_name` None, under LINK_WITH_SECTION), or the files of
    `group` that name the `link_set` `set_name`, whose declarations are
    prefixed `<pkg><Set>` (`nistecP256LinkPkg`) and whose type declarations
    are the package's own (`<pkg>Types`) after those of the packages it is
    linked with."""
    links = link_records(group)
    pf0 = group[0][0]
    pkg_pre = decl_prefix(pf0.package)
    pre = pkg_pre + (cap_first(set_name) if set_name else "")
    withs = link_with_pkgs(group)
    if set_name is not None:
        out = []
        out.append("/-- The set's type declarations: those of %s, then the package's own"
                   % ", ".join("`%s`" % p["package"] for p in withs))
        out.append("    (`%sTypes`). -/" % pkg_pre)
        out.append("def %sLinkTypes : List Go.Surface.STypeDecl :=" % pre)
        out.append("  " + " ++ ".join(["%s.%sTypes" % (p["namespace"], p["pre"]) for p in withs]
                                      + ["%sTypes" % pkg_pre]))
        return out + emit_link_with_rest(group, set_name, links, pf0, pre, withs)
    out = [LINK_WITH_SECTION % {"pre": pre, "with": ", ".join("`%s`" % p["package"]
                                                               for p in withs)}, ""]
    own = link_own_types(group, ROOT)
    tags = [DROP_INCOMPARABLE_TAG, FIELD_QUAL_TAG] if any(
        pf.path in REWRITE_FILES for pf in link_files(group)) else []
    out.append("/-- The link files' %d type declarations, normalized and joined with `; `%s. -/"
               % (len(own), (", after the rewrites %s: %s" % (
                   ", ".join("`%s`" % t for t in tags), "; ".join(REWRITE_DOCS[t] for t in tags)))
                  if tags else ""))
    out.append("def %sLinkOwnTypesSrc : String :=" % pre)
    out.append("  " + lean_str("; ".join(own)))
    out.append("")
    out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
    out.append("/-- The link files' type declarations, parsed by the `go_typedecl` grammar. -/")
    out.append("def %sLinkOwnTypes : List Go.Surface.STypeDecl :=" % pre)
    out.append("  fromExternal go_typedecl " + lean_str("; ".join(own)))
    out.append("")
    out.append("/-- The link section's type declarations: those of %s, then the link files'"
               % ", ".join("`%s`" % p["package"] for p in withs))
    out.append("    own. -/")
    out.append("def %sLinkTypes : List Go.Surface.STypeDecl :=" % pre)
    out.append("  " + " ++ ".join(["%s.%sTypes" % (p["namespace"], p["pre"]) for p in withs]
                                  + ["%sLinkOwnTypes" % pre]))
    return out + emit_link_with_rest(group, set_name, links, pf0, pre, withs)


def emit_link_with_rest(group, set_name, links, pf0, pre, withs):
    """`emit_link_with_set` after the type declarations: the tables, the
    package variables, the package and each link function."""
    out = []
    out.append("")
    out.extend(guard_ok("Go.typeTable %sLinkTypes" % pre))
    out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
    out.append("/-- The link section's type table, from `%sLinkTypes`. -/" % pre)
    out.append("def %sLinkTypeTable : Go.TypeTable :=" % pre)
    out.append("  Go.typeTabled %sLinkTypes (by decide)" % pre)
    sigs = ["%sSig" % r.fn.prefix for _pf, r in links] + \
        ["%s.%sSig" % (p["namespace"], r.fn.prefix) for p, r in link_with_callees(group)]
    out.append("")
    out.append("/-- The signatures of the link functions and of the functions of %s they call."
               % ", ".join("`%s`" % p["package"] for p in withs))
    out.append("    Both tables below are built from this one list. -/")
    out.append("def %sLinkSigs : List Go.Surface.SSig :=" % pre)
    out.append("  [ " + "\n  , ".join(sigs) + " ]")
    out.append("")
    out.extend(guard_ok("Go.sigTable %sLinkTypeTable %sLinkSigs" % (pre, pre)))
    out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
    out.append("/-- The link section's signature table. -/")
    out.append("def %sLinkSigTable : Go.SigTable :=" % pre)
    out.append("  Go.sigTabled %sLinkTypeTable %sLinkSigs (by decide)" % (pre, pre))
    vs = link_vars(group, ROOT)
    out.append("")
    out.append("/-- The %d package variable%s the link functions read, as declared: normalized"
               % (len(vs), "" if len(vs) == 1 else "s"))
    out.append("    by `decl_text`, with the file's rewrites, and joined with `; `. -/")
    out.append("def %sLinkVarsSrc : String :=" % pre)
    out.append("  " + lean_str("; ".join(t for _n, _ty, _b, _i, t in vs)))
    out.append("")
    if set_name is not None:
        out.append("/-- Each package variable the link functions read, with its type `*T`, as")
        out.append("    declared. -/")
    else:
        out.append("/-- Each package variable the link functions read, with its type `*T`, from its")
        out.append("    initialiser `new(T).M(…)`. -/")
    out.append("def %sLinkVarTypes : List (String × Go.Surface.SType) :=" % pre)
    out.append("  [ " + "\n  , ".join('("%s", .ptr (.named none "%s"))' % (n, ty)
                                      for n, ty, _b, _i, _t in vs) + " ]")
    for n, ty, bs, init, _t in vs:
        out.append("")
        if bs is not None:
            if init is None and set_name is not None:
                out.append("/-- The %d bytes `%s` is set to with `%s.SetBytes`, in the `sync.Once`"
                           % (len(bs), n, ty))
                out.append("    of the function the rewrite `%s` replaces, copied token by token"
                           % B_VAR_TAG)
                out.append("    from the pinned file. -/")
            else:
                out.append("/-- The %d bytes `%s`'s initialiser decodes with `%s.SetBytes`, copied"
                           % (len(bs), n, ty))
                out.append("    token by token from the pinned file. -/")
            out.append("def %sLink%sBytes : List UInt8 :=" % (pre, cap_first(n)))
            out.append("  [" + ", ".join(bs) + "]")
        else:
            out.append("/-- `%s`'s initialiser, after the file's rewrites. -/" % n)
            out.append("def %sLink%sInitSrc : String :=" % (pre, cap_first(n)))
            out.append("  " + lean_str(init))
            out.append("")
            out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
            out.append("/-- `%s`'s initialiser `e` as the statement `return e`, parsed by the `go`"
                       % n)
            out.append("    grammar. -/")
            out.append("def %sLink%sInitSurface : List Go.Surface.SStmt :=" % (pre, cap_first(n)))
            out.append("  fromExternal go " + lean_str("return " + init))
    out.append("")
    out.extend(guard_ok("Go.pkgOf %sLinkTypeTable %sLinkSigs []" % (pre, pre)))
    out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
    out.append("/-- The package of the link functions. -/")
    out.append("def %sLinkPkg : Go.Pkg :=" % pre)
    out.append("  { ((Go.pkgOfd %sLinkTypeTable %sLinkSigs [] (by decide)).withTypes" % (pre, pre))
    out.append("      %sLinkTypes).withHeapStructs with" % pre)
    out.append("    globals := %sLinkVarTypes }" % pre)
    out.append("")
    out.append("-- The package's variadic functions are exactly those whose signature in")
    out.append("-- `%sLinkSigs`, the list both tables are built from, is variadic." % pre)
    out.append("#guard %sLinkSigs.filterMap (fun s => if s.variadic then (Go.Lower.sigKey s).toOption"
               % pre)
    out.append("  else none) = %sLinkPkg.variadic" % pre)
    out.append("-- Each package variable has one name, which, as `Go.Lower.nameOk` asks of a")
    out.append("-- package variable declared `x := &T{…}`, is not `_`, `bits` or `errors`, nor")
    out.append("-- the name of a type or of a package constant.")
    out.append("#guard Go.allDistinct (%sLinkVarTypes.map Prod.fst) &&" % pre)
    out.append("  %sLinkVarTypes.all fun (n, _) => n != \"_\" && n != \"bits\" && n != \"errors\" &&"
               % pre)
    out.append("    !Go.Lower.isTypeName %sLinkTypeTable n && (%sLinkPkg.consts.lookup n).isNone"
               % (pre, pre))
    for pf, r in links:
        n = stmt_count(r.frag)
        if n > FN_DECIDE_MAX_STMTS:
            sys.exit("normalize-go: %s: %s: a link function is longer than FN_DECIDE_MAX_STMTS"
                     % (pf0.package, r.fn.key))
        args = "%sLinkPkg %sLinkTypeTable %sLinkSigTable %sSig %sSurface" % (
            pre, pre, pre, r.fn.prefix, r.fn.prefix)
        out.append("")
        out.extend(guard_ok("Go.lowerProgFn %s" % args))
        out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
        out.append("set_option maxHeartbeats %d in" % FN_MAX_HEARTBEATS)
        out.append("/-- `%s` (%s), translated whole by `Go.lowerProgFn` for linking: %d statement%s"
                   % (r.fn.key, os.path.basename(pf.path), n, "" if n == 1 else "s"))
        out.append("    in the source body. -/")
        out.append("def %sFn : Go.GoFunc :=" % r.fn.prefix)
        out.append("  Go.loweredProgFn %s (by decide +kernel)" % args)
    return out


REFUSALS = os.path.join(ROOT, "tools", "refusals.tsv")


def load_refusals(path, files):
    """tools/refusals.tsv: `file\treceiver\tname\tconstruct\tdetail`, one line per
    manifest function whose `<prefix>Ast` is not emitted and that is not
    whole (`is_whole`: its `<prefix>Fn` is emitted instead), keyed by the same
    triple as tools/phase1-set.tsv, sorted, no duplicates. `construct` and
    `detail` are `Go.Refusal`'s two fields: the surface constructor `lower`
    refuses and its reason.

    Every such function must have exactly one line, a translated function
    must have none, and every line must name a manifest function. The
    construct and detail are checked by the `#guard` each generated module carries
    next to the function, so a difference from what `Go.lower` reports fails
    `lake build`, and a difference between this file and the generated
    modules fails `--check`."""
    try:
        with open(path) as f:
            lines = f.read().splitlines()
    except FileNotFoundError:
        lines = []
    table = {}
    for k, line in enumerate(lines, 1):
        parts = line.split("\t")
        if len(parts) != 5 or not all(parts):
            sys.exit("normalize-go: %s:%d: want file<TAB>receiver<TAB>name<TAB>construct"
                     "<TAB>detail, got %r" % (path, k, line))
        if "-/" in parts[4] or "/-" in parts[4]:
            sys.exit("normalize-go: %s:%d: a detail may not hold a Lean comment delimiter"
                     % (path, k))
        key = tuple(parts[:3])
        if key in table:
            sys.exit("normalize-go: %s:%d: %s listed twice" % (path, k, " ".join(key)))
        table[key] = (parts[3], parts[4])
    if lines != sorted(lines):
        sys.exit("normalize-go: %s is not sorted (LC_ALL=C sort)" % path)
    known = {}
    for pf in files:
        for fn in pf.functions:
            known[(pf.set_path, fn.receiver, fn.name)] = (pf, fn)
    for key in table:
        if key not in known:
            sys.exit("normalize-go: %s: %s is not a manifest function" % (path, " ".join(key)))
    for key, (pf, fn) in known.items():
        if pf.out is None:
            continue
        if is_whole(pf, fn):
            if key in table:
                sys.exit("normalize-go: %s: %s is whole (its <prefix>Fn is emitted) "
                         "but has a refusal line" % (path, " ".join(key)))
            continue
        if pf.translates(fn) and key in table:
            sys.exit("normalize-go: %s: %s is translated (its <prefix>Ast is emitted) "
                     "but has a refusal line" % (path, " ".join(key)))
        if not pf.translates(fn) and key not in table:
            sys.exit("normalize-go: %s: %s has no refusal line; every function whose "
                     "<prefix>Ast is not emitted needs one" % (path, " ".join(key)))
    return table


def package_files(pf, files):
    """`pf` and the other files of its package among `files` (the file list
    `build` is given), `pf` standing in for an entry of its own path."""
    return [pf if q.path == pf.path else q for q in files
            if q.package == pf.package and q.std == pf.std] + \
        ([] if any(q.path == pf.path for q in files) else [pf])


def package_renames(pf, files):
    """{old: (manifest.Rename, declaring path)} for the renames of the
    functions of every file of `pf`'s package among `files` (RENAME_TAG): a
    call of a renamed function is renamed in every file of its package."""
    out = {}
    for q in package_files(pf, files):
        for fn in q.functions:
            if fn.rename is not None:
                if fn.name in out:
                    sys.exit("normalize-go: package %s: two renames of %s" % (pf.package, fn.name))
                out[fn.name] = (fn.rename, q.path)
    return out


def build(pf, root, refusals=None, *, files):
    """The records for every function the manifest lists for `pf`. `files`
    is the manifest's file list (required, so that a caller cannot leave out
    the other files of `pf`'s package): they are read from it for their
    renames, their listed functions and their constants, never from
    tools/manifest.toml."""
    text = read_pinned(pf, root)
    records = []
    pkg_renames = package_renames(pf, files)
    renames = {old: rn for old, (rn, _p) in pkg_renames.items()}
    if renames:
        listed = {}
        for q in package_files(pf, files):
            listed.setdefault(os.path.basename(q.path), set()).update(
                (fn.receiver, fn.name) for fn in q.functions)
        own = {old: rn for old, (rn, p) in pkg_renames.items() if p == pf.path}
        if own:
            check_renames(pf, root, own, listed)
        FILE_RENAMES[pf.path] = [(old, rn.to) for old, rn in renames.items()]
    pkg_consts = package_int_consts([(q, None) for q in package_files(pf, files)], root)
    for fn in pf.functions:
        go_src = extract_body(text, fn.name, pf.path, fn.receiver)
        # Refuse a body the separator pass cannot handle, BEFORE normalizing
        # it. See check_fragment_safe for the three measured miscompiles.
        check_fragment_safe(fn.key, go_src)
        src = mechanical(go_src)
        frag, applied = fragment(fn, src, pf.path)
        tr = pf.translates(fn)
        whole = is_whole(pf, fn)
        link = is_link(pf, fn)
        # A link function of a file in the Phase 0 form keeps its
        # `<prefix>Ast` unless it is `link_only`; anywhere else a whole
        # function is never translated.
        if whole and tr and not (link and pf.translate is None):
            sys.exit("normalize-go: %s: %s is whole (its <prefix>Fn is emitted), so it "
                     "may not be listed under translate" % (pf.path, fn.key))
        refusal, detail = (None, None) if tr or whole or refusals is None else \
            refusals[(pf.set_path, fn.receiver, fn.name)]
        sig_src = extract_sig_src(text, fn.name, pf.path, fn.receiver) \
            if (pf.package in SIG_PACKAGES or whole or pf.path in SIG_FILES) \
            and (pf.path, fn.receiver, fn.name) not in SIG_DEFERRED else None
        if link or pf.path in CONST_LEN_FILES:
            # The constants of every manifest file of the package: a gcm file
            # names gcm.go's `gcmBlockSize`.
            frag, ch_body = const_len(frag, pkg_consts)
            ch_sig = False
            if sig_src is not None:
                sig_src, ch_sig = const_len(sig_src, pkg_consts)
            if ch_body or ch_sig:
                applied = applied + [CONST_LEN_TAG]
        rw = REWRITE_FILES.get(pf.path)
        sig_applied = ()
        if rw is not None:
            where = "%s: %s" % (pf.path, fn.key)
            if pf.path in VAR_SPLIT_FILES:
                frag, ch_split = var_split(frag)
                if ch_split:
                    applied = applied + [VAR_SPLIT_TAG]
            if rw.get("var_define"):
                frag, ch_vd = var_define(frag)
                if ch_vd:
                    applied = applied + [VAR_DEFINE_TAG]
            if rw.get("define_split"):
                frag, ch_def = define_split(
                    frag, extract_sig_src(text, fn.name, pf.path, fn.receiver), where)
                if ch_def:
                    applied = applied + [DEFINE_SPLIT_TAG]
            frag, ch_qual = field_qual(frag, rw["qualifier"], rw["names"], where,
                                       rw.get("funcs", ()))
            if sig_src is not None:
                sig_new, ch_sig = field_qual(sig_src, rw["qualifier"], rw["names"], where)
                if ch_sig and not rw.get("heads"):
                    sys.exit("normalize-go: %s: a head with a qualified type is not rewritten here"
                             % where)
                if ch_sig:
                    sig_src, sig_applied = sig_new, (FIELD_QUAL_TAG,)
            if ch_qual or sig_applied:
                applied = applied + [FIELD_QUAL_TAG]
        counts = {}
        if renames:
            where = "%s: %s" % (pf.path, fn.key)
            frag, counts = rename_calls(frag, {o: rn.to for o, rn in renames.items()}, where)
            declared = fn.receiver == "-" and fn.name in renames \
                and pkg_renames[fn.name][1] == pf.path
            if declared:
                if sig_src is None:
                    sys.exit("normalize-go: %s: a renamed function needs its head emitted (%s)"
                             % (where, RENAME_TAG))
                sig_src = rename_head(sig_src, fn.name, renames[fn.name].to, where)
                sig_applied = sig_applied + (RENAME_TAG,)
            if any(counts.values()) or declared:
                applied = applied + [RENAME_TAG]
        records.append(Record(pf, fn, go_src, src, frag, applied, tr, refusal, detail, sig_src,
                              whole, link, sig_applied, tuple(sorted(counts.items()))))
    return records


def check_rename_counts(built):
    """Refuse unless, for each rename of a package (RENAME_TAG), the calls
    renamed in the fragments of the package's manifest functions, across its
    files, are the manifest's `calls`. `check_renames` holds the pinned
    files to the same count; this holds the normalized texts to it."""
    done = set()
    for pf, _records in built:
        if pf.package in done:
            continue
        done.add(pf.package)
        group = [(q, rs) for q, rs in built if q.package == pf.package and q.std == pf.std]
        for old, (rn, path) in package_renames(pf, [q for q, _rs in built]).items():
            n = sum(dict(r.renamed).get(old, 0) for _q, rs in group for r in rs)
            if n != rn.calls:
                sys.exit("normalize-go: %s: rename of %s: %d calls renamed in the manifest's "
                         "functions; the manifest wants %d (%s)"
                         % (path, old, n, rn.calls, RENAME_TAG))


def emit_outs(built):
    """[(out path, text)] for every generated source module, in manifest
    order. Files that share an `out` (one Go package) go into one module; a
    file with no `translate` list is in the Phase 0 form (`emit`)."""
    variadic_tripwire(built, ROOT)
    check_rename_counts(built)
    groups = register_link_pkgs(built)
    result = []
    for out, group in groups.items():
        if len(group) == 1 and group[0][0].translate is None:
            result.append((out, emit(*group[0])))
        else:
            result.append((out, emit_phase1(group)))
    return result


def check_link_with_imports(group):
    """Refuse `link_with` combined with `link_imports` or `read_only` on a
    package that is not a program package (no `whole` list): only a linked
    program package (`is_linked_prog`) reads those keys beside `link_with`,
    and any other would drop them, so its first call into an imported
    package would be refused by lowering instead."""
    if group_link(group, "link_with") and not is_prog_package(group) \
            and (group_link(group, "link_imports") or group_link(group, "read_only")):
        sys.exit("normalize-go: package %s: link_with with link_imports or read_only is for a "
                 "program package (a file with a whole list)" % group[0][0].package)


def register_link_pkgs(built):
    """Group `built` by generated module, and record the packages linking
    reads across modules: `LINK_PKGS` (by `link_name`) and `UNQUAL_PKGS` (by
    package path, for `link_with`). Returns {out: group}."""
    groups = {}
    for pf, records in built:
        groups.setdefault(pf.out, []).append((pf, records))
    for group in groups.values():
        check_link_with_imports(group)
    LINK_PKGS.clear()
    for out, group in groups.items():
        name = group_link(group, "link_name")
        if name is not None:
            if name in LINK_PKGS:
                sys.exit("normalize-go: two packages have the link_name %r" % name)
            LINK_PKGS[name] = {
                "module": group[0][0].lean_module, "namespace": group[0][0].lean_namespace,
                "pre": decl_prefix(group[0][0].package),
                "prefixes": [r.fn.prefix for _pf, r in link_records(group)],
                "names": [(r.fn.name, r.fn.prefix) for _pf, r in link_records(group)]}
    UNQUAL_PKGS.clear()
    for out, group in groups.items():
        if group_link(group, "link_name") is None \
                and any(r.whole for _pf, rs in group for r in rs):
            UNQUAL_PKGS[group[0][0].package] = {
                "package": group[0][0].package, "module": group[0][0].lean_module,
                "namespace": group[0][0].lean_namespace,
                "pre": decl_prefix(group[0][0].package),
                "files": [pf for pf, _rs in group],
                "records": [r for _pf, rs in group for r in rs]}
    return groups


# The manifest functions `--check-scope` accepts outside the Phase 1 set, by
# name, in the set file's own `file\treceiver\tname` format. Exactly one: the
# Phase 0 derivation `ConstantTimeCopy`, which the inventory places in Phase 2
# because its panic message is a string literal, and which keeps its
# `<prefix>Ast`. Adding to this set must be a deliberate edit.
SCOPE_EXEMPT = frozenset({"fips140/subtle/constant_time.go\t-\tConstantTimeCopy"})


# The seven helpers of the nistec point functions, outside the Phase 1 set,
# in the set file's format.
NISTEC_HELPERS = frozenset(
    {"fips140/nistec/p256.go\t-\tp256Square",
     "fips140/nistec/p384.go\t-\tp384SqrtCandidate",
     "fips140/nistec/p521.go\t-\tp521SqrtCandidate"}
    | {"fips140/nistec/p%s.go\t-\tp%sB" % (c, c) for c in ("224", "256", "384", "521")})

# The whole functions `--check-scope` accepts outside the Phase 1 set as
# callees of functions of the set. Each is named, in the set file's format,
# and is accepted only when it is whole and its name is called, `Name(`, in
# the body of a function of the set in its package that is either whole
# itself or has a line in tools/refusals.tsv (a function whose translation
# is deferred, with the construct lowering refuses recorded). So a callee is
# never accepted on the word of a caller that is neither translated nor
# recorded as refused. Adding to this set must be a deliberate edit.
#
# A callee may also be accepted on the word of another accepted callee that
# calls it (`bytes`, whose one caller is `Bytes`), so long as that chain ends
# at a function of the set that qualifies.
#
# `Element.Pow22523`'s one caller in the set is `Element.SqrtRatio`, whole
# (a link function). The encoders `Bytes` and `bytes` of the edwards25519
# field element and of the four fiat Element types are called by `Equal`
# (and in the field by `IsNegative`), which are whole; `bytes` is called by
# `Bytes`. The edwards25519 helper `checkInitialized` is called by the point
# methods `Add`, `Subtract`, `Negate` and `Equal`, which are whole (link
# functions, as it is). The helpers of the nistec point functions, link
# functions as they are: `p256Square` (called by `p256Sqrt`),
# `p384SqrtCandidate` and `p521SqrtCandidate` (by `p384Sqrt` and
# `p521Sqrt`), and the four `pNNNB` (by each curve's `Add`, `Double` and
# `Polynomial`, and P-256's `AddAffine`).
SCOPE_CALLEES = frozenset(
    {"fips140/edwards25519/field/fe.go\tElement\tPow22523",
     "fips140/edwards25519/field/fe.go\tElement\tBytes",
     "fips140/edwards25519/field/fe.go\tElement\tbytes",
     "fips140/edwards25519/edwards25519.go\t-\tcheckInitialized"}
    | {"fips140/nistec/fiat/p%s.go\tP%sElement\t%s" % (c, c, m)
       for c in ("224", "256", "384", "521") for m in ("Bytes", "bytes")}
    | NISTEC_HELPERS)


# The callees `--check-scope` accepts outside the Phase 1 set before they
# are whole: each is named, in the set file's format, and is accepted only
# when it is not whole, has a line in tools/refusals.tsv (its translation is
# deferred, with the construct lowering refuses recorded) or is translated
# (its `<prefix>Ast` is emitted), and is called by name in the body of a
# function of the set that is whole or has a line there too, as for
# SCOPE_CALLEES. Empty: the nistec helpers that were here are whole now
# (NISTEC_HELPERS, in SCOPE_CALLEES). Adding to this set must be a
# deliberate edit.
SCOPE_DEFERRED_CALLEES = frozenset()


# The functions of the SHA-384/512 hashing path (docs/design/specs/
# 2026-11-04-phase2-sha512-design.md, decision 1) outside the Phase 1 set,
# in the set file's format: `Reset`, `Write`, `Sum`, `checkSum` and
# `blockGeneric`. Each is accepted only when it is whole. `Sum`, the entry
# point a caller uses, is called by no function of the set, so these cannot
# be SCOPE_CALLEES. Adding to this set must be a deliberate edit.
SCOPE_HASH_PATH = frozenset(
    {"fips140/sha512/sha512.go\tDigest\t%s" % m for m in ("Reset", "Write", "Sum", "checkSum")}
    | {"fips140/sha512/sha512block.go\t-\tblockGeneric"})


# The functions of the AES block cipher path (docs/design/specs/
# 2026-11-06-phase2-aes-design.md, decision 2) outside the Phase 1 set, in
# the set file's format: the constructor `New` with `newOutlined` and
# `newBlockExpanded`, and the generic cipher and key schedule
# `encryptBlockGeneric`, `decryptBlockGeneric` and `expandKeyGeneric`. Each
# is accepted only when `is_whole` holds of it, and `is_whole` counts a link
# function as whole: all six are link functions in tools/manifest.toml, and
# that is how each is accepted. `New`, the entry point, is called by no
# function of the set. Adding to this set must be a deliberate edit.
SCOPE_AES_PATH = frozenset(
    {"fips140/aes/aes.go\t-\t%s" % f for f in ("New", "newOutlined", "newBlockExpanded")}
    | {"fips140/aes/aes_generic.go\t-\t%s" % f
       for f in ("encryptBlockGeneric", "decryptBlockGeneric", "expandKeyGeneric")})

# The methods of the AES package outside the Phase 1 set that the manifest
# lists only to record why they are not translated (decision 4 of the same
# spec): `Block.Encrypt` and `Block.Decrypt`, which call
# `fips140.RecordNonApproved` and `alias.InexactOverlap`. Each is accepted
# only when it is not whole, not translated and has a line in
# tools/refusals.tsv. Adding to this set must be a deliberate edit.
SCOPE_AES_REFUSED = frozenset(
    {"fips140/aes/aes.go\tBlock\t%s" % m for m in ("Encrypt", "Decrypt")})


# The functions of the GCM core (docs/design/specs/
# 2026-11-11-phase2-gcm-design.md, decision 2) outside the Phase 1 set, in
# the set file's format: the constructor `New` and `newGCM`, `open`, the six
# functions of gcm_generic.go, and `ghash`, `ghashDouble`, `ghashMul`,
# `updateBlocks` and `ghashUpdate`. Each is accepted only when `is_whole`
# holds of it; all fourteen are link functions in tools/manifest.toml.
# Adding to this set must be a deliberate edit.
SCOPE_GCM_PATH = frozenset(
    {"fips140/aes/gcm/gcm.go\t-\t%s" % f for f in ("New", "newGCM")}
    | {"fips140/aes/gcm/gcm_noasm.go\t-\topen"}
    | {"fips140/aes/gcm/gcm_generic.go\t-\t%s" % f
       for f in ("sealGeneric", "openGeneric", "deriveCounterGeneric", "gcmCounterCryptGeneric",
                 "gcmInc32", "gcmAuthGeneric")}
    | {"fips140/aes/gcm/ghash.go\t-\t%s" % f
       for f in ("ghash", "ghashDouble", "ghashMul", "updateBlocks", "ghashUpdate")})

# The functions of the gcm package outside the Phase 1 set that the manifest
# lists only to record why they are not translated (decision 2 of the same
# spec): `GCM.Seal` and `GHASH`, which call `fips140.RecordNonApproved`, and
# `GCM.sealAfterIndicator`, which calls `sliceForAppend` and the `alias`
# checks. Each is accepted only when it is not whole, not translated and
# has a line in tools/refusals.tsv. Adding to this set must be a deliberate
# edit.
SCOPE_GCM_REFUSED = frozenset(
    {"fips140/aes/gcm/gcm.go\tGCM\t%s" % m for m in ("Seal", "sealAfterIndicator")}
    | {"fips140/aes/gcm/ghash.go\t-\tGHASH"})


def refused_keys():
    """The (file, receiver, name) keys of tools/refusals.tsv."""
    try:
        with open(REFUSALS) as f:
            return {tuple(l.split("\t")[:3]) for l in f.read().splitlines() if l}
    except FileNotFoundError:
        return set()


def called_in_set(pf, fn, files, want_set, callees=None, seen=()):
    """Is `fn` (of `pf`) called by name, `fn.name(`, in the body of a
    function of the set in the same package that is whole or has a line in
    tools/refusals.tsv, or of a whole function of `callees` that is itself
    so called (see SCOPE_CALLEES)?"""
    if callees is None:
        callees = SCOPE_CALLEES
    key = "%s\t%s\t%s" % (pf.set_path, fn.receiver, fn.name)
    if key in seen:
        return False
    seen = seen + (key,)
    refused = set()
    try:
        with open(REFUSALS) as f:
            refused = {tuple(l.split("\t")[:3]) for l in f.read().splitlines() if l}
    except FileNotFoundError:
        pass
    for q in files:
        if q.package != pf.package:
            continue
        text = read_pinned(q, ROOT)
        for g in q.functions:
            gkey = "%s\t%s\t%s" % (q.set_path, g.receiver, g.name)
            if gkey in want_set:
                if not is_whole(q, g) and (q.set_path, g.receiver, g.name) not in refused:
                    continue
            elif not (gkey in callees and is_whole(q, g)
                      and called_in_set(q, g, files, want_set, callees, seen)):
                continue
            toks = goscan.tokens(extract_body(text, g.name, q.path, g.receiver).encode("utf-8"))
            for k in range(len(toks) - 1):
                if toks[k].kind == "ident" and toks[k].text.decode("utf-8") == fn.name \
                        and toks[k + 1].kind == "punct" and toks[k + 1].text == b"(":
                    return True
    return False


def check_scope(set_path, files, exempt=SCOPE_EXEMPT, callees=SCOPE_CALLEES,
                deferred=SCOPE_DEFERRED_CALLEES, hash_path=SCOPE_HASH_PATH,
                aes_path=SCOPE_AES_PATH, aes_refused=SCOPE_AES_REFUSED,
                gcm_path=SCOPE_GCM_PATH, gcm_refused=SCOPE_GCM_REFUSED):
    """`--check-scope SET`: the manifest's functions must be exactly the set.

    A manifest function outside the set is accepted only when its key
    (`file\treceiver\tname`, as the set writes it) is named in `exempt`
    (`SCOPE_EXEMPT`: `ConstantTimeCopy` alone) and it is translated; it is
    printed as a note. So is a whole function named in `callees`
    (`SCOPE_CALLEES`) that a function of the set calls, when that caller is
    whole or has a refusal line. So is a function named in `deferred`
    (`SCOPE_DEFERRED_CALLEES`) that is not whole, has a refusal line or is
    translated, and is so called. So is a whole function named in
    `hash_path` (`SCOPE_HASH_PATH`, the SHA-384/512 hashing path), or in
    `aes_path` (`SCOPE_AES_PATH`, the AES block cipher path), or in
    `gcm_path` (`SCOPE_GCM_PATH`, the GCM core). So is a function named in
    `aes_refused` (`SCOPE_AES_REFUSED`) or `gcm_refused`
    (`SCOPE_GCM_REFUSED`) that is neither whole nor translated and has a
    refusal line. So is every
    function of a standard-library file
    outside fips140 (`std` in the manifest: math/bits), which the
    inventory's set cannot hold. The check fails closed for everything else: any other
    manifest function outside the set, whatever its file and whether or not
    it is translated, is a difference and exits 1, as is any set function
    missing from the manifest."""
    try:
        with open(set_path) as f:
            want = [l for l in f.read().splitlines() if l]
    except OSError as e:
        sys.exit("normalize-go: --check-scope: %s" % e)
    want_set = set(want)
    have = {}
    for pf in files:
        for fn in pf.functions:
            have["%s\t%s\t%s" % (pf.set_path, fn.receiver, fn.name)] = (pf, fn)
    missing = sorted(want_set - set(have))
    extra = sorted(set(have) - want_set)
    status = 0
    for line in missing:
        print("normalize-go: --check-scope: missing from the manifest: %s"
              % line.replace("\t", " "))
        status = 1
    for line in extra:
        pf, fn = have[line]
        if pf.std:
            # A standard-library file outside fips140 (math/bits) holds no
            # function of the set, which the inventory takes from fips140.
            print("normalize-go: --check-scope: note: %s is outside fips140 (a pinned "
                  "standard-library function)" % line.replace("\t", " "))
            continue
        if line in exempt and pf.out is not None and pf.translates(fn):
            print("normalize-go: --check-scope: note: %s is outside the set but "
                  "translated (a Phase 0 derivation)" % line.replace("\t", " "))
            continue
        if line in callees and pf.out is not None and is_whole(pf, fn) \
                and called_in_set(pf, fn, files, want_set, callees):
            print("normalize-go: --check-scope: note: %s is outside the set but "
                  "whole, a callee of a function of the set" % line.replace("\t", " "))
            continue
        if line in hash_path and pf.out is not None and is_whole(pf, fn):
            print("normalize-go: --check-scope: note: %s is outside the set but whole, a "
                  "function of the SHA-384/512 hashing path" % line.replace("\t", " "))
            continue
        if line in aes_path and pf.out is not None and is_whole(pf, fn):
            print("normalize-go: --check-scope: note: %s is outside the set but whole, a "
                  "function of the AES block cipher path" % line.replace("\t", " "))
            continue
        if line in gcm_path and pf.out is not None and is_whole(pf, fn):
            print("normalize-go: --check-scope: note: %s is outside the set but whole, a "
                  "function of the GCM core" % line.replace("\t", " "))
            continue
        if line in (aes_refused | gcm_refused) and pf.out is not None \
                and not is_whole(pf, fn) \
                and not pf.translates(fn) \
                and (pf.set_path, fn.receiver, fn.name) in refused_keys():
            print("normalize-go: --check-scope: note: %s is outside the set, listed only "
                  "for its line in tools/refusals.tsv" % line.replace("\t", " "))
            continue
        if line in deferred and pf.out is not None and not is_whole(pf, fn) \
                and ((pf.set_path, fn.receiver, fn.name) in refused_keys() or pf.translates(fn)) \
                and called_in_set(pf, fn, files, want_set, callees):
            print("normalize-go: --check-scope: note: %s is outside the set, a callee of a "
                  "function of the set, not yet whole (%s)"
                  % (line.replace("\t", " "), "its `<prefix>Ast` is emitted"
                     if pf.translates(fn) else "tools/refusals.tsv"))
            continue
        print("normalize-go: --check-scope: in the manifest but not in the set: %s"
              % line.replace("\t", " "))
        status = 1
    if status == 0:
        print("normalize-go: --check-scope PASS — the manifest holds the %d functions of %s"
              % (len(want), os.path.relpath(set_path, ROOT)))
    return status


AST_TABLE = os.path.join(ROOT, "GoFips140Lean", "Generated", "AstTable.lean")

AST_TABLE_HEADER = '''/-
  AUTO-GENERATED by tools/normalize-go.py — do not edit by hand.

  One entry per manifest function, in manifest order: the Go name and the
  parsed `<prefix>Surface` from the generated source module. `lake exe
  print-asts` prints each entry as an s-expression (Go/Sexp.lean) and
  `go-oracle asts` prints the same from the normalized Go text;
  `tools/oracle-check.sh asts` diffs them. Regenerate with
  `tools/normalize-go.py --emit`; `--check` fails if this file is not what the
  normalizer emits now.

  For the packages whose declarations are emitted (`DECL_PACKAGES` and the
  program packages in tools/normalize-go.py), four more tables, printed
  after the first in the same way: every emitted `<prefix>Sig`, each
  package's parsed type declarations `<pkg>Types`, each package's name
  `<pkg>Package`, and each program package's parsed package-level
  declarations `<pkg>Decls`, when it has any.
-/
import GoFips140Lean.Go.Surface
'''


def emit_ast_table(built):
    """GoFips140Lean/Generated/AstTable.lean, from the manifest's derived files."""
    out = [AST_TABLE_HEADER.rstrip("\n")]
    for module in dict.fromkeys(pf.lean_module for pf, _records in built):
        out.append("import %s" % module)
    out.append("")
    entries = []
    for pf, records in built:
        for r in records:
            entries.append('("%s", %s.%sSurface)' % (r.table_name, pf.lean_namespace, r.fn.prefix))
    if not entries:
        sys.exit("normalize-go: the manifest derives no function; AstTable would be empty")
    out.append("def Go.Generated.astTable : List (String × List Go.Surface.SStmt) :=")
    out.append("  [ " + "\n  , ".join(entries))
    out.append("  ]")
    sigs, types, pkgs = [], [], []
    for pf, records in built:
        for r in records:
            if r.sig_src is not None:
                sigs.append('("%s", %s.%sSig)' % (r.table_name, pf.lean_namespace, r.fn.prefix))
    seen = []
    decls = []
    for pf, _records in built:
        group = [(q, rs) for q, rs in built if q.package == pf.package]
        if is_decl_package(group) and pf.package not in seen:
            seen.append(pf.package)
            pre = decl_prefix(pf.package)
            types.append('("%s", %s.%sTypes)' % (pf.package, pf.lean_namespace, pre))
            pkgs.append('("%s", %s.%sPackage)' % (pf.package, pf.lean_namespace, pre))
            if group_link(group, "link_with") and not has_link_sets(group) \
                    and not is_linked_prog(group):
                types.append('("%s%s", %s.%sLinkOwnTypes)'
                             % (pf.package, LINK_TYPES_SUFFIX, pf.lean_namespace, pre))
                pkgs.append('("%s%s", %s.%sPackage)'
                            % (pf.package, LINK_TYPES_SUFFIX, pf.lean_namespace, pre))
            for _q, stem in pending_type_files(group):
                types.append('("%s#%s", %s.%s%sTypes)'
                             % (pf.package, stem, pf.lean_namespace, pre, cap_first(stem)))
                pkgs.append('("%s#%s", %s.%sPackage)'
                            % (pf.package, stem, pf.lean_namespace, pre))
            if link_records(group) and link_decls(group, ROOT):
                decls.append('("%s", %s.%sLinkDecls)' % (pf.package, pf.lean_namespace, pre))
            elif is_prog_package(group) and prog_decls(group, ROOT)[0]:
                decls.append('("%s", %s.%sDecls)' % (pf.package, pf.lean_namespace, pre))
    def table(name, ty, items):
        out.append("")
        out.append("def Go.Generated.%s : List (String × %s) :=" % (name, ty))
        out.append("  [ " + "\n  , ".join(items) + "\n  ]" if items else "  []")
    table("sigTable", "Go.Surface.SSig", sigs)
    table("typesTable", "List Go.Surface.STypeDecl", types)
    table("packageTable", "String", pkgs)
    table("declsTable", "List Go.Surface.SStmt", decls)
    out.append("")
    return "\n".join(out)


def extract_signature(text, name, source="the pinned source", recv="-"):
    """The source text of `func <name>(...)` from the end of the name to the
    body's `{` (exclusive), whitespace-trimmed: e.g. `(x, y []byte) int`.

    Located exactly as `extract_body` locates the body, by `goscan`. For a
    method the receiver is skipped: the result is the method's own parameter
    and result lists, which `go-oracle asts` reads as a plain function's."""
    data = text.encode("utf-8")
    try:
        decls = goscan.find_functions(data)
    except goscan.GoScanError as e:
        sys.exit("normalize-go: %s: %s" % (source, e))
    found = [d for d in decls if d.recv == recv and d.name == name]
    if len(found) != 1:
        sys.exit("normalize-go: %d top-level funcs named %s in %s" % (len(found), name, source))
    d = found[0]
    head = data[d.func_offset : d.body_start - 1].decode("utf-8")
    rest = head[len("func"):].lstrip()
    if recv != "-":
        # The receiver list is the first parenthesised group; skip it by token.
        try:
            toks = goscan.tokens(rest.encode("utf-8"))
        except goscan.GoScanError as e:
            sys.exit("normalize-go: %s: func (%s).%s: %s" % (source, recv, name, e))
        depth = 0
        close = None
        for t in toks:
            if t.kind == "punct" and t.text == b"(":
                depth += 1
            elif t.kind == "punct" and t.text == b")":
                depth -= 1
                if depth == 0:
                    close = t.end
                    break
        if not toks or toks[0].text != b"(" or close is None:
            sys.exit("normalize-go: %s: func (%s).%s: no receiver list" % (source, recv, name))
        rest = rest.encode("utf-8")[close:].decode("utf-8").lstrip()
    if not rest.startswith(name):
        sys.exit(
            "normalize-go: %s: func %s: expected the name after `func`, found %r"
            % (source, name, rest[:20])
        )
    return rest[len(name):].strip()


# ---------------------------------------------------------------------------
# Declarations: signatures, type declarations and the package clause.
#
# For the packages in DECL_PACKAGES the generated module also carries, per
# function, the function's head (`<prefix>SigSrc`, parsed by the `go_sig`
# grammar into `<prefix>Sig`), and, per package, every top-level `type`
# declaration of its pinned files (`<pkg>TypesSrc`, parsed by `go_typedecl`
# into `<pkg>Types`) and its package clause (`<pkg>PackageSrc`, parsed by
# `go_package` into `<pkg>Package`). `<pkg>` is the package path in camel
# case (`nistec/fiat` is `nistecFiat`).
#
# The text of a declaration is normalized by ONE mechanical step,
# `decl_text`: comments are removed, and the gap between two tokens becomes
# nothing if it was empty, `; ` if it holds a line break where Go's own
# semicolon rule puts a `;` (the previous token can end a statement and the
# next is not `}`), and one space otherwise. So a declaration written over
# several lines becomes one line with the `;` Go would read there
# (`type P256Element struct {\n\t// comment\n\tx T\n}` becomes
# `type P256Element struct { x T }`), and no token changes. Declarations of
# one package are joined with `; `, in manifest file order and source order.
# `go-oracle asts` checks the result against go/parser's reading of the
# pinned files themselves, so the step is trusted to Go rather than to
# argument.

# The packages whose declarations are emitted. Others keep their modules
# exactly as before; adding one is a deliberate edit. `nistec` holds the
# point files, whose heads and type declarations are emitted (with the
# rewrites of NISTEC_REWRITE) ahead of their translation.
DECL_PACKAGES = frozenset({"nistec/fiat", "nistec"})

# The packages whose functions' heads (`<prefix>SigSrc` and `<prefix>Sig`) are
# emitted: the DECL_PACKAGES, and math/bits, whose heads have named results
# and whose file has no type declaration (so it has no `## Declarations`
# section and no package entry in `--fragments`).
SIG_PACKAGES = DECL_PACKAGES | frozenset({"math/bits"})

# The functions of a SIG_PACKAGES package whose heads are NOT emitted:
# `boothW5` and `boothW6`, whose two unnamed results, `(uint8, int)`, the
# `go_sig` grammar has no rule for and `go-oracle asts` refuses. Both are
# deferred with the other functions of two results, and keep their
# refusal lines. Adding to this set must be a deliberate edit.
SIG_DEFERRED = frozenset({("reference/go1.24.7/nistec/p256.go", "-", "boothW5"),
                          ("reference/go1.24.7/nistec/p256.go", "-", "boothW6")})

# The pinned files whose functions' heads are emitted though the functions
# are not whole: the edwards25519 point file, whose heads (one of them
# variadic, `checkInitialized(points ...*Point)`) are parsed, and checked by
# `go-oracle asts` against the pinned file; and the edwards25519 table file,
# whose heads (`SelectInto(dest *projCached, x int8)`) are parsed the same
# way. The functions of both are now link functions.
#
# A file here with no link functions also has its type declarations emitted
# ahead of its translation (`pending_type_files`), as `<pkg><Stem>TypesSrc`
# and their parse `<pkg><Stem>Types`, `<Stem>` the file's base name with its
# first letter raised (`edwards25519TablesTypes`): they are in no type table
# yet, and `go-oracle asts` checks them against the pinned file as the
# package entry `<package>#<stem>` (`edwards25519#tables`). Once the file's
# functions are link functions, its declarations are the link section's
# (`<pkg>LinkOwnTypes`) instead.
SIG_FILES = frozenset({POINT_FILE, TABLES_FILE})


def pending_type_files(group):
    """[(pf, stem)] for the files of `group` in SIG_FILES that have no link
    functions, in manifest order: the files whose type declarations are
    emitted ahead of their translation (see SIG_FILES)."""
    out = []
    for pf, _records in group:
        if pf.path in SIG_FILES and not pf.link:
            out.append((pf, os.path.splitext(os.path.basename(pf.path))[0]))
    return out


def emit_pending_types(group):
    """The `## Type declarations ahead of translation` section of a module:
    for each of `pending_type_files(group)`, its type declarations as text
    and as their parse."""
    files = pending_type_files(group)
    if not files:
        return []
    pre = decl_prefix(group[0][0].package)
    out = [PENDING_TYPES_SECTION, ""]
    for pf, stem in files:
        types = extract_type_decls(read_pinned(pf, ROOT), pf.path)
        if not types:
            sys.exit("normalize-go: %s: a file of SIG_FILES with no type declaration" % pf.path)
        name = "%s%sTypes" % (pre, cap_first(stem))
        out.append("/-- The %d type declarations of %s, normalized and joined with `; `. -/"
                   % (len(types), os.path.basename(pf.path)))
        out.append("def %sSrc : String :=" % name)
        out.append("  " + lean_str("; ".join(types)))
        out.append("")
        out.append("set_option maxRecDepth %d in" % SURFACE_MAX_REC_DEPTH)
        out.append("/-- The type declarations of %s, parsed by the `go_typedecl` grammar. -/"
                   % os.path.basename(pf.path))
        out.append("def %s : List Go.Surface.STypeDecl :=" % name)
        out.append("  fromExternal go_typedecl " + lean_str("; ".join(types)))
        out.append("")
    return out[:-1]


PENDING_TYPES_SECTION = '''
/-! ## Type declarations ahead of translation

  The type declarations of each pinned file whose functions' heads are
  emitted ahead of their translation and that has no link function yet
  (`SIG_FILES` and `pending_type_files` in tools/normalize-go.py),
  normalized by `decl_text` as the other type declarations are, and parsed
  by the `go_typedecl` grammar. They are in no type table yet.
  `tools/oracle-check.sh asts` compares each parse with go/parser's reading
  of the same text, and that text with go/parser's reading of the pinned
  file.
-/'''


def decl_prefix(package):
    """The Lean name prefix of a package's declarations: the path in camel
    case, `nistec/fiat` -> `nistecFiat`."""
    parts = [p for p in package.replace("_", "/").split("/") if p]
    return parts[0] + "".join(p[:1].upper() + p[1:] for p in parts[1:])


def decl_text(data, toks):
    """The normalized text of the tokens `toks` of `data` (see above)."""
    out = []
    for k, t in enumerate(toks):
        if k > 0:
            prev = toks[k - 1]
            gap = data[prev.end : t.start]
            if gap:
                if t.nl_before and goscan.ends_stmt_at(toks, k - 1) and t.text != b"}":
                    out.append("; ")
                else:
                    out.append(" ")
        out.append(t.text.decode("utf-8"))
    return "".join(out)


def extract_sig_src(text, name, source="the pinned source", recv="-"):
    """The head of `func <name>`, from `func` up to the body's `{` (exclusive),
    normalized by `decl_text`: e.g.
    `func (e *P256Element) Add(t1, t2 *P256Element) *P256Element`. Located by
    `goscan.find_functions`, as `extract_body` locates the body."""
    data = text.encode("utf-8")
    try:
        decls = goscan.find_functions(data)
    except goscan.GoScanError as e:
        sys.exit("normalize-go: %s: %s" % (source, e))
    found = [d for d in decls if d.recv == recv and d.name == name]
    if len(found) != 1:
        sys.exit("normalize-go: %d top-level funcs named %s in %s" % (len(found), name, source))
    d = found[0]
    head = data[d.func_offset : d.body_start - 1]
    try:
        toks = goscan.tokens(head)
    except goscan.GoScanError as e:
        sys.exit("normalize-go: %s: func %s: %s" % (source, name, e))
    return decl_text(head, toks)


def _top_level_decls(data, source):
    """[(keyword, tokens)] for every top-level declaration of a Go file, in
    source order: the tokens from the keyword to the end of the declaration,
    which is the first token at bracket depth zero after which Go's semicolon
    rule (or an explicit `;`) ends it."""
    try:
        toks = goscan.tokens(data)
    except goscan.GoScanError as e:
        sys.exit("normalize-go: %s: %s" % (source, e))
    out = []
    k = 0
    while k < len(toks):
        start = k
        depth = 0
        while k < len(toks):
            t = toks[k]
            if t.kind == "punct" and t.text in (b"(", b"[", b"{"):
                depth += 1
            elif t.kind == "punct" and t.text in (b")", b"]", b"}"):
                depth -= 1
            if depth == 0 and t.kind == "punct" and t.text == b";":
                break
            last = k + 1 == len(toks)
            if depth == 0 and (last or (toks[k + 1].nl_before and goscan.ends_stmt_at(toks, k))):
                k += 1
                break
            k += 1
        decl = [t for t in toks[start:k] if not (t.kind == "punct" and t.text == b";")]
        if k < len(toks) and toks[k].kind == "punct" and toks[k].text == b";":
            k += 1
        if decl:
            out.append((decl[0].text.decode("utf-8"), decl))
    return out


def split_field_names(decl, source="the pinned source"):
    """A normalized type declaration with every struct field that declares
    several names written as one field per name: `type uint128 struct { lo,
    hi uint64 }` becomes `type uint128 struct { lo uint64; hi uint64 }`.

    THE ONE STEP OF TYPE NORMALIZATION THAT CHANGES TOKENS. The `go_typedecl`
    grammar reads one name per field. By the Go specification the two forms
    are the same type: the same field names, in the same order, with the
    same types and no tags (a tag on such a field is refused here). `go-oracle
    asts` renders a field with several names as one field per name on both
    sides of its check, so the pinned file and the normalized text still
    have to render the same. A declaration with no such field is returned
    unchanged, and only a struct type with no nested braces is rewritten."""
    if " struct { " not in decl or "," not in decl:
        return decl
    head, rest = decl.split(" struct { ", 1)
    if not rest.endswith(" }") or "{" in rest or rest.count("}") != 1:
        sys.exit("normalize-go: %s: %s: a struct with nested braces is not supported here"
                 % (source, decl))
    fields = []
    for field in rest[:-2].split("; "):
        toks = goscan.tokens(field.encode("utf-8"))
        names, k = [], 0
        while k < len(toks) and toks[k].kind == "ident":
            names.append(toks[k].text.decode("utf-8"))
            if k + 1 < len(toks) and toks[k + 1].kind == "punct" and toks[k + 1].text == b",":
                k += 2
            else:
                k += 1
                break
        if len(names) < 2:
            fields.append(field)
            continue
        ty = field.encode("utf-8")[toks[k].start:].decode("utf-8") if k < len(toks) else ""
        # A string literal after the type is a tag (goscan calls it a `lit`
        # too): refused, as the docstring says, not copied to each name.
        if not ty or any(t.kind not in ("ident", "punct", "lit")
                         or t.text[:1] in (b'"', b"`") for t in toks[k:]):
            sys.exit("normalize-go: %s: the struct field %r is not `a, b T` (a tag is "
                     "refused)" % (source, field))
        fields.extend("%s %s" % (n, ty) for n in names)
    return "%s struct { %s }" % (head, "; ".join(fields))


def extract_type_decls(text, source="the pinned source"):
    """Every top-level `type` declaration of a Go file, in source order, each
    normalized by `decl_text` and `split_field_names`. A grouped
    declaration, `type ( … )`, is refused: no pinned file has one, and
    splitting it is not a step this normalizer takes."""
    data = text.encode("utf-8")
    out = []
    for kw, toks in _top_level_decls(data, source):
        if kw != "type":
            continue
        if len(toks) > 1 and toks[1].kind == "punct" and toks[1].text == b"(":
            sys.exit("normalize-go: %s: a grouped `type ( … )` declaration at byte offset %d "
                     "is not supported" % (source, toks[0].start))
        out.append(split_field_names(decl_text(data, toks), source))
    rw = REWRITE_FILES.get(source)
    if rw is not None:
        # A point file's declarations, with its declaration rewrites
        # (`drop-incomparable` where it has one, then `field-qual`; see
        # REWRITE_FILES).
        if rw.get("incomparable"):
            out, _ = drop_incomparable(out, *rw["incomparable"])
        out = [field_qual(d, rw["qualifier"], rw["names"], "%s: %s" % (source, d))[0]
               for d in out]
    return out


def extract_package(text, source="the pinned source"):
    """The package clause of a Go file, `package <name>`, normalized."""
    data = text.encode("utf-8")
    decls = _top_level_decls(data, source)
    if not decls or decls[0][0] != "package" or len(decls[0][1]) != 2:
        sys.exit("normalize-go: %s: no package clause" % source)
    return decl_text(data, decls[0][1])


def package_decls(group, root):
    """(package clause, [type declaration], [file path]) for one package's
    pinned files (`group`, a list of (pf, records)), files in manifest order.
    Every file must have the same package clause. For a program package
    (`is_prog_package`) only the files with a `whole` list, or a `link` list
    without `link_with`, are read: the others hold types (points, tables)
    that no such function uses and that the type table cannot resolve
    (another package's types). A file linked `link_with` another package
    has its types read in its link section instead (`link_own_types`).
    aes's `block` is declared in aes_noasm.go, whose functions are link
    functions only."""
    clauses, types, paths = [], [], []
    # The constants of every file of the package (CONST_LEN_TAG).
    consts = package_int_consts([(q, None) for q, _rs in group], root)
    if is_linked_prog(group):
        # A linked program package (`is_linked_prog`): every file with whole
        # or link functions, link functions linked `link_with` included.
        group = [(pf, rs) for pf, rs in group if pf.whole is not None or pf.link is not None]
    elif is_prog_package(group):
        group = [(pf, rs) for pf, rs in group
                 if pf.whole is not None or (pf.link is not None and not pf.link_with)]
    for pf, _records in group:
        text = read_pinned(pf, root)
        clauses.append(extract_package(text, pf.path))
        # An array length written as a constant of the package (`x
        # [chunk]byte`) is written as its value, as in a link function
        # (CONST_LEN_TAG).
        types.extend(const_len(t, consts)[0] for t in extract_type_decls(text, pf.path))
        paths.append(pf.path)
    if len(set(clauses)) != 1:
        sys.exit("normalize-go: package %s: the files disagree on the package clause: %s"
                 % (group[0][0].package, ", ".join(sorted(set(clauses)))))
    if not types:
        sys.exit("normalize-go: package %s: no type declaration" % group[0][0].package)
    return clauses[0], types, paths


def body_names(src):
    """The identifiers a normalized body uses as names: every identifier
    token that does not follow a `.` (a field or method selector)."""
    toks = goscan.tokens(src.encode("utf-8"))
    return {t.text.decode("utf-8") for k, t in enumerate(toks)
            if t.kind == "ident" and not (k > 0 and toks[k - 1].kind == "punct"
                                          and toks[k - 1].text == b".")}


def const_group_specs(toks):
    """The specs of the grouped constant declaration `toks` (`const ( … )`,
    from the keyword to the closing parenthesis), each a list of tokens
    `NAME = e`, or None unless every spec has that form: one name, no type,
    an explicit value, and no `iota` in it. A spec without a value repeats
    the one before it and `iota` counts the specs, so either would change
    meaning when the spec stands alone; neither is split."""
    if not (len(toks) >= 3 and toks[1].kind == "punct" and toks[1].text == b"("
            and toks[-1].kind == "punct" and toks[-1].text == b")"):
        return None
    specs, cur, depth = [], [], 0
    for k in range(2, len(toks) - 1):
        t = toks[k]
        if t.kind == "punct" and t.text in (b"(", b"[", b"{"):
            depth += 1
        elif t.kind == "punct" and t.text in (b")", b"]", b"}"):
            depth -= 1
        if depth == 0 and t.kind == "punct" and t.text == b";":
            if cur:
                specs.append(cur)
            cur = []
            continue
        cur.append(t)
        if depth == 0 and k + 1 < len(toks) - 1 and toks[k + 1].nl_before \
                and goscan.ends_stmt_at(toks, k):
            specs.append(cur)
            cur = []
    if cur:
        specs.append(cur)
    for s in specs:
        if not (len(s) >= 3 and s[0].kind == "ident" and s[1].kind == "punct"
                and s[1].text == b"="):
            return None
        if any(t.kind == "ident" and t.text == b"iota" for t in s):
            return None
        # `_top_level_decls` drops every `;` token, so two specs written on
        # one line (`a = 1; b = 2`) arrive as one; a second `=` shows it,
        # and such a group is not split.
        if any(t.kind == "punct" and t.text == b"=" for t in s[2:]):
            return None
    return specs or None


def prog_decls(group, root, with_link=False):
    """([normalized declaration], [file path]) for a program package
    (`is_prog_package`): the package-level `const` and `var` declarations its
    whole functions use, in file order (manifest order) and source order,
    each normalized by `decl_text`, and every file of the package.

    A declaration is used when a whole function's body names it, or a used
    declaration does (a constant may be built from another). A body's local
    of the same name would shadow it, and including the declaration then is
    harmless: `Go.pkgOf` only adds a name the body does not read.

    THE ONE REWRITE OF A DECLARATION. The grammar has no rule for
    `var x = e`, so `var x = e` (one name, no type, one value) is written
    `x := e`, which the grammar parses and `Go.pkgOf` reads as the same
    package variable (Go/Lower.lean, "Package declarations"). Both declare
    `x` with the type and value of `e`. `go-oracle asts` checks each text
    against the pinned file's declaration with this one change made. A
    `const` declaration is kept as written. Any other used form (a grouped
    declaration, `var x T = e`, several names) is refused here.

    With `with_link`, for the link section (`emit_link_fns`): the bodies of
    the link functions (after their rewrites) are read too, and those of the
    whole functions only when the package is a program package."""
    wholes = [r for _pf, rs in group for r in rs if r.whole and not r.link]
    if with_link and not is_prog_package(group):
        wholes = []
    used = set()
    for r in wholes:
        used |= body_names(r.src)
    if with_link:
        for _pf, r in link_records(group):
            used |= body_names(r.frag)
            if is_linked_prog(group):
                # The constants the source body names too, those `const-len`
                # wrote away as array lengths (`gcmTagSize`) among them.
                used |= body_names(r.src)
    found, paths = [], []
    for pf, _records in group:
        paths.append(pf.path)
        text = read_pinned(pf, root)
        data = text.encode("utf-8")
        for kw, toks in _top_level_decls(data, pf.path):
            if kw not in ("const", "var"):
                continue
            if toks[1].kind == "punct" and toks[1].text == b"(":
                specs = const_group_specs(toks) if kw == "const" else None
                if specs is not None:
                    # A grouped constant declaration of simple specs: one
                    # entry per spec, each the declaration `const NAME = e`.
                    for spec in specs:
                        found.append((spec[0].text.decode("utf-8"), None, "const-spec",
                                      [toks[0]] + spec, data, pf.path))
                    continue
                names = {t.text.decode("utf-8") for t in toks if t.kind == "ident"}
                found.append((None, names, kw, toks, data, pf.path))
                continue
            found.append((toks[1].text.decode("utf-8"), None, kw, toks, data, pf.path))
    # Close `used` under the declarations' own references.
    changed = True
    while changed:
        changed = False
        for name, _names, _kw, toks, _data, _path in found:
            if name in used:
                refs = {t.text.decode("utf-8") for t in toks[2:] if t.kind == "ident"}
                if not refs <= used:
                    used |= refs
                    changed = True
    out = []
    for name, names, kw, toks, data, path in found:
        if name is None:
            if names & used:
                sys.exit("normalize-go: %s: a grouped `%s ( … )` declaration at byte offset %d "
                         "declares a name a whole function uses; it is not supported"
                         % (path, kw, toks[0].start))
            continue
        if name not in used:
            continue
        if kw == "const":
            out.append(decl_text(data, toks))
            continue
        if kw == "const-spec":
            out.append("const " + decl_text(data, toks[1:]))
            continue
        if not (len(toks) > 3 and toks[1].kind == "ident"
                and toks[2].kind == "punct" and toks[2].text == b"="):
            sys.exit("normalize-go: %s: the package variable %s at byte offset %d is not "
                     "`var %s = e`; no other form is supported" % (path, name, toks[0].start, name))
        out.append("%s := %s" % (name, ellipsis_len(decl_text(data, toks[3:]), path, name)))
    return out, paths


def ellipsis_len(text, path, name):
    """The value `text` of a package variable with an array literal
    `[...]T{e1, …, eN}` at its head written `[N]T{e1, …, eN}`. By the Go
    specification `[...]` in an array literal is the number of its
    elements; the `go` grammar reads an array length as a numeral. Only a
    literal whose elements are all unkeyed is rewritten (a key would set
    the length by index); one with a key is refused. Any other text is
    returned unchanged."""
    data = text.encode("utf-8")
    toks = goscan.tokens(data)
    # goscan reads `...` as three `.` tokens, written together.
    if not (len(toks) > 6 and toks[0].text == b"[" and all(t.text == b"." for t in toks[1:4])
            and toks[1].end == toks[2].start and toks[2].end == toks[3].start
            and toks[4].text == b"]"):
        return text
    k = 5
    while k < len(toks) and not (toks[k].kind == "punct" and toks[k].text == b"{"):
        k += 1
    if k == len(toks) or toks[-1].text != b"}":
        sys.exit("normalize-go: %s: the package variable %s: `[...]T` is not an array literal"
                 % (path, name))
    depth, count, seen = 0, 0, False
    for t in toks[k + 1:-1]:
        if t.kind == "punct" and t.text in (b"(", b"[", b"{"):
            depth += 1
        elif t.kind == "punct" and t.text in (b")", b"]", b"}"):
            depth -= 1
        if depth == 0 and t.kind == "punct" and t.text == b":":
            sys.exit("normalize-go: %s: the package variable %s: a keyed `[...]T` literal is "
                     "not supported" % (path, name))
        if depth == 0 and t.kind == "punct" and t.text == b",":
            count += 1
            seen = False
        else:
            seen = True
    count += 1 if seen else 0
    return text[:toks[1].start] + str(count) + text[toks[3].end:]


def swap_sig_params(sig):
    """The standing mutation behind `oracle-check.sh mutation-asts`' check of
    the signatures against the pinned files: swap the first two parameter
    names of `sig` (the identifiers that open an entry of the parameter list,
    after its `(` or a `,`). Returns (new text, (a, b)) or None when the list
    has fewer than two names."""
    data = sig.encode("utf-8")
    toks = goscan.tokens(data)
    opens = [k for k, t in enumerate(toks) if t.kind == "punct" and t.text == b"("]
    if not opens:
        return None
    # The parameter list is the group after the name: the second `(` of a
    # method (the first is the receiver), the first of a plain function.
    k0 = opens[1] if toks[1].kind == "punct" and toks[1].text == b"(" and len(opens) > 1 else opens[0]
    names = []
    depth = 0
    for k in range(k0, len(toks)):
        t = toks[k]
        if t.kind == "punct" and t.text in (b"(", b"["):
            depth += 1
        elif t.kind == "punct" and t.text in (b")", b"]"):
            depth -= 1
            if depth == 0:
                break
        elif depth == 1 and t.kind == "ident" and toks[k - 1].kind == "punct" \
                and toks[k - 1].text in (b"(", b","):
            names.append(t)
    if len(names) < 2:
        return None
    a, b = names[0], names[1]
    out = data[: a.start] + b.text + data[a.end : b.start] + a.text + data[b.end :]
    return out.decode("utf-8"), (a.text.decode("utf-8"), b.text.decode("utf-8"))


FRAGMENT_MUTATIONS = ("drop-statement", "swap-sig-params", "bump-vars", "drop-vars",
                      "bump-link-types")


def mutate_vars(vs, how):
    """The standing mutations behind `oracle-check.sh mutation-asts`' checks
    of a program package's declarations against the pinned files: on the
    list of normalized declarations `vs`, `bump-vars` increases by one the
    first integer literal of the last declaration (feOne's first limb in the
    field package), and `drop-vars` removes the last declaration. Returns
    (new list, description) or None."""
    if not vs:
        return None
    if how == "drop-vars":
        return vs[:-1], "dropped %r" % vs[-1]
    toks = goscan.tokens(vs[-1].encode("utf-8"))
    for t in toks:
        if t.kind == "lit" and t.text[:1].isdigit() and t.text.isdigit():
            b = vs[-1].encode("utf-8")
            new = (b[: t.start] + str(int(t.text) + 1).encode() + b[t.end :]).decode("utf-8")
            return vs[:-1] + [new], "%r -> %r" % (vs[-1], new)
    return None


def mutate_fragment(frag):
    """The standing mutation behind `oracle-check.sh mutation-asts`' check of
    the originals: remove the first line that is one whole simple statement
    (it ends in `;`, opens no block and has balanced brackets). The result
    still parses, with one statement fewer, so only a comparison against the
    original text can notice it. Returns (new text, removed line) or None."""
    lines = frag.split("\n")
    for i, ln in enumerate(lines):
        t = ln.strip()
        if (t.endswith(";") and len(t) > 1 and "{" not in t and "}" not in t
                and t.count("(") == t.count(")") and t.count("[") == t.count("]")):
            return "\n".join(lines[:i] + lines[i + 1:]), t
    return None


def fragments_json(built, root):
    """`--fragments`: a JSON array of {name, signature, fragment, original,
    rewrites}, manifest order, and for a DECL_PACKAGES function also
    `sigsrc` (its normalized head, `<prefix>SigSrc`) and `sigfile` (the
    absolute path of its pinned file). After the functions, one entry per
    DECL_PACKAGES or program package, {name, decls, package, declfiles}:
    the package path, its normalized type declarations (`<pkg>TypesSrc`),
    its package clause (`<pkg>PackageSrc`) and the absolute paths of the
    pinned files they are read from; and for a program package `varfiles`
    (the absolute paths of all its pinned files), `varusers` (the names of
    its whole functions' entries) and, when it has package-level
    declarations, `vars` (`<pkg>DeclsSrc`), which `go-oracle asts` prints as
    a `#vars` line. go-oracle checks `vars` against the pinned files both
    ways: each declaration is the pinned one, and every pinned package-level
    declaration a `varusers` body names is there.
    `go-oracle asts` prints a `#sig` line per `sigsrc` and a `#types` and a
    `#package` line per package entry, and checks each normalized text against
    its reading of the pinned files. `original` is the function's body BYTE-EXACT
    from the pinned file (`GoSrc`); `rewrites` lists the manifest rewrite tags
    applied to the fragment (empty for most functions). `tools/oracle-check.sh
    asts` renders the original and the fragment with go/parser and requires
    the two to agree for every function without a rewrite, which checks the
    normalization pass itself (comment stripping, `;` insertion, dedent,
    slash-minus spacing) against Go's own reading.

    NORMALIZE_GO_MUTATE_FRAGMENTS=drop-statement plants `mutate_fragment` in the
    first fragment without a rewrite that it applies to (named on stderr), and
    NORMALIZE_GO_MUTATE_FRAGMENTS=swap-sig-params plants `swap_sig_params` in
    the first `sigsrc` with two parameter names (named on stderr).
    NORMALIZE_GO_MUTATE_FRAGMENTS=bump-vars and drop-vars plant
    `mutate_vars` in the first program package with declarations, and
    bump-link-types plants `bump-vars` in the link files' own type
    declarations of the first package with `link_with` (the last of them is
    the table file's, which has no rewrite of its own)."""
    mutate = os.environ.get("NORMALIZE_GO_MUTATE_FRAGMENTS")
    if mutate and mutate not in FRAGMENT_MUTATIONS:
        sys.exit("normalize-go: unknown NORMALIZE_GO_MUTATE_FRAGMENTS=%r (known: %s)"
                 % (mutate, ", ".join(FRAGMENT_MUTATIONS)))
    check_rename_counts(built)
    out = []
    for pf, records in built:
        text = read_pinned(pf, root)
        for r in records:
            frag = r.frag
            if mutate == "drop-statement" and not r.applied:
                m = mutate_fragment(frag)
                if m is not None:
                    frag = m[0]
                    sys.stderr.write("normalize-go: NORMALIZE_GO_MUTATE_FRAGMENTS: %s: dropped %r\n"
                                     % (r.table_name, m[1]))
                    mutate = None
            entry = {
                "name": r.table_name,
                "signature": extract_signature(text, r.fn.name, pf.path, r.fn.receiver),
                "fragment": frag,
                "original": r.go_src,
                "rewrites": list(r.applied),
            }
            if r.sig_src is not None:
                sig = r.sig_src
                if mutate == "swap-sig-params":
                    m = swap_sig_params(sig)
                    if m is not None:
                        sig = m[0]
                        sys.stderr.write("normalize-go: NORMALIZE_GO_MUTATE_FRAGMENTS: %s: swapped "
                                         "%s and %s in the signature\n" % (r.table_name, m[1][0], m[1][1]))
                        mutate = None
                entry["sigsrc"] = sig
                entry["sigfile"] = os.path.join(root, pf.path)
            elif CONST_LEN_TAG in r.applied:
                # A `const-len` body without a head (a refused function of a
                # file of CONST_LEN_FILES): the pinned file whose package's
                # constants tools/oracle-check.sh gives go-oracle to read the
                # original with. With no `sigsrc`, no `#sig` line is printed.
                entry["sigfile"] = os.path.join(root, pf.path)
            if FIELD_QUAL_TAG in r.applied:
                # The qualifier and names `field-qual` wrote away: go-oracle
                # reads the pinned head (sigLine) and, through
                # tools/oracle-check.sh, the original body with the same
                # rewrite made. The called names (`funcs`) are among them:
                # go-oracle writes `aes.EncryptBlockInternal` away as it
                # writes `aes.Block`.
                rw = REWRITE_FILES[pf.path]
                entry["stripqual"] = rw["qualifier"]
                entry["stripnames"] = list(rw["names"]) + list(rw.get("funcs", ()))
            if RENAME_TAG in r.applied:
                # The renames of the file: go-oracle reads the pinned head
                # (sigLine) and, through tools/oracle-check.sh, the original
                # body with the same names written.
                entry["renames"] = dict(FILE_RENAMES[pf.path])
            out.append(entry)
    seen = []
    for pf, _records in built:
        group = [(q, rs) for q, rs in built if q.package == pf.package]
        if not is_decl_package(group) or pf.package in seen:
            continue
        seen.append(pf.package)
        clause, types, paths = package_decls(group, root)
        entry = {
            "name": pf.package,
            "decls": "; ".join(types),
            "package": clause,
            "declfiles": [os.path.join(root, p) for p in paths],
        }
        prw = [REWRITE_FILES.get(p) for p in paths]
        if any(prw):
            # The package's declarations were read with their files'
            # rewrites (`extract_type_decls`): go-oracle reads the pinned
            # files with the same one, which every file must have.
            if any(r != prw[0] for r in prw) or prw[0].get("incomparable"):
                sys.exit("normalize-go: %s: the files of a package entry must have one "
                         "rewrite, with no zero-size field removed" % pf.package)
            entry["stripqual"] = prw[0]["qualifier"]
            entry["stripnames"] = list(prw[0]["names"])
        # A package linked `link_with` another reads its link functions'
        # package variables in its link section (`link_vars`), unless it is
        # a linked program package (`is_linked_prog`), whose link section
        # declares them as the plain one does.
        lw = bool(group_link(group, "link_with")) and not is_linked_prog(group)
        if is_prog_package(group) or (link_records(group) and link_decls(group, root)):
            # With link functions, the declarations are the link section's
            # (`<pkg>LinkDecls`), which hold the whole functions' too; with
            # `link_with`, the whole functions' only (see `link_decls`).
            vs, vpaths = prog_decls(group, root,
                                    with_link=bool(link_records(group)) and not lw)
            if mutate in ("bump-vars", "drop-vars"):
                m = mutate_vars(vs, mutate)
                if m is not None:
                    vs = m[0]
                    sys.stderr.write("normalize-go: NORMALIZE_GO_MUTATE_FRAGMENTS: %s: %s\n"
                                     % (pf.package, m[1]))
                    mutate = None
            if vs:
                entry["vars"] = "; ".join(vs)
            entry["varfiles"] = [os.path.join(root, p) for p in vpaths]
            entry["varusers"] = [r.table_name for _q, rs in group for r in rs
                                 if r.whole and not (lw and r.link)
                                 and (r.link or is_prog_package(group))]
        out.append(entry)
        if lw and not has_link_sets(group):
            # Linked sets (`link_sets`) use the package's own declarations,
            # the entry above, and have no `<pkg>LinkOwnTypes`.
            # The link files' own type declarations (`<pkg>LinkOwnTypes`),
            # with their rewrites: go-oracle reads the pinned files with the
            # same rewrites made (`stripqual`, `dropfield`).
            lfs = link_files(group)
            rw = link_files_rewrite(lfs, root)
            own = link_own_types(group, root)
            if mutate == "bump-link-types":
                m = mutate_vars(own, "bump-vars")
                if m is not None:
                    own = m[0]
                    sys.stderr.write("normalize-go: NORMALIZE_GO_MUTATE_FRAGMENTS: %s: %s\n"
                                     % (pf.package + LINK_TYPES_SUFFIX, m[1]))
                    mutate = None
            lentry = {
                "name": pf.package + LINK_TYPES_SUFFIX,
                "decls": "; ".join(own),
                "package": clause,
                "declfiles": [os.path.join(root, q.path) for q in lfs],
            }
            if rw is not None:
                lentry["stripqual"] = rw["qualifier"]
                lentry["stripnames"] = list(rw["names"])
                if rw.get("incomparable"):
                    lentry["dropfield"] = list(rw["incomparable"])
            out.append(lentry)
        for q, stem in pending_type_files(group):
            # The type declarations of a file emitted ahead of its
            # translation (`<pkg><Stem>Types`; see SIG_FILES), with no
            # rewrite.
            if q.path in REWRITE_FILES:
                sys.exit("normalize-go: %s: a file whose type declarations are emitted ahead of "
                         "its translation may have no rewrites" % q.path)
            out.append({
                "name": "%s#%s" % (pf.package, stem),
                "decls": "; ".join(extract_type_decls(read_pinned(q, root), q.path)),
                "package": clause,
                "declfiles": [os.path.join(root, q.path)],
            })
    if mutate:
        sys.exit("normalize-go: NORMALIZE_GO_MUTATE_FRAGMENTS=%s: no fragment to change" % mutate)
    return json.dumps(out, indent=2, ensure_ascii=False) + "\n"


BODIES_MUTATIONS = ("bodies-off-by-one",)


def bodies_records(path, data):
    """The `--bodies` lines for one file's bytes: one per top-level function
    with a body, in source order (see tools/go-oracle/main.go for the format).

    Built on `goscan.find_functions` and nothing else. Honours the test-only
    NORMALIZE_GO_MUTATE=bodies-off-by-one (every body_end minus one), which
    `tools/oracle-check.sh mutation-bodies` uses to prove the comparison can
    fail."""
    mutate = os.environ.get("NORMALIZE_GO_MUTATE")
    if mutate and mutate not in BODIES_MUTATIONS:
        sys.exit("normalize-go: unknown NORMALIZE_GO_MUTATE=%r (known: %s)"
                 % (mutate, ", ".join(BODIES_MUTATIONS)))
    try:
        decls = goscan.find_functions(data)
    except goscan.GoScanError as e:
        sys.exit("normalize-go: %s: %s" % (path, e))
    out = []
    for d in decls:
        end = d.body_end - 1 if mutate == "bodies-off-by-one" else d.body_end
        out.append("%s\t%d\t%s\t%s\t%d\t%d"
                   % (path, d.func_offset, d.recv, d.name, d.body_start, end))
    return out


def bodies_mode(paths):
    """`--bodies FILE...`: print the records for every file, files sorted."""
    if len(set(paths)) != len(paths):
        sys.exit("normalize-go: --bodies: a file was given more than once")
    for path in sorted(paths):
        try:
            with open(path, "rb") as f:
                data = f.read()
        except OSError as e:
            sys.exit("normalize-go: %s" % e)
        for line in bodies_records(path, data):
            print(line)
    return 0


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

    # Regression: a body holding a rune literal that contains a brace.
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

    # Separators from the token stream (Go's automatic-semicolon rule, minus
    # any separator before a `}` or at the end of the body).
    def sep(text):
        return "\n".join(insert_separators(text.split("\n")))

    expect("selftest_sep_multiline_literal",
           sep("x := T{\n\ta: 1,\n\tb: 2,\n}\ny = x"),
           "x := T{\n\ta: 1,\n\tb: 2,\n};\ny = x")
    expect("selftest_sep_trailing_operator",
           sep("a := b +\n\tc\nd = a"), "a := b +\n\tc;\nd = a")
    expect("selftest_sep_multiline_call",
           sep("f(a,\n\tb)\ng()"), "f(a,\n\tb);\ng()")
    expect("selftest_sep_comment_between",
           mechanical("\n\ta := b\n\t// note\n\tc = d\n"), "a := b;\n\nc = d")
    expect("selftest_sep_no_trailing: before } and at the end",
           sep("for i := 0; i < n; i++ {\n\tv = q\n}"),
           "for i := 0; i < n; i++ {\n\tv = q\n}")
    expect("selftest_slash_minus: a/-b", space_slash_minus("a/-b"), "a/ -b")
    expect("selftest_slash_minus: x*y/-z", space_slash_minus("x*y/-z"), "x*y/ -z")
    expect("selftest_slash_minus: a / -b unchanged", space_slash_minus("a / -b"), "a / -b")
    expect("selftest_slash_minus: a/ -b unchanged", space_slash_minus("a/ -b"), "a/ -b")
    expect("selftest_slash_minus: inside a string, unchanged",
           space_slash_minus('s := "/-"'), 's := "/-"')
    expect("selftest_slash_minus: two in one line",
           space_slash_minus("a/-b + c/-d"), "a/ -b + c/ -d")
    expect("selftest_slash_minus: through mechanical",
           mechanical("\n\treturn x*y/-z\n"), "return x*y/ -z")
    expect("selftest_sep_incr", sep("x++\ny = 1"), "x++;\ny = 1")
    expect("selftest_sep_decr", sep("x--\ny = 1"), "x--;\ny = 1")
    expect("selftest_sep_incr_break", sep("w++\nbreak"), "w++;\nbreak")
    expect("selftest_sep_not_incr: `a + +b` has a gap", sep("a := b + +\nc"), "a := b + +\nc")
    expect("selftest_sep_not_incr: `+++` is `++` then `+`", sep("a := b+++\nc"), "a := b+++\nc")
    expect("selftest_sep_nested",
           sep("if c {\n\tpanic(x)\n}\nreturn y"),
           "if c {\n\tpanic(x)\n};\nreturn y")

    # The six subtle bodies: the separated text is frozen here (it is what
    # SubtleSrc.lean holds), so a change to the pass shows up as a diff.
    frozen = {
        'ConstantTimeCompare':
            'if len(x) != len(y) {\n    return 0\n};\n\nvar v byte;\n\nfor i := 0; i < len(x); i++ {\n    v |= x[i] ^ y[i]\n};\n\nreturn ConstantTimeByteEq(v, 0)',
        'ConstantTimeSelect':
            'return ^(v-1)&x | (v-1)&y',
        'ConstantTimeByteEq':
            'return int((uint32(x^y) - 1) >> 31)',
        'ConstantTimeEq':
            'return int((uint64(uint32(x^y)) - 1) >> 63)',
        'ConstantTimeCopy':
            'if len(x) != len(y) {\n    panic("subtle: slices have different lengths")\n};\n\nxmask := byte(v - 1);\nymask := byte(^(v - 1));\nfor i := 0; i < len(x); i++ {\n    x[i] = x[i]&xmask | y[i]&ymask\n}',
        'ConstantTimeLessOrEq':
            'x32 := int32(x);\ny32 := int32(y);\nreturn int(((x32 - y32 - 1) >> 31) & 1)',
    }
    try:
        files = manifest.load_manifest(MANIFEST)
        manifest.verify_pins(files, ROOT)
    except manifest.ManifestError as e:
        failures.append("selftest_sep_existing_bodies\n    manifest: %s" % e)
        files = []
    nbodies = 0
    for pf in files:
        if pf.out is None:
            continue
        text = read_pinned(pf, ROOT)
        for fn in pf.functions:
            if fn.receiver != "-" or fn.name not in frozen:
                continue  # the frozen texts are constant_time.go's six
            body = goscan.strip_comments(extract_body(text, fn.name, pf.path).encode("utf-8")).decode("utf-8")
            lines = dedent(trim_padding([ln.expandtabs(TAB_WIDTH) for ln in body.split("\n")]))
            expect("selftest_sep_existing_bodies: %s" % fn.name,
                   "\n".join(insert_separators(lines)), frozen.get(fn.name))
            nbodies += 1
    expect("selftest_sep_existing_bodies: count", nbodies, 6)

    # Comments are understood now, so an apostrophe or a brace in one is
    # just comment text; a genuinely malformed rune literal is still refused.
    expect("extract_body: apostrophe in a comment",
           extract_body("func F() {\n\t// don't {\n\treturn\n}\n", "F"),
           "\n\t// don't {\n\treturn\n")
    refuses("extract_body: unterminated rune literal",
            lambda: extract_body("func F() {\n\tx := 'ab'\n}\n", "F"))
    expect("extract_body: a function located by find_functions, not by regex",
           extract_body("func (t T) F() {\n\tbad\n}\nfunc F() {\n\tgood\n}\n", "F"),
           "\n\tgood\n")
    refuses("extract_body: a bodyless declaration is not a body",
            lambda: extract_body("func F(p []byte)\n\nfunc G() {\n}\n", "F"))

    # check_fragment_safe: raw strings refused (naming the offset), interpreted
    # strings and comments allowed.
    refuses("selftest_refuse_raw: check_fragment_safe",
            lambda: check_fragment_safe("F", "\n\ts := `x`\n"))
    check_fragment_safe("F", "\n\ts := \"x\" // c\n\t/* d */\n")

    # mechanical strips comments BEFORE inserting separators.
    expect("mechanical: line comment does not take the separator",
           mechanical("\n\ta := b // why\n\tc = d\n"), "a := b;\nc = d")
    expect("mechanical: multi-line block comment",
           mechanical("\n\ta := b /* why\n\tmore */\n\tc = d\n"),
           "a := b;\n\nc = d")

    selftest_goscan(failures, expect)
    selftest_manifest(failures, expect)

    if failures:
        print("normalize-go: selftest FAIL")
        for f in failures:
            print("  " + f)
        return 1
    print("normalize-go: selftest PASS")
    return 0


def selftest_goscan(failures, expect):
    """The tokenizer's regions, errors, comment stripping and function finder."""
    G = goscan

    def regions(src):
        return [(r.kind, r.start, r.end) for r in G.scan_regions(src)]

    def scan_error(label, src, offset, *fragments):
        try:
            G.scan_regions(src)
        except G.GoScanError as e:
            for frag in (str(offset),) + fragments:
                if frag not in str(e):
                    failures.append("%s\n    message %r lacks %r" % (label, str(e), frag))
            return
        failures.append("%s\n    expected GoScanError, got a result" % label)

    def funcs(src):
        return [(d.recv, d.name) for d in G.find_functions(src)]

    expect("selftest_line_comment_brace", regions(b"x // {\ny"),
           [("line_comment", 2, 6)])
    expect("selftest_block_comment_brace", regions(b"x /* } */ y"),
           [("block_comment", 2, 9)])
    expect("selftest_string_brace", regions(b'x "{" y'), [("string", 2, 5)])
    expect("selftest_raw_string_comment", regions(b"x `/* not a comment */` y"),
           [("raw_string", 2, 23)])
    expect("selftest_rune_brace", regions(b"x '{' y"), [("rune", 2, 5)])
    expect("selftest_rune_escape", regions(b"x '\\'' y"), [("rune", 2, 6)])
    expect("rune: multibyte", regions("'©'".encode()), [("rune", 0, 4)])
    expect("string: escaped quote", regions(b'"a\\"{"'), [("string", 0, 6)])
    scan_error("selftest_unterminated_block", b"ab /* x", 3, "block comment")
    scan_error("selftest_unterminated_string", b'ab "x\n', 3, "string")
    scan_error("selftest_unterminated_raw", b"ab `x", 3, "raw string")
    scan_error("selftest_unterminated_rune", b"ab 'x", 3, "rune")
    scan_error("rune: two characters", b"ab 'xy'", 3, "rune")

    expect("selftest_strip_comments",
           G.strip_comments(b"a // x\nb /* y */ c /* \n */ d"),
           b"a \nb   c \n d")

    text = "// ©\n\"x\"\n"
    got = regions(text.encode())
    expect("selftest_utf8_offsets", got, [("line_comment", 0, 5), ("string", 6, 9)])
    expect("selftest_utf8_offsets: one more than the code-point index",
           got[1][1], text.index('"x"') + 1)

    expect("selftest_func_in_literal",
           regions(b'var s = "func f() {"\n// func g() {\n'),
           [("string", 8, 20), ("line_comment", 21, 34)])
    expect("selftest_func_in_literal: no function found",
           funcs(b'var s = "func f() {"\n// func g() {\nvar r = `func h() {`\n'), [])

    crlf = b'a\r\n// c\r\nb "x"\r\n'
    expect("selftest_crlf", regions(crlf),
           [("line_comment", 3, 7), ("string", 11, 14)])
    expect("selftest_crlf: strip keeps the CRLF",
           G.strip_comments(crlf), b'a\r\n\r\nb "x"\r\n')

    expect("brace_depth_outside_literals",
           [G.brace_depth_outside_literals(s) for s in
            (b"if x {", b"}", b"'{' // {", b'"{" /* { */', b"`{`", b"f({}, {)")],
           [1, -1, 0, 0, 0, 1])

    # selftest_refuse_raw / selftest_allow_interpreted (only raw
    # strings are refused; interpreted strings pass through to the grammar,
    # because ConstantTimeCopy panics with one and refusing them would break it).
    try:
        G.refuse_literals(b"a := 1\ns := `x`\n", "F")
    except G.GoScanError as e:
        for frag in ("F", "raw_string", "12"):
            if frag not in str(e):
                failures.append("selftest_refuse_raw\n    message %r lacks %r" % (str(e), frag))
    else:
        failures.append("selftest_refuse_raw\n    expected GoScanError, got none")
    try:
        G.refuse_literals(b'panic("subtle: slices have different lengths") // c\n', "F")
    except G.GoScanError as e:
        failures.append("selftest_allow_interpreted\n    raised %s" % e)

    # find_functions.
    src = ("package p\n\nfunc (p *Point[P]) Add(q *Point[P]) {\n\tx\n}\n").encode()
    d = G.find_functions(src)
    expect("find_functions: method with generic receiver",
           [(x.recv, x.name, src[x.body_start:x.body_end], src[x.func_offset:x.func_offset + 4])
            for x in d], [("Point", "Add", b"\n\tx\n", b"func")])
    expect("find_functions: pointer and value receivers",
           funcs(b"func (T) A() {}\nfunc (t *T) B() {}\nfunc C() {}\n"),
           [("T", "A"), ("T", "B"), ("-", "C")])
    src = b"func f(x struct{}) {\n\treturn\n}\n"
    expect("find_functions: braces in the parameters",
           [(x.name, src[x.body_start:x.body_end]) for x in G.find_functions(src)],
           [("f", b"\n\treturn\n")])
    src = (b"func f(h func() hash.Hash, x interface{}) struct{ a int } {\n"
           b"\treturn struct{ a int }{}\n}\n")
    expect("find_functions: braces in the signature's result",
           [(x.name, src[x.body_start:x.body_end]) for x in G.find_functions(src)],
           [("f", b"\n\treturn struct{ a int }{}\n")])
    expect("find_functions: bodyless declarations are omitted",
           funcs(b"//go:linkname foo bar\nfunc foo(p []byte)\n\nfunc g() {\n}\n"
                 b"func h(x int) int\n"),
           [("-", "g")])
    src = b"func f[T any](x T) T {\n\treturn x\n}\nfunc New[H hash.Hash, K ~int](h func() H) *X[H] {}\n"
    expect("find_functions: generic functions",
           [(x.recv, x.name, src[x.body_start:x.body_end]) for x in G.find_functions(src)],
           [("-", "f", b"\n\treturn x\n"), ("-", "New", b"")])
    expect("find_functions: only top-level declarations",
           funcs(b"var f = func() {\n\tfunc g() {}\n}\ntype F func()\n"
                 b"var (\n\th = func() {}\n)\nfunc real() {\n\tx := func() {}\n}\n"),
           [("-", "real")])
    src = b'func f() {\n\ts := "}"\n\tr := \'}\'\n\t// }\n\t/* } */\n}\nfunc g() {}\n'
    expect("find_functions: braces in literals and comments",
           [(x.name, src[x.body_start:x.body_end]) for x in G.find_functions(src)],
           [("f", b'\n\ts := "}"\n\tr := \'}\'\n\t// }\n\t/* } */\n'), ("g", b"")])
    src = "// © ≤\nfunc f() {\n}\n".encode()
    expect("find_functions: func_offset is a byte offset",
           [x.func_offset for x in G.find_functions(src)], [src.index(b"func")])
    expect("selftest_semicolon_decls",
           funcs(b"func a() {}; func b() {}\n"), [("-", "a"), ("-", "b")])

    def find_error(label, src, *fragments):
        try:
            G.find_functions(src)
        except G.GoScanError as e:
            for frag in fragments:
                if frag not in str(e):
                    failures.append("%s\n    message %r lacks %r" % (label, str(e), frag))
            return
        failures.append("%s\n    expected GoScanError, got a result" % label)

    find_error("selftest_stray_close_brace", b"}\nfunc g() {}\n", "byte offset 0")
    find_error("selftest_stray_close_brace: later", b"var x = 1\n)\nfunc g() {}\n",
               "byte offset 10")
    find_error("selftest_brace_on_next_line", b"func f()\n{\n}\n", "byte offset 9")
    find_error("selftest_no_separator", b"func a() {} func b() {}\n", "byte offset 12")

    def refuses(label, thunk):
        try:
            thunk()
        except SystemExit:
            return
        failures.append("%s\n    expected a refusal (SystemExit), got a result" % label)

    refuses("extract_body: two top-level functions with one name",
            lambda: extract_body("func F() {\n}\nfunc F() {\n}\n", "F"))
    refuses("mechanical: unterminated block comment",
            lambda: mechanical("\n\ta := b /* oops\n"))

    try:
        G.find_functions(b"func f() {\n\tx\n")
    except G.GoScanError as e:
        if "byte offset 0" not in str(e):
            failures.append("find_functions: unterminated body message %r" % str(e))
    else:
        failures.append("find_functions: unterminated body\n    expected GoScanError")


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
        with open(os.path.join(ROOT, "reference", "go1.24.7", "constant_time.go"), "rb") as sf:
            src_sha = hashlib.sha256(sf.read()).hexdigest()
        p = write(d, "nofn.toml",
                  '[[file]]\npath = "reference/go1.24.7/constant_time.go"\n'
                  'sha256 = "%s"\npackage = "subtle"\nout = "x.lean"\n'
                  'lean_module = "M"\nlean_namespace = "N"\n'
                  '[[file.function]]\nname = "ConstantTimeNope"\nprefix = "nope"\n'
                  'params = []\n' % src_sha)
        files = mf.load_manifest(p)
        raises("selftest_manifest_missing_function",
               lambda: build(files[0], ROOT, files=files), SystemExit,
               "ConstantTimeNope", "reference/go1.24.7/constant_time.go")

        # Loader strictness: the manifest loader rejects unknown or malformed
        # input rather than guessing. Each case asserts the error text.
        def toml_err(label, text, *fragments):
            p = write(d, "f.toml", text)
            raises(label, lambda: mf.load_manifest(p), mf.ManifestError, *fragments)

        head = ('[[file]]\npath = "a.go"\nsha256 = "%s"\npackage = "subtle"\n' % actual)
        fn = '[[file.function]]\nname = "%s"\nprefix = "%s"\nparams = []\n'
        toml_err("selftest_manifest_unknown_key: file",
                 head + 'shaa = "x"\n', "unknown key 'shaa'", "[[file]]", "a.go")
        toml_err("selftest_manifest_unknown_key: function",
                 head + 'out = "x.lean"\nlean_module = "M"\nlean_namespace = "N"\n'
                 + fn % ("A", "a") + 'parms = []\n',
                 "unknown key 'parms'", "[[file.function]]", "(A)")
        toml_err("selftest_manifest_unknown_key: rewrite",
                 head + 'out = "x.lean"\nlean_module = "M"\nlean_namespace = "N"\n'
                 + fn % ("A", "a") + '[[file.function.rewrite]]\ntag = "t"\nneedle = "n"\n'
                 'replacement = "r"\nwhy = "w"\nwhy_not = "x"\n',
                 "unknown key 'why_not'", "[[file.function.rewrite]]", "rewrite[0]")
        toml_err("selftest_manifest_unknown_key: top level",
                 head + '[extra]\nx = 1\n', "unknown key 'extra'", "top level")
        toml_err("selftest_manifest_non_table: file",
                 'file = [1]\n', "file[0]", "must be a table", "int")
        toml_err("selftest_manifest_non_table: function",
                 head + 'function = ["A"]\n', "function[0]", "must be a table", "str")
        toml_err("selftest_manifest_non_table: rewrite",
                 head + 'out = "x.lean"\nlean_module = "M"\nlean_namespace = "N"\n'
                 + fn % ("A", "a") + 'rewrite = [3]\n', "rewrite[0]", "must be a table")
        toml_err("selftest_manifest_out_needs_module",
                 head + 'out = "x.lean"\nlean_namespace = "N"\n',
                 "a.go", "has 'out'", "lean_module")
        toml_err("selftest_manifest_out_needs_namespace",
                 head + 'out = "x.lean"\nlean_module = "M"\n',
                 "a.go", "has 'out'", "lean_namespace")
        toml_err("selftest_manifest_duplicate_function",
                 head + 'out = "x.lean"\nlean_module = "M"\nlean_namespace = "N"\n'
                 + fn % ("A", "a") + fn % ("A", "b"),
                 "a.go", "duplicate function 'A'")
        mod = 'out = "x.lean"\nlean_module = "M"\nlean_namespace = "N"\n'
        toml_err("selftest_manifest_link_with: only with link functions",
                 head + mod + 'link_with = ["p"]\n' + fn % ("A", "a"),
                 "a.go", "link_with is for a file with link functions")
        toml_err("selftest_manifest_link_with: not with link_name",
                 head + mod + 'link = ["A"]\nlink_with = ["p"]\nlink_name = "q"\n' + fn % ("A", "a"),
                 "a.go", "link_with may not be combined with link_name")
        # With link_imports, link_with makes a linked program package
        # (`is_linked_prog`), as aes/gcm is: the two may be combined.
        p = write(d, "lw.toml", head + mod + 'link = ["A"]\nlink_with = ["p"]\n'
                  'link_imports = ["q"]\n' + fn % ("A", "a"))
        lw = mf.load_manifest(p)[0]
        expect("selftest_manifest_link_with: with link_imports",
               (lw.link_with, lw.link_imports), (["p"], ["q"]))
        # `read_only`: `p.F` for a package under link_imports, or the
        # unqualified name of a function of the package (a link function,
        # which the normalizer checks: `read_only_fns`).
        p = write(d, "ro.toml", head + mod + 'link = ["A"]\nlink_imports = ["q"]\n'
                  'read_only = ["q.F", "A"]\n' + fn % ("A", "a"))
        expect("selftest_manifest_read_only: a qualified and an unqualified name",
               mf.load_manifest(p)[0].read_only, ["q.F", "A"])
        toml_err("selftest_manifest_read_only: a package not under link_imports",
                 head + mod + 'link = ["A"]\nlink_imports = ["q"]\nread_only = ["r.F"]\n'
                 + fn % ("A", "a"), "a.go", "read_only names 'r.F'")
        toml_err("selftest_manifest_read_only: an unqualified name without link functions",
                 head + mod + 'link_imports = ["q"]\nread_only = ["A"]\n' + fn % ("A", "a"),
                 "a.go", "read_only names 'A'")
        toml_err("selftest_manifest_duplicate_prefix",
                 head + 'out = "x.lean"\nlean_module = "M"\nlean_namespace = "N"\n'
                 + fn % ("A", "p") + '[[file]]\npath = "b.go"\nsha256 = "%s"\n'
                 'package = "subtle"\nout = "x.lean"\nlean_module = "M"\n'
                 'lean_namespace = "N"\n' % actual + fn % ("B", "p"),
                 "duplicate Lean prefix 'p'", "namespace N", "a.go", "b.go")
        # A prefix names definitions in its own namespace only, so two
        # packages may each have one (`checkGenericIsExpected` in aes and in
        # aes/gcm).
        p = write(d, "f.toml",
                  head + 'out = "x.lean"\nlean_module = "M"\nlean_namespace = "N"\n'
                  + fn % ("A", "p") + '[[file]]\npath = "b.go"\nsha256 = "%s"\n'
                  'package = "other"\nout = "y.lean"\nlean_module = "M2"\n'
                  'lean_namespace = "N2"\n' % actual + fn % ("B", "p"))
        expect("selftest_manifest_prefix_per_namespace",
               [f.prefix for pf in mf.load_manifest(p) for f in pf.functions], ["p", "p"])
        toml_err("selftest_manifest_shared_out_must_agree",
                 head + 'out = "x.lean"\nlean_module = "M"\nlean_namespace = "N"\n'
                 + fn % ("A", "a") + '[[file]]\npath = "b.go"\nsha256 = "%s"\n'
                 'package = "subtle"\nout = "x.lean"\nlean_module = "M"\n'
                 'lean_namespace = "N2"\n' % actual + fn % ("B", "b"),
                 "share out 'x.lean'", "lean_namespace", "a.go", "b.go")
        # A method is keyed by receiver and name, so `T.F` and a plain `F`
        # are two functions, and `T.F` twice is a duplicate.
        meth = '[[file.function]]\nname = "F"\nreceiver = "T"\nprefix = "%s"\n'
        p = write(d, "f.toml", head + 'out = "x.lean"\nlean_module = "M"\nlean_namespace = "N"\n'
                  + fn % ("F", "f") + meth % "tF")
        expect("selftest_manifest_method_key",
               [(f.receiver, f.name, f.key, f.params) for f in mf.load_manifest(p)[0].functions],
               [("-", "F", "F", []), ("T", "F", "T.F", None)])
        toml_err("selftest_manifest_duplicate_method",
                 head + 'out = "x.lean"\nlean_module = "M"\nlean_namespace = "N"\n'
                 + meth % "a" + meth % "b", "duplicate function 'T.F'")
        toml_err("selftest_manifest_translate_unknown",
                 head + 'out = "x.lean"\nlean_module = "M"\nlean_namespace = "N"\n'
                 'translate = ["G"]\n' + fn % ("F", "f"),
                 "translate names 'G'", "a.go")
        p = write(d, "f.toml", head + 'out = "x.lean"\nlean_module = "M"\nlean_namespace = "N"\n'
                  'translate = ["T.F"]\n' + fn % ("F", "f") + meth % "tF")
        pf = mf.load_manifest(p)[0]
        expect("selftest_manifest_translates",
               [pf.translates(f) for f in pf.functions], [False, True])
        expect("selftest_manifest_set_path", pf.set_path, "fips140/subtle/a.go")
        p = write(d, "f.toml", '[[file]]\npath = "r/indicator.go"\nsha256 = "%s"\n'
                  'package = "fips140"\n' % actual)
        expect("selftest_manifest_set_path: root package",
               mf.load_manifest(p)[0].set_path, "fips140/indicator.go")

        # --check-scope: the manifest's functions against a set file.
        p = write(d, "f.toml", head + 'out = "x.lean"\nlean_module = "M"\nlean_namespace = "N"\n'
                  'translate = []\n' + fn % ("F", "f") + meth % "tF")
        sfiles = mf.load_manifest(p)
        def scope(label, lines, status, *fragments):
            sp = write(d, "set.tsv", "".join(l + "\n" for l in lines))
            import contextlib, io
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                got = check_scope(sp, sfiles)
            expect(label + ": status", got, status)
            for frag in fragments:
                if frag not in buf.getvalue():
                    failures.append("%s\n    output %r lacks %r" % (label, buf.getvalue(), frag))
        scope("selftest_check_scope: equal",
              ["fips140/subtle/a.go\t-\tF", "fips140/subtle/a.go\tT\tF"], 0, "PASS", "2 functions")
        scope("selftest_check_scope: missing",
              ["fips140/subtle/a.go\t-\tF", "fips140/subtle/a.go\tT\tF", "fips140/subtle/a.go\t-\tG"],
              1, "missing from the manifest: fips140/subtle/a.go - G")
        scope("selftest_check_scope: extra",
              ["fips140/subtle/a.go\t-\tF"], 1,
              "in the manifest but not in the set: fips140/subtle/a.go T F")
        # Only a function named in the exemption set may be outside the set,
        # and only if it is translated; the check fails closed otherwise,
        # whatever the file's form.
        p = write(d, "f.toml", head + 'out = "x.lean"\nlean_module = "M"\nlean_namespace = "N"\n'
                  + fn % ("F", "f") + meth % "tF")
        sfiles = mf.load_manifest(p)
        def scope_ex(label, lines, exempt, status, *fragments):
            sp = write(d, "set.tsv", "".join(l + "\n" for l in lines))
            import contextlib, io
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                got = check_scope(sp, sfiles, exempt)
            expect(label + ": status", got, status)
            for frag in fragments:
                if frag not in buf.getvalue():
                    failures.append("%s\n    output %r lacks %r" % (label, buf.getvalue(), frag))
        scope_ex("selftest_check_scope: a named exemption outside the set is a note",
                 ["fips140/subtle/a.go\t-\tF"], {"fips140/subtle/a.go\tT\tF"}, 0,
                 "note: fips140/subtle/a.go T F is outside the set")
        scope_ex("selftest_check_scope: a Phase 0-form file is not exempt by itself",
                 ["fips140/subtle/a.go\t-\tF"], frozenset(), 1,
                 "in the manifest but not in the set: fips140/subtle/a.go T F")
        expect("selftest_check_scope: the exemption set",
               sorted(SCOPE_EXEMPT), ["fips140/subtle/constant_time.go\t-\tConstantTimeCopy"])
        p = write(d, "f.toml", head + 'out = "x.lean"\nlean_module = "M"\nlean_namespace = "N"\n'
                  'translate = ["T.F"]\n' + fn % ("F", "f") + meth % "tF")
        sfiles = mf.load_manifest(p)
        scope("selftest_check_scope: a translated extra in a Phase 1 file is a difference",
              ["fips140/subtle/a.go\t-\tF"], 1,
              "in the manifest but not in the set: fips140/subtle/a.go T F")
        # A key named in the exemption set is still refused when its function
        # is not translated: the exemption is for a Phase 0 derivation, and a
        # function that does not translate is not one. Here only T.F
        # translates, so the exempt, untranslated F must fail.
        expect("selftest_check_scope: F is not translated",
               sfiles[0].translates(sfiles[0].functions[0]), False)
        scope_ex("selftest_check_scope: an exempt key whose function is not translated is a difference",
                 ["fips140/subtle/a.go\tT\tF"], {"fips140/subtle/a.go\t-\tF"}, 1,
                 "in the manifest but not in the set: fips140/subtle/a.go - F")
        # A probe on the real manifest and set: a translated
        # Phase 1 function dropped from the set must fail.
        real = mf.load_manifest(MANIFEST)
        with open(os.path.join(ROOT, "tools", "phase1-set.tsv")) as f:
            real_set = [l for l in f.read().splitlines() if l]
        probe = "fips140/aes/aes.go\tBlock\tBlockSize"
        expect("selftest_check_scope_probe: the line is in the set", probe in real_set, True)
        sp = write(d, "probe.tsv", "".join(l + "\n" for l in real_set if l != probe))
        import contextlib, io
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            got = check_scope(sp, real)
        expect("selftest_check_scope_probe: status", got, 1)
        if "in the manifest but not in the set: fips140/aes/aes.go Block BlockSize" not in buf.getvalue():
            failures.append("selftest_check_scope_probe\n    output %r" % buf.getvalue())
        # The second probe: ConstantTimeCompare, a function of the Phase 0-form
        # file, dropped from the set must fail too.
        probe = "fips140/subtle/constant_time.go\t-\tConstantTimeCompare"
        expect("selftest_check_scope_probe_compare: the line is in the set", probe in real_set, True)
        sp = write(d, "probe2.tsv", "".join(l + "\n" for l in real_set if l != probe))
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            got = check_scope(sp, real)
        expect("selftest_check_scope_probe_compare: status", got, 1)
        if ("in the manifest but not in the set: fips140/subtle/constant_time.go - "
                "ConstantTimeCompare") not in buf.getvalue():
            failures.append("selftest_check_scope_probe_compare\n    output %r" % buf.getvalue())

        # tools/refusals.tsv: held to the manifest.
        def refusals(label, lines, *fragments, ok=None):
            rp = write(d, "refusals.tsv", "".join(l + "\n" for l in lines))
            if ok is not None:
                expect(label, load_refusals(rp, sfiles), ok)
            else:
                raises(label, lambda: load_refusals(rp, sfiles), SystemExit, *fragments)
        refusals("selftest_refusals: ok", ["fips140/subtle/a.go\t-\tF\tcall\twhy"],
                 ok={("fips140/subtle/a.go", "-", "F"): ("call", "why")})
        refusals("selftest_refusals: missing line", [], "fips140/subtle/a.go - F", "no refusal line")
        refusals("selftest_refusals: translated function",
                 ["fips140/subtle/a.go\t-\tF\tcall\tw", "fips140/subtle/a.go\tT\tF\tcall\tw"],
                 "fips140/subtle/a.go T F", "is translated")
        refusals("selftest_refusals: unknown function",
                 ["fips140/subtle/a.go\t-\tF\tcall\tw", "fips140/subtle/a.go\t-\tZ\tcall\tw"],
                 "fips140/subtle/a.go - Z", "not a manifest function")
        refusals("selftest_refusals: duplicate",
                 ["fips140/subtle/a.go\t-\tF\tcall\tw", "fips140/subtle/a.go\t-\tF\tsel\tw"],
                 "listed twice")
        refusals("selftest_refusals: malformed", ["fips140/subtle/a.go\t-\tF"], "want file")
        refusals("selftest_refusals: a detail holding a comment delimiter",
                 ["fips140/subtle/a.go\t-\tF\tcall\ta -/ b"], "comment delimiter")
        refusals("selftest_refusals: unsorted",
                 ["fips140/subtle/b.go\t-\tF\tcall\tw", "fips140/subtle/a.go\t-\tF\tcall\tw"],
                 "not sorted")

    # manifest.py needs tomllib (Python 3.11+) and says so.
    raises("selftest_manifest_python_version",
           lambda: mf.require_python((3, 10, 9)), SystemExit,
           "Python 3.11", "tomllib", "3.10.9")
    mf.require_python((3, 11, 0))

    # `fragment` names the file as well as the function and the tag.
    rw = mf.Rewrite(tag="tagx", needle="zzz", replacement="y", why="w")
    raises("selftest_fragment_names_file",
           lambda: fragment(mf.Function("F", "f", [], [rw]), "abc", "dir/a.go"),
           SystemExit, "dir/a.go", "F", "tagx", "matched 0 times")

    # --bodies: the record format, and the test-only mutation.
    src = "package p\n// ©\nfunc (p *Point[P]) Add() { x }\nfunc g(p []byte)\nfunc New[H any]() {}\n"
    b = src.encode()
    expect("selftest_bodies_records",
           bodies_records("f.go", b),
           ["f.go\t%d\tPoint\tAdd\t%d\t%d" % (b.index(b"func"), b.index(b"{ x") + 1, b.index(b"}")),
            "f.go\t%d\t-\tNew\t%d\t%d" % (b.index(b"func New"), b.index(b"{}") + 1, b.index(b"{}") + 1)])
    old = os.environ.get("NORMALIZE_GO_MUTATE")
    try:
        os.environ["NORMALIZE_GO_MUTATE"] = "bodies-off-by-one"
        expect("selftest_bodies_mutation: body_end minus one",
               [r.split("\t")[5] for r in bodies_records("f.go", b)],
               [str(b.index(b"}") - 1), str(b.index(b"{}"))])
        os.environ["NORMALIZE_GO_MUTATE"] = "nonsense"
        raises("selftest_bodies_mutation: unknown value is refused",
               lambda: bodies_records("f.go", b), SystemExit, "nonsense")
    finally:
        if old is None:
            os.environ.pop("NORMALIZE_GO_MUTATE", None)
        else:
            os.environ["NORMALIZE_GO_MUTATE"] = old
    raises("selftest_bodies_refuses_malformed",
           lambda: bodies_records("bad.go", b"func f() {\n"), SystemExit,
           "bad.go", "byte offset 0")

    # selftest_manifest_roundtrip
    files = mf.load_manifest(os.path.join(ROOT, "tools", "manifest.toml"))
    expect("selftest_manifest_roundtrip: file count", len(files), 63)
    expect("selftest_manifest_roundtrip: a standard-library file's path below GOROOT/src",
           [pf.set_path for pf in files if pf.std],
           ["math/bits/bits.go", "internal/byteorder/byteorder.go"])
    expect("selftest_manifest_roundtrip: function count (the Phase 1 set, the Phase 0 "
           "derivation, the accepted callees, checkInitialized among them, the seven "
           "deferred nistec callees, sha512's RotateLeft64 and BEPutUint64, the five "
           "functions of sha512's hashing path outside the set, aes's BEUint32 and "
           "BEPutUint32, the six functions of the AES block cipher path outside the set, and "
           "Block.Encrypt and Block.Decrypt, listed for their refusal lines; the fourteen "
           "functions of the GCM core outside the set, GCM.Seal, GCM.sealAfterIndicator and "
           "GHASH, listed for their refusal lines, and BEUint64)",
           sum(len(pf.functions) for pf in files), 382)
    expect("selftest_manifest_roundtrip: functions",
           [f.name for f in files[0].functions],
           ["ConstantTimeCompare", "ConstantTimeSelect", "ConstantTimeByteEq",
            "ConstantTimeEq", "ConstantTimeCopy", "ConstantTimeLessOrEq"])
    expect("selftest_manifest_roundtrip: compare has no rewrite and is a link function",
           (len(files[0].functions[0].rewrites), is_link(files[0], files[0].functions[0]),
            files[0].translates(files[0].functions[0]),
            files[0].translates(files[0].functions[2])), (0, True, False, True))
    expect("selftest_manifest_roundtrip: xor.go is pinned only",
           (files[1].out, files[1].functions), (None, []))
    bits_pf = [pf for pf in files if pf.std][0]
    expect("selftest_is_whole: math/bits Add64, Sub64, Mul64 and RotateLeft64 (a link "
           "function) are whole, not translated",
           [(fn.name, is_whole(bits_pf, fn), bits_pf.translates(fn))
            for fn in bits_pf.functions],
           [("Add64", True, False), ("Sub64", True, False), ("Mul64", True, False),
            ("RotateLeft64", True, False)])

    # --fragments: the signature is the text from the name's end to the body's `{`.
    sig_src = ("package p\nfunc F(x, y []byte) int {\n\treturn 0\n}\n"
               "func G(h func() hash.Hash, x interface{}) struct{ a int } {\n"
               "\treturn struct{ a int }{}\n}\nfunc H() {}\n")
    for head, want in [
            ("func Add64(x, y, carry uint64) (sum, carryOut uint64)", 2),
            ("func Mul64(x, y uint64) (hi, lo uint64)", 2),
            ("func F(x int) (n int, err error)", 2),
            ("func F(x int) (uint64, error)", 0),
            ("func F(x int) (func() int)", 0),
            ("func F(x int) (chan int)", 0),
            ("func F(x int) (f func(a, b int) int)", 1),
            ("func F(x int) int", 0),
            ("func F(x int)", 0),
            ("func (e *T) M(a, b *T) *T", 0),
            ("func (e *T) M(a *T) (r *T)", 1)]:
        expect("selftest_named_results: %s" % head, named_result_count(head), want)
    expect("selftest_const_stmts", const_stmt_count("const m = 1<<32 - 1;\nx0 := x & m;\n\nconst k = 2;\nreturn"), 2)
    expect("selftest_const_stmts: none", const_stmt_count("sum = x + y;\nreturn"), 0)
    expect("selftest_const_stmts: empty body", const_stmt_count(""), 0)
    expect("selftest_signature", extract_signature(sig_src, "F"), "(x, y []byte) int")
    expect("selftest_signature: braces in the signature",
           extract_signature(sig_src, "G"),
           "(h func() hash.Hash, x interface{}) struct{ a int }")
    expect("selftest_signature: no result", extract_signature(sig_src, "H"), "()")
    msrc = ("package p\nfunc (e *P256Element) Add(t1, t2 *P256Element) *P256Element {\n"
            "\treturn e\n}\nfunc (p *P[T]) G(f func(int) (int, error)) {}\n"
            "func Add() int { return 1 }\n")
    expect("selftest_signature: method", extract_signature(msrc, "Add", recv="P256Element"),
           "(t1, t2 *P256Element) *P256Element")
    expect("selftest_signature: method of a generic type",
           extract_signature(msrc, "G", recv="P"), "(f func(int) (int, error))")
    expect("selftest_signature: plain function beside a method of the same name",
           extract_signature(msrc, "Add"), "() int")
    expect("selftest_extract_body: method", extract_body(msrc, "Add", recv="P256Element"),
           "\n\treturn e\n")
    raises("selftest_extract_body: method of another receiver",
           lambda: extract_body(msrc, "Add", "p.go", recv="P384Element"), SystemExit,
           "(P384Element).Add", "p.go")
    raises("selftest_signature: missing function",
           lambda: extract_signature(sig_src, "Nope", "p.go"), SystemExit, "Nope", "p.go")

    # --fragments carries the original body and the rewrite tags.
    fr = json.loads(fragments_json([(pf, build(pf, ROOT, files=files)) for pf in
                                    [p for p in files if p.out is not None]], ROOT))
    fr_pkgs = [e for e in fr if "fragment" not in e]
    fr = [e for e in fr if "fragment" in e]
    expect("selftest_fragments: one entry per function", len(fr), 382)
    # The aes and aes/gcm package entries are checked on their own here; the
    # expectations below index the other packages' entries, which they
    # precede.
    expect("selftest_fragments: the package entries, aes and aes/gcm first",
           [e["name"] for e in fr_pkgs],
           ["aes", "aes/gcm", "edwards25519", "edwards25519#link", "edwards25519/field",
            "nistec", "nistec/fiat", "sha512"])
    fr_aes, fr_gcm, fr_pkgs = fr_pkgs[0], fr_pkgs[1], fr_pkgs[2:]
    expect("selftest_fragments: aes/gcm (a linked program package) has its type declarations "
           "from its four files with whole or link functions, `aes.` written away, its "
           "declarations (the four constants, errOpen, ghashReductionTable) and its 21 whole "
           "and link functions as their users",
           (sorted(fr_gcm), [os.path.basename(p) for p in fr_gcm["declfiles"]],
            fr_gcm["decls"], fr_gcm["stripqual"], fr_gcm["stripnames"],
            [d.split(" ")[1] if d.startswith("const ") else d.split(" ")[0]
             for d in fr_gcm["vars"].split("; ")][:6],
            len(fr_gcm["varusers"])),
           (["declfiles", "decls", "name", "package", "stripnames", "stripqual", "varfiles",
             "vars", "varusers"],
            ["gcm.go", "gcm_noasm.go", "ghash.go", "gcm_generic.go"],
            "type GCM struct { cipher Block; nonceSize int; tagSize int; gcmPlatformData }; "
            "type gcmPlatformData struct{}; type gcmFieldElement struct { low uint64; "
            "high uint64 }", "aes", ["Block"],
            ["gcmBlockSize", "gcmTagSize", "gcmMinimumTagSize", "gcmStandardNonceSize",
             "errOpen", "ghashReductionTable"], 21))
    gcm_seal = [e for e in fr if e["name"] in ("aes/gcm.GCM.sealAfterIndicator", "aes/gcm.seal",
                                                "aes/gcm.gcmCounterCryptGeneric", "aes/gcm.GHASH")]
    expect("selftest_fragments: the gcm renames across files, the qualifier rewrite of a call "
           "and of a head, and `const-len` on a refused function without a head",
           [(e["name"], e["rewrites"], e.get("sigsrc"), e.get("stripnames"),
             e.get("renames", {}).get("seal")) for e in gcm_seal],
           [("aes/gcm.GCM.sealAfterIndicator", ["rename"], None, None, "gcmSeal"),
            ("aes/gcm.seal", ["rename"],
             "func gcmSeal(out []byte, g *GCM, nonce, plaintext, data []byte)", None, "gcmSeal"),
            ("aes/gcm.GHASH", ["const-len"], None, None, None),
            ("aes/gcm.gcmCounterCryptGeneric", ["const-len", "field-qual"],
             "func gcmCounterCryptGeneric(b *Block, out, src []byte, counter *[16]byte)",
             ["Block", "EncryptBlockInternal"], None)])
    # `read_only` with a function of the package itself (`read_only_fns`):
    # its body for the list is lowered before the package, and an unknown
    # name, or one that is renamed, is refused.
    gcm_group = lambda ro: [(q, build(q, ROOT, files=files)) for q in
                            [dataclasses.replace(q, read_only=ro if q.link else None)
                             for q in files if q.package == "aes/gcm" and q.out is not None]]
    expect("selftest_read_only: an unqualified name is a link function of the package",
           [(t, f, r.fn.key) for t, f, r in read_only_fns(gcm_group(["reverseBits"]))],
           [("reverseBits", "aesGcmLinkReadOnlyReverseBitsFn", "reverseBits")])
    raises("selftest_read_only: an unknown unqualified name is refused",
           lambda: read_only_fns(gcm_group(["nope"])), SystemExit,
           "read_only names 'nope', which is not a link function of the package")
    raises("selftest_read_only: a renamed function is refused under its old name",
           lambda: read_only_fns(gcm_group(["seal"])), SystemExit,
           "read_only names 'seal', which is not a link function of the package")
    expect("selftest_fragments: aes's type declarations from its files with whole or link "
           "functions (block from aes_noasm.go), its declarations from every file (the "
           "tables from const.go), and its fifteen whole and link functions",
           (sorted(fr_aes), [os.path.basename(p) for p in fr_aes["declfiles"]],
            [os.path.basename(p) for p in fr_aes["varfiles"]], fr_aes["package"],
            fr_aes["decls"].count("type "), "type block struct { blockExpanded }" in fr_aes["decls"],
            len(fr_aes["vars"].split("; ")),
            [d.split(" ")[0] for d in fr_aes["vars"].split("; ")][7:],
            len(fr_aes["varusers"]), "aes.Block.Encrypt" in fr_aes["varusers"]),
           (["declfiles", "decls", "name", "package", "varfiles", "vars", "varusers"],
            ["aes.go", "aes_generic.go", "aes_noasm.go"],
            ["aes.go", "aes_generic.go", "const.go", "aes_noasm.go", "cbc.go", "cbc_noasm.go",
             "ctr.go"], "package aes", 4, True, 18,
            ["powx", "sbox0", "sbox1", "te0", "te1", "te2", "te3", "td0", "td1", "td2", "td3"],
            15, False))
    expect("selftest_fragments: keys", sorted(fr[0]),
           ["fragment", "name", "original", "rewrites", "sigfile", "signature", "sigsrc"])
    fiat_add = [e for e in fr if e["name"] == "nistec/fiat.P256Element.Add"]
    expect("selftest_fragments: a declaration package's function carries its head",
           [(e["sigsrc"], os.path.relpath(e["sigfile"], ROOT)) for e in fiat_add],
           [("func (e *P256Element) Add(t1, t2 *P256Element) *P256Element",
             "reference/go1.24.7/nistec/fiat/p256.go")])
    expect("selftest_fragments: one head per nistec/fiat and math/bits function, per whole "
           "or link function, per function of the point and table files (SIG_FILES) and per "
           "nistec function but the two of SIG_DEFERRED, none elsewhere",
           (len([e for e in fr if "sigsrc" in e]),
            all(e["name"].startswith(("nistec/fiat.", "math/bits.", "edwards25519/field.",
                                      "edwards25519.", "subtle.", "internal/byteorder.",
                                      "nistec.", "sha512.", "aes.", "aes/gcm."))
                for e in fr if "sigsrc" in e),
            [e["name"] for e in fr if e["name"].startswith("edwards25519/field.Element.")
             and "sigsrc" not in e],
            [e["name"] for e in fr if e["name"].startswith("nistec.") and "sigsrc" not in e]),
           (92 + 31 + 18 + 2 + 5 + 26 + 6 + 43 + 12 + 15 + 21, True, [],
            ["nistec.boothW5", "nistec.boothW6"]))
    expect("selftest_fragments: a nistec head with its qualified types written away, and the "
           "qualifier the entry carries for go-oracle's reading of the pinned head",
           [(e["sigsrc"], e["stripqual"], e["stripnames"]) for e in fr
            if e["name"] == "nistec.p256Sqrt"],
           [("func p256Sqrt(e, x *P256Element) (isSquare bool)", "fiat",
             ["P224Element", "P256Element", "P384Element", "P521Element"])])
    expect("selftest_fragments: the table file's heads, one with an int8 parameter",
           [e["sigsrc"] for e in fr if e["name"].startswith("edwards25519.nafLookupTable5.")],
           ["func (v *nafLookupTable5) FromP3(q *Point)",
            "func (v *nafLookupTable5) SelectInto(dest *projCached, x int8)"])
    expect("selftest_fragments: a head with named results",
           [e["sigsrc"] for e in fr if e["name"] == "math/bits.Add64"],
           ["func Add64(x, y, carry uint64) (sum, carryOut uint64)"])
    expect("selftest_fragments: one package entry per declaration package, after the functions; "
           "a program package's type declarations from its files with whole functions or link "
           "functions not linked `link_with` (sha512's three files)",
           [(e["name"], sorted(e), len(e["declfiles"]), e["package"]) for e in fr_pkgs],
           [("edwards25519", ["declfiles", "decls", "name", "package", "varfiles", "varusers"],
             2, "package edwards25519"),
            ("edwards25519#link", ["declfiles", "decls", "dropfield", "name", "package",
                                   "stripnames", "stripqual"], 2, "package edwards25519"),
            ("edwards25519/field", ["declfiles", "decls", "name", "package", "varfiles", "vars",
                                    "varusers"], 4, "package field"),
            ("nistec", ["declfiles", "decls", "name", "package", "stripnames", "stripqual"], 4,
             "package nistec"),
            ("nistec/fiat", ["declfiles", "decls", "name", "package"], 8, "package fiat"),
            ("sha512", ["declfiles", "decls", "name", "package", "varfiles", "vars", "varusers"],
             3, "package sha512")])
    expect("selftest_fragments: each package's type declarations",
           [e["decls"].count("type ") for e in fr_pkgs], [5, 9, 2, 11, 24, 1])
    expect("selftest_fragments: the nistec point types, `fiat.` written away",
           fr_pkgs[3]["decls"].split("; ")[:3],
           ["type P224Point struct { x *P224Element", "y *P224Element", "z *P224Element }"])
    expect("selftest_fragments: the link files' entry holds the table file's types after the "
           "point file's (the table file has link functions, so no entry of its own)",
           fr_pkgs[1]["decls"].split("; type ")[5:],
           ["projLookupTable struct { points [8]projCached }",
            "affineLookupTable struct { points [8]affineCached }",
            "nafLookupTable5 struct { points [8]projCached }",
            "nafLookupTable8 struct { points [64]affineCached }"])
    expect("selftest_fragments: the link files' entry carries the point file's rewrites' "
           "options, so go-oracle reads both pinned files with them (they change nothing in "
           "the table file)",
           (fr_pkgs[1]["stripqual"], fr_pkgs[1]["stripnames"], fr_pkgs[1]["dropfield"],
            [os.path.relpath(p, ROOT) for p in fr_pkgs[1]["declfiles"]]),
           ("field", ["Element"], ["Point", "_", "incomparable"], [POINT_FILE, TABLES_FILE]))
    expect("selftest_fragments: the package-level declarations the whole field functions use, "
           "`var x = e` written `x := e`",
           fr_pkgs[2]["vars"],
           "const maskLow51Bits uint64 = (1 << 51) - 1; feZero := &Element{0, 0, 0, 0, 0}; "
           "feOne := &Element{1, 0, 0, 0, 0}; sqrtM1 := &Element{1718705420411056, "
           "234908883556509, 2233514472574048, 2117202627021982, 765476049583133}")

    # The declaration normalization: comments removed, line breaks made `; `
    # where Go's semicolon rule puts one and a space elsewhere.
    dsrc = ("package p\n\nimport (\n\t\"x\"\n)\n\nconst n = 4 // four\n\n"
            "// S is a struct.\ntype S struct {\n\t// x is a field.\n\tx T\n\ty *[4]uint64\n}\n\n"
            "type A = [n]uint64\ntype B uint64 // narrow\n\n"
            "func (s *S) M(a,\n\tb *S, c int) *S {\n\treturn s\n}\n")
    expect("selftest_decl: type declarations, in source order",
           extract_type_decls(dsrc), ["type S struct { x T; y *[4]uint64 }",
                                      "type A = [n]uint64", "type B uint64"])
    expect("selftest_decl: the package clause", extract_package(dsrc), "package p")
    expect("selftest_decl: a head broken after a comma is one line",
           extract_sig_src(dsrc, "M", recv="S"), "func (s *S) M(a, b *S, c int) *S")
    raises("selftest_decl: a grouped type declaration is refused",
           lambda: extract_type_decls("package p\ntype (\n\tA int\n)\n", "g.go"), SystemExit,
           "grouped", "g.go")
    expect("selftest_decl: the package prefix", decl_prefix("nistec/fiat"), "nistecFiat")
    expect("selftest_swap_sig_params: a method's first two names",
           swap_sig_params("func (e *P) Add(t1, t2 *P) *P"),
           ("func (e *P) Add(t2, t1 *P) *P", ("t1", "t2")))
    expect("selftest_swap_sig_params: across groups",
           swap_sig_params("func f(out1 *[4]uint64, arg1 u1)"),
           ("func f(arg1 *[4]uint64, out1 u1)", ("out1", "arg1")))
    expect("selftest_swap_sig_params: one name only",
           swap_sig_params("func (e *P) Square(t *P) *P"), None)
    expect("selftest_fragments: the original is the body between the braces, tabs kept",
           fr[0]["original"].startswith("\n\t"), True)
    expect("selftest_fragments: only the gcm functions (const-len, field-qual with `aes`, the "
           "four renames and their calls across files), the point files' functions (var-split, "
           "field-qual, define-split, var-define, b-var in the four pNNNB, and rename in "
           "p256Square and its caller p256Sqrt), the fiat encoders and sha512's checkSum "
           "(const-len) are rewritten",
           [(e["name"], e["rewrites"]) for e in fr if e["rewrites"]],
           [("aes/gcm.New", [FIELD_QUAL_TAG, RENAME_TAG]),
            ("aes/gcm.newGCM", [FIELD_QUAL_TAG]),
            ("aes/gcm.GCM.sealAfterIndicator", [RENAME_TAG]),
            ("aes/gcm.checkGenericIsExpected", [RENAME_TAG]),
            ("aes/gcm.seal", [RENAME_TAG]),
            ("aes/gcm.open", [RENAME_TAG]),
            ("aes/gcm.GHASH", [CONST_LEN_TAG]),
            ("aes/gcm.ghash", [CONST_LEN_TAG]),
            ("aes/gcm.ghashUpdate", [CONST_LEN_TAG]),
            ("aes/gcm.sealGeneric", [CONST_LEN_TAG, FIELD_QUAL_TAG]),
            ("aes/gcm.openGeneric", [CONST_LEN_TAG, FIELD_QUAL_TAG]),
            ("aes/gcm.deriveCounterGeneric", [CONST_LEN_TAG]),
            ("aes/gcm.gcmCounterCryptGeneric", [CONST_LEN_TAG, FIELD_QUAL_TAG]),
            ("aes/gcm.gcmInc32", [CONST_LEN_TAG]),
            ("aes/gcm.gcmAuthGeneric", [CONST_LEN_TAG, RENAME_TAG])]
           + [("edwards25519.affineCached.FromP3", [FIELD_QUAL_TAG])]
           + [("edwards25519.projP1xP1.%s" % m, [VAR_SPLIT_TAG, FIELD_QUAL_TAG])
              for m in ("Add", "Sub", "AddAffine", "SubAffine", "Double")]
           + [("edwards25519.Point.Equal", [VAR_SPLIT_TAG, FIELD_QUAL_TAG]),
              ("edwards25519.projCached.CondNeg", [FIELD_QUAL_TAG]),
              ("edwards25519.affineCached.CondNeg", [FIELD_QUAL_TAG]),
              ("edwards25519.checkInitialized", [FIELD_QUAL_TAG])]
           + [(n, [B_VAR_TAG, FIELD_QUAL_TAG] if n.endswith("B") else
               [DEFINE_SPLIT_TAG, FIELD_QUAL_TAG, RENAME_TAG] if n == "nistec.p256Sqrt" else
               [FIELD_QUAL_TAG, RENAME_TAG] if n == "nistec.p256Square" else
               [VAR_DEFINE_TAG, FIELD_QUAL_TAG] if n == "nistec.p384SqrtCandidate" else
               [FIELD_QUAL_TAG])
              for n in ["nistec.%s" % k for k in (
                  "NewP224Point", "p224B", "p224Polynomial", "P224Point.Add",
                  "P224Point.Double", "p224Sqrt", "p256B", "p256Polynomial", "P256Point.Add",
                  "P256Point.Double", "P256Point.AddAffine", "P256Point.Negate",
                  "p256AffinePoint.Negate", "p256Sqrt", "p256Square", "NewP384Point",
                  "p384B", "p384Polynomial", "P384Point.Add", "P384Point.Double",
                  "p384Sqrt", "p384SqrtCandidate", "NewP521Point", "p521B",
                  "p521Polynomial", "P521Point.Add", "P521Point.Double", "p521Sqrt",
                  "p521SqrtCandidate")]]
           + [("nistec/fiat.P%sElement.%s" % (c, m), [CONST_LEN_TAG])
              for c in ("224", "256", "384", "521") for m in ("Bytes", "bytes")]
           + [("sha512.Digest.checkSum", [CONST_LEN_TAG])])
    pts = {e["name"]: e for e in fr if e["name"].startswith("edwards25519.")}
    expect("selftest_fragments: checkInitialized's head is variadic and its body unqualified",
           (pts["edwards25519.checkInitialized"]["sigsrc"],
            pts["edwards25519.checkInitialized"]["fragment"]),
           ("func checkInitialized(points ...*Point)",
            "for _, p := range points {\n    if p.x == (Element{}) && p.y == (Element{}) {\n"
            "        panic(\"edwards25519: use of uninitialized Point\")\n    }\n}"))
    expect("selftest_fragments: Point.Equal's `var t1, t2, t3, t4` is split, one per line",
           pts["edwards25519.Point.Equal"]["fragment"].split(";\n")[1:5],
           ["\nvar t1 Element", "var t2 Element", "var t3 Element", "var t4 Element"])
    expect("selftest_var_split: several names, indented, in a block; a value or one name is kept",
           var_split("var a, b uint64;\nfor i := range s {\n    var c, d [2]T;\n    x = c\n};\n"
                     "var e, f T = g, h;\nvar k T"),
           ("var a uint64;\nvar b uint64;\nfor i := range s {\n    var c [2]T;\n    var d [2]T;\n"
            "    x = c\n};\nvar e, f T = g, h;\nvar k T", True))
    expect("selftest_var_split: nothing to split", var_split("var a T;\nx := a"), ("var a T;\nx := a", False))
    expect("selftest_field_qual: a type, an operand and a literal; a field named field is kept",
           field_qual("var t field.Element;\nx := new(field.Element);\ny := v.field.l0 == "
                      "(field.Element{}).l0", "field", ("Element",), "selftest"),
           ("var t Element;\nx := new(Element);\ny := v.field.l0 == (Element{}).l0", True))
    raises("selftest_field_qual: any other selector on the qualifier is refused",
           lambda: field_qual("x := field.One()", "field", ("Element",), "selftest"),
           SystemExit, "before something other than Element")
    pt_text = read_pinned([q for q in files if q.path == POINT_FILE][0], ROOT)
    expect("selftest_point_types: the point file's type declarations, without the zero-size "
           "field and its type (drop-incomparable) and with field.Element unqualified",
           extract_type_decls(pt_text, POINT_FILE),
           ["type projP1xP1 struct { X Element; Y Element; Z Element; T Element }",
            "type projP2 struct { X Element; Y Element; Z Element }",
            "type Point struct { x Element; y Element; z Element; t Element }",
            "type projCached struct { YplusX Element; YminusX Element; Z Element; T2d Element }",
            "type affineCached struct { YplusX Element; YminusX Element; T2d Element }"])
    expect("selftest_drop_incomparable: the declaration list without the field and its type",
           drop_incomparable(["type P struct { _ inc; x T }", "type inc [0]func()", "type Q [2]T"],
                             "P", "_", "inc"),
           (["type P struct { x T }", "type Q [2]T"], True))
    raises("selftest_drop_incomparable: a type that is not zero-size is refused",
           lambda: drop_incomparable(["type P struct { _ inc; x T }", "type inc [1]byte"],
                                     "P", "_", "inc"),
           SystemExit, "not a zero-size type")
    # The nistec point files' rewrites.
    expect("selftest_define_split: two and three names, indented in a block; one value for "
           "two names, and a single define, are kept",
           define_split("t0, t1 := new(E), new(E);\nfor i := 1; i < n; i++ {\n"
                        "    a, b, c := f(x, y), g[0], h{1, 2}\n};\nx, err := f();\nz := 1",
                        "func f(x, y *E, n int)", "selftest"),
           ("t0 := new(E);\nt1 := new(E);\nfor i := 1; i < n; i++ {\n    a := f(x, y);\n"
            "    b := g[0];\n    c := h{1, 2}\n};\nx, err := f();\nz := 1", True))
    expect("selftest_define_split: nothing to split",
           define_split("x := 1;\ny = 2", "func f()", "selftest"), ("x := 1;\ny = 2", False))
    expect("selftest_define_split: a selector named like a defined name does not count",
           define_split("a, b := p.a, p.b", "func f(p *P)", "selftest"),
           ("a := p.a;\nb := p.b", True))
    raises("selftest_define_split: a value that names a defined name is refused",
           lambda: define_split("a, b := 1, a", "func f()", "w"), SystemExit,
           "a value of `a, b :=` names a")
    raises("selftest_define_split: a name of the head is refused",
           lambda: define_split("a, x := 1, 2", "func f(x int)", "w"), SystemExit,
           "defines x, which is declared or named before it")
    raises("selftest_define_split: a name used earlier in the body is refused",
           lambda: define_split("a = 0;\na, b := 1, 2", "func f()", "w"), SystemExit,
           "defines a, which is declared or named before it")
    raises("selftest_define_split: the blank identifier is refused",
           lambda: define_split("a, _ := 1, 2", "func f()", "w"), SystemExit,
           "defines `_` or a name twice")
    expect("selftest_var_define: `var x = e` only; typed, grouped, `==` and `var x T` are kept",
           var_define("var t0 = new(E);\nfor s := 1; s < 3; s++ {\n    var u = f(t0)\n};\n"
                      "var k T = 1;\nvar a, b = 1, 2;\nvar c T"),
           ("t0 := new(E);\nfor s := 1; s < 3; s++ {\n    u := f(t0)\n};\nvar k T = 1;\n"
            "var a, b = 1, 2;\nvar c T", True))
    expect("selftest_var_define: nothing to rewrite", var_define("x := 1"), ("x := 1", False))
    expect("selftest_nistec_rewrites: one entry for the four point files, qualifier fiat, "
           "with define-split, var-define and heads, and no zero-size field",
           [REWRITE_FILES[f] for f in NISTEC_POINT_FILES],
           [{"qualifier": "fiat",
             "names": ("P224Element", "P256Element", "P384Element", "P521Element"),
             "define_split": True, "var_define": True, "heads": True}] * 4)
    expect("selftest_nistec_rewrites: a head's qualified types are written away",
           field_qual("func p256Sqrt(e, x *fiat.P256Element) (isSquare bool)", "fiat",
                      NISTEC_REWRITE["names"], "selftest"),
           ("func p256Sqrt(e, x *P256Element) (isSquare bool)", True))
    p256_pf = [q for q in files if q.path == NISTEC_POINT_FILES[1]][0]
    saved_p256 = REWRITE_FILES[p256_pf.path]
    try:
        REWRITE_FILES[p256_pf.path] = {k: v for k, v in saved_p256.items() if k != "heads"}
        raises("selftest_nistec_rewrites: without `heads`, a head with a qualified type is "
               "refused", lambda: build(p256_pf, ROOT, files=files), SystemExit,
               "a head with a qualified type is not rewritten here")
    finally:
        REWRITE_FILES[p256_pf.path] = saved_p256
    nis = {e["name"]: e for e in fr if e["name"].startswith("nistec.")}
    expect("selftest_nistec_rewrites: p256Sqrt's `t0, t1 :=` is split and unqualified",
           nis["nistec.p256Sqrt"]["fragment"].split(";\n")[:2],
           ["t0 := new(P256Element)", "t1 := new(P256Element)"])
    expect("selftest_nistec_rewrites: p384SqrtCandidate's `var t0 = …` is written `t0 := …`",
           nis["nistec.p384SqrtCandidate"]["fragment"].split(";\n")[:3],
           ["t0 := new(P384Element)", "t1 := new(P384Element)", "t2 := new(P384Element)"])
    expect("selftest_b_var: each pNNNB body is `return _pNNNB`, its head unqualified",
           [(nis["nistec.p%sB" % c]["fragment"], nis["nistec.p%sB" % c]["sigsrc"])
            for c in ("224", "256", "384", "521")],
           [("return _p%sB" % c, "func p%sB() *P%sElement" % (c, c))
            for c in ("224", "256", "384", "521")])
    expect("selftest_b_var: the rewrite is allowed on the four pNNNB alone",
           sorted(n for _p, n in B_VAR_FUNCS), ["p224B", "p256B", "p384B", "p521B"])
    expect("selftest_sig_deferred: boothW5 and boothW6 have no head",
           [(n, "sigsrc" in nis[n]) for n in ("nistec.boothW5", "nistec.boothW6",
                                              "nistec.P256Point.SetGenerator")],
           [("nistec.boothW5", False), ("nistec.boothW6", False),
            ("nistec.P256Point.SetGenerator", True)])
    # The rename (RENAME_TAG).
    expect("selftest_rename: every call renamed; a method or field named like it kept",
           rename_calls("f(a);\nx.f(b);\ny := f(f(c))", {"f": "g"}, "selftest"),
           ("g(a);\nx.f(b);\ny := g(g(c))", {"f": 3}))
    raises("selftest_rename: the name used other than as a callee is refused",
           lambda: rename_calls("h := f", {"f": "g"}, "w"), SystemExit,
           "used other than as the callee of a call")
    expect("selftest_rename: the head", rename_head("func f(a int)", "f", "g", "w"),
           "func g(a int)")
    raises("selftest_rename: another function's head is refused",
           lambda: rename_head("func h(a int)", "f", "g", "w"), SystemExit, "does not start")
    expect("selftest_rename: nistec's p256Square is written nistecP256Square, its head and "
           "its eight calls in p256Sqrt",
           (nis["nistec.p256Square"]["sigsrc"],
            nis["nistec.p256Sqrt"]["fragment"].count("nistecP256Square("),
            "p256Square(" in nis["nistec.p256Sqrt"]["fragment"].replace("nistecP256Square(", ""),
            nis["nistec.p256Sqrt"]["renames"], "rename" in nis["nistec.p256Square"]["rewrites"]),
           ("func nistecP256Square(e, x *P256Element, n int)", 8, False,
            {"p256Square": "nistecP256Square"}, True))
    sq = [fn for fn in p256_pf.functions if fn.name == "p256Square"][0]
    for label, rn, want in (
            ("a count one short", dataclasses.replace(sq.rename, calls=7),
             "the manifest wants its declaration and 7 calls"),
            ("a new name the pinned tree holds", dataclasses.replace(sq.rename, to="p256Sqrt"),
             "the new name p256Sqrt occurs in")):
        bad = dataclasses.replace(p256_pf, functions=[
            dataclasses.replace(fn, rename=rn) if fn is sq else fn for fn in p256_pf.functions])
        raises("selftest_rename: %s is refused" % label,
               lambda: build(bad, ROOT, files=files), SystemExit, want)
    # The variadic tripwire (VARIADIC_LOWERED).
    def vf(key, recv, name, whole, head, body, pkg="p"):
        return {"key": "f.go\t%s\t%s" % (recv, name), "package": pkg, "name": name,
                "receiver": recv, "whole": whole, "head": head, "body": body}
    vfs = [vf("check", "-", "check", False, "func check(ps ...*P)", "for _, p := range ps {}"),
           vf("add", "P", "Add", True, "func (v *P) Add(p, q *P) *P", "check(p, q);\nreturn v"),
           vf("neg", "P", "Neg", True, "func (v *P) Neg(p *P) *P", "v.x = p.x;\nreturn v"),
           vf("all", "P", "All", True, "func (v *P) All(ps ...*P)", "return"),
           vf("m", "P", "Sel", False, "func (v *P) Sel(xs ...int)", "return"),
           vf("callm", "-", "useSel", True, "func useSel(v *P)", "v.Sel(1, 2)"),
           vf("other", "-", "check", True, "func other()", "check(x)", pkg="q")]
    expect("selftest_variadic: a whole caller of a variadic function, a whole variadic "
           "function and a whole caller of a variadic method are refused; a plain whole "
           "function and another package's call are not",
           variadic_offenders(vfs),
           [("f.go\tP\tAdd", "it calls the variadic f.go - check"),
            ("f.go\tP\tAll", "its head is variadic"),
            ("f.go\t-\tuseSel", "it calls the variadic f.go P Sel")])
    expect("selftest_variadic: VARIADIC_LOWERED lifts the refusal for the functions it names",
           variadic_offenders(vfs, allowed=frozenset({"f.go\t-\tcheck", "f.go\tP\tAll",
                                                      "f.go\tP\tSel"})), [])
    expect("selftest_variadic: the heads, `...T` and `...*T` only",
           [head_is_variadic(h) for h in ("func f(ps ...*P)", "func f(xs ... int) int",
                                          "func f(a, b []int)", "func f(a [3]int)")],
           [True, True, False, False])
    raises("selftest_variadic: the tripwire fires on a whole caller, naming it and the callee",
           lambda: variadic_refuse(vfs), SystemExit, "may not be variadic or call a variadic",
           "f.go P Add: it calls the variadic f.go - check")
    expect("selftest_variadic: the manifest's whole and link functions pass the tripwire",
           variadic_tripwire([(q, build(q, ROOT, files=files)) for q in files
                              if q.out is not None], ROOT), None)
    expect("selftest_variadic: VARIADIC_LOWERED names checkInitialized and gcm's ghash and "
           "nothing else",
           sorted(VARIADIC_LOWERED),
           ["fips140/aes/gcm/ghash.go\t-\tghash",
            "fips140/edwards25519/edwards25519.go\t-\tcheckInitialized"])
    # The real key lifts the refusal for checkInitialized's callers only: a
    # whole caller of another variadic function of the same file is still
    # refused, and so is a whole variadic function other than it.
    ek = "fips140/edwards25519/edwards25519.go"
    def ef(recv, name, whole, head, body):
        return {"key": "%s\t%s\t%s" % (ek, recv, name), "package": "edwards25519",
                "name": name, "receiver": recv, "whole": whole, "head": head, "body": body}
    efs = [ef("-", "checkInitialized", True, "func checkInitialized(points ...*Point)",
              "for _, p := range points {}"),
           ef("Point", "Add", True, "func (v *Point) Add(p, q *Point) *Point",
              "checkInitialized(p, q);\nreturn v"),
           ef("-", "other", False, "func other(ps ...*Point)", "return"),
           ef("Point", "Neg", True, "func (v *Point) Neg(p *Point) *Point", "other(p);\nreturn v")]
    expect("selftest_variadic: with VARIADIC_LOWERED, checkInitialized and its caller pass; a "
           "caller of another variadic function of the file is refused",
           variadic_offenders(efs),
           [("%s\tPoint\tNeg" % ek, "it calls the variadic %s - other" % ek)])
    expect("selftest_variadic: without VARIADIC_LOWERED, checkInitialized and its caller are refused",
           variadic_offenders(efs, allowed=frozenset()),
           [("%s\t-\tcheckInitialized" % ek, "its head is variadic"),
            ("%s\tPoint\tAdd" % ek, "it calls the variadic %s - checkInitialized" % ek),
            ("%s\tPoint\tNeg" % ek, "it calls the variadic %s - other" % ek)])
    raises("selftest_var_split: a type with braces is refused",
           lambda: var_split("var a, b struct{ x int }"), SystemExit, "a type with braces")
    # SCOPE_CALLEES for checkInitialized: its negative paths.
    import contextlib, io
    def scope_files(fs, **kw):
        with contextlib.redirect_stdout(io.StringIO()) as buf:
            st = check_scope(os.path.join(ROOT, "tools", "phase1-set.tsv"), fs, **kw)
        return st, buf.getvalue()
    def scope(**kw):
        return scope_files(files, **kw)
    ck = "fips140/edwards25519/edwards25519.go\t-\tcheckInitialized"
    expect("selftest_scope_callees: checkInitialized is accepted as a whole callee",
           (scope()[0], ck in SCOPE_CALLEES), (0, True))
    st, msg = scope(callees=SCOPE_CALLEES - {ck})
    expect("selftest_scope_callees: not on the list, checkInitialized fails --check-scope",
           (st, "in the manifest but not in the set: fips140/edwards25519/edwards25519.go - "
                "checkInitialized" in msg), (1, True))
    files_nc = [dataclasses.replace(q, link=["checkInitialized"]) if q.path == POINT_FILE else q
                for q in files]
    st, msg = scope_files(files_nc)
    expect("selftest_scope_callees: with no caller that is whole or has a refusal line, "
           "checkInitialized fails --check-scope", (st, "checkInitialized" in msg), (1, True))
    # The seven nistec helpers, whole callees now, and their negative paths.
    sq = "fips140/nistec/p256.go\t-\tp256Square"
    expect("selftest_scope_helpers: the seven nistec helpers, each noted as a whole callee; "
           "none is deferred",
           (len(NISTEC_HELPERS), NISTEC_HELPERS <= SCOPE_CALLEES, len(SCOPE_DEFERRED_CALLEES),
            sum("note: %s is outside the set but whole" % k.replace("\t", " ") in scope()[1]
                for k in NISTEC_HELPERS)), (7, True, 0, 7))
    st, msg = scope(callees=SCOPE_CALLEES - {sq})
    expect("selftest_scope_helpers: not on the list, p256Square fails --check-scope",
           (st, "in the manifest but not in the set: fips140/nistec/p256.go - p256Square"
            in msg), (1, True))
    p256_files = [dataclasses.replace(q, functions=[f for f in q.functions if f.name != "p256Sqrt"])
                  if q.path == NISTEC_POINT_FILES[1] else q for q in files]
    st, msg = scope_files(p256_files)
    expect("selftest_scope_helpers: with its caller p256Sqrt gone, p256Square fails "
           "--check-scope", (st, "in the manifest but not in the set: fips140/nistec/p256.go - "
                                 "p256Square" in msg), (1, True))
    # The point file's link section (`link_with`): its package variables, the
    # field callees and the type declarations.
    built_all = [(q, build(q, ROOT, files=files)) for q in files if q.out is not None]
    register_link_pkgs(built_all)
    egroup = [(q, rs) for q, rs in built_all if q.package == "edwards25519"]
    for bad, why in (("nope", "no such package"), ("subtle", "a package with a link_name")):
        raises("selftest_link_with: %s is refused (%s)" % (bad, why),
               lambda: link_with_pkgs([(dataclasses.replace(q, link_with=[bad]), rs)
                                       for q, rs in egroup]),
               SystemExit, "link_with names %r" % bad,
               "not a package without a link_name that has whole or link functions")
    expect("selftest_link_vars: the package variables the point functions read, in source "
           "order, each `*T` from `new(T)`; `d` because `d2`'s initialiser reads it",
           [(n, t, len(b) if b else None, i) for n, t, b, i, _x in link_vars(egroup, ROOT)],
           [("identity", "Point", 32, None), ("generator", "Point", 32, None),
            ("d", "Element", 32, None), ("d2", "Element", None, "new(Element).Add(d, d)")])
    expect("selftest_link_vars: the bytes as written in the pinned file",
           [b[:2] + b[-1:] for _n, _t, b, _i, _x in link_vars(egroup, ROOT) if b],
           [["1", "0", "0"], ["0x58", "0x66", "0x66"], ["0xa3", "0x78", "0x52"]])
    expect("selftest_link_with_callees: the 12 field methods the point functions call",
           sorted(r.fn.key for _p, r in link_with_callees(egroup)),
           sorted("Element." + m for m in ("Zero", "One", "Add", "Subtract", "Negate", "Invert",
                                           "Set", "Select", "Swap", "Multiply", "Square", "Equal")))
    # The nistec linked sets: one per point file, each with its own package
    # variable and the fiat methods of its own Element type only.
    ngroup = [(q, rs) for q, rs in built_all if q.package == "nistec"]
    nsets = link_sets(ngroup)
    expect("selftest_link_sets: one set per nistec point file, edwards25519 one set of all",
           ([(n, [q.path for q, _rs in sub]) for n, sub in nsets], has_link_sets(ngroup),
            [n for n, _sub in link_sets(egroup)], has_link_sets(egroup)),
           ([("p%s" % c, [f]) for c, f in zip(("224", "256", "384", "521"), NISTEC_POINT_FILES)],
            True, [None], False))
    expect("selftest_link_sets: the link functions per set, 38 in all",
           [len(link_records(sub)) for _n, sub in nsets], [7, 13, 9, 9])
    expect("selftest_link_vars: each set reads its own `_pNNNB`, declared `var x *T`, with the "
           "element's encoding length of bytes from its b-var body",
           [[(n, t, len(b), b[:2], i) for n, t, b, i, _x in link_vars(sub, ROOT)]
            for _n, sub in nsets],
           [[("_p224B", "P224Element", 28, ["0xb4", "0x5"], None)],
            [("_p256B", "P256Element", 32, ["0x5a", "0xc6"], None)],
            [("_p384B", "P384Element", 48, ["0xb3", "0x31"], None)],
            [("_p521B", "P521Element", 66, ["0x0", "0x51"], None)]])
    expect("selftest_link_with_callees: a set's callees are its own Element's methods; P-224 "
           "has no Sqrt, so no Equal",
           [sorted(r.fn.key for _p, r in link_with_callees(sub)) for _n, sub in nsets],
           [sorted("P%sElement.%s" % (c, m) for m in ms) for c, ms in (
               ("224", ("One", "Set", "Add", "Sub", "Mul", "Square", "Select")),
               ("256", ("One", "Set", "Add", "Sub", "Mul", "Square", "Select", "Equal")),
               ("384", ("One", "Set", "Add", "Sub", "Mul", "Square", "Select", "Equal")),
               ("521", ("One", "Set", "Add", "Sub", "Mul", "Square", "Select", "Equal")))])
    n224 = nsets[0][1]
    raises("selftest_link_sets: a link file with no link_set beside ones with one is refused",
           lambda: link_sets([(dataclasses.replace(q, link_set=None), rs) if q.path ==
                              NISTEC_POINT_FILES[0] else (q, rs) for q, rs in ngroup]),
           SystemExit, "some link files name a link_set and some do not")
    raises("selftest_b_var_bytes: a variable no b-var body sets is refused",
           lambda: b_var_bytes(n224, "_p256B", "P256Element"), SystemExit,
           "_p256B is set 0 times")
    raises("selftest_b_var_bytes: a variable set with another type is refused",
           lambda: b_var_bytes(n224, "_p224B", "P256Element"), SystemExit,
           "declared *P256Element but set with new(P224Element)")
    expect("selftest_link_sets: the emitted section names each set's declarations "
           "`nistec<Set>Link…`, its types the package's own, and no `nistecLinkOwnTypes`",
           [any(l == "def nistec%sLinkPkg : Go.Pkg :=" % c for l in emit_link_fns(ngroup))
            for c in ("P224", "P256", "P384", "P521")] +
           ["nistecLinkOwnTypes" in "\n".join(emit_link_fns(ngroup)),
            "  Go.Phase1.NistecFiat.Src.nistecFiatTypes ++ nistecTypes" in emit_link_fns(ngroup)],
           [True] * 4 + [False, True])
    # The table file's type declarations: in the link files' own once the
    # file has link functions (`link_own_types`), and emitted ahead of its
    # translation (`pending_type_files`) only while it has none.
    tables_decls = ["type projLookupTable struct { points [8]projCached }",
                    "type affineLookupTable struct { points [8]affineCached }",
                    "type nafLookupTable5 struct { points [8]projCached }",
                    "type nafLookupTable8 struct { points [64]affineCached }"]
    expect("selftest_pending_types: with link functions, the table file's types are the link "
           "files' own, after the point file's, and none is pending",
           ([q.path for q in link_files(egroup)], link_own_types(egroup, ROOT)[5:],
            pending_type_files(egroup), emit_pending_types(egroup)),
           ([POINT_FILE, TABLES_FILE], tables_decls, [], []))
    egroup_nl = [(dataclasses.replace(q, link=None, link_with=None) if q.path == TABLES_FILE
                  else q, rs) for q, rs in egroup]
    expect("selftest_pending_types: without link functions, the table file's types are pending "
           "and not among the link files' own",
           ([(q.path, stem) for q, stem in pending_type_files(egroup_nl)],
            [q.path for q in link_files(egroup_nl)], len(link_own_types(egroup_nl, ROOT)),
            "def edwards25519TablesTypes :" in "\n".join(emit_pending_types(egroup_nl))),
           ([(TABLES_FILE, "tables")], [POINT_FILE], 5, True))
    expect("selftest_link_files_rewrite: the point file's rewrite, which changes nothing in the "
           "table file", link_files_rewrite(link_files(egroup), ROOT),
           REWRITE_FILES[POINT_FILE])
    expect("selftest_link_files_rewrite: none for files with no rewrite",
           link_files_rewrite([q for q in link_files(egroup) if q.path == TABLES_FILE], ROOT),
           None)
    saved_rw = dict(REWRITE_FILES)
    try:
        REWRITE_FILES[TABLES_FILE] = {"qualifier": "subtle", "names": ("X",),
                                      "incomparable": ("A", "_", "B")}
        raises("selftest_link_files_rewrite: link files with different rewrites are refused",
               lambda: link_files_rewrite(link_files(egroup), ROOT), SystemExit,
               "have different rewrites")
        del REWRITE_FILES[TABLES_FILE]
        REWRITE_FILES[POINT_FILE] = dict(saved_rw[POINT_FILE], qualifier="subtle")
        raises("selftest_link_files_rewrite: a file with no rewrite that uses the qualifier "
               "is refused", lambda: link_files_rewrite(link_files(egroup), ROOT), SystemExit,
               TABLES_FILE, "uses the qualifier subtle")
        REWRITE_FILES[POINT_FILE] = dict(saved_rw[POINT_FILE],
                                         incomparable=("nafLookupTable5", "_", "incomparable"))
        raises("selftest_link_files_rewrite: a file with no rewrite that declares the struct "
               "the rewrite changes is refused",
               lambda: link_files_rewrite(link_files(egroup), ROOT), SystemExit,
               TABLES_FILE, "declares nafLookupTable5")
    finally:
        REWRITE_FILES.clear()
        REWRITE_FILES.update(saved_rw)
    expect("selftest_declared_type_names: alone and in a group, not a field's type or a type switch",
           declared_type_names(goscan.tokens(
               b"type A struct{ p Point }\n"
               b"type (\n\tPoint struct {\n\t\tx, y B\n\t}\n\tC [2]Point; D = int\n)\n"
               b"func f(x any) { switch x.(type) {} }\n")),
           ["A", "Point", "C", "D"])
    expect("selftest_declared_type_names: the table file's four types",
           declared_type_names(goscan.tokens(read_pinned(
               [q for q in link_files(egroup) if q.path == TABLES_FILE][0], ROOT).encode("utf-8"))),
           ["projLookupTable", "affineLookupTable", "nafLookupTable5", "nafLookupTable8"])
    expect("selftest_link_vars: a form other than the two is refused",
           LINK_VAR_BYTES.match("var x, _ = f([]byte{1})") is None
           and LINK_VAR_INIT.match("var x = g(new(T))") is None, True)
    expect("selftest_fragments: ConstantTimeCompare is not rewritten", fr[0]["rewrites"], [])
    expect("selftest_const_len: a package constant as an array length",
           const_len("var out [p256ElementLen]byte;\nreturn e.bytes(&out)", {"p256ElementLen": "32"}),
           ("var out [32]byte;\nreturn e.bytes(&out)", True))
    expect("selftest_const_len: a name that is not a length, and an unknown name, are kept",
           const_len("x := p256ElementLen + n[k]", {"p256ElementLen": "32"}),
           ("x := p256ElementLen + n[k]", False))
    expect("selftest_package_int_consts: p256.go's element length",
           package_int_consts([(f, None) for f in files
                               if f.path.endswith("nistec/fiat/p256.go")], ROOT),
           {"p256ElementLen": "32"})
    s512 = package_int_consts([(f, None) for f in files
                               if f.path.endswith("sha512/sha512.go")], ROOT)
    expect("selftest_package_int_consts: sha512.go's grouped constants, the string ones and "
           "marshaledSize (an expression) left out",
           (s512["size512"], s512["chunk"], s512["init0"], "magic512" in s512,
            "marshaledSize" in s512),
           ("64", "128", "0x6a09e667f3bcc908", False, False))
    expect("selftest_const_len: a constant expression as an array length, before a type",
           const_len("var tmp [128 + 16]byte;\npadlen := tmp[:t+16]", {}),
           ("var tmp [144]byte;\npadlen := tmp[:t+16]", True))
    expect("selftest_const_len: with constants, parentheses and `*`",
           const_len("var a [(size512 - 2) * 2][chunk]byte", {"size512": "64", "chunk": "0x80"}),
           ("var a [124][0x80]byte", True))
    expect("selftest_const_len: an index or a slice bound is kept, and so is a length naming "
           "a name that is not a constant, or one that would be negative",
           [const_len(t, {"k": "4"})[1] for t in
            ("x := a[k + 1]", "x := a[1 + 2]", "var b [n + 1]byte", "var c [1 - 2]byte",
             "y := s[:t+16]")],
           [False, False, False, False, False])
    gtoks = lambda src: _top_level_decls(src.encode("utf-8"), "g.go")[0][1]
    expect("selftest_const_group_specs: one spec per line",
           [[t.text.decode() for t in sp] for sp in
            const_group_specs(gtoks("const (\n\ta = 1\n\tb = a + 2\n\tc = 0x3\n)\n"))],
           [["a", "=", "1"], ["b", "=", "a", "+", "2"], ["c", "=", "0x3"]])
    expect("selftest_const_group_specs: a spec without a value, a typed spec, two names, "
           "`iota`, and two specs on one line are not split",
           [const_group_specs(gtoks(src)) for src in
            ("const (\n\ta = 1\n\tb\n)\n", "const (\n\ta uint64 = 1\n)\n",
             "const (\n\ta, b = 1, 2\n)\n", "const (\n\ta = iota\n)\n",
             "const (\n\ta = 1; b = 2\n)\n")],
           [None, None, None, None, None])
    expect("selftest_ellipsis_len: `[...]T{…}` counts its elements, a trailing comma or not",
           [ellipsis_len(t, "g.go", "x") for t in
            ("[...]uint64{ 1, 2, 3, }", "[...]uint64{1, 2}", "&T{a: 1}", "[3]uint64{1, 2, 3}")],
           ["[3]uint64{ 1, 2, 3, }", "[2]uint64{1, 2}", "&T{a: 1}", "[3]uint64{1, 2, 3}"])
    raises("selftest_ellipsis_len: a keyed `[...]T` literal is refused",
           lambda: ellipsis_len("[...]uint64{0: 1, 2}", "g.go", "x"), SystemExit, "keyed")
    expect("selftest_declared_link_pkgs: only fips140, from GoFips140Lean/Phase2/Indicator.lean",
           DECLARED_LINK_PKGS,
           {"fips140": {"module": "GoFips140Lean.Phase2.Indicator",
                        "table": "Go.Phase2.Indicator.fips140Imports"}})
    expect("selftest_scope_hash_path: the five functions of the hashing path outside the set, "
           "each noted",
           (len(SCOPE_HASH_PATH),
            sum("note: %s is outside the set but whole, a function of the SHA-384/512 hashing "
                "path" % k.replace("\t", " ") in scope_files(files)[1] for k in SCOPE_HASH_PATH)),
           (5, 5))
    expect("selftest_scope_aes_path: the six functions of the AES path outside the set and the "
           "two methods listed for their refusal lines, each noted",
           (len(SCOPE_AES_PATH),
            sum("note: %s is outside the set but whole, a function of the AES block cipher "
                "path" % k.replace("\t", " ") in scope_files(files)[1] for k in SCOPE_AES_PATH),
            len(SCOPE_AES_REFUSED),
            sum("note: %s is outside the set, listed only for its line in tools/refusals.tsv"
                % k.replace("\t", " ") in scope_files(files)[1] for k in SCOPE_AES_REFUSED)),
           (6, 6, 2, 2))
    # Without the sets, each of the eight is a difference, so the check fails closed.
    st, msg = scope_files(files, aes_path=frozenset(), aes_refused=frozenset())
    expect("selftest_scope_aes_path: without SCOPE_AES_PATH and SCOPE_AES_REFUSED the eight "
           "are differences",
           (st, sum("in the manifest but not in the set: %s" % k.replace("\t", " ") in msg
                    for k in SCOPE_AES_PATH | SCOPE_AES_REFUSED)), (1, 8))
    expect("selftest_scope_gcm_path: the fourteen functions of the GCM core outside the set "
           "and the three listed for their refusal lines, each noted",
           (len(SCOPE_GCM_PATH),
            sum("note: %s is outside the set but whole, a function of the GCM core"
                % k.replace("\t", " ") in scope_files(files)[1] for k in SCOPE_GCM_PATH),
            len(SCOPE_GCM_REFUSED),
            sum("note: %s is outside the set, listed only for its line in tools/refusals.tsv"
                % k.replace("\t", " ") in scope_files(files)[1] for k in SCOPE_GCM_REFUSED)),
           (14, 14, 3, 3))
    # Without the sets, each of the seventeen is a difference.
    st, msg = scope_files(files, gcm_path=frozenset(), gcm_refused=frozenset())
    expect("selftest_scope_gcm_path: without SCOPE_GCM_PATH and SCOPE_GCM_REFUSED the "
           "seventeen are differences",
           (st, sum("in the manifest but not in the set: %s" % k.replace("\t", " ") in msg
                    for k in SCOPE_GCM_PATH | SCOPE_GCM_REFUSED)), (1, 17))
    expect("selftest_declared_link_pkgs_for: only `subtle` for aes/gcm, the declared XORBytes's "
           "table",
           DECLARED_LINK_PKGS_FOR,
           {"aes/gcm": {"subtle": {"module": "GoFips140Lean.Phase2.XorBytes",
                                   "table": "Go.Phase2.XorBytes.subtleXorImports"}}})
    expect("selftest_link_import_on_call: only byteorder's BEUint64",
           LINK_IMPORT_ON_CALL, {"byteorder": frozenset({"BEUint64"})})
    # The qualifier rewrite with called names (`funcs`, the gcm files).
    expect("selftest_field_qual_funcs: a called name is written unqualified",
           field_qual("aes.EncryptBlockInternal(b, d, s)", "aes", ("Block",), "w",
                      ("EncryptBlockInternal",)),
           ("EncryptBlockInternal(b, d, s)", True))
    raises("selftest_field_qual_funcs: the called name used as a value is refused",
           lambda: field_qual("f := aes.EncryptBlockInternal", "aes", ("Block",), "w",
                              ("EncryptBlockInternal",)), SystemExit,
           "`aes.` before something other than Block, a call of EncryptBlockInternal")
    raises("selftest_field_qual_funcs: another `aes.X` is refused",
           lambda: field_qual("c, _ := aes.New(k)", "aes", ("Block",), "w",
                              ("EncryptBlockInternal",)), SystemExit,
           "`aes.` before something other than")
    expect("selftest_field_qual_funcs: a type name is written unqualified",
           field_qual("var b aes.Block", "aes", ("Block",), "w", ("EncryptBlockInternal",)),
           ("var b Block", True))
    # The gcm renames' counts (RENAME_TAG): `seal` has one call in a listed
    # function and one in a function the manifest does not list.
    noasm = [q for q in files if q.path == "reference/go1.24.7/aes/gcm/gcm_noasm.go"][0]
    seal = [fn for fn in noasm.functions if fn.name == "seal"][0]
    for label, rn, want in (
            ("a wrong calls", dataclasses.replace(seal.rename, calls=2),
             "the manifest wants its declaration and 2 calls, and 1 calls in functions it does "
             "not list"),
            ("a wrong calls_unlisted", dataclasses.replace(seal.rename, calls_unlisted=0),
             "the manifest wants its declaration and 1 calls, and 0 calls in functions it does "
             "not list"),
            ("a listed call traded for an unlisted one",
             dataclasses.replace(seal.rename, calls=0, calls_unlisted=2),
             "the manifest wants its declaration and 0 calls, and 2 calls in functions it does "
             "not list")):
        bad = dataclasses.replace(noasm, functions=[
            dataclasses.replace(fn, rename=rn) if fn is seal else fn for fn in noasm.functions])
        raises("selftest_rename_gcm: %s is refused" % label,
               lambda: build(bad, ROOT, files=[bad if q is noasm else q for q in files]),
               SystemExit, "rename of seal", want)
    # A constant with two values across a package's files is refused.
    import tempfile
    with tempfile.TemporaryDirectory() as cd:
        for name, text in (("a.go", "package p\n\nconst n = 1\n"),
                           ("b.go", "package p\n\nconst n = 0x1\n"),
                           ("c.go", "package p\n\nconst n = 2\n")):
            with open(os.path.join(cd, name), "w") as f:
                f.write(text)
        cf = [dataclasses.replace(files[0], path=n) for n in ("a.go", "b.go", "c.go")]
        expect("selftest_package_consts: one value written two ways is one constant",
               package_int_consts([(cf[0], None), (cf[1], None)], cd), {"n": "0x1"})
        raises("selftest_package_consts: a constant with two values is refused",
               lambda: package_int_consts([(cf[0], None), (cf[2], None)], cd), SystemExit,
               "the constant n has two values in the package's files (1 and 2)")
    # link_with with link_imports or read_only only on a program package.
    gcm_pf = [q for q in files if q.path == "reference/go1.24.7/aes/gcm/gcm.go"][0]
    expect("selftest_link_with_imports: a program package may combine them",
           check_link_with_imports([(gcm_pf, [])]), None)
    raises("selftest_link_with_imports: a package with no whole list may not",
           lambda: check_link_with_imports([(dataclasses.replace(gcm_pf, whole=None), [])]),
           SystemExit, "link_with with link_imports or read_only is for a program package")
    expect("selftest_mutate_fragment: drops the first simple statement",
           mutate_fragment("a := 1;\nb := 2;\nreturn a"), ("b := 2;\nreturn a", "a := 1;"))
    expect("selftest_mutate_fragment: not a block opener or a split call",
           mutate_fragment("if c {\nf(\na);\n}"), None)
    old_m = os.environ.get("NORMALIZE_GO_MUTATE_FRAGMENTS")
    os.environ["NORMALIZE_GO_MUTATE_FRAGMENTS"] = "nonsense"
    try:
        raises("selftest_fragments: unknown mutation",
               lambda: fragments_json([], ROOT), SystemExit, "nonsense")
    finally:
        if old_m is None:
            os.environ.pop("NORMALIZE_GO_MUTATE_FRAGMENTS", None)
        else:
            os.environ["NORMALIZE_GO_MUTATE_FRAGMENTS"] = old_m

    # AstTable: manifest order, namespace-qualified, generated and not hand-written.
    derived = [pf for pf in files if pf.out is not None]
    table = emit_ast_table([(pf, build(pf, ROOT, files=files)) for pf in derived])
    expect("selftest_ast_table: imports the derived module",
           "import GoFips140Lean.Fips140.SubtleSrc\n" in table, True)
    entries = [l.strip(" ,[") for l in table.splitlines()
               if l.strip(" ,[").startswith('("') and l.endswith("Surface)")]
    expect("selftest_ast_table: entries in manifest order",
           entries[:6],
           ['("subtle.%s", Go.Fips140.Subtle.Src.%sSurface)' % (n, p) for n, p in
            [("ConstantTimeCompare", "compare"), ("ConstantTimeSelect", "select"),
             ("ConstantTimeByteEq", "byteEq"), ("ConstantTimeEq", "eq"),
             ("ConstantTimeCopy", "copy"), ("ConstantTimeLessOrEq", "lessOrEq")]])
    expect("selftest_ast_table: one entry per manifest function", len(entries), 382)
    expect("selftest_ast_table: a method, package-qualified",
           '("nistec/fiat.P256Element.Add", Go.Phase1.NistecFiat.Src.p256ElementAddSurface)'
           in entries, True)
    expect("selftest_ast_table: a shared module is imported once",
           table.count("import GoFips140Lean.Phase1.NistecFiatSrc\n"), 1)
    expect("selftest_ast_table: one signature per nistec/fiat and math/bits function, "
           "per whole edwards25519 function (25 field, 18 scalar) and per link function "
           "(6 field, 2 subtle, 5 byteorder; the fiat ones and RotateLeft64 are among its 92), "
           "and per function "
           "of the point file (25 targets and checkInitialized) and of the table file (6), "
           "and per nistec function (45) but boothW5 and boothW6 (SIG_DEFERRED), "
           "and per whole or link aes function (15) and aes/gcm function (21)",
           len([l for l in table.splitlines() if l.endswith("Sig)")]),
           92 + 31 + 18 + 2 + 5 + 26 + 6 + 43 + 12 + 15 + 21)
    expect("selftest_ast_table: the table file's type declarations are the link files' own, "
           "with no entry of their own",
           ('("edwards25519#link", Go.Phase1.Edwards25519.Src.edwards25519LinkOwnTypes)' in table,
            "edwards25519#tables" in table, "edwards25519TablesTypes" in table),
           (True, False, False))
    expect("selftest_ast_table: the package's declarations and name",
           ('("nistec/fiat", Go.Phase1.NistecFiat.Src.nistecFiatTypes)' in table,
            '("nistec/fiat", Go.Phase1.NistecFiat.Src.nistecFiatPackage)' in table), (True, True))
    expect("selftest_ast_table: a program package's package-level declarations",
           '("edwards25519/field", Go.Phase1.Edwards25519Field.Src.edwards25519FieldLinkDecls)'
           in table, True)
    expect("selftest_ast_table: none for a program package that uses none",
           "edwards25519Decls)" in table, False)
    # split_field_names: a struct field with several names becomes one field
    # per name; anything else is unchanged.
    expect("split_field_names: two names",
           split_field_names("type uint128 struct { lo, hi uint64 }"),
           "type uint128 struct { lo uint64; hi uint64 }")
    expect("split_field_names: one name per field is unchanged",
           split_field_names("type E struct { l0 uint64; l1 uint64 }"),
           "type E struct { l0 uint64; l1 uint64 }")
    expect("split_field_names: mixed, with an array type",
           split_field_names("type T struct { a uint64; b, c, d [4]uint64 }"),
           "type T struct { a uint64; b [4]uint64; c [4]uint64; d [4]uint64 }")
    expect("mutate_vars: bump-vars changes the last declaration's first literal",
           mutate_vars(["const m uint64 = 7", "x := &E{1, 0}"], "bump-vars")[0],
           ["const m uint64 = 7", "x := &E{2, 0}"])
    expect("mutate_vars: drop-vars drops the last declaration",
           mutate_vars(["const m uint64 = 7", "x := &E{1, 0}"], "drop-vars")[0],
           ["const m uint64 = 7"])
    expect("selftest_fragments: a program package names its whole functions",
           (len(fr_pkgs[2]["varusers"]), "edwards25519/field.Element.Pow22523" in fr_pkgs[2]["varusers"],
            "edwards25519/field.Element.Equal" in fr_pkgs[2]["varusers"]), (31, True, True))
    # The oracle's two-way package-declaration check trusts `varusers`: an
    # emptied list would let a dropped declaration pass. So the scalar
    # package's 18 whole functions are pinned by name here too. The point
    # functions, link functions linked `link_with` the field, are not among
    # them: the package variables they read are typed in their link section
    # (`link_vars`), not declared as `x := &T{…}`.
    expect("selftest_fragments: the scalar package names its 18 whole functions",
           sorted(fr_pkgs[0]["varusers"]),
           sorted("edwards25519." + n for n in
                  ["NewScalar", "Scalar.MultiplyAdd", "Scalar.Add", "Scalar.Subtract",
                   "Scalar.Negate", "Scalar.Multiply", "Scalar.Set", "Scalar.Equal",
                   "fiatScalarCmovznzU64", "fiatScalarMul", "fiatScalarAdd", "fiatScalarSub",
                   "fiatScalarOpp", "fiatScalarNonzero", "fiatScalarFromMontgomery",
                   "fiatScalarToMontgomery", "fiatScalarToBytes", "fiatScalarFromBytes"]))
    expect("split_field_names: not a struct",
           split_field_names("type fiatScalarMontgomeryDomainFieldElement [4]uint64"),
           "type fiatScalarMontgomeryDomainFieldElement [4]uint64")


def main():
    ap = argparse.ArgumentParser()
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--emit", action="store_true")
    g.add_argument("--check", action="store_true")
    g.add_argument("--print", action="store_true", dest="show")
    g.add_argument("--selftest", action="store_true",
                   help="test the Go scanner and normalizer on synthetic Go text")
    g.add_argument("--fragments", action="store_true",
                   help="print each derived function's signature and Fragment as "
                        "JSON, for `go-oracle asts`")
    g.add_argument("--bodies", nargs="+", metavar="FILE",
                   help="print every function body's byte range, for "
                        "tools/oracle-check.sh to compare with go/parser")
    g.add_argument("--check-scope", metavar="SET",
                   help="fail unless the manifest's functions are exactly the "
                        "set in SET (tools/phase1-set.tsv)")
    args = ap.parse_args()

    if args.bodies:
        return bodies_mode(args.bodies)
    if args.selftest:
        return selftest()

    try:
        files = manifest.load_manifest(MANIFEST)
        manifest.verify_pins(files, ROOT)
    except manifest.ManifestError as e:
        sys.exit("normalize-go: %s" % e)
    if args.check_scope:
        return check_scope(args.check_scope, files)
    derived = [pf for pf in files if pf.out is not None]
    # `--fragments` and `--print` need only the texts; the refusal table is
    # read (and held to the manifest) by `--emit` and `--check`.
    refusals = None if args.fragments or args.show else load_refusals(REFUSALS, files)
    built = [(pf, build(pf, ROOT, refusals, files=files)) for pf in derived]

    if args.show:
        for pf, records in built:
            print("#" * 72)
            print(pf.path)
            for r in records:
                print("=" * 72)
                print("%s  (%s)" % (r.fn.key, r.fn.prefix))
                print("-- GoSrc " + "-" * 62)
                print(r.go_src.replace("\t", "<TAB>"))
                print("-- Src " + "-" * 64)
                print(r.src)
                print("-- Fragment  rewrites: %s" % (", ".join(r.applied) or "none"))
                print(r.frag)
        return 0

    if args.fragments:
        sys.stdout.write(fragments_json(built, ROOT))
        return 0

    outs = emit_outs(built)
    if args.emit:
        for rel, text in outs:
            out = os.path.join(ROOT, rel)
            os.makedirs(os.path.dirname(out), exist_ok=True)
            with open(out, "w") as f:
                f.write(text)
            print("normalize-go: wrote %s" % out)
        os.makedirs(os.path.dirname(AST_TABLE), exist_ok=True)
        with open(AST_TABLE, "w") as f:
            f.write(emit_ast_table(built))
        print("normalize-go: wrote %s" % AST_TABLE)
        return 0

    checks = [(os.path.join(ROOT, rel), text) for rel, text in outs]
    checks.append((AST_TABLE, emit_ast_table(built)))
    status = 0
    for out, want in checks:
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
