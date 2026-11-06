#!/usr/bin/env bash
# Compare the normalizer's own Go scanner with Go's parser, over every file in
# the go1.24.7 purego tree plus every file the manifest pins.
#
# Usage: tools/oracle-check.sh bodies          GOROOT
#        tools/oracle-check.sh mutation-bodies GOROOT
#        tools/oracle-check.sh asts
#        tools/oracle-check.sh mutation-asts
#
#   bodies           run `go-oracle bodies` and `normalize-go.py --bodies` over
#                    the same files and diff. Any difference exits 1 and prints
#                    the first 20 differing lines (each names file, offset and
#                    function). Success prints
#                    `oracle-check: bodies PASS (<n> functions)`.
#   mutation-bodies  prove the comparison can fail. The unmutated run must pass;
#                    then NORMALIZE_GO_MUTATE=bodies-off-by-one (every body_end
#                    one too small) must make it exit 1 with differing lines.
#                    Exits 0 only if the mutation is caught.
#
#   asts             the AST oracle. Runs `lake exe print-asts` (every parsed
#                    `<name>Surface` as an s-expression, then every parsed
#                    `<prefix>Sig` and each declaration package's parsed type
#                    declarations and package name) and `go-oracle asts` on
#                    `normalize-go.py --fragments` (the same s-expressions from
#                    go/parser) and diffs them. go-oracle also checks each
#                    normalized signature and type declaration against its
#                    reading of the pinned file it was taken from. Success
#                    prints `oracle-check: asts PASS (<n> functions, <g>
#                    signatures, the type declarations and package clause of
#                    <p> package(s); originals: <c> compared, <s> skipped)`.
#                    It reads only
#                    the normalized fragments, never a GOROOT, so it takes no
#                    GOROOT argument and applies no VERSION check: it builds
#                    tools/go-oracle with whatever `go` is on PATH under
#                    GOTOOLCHAIN=local and prints that `go version` on stderr.
#                    CI runs it under the go1.24.7 setup-go step. It also
#                    checks tools/oracle-fixtures/asts-fixtures.json, fragments
#                    covering grammar forms the derived functions do not use:
#                    go-oracle renders them, `fromExternal go` parses them in
#                    a Lean file generated from the same JSON, and any
#                    difference or refusal fails the check (stderr names the
#                    fragment count on success).
#                    It also checks the normalization pass itself. For every
#                    manifest function, `normalize-go.py --fragments` carries
#                    the ORIGINAL body (byte-exact from the pinned file, as in
#                    GoSrc) beside the fragment. go-oracle renders the original
#                    in the same signature wrapper as the fragment, and the two
#                    renderings must be equal: that is what trusts comment
#                    stripping, `;` insertion, dedent and slash-minus spacing
#                    to Go's own reading of the text rather than to argument.
#                    A function with fragment rewrites differs from its
#                    original on purpose, so it is skipped (only the four
#                    nistec `pNNNB`, whose `b-var` rewrite replaces the whole
#                    body: `const-len`, `field-qual`, `var-split`,
#                    `define-split`, `var-define` and `rename` are compared
#                    with go-oracle making the same rewrite in the original),
#                    and a line on stderr names it and the rewrite tags. A
#                    mismatch exits 1 and names the function.
#   mutation-asts    prove the asts comparison can fail, on all of its paths.
#                    The unmutated run must pass. Then eight mutated runs
#                    must each fail for the reason planted (1 to 4 and 6 AS A
#                    DISAGREEMENT, 5, 7 and 8 as go-oracle's refusal of that
#                    one text), not as a crash:
#                    1. the derived functions: PRINT_ASTS_MUTATE=1 makes
#                       print-asts change the first `(lit 1)` it prints to
#                       `(lit 2)`. If PRINT_ASTS_MUTATE_FN names a function
#                       (as print-asts prints it, e.g. nistec/fiat.p256Mul), the
#                       change lands in that function's first `(lit N)`
#                       instead, which becomes `(lit 1N)`, and the diff must
#                       name that function. CI runs this once with a fiat
#                       function, so the planted change is outside `subtle`.
#                    2. the fixtures: ASTS_MUTATE_FIXTURE=1 makes the Lean
#                       side parse a changed fragment (the first integer
#                       literal of the first fixture without a string or rune
#                       literal is increased by one), while go-oracle reads the
#                       committed fixture file; the fixture comparison must
#                       report the disagreement.
#                    3. the originals: NORMALIZE_GO_MUTATE_FRAGMENTS=
#                       drop-statement makes `normalize-go.py --fragments`
#                       remove one whole simple statement from the first
#                       fragment without a rewrite that has one (the
#                       fragment still parses, so only the comparison with
#                       the original can see it). The originals comparison
#                       must fail AS A DISAGREEMENT and name that function.
#                       (Dropping only an inserted `;` would not do: Go reads
#                       a line break as a `;` there, so the rendering is the
#                       same.)
#                    4. the signatures: PRINT_ASTS_MUTATE=swap-params makes
#                       print-asts swap the first two parameter names of the
#                       first signature that has two (or of the signature
#                       PRINT_ASTS_MUTATE_SIG_FN names, as `<GoName>#sig`), as
#                       a grammar that misgrouped or reordered parameters
#                       would; the diff must name that `#sig` line.
#                    5. the signature text: NORMALIZE_GO_MUTATE_FRAGMENTS=
#                       swap-sig-params swaps two parameter names in one
#                       normalized signature that go-oracle reads; both sides
#                       would agree on it, so go-oracle's check against the
#                       pinned file must refuse it, naming the function.
#                    6. the named results: PRINT_ASTS_MUTATE=swap-results
#                       makes print-asts swap the first two named-result
#                       names of the first signature that has two (or of the
#                       signature PRINT_ASTS_MUTATE_RES_FN names, as
#                       `<GoName>#sig`), as a grammar that misgrouped or
#                       reordered named results would; the diff must name
#                       that `#sig` line.
#                    7. the package declarations: NORMALIZE_GO_MUTATE_FRAGMENTS=
#                       bump-vars increases a literal of the last package-level
#                       declaration of the first program package that has some
#                       (feOne's first limb); both sides would agree on it, so
#                       go-oracle's check against the pinned files must refuse
#                       it as rendering differently.
#                    8. a dropped package declaration: NORMALIZE_GO_MUTATE_FRAGMENTS=
#                       drop-vars removes that declaration; go-oracle must
#                       refuse the list as missing a declaration that a whole
#                       function names.
#                    9. the link files' own types: NORMALIZE_GO_MUTATE_FRAGMENTS=
#                       bump-link-types increases the first literal of the
#                       last declaration of the `#link` entry (the table
#                       file's, which has no rewrite but is read with the
#                       point file's); go-oracle must refuse it as rendering
#                       differently from the pinned files.
#                    Exits 0 only if all nine mutations are caught.
#
# Exit codes: 0 ok. 1 the producers disagree, either producer refuses a file or
# construct (go-oracle or the normalizer, in both modes), a pinned file differs
# from the manifest, or the mutation went unnoticed. 2 the check could not run
# (bad arguments, wrong toolchain, failure to build the oracle or print-asts).
# GOROOT must be go1.24.7 (see tools/purego-files.sh); a newer toolchain is
# never allowed to switch in.
set -uo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(dirname "$HERE")"

die() { echo "oracle-check: $*" >&2; exit 2; }

# ---------------------------------------------------------------------------
# asts and mutation-asts: no GOROOT. See the header.
asts_main() {
  local mode="$1"
  export GOTOOLCHAIN=local
  export PATH="$HOME/.elan/bin:$PATH"
  command -v go > /dev/null || die "no go on PATH"
  echo "oracle-check: $mode uses $(go version)" >&2
  command -v lake > /dev/null || die "no lake on PATH"

  local tmp
  tmp="$(mktemp -d)"
  trap 'rm -rf "$tmp"' EXIT

  ( cd "$ROOT/tools/go-oracle" && go build -o "$tmp/go-oracle" . ) || die "cannot build tools/go-oracle"
  ( cd "$ROOT" && lake build print-asts > "$tmp/lake.log" 2>&1 ) \
    || { head -n 40 "$tmp/lake.log" >&2; die "cannot build print-asts"; }
  local exe="$ROOT/.lake/build/bin/print-asts"
  [[ -x "$exe" ]] || die "no print-asts binary at $exe"

  python3 "$ROOT/tools/normalize-go.py" --fragments > "$tmp/frags.json" 2> "$tmp/frags.err" \
    || { echo "oracle-check: normalize-go.py --fragments refused:" >&2; head -n 20 "$tmp/frags.err" >&2; exit 1; }

  # compare: reads PRINT_ASTS_MUTATE from the environment. Returns 1 when the
  # producers disagree or either one refuses; the message says which.
  compare() {
    "$tmp/go-oracle" asts "$tmp/frags.json" > "$tmp/oracle.txt" 2> "$tmp/oracle.err" \
      || { echo "oracle-check: go-oracle asts refused:" >&2; head -n 20 "$tmp/oracle.err" >&2; return 1; }
    "$exe" > "$tmp/lean.txt" 2> "$tmp/lean.err" \
      || { echo "oracle-check: print-asts refused:" >&2; head -n 20 "$tmp/lean.err" >&2; return 1; }
    if ! diff "$tmp/oracle.txt" "$tmp/lean.txt" > "$tmp/diff.txt"; then
      echo "oracle-check: asts FAIL: go-oracle (<) and print-asts (>) disagree:" >&2
      head -n 20 "$tmp/diff.txt" >&2
      return 1
    fi
    # "<functions> <signatures> <packages> <declaration lists>": body lines,
    # `#sig` lines, `#types` lines (each package also has a `#package` line)
    # and `#vars` lines (a program package's package-level declarations).
    awk -F'\t' '{ if ($1 ~ /#sig$/) s++; else if ($1 ~ /#types$/) t++; else if ($1 ~ /#vars$/) v++; else if ($1 !~ /#package$/) f++ }
      END { printf "%d %d %d %d\n", f, s, t, v }' "$tmp/oracle.txt" > "$tmp/count.txt"
    compare_originals "$tmp/frags.json" || return 1
    compare_fixtures || return 1
    return 0
  }

  # compare_originals FRAGMENTS.json: the normalization pass against go/parser.
  # Each entry of `normalize-go.py --fragments` carries the function's original
  # body next to its normalized fragment. For every entry without fragment
  # rewrites, go-oracle renders the original and the fragment, each wrapped in
  # the function's real signature, and the two renderings must be equal.
  # Entries with rewrites are skipped, each named on stderr with its tags,
  # except those whose only rewrite is `const-len` (see below).
  # Writes "<compared> <skipped>" to $tmp/orig-counts.txt. Returns 1 on a
  # mismatch (naming the functions) or when go-oracle refuses either text.
  compare_originals() {
    python3 - "$1" "$tmp/orig-a.json" "$tmp/orig-b.json" "$tmp/orig-counts.txt" <<'PY' \
      || { echo "oracle-check: cannot read the fragments" >&2; return 1; }
import json, sys
entries = json.load(open(sys.argv[1]))
orig, frag, skipped = [], [], 0
for e in entries:
    if "fragment" not in e:
        continue  # a package entry (type declarations and package clause)
    # An entry whose rewrites are among `const-len`, `field-qual`,
    # `var-split`, `define-split` and `var-define` is compared too, with
    # go-oracle reading its original with the same rewrites made: with the
    # pinned file's integer constants (`const-len`), so the name
    # `[p256ElementLen]` renders as the value the fragment holds; with the
    # qualifier (`field` or `fiat`) written away (`field-qual`); with
    # `var a, b T` as one declaration per name (`var-split`); with
    # `a, b := e1, e2` as one definition per name (`define-split`); and
    # with `var x = e` as `x := e` (`var-define`); and with each call of a
    # renamed function written under its new name (`rename`). The `b-var`
    # rewrite of the four nistec `pNNNB` bodies replaces a whole body, so
    # those are skipped.
    if any(t not in ("const-len", "field-qual", "var-split", "define-split", "var-define",
                     "rename")
           for t in e["rewrites"]):
        skipped += 1
        sys.stderr.write("oracle-check: asts originals: skipped %s (fragment rewrites: %s)\n"
                         % (e["name"], ", ".join(e["rewrites"])))
        continue
    o = {"name": e["name"], "signature": e["signature"], "fragment": e["original"]}
    if "const-len" in e["rewrites"]:
        o["constsfile"] = e["sigfile"]
    if "field-qual" in e["rewrites"]:
        # The qualifier and names the normalizer wrote away, which the
        # entry carries (`field` and `Element` for the edwards25519 point
        # file, `fiat` and the four Element types for the nistec ones).
        o["stripqual"] = e["stripqual"]
        o["stripnames"] = e["stripnames"]
    if "var-split" in e["rewrites"]:
        o["splitvars"] = True
    if "define-split" in e["rewrites"]:
        o["splitdefines"] = True
    if "var-define" in e["rewrites"]:
        o["vardefines"] = True
    if "rename" in e["rewrites"]:
        o["renames"] = e["renames"]
    orig.append(o)
    frag.append({"name": e["name"], "signature": e["signature"], "fragment": e["fragment"]})
json.dump(orig, open(sys.argv[2], "w"))
json.dump(frag, open(sys.argv[3], "w"))
open(sys.argv[4], "w").write("%d %d\n" % (len(orig), skipped))
PY
    "$tmp/go-oracle" asts "$tmp/orig-a.json" > "$tmp/orig-a.txt" 2> "$tmp/orig-a.err" \
      || { echo "oracle-check: go-oracle asts refused an original body:" >&2; head -n 20 "$tmp/orig-a.err" >&2; return 1; }
    "$tmp/go-oracle" asts "$tmp/orig-b.json" > "$tmp/orig-b.txt" 2> "$tmp/orig-b.err" \
      || { echo "oracle-check: go-oracle asts refused a normalized fragment:" >&2; head -n 20 "$tmp/orig-b.err" >&2; return 1; }
    if ! diff "$tmp/orig-a.txt" "$tmp/orig-b.txt" > "$tmp/orig-diff.txt"; then
      echo "oracle-check: asts FAIL: original body (<) and normalized fragment (>) render differently for: $(awk -F'\t' '/^</ { sub(/^< /, "", $1); printf "%s ", $1 }' "$tmp/orig-diff.txt")" >&2
      head -n 20 "$tmp/orig-diff.txt" | cut -c1-300 >&2
      return 1
    fi
    echo "oracle-check: asts originals agree ($(cut -d' ' -f1 "$tmp/orig-counts.txt") compared, $(cut -d' ' -f2 "$tmp/orig-counts.txt") skipped)" >&2
    return 0
  }

  # compare_fixtures: the grammar's expression and statement forms, beyond
  # what the derived functions use. tools/oracle-fixtures/asts-fixtures.json holds
  # fragments in the --fragments format; go-oracle renders them with go/parser,
  # and the Lean side parses each fragment with `fromExternal go` and prints it
  # with `Go.Surface.stmtsToSexp`, from a file generated here from the same
  # JSON, so the two sides cannot drift apart. Returns 1 when they disagree or
  # either side refuses an entry.
  #
  # A fixture entry may also carry a head (`sigsrc`, with the pinned file
  # `sigfile` that declares it) or be a package entry (`decls`, `package`
  # and `declfiles`, no fragment), for the declaration grammar: go-oracle
  # checks each against its file under tools/oracle-fixtures and prints its
  # `#sig`, or `#types` and `#package`, lines, and the Lean side prints the
  # same lines from `fromExternal go_sig`, `go_typedecl` (a list of two or
  # more declarations) and `go_package`, in go-oracle's order. The paths are
  # relative to the repository root, where go-oracle runs.
  compare_fixtures() {
    local fx="$ROOT/tools/oracle-fixtures/asts-fixtures.json"
    ( cd "$ROOT" && "$tmp/go-oracle" asts "$fx" ) > "$tmp/fx-oracle.txt" 2> "$tmp/fx-oracle.err" \
      || { echo "oracle-check: go-oracle asts refused a fixture:" >&2; head -n 20 "$tmp/fx-oracle.err" >&2; return 1; }
    python3 - "$fx" > "$tmp/Fixtures.lean" <<'PY' \
      || { echo "oracle-check: cannot read $fx" >&2; return 1; }
import json, os, re, sys
entries = json.load(open(sys.argv[1]))
if os.environ.get("ASTS_MUTATE_FIXTURE", "") not in ("", "1"):
    sys.exit("oracle-check: unknown ASTS_MUTATE_FIXTURE (only 1 is defined)")
if os.environ.get("ASTS_MUTATE_FIXTURE") == "1":
    # The Lean side only: increase the first decimal literal of the first
    # fixture that holds no string or rune literal (so the literal cannot be
    # inside one). A fixture file with no such literal is an error, not a
    # silent no-op.
    num = re.compile(r"(?<![\w.])([0-9]+)(?![\w.])")
    for e in entries:
        if "fragment" not in e:
            continue
        f = e["fragment"]
        m = None if ('"' in f or "'" in f) else num.search(f)
        if m and not (len(m.group(1)) > 1 and m.group(1).startswith("0")):
            e["fragment"] = f[:m.start()] + str(int(m.group(1)) + 1) + f[m.end():]
            sys.stderr.write("oracle-check: ASTS_MUTATE_FIXTURE: %s: %s -> %s\n"
                             % (e["name"], m.group(1), int(m.group(1)) + 1))
            break
    else:
        sys.exit("oracle-check: ASTS_MUTATE_FIXTURE=1 but no fixture literal to change")
print("import GoFips140Lean.Go.Grammar")
print("import GoFips140Lean.Go.Sexp")
def q(s):
    # JSON string escapes are a subset of Lean's (\" \\ \n \t \uXXXX).
    return json.dumps(s, ensure_ascii=True)
for e in entries:
    if "decls" in e:
        continue
    print("#eval IO.print (%s ++ Go.Surface.stmtsToSexp (fromExternal go %s : List Go.Surface.SStmt) ++ \"\\n\")"
          % (q(e["name"] + "\t"), q(e["fragment"])))
for e in entries:
    if "sigsrc" in e:
        print("#eval IO.print (%s ++ Go.Surface.SSig.toSexp (fromExternal go_sig %s : Go.Surface.SSig) ++ \"\\n\")"
              % (q(e["name"] + "#sig\t"), q(e["sigsrc"])))
for e in entries:
    if "decls" in e:
        print("#eval IO.print (%s ++ Go.Surface.typeDeclsToSexp (fromExternal go_typedecl %s : List Go.Surface.STypeDecl) ++ \"\\n\")"
              % (q(e["name"] + "#types\t"), q(e["decls"])))
        print("#eval IO.print (%s ++ Go.sexpQuote (fromExternal go_package %s : String) ++ \"\\n\")"
              % (q(e["name"] + "#package\t"), q(e["package"])))
PY
    ( cd "$ROOT" && lake env lean "$tmp/Fixtures.lean" ) > "$tmp/fx-lean.txt" 2> "$tmp/fx-lean.err" \
      || { echo "oracle-check: the grammar refused a fixture:" >&2; head -n 20 "$tmp/fx-lean.txt" "$tmp/fx-lean.err" >&2; return 1; }
    if ! diff "$tmp/fx-oracle.txt" "$tmp/fx-lean.txt" > "$tmp/fx-diff.txt"; then
      echo "oracle-check: asts FAIL: fixtures: go-oracle (<) and the grammar (>) disagree:" >&2
      head -n 20 "$tmp/fx-diff.txt" >&2
      return 1
    fi
    echo "oracle-check: asts fixtures agree ($(wc -l < "$tmp/fx-oracle.txt" | tr -d ' ') fragments)" >&2
    return 0
  }

  case "$mode" in
    asts)
      if compare; then
        read -r nf ns np nv < "$tmp/count.txt"
        echo "oracle-check: asts PASS ($nf functions, $ns signatures, the type declarations and package clause of $np package(s), the package declarations of $nv; originals: $(cut -d' ' -f1 "$tmp/orig-counts.txt") compared, $(cut -d' ' -f2 "$tmp/orig-counts.txt") skipped)"
        exit 0
      fi
      exit 1
      ;;
    mutation-asts)
      compare || { echo "oracle-check: mutation-asts: the unmutated run already fails" >&2; exit 1; }
      local fn="${PRINT_ASTS_MUTATE_FN:-}" what
      if [[ -n "$fn" ]]; then what="first (lit N) of $fn -> (lit 1N)"; else what="(lit 1) -> (lit 2)"; fi
      # 1. The derived functions' path.
      if PRINT_ASTS_MUTATE=1 compare 2> "$tmp/mut.err"; then
        echo "oracle-check: mutation-asts FAIL: the $what mutation went unnoticed" >&2
        exit 1
      fi
      # It must fail because the producers disagree, not because something broke.
      if ! grep -q 'asts FAIL: go-oracle' "$tmp/mut.err"; then
        echo "oracle-check: mutation-asts FAIL: the mutated run failed for another reason:" >&2
        head -n 20 "$tmp/mut.err" >&2
        exit 1
      fi
      # And in the named function, not somewhere else.
      if [[ -n "$fn" ]] && ! awk -F'\t' -v want="> $fn" '$1 == want { found = 1 } END { exit !found }' "$tmp/diff.txt"; then
        echo "oracle-check: mutation-asts FAIL: the diff does not name $fn:" >&2
        head -n 4 "$tmp/diff.txt" >&2
        exit 1
      fi
      local nderived
      nderived="$(grep -c '^[<>]' "$tmp/diff.txt")"
      # 2. The fixtures' path. The derived functions are unmutated here, so
      # compare reaches compare_fixtures, which must report the disagreement.
      if ASTS_MUTATE_FIXTURE=1 compare 2> "$tmp/mutfx.err"; then
        echo "oracle-check: mutation-asts FAIL: the fixture mutation went unnoticed" >&2
        exit 1
      fi
      if ! grep -q 'asts FAIL: fixtures' "$tmp/mutfx.err"; then
        echo "oracle-check: mutation-asts FAIL: the mutated fixture run failed for another reason:" >&2
        head -n 20 "$tmp/mutfx.err" >&2
        exit 1
      fi
      local fxwhat
      fxwhat="$(sed -n 's/^oracle-check: ASTS_MUTATE_FIXTURE: //p' "$tmp/mutfx.err")"
      # 3. The originals' path: a statement dropped from one fragment. The
      # other comparisons are not run, so only the originals can notice.
      NORMALIZE_GO_MUTATE_FRAGMENTS=drop-statement python3 "$ROOT/tools/normalize-go.py" --fragments \
        > "$tmp/frags-mut.json" 2> "$tmp/frags-mut.err" \
        || { echo "oracle-check: mutation-asts FAIL: the fragment mutation could not be planted:" >&2; head -n 20 "$tmp/frags-mut.err" >&2; exit 1; }
      local mutfn
      mutfn="$(sed -n 's/^normalize-go: NORMALIZE_GO_MUTATE_FRAGMENTS: \(.*\): dropped .*/\1/p' "$tmp/frags-mut.err")"
      [[ -n "$mutfn" ]] || { echo "oracle-check: mutation-asts FAIL: the fragment mutation named no function" >&2; exit 1; }
      if compare_originals "$tmp/frags-mut.json" 2> "$tmp/mutorig.err"; then
        echo "oracle-check: mutation-asts FAIL: the statement dropped from $mutfn went unnoticed" >&2
        exit 1
      fi
      if ! grep -q 'asts FAIL: original body' "$tmp/mutorig.err"; then
        echo "oracle-check: mutation-asts FAIL: the mutated originals run failed for another reason:" >&2
        head -n 20 "$tmp/mutorig.err" >&2
        exit 1
      fi
      if ! grep 'asts FAIL: original body' "$tmp/mutorig.err" | grep -q " $mutfn "; then
        echo "oracle-check: mutation-asts FAIL: the originals diff does not name $mutfn:" >&2
        head -n 4 "$tmp/mutorig.err" >&2
        exit 1
      fi
      # 4. The signatures' path: PRINT_ASTS_MUTATE=swap-params makes
      # print-asts swap the first two parameter names of a signature, as a
      # grammar that misgrouped or reordered parameters would. The comparison
      # must fail as a disagreement on that signature's `#sig` line.
      local sigfn="${PRINT_ASTS_MUTATE_SIG_FN:-}"
      if PRINT_ASTS_MUTATE=swap-params PRINT_ASTS_MUTATE_FN="$sigfn" compare 2> "$tmp/mutsig.err"; then
        echo "oracle-check: mutation-asts FAIL: the swapped parameter names went unnoticed" >&2
        exit 1
      fi
      if ! grep -q 'asts FAIL: go-oracle' "$tmp/mutsig.err"; then
        echo "oracle-check: mutation-asts FAIL: the swapped-parameter run failed for another reason:" >&2
        head -n 20 "$tmp/mutsig.err" >&2
        exit 1
      fi
      local sigwhat sigline
      # compare sends print-asts' stderr, which names the swap, to lean.err.
      sigwhat="$(sed -n 's/^print-asts: PRINT_ASTS_MUTATE=swap-params: //p' "$tmp/lean.err")"
      sigline="${sigwhat%%: *}"
      if [[ -z "$sigline" ]] || ! awk -F'\t' -v want="> $sigline" '$1 == want { found = 1 } END { exit !found }' "$tmp/diff.txt"; then
        echo "oracle-check: mutation-asts FAIL: the diff does not name the swapped signature ${sigline:-?}:" >&2
        head -n 4 "$tmp/diff.txt" >&2
        exit 1
      fi
      # Counted now, before a later step's comparison overwrites diff.txt.
      local nsig
      nsig="$(grep -c '^[<>]' "$tmp/diff.txt")"
      # 5. The normalizer's signature text against the pinned file:
      # NORMALIZE_GO_MUTATE_FRAGMENTS=swap-sig-params swaps two parameter
      # names in one `sigsrc` that go-oracle reads. Both sides of the
      # comparison would agree on the swapped text, so only go-oracle's check
      # against the pinned file can see it; it must refuse, naming the
      # function.
      NORMALIZE_GO_MUTATE_FRAGMENTS=swap-sig-params python3 "$ROOT/tools/normalize-go.py" --fragments \
        > "$tmp/frags-sig.json" 2> "$tmp/frags-sig.err" \
        || { echo "oracle-check: mutation-asts FAIL: the signature mutation could not be planted:" >&2; head -n 20 "$tmp/frags-sig.err" >&2; exit 1; }
      local swapfn
      swapfn="$(sed -n 's/^normalize-go: NORMALIZE_GO_MUTATE_FRAGMENTS: \(.*\): swapped .*/\1/p' "$tmp/frags-sig.err")"
      [[ -n "$swapfn" ]] || { echo "oracle-check: mutation-asts FAIL: the signature mutation named no function" >&2; exit 1; }
      if "$tmp/go-oracle" asts "$tmp/frags-sig.json" > /dev/null 2> "$tmp/mutsigsrc.err"; then
        echo "oracle-check: mutation-asts FAIL: the parameter names swapped in $swapfn's signature text went unnoticed" >&2
        exit 1
      fi
      if ! grep -q "asts: $swapfn: the normalized signature and the pinned file render differently" "$tmp/mutsigsrc.err"; then
        echo "oracle-check: mutation-asts FAIL: the swapped signature text failed for another reason:" >&2
        head -n 20 "$tmp/mutsigsrc.err" >&2
        exit 1
      fi
      # 6. The named results' path: PRINT_ASTS_MUTATE=swap-results makes
      # print-asts swap the first two named-result names of a signature. The
      # comparison must fail as a disagreement on that signature's `#sig` line.
      local resfn="${PRINT_ASTS_MUTATE_RES_FN:-}"
      if PRINT_ASTS_MUTATE=swap-results PRINT_ASTS_MUTATE_FN="$resfn" compare 2> "$tmp/mutres.err"; then
        echo "oracle-check: mutation-asts FAIL: the swapped named results went unnoticed" >&2
        exit 1
      fi
      if ! grep -q 'asts FAIL: go-oracle' "$tmp/mutres.err"; then
        echo "oracle-check: mutation-asts FAIL: the swapped-results run failed for another reason:" >&2
        head -n 20 "$tmp/mutres.err" >&2
        exit 1
      fi
      local reswhat resline
      reswhat="$(sed -n 's/^print-asts: PRINT_ASTS_MUTATE=swap-results: //p' "$tmp/lean.err")"
      resline="${reswhat%%: *}"
      if [[ -z "$resline" ]] || ! awk -F'\t' -v want="> $resline" '$1 == want { found = 1 } END { exit !found }' "$tmp/diff.txt"; then
        echo "oracle-check: mutation-asts FAIL: the diff does not name the signature with swapped results ${resline:-?}:" >&2
        head -n 4 "$tmp/diff.txt" >&2
        exit 1
      fi
      local nres
      nres="$(grep -c '^[<>]' "$tmp/diff.txt")"
      # 7 and 8. The package declarations against the pinned files: a changed
      # literal must render differently, and a dropped declaration must be
      # reported missing. Both sides of the comparison would agree on either,
      # so only go-oracle's checks against the pinned files can see them.
      local vmut vwhat=() vwant
      for vmut in bump-vars drop-vars; do
        NORMALIZE_GO_MUTATE_FRAGMENTS=$vmut python3 "$ROOT/tools/normalize-go.py" --fragments \
          > "$tmp/frags-$vmut.json" 2> "$tmp/frags-$vmut.err" \
          || { echo "oracle-check: mutation-asts FAIL: the $vmut mutation could not be planted:" >&2; head -n 20 "$tmp/frags-$vmut.err" >&2; exit 1; }
        local vdesc
        vdesc="$(sed -n 's/^normalize-go: NORMALIZE_GO_MUTATE_FRAGMENTS: //p' "$tmp/frags-$vmut.err")"
        [[ -n "$vdesc" ]] || { echo "oracle-check: mutation-asts FAIL: the $vmut mutation named no package" >&2; exit 1; }
        if "$tmp/go-oracle" asts "$tmp/frags-$vmut.json" > /dev/null 2> "$tmp/mut-$vmut.err"; then
          echo "oracle-check: mutation-asts FAIL: the $vmut mutation ($vdesc) went unnoticed" >&2
          exit 1
        fi
        if [[ "$vmut" == bump-vars ]]; then
          vwant="the normalized package declarations and the pinned files render differently"
        else
          vwant="is missing from the normalized declarations"
        fi
        if ! grep -q "$vwant" "$tmp/mut-$vmut.err"; then
          echo "oracle-check: mutation-asts FAIL: the $vmut mutation failed for another reason:" >&2
          head -n 20 "$tmp/mut-$vmut.err" >&2
          exit 1
        fi
        vwhat+=("$vmut ($vdesc)")
      done
      # 9. The link files' own type declarations against the pinned files,
      # through the entry whose rewrites go-oracle also applies to the table
      # file, which has none of its own: a changed literal in the table
      # file's last declaration must render differently.
      NORMALIZE_GO_MUTATE_FRAGMENTS=bump-link-types python3 "$ROOT/tools/normalize-go.py" --fragments \
        > "$tmp/frags-lt.json" 2> "$tmp/frags-lt.err" \
        || { echo "oracle-check: mutation-asts FAIL: the bump-link-types mutation could not be planted:" >&2; head -n 20 "$tmp/frags-lt.err" >&2; exit 1; }
      local ltdesc
      ltdesc="$(sed -n 's/^normalize-go: NORMALIZE_GO_MUTATE_FRAGMENTS: //p' "$tmp/frags-lt.err")"
      [[ -n "$ltdesc" ]] || { echo "oracle-check: mutation-asts FAIL: the bump-link-types mutation named no entry" >&2; exit 1; }
      if "$tmp/go-oracle" asts "$tmp/frags-lt.json" > /dev/null 2> "$tmp/mut-lt.err"; then
        echo "oracle-check: mutation-asts FAIL: the bump-link-types mutation ($ltdesc) went unnoticed" >&2
        exit 1
      fi
      if ! grep -q "the normalized type declarations and the pinned files render differently" "$tmp/mut-lt.err"; then
        echo "oracle-check: mutation-asts FAIL: the bump-link-types mutation failed for another reason:" >&2
        head -n 20 "$tmp/mut-lt.err" >&2
        exit 1
      fi
      echo "oracle-check: mutation-asts PASS ($what caught: $nderived differing lines; fixture $fxwhat caught: $(grep -c '^[<>]' "$tmp/fx-diff.txt") differing lines; a statement dropped from $mutfn caught by the originals comparison; swap-params ($sigwhat) caught: $nsig differing lines; parameter names swapped in $swapfn's signature text caught against the pinned file; swap-results ($reswhat) caught: $nres differing lines; ${vwhat[0]} and ${vwhat[1]} caught against the pinned files; bump-link-types ($ltdesc) caught against the pinned files)"
      exit 0
      ;;
  esac
}

case "${1:-}" in
  asts|mutation-asts)
    [[ $# -eq 1 ]] || { echo "usage: tools/oracle-check.sh $1   (takes no GOROOT)" >&2; exit 2; }
    asts_main "$1"
    ;;
esac

if [[ $# -ne 2 ]]; then
  echo "usage: tools/oracle-check.sh (bodies|mutation-bodies) GOROOT" >&2
  echo "       tools/oracle-check.sh (asts|mutation-asts)" >&2
  exit 2
fi
MODE="$1"
GR="$2"
GO="$GR/bin/go"
export GOROOT="$GR" GOTOOLCHAIN=local

[[ -x "$GO" ]] || die "no go binary at $GO"
[[ "$(head -n 1 "$GR/VERSION" 2>/dev/null)" == "go1.24.7" ]] \
  || die "$GR is not go1.24.7 (VERSION says '$(head -n 1 "$GR/VERSION" 2>/dev/null)')"

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

# The file list: the purego tree, then the manifest's pinned files.
"$HERE/purego-files.sh" "$GR" > "$TMP/files.txt" || die "purego-files.sh failed"
python3 - "$ROOT" >> "$TMP/files.txt" <<'PY'
import os, sys
root = sys.argv[1]
sys.path.insert(0, os.path.join(root, "tools"))
import manifest
try:
    files = manifest.load_manifest(os.path.join(root, "tools", "manifest.toml"))
except manifest.ManifestError as e:
    sys.stderr.write("oracle-check: cannot load the manifest: %s\n" % e)
    sys.exit(4)
try:
    manifest.verify_pins(files, root)
except manifest.ManifestError as e:
    sys.stderr.write("oracle-check: pinned file disagrees with the manifest: %s\n" % e)
    sys.exit(3)
for pf in files:
    print(os.path.join(root, pf.path))
PY
rc=$?
if [[ $rc -eq 3 ]]; then exit 1; fi   # a pinned file differs: a disagreement
[[ $rc -eq 0 ]] || die "cannot read or load the manifest"
FILES=()
while IFS= read -r line; do FILES+=("$line"); done < "$TMP/files.txt"
[[ ${#FILES[@]} -gt 0 ]] || die "empty file list"

( cd "$HERE/go-oracle" && "$GO" build -o "$TMP/go-oracle" . ) || die "cannot build tools/go-oracle"
# go-oracle exits 1 when it refuses a file or construct (the same as a
# normalizer refusal) and 2 for a usage error; only the latter is "could not run".
"$TMP/go-oracle" bodies "${FILES[@]}" > "$TMP/oracle.txt" 2> "$TMP/oracle.err"
orc=$?
if [[ $orc -eq 1 ]]; then
  echo "oracle-check: go-oracle bodies refused:" >&2
  head -n 20 "$TMP/oracle.err" >&2
  exit 1
elif [[ $orc -ne 0 ]]; then
  cat "$TMP/oracle.err" >&2
  die "go-oracle failed to run (exit $orc)"
fi

# Run the normalizer side; prints the number of functions on success.
# Usage: compare  (reads NORMALIZE_GO_MUTATE from the environment)
compare() {
  python3 "$ROOT/tools/normalize-go.py" --bodies "${FILES[@]}" > "$TMP/norm.txt" 2> "$TMP/norm.err" \
    || { echo "oracle-check: normalize-go.py --bodies refused:" >&2; head -n 20 "$TMP/norm.err" >&2; return 1; }
  if ! diff "$TMP/oracle.txt" "$TMP/norm.txt" > "$TMP/diff.txt"; then
    echo "oracle-check: bodies FAIL: go-oracle (<) and normalize-go.py (>) disagree:" >&2
    head -n 20 "$TMP/diff.txt" >&2
    return 1
  fi
  wc -l < "$TMP/oracle.txt" | tr -d ' ' > "$TMP/count.txt"
  return 0
}

case "$MODE" in
  bodies)
    if compare; then
      echo "oracle-check: bodies PASS ($(cat "$TMP/count.txt") functions)"
      exit 0
    fi
    exit 1
    ;;
  mutation-bodies)
    compare || { echo "oracle-check: mutation-bodies: the unmutated run already fails" >&2; exit 1; }
    if NORMALIZE_GO_MUTATE=bodies-off-by-one compare 2> "$TMP/mut.err"; then
      echo "oracle-check: mutation-bodies FAIL: bodies-off-by-one went unnoticed" >&2
      exit 1
    fi
    # It must fail because the producers disagree, not because something broke.
    if ! grep -q 'bodies FAIL' "$TMP/mut.err"; then
      echo "oracle-check: mutation-bodies FAIL: the mutated run failed for another reason:" >&2
      head -n 20 "$TMP/mut.err" >&2
      exit 1
    fi
    echo "oracle-check: mutation-bodies PASS (bodies-off-by-one caught: $(grep -c '^[<>]' "$TMP/diff.txt") differing lines)"
    exit 0
    ;;
  *)
    die "unknown mode '$MODE' (want bodies, mutation-bodies, asts or mutation-asts)"
    ;;
esac
