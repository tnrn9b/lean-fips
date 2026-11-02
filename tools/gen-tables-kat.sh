#!/usr/bin/env bash
# Regenerate the known-answer vectors of the edwards25519 lookup tables,
# Tests/TablesKAT.lean: the six functions of tables.go in scope (the four
# FromP3 methods, and SelectInto of the two NAF tables), run in the linked
# point program (GoFips140Lean/Phase1/Edwards25519Prog.lean) by the harnesses
# of GoFips140Lean/Phase1/PointHarness.lean. Written in the style of
# tools/gen-points-kat.sh, with the same version guard and tables.go added.
#
# Requires a Go toolchain. The generator, tools/kat/zz_tables_kat_gen_test.go,
# is compiled INSIDE the real package crypto/internal/fips140/edwards25519, so
# every operand is built and every expected value computed by the stdlib code
# rather than a copy of it. It is dropped into GOROOT for the duration of the
# run and removed afterwards, and built with the `purego` tag, so the generic
# field files pinned in reference/go1.24.7/ are the ones compiled.
#
# Usage:  tools/gen-tables-kat.sh           regenerate Tests/TablesKAT.lean
#         tools/gen-tables-kat.sh --check   regenerate into a temporary file
#                                           and fail if it differs
set -eu
cd "$(dirname "$0")/.." || exit 1
ROOT="$(pwd)"

MODE=write
if [[ "${1:-}" == "--check" ]]; then MODE=check; fi

command -v go >/dev/null 2>&1 || { echo "gen-tables-kat: no go toolchain on PATH" >&2; exit 1; }

GOSRC="$(go env GOROOT)/src"
FIPS="$GOSRC/crypto/internal/fips140"
ED="$FIPS/edwards25519"
FIELD="$ED/field"
for d in "$ED" "$FIELD"; do
  [[ -d "$d" ]] || { echo "gen-tables-kat: $d not found" >&2; exit 1; }
done

# ---------------------------------------------------------------------------
# VERSION GUARD. Refuse to generate against any stdlib whose sources are not
# the pinned ones. The pins are read from the files that record them (the
# headers of the generated Src modules, and reference/go1.24.7/README.md for
# constant_time.go and the forwarding package fips140deps/byteorder), never
# repeated here; where a reference copy exists it is checked against its pin
# first. The check is on the bytes of the files the generator runs:
# tables.go (the targets), edwards25519.go (the point functions they call,
# and the package variables' SetBytes) and the field, with byteorder and
# subtle, which SetBytes calls.
sha_of() { shasum -a 256 "$1" | cut -d' ' -f1; }

pin_of_module() {
  awk -v f="reference/go1.24.7/$2" '
    $1 == f { getline; if ($1 == "sha256") print $2; exit }' "$1"
}

pin_of_readme() {
  awk -v f="$1" '
    $1 == "file" && $2 == f { getline; getline; if ($1 == "sha256") print $2; exit }' \
    "$ROOT/reference/go1.24.7/README.md"
}

SHAS=""
BAD=0
check() {
  local label="$1" pin="$2" ref="$3" have refsha
  [[ -n "$pin" ]] || { echo "gen-tables-kat: no sha256 pin for $label" >&2; exit 1; }
  if [[ -n "$ref" ]]; then
    refsha="$(sha_of "$ref")"
    [[ "$refsha" == "$pin" ]] || {
      echo "gen-tables-kat: ${ref#$ROOT/} has sha256 $refsha but the pin for $label is $pin" >&2
      exit 1
    }
  fi
  have="$(sha_of "$4")"
  if [[ "$have" == "$pin" ]]; then
    echo "gen-tables-kat:   $label  $have  OK"
  else
    echo "gen-tables-kat:   $label  found $have, pinned $pin  MISMATCH" >&2
    BAD=1
  fi
  SHAS="$SHAS      $label  $have"$'\n'
}

ED_MODULE="$ROOT/GoFips140Lean/Phase1/Edwards25519Src.lean"
FIELD_MODULE="$ROOT/GoFips140Lean/Phase1/Edwards25519FieldSrc.lean"
BO_MODULE="$ROOT/GoFips140Lean/Phase1/ByteorderSrc.lean"
check "edwards25519/edwards25519.go" "$(pin_of_module "$ED_MODULE" edwards25519/edwards25519.go)" \
  "$ROOT/reference/go1.24.7/edwards25519/edwards25519.go" "$ED/edwards25519.go"
check "edwards25519/tables.go" "$(pin_of_module "$ED_MODULE" edwards25519/tables.go)" \
  "$ROOT/reference/go1.24.7/edwards25519/tables.go" "$ED/tables.go"
for f in fe.go fe_amd64_noasm.go fe_arm64_noasm.go fe_generic.go; do
  check "edwards25519/field/$f" "$(pin_of_module "$FIELD_MODULE" "edwards25519/field/$f")" \
    "$ROOT/reference/go1.24.7/edwards25519/field/$f" "$FIELD/$f"
done
check "subtle/constant_time.go" "$(pin_of_readme crypto/internal/fips140/subtle/constant_time.go)" \
  "$ROOT/reference/go1.24.7/constant_time.go" "$FIPS/subtle/constant_time.go"
check "internal/byteorder/byteorder.go" "$(pin_of_module "$BO_MODULE" internal/byteorder/byteorder.go)" \
  "$ROOT/reference/go1.24.7/internal/byteorder/byteorder.go" "$GOSRC/internal/byteorder/byteorder.go"
DEPS_PIN="$(awk '/fips140deps\/byteorder/ { on = 1 } on && match($0, /sha256 `[0-9a-f]+`/) {
  s = substr($0, RSTART + 8, RLENGTH - 9); print s; exit }' "$ROOT/reference/go1.24.7/README.md")"
check "fips140deps/byteorder/byteorder.go" "$DEPS_PIN" "" \
  "$GOSRC/crypto/internal/fips140deps/byteorder/byteorder.go"

if [[ "$BAD" != 0 ]]; then
  echo "gen-tables-kat: REFUSING to regenerate: the sources in $(go env GOROOT)" >&2
  echo "gen-tables-kat: ($(go env GOVERSION)) are not the pinned ones. Put a toolchain whose" >&2
  echo "gen-tables-kat: files match the pins (go1.24.7 is the version of record) first" >&2
  echo "gen-tables-kat: on PATH. Its GOROOT must be writable." >&2
  echo "gen-tables-kat: Do NOT re-baseline by editing a pin." >&2
  exit 1
fi

GEN="$ED/zz_tables_kat_gen_test.go"
TMP="$(mktemp -d)"
cleanup() { rm -f "$GEN"; rm -rf "$TMP"; }
trap cleanup EXIT INT TERM

cp "$ROOT/tools/kat/zz_tables_kat_gen_test.go" "$GEN"
( cd "$ED" && KAT_OUT="$TMP/tables.lean" KAT_IDS="$TMP/tables.ids" KAT_COUNTS="$TMP/tables.counts" \
    go test -tags purego -count=1 -run 'TestGenTablesKAT' . > "$TMP/go.log" 2>&1 ) \
  || { cat "$TMP/go.log" >&2; exit 1; }
[[ -s "$TMP/tables.lean" ]] || { cat "$TMP/go.log" >&2; echo "gen-tables-kat: no output" >&2; exit 1; }
SHAS="${SHAS%$'\n'}"

COUNTS="$(awk '{ printf "      %-28s %d\n", $1, $2 }' "$TMP/tables.counts")"
TOTAL="$(awk '{ s += $2 } END { print s }' "$TMP/tables.counts")"
NFN="$(wc -l < "$TMP/tables.counts" | tr -d ' ')"

# The vectors the kernel checks again, by id (function/number); see NOTES.md
# for the time and memory of tables_kat_kernel. None may run Element.Invert,
# as one Invert in the kernel goes past 16 GB. That is checked, not assumed:
# the generated file has a #guard that every one of them holds on the program
# with Element.Invert taken out (`withoutInvert`, PointHarness.lean), where a
# run that reaches it stops. affineLookupTable.FromP3 and
# nafLookupTable8.FromP3, which convert each element to affine form and so
# invert, are also refused here by id, so the list fails early.
# projLookupTable.FromP3 and nafLookupTable5.FromP3 run no Invert but are
# left out too: one vector of either (eight additions) takes 39-45 s and
# 11.5-13.1 GB in the kernel, over the 30 s and 8 GB a kernel check here may
# take.
KERNEL_IDS=(
  'nafLookupTable5.SelectInto/2'
  'nafLookupTable5.SelectInto/8'
  'nafLookupTable5.SelectInto/9'
  'nafLookupTable5.SelectInto/12'
  'nafLookupTable5.SelectInto/14'
  'nafLookupTable8.SelectInto/1'
  'nafLookupTable8.SelectInto/64'
  'nafLookupTable8.SelectInto/65'
  'nafLookupTable8.SelectInto/68'
  'nafLookupTable8.SelectInto/70'
)
KERNEL=()
for id in "${KERNEL_IDS[@]}"; do
  line="$(awk -F '\t' -v id="$id" '$1 == id { print $2; exit }' "$TMP/tables.ids")"
  [[ -n "$line" ]] || { echo "gen-tables-kat: no vector $id for the kernel check" >&2; exit 1; }
  case "$id" in
    affineLookupTable.FromP3/*|nafLookupTable8.FromP3/*)
      echo "gen-tables-kat: $id runs Invert; not in the kernel subset" >&2; exit 1 ;;
    projLookupTable.FromP3/*|nafLookupTable5.FromP3/*)
      echo "gen-tables-kat: $id is over the kernel budget; not in the kernel subset" >&2; exit 1 ;;
  esac
  KERNEL+=("$line")
done
NKERNEL="${#KERNEL[@]}"
KLIST="$(printf '%s\n' "${KERNEL_IDS[@]}" | awk '{ printf "%s%s", (NR > 1 ? ", " : ""), $0 } END { print "." }' \
  | fold -s -w 66 | sed 's/^/    /; s/ *$//')"

if [[ "$MODE" == check ]]; then OUT="$TMP/TablesKAT.lean"; else OUT="$ROOT/Tests/TablesKAT.lean"; fi
{
cat <<EOF
/-
  AUTO-GENERATED by tools/gen-tables-kat.sh — do not edit by hand.

  Known-answer vectors for the edwards25519 lookup tables: the six
  functions of tables.go in scope (\`FromP3\` of the four tables, and
  \`SelectInto\` of \`nafLookupTable5\` and \`nafLookupTable8\`), translated
  whole from the pinned Go source and run in the linked point program
  \`edPointProg\` (GoFips140Lean/Phase1/Edwards25519Prog.lean) by the
  harnesses of GoFips140Lean/Phase1/PointHarness.lean.

  Every operand below was built, and every expected value produced, by
  CALLING the real package's code from a generator compiled inside it
  (tools/kat/zz_tables_kat_gen_test.go), built with the \`purego\` tag.

  Provenance
    go version   $(go env GOVERSION)
    GOARCH       $(go env GOARCH)
    build tags   purego
    sources      sha256 of each file the generator runs:
$SHAS

  Under \`purego\` the compiled field files are the pinned generic ones on
  arm64 and amd64 alike, and the code is pure 64-bit Go, so these are the
  linux/amd64 answers; every file above is byte-identical to its go1.24.7
  pin.

  Regenerate with tools/gen-tables-kat.sh; \`tools/gen-tables-kat.sh --check\`
  regenerates into a temporary file and fails if it differs from this one.
  It refuses to run against a GOROOT whose files differ by sha256 from the
  pins.

  Inputs: each table's \`FromP3\` of the identity and of the generator on a
  zero receiver, and of 3·generator on a receiver holding the generator's
  table, so every element is rewritten; every element of the result is
  compared. \`SelectInto\` on the generator's table into a zero
  destination, for every odd x the table serves (1 to 15 for
  \`nafLookupTable5\`, 1 to 127 for \`nafLookupTable8\`), for x = -1 (element
  0, as -1/2 is 0 in Go: what catches \`x>>1\` or division rounding down),
  for x = 0 and the even x below the largest, and for x whose index x/2 is
  out of range, where Go panics: x = -3, -2 and -128 for both, and 16, 17
  and 127 for \`nafLookupTable5\`. The x one past \`nafLookupTable8\`'s last
  odd value, 128, is not an \`int8\`.

  Vectors, $TOTAL in all, over $NFN functions:
$COUNTS

  How each vector is checked
    Every vector is a \`#guard\`, evaluated by the compiled interpreter. Each
    names its operands, the operand each pointer argument points to, the
    \`int8\` argument, and the value of EVERY operand after the call, as Go
    left it: the table \`FromP3\` wrote and \`q\` unchanged, or the element
    \`SelectInto\` copied into \`dest\` and the table unchanged. The harness
    also requires that the call returns nothing and that the package
    variables are left as they were. An index out of range is a Go run-time
    panic, which the evaluator gives as \`.typeError\`; it counts only when
    the run does not stop for lack of fuel and a control call, the same
    call with x = 1, returns normally.

    $NKERNEL of them are checked a second time by the kernel, in
    \`tables_kat_kernel\` (\`decide +kernel\`):
$KLIST
    None of them runs \`Element.Invert\`, as one \`Invert\` in the kernel
    takes more than 16 GB: a \`#guard\` before the theorem checks that each
    holds on the program with \`Element.Invert\` taken out (\`withoutInvert\`),
    where a run that reaches it stops. \`affineLookupTable.FromP3\` and
    \`nafLookupTable8.FromP3\`, which invert, are \`#guard\` only, and so are
    \`projLookupTable.FromP3\` and \`nafLookupTable5.FromP3\`, which do not
    but take 39-45 s and 11.5-13.1 GB in the kernel for one vector, over
    the 30 s and 8 GB a kernel check here may take (NOTES.md). The tables
    \`SelectInto\` reads are literals here, so its vectors are not affected.
-/
import GoFips140Lean.Phase1.PointHarness

open Go Go.Phase1.Edwards25519 Go.Phase1.Points

namespace Tests.TablesKAT

/-! ## The operands -/

EOF
cat "$TMP/tables.lean"
echo
echo "-- None of the vectors \`tables_kat_kernel\` checks runs \`Element.Invert\`: each"
echo "-- holds on the program with it taken out, where a run that reaches it stops."
SEP="#guard [ "
for k in "${KERNEL[@]}"; do
  echo "${SEP}decide (${k//edPointProg/(withoutInvert edPointProg)})"
  SEP="        , "
done
echo "        ].all id"
echo
echo "set_option maxRecDepth 100000 in"
echo "/-- $NKERNEL of the vectors above, checked again by the kernel: \`decide +kernel\`"
echo "    reduces each run of the evaluator in the kernel itself. -/"
echo "theorem tables_kat_kernel :"
SEP="    [ "
for k in "${KERNEL[@]}"; do
  echo "${SEP}decide ($k)"
  SEP="    , "
done
echo "    ].all id = true := by"
echo "  decide +kernel"
echo
echo "end Tests.TablesKAT"
} > "$OUT"

if [[ "$MODE" == check ]]; then
  if diff -u "$ROOT/Tests/TablesKAT.lean" "$OUT" > "$TMP/diff"; then
    echo "gen-tables-kat: Tests/TablesKAT.lean is up to date ($TOTAL vectors)"
  else
    cat "$TMP/diff" >&2
    echo "gen-tables-kat: Tests/TablesKAT.lean differs from a fresh generation" >&2
    exit 1
  fi
else
  echo "gen-tables-kat: wrote Tests/TablesKAT.lean, $TOTAL vectors ($(go env GOVERSION), GOROOT $(go env GOROOT))"
fi
