#!/usr/bin/env bash
# Regenerate the known-answer vectors of the edwards25519 point functions,
# Tests/PointsKAT.lean: the 25 point functions of edwards25519.go in scope and
# their helper checkInitialized, run in the linked point program
# (GoFips140Lean/Phase1/Edwards25519Prog.lean) by the harnesses of
# GoFips140Lean/Phase1/PointHarness.lean.
#
# Requires a Go toolchain. The generator, tools/kat/zz_points_kat_gen_test.go,
# is compiled INSIDE the real package crypto/internal/fips140/edwards25519, so
# every operand is built and every expected value computed by the stdlib code
# rather than a copy of it. It is dropped into GOROOT for the duration of the
# run and removed afterwards, as tools/gen-points-vars.sh does, and built with
# the `purego` tag, so the generic field files pinned in reference/go1.24.7/
# are the ones compiled.
#
# Usage:  tools/gen-points-kat.sh           regenerate Tests/PointsKAT.lean
#         tools/gen-points-kat.sh --check   regenerate into a temporary file
#                                           and fail if it differs
set -eu
cd "$(dirname "$0")/.." || exit 1
ROOT="$(pwd)"

MODE=write
if [[ "${1:-}" == "--check" ]]; then MODE=check; fi

command -v go >/dev/null 2>&1 || { echo "gen-points-kat: no go toolchain on PATH" >&2; exit 1; }

GOSRC="$(go env GOROOT)/src"
FIPS="$GOSRC/crypto/internal/fips140"
ED="$FIPS/edwards25519"
FIELD="$ED/field"
for d in "$ED" "$FIELD"; do
  [[ -d "$d" ]] || { echo "gen-points-kat: $d not found" >&2; exit 1; }
done

# ---------------------------------------------------------------------------
# VERSION GUARD. Refuse to generate against any stdlib whose sources are not
# the pinned ones. The pins are read from the files that record them (the
# headers of the generated Src modules, and reference/go1.24.7/README.md for
# constant_time.go and the forwarding package fips140deps/byteorder), never
# repeated here; where a reference copy exists it is checked against its pin
# first. The check is on the bytes of the files the generator runs:
# edwards25519.go (the point functions, and the package variables' SetBytes)
# and the field, with byteorder and subtle, which SetBytes calls.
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
  [[ -n "$pin" ]] || { echo "gen-points-kat: no sha256 pin for $label" >&2; exit 1; }
  if [[ -n "$ref" ]]; then
    refsha="$(sha_of "$ref")"
    [[ "$refsha" == "$pin" ]] || {
      echo "gen-points-kat: ${ref#$ROOT/} has sha256 $refsha but the pin for $label is $pin" >&2
      exit 1
    }
  fi
  have="$(sha_of "$4")"
  if [[ "$have" == "$pin" ]]; then
    echo "gen-points-kat:   $label  $have  OK"
  else
    echo "gen-points-kat:   $label  found $have, pinned $pin  MISMATCH" >&2
    BAD=1
  fi
  SHAS="$SHAS      $label  $have"$'\n'
}

ED_MODULE="$ROOT/GoFips140Lean/Phase1/Edwards25519Src.lean"
FIELD_MODULE="$ROOT/GoFips140Lean/Phase1/Edwards25519FieldSrc.lean"
BO_MODULE="$ROOT/GoFips140Lean/Phase1/ByteorderSrc.lean"
check "edwards25519/edwards25519.go" "$(pin_of_module "$ED_MODULE" edwards25519/edwards25519.go)" \
  "$ROOT/reference/go1.24.7/edwards25519/edwards25519.go" "$ED/edwards25519.go"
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
  echo "gen-points-kat: REFUSING to regenerate: the sources in $(go env GOROOT)" >&2
  echo "gen-points-kat: ($(go env GOVERSION)) are not the pinned ones. Put a toolchain whose" >&2
  echo "gen-points-kat: files match the pins (go1.24.7 is the version of record) first" >&2
  echo "gen-points-kat: on PATH. Its GOROOT must be writable." >&2
  echo "gen-points-kat: Do NOT re-baseline by editing a pin." >&2
  exit 1
fi

GEN="$ED/zz_points_kat_gen_test.go"
TMP="$(mktemp -d)"
cleanup() { rm -f "$GEN"; rm -rf "$TMP"; }
trap cleanup EXIT INT TERM

cp "$ROOT/tools/kat/zz_points_kat_gen_test.go" "$GEN"
( cd "$ED" && KAT_OUT="$TMP/points.lean" KAT_IDS="$TMP/points.ids" KAT_COUNTS="$TMP/points.counts" \
    go test -tags purego -count=1 -run 'TestGenPointsKAT' . > "$TMP/go.log" 2>&1 ) \
  || { cat "$TMP/go.log" >&2; exit 1; }
[[ -s "$TMP/points.lean" ]] || { cat "$TMP/go.log" >&2; echo "gen-points-kat: no output" >&2; exit 1; }
SHAS="${SHAS%$'\n'}"

COUNTS="$(awk '{ printf "      %-24s %d\n", $1, $2 }' "$TMP/points.counts")"
TOTAL="$(awk '{ s += $2 } END { print s }' "$TMP/points.counts")"
NFN="$(wc -l < "$TMP/points.counts" | tr -d ' ')"

# The vectors the kernel checks again, by id (function/number); see NOTES.md
# for the time and memory of points_kat_kernel. None may run Element.Invert,
# as one Invert in the kernel goes past 16 GB. That is checked, not assumed:
# the generated file has a #guard that every one of them holds on the program
# with Element.Invert taken out (`withoutInvert`, PointHarness.lean), where a
# run that reaches it stops. affineCached.FromP3, which inverts Z, is also
# refused here by id, so the list fails early.
KERNEL_IDS=(
  'NewIdentityPoint/1'
  'NewGeneratorPoint/1'
  'projP2.Zero/2'
  'projCached.Zero/2'
  'affineCached.Zero/2'
  'Point.Set/2'
  'Point.Set/5'
  'projP2.FromP3/2'
  'projCached.FromP3/2'
  'Point.fromP2/2'
  'Point.Add/3'
  'projP1xP1.AddAffine/1'
  'projP1xP1.Double/1'
  'Point.Negate/5'
  'Point.Negate/6'
  'Point.Equal/2'
  'projCached.Select/1'
  'projCached.Select/4'
  'affineCached.Select/2'
  'affineCached.Select/5'
  'projCached.CondNeg/2'
  'affineCached.CondNeg/2'
  'checkInitialized/2'
  'checkInitialized/8'
)
KERNEL=()
for id in "${KERNEL_IDS[@]}"; do
  line="$(awk -F '\t' -v id="$id" '$1 == id { print $2; exit }' "$TMP/points.ids")"
  [[ -n "$line" ]] || { echo "gen-points-kat: no vector $id for the kernel check" >&2; exit 1; }
  case "$id" in
    affineCached.FromP3/*) echo "gen-points-kat: $id runs Invert; not in the kernel subset" >&2; exit 1 ;;
  esac
  KERNEL+=("$line")
done
NKERNEL="${#KERNEL[@]}"
KLIST="$(printf '%s\n' "${KERNEL_IDS[@]}" | awk '{ printf "%s%s", (NR > 1 ? ", " : ""), $0 } END { print "." }' \
  | fold -s -w 66 | sed 's/^/    /; s/ *$//')"

if [[ "$MODE" == check ]]; then OUT="$TMP/PointsKAT.lean"; else OUT="$ROOT/Tests/PointsKAT.lean"; fi
{
cat <<EOF
/-
  AUTO-GENERATED by tools/gen-points-kat.sh — do not edit by hand.

  Known-answer vectors for the edwards25519 point functions: the 25 point
  functions of edwards25519.go in scope and their helper
  \`checkInitialized\`, translated whole from the pinned Go source and run in
  the linked point program \`edPointProg\`
  (GoFips140Lean/Phase1/Edwards25519Prog.lean) by the harnesses of
  GoFips140Lean/Phase1/PointHarness.lean.

  Every operand below was built, and every expected value produced, by
  CALLING the real package's code from a generator compiled inside it
  (tools/kat/zz_points_kat_gen_test.go), built with the \`purego\` tag.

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

  Regenerate with tools/gen-points-kat.sh; \`tools/gen-points-kat.sh --check\`
  regenerates into a temporary file and fails if it differs from this one.
  It refuses to run against a GOROOT whose files differ by sha256 from the
  pins.

  Inputs: the identity (as the package variable holds it, and with zero
  limbs in x and t), the generator and its multiples 2 to 8 (each the sum
  Go's \`Add\` leaves), negations, a point scaled by a nonzero Z in every
  coordinate, a point added to itself and to its negation, every receiver
  aliased with a same-typed operand (\`v.Add(v, v)\`, \`v.Add(v, q)\`,
  \`v.Add(p, v)\`, \`v.Subtract(v, v)\`, \`v.Negate(v)\`, \`v.Set(v)\`,
  \`v.Equal(v)\`, \`Select\` with \`v\` as either operand or both), \`Select\`
  and \`CondNeg\` with conditions 0 and 1, \`Equal\` on the same point in
  different representations, and uninitialized points (the zero value, and
  x and y zero with z and t set) passed to \`Add\`, \`Subtract\`, \`Negate\`,
  \`Equal\` and \`checkInitialized\`, where Go panics.

  Vectors, $TOTAL in all, over $NFN functions:
$COUNTS

  How each vector is checked
    Every vector is a \`#guard\`, evaluated by the compiled interpreter. Each
    names its operands, the operand each pointer argument points to, and
    the value of EVERY operand after the call, as Go left it: the receiver's
    new value, and each other operand unchanged (or changed, where it is the
    receiver too). The harness also requires that the call returns the
    receiver pointer, and that the package variables are left as they were.
    A panic counts only when the run stops with Go's own panic (the message
    \`panic\` was given), not for lack of fuel, and a control call, the same
    call with every uninitialized operand replaced by an initialized one,
    returns normally.

    $NKERNEL of them are checked a second time by the kernel, in
    \`points_kat_kernel\` (\`decide +kernel\`):
$KLIST
    None of them runs \`Element.Invert\`, as one \`Invert\` in the kernel
    takes more than 16 GB: a \`#guard\` before the theorem checks that each
    holds on the program with \`Element.Invert\` taken out (\`withoutInvert\`),
    where a run that reaches it stops. \`affineCached.FromP3\` (which inverts
    Z) is \`#guard\` only. The operands built with it (\`aG1\` and the like) are
    literals here, so the other vectors that use them are not affected.
-/
import GoFips140Lean.Phase1.PointHarness

open Go Go.Phase1.Edwards25519 Go.Phase1.Points

namespace Tests.PointsKAT

/-! ## The operands -/

EOF
cat "$TMP/points.lean"
echo
echo "-- None of the vectors \`points_kat_kernel\` checks runs \`Element.Invert\`: each"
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
echo "theorem points_kat_kernel :"
SEP="    [ "
for k in "${KERNEL[@]}"; do
  echo "${SEP}decide ($k)"
  SEP="    , "
done
echo "    ].all id = true := by"
echo "  decide +kernel"
echo
echo "end Tests.PointsKAT"
} > "$OUT"

if [[ "$MODE" == check ]]; then
  if diff -u "$ROOT/Tests/PointsKAT.lean" "$OUT" > "$TMP/diff"; then
    echo "gen-points-kat: Tests/PointsKAT.lean is up to date ($TOTAL vectors)"
  else
    cat "$TMP/diff" >&2
    echo "gen-points-kat: Tests/PointsKAT.lean differs from a fresh generation" >&2
    exit 1
  fi
else
  echo "gen-points-kat: wrote Tests/PointsKAT.lean, $TOTAL vectors ($(go env GOVERSION), GOROOT $(go env GOROOT))"
fi
