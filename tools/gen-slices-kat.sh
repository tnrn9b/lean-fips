#!/usr/bin/env bash
# Regenerate the known-answer vectors of the functions on byte slices,
# Tests/SlicesKAT.lean: the link functions of the edwards25519 field
# (Equal, IsNegative, Absolute, SqrtRatio, Bytes) and of the four fiat curves
# (InvertEndianness, Element Equal, One, Set, Bytes), byteorder.LEPutUint64,
# subtle.ConstantTimeCompare, and Go's `copy` on overlapping operands.
#
# Requires a Go toolchain. Three generators are compiled INSIDE the real
# packages, crypto/internal/fips140/edwards25519/field,
# crypto/internal/fips140/nistec/fiat and crypto/internal/fips140/subtle, so
# the expected values come from the actual stdlib implementation rather than
# a copy of it. Each is dropped into GOROOT for the duration of the run and
# removed afterwards, as tools/gen-ed25519-kat.sh does. All three are built
# with the `purego` tag, so the generic files pinned in reference/go1.24.7/
# are the ones compiled, not the assembly.
#
# Usage:  tools/gen-slices-kat.sh           regenerate Tests/SlicesKAT.lean
#         tools/gen-slices-kat.sh --check   regenerate into a temporary file
#                                           and fail if it differs
set -eu
cd "$(dirname "$0")/.." || exit 1
ROOT="$(pwd)"

MODE=write
if [[ "${1:-}" == "--check" ]]; then MODE=check; fi

command -v go >/dev/null 2>&1 || { echo "gen-slices-kat: no go toolchain on PATH" >&2; exit 1; }

GOSRC="$(go env GOROOT)/src"
FIPS="$GOSRC/crypto/internal/fips140"
FIELD="$FIPS/edwards25519/field"
FIAT="$FIPS/nistec/fiat"
SUBTLE="$FIPS/subtle"
for d in "$FIELD" "$FIAT" "$SUBTLE"; do
  [[ -d "$d" ]] || { echo "gen-slices-kat: $d not found" >&2; exit 1; }
done

# ---------------------------------------------------------------------------
# VERSION GUARD. Refuse to generate vectors against any stdlib whose sources
# are not the pinned ones.
#
# Each pin is read from the file that records it, never repeated here: the
# headers of the generated Src modules for the field, fiat and byteorder
# files, and reference/go1.24.7/README.md for constant_time.go and the
# forwarding package crypto/internal/fips140deps/byteorder (recorded there
# as skipped, not copied). Where a reference copy exists it is checked
# against its pin first, so neither file can move a pin alone. The check is
# on the bytes of every source file the generators run, not on `go version`.
sha_of() { shasum -a 256 "$1" | cut -d' ' -f1; }

# The line after "reference/go1.24.7/<path>" in a Src module is "sha256 <hex>".
pin_of_module() {
  awk -v f="reference/go1.24.7/$2" '
    $1 == f { getline; if ($1 == "sha256") print $2; exit }' "$1"
}

# README: "file <gopath>", then "go …", then "sha256 <hex>".
pin_of_readme() {
  awk -v f="$1" '
    $1 == "file" && $2 == f { getline; getline; if ($1 == "sha256") print $2; exit }' \
    "$ROOT/reference/go1.24.7/README.md"
}

SHAS=""
BAD=0
# check <label> <pin> <reference copy or ""> <GOROOT file>
check() {
  local label="$1" pin="$2" ref="$3" have refsha
  [[ -n "$pin" ]] || { echo "gen-slices-kat: no sha256 pin for $label" >&2; exit 1; }
  if [[ -n "$ref" ]]; then
    refsha="$(sha_of "$ref")"
    [[ "$refsha" == "$pin" ]] || {
      echo "gen-slices-kat: ${ref#$ROOT/} has sha256 $refsha but the pin for $label is $pin" >&2
      exit 1
    }
  fi
  have="$(sha_of "$4")"
  if [[ "$have" == "$pin" ]]; then
    echo "gen-slices-kat:   $label  $have  OK"
  else
    echo "gen-slices-kat:   $label  found $have, pinned $pin  MISMATCH" >&2
    BAD=1
  fi
  SHAS="$SHAS      $label  $have"$'\n'
}

FIELD_MODULE="$ROOT/GoFips140Lean/Phase1/Edwards25519FieldSrc.lean"
FIAT_MODULE="$ROOT/GoFips140Lean/Phase1/NistecFiatSrc.lean"
BO_MODULE="$ROOT/GoFips140Lean/Phase1/ByteorderSrc.lean"
for f in fe.go fe_amd64_noasm.go fe_arm64_noasm.go fe_generic.go; do
  check "edwards25519/field/$f" "$(pin_of_module "$FIELD_MODULE" "edwards25519/field/$f")" \
    "$ROOT/reference/go1.24.7/edwards25519/field/$f" "$FIELD/$f"
done
for f in p224.go p224_fiat64.go p256.go p256_fiat64.go p384.go p384_fiat64.go p521.go p521_fiat64.go; do
  check "nistec/fiat/$f" "$(pin_of_module "$FIAT_MODULE" "nistec/fiat/$f")" \
    "$ROOT/reference/go1.24.7/nistec/fiat/$f" "$FIAT/$f"
done
check "subtle/constant_time.go" "$(pin_of_readme crypto/internal/fips140/subtle/constant_time.go)" \
  "$ROOT/reference/go1.24.7/constant_time.go" "$SUBTLE/constant_time.go"
check "internal/byteorder/byteorder.go" "$(pin_of_module "$BO_MODULE" internal/byteorder/byteorder.go)" \
  "$ROOT/reference/go1.24.7/internal/byteorder/byteorder.go" "$GOSRC/internal/byteorder/byteorder.go"
DEPS_PIN="$(awk '/fips140deps\/byteorder/ { on = 1 } on && match($0, /sha256 `[0-9a-f]+`/) {
  s = substr($0, RSTART + 8, RLENGTH - 9); print s; exit }' "$ROOT/reference/go1.24.7/README.md")"
check "fips140deps/byteorder/byteorder.go" "$DEPS_PIN" "" \
  "$GOSRC/crypto/internal/fips140deps/byteorder/byteorder.go"

if [[ "$BAD" != 0 ]]; then
  echo "gen-slices-kat: REFUSING to regenerate: the sources in $(go env GOROOT)" >&2
  echo "gen-slices-kat: ($(go env GOVERSION)) are not the pinned ones. Put a toolchain whose" >&2
  echo "gen-slices-kat: files match the pins (go1.24.7 is the version of record) first" >&2
  echo "gen-slices-kat: on PATH. Its GOROOT must be writable." >&2
  echo "gen-slices-kat: Do NOT re-baseline by editing a pin: the derived Lean definitions" >&2
  echo "gen-slices-kat: are built from reference/go1.24.7/." >&2
  exit 1
fi

FGEN="$FIELD/zz_slices_field_kat_gen_test.go"
AGEN="$FIAT/zz_slices_fiat_kat_gen_test.go"
SGEN="$SUBTLE/zz_slices_subtle_kat_gen_test.go"
TMP="$(mktemp -d)"
cleanup() { rm -f "$FGEN" "$AGEN" "$SGEN"; rm -rf "$TMP"; }
trap cleanup EXIT INT TERM

cp "$ROOT/tools/kat/zz_slices_field_kat_gen_test.go" "$FGEN"
cp "$ROOT/tools/kat/zz_slices_fiat_kat_gen_test.go" "$AGEN"
cp "$ROOT/tools/kat/zz_slices_subtle_kat_gen_test.go" "$SGEN"
( cd "$FIELD" && KAT_OUT="$TMP/field.lean" KAT_COUNTS="$TMP/field.counts" \
    go test -tags purego -count=1 -run 'TestGenSlicesFieldKAT' . > "$TMP/go.log" 2>&1 ) \
  || { cat "$TMP/go.log" >&2; exit 1; }
( cd "$FIAT" && KAT_OUT="$TMP/fiat.lean" KAT_COUNTS="$TMP/fiat.counts" \
    go test -tags purego -count=1 -run 'TestGenSlicesFiatKAT' . > "$TMP/go.log" 2>&1 ) \
  || { cat "$TMP/go.log" >&2; exit 1; }
( cd "$SUBTLE" && KAT_OUT="$TMP/subtle.lean" KAT_COUNTS="$TMP/subtle.counts" \
    go test -tags purego -count=1 -run 'TestGenSlicesSubtleKAT' . > "$TMP/go.log" 2>&1 ) \
  || { cat "$TMP/go.log" >&2; exit 1; }

fmt_counts() { awk '{ n = $NF; $NF = ""; sub(/ $/, ""); printf "      %-34s %d\n", $0, n }' "$1"; }
COUNTS="    edwards25519 field and byteorder:
$(fmt_counts "$TMP/field.counts")
    fiat:
$(fmt_counts "$TMP/fiat.counts")
    subtle and copy:
$(fmt_counts "$TMP/subtle.counts")"
SHAS="${SHAS%$'\n'}"
TOTAL="$(awk '{ s += $NF } END { print s }' "$TMP/field.counts" "$TMP/fiat.counts" "$TMP/subtle.counts")"

# The vectors the kernel checks again: the first vector of each of these, by
# the start of its proposition (non-canonical inputs where there are some). Each was measured cheap in the kernel (under
# about 3.5 s; P-256 `Equal` and `Bytes`, which run the fiat Montgomery
# reduction, are the dearest).
KERNEL_PREFIXES=(
  'lePutUint64 byteorderProg '
  'lePutUint64Panics byteorderProg '
  'ctCompare subtleLinkProg '
  'ctCompare subtleLinkProg [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]] '
  'runSlices drvProg 1 "drv.copyUp" '
  'runSlices drvProg 1 "drv.copyHalvesUp" '
  'fiatInvert p256LinkProg "p256InvertEndianness" [1, 2] '
  'fiatInvert p256LinkProg "p256InvertEndianness" [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] 0 32 '
  'runElement p256LinkProg "P256Element.One" p256Op2 '
  'runElement p256LinkProg "P256Element.Set" '
  'fiatBytes p256LinkProg "P256Element.Bytes" p256Op2 '
  'fiatEqual p256LinkProg "P256Element.Equal" p256Op9 p256Op1 '
  'fieldBytes edFieldLinkProg fOp3 '
  'fieldIsNegative edFieldLinkProg fOp2 '
  'fieldEqual edFieldLinkProg fOp8 fOp0 '
)
KERNEL=()
for p in "${KERNEL_PREFIXES[@]}"; do
  line="$(cat "$TMP/field.lean" "$TMP/fiat.lean" "$TMP/subtle.lean" | grep -F -m1 "#guard $p" || true)"
  [[ -n "$line" ]] || { echo "gen-slices-kat: no vector for the kernel check $p" >&2; exit 1; }
  KERNEL+=("${line#\#guard }")
done
NKERNEL="${#KERNEL[@]}"

if [[ "$MODE" == check ]]; then OUT="$TMP/SlicesKAT.lean"; else OUT="$ROOT/Tests/SlicesKAT.lean"; fi
{
cat <<EOF
/-
  AUTO-GENERATED by tools/gen-slices-kat.sh — do not edit by hand.

  Known-answer vectors for the functions that take or return byte slices,
  run through the evaluator from the functions translated from the pinned
  Go source, linked into programs (GoFips140Lean/Phase1/Edwards25519Prog.lean
  and NistecFiatProg.lean) and run by the harnesses of
  GoFips140Lean/Phase1/SliceHarness.lean:

  * edwards25519 field: \`Element.Equal\`, \`IsNegative\`, \`Absolute\`,
    \`SqrtRatio\` (both results) and \`Bytes\`, in \`edFieldLinkProg\`;
  * \`byteorder.LEPutUint64\`, on windows of byte arrays, and a slice too
    short for it, which panics;
  * for each of P-224, P-256, P-384 and P-521: \`Element.Equal\`, \`One\`,
    \`Set\` and \`Bytes\`, and \`<curve>InvertEndianness\` in place, in
    \`p224LinkProg\` … \`p521LinkProg\`;
  * \`subtle.ConstantTimeCompare\`, on equal, unequal, different-length and
    empty slices, one slice passed twice, and overlapping windows of one
    array;
  * Go's \`copy\` onto itself and onto overlapping halves, through small
    driver functions translated here from their Go text.

  Every expected value below was produced by CALLING the real package's code
  from generators compiled inside it (tools/kat/zz_slices_field_kat_gen_test.go,
  zz_slices_fiat_kat_gen_test.go and zz_slices_subtle_kat_gen_test.go), built
  with the \`purego\` tag. The \`copy\` drivers are Go functions in the third
  generator; it reads their text from its own source, so the functions run
  here are translated from the text Go ran.

  Provenance
    go version   $(go env GOVERSION)
    GOARCH       $(go env GOARCH)
    build tags   purego
    sources      sha256 of each file the generators run:
$SHAS
    seed         1 (math/rand, deterministic)

  Under \`purego\` the compiled files are the pinned generic ones on arm64 and
  amd64 alike, and the code is pure 64-bit Go, so these are the linux/amd64
  answers; every file above is byte-identical to its go1.24.7 pin.

  Regenerate with tools/gen-slices-kat.sh; \`tools/gen-slices-kat.sh --check\`
  regenerates into a temporary file and fails if it differs from this one.
  It refuses to run against a GOROOT whose files differ by sha256 from the
  pins.

  Vectors, $TOTAL in all, per function:
$COUNTS

  How each vector is checked
    Every vector is a \`#guard\`, evaluated by the compiled interpreter. $NKERNEL of
    them, measured cheap, are checked a second time by the kernel, in
    \`slices_kat_kernel\` (\`decide +kernel\`): one vector of each of
    \`LEPutUint64\` (and its panic), \`ConstantTimeCompare\` (and one slice
    passed twice), \`copyUp\`, \`copyHalvesUp\`, P-256 \`InvertEndianness\`
    (on 2 and on 32 bytes), P-256 \`One\`, \`Set\`, \`Bytes\` (of p - 1) and
    \`Equal\` (of the limbs p + 1 and 1), and field \`Bytes\` (of 2^255 - 1),
    \`IsNegative\` (of p - 1) and \`Equal\` (of the limbs of p and 0). The
    others are \`#guard\` only: the field's \`SqrtRatio\` (through
    \`Pow22523\`, about 250 squarings) above all, and the P-224, P-384 and
    P-521 vectors, as in Tests/FiatKAT.lean.

  A run that does not return normally gives \`none\`, so a vector whose
  expected value is \`some …\` fails when the run stops. \`ConstantTimeCompare\`
  checks that its arrays are left as they were, and \`Bytes\`, \`Equal\`,
  \`IsNegative\` and \`Absolute\` that their operands are (for \`Absolute\`,
  the argument). A panic counts only when the same call on a long enough
  slice returns normally (\`slicesPanic\`).
-/
import GoFips140Lean.Phase1.SliceHarness

open Go Go.Surface Go.Phase1.Slices Go.Phase1.NistecFiat Go.Phase1.Edwards25519

namespace Tests.SlicesKAT

EOF
cat "$TMP/field.lean" "$TMP/fiat.lean" "$TMP/subtle.lean"
# The theorem's own claim, run by the compiler first.
SEP="#guard [ "
for k in "${KERNEL[@]}"; do
  echo "${SEP}decide ($k)"
  SEP="        , "
done
echo "        ].all id"
echo
echo "set_option maxRecDepth 100000 in"
echo "/-- $NKERNEL of the vectors above, checked again by the kernel: \`decide +kernel\`"
echo "    reduces each run of the evaluator in the kernel itself. -/"
echo "theorem slices_kat_kernel :"
SEP="    [ "
for k in "${KERNEL[@]}"; do
  echo "${SEP}decide ($k)"
  SEP="    , "
done
echo "    ].all id = true := by"
echo "  decide +kernel"
echo
echo "end Tests.SlicesKAT"
} > "$OUT"

if [[ "$MODE" == check ]]; then
  if diff -u "$ROOT/Tests/SlicesKAT.lean" "$OUT" > "$TMP/diff"; then
    echo "gen-slices-kat: Tests/SlicesKAT.lean is up to date ($TOTAL vectors)"
  else
    cat "$TMP/diff" >&2
    echo "gen-slices-kat: Tests/SlicesKAT.lean differs from a fresh generation" >&2
    exit 1
  fi
else
  echo "gen-slices-kat: wrote Tests/SlicesKAT.lean, $TOTAL vectors ($(go env GOVERSION), GOROOT $(go env GOROOT))"
fi
