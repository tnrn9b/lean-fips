#!/usr/bin/env bash
# Regenerate the edwards25519 field and scalar known-answer vectors,
# Tests/Ed25519KAT.lean.
#
# Requires a Go toolchain. Two generators are compiled INSIDE the real
# packages, crypto/internal/fips140/edwards25519/field and
# crypto/internal/fips140/edwards25519, so the expected values come from the
# actual stdlib implementation rather than a copy of it. Each is dropped into
# GOROOT for the duration of the run and removed afterwards, as
# tools/gen-fiat-kat.sh does for nistec/fiat.
#
# The field generator is built with the `purego` tag. Without it, an arm64 or
# amd64 build compiles the assembly versions of carryPropagate (arm64) and
# feMul and feSquare (amd64) instead of fe_arm64_noasm.go and
# fe_amd64_noasm.go, the files the Lean definitions are derived from.
#
# Usage:  tools/gen-ed25519-kat.sh           regenerate Tests/Ed25519KAT.lean
#         tools/gen-ed25519-kat.sh --check   regenerate into a temporary file
#                                            and fail if it differs
set -eu
cd "$(dirname "$0")/.." || exit 1
ROOT="$(pwd)"

MODE=write
if [[ "${1:-}" == "--check" ]]; then MODE=check; fi

command -v go >/dev/null 2>&1 || { echo "gen-ed25519-kat: no go toolchain on PATH" >&2; exit 1; }

ED="$(go env GOROOT)/src/crypto/internal/fips140/edwards25519"
FIELD="$ED/field"
[[ -d "$FIELD" ]] || { echo "gen-ed25519-kat: $FIELD not found" >&2; exit 1; }

# ---------------------------------------------------------------------------
# VERSION GUARD. Refuse to generate vectors against any stdlib whose sources
# are not the pinned ones.
#
# The pins are the sha256s that tools/normalize-go.py records in the headers
# of GoFips140Lean/Phase1/Edwards25519FieldSrc.lean and Edwards25519Src.lean,
# the modules the Lean definitions are derived from. They are read from there
# rather than repeated here, and each is first checked against the reference
# copy in reference/go1.24.7/, so neither file can move a pin alone. The check
# is on the bytes of the six source files, not on `go version`.
FIELD_MODULE="$ROOT/GoFips140Lean/Phase1/Edwards25519FieldSrc.lean"
SCALAR_MODULE="$ROOT/GoFips140Lean/Phase1/Edwards25519Src.lean"

sha_of() { shasum -a 256 "$1" | cut -d' ' -f1; }

pin_of() {
  # The line after "reference/go1.24.7/edwards25519/<file>" is "sha256 <hex>".
  awk -v f="reference/go1.24.7/edwards25519/$2" '
    $1 == f { getline; if ($1 == "sha256") print $2; exit }' "$1"
}

SHAS=""
BAD=0
check() {
  local module="$1" f="$2" pin ref have
  pin="$(pin_of "$module" "$f")"
  [[ -n "$pin" ]] || { echo "gen-ed25519-kat: no sha256 pin for $f in $module" >&2; exit 1; }
  ref="$(sha_of "$ROOT/reference/go1.24.7/edwards25519/$f")"
  [[ "$ref" == "$pin" ]] || {
    echo "gen-ed25519-kat: reference/go1.24.7/edwards25519/$f has sha256 $ref but $module pins $pin" >&2
    exit 1
  }
  have="$(sha_of "$ED/$f")"
  if [[ "$have" == "$pin" ]]; then
    echo "gen-ed25519-kat:   $f  $have  OK"
  else
    echo "gen-ed25519-kat:   $f  found $have, pinned $pin  MISMATCH" >&2
    BAD=1
  fi
  SHAS="$SHAS      $f  $have"$'\n'
}
for f in field/fe.go field/fe_amd64_noasm.go field/fe_arm64_noasm.go field/fe_generic.go; do
  check "$FIELD_MODULE" "$f"
done
for f in scalar.go scalar_fiat.go; do
  check "$SCALAR_MODULE" "$f"
done

if [[ "$BAD" != 0 ]]; then
  echo "gen-ed25519-kat: REFUSING to regenerate: the edwards25519 sources in $(go env GOROOT)" >&2
  echo "gen-ed25519-kat: ($(go env GOVERSION)) are not the pinned ones. Put a toolchain whose" >&2
  echo "gen-ed25519-kat: files match the pins (go1.24.7 is the version of record) first" >&2
  echo "gen-ed25519-kat: on PATH. Its GOROOT must be writable." >&2
  echo "gen-ed25519-kat: Do NOT re-baseline by editing a pin: the derived Lean definitions" >&2
  echo "gen-ed25519-kat: are built from reference/go1.24.7/." >&2
  exit 1
fi

FGEN="$FIELD/zz_ed25519_field_kat_gen_test.go"
SGEN="$ED/zz_ed25519_scalar_kat_gen_test.go"
TMP="$(mktemp -d)"
cleanup() { rm -f "$FGEN" "$SGEN"; rm -rf "$TMP"; }
trap cleanup EXIT INT TERM

cp "$ROOT/tools/kat/zz_ed25519_field_kat_gen_test.go" "$FGEN"
cp "$ROOT/tools/kat/zz_ed25519_scalar_kat_gen_test.go" "$SGEN"
( cd "$FIELD" && KAT_OUT="$TMP/field.lean" KAT_COUNTS="$TMP/field.counts" \
    go test -tags purego -run 'TestGenEd25519FieldKAT' -v )
( cd "$ED" && KAT_OUT="$TMP/scalar.lean" KAT_COUNTS="$TMP/scalar.counts" \
    go test -tags purego -run 'TestGenEd25519ScalarKAT' -v )

# The vector counts per function, for the header. Aliased vectors count
# under their method.
fmt_counts() { awk '{ n = $NF; $NF = ""; sub(/ $/, ""); printf "      %-28s %d\n", $0, n }' "$1"; }
COUNTS="    field (edFieldProg):
$(fmt_counts "$TMP/field.counts")
    scalar (edScalarProg):
$(fmt_counts "$TMP/scalar.counts")"
SHAS="${SHAS%$'\n'}"
TOTAL="$(awk '{ s += $NF } END { print s }' "$TMP/field.counts" "$TMP/scalar.counts")"

# The vectors the kernel checks again: the first vector of each of these, by
# the start of its proposition. Each was measured cheap in the kernel (under
# about 3 s; the field Multiply and scalar Multiply are the dearest).
KERNEL_PREFIXES=(
  'runField "Element.Select" '
  'runField "Element.Add" '
  'runField "Element.Negate" '
  'runField "Element.Multiply" '
  'runNegateTwice '
  'runScalar "Scalar.Add" '
  'runScalar "Scalar.Multiply" '
  'runScalarEqual '
  'runNewScalar'
)
KERNEL=()
for p in "${KERNEL_PREFIXES[@]}"; do
  line="$(cat "$TMP/field.lean" "$TMP/scalar.lean" | grep -F -m1 "#guard $p" || true)"
  [[ -n "$line" ]] || { echo "gen-ed25519-kat: no vector for the kernel check $p" >&2; exit 1; }
  KERNEL+=("${line#\#guard }")
done

TARGET="$ROOT/Tests/Ed25519KAT.lean"
OUT="$TARGET"
if [[ "$MODE" == check ]]; then OUT="$TMP/Ed25519KAT.lean"; fi
{
cat <<EOF
/-
  AUTO-GENERATED by tools/gen-ed25519-kat.sh — do not edit by hand.

  Known-answer vectors for crypto/internal/fips140/edwards25519/field and the
  Scalar of crypto/internal/fips140/edwards25519, run through the evaluator
  from the translated Go functions in
  GoFips140Lean/Phase1/Edwards25519Prog.lean (\`edFieldProg\` with its package
  variables, and \`edScalarProg\`).

  Every expected value below was produced by CALLING the real package's code
  from generators compiled inside it
  (tools/kat/zz_ed25519_field_kat_gen_test.go and
  tools/kat/zz_ed25519_scalar_kat_gen_test.go): the methods, and the
  unexported functions directly. Both packages are built with the \`purego\`
  tag, so in the field package the generic files pinned in
  reference/go1.24.7/ are the ones that run, not the assembly. A field
  operand is given by its five limbs, set directly; a scalar operand by the
  Montgomery limbs Go holds in its \`s\` field after SetCanonicalBytes (or
  set directly, for the operand with the top limb set).

  Provenance
    go version   $(go env GOVERSION)
    GOARCH       $(go env GOARCH)
    build tags   purego
    sources      crypto/internal/fips140/edwards25519, sha256 of each:
$SHAS
    seed         1 (math/rand, deterministic)

  Under \`purego\` the compiled files are the pinned generic ones on arm64 and
  amd64 alike, and the code is pure 64-bit Go, so these are the linux/amd64
  answers; the six files are byte-identical to the go1.24.7 pins.

  Regenerate with tools/gen-ed25519-kat.sh. It refuses to run against a
  GOROOT whose six files differ by sha256 from the pins in
  GoFips140Lean/Phase1/Edwards25519FieldSrc.lean and Edwards25519Src.lean.

  Vectors, $TOTAL in all, per function:
$COUNTS

  How each vector is checked
    Every vector is a \`#guard\`, evaluated by the compiled interpreter. Nine
    of them, each measured at about 3 s of kernel time or less, are
    checked a second time by the kernel, in \`ed25519_kat_kernel\`
    (\`decide +kernel\`): Select, Add, Negate, Multiply, Negate twice in one
    run, and the scalar Add, Multiply, Equal and NewScalar. The others,
    \`Invert\` and \`Pow22523\` above all (about 250 squarings each, through
    six levels of calls), are \`#guard\` only.

  In every vector the receiver or output starts at a value that differs
  from the expected one (the generators refuse to emit a vector where they
  coincide), so a call that does not write it fails. The one exception is
  \`Swap\` with \`cond = 0\`, which by its specification leaves both operands
  unchanged. The receiver of non-aliased method vector i is operand
  (i + 3) mod 8.
-/
import GoFips140Lean.Phase1.Edwards25519Prog

open Go Go.Phase1.Edwards25519

namespace Tests.Ed25519KAT

EOF
cat "$TMP/field.lean" "$TMP/scalar.lean"
# The theorem's own claim, run by the compiler first.
SEP="#guard [ "
for k in "${KERNEL[@]}"; do
  echo "${SEP}decide ($k)"
  SEP="        , "
done
echo "        ].all id"
echo
echo "set_option maxRecDepth 100000 in"
echo "/-- Nine of the vectors above, checked again by the kernel: \`decide +kernel\`"
echo "    reduces each run of the evaluator in the kernel itself. -/"
echo "theorem ed25519_kat_kernel :"
SEP="    [ "
for k in "${KERNEL[@]}"; do
  echo "${SEP}decide ($k)"
  SEP="    , "
done
echo "    ].all id = true := by"
echo "  decide +kernel"
echo
echo "end Tests.Ed25519KAT"
} > "$OUT"

if [[ "$MODE" == check ]]; then
  # The two provenance lines naming the toolchain's version and GOARCH are
  # left out of the comparison: under the sha256 guard above, the files the
  # vectors come from are the pinned ones whatever the Go patch release or
  # architecture, so only the vectors and the rest of the text must match.
  # The tracked file is not touched.
  noprov() { grep -v -e '^    go version   ' -e '^    GOARCH       ' "$1"; }
  [[ "$(grep -c '^    go version   ' "$TARGET")" -eq 1 && "$(grep -c '^    GOARCH       ' "$TARGET")" -eq 1 ]] || {
    echo "gen-ed25519-kat: Tests/Ed25519KAT.lean does not have exactly one go version and one GOARCH line" >&2
    exit 1
  }
  noprov "$TARGET" > "$TMP/old.lean"
  noprov "$OUT" > "$TMP/new.lean"
  if diff -u "$TMP/old.lean" "$TMP/new.lean" > "$TMP/diff"; then
    echo "gen-ed25519-kat: Tests/Ed25519KAT.lean is up to date"
  else
    cat "$TMP/diff" >&2
    echo "gen-ed25519-kat: Tests/Ed25519KAT.lean differs from a fresh generation" >&2
    exit 1
  fi
else
echo "gen-ed25519-kat: wrote Tests/Ed25519KAT.lean, $TOTAL vectors ($(go env GOVERSION), GOROOT $(go env GOROOT))"
fi
