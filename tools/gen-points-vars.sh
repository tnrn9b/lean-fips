#!/usr/bin/env bash
# Regenerate GoFips140Lean/Phase1/PointVars.lean: the limbs of the edwards25519
# package variables `d`, `identity` and `generator`, as Go's own initialisers
# leave them (`SetBytes` on the bytes written in edwards25519.go).
#
# Requires a Go toolchain. The generator, tools/kat/zz_points_vars_gen_test.go,
# is compiled INSIDE the real package crypto/internal/fips140/edwards25519, so
# the values come from the stdlib code rather than a copy of it. It is dropped
# into GOROOT for the duration of the run and removed afterwards, as
# tools/gen-slices-kat.sh does, and built with the `purego` tag, so the generic
# field files pinned in reference/go1.24.7/ are the ones compiled.
#
# Lean does not take these limbs on trust: Tests/PointVars.lean checks, with
# translated functions only, that each encodes to the bytes the normalizer
# copied from the pinned file (GoFips140Lean/Phase1/Edwards25519Src.lean).
#
# Usage:  tools/gen-points-vars.sh           regenerate PointVars.lean
#         tools/gen-points-vars.sh --check   regenerate into a temporary file
#                                            and fail if it differs
set -eu
cd "$(dirname "$0")/.." || exit 1
ROOT="$(pwd)"

MODE=write
if [[ "${1:-}" == "--check" ]]; then MODE=check; fi

command -v go >/dev/null 2>&1 || { echo "gen-points-vars: no go toolchain on PATH" >&2; exit 1; }

GOSRC="$(go env GOROOT)/src"
FIPS="$GOSRC/crypto/internal/fips140"
ED="$FIPS/edwards25519"
FIELD="$ED/field"
for d in "$ED" "$FIELD"; do
  [[ -d "$d" ]] || { echo "gen-points-vars: $d not found" >&2; exit 1; }
done

# ---------------------------------------------------------------------------
# VERSION GUARD. Refuse to generate against any stdlib whose sources are not
# the pinned ones. The pins are read from the files that record them (the
# headers of the generated Src modules, and reference/go1.24.7/README.md for
# constant_time.go and the forwarding package fips140deps/byteorder), never
# repeated here; where a reference copy exists it is checked against its pin
# first. The check is on the bytes of the files the initialisers run:
# edwards25519.go (the declarations and Point.SetBytes) and the field, with
# byteorder and subtle, which Element.SetBytes and Point.SetBytes call.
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
  [[ -n "$pin" ]] || { echo "gen-points-vars: no sha256 pin for $label" >&2; exit 1; }
  if [[ -n "$ref" ]]; then
    refsha="$(sha_of "$ref")"
    [[ "$refsha" == "$pin" ]] || {
      echo "gen-points-vars: ${ref#$ROOT/} has sha256 $refsha but the pin for $label is $pin" >&2
      exit 1
    }
  fi
  have="$(sha_of "$4")"
  if [[ "$have" == "$pin" ]]; then
    echo "gen-points-vars:   $label  $have  OK"
  else
    echo "gen-points-vars:   $label  found $have, pinned $pin  MISMATCH" >&2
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
  echo "gen-points-vars: REFUSING to regenerate: the sources in $(go env GOROOT)" >&2
  echo "gen-points-vars: ($(go env GOVERSION)) are not the pinned ones. Put a toolchain whose" >&2
  echo "gen-points-vars: files match the pins (go1.24.7 is the version of record) first" >&2
  echo "gen-points-vars: on PATH. Its GOROOT must be writable." >&2
  echo "gen-points-vars: Do NOT re-baseline by editing a pin." >&2
  exit 1
fi

GEN="$ED/zz_points_vars_gen_test.go"
TMP="$(mktemp -d)"
cleanup() { rm -f "$GEN"; rm -rf "$TMP"; }
trap cleanup EXIT INT TERM

cp "$ROOT/tools/kat/zz_points_vars_gen_test.go" "$GEN"
( cd "$ED" && KAT_OUT="$TMP/vars.lean" \
    go test -tags purego -count=1 -run 'TestGenPointVars' . > "$TMP/go.log" 2>&1 ) \
  || { cat "$TMP/go.log" >&2; exit 1; }
[[ -s "$TMP/vars.lean" ]] || { cat "$TMP/go.log" >&2; echo "gen-points-vars: no output" >&2; exit 1; }
SHAS="${SHAS%$'\n'}"

if [[ "$MODE" == check ]]; then OUT="$TMP/PointVars.lean"; else OUT="$ROOT/GoFips140Lean/Phase1/PointVars.lean"; fi
{
cat <<EOF
/-
  AUTO-GENERATED by tools/gen-points-vars.sh — do not edit by hand.

  The limbs of the edwards25519 package variables \`identity\`, \`generator\`
  and \`d\`, as the package's own initialisers leave them:

      var identity, _ = new(Point).SetBytes([]byte{…})
      var generator, _ = new(Point).SetBytes([]byte{…})
      var d, _ = new(field.Element).SetBytes([]byte{…})

  printed by tools/kat/zz_points_vars_gen_test.go, compiled inside
  crypto/internal/fips140/edwards25519 with the \`purego\` tag. \`d2\` is not
  here: it is evaluated from its initialiser \`new(field.Element).Add(d, d)\`
  (GoFips140Lean/Phase1/Edwards25519Prog.lean).

  These values are not trusted as they stand. Tests/PointVars.lean checks,
  with translated functions only, that \`d\` encodes (\`Element.Bytes\`) to
  the bytes of its initialiser, that \`identity\` is (0, 1, 1, 0) and encodes
  to its bytes, that \`generator\`'s encoding (y/z with the sign of x/z
  in bit 255) is its bytes, and that both points satisfy X·Y = Z·T and the
  curve equation, which with the encoding fix x and t; the bytes are copied
  from the pinned file by tools/normalize-go.py. It also checks the limbs'
  form (each below 2^51, spelling an integer below p, or p for identity's x
  and t). NOTES.md records what is left assumed.

  Provenance
    go version   $(go env GOVERSION)
    GOARCH       $(go env GOARCH)
    build tags   purego
    sources      sha256 of each file the initialisers run:
$SHAS

  Under \`purego\` the compiled field files are the pinned generic ones on
  arm64 and amd64 alike, and the code is pure 64-bit Go, so these are the
  linux/amd64 values. \`identity\`'s x and t are left as the limbs of
  2^255 - 19, which is 0 in the field but not reduced; the checks compare
  field values, through \`Element.Bytes\`, not limbs.

  Regenerate with tools/gen-points-vars.sh; \`tools/gen-points-vars.sh
  --check\` regenerates into a temporary file and fails if it differs.
-/

namespace Go.Phase1.Edwards25519.PointVars

EOF
cat "$TMP/vars.lean"
echo
echo "end Go.Phase1.Edwards25519.PointVars"
} > "$OUT"

if [[ "$MODE" == check ]]; then
  if diff -u "$ROOT/GoFips140Lean/Phase1/PointVars.lean" "$OUT" > "$TMP/diff"; then
    echo "gen-points-vars: GoFips140Lean/Phase1/PointVars.lean is up to date"
  else
    cat "$TMP/diff" >&2
    echo "gen-points-vars: GoFips140Lean/Phase1/PointVars.lean differs from a fresh generation" >&2
    exit 1
  fi
else
  echo "gen-points-vars: wrote GoFips140Lean/Phase1/PointVars.lean ($(go env GOVERSION), GOROOT $(go env GOROOT))"
fi
