#!/usr/bin/env bash
# Regenerate GoFips140Lean/Phase1/NistecVars.lean: the limbs of the nistec
# package variables `_p224B`, `_p256B`, `_p384B` and `_p521B`, the curve
# constant b of each curve, as Go's own `pNNNB()` leaves them (`SetBytes` on
# the bytes written in p224.go, p256.go, p384.go and p521.go), and known
# answers for nistec's helper p256Square(e, x, n) at the edge of its loop.
#
# Requires a Go toolchain. The generator, tools/kat/zz_nistec_vars_gen_test.go,
# is compiled INSIDE the real package crypto/internal/fips140/nistec, so the
# values come from the stdlib code rather than a copy of it. It is dropped
# into GOROOT for the duration of the run and removed afterwards, as
# tools/gen-points-vars.sh does, and built with the `purego` tag, so the
# generic files pinned in reference/go1.24.7/ are the ones compiled.
#
# Lean does not take these limbs on trust: Tests/NistecVars.lean checks, with
# translated functions only, that each encodes to the bytes the normalizer
# copied from the pinned file (GoFips140Lean/Phase1/NistecSrc.lean).
#
# Usage:  tools/gen-nistec-vars.sh           regenerate NistecVars.lean
#         tools/gen-nistec-vars.sh --check   regenerate into a temporary file
#                                            and fail if it differs
set -eu
cd "$(dirname "$0")/.." || exit 1
ROOT="$(pwd)"

MODE=write
if [[ "${1:-}" == "--check" ]]; then MODE=check; fi

command -v go >/dev/null 2>&1 || { echo "gen-nistec-vars: no go toolchain on PATH" >&2; exit 1; }

GOSRC="$(go env GOROOT)/src"
FIPS="$GOSRC/crypto/internal/fips140"
NISTEC="$FIPS/nistec"
FIAT="$NISTEC/fiat"
for d in "$NISTEC" "$FIAT"; do
  [[ -d "$d" ]] || { echo "gen-nistec-vars: $d not found" >&2; exit 1; }
done

# ---------------------------------------------------------------------------
# VERSION GUARD. Refuse to generate against any stdlib whose sources are not
# the pinned ones. The pins are read from the files that record them (the
# headers of the generated Src modules, and reference/go1.24.7/README.md for
# constant_time.go), never repeated here; each reference copy is checked
# against its pin first. The check is on the bytes of the files `pNNNB()`
# runs: the point files (the declarations and `pNNNB`) and the fiat field
# files (`SetBytes` and what it calls), with subtle.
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
  [[ -n "$pin" ]] || { echo "gen-nistec-vars: no sha256 pin for $label" >&2; exit 1; }
  if [[ -n "$ref" ]]; then
    refsha="$(sha_of "$ref")"
    [[ "$refsha" == "$pin" ]] || {
      echo "gen-nistec-vars: ${ref#$ROOT/} has sha256 $refsha but the pin for $label is $pin" >&2
      exit 1
    }
  fi
  have="$(sha_of "$4")"
  if [[ "$have" == "$pin" ]]; then
    echo "gen-nistec-vars:   $label  $have  OK"
  else
    echo "gen-nistec-vars:   $label  found $have, pinned $pin  MISMATCH" >&2
    BAD=1
  fi
  SHAS="$SHAS      $label  $have"$'\n'
}

NISTEC_MODULE="$ROOT/GoFips140Lean/Phase1/NistecSrc.lean"
FIAT_MODULE="$ROOT/GoFips140Lean/Phase1/NistecFiatSrc.lean"
for c in 224 256 384 521; do
  check "nistec/p$c.go" "$(pin_of_module "$NISTEC_MODULE" "nistec/p$c.go")" \
    "$ROOT/reference/go1.24.7/nistec/p$c.go" "$NISTEC/p$c.go"
done
for c in 224 256 384 521; do
  for f in "p$c.go" "p${c}_fiat64.go"; do
    check "nistec/fiat/$f" "$(pin_of_module "$FIAT_MODULE" "nistec/fiat/$f")" \
      "$ROOT/reference/go1.24.7/nistec/fiat/$f" "$FIAT/$f"
  done
done
check "subtle/constant_time.go" "$(pin_of_readme crypto/internal/fips140/subtle/constant_time.go)" \
  "$ROOT/reference/go1.24.7/constant_time.go" "$FIPS/subtle/constant_time.go"

if [[ "$BAD" != 0 ]]; then
  echo "gen-nistec-vars: REFUSING to regenerate: the sources in $(go env GOROOT)" >&2
  echo "gen-nistec-vars: ($(go env GOVERSION)) are not the pinned ones. Put a toolchain whose" >&2
  echo "gen-nistec-vars: files match the pins (go1.24.7 is the version of record) first" >&2
  echo "gen-nistec-vars: on PATH. Its GOROOT must be writable." >&2
  echo "gen-nistec-vars: Do NOT re-baseline by editing a pin." >&2
  exit 1
fi

GEN="$NISTEC/zz_nistec_vars_gen_test.go"
TMP="$(mktemp -d)"
cleanup() { rm -f "$GEN"; rm -rf "$TMP"; }
trap cleanup EXIT INT TERM

cp "$ROOT/tools/kat/zz_nistec_vars_gen_test.go" "$GEN"
( cd "$NISTEC" && KAT_OUT="$TMP/vars.lean" \
    go test -tags purego -count=1 -run 'TestGenNistecVars' . > "$TMP/go.log" 2>&1 ) \
  || { cat "$TMP/go.log" >&2; exit 1; }
[[ -s "$TMP/vars.lean" ]] || { cat "$TMP/go.log" >&2; echo "gen-nistec-vars: no output" >&2; exit 1; }
SHAS="${SHAS%$'\n'}"

if [[ "$MODE" == check ]]; then OUT="$TMP/NistecVars.lean"; else OUT="$ROOT/GoFips140Lean/Phase1/NistecVars.lean"; fi
{
cat <<EOF
/-
  AUTO-GENERATED by tools/gen-nistec-vars.sh — do not edit by hand.

  The limbs of the nistec package variables \`_p224B\`, \`_p256B\`, \`_p384B\`
  and \`_p521B\`, each curve's constant b, as the package's own \`pNNNB()\`
  leaves them:

      _pNNNBOnce.Do(func() {
          _pNNNB, _ = new(fiat.PNNNElement).SetBytes([]byte{…})
      })

  printed by tools/kat/zz_nistec_vars_gen_test.go, compiled inside
  crypto/internal/fips140/nistec with the \`purego\` tag. The limbs are the
  field element in the Montgomery domain, as the fiat Element holds it.

  These values are not trusted as they stand. Tests/NistecVars.lean checks,
  with translated functions only, that each encodes (\`PNNNElement.Bytes\`)
  to the bytes of its \`SetBytes\`, which tools/normalize-go.py copied from
  the pinned file, and that its limbs spell an integer below p, the form
  in which one limb vector has that encoding. NOTES.md records what is left
  assumed.

  After them, known answers for nistec's helper \`p256Square(e, x, n)\`
  (written \`nistecP256Square\` in the translation), run by Go at the edge of
  its loop, n = -1, 0, 1 and 2, and once with \`e\` and \`x\` the same
  Element; Tests/NistecVars.lean checks the translated helper against them.

  Provenance
    go version   $(go env GOVERSION)
    GOARCH       $(go env GOARCH)
    build tags   purego
    sources      sha256 of each file \`pNNNB()\` runs:
$SHAS

  Under \`purego\` the compiled files are the pinned generic ones on arm64
  and amd64 alike, and the code is pure 64-bit Go, so these are the
  linux/amd64 values.

  Regenerate with tools/gen-nistec-vars.sh; \`tools/gen-nistec-vars.sh
  --check\` regenerates into a temporary file and fails if it differs.
-/

namespace Go.Phase1.Nistec.Vars

EOF
cat "$TMP/vars.lean"
echo
echo "end Go.Phase1.Nistec.Vars"
} > "$OUT"

if [[ "$MODE" == check ]]; then
  # The two provenance lines naming the toolchain's version and GOARCH are
  # left out of the comparison: under the sha256 guard above, the files the
  # vectors come from are the pinned ones whatever the Go patch release or
  # architecture, so only the vectors and the rest of the text must match.
  # The header still records both.
  noprov() { grep -v -e '^    go version   ' -e '^    GOARCH       ' "$1"; }
  [[ "$(grep -c '^    go version   ' "$ROOT/GoFips140Lean/Phase1/NistecVars.lean")" -eq 1 && "$(grep -c '^    GOARCH       ' "$ROOT/GoFips140Lean/Phase1/NistecVars.lean")" -eq 1 ]] || {
    echo "gen-nistec-vars: GoFips140Lean/Phase1/NistecVars.lean does not have exactly one go version and one GOARCH line" >&2
    exit 1
  }
  noprov "$ROOT/GoFips140Lean/Phase1/NistecVars.lean" > "$TMP/old.lean"
  noprov "$OUT" > "$TMP/new.lean"
  if diff -u "$TMP/old.lean" "$TMP/new.lean" > "$TMP/diff"; then
    echo "gen-nistec-vars: GoFips140Lean/Phase1/NistecVars.lean is up to date"
  else
    cat "$TMP/diff" >&2
    echo "gen-nistec-vars: GoFips140Lean/Phase1/NistecVars.lean differs from a fresh generation" >&2
    exit 1
  fi
else
  echo "gen-nistec-vars: wrote GoFips140Lean/Phase1/NistecVars.lean ($(go env GOVERSION), GOROOT $(go env GOROOT))"
fi
