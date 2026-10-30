#!/usr/bin/env bash
# Regenerate the fiat known-answer vectors, Tests/FiatKAT.lean.
#
# Requires a Go toolchain. The generator is compiled INSIDE the real
# crypto/internal/fips140/nistec/fiat package, so the expected values come
# from the actual stdlib implementation rather than a copy of it; it is
# dropped into GOROOT for the duration of the run and removed afterwards, as
# tools/gen-kat.sh does for the subtle package.
#
# Usage:  tools/gen-fiat-kat.sh
set -eu
cd "$(dirname "$0")/.." || exit 1
ROOT="$(pwd)"

command -v go >/dev/null 2>&1 || { echo "gen-fiat-kat: no go toolchain on PATH" >&2; exit 1; }

PKG="$(go env GOROOT)/src/crypto/internal/fips140/nistec/fiat"
[[ -d "$PKG" ]] || { echo "gen-fiat-kat: $PKG not found" >&2; exit 1; }

# ---------------------------------------------------------------------------
# VERSION GUARD. Refuse to generate vectors against any stdlib whose fiat
# sources are not the pinned ones.
#
# The pins are the sha256s that tools/normalize-go.py records in the header of
# GoFips140Lean/Phase1/NistecFiatSrc.lean, the module the Lean definitions are
# derived from. They are read from there rather than repeated here, and each
# is first checked against the reference copy in reference/go1.24.7/, so
# neither file can move a pin alone. The check is on the bytes of the eight
# source files, not on `go version`: a toolchain of another release whose
# fiat files are byte-identical generates the same vectors, and one whose
# files differ is refused.
SRC_MODULE="$ROOT/GoFips140Lean/Phase1/NistecFiatSrc.lean"
FILES=(p224.go p224_fiat64.go p256.go p256_fiat64.go p384.go p384_fiat64.go p521.go p521_fiat64.go)

sha_of() { shasum -a 256 "$1" | cut -d' ' -f1; }

pin_of() {
  # The line after "reference/go1.24.7/nistec/fiat/<file>" is "sha256 <hex>".
  awk -v f="reference/go1.24.7/nistec/fiat/$1" '
    $1 == f { getline; if ($1 == "sha256") print $2; exit }' "$SRC_MODULE"
}

SHAS=""
BAD=0
for f in "${FILES[@]}"; do
  pin="$(pin_of "$f")"
  [[ -n "$pin" ]] || { echo "gen-fiat-kat: no sha256 pin for $f in $SRC_MODULE" >&2; exit 1; }
  ref="$(sha_of "$ROOT/reference/go1.24.7/nistec/fiat/$f")"
  [[ "$ref" == "$pin" ]] || {
    echo "gen-fiat-kat: reference/go1.24.7/nistec/fiat/$f has sha256 $ref but $SRC_MODULE pins $pin" >&2
    exit 1
  }
  have="$(sha_of "$PKG/$f")"
  if [[ "$have" == "$pin" ]]; then
    echo "gen-fiat-kat:   $f  $have  OK"
  else
    echo "gen-fiat-kat:   $f  found $have, pinned $pin  MISMATCH" >&2
    BAD=1
  fi
  SHAS="$SHAS      $f  $have"$'\n'
done

if [[ "$BAD" != 0 ]]; then
  echo "gen-fiat-kat: REFUSING to regenerate: the fiat sources in $(go env GOROOT)" >&2
  echo "gen-fiat-kat: ($(go env GOVERSION)) are not the pinned ones. Put a toolchain whose" >&2
  echo "gen-fiat-kat: fiat files match the pins (go1.24.7 is the version of record) first" >&2
  echo "gen-fiat-kat: on PATH. Its GOROOT must be writable." >&2
  echo "gen-fiat-kat: Do NOT re-baseline by editing a pin: the derived Lean definitions" >&2
  echo "gen-fiat-kat: are built from reference/go1.24.7/." >&2
  exit 1
fi

GEN="$PKG/zz_fiat_kat_gen_test.go"
cleanup() { rm -f "$GEN"; }
trap cleanup EXIT INT TERM

cp "$ROOT/tools/kat/zz_fiat_kat_gen_test.go" "$GEN"
( cd "$PKG" && KAT_SRC_SHAS="${SHAS%$'\n'}" KAT_OUT="$ROOT/Tests/FiatKAT.lean" \
    go test -run 'TestGenFiatKAT' -v )

echo "gen-fiat-kat: wrote Tests/FiatKAT.lean ($(go env GOVERSION), GOROOT $(go env GOROOT))"
