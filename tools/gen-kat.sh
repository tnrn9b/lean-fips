#!/bin/zsh
# Regenerate the differential KAT vectors.
#
# Requires a Go toolchain. The generator is compiled INSIDE the real
# crypto/internal/fips140/subtle package so the expected values come from the
# actual stdlib implementation rather than a copy of it; that means it has to
# be dropped into GOROOT for the duration of the run and removed afterwards.
#
# Usage:  tools/gen-kat.sh            (regenerates GoFips140Lean/Fips140/SubtleKAT.lean)
set -eu
cd "$(dirname "$0")/.." || exit 1
ROOT="$(pwd)"

command -v go >/dev/null 2>&1 || { echo "gen-kat: no go toolchain on PATH" >&2; exit 1; }

PKG="$(go env GOROOT)/src/crypto/internal/fips140/subtle"
[[ -d "$PKG" ]] || { echo "gen-kat: $PKG not found" >&2; exit 1; }

SRC="$PKG/constant_time.go"
SHA="$(shasum -a 256 "$SRC" | cut -d' ' -f1)"

GEN="$PKG/zz_kat_gen_test.go"
cleanup() { rm -f "$GEN"; }
trap cleanup EXIT INT TERM

cp "$ROOT/tools/kat/zz_kat_gen_test.go" "$GEN"
( cd "$PKG" && KAT_SRC_SHA="$SHA" KAT_OUT="$ROOT/GoFips140Lean/Fips140/SubtleKAT.lean" \
    go test -run 'TestGenKAT|TestByteEqExhaustive' -v )

echo "gen-kat: wrote GoFips140Lean/Fips140/SubtleKAT.lean"
echo "gen-kat: source sha256 $SHA"
