#!/usr/bin/env bash
# Regenerate the differential KAT vectors.
#
# Requires a Go toolchain. The generator is compiled INSIDE the real
# crypto/internal/fips140/subtle package so the expected values come from the
# actual stdlib implementation rather than a copy of it; that means it has to
# be dropped into GOROOT for the duration of the run and removed afterwards.
#
# Usage:  tools/gen-kat.sh            regenerate GoFips140Lean/Fips140/SubtleKAT.lean
#         tools/gen-kat.sh --check    regenerate into a temporary file
#                                     and fail if it differs
set -eu
cd "$(dirname "$0")/.." || exit 1
ROOT="$(pwd)"

MODE=write
if [[ "${1:-}" == "--check" ]]; then MODE=check; fi

command -v go >/dev/null 2>&1 || { echo "gen-kat: no go toolchain on PATH" >&2; exit 1; }

PKG="$(go env GOROOT)/src/crypto/internal/fips140/subtle"
[[ -d "$PKG" ]] || { echo "gen-kat: $PKG not found" >&2; exit 1; }

# ---------------------------------------------------------------------------
# VERSION GUARD. Refuse to generate vectors against any stdlib that is not the
# pinned one.
#
# The project's Go version of record is go1.24.7, and the pinned copies live
# in reference/go1.24.7/. This script runs the generator INSIDE whatever
# toolchain is first on PATH, so without a guard it silently re-baselines the
# KAT against that toolchain's source. That is not hypothetical: go1.27.3
# ships a DIFFERENT constant_time.go (sha256 00dedee2...), and this machine's
# toolchain is go1.27.3. The vectors would then be "expected values from the
# real stdlib" for a stdlib the Lean definitions were not derived from, and
# the differential KAT would stop meaning what its name says.
#
# The check is on the SHA of the source file, not on `go version`, because the
# file is what the derivation consumes and a version string says nothing about
# it. xor.go is checked as well: it is byte-identical across every release
# measured (go1.24.0, .7, 1.25.0, 1.27.3), but identical today is not a
# guarantee, and the XORBytes assessment refers to the pinned text.
PIN_CT="2ff54c8bc9a2c9279df784a255a64d32d298c16d714deedd0457726487fa7aed"
PIN_XOR="7ee3aa840d46884e788f1fa42fc9d276dd8272fc44f9df3f57bf6467291f13c0"

sha_of() { shasum -a 256 "$1" | cut -d' ' -f1; }

# The pins above must themselves agree with the checked-in reference copies,
# so editing only this script cannot move the pin.
for pair in "constant_time.go:$PIN_CT" "xor.go:$PIN_XOR"; do
  f="${pair%%:*}"; pin="${pair#*:}"
  have="$(sha_of "$ROOT/reference/go1.24.7/$f")"
  [[ "$have" == "$pin" ]] || {
    echo "gen-kat: reference/go1.24.7/$f has sha256 $have but this script pins $pin" >&2
    exit 1
  }
done

SRC="$PKG/constant_time.go"
SHA="$(sha_of "$SRC")"
XSHA="$(sha_of "$PKG/xor.go")"
GOV="$(go env GOVERSION)"

if [[ "$SHA" != "$PIN_CT" || "$XSHA" != "$PIN_XOR" ]]; then
  echo "gen-kat: REFUSING to regenerate: the stdlib on this machine is not the pinned one." >&2
  echo "gen-kat:   toolchain             $GOV (GOROOT $(go env GOROOT))" >&2
  echo "gen-kat:   constant_time.go      found    $SHA" >&2
  echo "gen-kat:                         pinned   $PIN_CT   $([[ "$SHA" == "$PIN_CT" ]] && echo OK || echo MISMATCH)" >&2
  echo "gen-kat:   xor.go                found    $XSHA" >&2
  echo "gen-kat:                         pinned   $PIN_XOR   $([[ "$XSHA" == "$PIN_XOR" ]] && echo OK || echo MISMATCH)" >&2
  echo "gen-kat: The version of record is go1.24.7. Put a go1.24.7 toolchain first on" >&2
  echo "gen-kat: PATH. (This script writes into GOROOT, so it needs one whose GOROOT" >&2
  echo "gen-kat: is writable; a toolchain fetched by GOTOOLCHAIN lives in the read-only" >&2
  echo "gen-kat: module cache and will not do.)" >&2
  echo "gen-kat: Do NOT re-baseline by editing the pin: the derived Lean definitions" >&2
  echo "gen-kat: are built from reference/go1.24.7/, and moving the pin means" >&2
  echo "gen-kat: re-deriving them (tools/normalize-go.py) and re-checking." >&2
  exit 1
fi

GEN="$PKG/zz_kat_gen_test.go"
TMP="$(mktemp -d)"
cleanup() { rm -f "$GEN"; rm -rf "$TMP"; }
trap cleanup EXIT INT TERM

TARGET="$ROOT/GoFips140Lean/Fips140/SubtleKAT.lean"
OUT="$TARGET"
if [[ "$MODE" == check ]]; then OUT="$TMP/SubtleKAT.lean"; fi

cp "$ROOT/tools/kat/zz_kat_gen_test.go" "$GEN"
( cd "$PKG" && KAT_SRC_SHA="$SHA" KAT_OUT="$OUT" \
    go test -tags purego -run 'TestGenKAT|TestByteEqExhaustive' -v )

if [[ "$MODE" == check ]]; then
  # The two provenance lines naming the toolchain's version and GOARCH are
  # left out of the comparison: under the sha256 guard above, the files the
  # vectors come from are the pinned ones whatever the Go patch release or
  # architecture, so only the vectors and the rest of the text must match.
  # The tracked file is not touched.
  noprov() { grep -v -e '^    go version   ' -e '^    GOARCH       ' "$1"; }
  [[ "$(grep -c '^    go version   ' "$TARGET")" -eq 1 && "$(grep -c '^    GOARCH       ' "$TARGET")" -eq 1 ]] || {
    echo "gen-kat: GoFips140Lean/Fips140/SubtleKAT.lean does not have exactly one go version and one GOARCH line" >&2
    exit 1
  }
  noprov "$TARGET" > "$TMP/old.lean"
  noprov "$OUT" > "$TMP/new.lean"
  if diff -u "$TMP/old.lean" "$TMP/new.lean" > "$TMP/diff"; then
    echo "gen-kat: GoFips140Lean/Fips140/SubtleKAT.lean is up to date"
  else
    cat "$TMP/diff" >&2
    echo "gen-kat: GoFips140Lean/Fips140/SubtleKAT.lean differs from a fresh generation" >&2
    exit 1
  fi
else
echo "gen-kat: wrote GoFips140Lean/Fips140/SubtleKAT.lean"
fi
echo "gen-kat: source sha256 $SHA"
