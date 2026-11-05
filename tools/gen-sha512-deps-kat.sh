#!/usr/bin/env bash
# Regenerate the known-answer vectors of the calls the SHA-512 hashing path
# makes outside its package, Tests/Sha512DepsKAT.lean: bits.RotateLeft64
# (negative and positive counts, 0, 64, 65 and the extremes of int),
# byteorder.BEPutUint64 (on windows of byte arrays, and slices too short for
# it, which panic), and two small callers written as sha512block.go and
# sha512.go call them (`miniSigma1`, `miniPut`), which the Lean side
# translates from the same text (GoFips140Lean/Gate/Sha512Deps.lean).
#
# Requires the go1.24.7 toolchain first on PATH, with a writable GOROOT. The
# generator, tools/kat/zz_sha512_deps_kat_gen_test.go, is compiled INSIDE the
# real crypto/internal/fips140/sha512 package, so each call goes through the
# imports the package uses: it is dropped into GOROOT for the run, built
# with the `purego` tag, and removed afterwards, as tools/gen-slices-kat.sh
# does.
#
# Usage:  tools/gen-sha512-deps-kat.sh           regenerate Tests/Sha512DepsKAT.lean
#         tools/gen-sha512-deps-kat.sh --check   regenerate into a temporary file
#                                                and fail if it differs
set -eu
cd "$(dirname "$0")/.." || exit 1
ROOT="$(pwd)"

MODE=write
if [[ "${1:-}" == "--check" ]]; then MODE=check; fi

command -v go >/dev/null 2>&1 || { echo "gen-sha512-deps-kat: no go toolchain on PATH" >&2; exit 1; }
export GOTOOLCHAIN=local

GOVERSION="$(go env GOVERSION)"
if [[ "$GOVERSION" != "go1.24.7" ]]; then
  echo "gen-sha512-deps-kat: the go on PATH is $GOVERSION; REFUSING (go1.24.7 is the version of record)" >&2
  exit 1
fi

GOSRC="$(go env GOROOT)/src"
SHA="$GOSRC/crypto/internal/fips140/sha512"
[[ -d "$SHA" ]] || { echo "gen-sha512-deps-kat: $SHA not found" >&2; exit 1; }

# ---------------------------------------------------------------------------
# VERSION GUARD. Each source the vectors depend on must be the pinned one.
# Each pin is read from the file that records it, never repeated here: the
# headers of the generated Src modules for bits.go and byteorder.go,
# tools/manifest.toml for indicator.go, and reference/go1.24.7/README.md for
# the forwarding package crypto/internal/fips140deps/byteorder. Where a
# reference copy exists it is checked against its pin first.
sha_of() { shasum -a 256 "$1" | cut -d' ' -f1; }
pin_of_module() {
  awk -v f="reference/go1.24.7/$2" '
    $1 == f { getline; if ($1 == "sha256") print $2; exit }' "$1"
}
pin_of_manifest() {
  awk -v f="reference/go1.24.7/$1" '
    $1 == "path" && $3 == "\"" f "\"" { getline; gsub(/"/, "", $3); print $3; exit }' \
    "$ROOT/tools/manifest.toml"
}
SHAS=""
BAD=0
check() {
  local label="$1" pin="$2" ref="$3" have refsha
  [[ -n "$pin" ]] || { echo "gen-sha512-deps-kat: no sha256 pin for $label" >&2; exit 1; }
  if [[ -n "$ref" ]]; then
    refsha="$(sha_of "$ref")"
    [[ "$refsha" == "$pin" ]] || {
      echo "gen-sha512-deps-kat: ${ref#$ROOT/} has sha256 $refsha but the pin for $label is $pin" >&2
      exit 1
    }
  fi
  have="$(sha_of "$4")"
  if [[ "$have" == "$pin" ]]; then
    echo "gen-sha512-deps-kat:   $label  $have  OK"
  else
    echo "gen-sha512-deps-kat:   $label  found $have, pinned $pin  MISMATCH" >&2
    BAD=1
  fi
  SHAS="$SHAS      $label  $have"$'\n'
}
check "math/bits/bits.go" \
  "$(pin_of_module "$ROOT/GoFips140Lean/Phase1/BitsSrc.lean" math/bits/bits.go)" \
  "$ROOT/reference/go1.24.7/math/bits/bits.go" "$GOSRC/math/bits/bits.go"
check "internal/byteorder/byteorder.go" \
  "$(pin_of_module "$ROOT/GoFips140Lean/Phase1/ByteorderSrc.lean" internal/byteorder/byteorder.go)" \
  "$ROOT/reference/go1.24.7/internal/byteorder/byteorder.go" "$GOSRC/internal/byteorder/byteorder.go"
DEPS_PIN="$(awk '/fips140deps\/byteorder/ { on = 1 } on && match($0, /sha256 `[0-9a-f]+`/) {
  s = substr($0, RSTART + 8, RLENGTH - 9); print s; exit }' "$ROOT/reference/go1.24.7/README.md")"
check "fips140deps/byteorder/byteorder.go" "$DEPS_PIN" "" \
  "$GOSRC/crypto/internal/fips140deps/byteorder/byteorder.go"
check "fips140/indicator.go" "$(pin_of_manifest indicator.go)" \
  "$ROOT/reference/go1.24.7/indicator.go" "$GOSRC/crypto/internal/fips140/indicator.go"
if [[ "$BAD" != 0 ]]; then
  echo "gen-sha512-deps-kat: REFUSING to regenerate: the sources in $(go env GOROOT)" >&2
  echo "gen-sha512-deps-kat: are not the pinned ones. Do NOT re-baseline by editing a pin." >&2
  exit 1
fi

GEN="$SHA/zz_sha512_deps_kat_gen_test.go"
TMP="$(mktemp -d)"
cleanup() { rm -f "$GEN"; rm -rf "$TMP"; }
trap cleanup EXIT INT TERM

cp "$ROOT/tools/kat/zz_sha512_deps_kat_gen_test.go" "$GEN"
( cd "$SHA" && KAT_OUT="$TMP/deps.lean" KAT_COUNTS="$TMP/deps.counts" \
    go test -tags purego -count=1 -run 'TestGenSha512DepsKAT' . > "$TMP/go.log" 2>&1 ) \
  || { cat "$TMP/go.log" >&2; exit 1; }

COUNTS="$(awk '{ n = $NF; $NF = ""; sub(/ $/, ""); printf "      %-36s %d\n", $0, n }' "$TMP/deps.counts")"
TOTAL="$(awk '{ s += $NF } END { print s }' "$TMP/deps.counts")"
SHAS="${SHAS%$'\n'}"

if [[ "$MODE" == check ]]; then OUT="$TMP/Sha512DepsKAT.lean"; else OUT="$ROOT/Tests/Sha512DepsKAT.lean"; fi
{
cat <<EOF
/-
  AUTO-GENERATED by tools/gen-sha512-deps-kat.sh — do not edit by hand.

  Known-answer vectors for the calls the SHA-512 hashing path makes outside
  its package, each expected value produced by Go inside the real
  crypto/internal/fips140/sha512 package (tools/kat/zz_sha512_deps_kat_gen_test.go),
  and checked here by the harnesses of GoFips140Lean/Gate/Sha512Deps.lean:

  * \`bits.RotateLeft64\`, translated from the pinned math/bits/bits.go and
    linked as the package \`bits\` (\`bitsProg\`), on seven words and counts
    from the least to the greatest \`int\`; each also against
    \`rotateLeft64Go\`, the Lean statement of the source's formula;
  * \`byteorder.BEPutUint64\`, translated from the pinned
    internal/byteorder/byteorder.go (\`beProg\`), on windows of byte arrays,
    and slices shorter than 8 bytes, which panic;
  * \`miniSigma1\` and \`miniPut\`, written as sha512block.go and sha512.go
    call the two (and \`fips140.RecordApproved\`), translated by
    \`Go.lowerProgFn\` from the same text Go ran (checked by the first two
    guards of that section) and linked with \`bits\`, \`byteorder\` and
    \`fips140\` (\`miniProg\`).

  $TOTAL guards:
$COUNTS

  Provenance
    go version   $GOVERSION
    GOARCH       $(go env GOARCH)
    build tags   purego
    sources
$SHAS
-/
import GoFips140Lean.Gate.Sha512Deps

namespace Tests.Sha512DepsKAT

open Go Go.Gate.Sha512Deps

EOF
cat "$TMP/deps.lean"
printf '\nend Tests.Sha512DepsKAT\n'
} > "$OUT"

if [[ "$MODE" == check ]]; then
  if cmp -s "$OUT" "$ROOT/Tests/Sha512DepsKAT.lean"; then
    echo "gen-sha512-deps-kat: Tests/Sha512DepsKAT.lean is up to date ($TOTAL guards)"
  else
    echo "gen-sha512-deps-kat: Tests/Sha512DepsKAT.lean is STALE:" >&2
    diff "$ROOT/Tests/Sha512DepsKAT.lean" "$OUT" | head -20 >&2 || true
    exit 1
  fi
else
  echo "gen-sha512-deps-kat: wrote Tests/Sha512DepsKAT.lean ($TOTAL guards)"
fi
