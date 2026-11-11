#!/usr/bin/env bash
# Generate the SHA-384/512 known-answer vector table: SHA-384, SHA-512,
# SHA-512/224 and SHA-512/256 on "abc" and on every length 0 to 300 of a
# fixed byte pattern (the empty message, and the padding boundaries 111, 112,
# 127, 128, 239, 240, 255 and 256, among them), three multi-piece splits per
# length class, Sum called twice, and Write after Sum; and, as a second list
# (`resetVectors`), twelve operation sequences for each variant that call
# Reset, on a digest with state and on a fresh one. Every vector is run three
# ways for Sum(nil) (Sum(nil), Sum([]byte{}) and Sum(make([]byte, 0))), and
# the generator refuses to write the table unless the three agree in bytes,
# length and capacity and none is nil. The table is Lean
# data (no `#guard`); Tests/SHA512KAT.lean holds a copy, pasted unchanged
# between its BEGIN and END markers, and checks every vector. Its record
# type is `KatVector`, not `Vector`, which core Lean defines.
#
# The generator, tools/kat/sha512/main.go, calls crypto/sha512, which hands
# out crypto/internal/fips140/sha512's digest (the generator checks the
# digest's package). It is built with the `purego` tag, so the block function
# compiled is the generic one of the pinned sha512block.go.
#
# Usage:  tools/gen-sha512-kat.sh GOROOT         print the table on stdout
#         tools/gen-sha512-kat.sh GOROOT OUT     write it to OUT
#
# GOROOT must be a go1.24.7 tree (`golang.org/dl/go1.24.7` installs one at
# ~/sdk/go1.24.7). The script refuses a GOROOT whose VERSION is not go1.24.7
# or whose copy of any file the hashing path compiles differs by sha256 from
# its pin. The pins are read from tools/manifest.toml and
# reference/go1.24.7/README.md, never repeated here, and each reference copy
# is checked against its pin first.
set -eu
cd "$(dirname "$0")/.." || exit 1
ROOT="$(pwd)"

[[ $# -ge 1 && $# -le 2 ]] || { echo "usage: tools/gen-sha512-kat.sh GOROOT [OUT]" >&2; exit 2; }
GR="${1%/}"
OUT="${2:-}"
GOBIN_="$GR/bin/go"
[[ -x "$GOBIN_" ]] || { echo "gen-sha512-kat: $GOBIN_ not found" >&2; exit 1; }
[[ -f "$GR/VERSION" ]] || { echo "gen-sha512-kat: $GR/VERSION not found" >&2; exit 1; }
VER="$(head -n 1 "$GR/VERSION")"
if [[ "$VER" != "go1.24.7" ]]; then
  echo "gen-sha512-kat: REFUSING: $GR/VERSION is $VER, not go1.24.7" >&2
  exit 1
fi

GOSRC="$GR/src"
FIPS="$GOSRC/crypto/internal/fips140"
sha_of() { shasum -a 256 "$1" | cut -d' ' -f1; }

pin_of_manifest() {
  awk -v p="path = \"reference/go1.24.7/$1\"" '
    $0 == p { getline; if ($1 == "sha256") { gsub(/"/, "", $3); print $3 }; exit }' \
    "$ROOT/tools/manifest.toml"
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
  [[ -n "$pin" ]] || { echo "gen-sha512-kat: no sha256 pin for $label" >&2; exit 1; }
  if [[ -n "$ref" ]]; then
    refsha="$(sha_of "$ref")"
    [[ "$refsha" == "$pin" ]] || {
      echo "gen-sha512-kat: ${ref#$ROOT/} has sha256 $refsha but the pin for $label is $pin" >&2
      exit 1
    }
  fi
  [[ -f "$4" ]] || { echo "gen-sha512-kat:   $label  missing from $GR" >&2; BAD=1; return; }
  have="$(sha_of "$4")"
  if [[ "$have" == "$pin" ]]; then
    echo "gen-sha512-kat:   $label  $have  OK" >&2
  else
    echo "gen-sha512-kat:   $label  found $have, pinned $pin  MISMATCH" >&2
    BAD=1
  fi
  SHAS="$SHAS--     $label  $have"$'\n'
}

R="$ROOT/reference/go1.24.7"
for f in sha512.go sha512block_noasm.go sha512block.go; do
  check "sha512/$f" "$(pin_of_manifest "sha512/$f")" "$R/sha512/$f" "$FIPS/sha512/$f"
done
check "math/bits/bits.go" "$(pin_of_readme math/bits/bits.go)" \
  "$R/math/bits/bits.go" "$GOSRC/math/bits/bits.go"
check "internal/byteorder/byteorder.go" "$(pin_of_readme internal/byteorder/byteorder.go)" \
  "$R/internal/byteorder/byteorder.go" "$GOSRC/internal/byteorder/byteorder.go"
DEPS_PIN="$(awk '/fips140deps\/byteorder/ { on = 1 } on && match($0, /sha256 `[0-9a-f]+`/) {
  s = substr($0, RSTART + 8, RLENGTH - 9); print s; exit }' "$R/README.md")"
check "fips140deps/byteorder/byteorder.go" "$DEPS_PIN" "" \
  "$GOSRC/crypto/internal/fips140deps/byteorder/byteorder.go"

if [[ "$BAD" != 0 ]]; then
  echo "gen-sha512-kat: REFUSING: the sources in $GR are not the pinned ones." >&2
  echo "gen-sha512-kat: Do NOT re-baseline by editing a pin." >&2
  exit 1
fi

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT INT TERM
# Built and run by the go1.24.7 tree alone: GOTOOLCHAIN=local stops a switch
# to another toolchain, and the build cache is private to this run.
( cd "$TMP" && env -u GOFLAGS GOROOT="$GR" GOTOOLCHAIN=local GO111MODULE=on GOWORK=off \
    GOCACHE="$TMP/cache" "$GOBIN_" run -tags purego "$ROOT/tools/kat/sha512/main.go" \
    > "$TMP/table.lean" 2> "$TMP/go.log" ) || { cat "$TMP/go.log" >&2; exit 1; }
[[ -s "$TMP/table.lean" ]] || { cat "$TMP/go.log" >&2; echo "gen-sha512-kat: no output" >&2; exit 1; }

# Independent spot checks: the "abc" digests of FIPS 180-4's examples.
for want in \
  'sha512, \[.writeAbc, .sum\],|ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f' \
  'sha384, \[.writeAbc, .sum\],|cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7'; do
  pat="${want%%|*}"; hex="${want##*|}"
  grep -A1 -E "⟨\.$pat\$" "$TMP/table.lean" | grep -q "\"$hex\"" \
    || { echo "gen-sha512-kat: the ${pat%%,*} \"abc\" digest is not FIPS 180-4's" >&2; exit 1; }
done

SHAS="${SHAS%$'\n'}"
GOVER="$(env GOROOT="$GR" GOTOOLCHAIN=local "$GOBIN_" env GOVERSION)"
GOARCH_="$(env GOROOT="$GR" GOTOOLCHAIN=local "$GOBIN_" env GOARCH)"
{
cat <<EOF
-- AUTO-GENERATED by tools/gen-sha512-kat.sh from tools/kat/sha512/main.go;
-- do not edit by hand.
--
-- Provenance
--   go version   $GOVER
--   GOARCH       $GOARCH_
--   build tags   purego
--   sources      sha256 of each pinned file the generator compiles:
$SHAS
--
-- Every digest was computed by crypto/internal/fips140/sha512 with the
-- generic block function. Message bytes are \`patternByte i\`, except "abc".

EOF
cat "$TMP/table.lean"
} > "$TMP/out.lean"

N="$(sed -n 's/^\/-! The vector table: \([0-9]*\) vectors.*/\1/p' "$TMP/out.lean")"
M="$(sed -n 's/^\/-! The reset vectors: \([0-9]*\) vectors.*/\1/p' "$TMP/out.lean")"
if [[ -n "$OUT" ]]; then
  cp "$TMP/out.lean" "$OUT"
  echo "gen-sha512-kat: wrote $OUT, $N vectors and $M reset vectors ($GOVER, GOROOT $GR)" >&2
else
  cat "$TMP/out.lean"
  echo "gen-sha512-kat: printed $N vectors and $M reset vectors ($GOVER, GOROOT $GR)" >&2
fi
