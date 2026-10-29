#!/usr/bin/env bash
# Print the absolute path of every .go file in the go1.24.7 `purego` build of
# crypto/internal/fips140/... for linux/amd64, minus the checktest helper, one
# per line, in `go list` package order.
#
# Usage: tools/purego-files.sh GOROOT
#
# GOROOT must be the version of record, go1.24.7, identified by the first line
# of $GOROOT/VERSION (exactly go1.24.7) and by the bytes of two pinned sources.
# A different VERSION line (or no VERSION file) exits 1 naming the version
# found; if either pin differs this exits 1 naming both shas. A newer toolchain is never allowed to switch in
# (GOTOOLCHAIN=local).
set -euo pipefail

if [[ $# -ne 1 ]]; then
  echo "usage: tools/purego-files.sh GOROOT" >&2
  exit 2
fi
GR="$1"
GO="$GR/bin/go"
SRC="$GR/src/crypto/internal/fips140"
export GOROOT="$GR" GOTOOLCHAIN=local

# The tree is identified by its VERSION line AND the bytes of two pinned
# sources. The VERSION check comes first, before any `go list`.
want_version="go1.24.7"
if [[ ! -r "$GR/VERSION" ]]; then
  echo "purego-files: $GR/VERSION is missing; need $want_version." >&2
  exit 1
fi
have_version="$(head -n 1 "$GR/VERSION")"
if [[ "$have_version" != "$want_version" ]]; then
  echo "purego-files: $GR is $have_version, not the version of record ($want_version)." >&2
  exit 1
fi

PIN_CT="2ff54c8bc9a2c9279df784a255a64d32d298c16d714deedd0457726487fa7aed"
PIN_XOR="7ee3aa840d46884e788f1fa42fc9d276dd8272fc44f9df3f57bf6467291f13c0"
sha256_of() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -d' ' -f1
  else shasum -a 256 "$1" | cut -d' ' -f1; fi
}
have_ct="$(sha256_of "$SRC/subtle/constant_time.go")"
have_xor="$(sha256_of "$SRC/subtle/xor.go")"
if [[ "$have_ct" != "$PIN_CT" || "$have_xor" != "$PIN_XOR" ]]; then
  echo "purego-files: $GR is not the version of record (go1.24.7)." >&2
  echo "  subtle/constant_time.go  have $have_ct" >&2
  echo "                           want $PIN_CT" >&2
  echo "  subtle/xor.go            have $have_xor" >&2
  echo "                           want $PIN_XOR" >&2
  echo "Pass the GOROOT of a go1.24.7 toolchain as the first argument." >&2
  exit 1
fi

pkgs="$("$GO" list crypto/internal/fips140/...)"
if [[ -z "$pkgs" ]]; then
  echo "purego-files: go list found no crypto/internal/fips140 packages in $GR" >&2
  exit 1
fi
for p in $pkgs; do
  [[ "$p" == */checktest ]] && continue
  GOOS=linux GOARCH=amd64 "$GO" list -tags purego \
    -f '{{range .GoFiles}}{{$.Dir}}/{{.}}{{"\n"}}{{end}}' "$p"
done | grep .
