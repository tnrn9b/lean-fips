#!/usr/bin/env bash
# Regenerate the coverage inventory of crypto/internal/fips140.
#
# Usage: tools/fips-inventory/run.sh [GOROOT]
#   GOROOT defaults to `go env GOROOT`. It must be the version of record,
#   go1.24.7: the script refuses any tree whose pinned sources differ.
#
# Writes into tools/fips-inventory/out/ (git-ignored) and prints the report
# that reproduces the figures in the FIPS-140 coverage roadmap.
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
GR="${1:-$(go env GOROOT)}"
GO="$GR/bin/go"
SRC="$GR/src/crypto/internal/fips140"
OUT="$HERE/out"
export GOROOT="$GR" GOTOOLCHAIN=local   # never let a newer go switch toolchains under us

# The same pins tools/gen-kat.sh enforces: the version of record is identified
# by the bytes of its sources, not by `go version`.
PIN_CT="2ff54c8bc9a2c9279df784a255a64d32d298c16d714deedd0457726487fa7aed"
PIN_XOR="7ee3aa840d46884e788f1fa42fc9d276dd8272fc44f9df3f57bf6467291f13c0"
sha256_of() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -d' ' -f1
  else shasum -a 256 "$1" | cut -d' ' -f1; fi
}
have_ct="$(sha256_of "$SRC/subtle/constant_time.go")"
have_xor="$(sha256_of "$SRC/subtle/xor.go")"
if [[ "$have_ct" != "$PIN_CT" || "$have_xor" != "$PIN_XOR" ]]; then
  echo "fips-inventory: $GR is not the version of record (go1.24.7)." >&2
  echo "  subtle/constant_time.go  have $have_ct" >&2
  echo "                           want $PIN_CT" >&2
  echo "  subtle/xor.go            have $have_xor" >&2
  echo "                           want $PIN_XOR" >&2
  echo "Pass the GOROOT of a go1.24.7 toolchain as the first argument." >&2
  exit 1
fi

mkdir -p "$OUT"

# The file set: the purego build for linux/amd64, minus the checktest helper.
for p in $("$GO" list crypto/internal/fips140/...); do
  GOOS=linux GOARCH=amd64 "$GO" list -tags purego \
    -f '{{range .GoFiles}}{{$.ImportPath}}/{{.}}{{"\n"}}{{end}}' "$p"
done | sed 's|^crypto/internal/||' | grep -v checktest | grep . > "$OUT/purego-files.txt"

( cd "$HERE" && "$GO" run . "$SRC" ) > "$OUT/inv.json"
( cd "$HERE" && "$GO" run globals.go "$GR/src/crypto/internal/" "$OUT/purego-files.txt" ) > "$OUT/globals.tsv"

python3 - "$OUT" <<'PY'
import json, os, sys
out = sys.argv[1]
d = json.load(open(os.path.join(out, "inv.json")))
keep = {l.strip() for l in open(os.path.join(out, "purego-files.txt")) if l.strip()}
fns = [f for f in d["functions"] if f"{f['Pkg']}/{f['File']}" in keep and not f["NoBody"]]
json.dump(fns, open(os.path.join(out, "purego.json"), "w"))
PY

( cd "$OUT" && PYTHONDONTWRITEBYTECODE=1 python3 "$HERE/report.py" )
