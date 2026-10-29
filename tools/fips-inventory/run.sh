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

# The version of record is identified by the bytes of its sources, not by
# `go version`: tools/purego-files.sh checks both pins below and exits 1
# naming the shas if they differ.

mkdir -p "$OUT"

# The file set: the purego build for linux/amd64, minus the checktest helper
# (tools/purego-files.sh, which also enforces the pins). Paths here are
# relative to crypto/internal/.
"$HERE/../purego-files.sh" "$GR" > "$OUT/purego-abs.txt"
sed "s|^$GR/src/crypto/internal/||" "$OUT/purego-abs.txt" > "$OUT/purego-files.txt"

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
