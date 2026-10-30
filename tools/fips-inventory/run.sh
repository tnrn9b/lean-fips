#!/usr/bin/env bash
# Regenerate the coverage inventory of crypto/internal/fips140.
#
# Usage: tools/fips-inventory/run.sh [GOROOT]
#   GOROOT defaults to `go env GOROOT`. It must be the version of record,
#   go1.24.7: the tree is identified by its VERSION line (exactly go1.24.7)
#   and the two pinned sources; the script refuses any tree that differs.
#
# Writes into tools/fips-inventory/out/ (git-ignored) and prints the report
# that reproduces the figures in the FIPS-140 coverage roadmap. Among its
# outputs is out/phase1-set.tsv, the Phase 1 function set.
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
GR="${1:-$(go env GOROOT)}"
GO="$GR/bin/go"
SRC="$GR/src/crypto/internal/fips140"
OUT="$HERE/out"
export GOROOT="$GR" GOTOOLCHAIN=local   # never let a newer go switch toolchains under us

# The version of record is identified by its VERSION line and the bytes of two
# pinned sources: tools/purego-files.sh checks all three and exits 1 naming
# what it found if any differs.

mkdir -p "$OUT"

# The file set: the purego build for linux/amd64, minus the checktest helper
# (tools/purego-files.sh, which also enforces the pins). Paths here are
# relative to crypto/internal/.
"$HERE/../purego-files.sh" "$GR" > "$OUT/purego-abs.txt"
# Literal prefix strip (bash parameter expansion), not a regex built from $GR.
prefix="$GR/src/crypto/internal/"
: > "$OUT/purego-files.txt"
while IFS= read -r f; do
  if [[ "$f" != "$prefix"* ]]; then
    echo "run.sh: $f is not under $prefix" >&2
    exit 1
  fi
  printf '%s\n' "${f#"$prefix"}" >> "$OUT/purego-files.txt"
done < "$OUT/purego-abs.txt"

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

# The Phase 1 function set: one line per function, `<file below
# crypto/internal/>\t<receiver or ->\t<name>`, sorted. tools/phase1-set.tsv is
# the committed copy; `normalize-go.py --check-scope` holds the manifest to it.
( cd "$OUT" && PYTHONDONTWRITEBYTECODE=1 python3 "$HERE/report.py" --phase1-set ) > "$OUT/phase1-set.tsv"

( cd "$OUT" && PYTHONDONTWRITEBYTECODE=1 python3 "$HERE/report.py" )
