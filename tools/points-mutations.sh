#!/usr/bin/env bash
# Planted bugs in the edwards25519 point functions, each of which the
# known-answer vectors of Tests/PointsKAT.lean must catch.
#
# For each bug the script takes the translated function's Go body as the
# normalizer wrote it (the `<prefix>Surface` string in
# GoFips140Lean/Phase1/Edwards25519Src.lean), changes it, translates the
# changed body with the same signature and tables (`Go.loweredProgFn`), puts
# it in place of the original in a scratch copy of the linked program
# `edPointProg`, and runs every vector of Tests/PointsKAT.lean against that
# copy with the same harnesses. A bug is caught when at least one vector
# fails. The vectors are first run on the unchanged program, where every one
# must pass, so a failure under a bug is the bug's doing.
#
# The bugs:
#   zz2-late      projP1xP1.Add: `ZZ2.Add(&ZZ2, &ZZ2)` moved after `v.Z.Add`
#   sub-unflipped projP1xP1.Sub: `q.YminusX` and `q.YplusX` in the products
#                 PP and MM back in Add's order
#   set-shallow   Point.Set: `*v = *u` replaced by copying only x and y
#   init-x-only   checkInitialized: testing only `p.x`
#
# Nothing is written in the repository: the changed programs live in a
# temporary directory. Requires the library built (the script builds
# GoFips140Lean.Phase1.PointHarness, which the vectors need) and
# Tests/PointsKAT.lean current (tools/gen-points-kat.sh --check).
#
# Usage:  tools/points-mutations.sh
set -eu
cd "$(dirname "$0")/.." || exit 1
ROOT="$(pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT INT TERM

lake build GoFips140Lean.Phase1.PointHarness > "$TMP/build.log" 2>&1 \
  || { cat "$TMP/build.log" >&2; echo "points-mutations: build failed" >&2; exit 1; }

# Write one scratch Lean file per run: the baseline, then each bug.
python3 - "$ROOT" "$TMP" <<'PY'
import re, sys
root, tmp = sys.argv[1], sys.argv[2]
src = open(f"{root}/GoFips140Lean/Phase1/Edwards25519Src.lean").read()
kat = open(f"{root}/Tests/PointsKAT.lean").read()

# (name, program key, Src prefix, old text, new text); the texts are as
# they appear inside the Lean string literal, so "\n" is backslash, n.
BUGS = [
    ("zz2-late", "projP1xP1.Add", "projP1xP1Add",
     r"ZZ2.Add(&ZZ2, &ZZ2);\n\nv.X.Subtract(&PP, &MM);\nv.Y.Add(&PP, &MM);\nv.Z.Add(&ZZ2, &TT2d);",
     r"v.X.Subtract(&PP, &MM);\nv.Y.Add(&PP, &MM);\nv.Z.Add(&ZZ2, &TT2d);\nZZ2.Add(&ZZ2, &ZZ2);"),
    ("sub-unflipped", "projP1xP1.Sub", "projP1xP1Sub",
     r"PP.Multiply(&YplusX, &q.YminusX);\nMM.Multiply(&YminusX, &q.YplusX);",
     r"PP.Multiply(&YplusX, &q.YplusX);\nMM.Multiply(&YminusX, &q.YminusX);"),
    ("set-shallow", "Point.Set", "pointSet",
     r"*v = *u;",
     r"v.x = u.x;\nv.y = u.y;"),
    ("init-x-only", "checkInitialized", "checkInitialized",
     r"if p.x == (Element{}) && p.y == (Element{}) {",
     r"if p.x == (Element{}) {"),
]

# The vectors: everything of Tests/PointsKAT.lean before the kernel subset's
# checks (the no-`Invert` guard and the theorem), each `#guard P` after its
# `-- id: …` line turned into a check that prints the id, the program renamed.
head, sep, _ = kat.partition("-- None of the vectors `points_kat_kernel` checks")
assert sep, "no kernel subset in Tests/PointsKAT.lean"
head = head.split("namespace Tests.PointsKAT\n", 1)[1]
lines, out, last_id, n = head.split("\n"), [], None, 0
for ln in lines:
    m = re.match(r"^-- (\S+/\d+): ", ln)
    if m:
        last_id = m.group(1)
    if ln.startswith("#guard "):
        assert last_id, "a vector without an id"
        prop = ln[len("#guard "):]
        assert "edPointProg" in prop
        prop = prop.replace("edPointProg", "mutProg")
        out.append(f'#eval IO.println (if decide ({prop}) then "PASS {last_id}" else "FAIL {last_id}")')
        last_id, n = None, n + 1
    else:
        out.append(ln)
vectors = "\n".join(out)
open(f"{tmp}/count", "w").write(f"{n}\n")

def surface(prefix):
    m = re.search(r"^def " + re.escape(prefix) + r'Surface : List Go.Surface.SStmt :=\n  fromExternal go "((?:[^"\\]|\\.)*)"$', src, re.M)
    assert m, f"no {prefix}Surface"
    return m.group(1)

PRE = """import GoFips140Lean.Phase1.PointHarness

open Go Go.Phase1.Edwards25519 Go.Phase1.Points

namespace PointsMutation
"""
def write(name, prog_def):
    open(f"{tmp}/{name}.lean", "w").write(PRE + prog_def + "\n" + vectors + "\nend PointsMutation\n")

write("baseline", "def mutProg : Program := edPointProg\n")
names = []
for name, key, prefix, old, new in BUGS:
    body = surface(prefix)
    assert body.count(old) == 1, f"{name}: the text to change is not in {prefix}Surface exactly once"
    body = body.replace(old, new)
    write(name, f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- `{key}` with the planted bug `{name}`, translated as the original is. -/
def mutFn : Go.GoFunc :=
  Go.loweredProgFn Src.edwards25519LinkPkg Src.edwards25519LinkTypeTable Src.edwards25519LinkSigTable
    Src.{prefix}Sig (fromExternal go "{body}") (by decide +kernel)

/-- `edPointProg` with `{key}` replaced. -/
def mutProg : Program := edPointProg.map fun (k, f) => if k == "{key}" then (k, mutFn) else (k, f)

#eval IO.println (if decide (mutFn.params = Src.{prefix}Fn.params) && decide (mutFn.body ≠ Src.{prefix}Fn.body)
    && (mutProg.map Prod.fst == edPointProg.map Prod.fst) then "CHANGED" else "UNCHANGED")
""")
    names.append(name)
open(f"{tmp}/names", "w").write("\n".join(names) + "\n")
PY

N="$(cat "$TMP/count")"
run() {
  lake env lean "$TMP/$1.lean" > "$TMP/$1.out" 2>&1 || {
    cat "$TMP/$1.out" >&2; echo "points-mutations: $1 did not elaborate" >&2; exit 1; }
}

run baseline
PASS="$(grep -c '^PASS ' "$TMP/baseline.out" || true)"
FAIL="$(grep -c '^FAIL ' "$TMP/baseline.out" || true)"
if [[ "$PASS" != "$N" || "$FAIL" != 0 ]]; then
  grep '^FAIL ' "$TMP/baseline.out" >&2 || true
  echo "points-mutations: the unchanged program passes $PASS of $N vectors" >&2
  exit 1
fi
echo "points-mutations: unchanged program: all $N vectors pass"

BAD=0
while read -r name; do
  run "$name"
  grep -qx CHANGED "$TMP/$name.out" || {
    echo "points-mutations: $name did not change the translation" >&2; exit 1; }
  P="$(grep -c '^PASS ' "$TMP/$name.out" || true)"
  F="$(grep -c '^FAIL ' "$TMP/$name.out" || true)"
  [[ "$((P + F))" == "$N" ]] || { echo "points-mutations: $name ran $((P + F)) of $N vectors" >&2; exit 1; }
  BY="$(grep '^FAIL ' "$TMP/$name.out" | sed 's/^FAIL //; s/\/[0-9]*$//' | sort | uniq -c \
        | awk '{ printf "%s%s %d", (NR > 1 ? ", " : ""), $2, $1 }')"
  if [[ "$F" -gt 0 ]]; then
    printf 'points-mutations: %-14s caught: %3d of %d vectors fail (%s)\n' "$name" "$F" "$N" "$BY"
  else
    printf 'points-mutations: %-14s NOT CAUGHT: every vector passes\n' "$name" >&2
    BAD=1
  fi
done < "$TMP/names"

if [[ "$BAD" != 0 ]]; then
  echo "points-mutations: FAIL: a planted bug was not caught" >&2
  exit 1
fi
echo "points-mutations: PASS: every planted bug is caught"
