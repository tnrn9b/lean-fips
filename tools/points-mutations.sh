#!/usr/bin/env bash
# Planted bugs in the edwards25519 point and lookup-table functions, each of
# which the known-answer vectors of Tests/PointsKAT.lean or
# Tests/TablesKAT.lean must catch.
#
# For each bug the script takes the translated function's Go body as the
# normalizer wrote it (the `<prefix>Surface` string in
# GoFips140Lean/Phase1/Edwards25519Src.lean), changes it, translates the
# changed body with the same signature and tables (`Go.loweredProgFn`), puts
# it in place of the original in a scratch copy of the linked program
# `edPointProg`, and runs the vectors of the bug's file against that copy
# with the same harnesses: Tests/PointsKAT.lean for a point function,
# Tests/TablesKAT.lean for a table function (a point vector calls no table
# function, and the table vectors that run `Invert` take a minute and a
# half a run). A bug is caught when at least one vector fails. The vectors
# of both files are first run on the unchanged program, where every one
# must pass, so a failure under a bug is the bug's doing.
#
# The bugs:
#   zz2-late      projP1xP1.Add: `ZZ2.Add(&ZZ2, &ZZ2)` moved after `v.Z.Add`
#   sub-unflipped projP1xP1.Sub: `q.YminusX` and `q.YplusX` in the products
#                 PP and MM back in Add's order
#   set-shallow   Point.Set: `*v = *u` replaced by copying only x and y
#   init-x-only   checkInitialized: testing only `p.x`
#   index-shift   nafLookupTable5.SelectInto: `x/2` replaced by `x>>1`, which
#                 rounds down (x = -1 reads index -1, not 0); for division by
#                 2 this is also division rounding down
#   index-shift-8 the same in nafLookupTable8.SelectInto
#   naf5-add-q    nafLookupTable5.FromP3: adding `q` instead of `q2` = 2·q,
#                 so the table holds q, 2q, 3q, … instead of q, 3q, 5q, …
#   store-dropped nafLookupTable8.SelectInto: the store into `*dest` dropped
#                 (`_ = v.points[x/2]`), so the index is still read and
#                 bounds-checked but `dest` is left unchanged
#   naf8-short    nafLookupTable8.FromP3: one fewer iteration (`i < 62`), so
#                 the last element is not written
#
# Nothing is written in the repository: the changed programs live in a
# temporary directory. Requires the library built (the script builds
# GoFips140Lean.Phase1.PointHarness, which the vectors need) and
# Tests/PointsKAT.lean and Tests/TablesKAT.lean current
# (tools/gen-points-kat.sh --check, tools/gen-tables-kat.sh --check).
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

# (name, program key, Src prefix, old text, new text, vector set); the texts
# are as they appear inside the Lean string literal, so "\n" is backslash, n.
BUGS = [
    ("zz2-late", "projP1xP1.Add", "projP1xP1Add",
     r"ZZ2.Add(&ZZ2, &ZZ2);\n\nv.X.Subtract(&PP, &MM);\nv.Y.Add(&PP, &MM);\nv.Z.Add(&ZZ2, &TT2d);",
     r"v.X.Subtract(&PP, &MM);\nv.Y.Add(&PP, &MM);\nv.Z.Add(&ZZ2, &TT2d);\nZZ2.Add(&ZZ2, &ZZ2);",
     "points"),
    ("sub-unflipped", "projP1xP1.Sub", "projP1xP1Sub",
     r"PP.Multiply(&YplusX, &q.YminusX);\nMM.Multiply(&YminusX, &q.YplusX);",
     r"PP.Multiply(&YplusX, &q.YplusX);\nMM.Multiply(&YminusX, &q.YminusX);",
     "points"),
    ("set-shallow", "Point.Set", "pointSet",
     r"*v = *u;",
     r"v.x = u.x;\nv.y = u.y;",
     "points"),
    ("init-x-only", "checkInitialized", "checkInitialized",
     r"if p.x == (Element{}) && p.y == (Element{}) {",
     r"if p.x == (Element{}) {",
     "points"),
    ("index-shift", "nafLookupTable5.SelectInto", "nafLookupTable5SelectInto",
     r"*dest = v.points[x/2]",
     r"*dest = v.points[x>>1]",
     "tables"),
    ("index-shift-8", "nafLookupTable8.SelectInto", "nafLookupTable8SelectInto",
     r"*dest = v.points[x/2]",
     r"*dest = v.points[x>>1]",
     "tables"),
    ("naf5-add-q", "nafLookupTable5.FromP3", "nafLookupTable5FromP3",
     r"tmpP1xP1.Add(&q2, &v.points[i])",
     r"tmpP1xP1.Add(q, &v.points[i])",
     "tables"),
    ("store-dropped", "nafLookupTable8.SelectInto", "nafLookupTable8SelectInto",
     r"*dest = v.points[x/2]",
     r"_ = v.points[x/2]",
     "tables"),
    ("naf8-short", "nafLookupTable8.FromP3", "nafLookupTable8FromP3",
     r"for i := 0; i < 63; i++ {",
     r"for i := 0; i < 62; i++ {",
     "tables"),
]

# The vectors of a known-answer file: everything before the kernel subset's
# checks (the no-`Invert` guard and the theorem), each `#guard P` (with its
# indented continuation lines) after its `-- id: …` line turned into a check
# that prints the id, the program renamed.
def vectors(path, kernel, ns):
    kat = open(f"{root}/{path}").read()
    head, sep, _ = kat.partition(f"-- None of the vectors `{kernel}` checks")
    assert sep, f"no kernel subset in {path}"
    head = head.split(f"namespace {ns}\n", 1)[1]
    lines, out, last_id, n, i = head.split("\n"), [], None, 0, 0
    while i < len(lines):
        ln = lines[i]
        m = re.match(r"^-- (\S+/\d+): ", ln)
        if m:
            last_id = m.group(1)
        if ln.startswith("#guard "):
            assert last_id, f"{path}: a vector without an id"
            prop = ln[len("#guard "):]
            while i + 1 < len(lines) and lines[i + 1].startswith("  "):
                i += 1
                prop += "\n" + lines[i]
            assert "edPointProg" in prop
            prop = prop.replace("edPointProg", "mutProg")
            out.append(f'#eval IO.println (if decide ({prop}) then "PASS {last_id}" else "FAIL {last_id}")')
            last_id, n = None, n + 1
        else:
            out.append(ln)
        i += 1
    return "\n".join(out), n

SETS = {
    "points": vectors("Tests/PointsKAT.lean", "points_kat_kernel", "Tests.PointsKAT"),
    "tables": vectors("Tests/TablesKAT.lean", "tables_kat_kernel", "Tests.TablesKAT"),
}
for k, (_, n) in SETS.items():
    open(f"{tmp}/count.{k}", "w").write(f"{n}\n")

def surface(prefix):
    m = re.search(r"^def " + re.escape(prefix) + r'Surface : List Go.Surface.SStmt :=\n  fromExternal go "((?:[^"\\]|\\.)*)"$', src, re.M)
    assert m, f"no {prefix}Surface"
    return m.group(1)

PRE = """import GoFips140Lean.Phase1.PointHarness

open Go Go.Phase1.Edwards25519 Go.Phase1.Points

namespace PointsMutation
"""
def write(name, prog_def, sets):
    body = "".join(f"\nnamespace V{k}\n{SETS[k][0]}\nend V{k}\n" for k in sets)
    open(f"{tmp}/{name}.lean", "w").write(PRE + prog_def + body + "\nend PointsMutation\n")

write("baseline", "def mutProg : Program := edPointProg\n", ["points", "tables"])
names = []
for name, key, prefix, old, new, vset in BUGS:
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
""", [vset])
    names.append(f"{name} {vset}")
open(f"{tmp}/names", "w").write("\n".join(names) + "\n")
PY

NP="$(cat "$TMP/count.points")"
NT="$(cat "$TMP/count.tables")"
run() {
  lake env lean "$TMP/$1.lean" > "$TMP/$1.out" 2>&1 || {
    cat "$TMP/$1.out" >&2; echo "points-mutations: $1 did not elaborate" >&2; exit 1; }
}

run baseline
N=$((NP + NT))
PASS="$(grep -c '^PASS ' "$TMP/baseline.out" || true)"
FAIL="$(grep -c '^FAIL ' "$TMP/baseline.out" || true)"
if [[ "$PASS" != "$N" || "$FAIL" != 0 ]]; then
  grep '^FAIL ' "$TMP/baseline.out" >&2 || true
  echo "points-mutations: the unchanged program passes $PASS of $N vectors" >&2
  exit 1
fi
echo "points-mutations: unchanged program: all $N vectors pass ($NP point, $NT table)"

BAD=0
while read -r name vset; do
  if [[ "$vset" == points ]]; then N="$NP"; else N="$NT"; fi
  run "$name"
  grep -qx CHANGED "$TMP/$name.out" || {
    echo "points-mutations: $name did not change the translation" >&2; exit 1; }
  P="$(grep -c '^PASS ' "$TMP/$name.out" || true)"
  F="$(grep -c '^FAIL ' "$TMP/$name.out" || true)"
  [[ "$((P + F))" == "$N" ]] || { echo "points-mutations: $name ran $((P + F)) of $N vectors" >&2; exit 1; }
  BY="$(grep '^FAIL ' "$TMP/$name.out" | sed 's/^FAIL //; s/\/[0-9]*$//' | sort | uniq -c \
        | awk '{ printf "%s%s %d", (NR > 1 ? ", " : ""), $2, $1 }')"
  if [[ "$F" -gt 0 ]]; then
    printf 'points-mutations: %-14s caught: %3d of %d %s vectors fail (%s)\n' "$name" "$F" "$N" "${vset%s}" "$BY"
  else
    printf 'points-mutations: %-14s NOT CAUGHT: every %s vector passes\n' "$name" "${vset%s}" >&2
    BAD=1
  fi
done < "$TMP/names"

if [[ "$BAD" != 0 ]]; then
  echo "points-mutations: FAIL: a planted bug was not caught" >&2
  exit 1
fi
echo "points-mutations: PASS: every planted bug is caught"
