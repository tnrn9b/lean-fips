#!/usr/bin/env bash
# Planted bugs in the nistec point functions, each of which the known-answer
# vectors of Tests/NistecKAT.lean, or the package-variable check of
# Tests/NistecVars.lean, must catch.
#
# For a bug in a function, the script takes the translated function's Go
# body as the normalizer wrote it (the `<prefix>Surface` string in
# GoFips140Lean/Phase1/NistecSrc.lean), changes it, translates the changed
# body with the same signature and tables (`Go.loweredProgFn`), puts it in
# place of the original in a scratch copy of the curve's linked program, and
# runs that curve's vectors of Tests/NistecKAT.lean against the copy with
# the same harnesses. A bug is caught when at least one vector fails.
#
# For the wrong byte in a limb of `_p256B`, the script changes one byte of
# one limb literal of `p256BLimbs` (GoFips140Lean/Phase1/NistecVars.lean)
# and runs the package-variable check on it: `P256Element.Bytes` of the
# changed cell, run in the program, must give the bytes the normalizer copied
# from p256.go (as Tests/NistecVars.lean checks the real limbs). It is
# caught when that check fails; the script also reports how many P-256
# vectors fail with the changed b.
#
# The vectors of every curve are first run on the unchanged programs, where
# every one must pass, and the check on the unchanged limbs must hold, so a
# failure under a bug is the bug's doing.
#
# The bugs:
#   add-swap        P256Point.Add: `y3.Sub(x3, y3)` written `y3.Sub(y3, x3)`,
#                   two terms swapped
#   affine-select   P256Point.AddAffine: the arguments of the three final
#                   `Select` calls reversed, `q.x.Select(x3, &p1.x, infinity)`
#   square-loop     nistecP256Square (Go's p256Square): the loop from 0, not 1,
#                   one squaring too many
#   projective-z    p256AffinePoint.Projective: `pp.z.One()` dropped, so z
#                   stays zero
#   new-shared      NewP384Point: x and z the same new Element
#   b-byte          _p256B: one byte of one limb literal changed
#   sqrt-unchecked  p521Sqrt: the check `square.Equal(x) != 1` dropped, so a
#                   non-square gives `true` and changes `e`
#
# Nothing is written in the repository: the changed programs live in a
# temporary directory. Requires the library built (the script builds
# GoFips140Lean.Phase1.NistecHarness, which the vectors need) and
# Tests/NistecKAT.lean current (tools/gen-nistec-kat.sh --check). Every Lean
# step runs one at a time.
#
# Usage:  tools/nistec-mutations.sh
set -eu
cd "$(dirname "$0")/.." || exit 1
ROOT="$(pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT INT TERM

lake build GoFips140Lean.Phase1.NistecHarness > "$TMP/build.log" 2>&1 \
  || { cat "$TMP/build.log" >&2; echo "nistec-mutations: build failed" >&2; exit 1; }

# Write one scratch Lean file per run: the baseline, then each bug.
python3 - "$ROOT" "$TMP" <<'PY'
import re, sys
root, tmp = sys.argv[1], sys.argv[2]
src = open(f"{root}/GoFips140Lean/Phase1/NistecSrc.lean").read()
varsrc = open(f"{root}/GoFips140Lean/Phase1/NistecVars.lean").read()

# (name, curve, program key, Src prefix, old text, new text); the texts are
# as they appear inside the Lean string literal, so "\n" is backslash, n.
BUGS = [
    ("add-swap", "256", "P256Point.Add", "p256PointAdd",
     r"y3.Sub(x3, y3);",
     r"y3.Sub(y3, x3);"),
    ("affine-select", "256", "P256Point.AddAffine", "p256PointAddAffine",
     r"q.x.Select(&p1.x, x3, infinity);\nq.y.Select(&p1.y, y3, infinity);\nq.z.Select(&p1.z, z3, infinity);",
     r"q.x.Select(x3, &p1.x, infinity);\nq.y.Select(y3, &p1.y, infinity);\nq.z.Select(z3, &p1.z, infinity);"),
    ("square-loop", "256", "nistecP256Square", "nistecP256Square",
     r"for i := 1; i < n; i++ {",
     r"for i := 0; i < n; i++ {"),
    ("projective-z", "256", "p256AffinePoint.Projective", "p256AffinePointProjective",
     r"pp := &P256Point{x: p.x, y: p.y};\npp.z.One();\nreturn pp",
     r"pp := &P256Point{x: p.x, y: p.y};\nreturn pp"),
    ("new-shared", "384", "NewP384Point", "newP384Point",
     r"return &P384Point{\n    x: new(P384Element),\n    y: new(P384Element).One(),\n    z: new(P384Element),\n}",
     r"c := new(P384Element);\nreturn &P384Point{\n    x: c,\n    y: new(P384Element).One(),\n    z: c,\n}"),
    ("sqrt-unchecked", "521", "p521Sqrt", "p521Sqrt",
     r"if square.Equal(x) != 1 {\n    return false\n};\n",
     r""),
]

# The vectors of Tests/NistecKAT.lean, by curve: everything before the
# kernel subset, each `#guard P` after its `-- id: …` line turned into a
# check that prints the id. The operand definitions are kept for every
# curve; the vectors of other curves are left out.
kat = open(f"{root}/Tests/NistecKAT.lean").read()
head, sep, _ = kat.partition("/-! ## The kernel subset -/")
assert sep, "no kernel subset in Tests/NistecKAT.lean"
head = head.split("namespace Tests.NistecKAT\n", 1)[1]

def vectors(curves, prog_sub, cv_sub=None):
    lines, out, last_id, n = head.split("\n"), [], None, 0
    for ln in lines:
        m = re.match(r"^-- (\S+/\d+): ", ln)
        if m:
            last_id = m.group(1)
        if ln.startswith("#guard "):
            assert last_id, "a vector without an id"
            prop = ln[len("#guard "):]
            c = re.search(r"\bp(224|256|384|521)Prog\b", prop).group(1)
            if c in curves:
                if c in prog_sub:
                    prop = re.sub(rf"\bp{c}Prog\b", prog_sub[c], prop)
                if cv_sub and c in cv_sub:
                    prop = re.sub(rf"\bc{c}\b", cv_sub[c], prop)
                out.append(f'#eval IO.println (if decide ({prop}) then "PASS {last_id}" else "FAIL {last_id}")')
                n += 1
            last_id = None
        else:
            out.append(ln)
    return "\n".join(out), n

def surface(prefix):
    m = re.search(r"^def " + re.escape(prefix) + r'Surface : List Go.Surface.SStmt :=\n  fromExternal go "((?:[^"\\]|\\.)*)"$', src, re.M)
    assert m, f"no {prefix}Surface"
    return m.group(1)

PRE = """import GoFips140Lean.Phase1.NistecHarness

open Go Go.Phase1 Go.Phase1.Nistec

namespace NistecMutation
"""
def write(name, defs, body):
    open(f"{tmp}/{name}.lean", "w").write(PRE + defs + "\nnamespace V\n" + body + "\nend V\n\nend NistecMutation\n")

# The package-variable check for P-256, on limbs `l`: the facts
# Tests/NistecVars.lean checks for `_p256B`.
def bcheck(limbs):
    return f"""
/-- Limbs for `_p256B`. -/
def mutLimbs : Vector UInt64 4 := {limbs}

/-- The package variables with those limbs. -/
def mutVars : List (String × GoValue) := [("_p256B", NistecFiat.elementValue mutLimbs)]

#eval IO.println (if (runNistec p256Prog mutVars "p256B" []).map Prod.fst == some (some (.hptr 0 [])) &&
    elementBytesAt p256Prog mutVars "P256Element" [] 0 == some Src.nistecP256Link_p256BBytes
  then "VARS PASS" else "VARS FAIL")
"""

m = re.search(r"^def p256BLimbs : Vector UInt64 4 :=\n  #v\[([0-9, ]+)\]$", varsrc, re.M)
assert m, "no p256BLimbs"
limbs = [int(x) for x in m.group(1).split(",")]
orig = "#v[" + ", ".join(str(x) for x in limbs) + "]"
bad = list(limbs)
bad[1] ^= 0xff << 8          # the second byte of limb 1, every bit flipped
assert bad != limbs
badL = "#v[" + ", ".join(str(x) for x in bad) + "]"

names = []
counts = {}
# Baseline: every vector of every curve on the unchanged programs, and the
# package-variable check on the real limbs.
body, n = vectors({"224", "256", "384", "521"}, {})
counts["baseline"] = n
write("baseline", bcheck(orig), body)

for name, c, key, prefix, old, new in BUGS:
    body0 = surface(prefix)
    assert body0.count(old) == 1, f"{name}: the text to change is not in {prefix}Surface exactly once"
    changed = body0.replace(old, new)
    vb, n = vectors({c}, {c: "mutProg"})
    counts[name] = n
    write(name, f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- `{key}` with the planted bug `{name}`, translated as the original is. -/
def mutFn : Go.GoFunc :=
  Go.loweredProgFn Src.nistecP{c}LinkPkg Src.nistecP{c}LinkTypeTable Src.nistecP{c}LinkSigTable
    Src.{prefix}Sig (fromExternal go "{changed}") (by decide +kernel)

/-- `p{c}Prog` with `{key}` replaced. -/
def mutProg : Program := p{c}Prog.map fun (k, f) => if k == "{key}" then (k, mutFn) else (k, f)

#eval IO.println (if decide (mutFn.params = Src.{prefix}Fn.params) && decide (mutFn.body ≠ Src.{prefix}Fn.body)
    && (mutProg.map Prod.fst == p{c}Prog.map Prod.fst) && (p{c}Prog.lookup "{key}").isSome
  then "CHANGED" else "UNCHANGED")
""", vb)
    names.append(name)

# The wrong byte in `_p256B`: the check on the changed limbs, and the P-256
# vectors run with them.
vb, n = vectors({"256"}, {}, {"256": "mutCv"})
counts["b-byte"] = n
write("b-byte", bcheck(badL) + """
/-- P-256 with the changed `_p256B`. -/
def mutCv : NCurve := { c256 with vars := mutVars }

#eval IO.println (if mutVars != p256Vars then "CHANGED" else "UNCHANGED")
""", vb)
names.append("b-byte")

open(f"{tmp}/names", "w").write("\n".join(names) + "\n")
open(f"{tmp}/counts", "w").write("".join(f"{k} {v}\n" for k, v in counts.items()))
PY

count_of() { awk -v k="$1" '$1 == k { print $2 }' "$TMP/counts"; }
run() {
  lake env lean "$TMP/$1.lean" > "$TMP/$1.out" 2>&1 || {
    cat "$TMP/$1.out" >&2; echo "nistec-mutations: $1 did not elaborate" >&2; exit 1; }
}

run baseline
N="$(count_of baseline)"
PASS="$(grep -c '^PASS ' "$TMP/baseline.out" || true)"
FAIL="$(grep -c '^FAIL ' "$TMP/baseline.out" || true)"
if [[ "$PASS" != "$N" || "$FAIL" != 0 ]]; then
  grep '^FAIL ' "$TMP/baseline.out" >&2 || true
  echo "nistec-mutations: the unchanged programs pass $PASS of $N vectors" >&2
  exit 1
fi
grep -qx 'VARS PASS' "$TMP/baseline.out" || {
  echo "nistec-mutations: the package-variable check fails on the real limbs" >&2; exit 1; }
echo "nistec-mutations: unchanged programs: all $N vectors pass, and the check of _p256B holds"

BAD=0
while read -r name; do
  N="$(count_of "$name")"
  run "$name"
  grep -qx CHANGED "$TMP/$name.out" || {
    echo "nistec-mutations: $name did not change the translation" >&2; exit 1; }
  P="$(grep -c '^PASS ' "$TMP/$name.out" || true)"
  F="$(grep -c '^FAIL ' "$TMP/$name.out" || true)"
  [[ "$((P + F))" == "$N" ]] || { echo "nistec-mutations: $name ran $((P + F)) of $N vectors" >&2; exit 1; }
  BY="$(grep '^FAIL ' "$TMP/$name.out" | sed 's/^FAIL //; s/\/[0-9]*$//' | sort | uniq -c \
        | awk '{ printf "%s%s %d", (NR > 1 ? ", " : ""), $2, $1 }')"
  if [[ "$name" == b-byte ]]; then
    if grep -qx 'VARS FAIL' "$TMP/$name.out"; then
      printf 'nistec-mutations: %-15s caught by the package-variable check; %d of %d P-256 vectors fail too (%s)\n' \
        "$name" "$F" "$N" "$BY"
    else
      printf 'nistec-mutations: %-15s NOT CAUGHT: the package-variable check holds\n' "$name" >&2
      BAD=1
    fi
  elif [[ "$F" -gt 0 ]]; then
    printf 'nistec-mutations: %-15s caught: %3d of %d vectors of its curve fail (%s)\n' "$name" "$F" "$N" "$BY"
  else
    printf 'nistec-mutations: %-15s NOT CAUGHT: every vector of its curve passes\n' "$name" >&2
    BAD=1
  fi
done < "$TMP/names"

if [[ "$BAD" != 0 ]]; then
  echo "nistec-mutations: FAIL: a planted bug was not caught" >&2
  exit 1
fi
echo "nistec-mutations: PASS: every planted bug is caught"
