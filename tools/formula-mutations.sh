#!/usr/bin/env bash
# Planted bugs in the specification of the nistec point functions, in the
# statements about them, in the P-521 field multiply they rest on, and in the
# certificates that the four NIST primes are prime and their cubics have no
# root, each of which a proof, and a second check, must catch; and in the
# point calls from any state, which their guards must catch.
#
# Each bug but the point-call bugs is checked twice.
#
# 1. The build. The bug is planted in a copy of the repository, made with
#    its build directory (copy-on-write where the file system allows it), and
#    the module it breaks is elaborated there. It is caught when that run
#    reports an error inside the declaration the bug is expected to break
#    (below), or in the guard just before it; a failure anywhere else counts
#    as not caught. The files are then restored from the repository, so each
#    bug is planted alone. The repository itself is never written.
#
#    Two ways of running the module:
#    - `lake build M`, for the bugs in the specification's algorithms and in
#      P-256's `select_correct`, whose proofs (`grind`, tactics) are not
#      decisions;
#    - for the P-521 bugs, the changed b of `c256` and `c521`, the
#      certificate bugs and the point-call bugs, `lake env lean -M 6000` on
#      the module's file cut off after the expected declaration (any module
#      the bug is planted in rebuilt first with `lake build`). Lean goes on
#      elaborating after a failing `#guard`, so a later `kernel_rfl` or
#      `decide` would be handed a false claim, and one such check has been
#      measured past 7 GB.
#      Cutting the file keeps every later declaration out of the run; where
#      the declaration is a `kernel_rfl` or a `by decide` behind its guard,
#      the cut is before it, so the false check is never run. `-M 6000` caps
#      Lean's memory at 6 GB in any case.
#
# 2. A second check (for the certificate bugs, the generator's own Python
#    checker, independent of Lean but not of the generator):
#    - the known answers of the point functions (the bugs in the
#      specification and in the curves' b, and `select-flip`): the check of
#      Tests/NistecFormulas.lean (the section `Tests.NistecFormulas.Agree`:
#      the decoded specification against the 157 vectors of
#      Tests/NistecKAT.lean, through Tests/NistecFormulaKAT.lean) is copied
#      into a scratch file with the same bug, and run. It is caught when at
#      least one of the 110 vectors in the table disagrees. The scratch file
#      holds its own copy of the algorithms of GoFips140Lean/Spec/RCB.lean
#      (everything before the closed forms), so a bug in an algorithm needs
#      none of the proofs that it breaks;
#    - the known answers of the P-521 field (`p521-row-op`): the 16 P-521
#      `Mul` and `Square` vectors of Tests/FiatKAT.lean, run on a scratch
#      copy of the shallow reference GoFips140Lean/Phase1/P521Ref.lean with
#      the same bug. It is caught when at least one disagrees;
#    - the generator (`p521-cut`): no known answer reads the generated row
#      pieces, so the second check is tools/gen-p521-rows.py. It is caught
#      when `--check` refuses the block with the moved cut, and the generator
#      with its cut moved refuses the source;
#    - the certificates (`p256-witness`, `p384-drop`, `p521-root-b`,
#      `p224-bezout`): the Python checks of tools/gen-certs.py (`check_prime`,
#      `check_root`, the conditions the kernel checks, written again), loaded
#      from the generator and run on the certificate built from
#      tools/certs/*.json with the same bug. It is caught when they accept
#      the unchanged certificate and reject the planted one.
#    - the point-call bugs (`fresh-base`, `p256-add-double`, `p384-no-disj`)
#      have no second check: what catches them is the guards themselves, and
#      instead the run must report no error but failing `#guard`s (each error
#      a `did not evaluate to true`), all between the first and the last line
#      of the guards, and must end as Lean ends on errors (exit 1, with no
#      sign of the memory cap, a kill or a watchdog in its output).
#
# The unchanged copy and the unchanged scratch files come first: the modules
# must build or elaborate, every vector must agree and the generator must
# pass, so a failure under a bug is the bug's doing.
#
# The bugs:
#   add-op      rcbAddWith (Algorithm 4): step 8, `t3 ← t3 − t4`, an addition
#   mixed-op    rcbAddMixedWith (Algorithm 5): step 13, `X3 ← Y3 − Z3`, an
#               addition
#   double-op   rcbDoubleWith (Algorithm 6): step 9, `Y3 ← Y3 − Z3`, an
#               addition
#   c256-b      c256 (GoFips140Lean/Spec/Curve.lean): the last hex digit of b
#               changed, 0x…604b to 0x…604c
#   c521-b      c521 (GoFips140Lean/Spec/Curve.lean): the last hex digit of b
#               changed, 0x…3f00 to 0x…3f01
#   select-flip the condition of `Select`, `if c = 1` read as `if c = 0`: in
#               the statement of P-256's `select_correct`
#               (GoFips140Lean/Gate/P256Points.lean) for the build, and in the
#               check's `Select` clause for the known answers
#   p521-row-op one operation swapped in one row of the P-521 shallow
#               reference: in `p521MulRow0`
#               (GoFips140Lean/Phase1/P521Ref.lean), the addition
#               `(x30, x31) := add64 x25 x22 x29` a subtraction
#   p521-cut    the generator's row cut moved by one statement: row 0 of
#               `p521Mul` cut one statement early, so its last addition opens
#               row 1. For the build, the block of
#               GoFips140Lean/Gate/P521MulRows.lean with that cut (row 0's
#               last statement moved to row 1, and the slices and lengths in
#               the guards moved with it); for the generator, its row-0 length
#               set to 141 and its tail to 57
#   p256-witness
#               P-256's Pocklington certificate
#               (GoFips140Lean/Generated/Certs.lean) with the witness of p
#               lowered from 6 to 5 (`--emit` picks the least witness that
#               meets every condition, so 5 fails one)
#   p384-drop   P-384's Pocklington certificate with the 101-digit prime
#               factor of p - 1 (and its own certificate) dropped, so the
#               product F of the listed factors has F * F < p
#   p521-root-b the b of P-521's no-root check (GoFips140Lean/Gate/Group.lean)
#               changed to b + 1, with the certificate unchanged
#   p224-bezout P-224's no-root certificate (Certs.lean) with its Bezout
#               coefficient a0 one more
#   fresh-base  the relocation of a run that makes a cell (Tests/Compose.lean,
#               `ρA`) with its first fresh real cell one past the real heap's
#               end, where the cells a run makes land
#   p256-add-double
#               P-256's `Add` stub (GoFips140Lean/Gate/P256PointAny.lean,
#               `addF`) answering with `doubleL P1` in the receiver, not
#               `addL P1 P2`
#   p384-no-disj
#               P-384's stubs (GoFips140Lean/Gate/P384PointAny.lean) built on
#               a copy of `pointStub` whose checks leave out the disjointness
#               of the roots (the points, their coordinate cells, the b cell)
#
# The declarations expected to break: for a bug in an algorithm its closed
# form in GoFips140Lean/Spec/RCB.lean (`rcbAdd_closed`, `rcbAddMixed_closed`,
# `rcbDouble_closed`); for a changed b, `c256.b_ok` or `c521.b_ok`, or the
# guard just before it, in GoFips140Lean/Spec/Curve.lean; for the flipped
# condition, `select_correct` in GoFips140Lean/Gate/P256Points.lean; for the
# swapped operation, `row0_eq` in GoFips140Lean/Gate/P521Rows.lean; for the
# moved cut, the guards of `mulRow0_lit` in GoFips140Lean/Gate/P521MulRows.lean;
# for a certificate bug, the guard before the theorem that checks it in
# GoFips140Lean/Gate/Group.lean (`c256_prime`, `c384_prime`, `c521_noRoot`,
# `c224_noRoot`), cut off before that theorem's `decide +kernel`. The
# point-call bugs break guards, not a declaration: for `fresh-base`, the
# guards of the relocation of Tests/Compose.lean's allocating run, cut off
# before its fragment guards; for `p256-add-double` and `p384-no-disj`, the
# section "The stubs answer as the program runs" of the curve's
# PNNNPointAny.lean, cut off before its soundness proofs.
#
# Requires the library built, Tests/NistecFormulaKAT.lean current
# (tools/gen-formula-kat.py --check) and Certs.lean current
# (tools/gen-certs.py --check); the script builds the modules it uses.
# Every Lean step runs one at a time. Where /usr/bin/time -l works (macOS),
# each step's peak memory is printed with its exit code.
#
# Usage:  tools/formula-mutations.sh
#         MUTATIONS="fresh-base p384-no-disj" tools/formula-mutations.sh
#           (only the named bugs; the unchanged checks still run first)
set -eu

# A MUTATIONS that is set but selects no bug runs nothing: refuse it before
# any work, rather than report a pass.
if [[ -n "${MUTATIONS+x}" && -z "${MUTATIONS//[[:space:]]/}" ]]; then
  echo "formula-mutations: no bugs selected (MUTATIONS is empty or only whitespace); unset it to run every bug" >&2
  exit 2
fi
cd "$(dirname "$0")/.." || exit 1
ROOT="$(pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
trap 'exit 130' INT TERM

TIMEL=()
if /usr/bin/time -l true > /dev/null 2>&1; then TIMEL=(/usr/bin/time -l); fi
# The peak memory /usr/bin/time -l wrote into $1, or nothing.
peak() { awk '/maximum resident set size/ { printf ", peak %.2f GB", $1 / 1e9 }' "$1" 2> /dev/null || true; }
# Run "$@" in the copy, its output in $1; the exit code in RC.
incopy() {
  local out="$1"; shift
  set +e; (cd "$COPY" && ${TIMEL[@]+"${TIMEL[@]}"} "$@") > "$out" 2>&1; RC=$?; set -e
}

MODS=(GoFips140Lean.Spec.RCB GoFips140Lean.Spec.Curve GoFips140Lean.Gate.P256Points Tests.NistecFormulaKAT
      GoFips140Lean.Phase1.P521Ref GoFips140Lean.Gate.P521Rows GoFips140Lean.Gate.P521MulRows
      GoFips140Lean.Generated.Certs GoFips140Lean.Gate.Group
      GoFips140Lean.Gate.P256Any GoFips140Lean.Compose.RelocAlloc GoFips140Lean.Gate.P256PointAny
      GoFips140Lean.Gate.P384PointAny)
for m in "${MODS[@]}"; do
  lake build "$m" > "$TMP/build.log" 2>&1 \
    || { cat "$TMP/build.log" >&2; echo "formula-mutations: build of $m failed" >&2; exit 1; }
done

# The copy, with its build.
COPY="$TMP/repo"
cp -cR "$ROOT" "$COPY" 2>/dev/null || cp -R --reflink=auto "$ROOT" "$COPY" 2>/dev/null \
  || cp -R "$ROOT" "$COPY"

# Write the scratch files, and the planted files for the build.
python3 - "$ROOT" "$TMP" <<'PY'
import re, sys
root, tmp = sys.argv[1], sys.argv[2]

def rd(p):
    return open(f"{root}/{p}").read()

rcb = rd("GoFips140Lean/Spec/RCB.lean")
curve = rd("GoFips140Lean/Spec/Curve.lean")
points = rd("GoFips140Lean/Gate/P256Points.lean")
tests = rd("Tests/NistecFormulas.lean")
ref = rd("GoFips140Lean/Phase1/P521Ref.lean")
mulrows = rd("GoFips140Lean/Gate/P521MulRows.lean")
gen = rd("tools/gen-p521-rows.py")
fiatkat = rd("Tests/FiatKAT.lean")
certs = rd("GoFips140Lean/Generated/Certs.lean")
group = rd("GoFips140Lean/Gate/Group.lean")

# The algorithms of RCB.lean: from its namespace to the closed forms.
algs = rcb[rcb.index("namespace Go.Spec\n"):rcb.index("/-! ## The closed forms")]
algs += "end Go.Spec\n"

# The check, with its final guard turned into a line the script reads.
m = re.search(r"^namespace Tests\.NistecFormulas\.Agree\n.*?^end Tests\.NistecFormulas\.Agree\n",
              tests, re.M | re.S)
assert m, "no section Tests.NistecFormulas.Agree"
agree = m.group(0)
FINAL = "#guard disagreements == []\n"
assert agree.count(FINAL) == 1, "the final guard is not in the section exactly once"
agree = agree.replace(FINAL,
    '#eval IO.println s!"AGREE {inTable.length - disagreements.length} of {inTable.length}"\n'
    '#eval disagreements.forM fun id => IO.println s!"DISAGREE {id}"\n')

PRE = """import GoFips140Lean.Spec.Fp
import GoFips140Lean.Spec.Curve
import Tests.NistecFormulaKAT
"""

def once(text, old, new, what):
    assert text.count(old) == 1, f"{what}: the text to change is not there exactly once"
    return text.replace(old, new)

# The P-521 field's known answers: Tests/FiatKAT.lean's `Mul` and `Square`
# vectors, run on a copy of the shallow reference.
OPS = re.findall(r"^def p521Op\d+ : Vector UInt64 9 := #v\[[^\]]*\]$", fiatkat, re.M)
VECS = re.findall(r'^#guard runElement p521Prog "P521Element\.(Mul|Square)" p521Op\d+ '
                  r'\[([^\]]*)\] = some (#v\[[^\]]*\])$', fiatkat, re.M)
assert len(OPS) == 8, "found %d P-521 operands in Tests/FiatKAT.lean, not 8" % len(OPS)
assert len(VECS) == 16, "found %d P-521 Mul and Square vectors in Tests/FiatKAT.lean, not 16" % len(VECS)
items = []
for k, (f, args, want) in enumerate(VECS):
    a = [x.strip() for x in args.split(",")]
    assert len(a) == (2 if f == "Mul" else 1), "unexpected operands " + args
    call = "p521MulRef %s %s" % (a[0], a[1]) if f == "Mul" else "p521SquareRef %s" % a[0]
    items.append('  ("P521Element.%s/%d", %s == %s)' % (f, k % 8 + 1, call, want))
FIAT = ("\nnamespace FiatCheck\nopen Go.Phase1.P521Ref\n\n" + "\n".join(OPS) + "\n\n"
        "def results : List (String × Bool) := [\n" + ",\n".join(items) + "]\n\n"
        '#eval IO.println s!"AGREE {(results.filter (·.2)).length} of {results.length}"\n'
        '#eval (results.filter (!·.2)).forM fun r => IO.println s!"DISAGREE {r.1}"\n'
        "\nend FiatCheck\n")

B = "0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b"
B2 = B[:-1] + "c"
B521 = ("0x0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf"
        "073573df883d2c34f1ef451fd46b503f00")
B521b = B521[:-1] + "1"
SEL = "if c = 1 then c256.decP P1 else c256.decP P2"
i = points.index("theorem select_correct ")
j = points.index(":=", i)

# The moved cut: row 0 of p521Mul one statement shorter, its last statement
# opening row 1, and the guards' slices and lengths moved with it.
r0 = mulrows.index("def p521MulRow0 : List GoStmt := [\n")
r0e = mulrows.index("\n]\n", r0)
r0lines = mulrows[r0:r0e].split("\n")
last, prev = r0lines[-1], r0lines[-2]
assert last.startswith("  .tuple ") and prev.endswith(","), "row 0 does not end as expected"
cut = mulrows[:r0] + "\n".join(r0lines[:-2] + [prev[:-1]]) + mulrows[r0e:]
cut = once(cut, "def p521MulRow1 : List GoStmt := [\n", "def p521MulRow1 : List GoStmt := [\n" + last + ",\n", "p521-cut")
cut = once(cut, "#guard p521MulRow0 == p521MulFn.body.take 142\n#guard p521MulRow0.length == 142\n",
           "#guard p521MulRow0 == p521MulFn.body.take 141\n#guard p521MulRow0.length == 141\n", "p521-cut")
cut = once(cut, "#guard p521MulRow1 == (p521MulFn.body.drop 142).take 164\n#guard p521MulRow1.length == 164\n",
           "#guard p521MulRow1 == (p521MulFn.body.drop 141).take 165\n#guard p521MulRow1.length == 165\n", "p521-cut")
gencut = once(once(gen, "ROW0_LEN = 142\n", "ROW0_LEN = 141\n", "p521-cut"), "TAIL_LEN = 56\n", "TAIL_LEN = 57\n", "p521-cut")
open(f"{tmp}/p521-cut.gen", "w").write(gencut)

ROWOP = ("let (x30, x31) := add64 x25 x22 x29", "let (x30, x31) := sub64 x25 x22 x29")
i0, i1 = ref.index("def p521MulRow0 "), ref.index("def p521MulRow ")
assert ref[i0:i1].count(ROWOP[0]) == 1, "p521-row-op: the addition is not in p521MulRow0 once"
refbug = once(ref, ROWOP[0], ROWOP[1], "p521-row-op")

# (name, run, file planted, module, file elaborated, planted text,
#  second check, scratch text). Run "build": `lake build module`; run
#  "lean": `lake build module` (unless "-"), then `lake env lean -M 6000` on
#  the elaborated file, cut off.
bugs = []
for name, old, new in [
        ("add-op", "let t3 := sub t3 t4   -- 8.", "let t3 := add t3 t4   -- 8."),
        ("mixed-op", "let X3 := sub Y3 Z3   -- 13.", "let X3 := add Y3 Z3   -- 13."),
        ("double-op", "let Y3 := sub Y3 Z3   -- 9.", "let Y3 := add Y3 Z3   -- 9.")]:
    bugs.append((name, "build", "GoFips140Lean/Spec/RCB.lean", "GoFips140Lean.Spec.RCB", "GoFips140Lean/Spec/RCB.lean",
                 once(rcb, old, new, name), "agree", PRE + once(algs, old, new, name) + agree))
bugs.append(("c256-b", "lean", "GoFips140Lean/Spec/Curve.lean", "-", "GoFips140Lean/Spec/Curve.lean",
             once(curve, f"  b := {B}\n", f"  b := {B2}\n", "c256-b"), "agree",
             PRE + f"/-- c256 with the changed b. -/\ndef mutC256 : Go.Spec.Curve := {{ Go.Spec.c256 with b := {B2} }}\n"
             + algs + once(agree, "some c256", "some mutC256", "c256-b")))
bugs.append(("c521-b", "lean", "GoFips140Lean/Spec/Curve.lean", "-", "GoFips140Lean/Spec/Curve.lean",
             once(curve, f"  b := {B521}\n", f"  b := {B521b}\n", "c521-b"), "agree",
             PRE + f"/-- c521 with the changed b. -/\ndef mutC521 : Go.Spec.Curve := {{ Go.Spec.c521 with b := {B521b} }}\n"
             + algs + once(agree, "some c521", "some mutC521", "c521-b")))
assert points[i:j].count(SEL) == 1, "select-flip: the condition is not in select_correct's statement once"
bugs.append(("select-flip", "build", "GoFips140Lean/Gate/P256Points.lean", "GoFips140Lean.Gate.P256Points",
             "GoFips140Lean/Gate/P256Points.lean",
             points[:i] + points[i:j].replace(SEL, SEL.replace("c = 1", "c = 0")) + points[j:], "agree",
             PRE + algs + once(agree, "c.decP R == if k == 1 then c.decP P1 else c.decP P2",
                               "c.decP R == if k == 0 then c.decP P1 else c.decP P2", "select-flip")))
bugs.append(("p521-row-op", "lean", "GoFips140Lean/Phase1/P521Ref.lean", "GoFips140Lean.Phase1.P521Ref",
             "GoFips140Lean/Gate/P521Rows.lean", refbug, "fiat", refbug + FIAT))
bugs.append(("p521-cut", "lean", "GoFips140Lean/Gate/P521MulRows.lean", "-",
             "GoFips140Lean/Gate/P521MulRows.lean", cut, "gen", ""))

# The certificate bugs, planted in Certs.lean (the changed b in the check of
# Gate/Group.lean) and elaborated through Gate/Group.lean, cut off before
# the `decide +kernel`. certcheck.py (below) is the second check: the same
# bug in the certificate gen-certs.py builds from the JSON, run through its
# Python `check_prime` and `check_root`.
CERTS, GROUP = "GoFips140Lean/Generated/Certs.lean", "GoFips140Lean/Gate/Group.lean"
m = re.search(r"^def p256Prime : PrimeCert :=\n  \.pock (\d+) (\d+)\n", certs, re.M)
assert m and int(m.group(2)) > 2, "p256-witness: no witness above 2 for p in p256Prime"
w256 = m.group(0).replace(" %s\n" % m.group(2), " %d\n" % (int(m.group(2)) - 1))
bugs.append(("p256-witness", "lean", CERTS, "GoFips140Lean.Generated.Certs", GROUP,
             once(certs, m.group(0), w256, "p256-witness"), "cert", ""))
BIG384 = ("19173790298027098165721053155794528970226934547887232785722672956982046098136719667167519737147526097")
i384 = certs.index("def p384Prime : PrimeCert :=\n")
e384 = certs.index("\n\n/-- P-384: x^3 - 3x + b has no root mod p. -/", i384)
d384 = certs.index(",\n     (%s, 1,\n" % BIG384, i384)
assert d384 < e384, "p384-drop: the factor is not in p384Prime's top-level list"
bugs.append(("p384-drop", "lean", CERTS, "GoFips140Lean.Generated.Certs", GROUP,
             certs[:d384] + "]" + certs[e384:], "cert", ""))
RB = ("checkNoRoot c521.p c521.b p521Root", "checkNoRoot c521.p (c521.b + 1) p521Root")
assert group.count(RB[0]) == 2, "p521-root-b: the check is not in the guard and the theorem"
bugs.append(("p521-root-b", "lean", GROUP, "-", GROUP, group.replace(RB[0], RB[1]), "cert", ""))
m = re.search(r"^def p224Root : RootCert :=\n  \{ a0 := (\d+),\n", certs, re.M)
assert m, "p224-bezout: no a0 in p224Root"
bugs.append(("p224-bezout", "lean", CERTS, "GoFips140Lean.Generated.Certs", GROUP,
             once(certs, m.group(0), m.group(0).replace(m.group(1), str(int(m.group(1)) + 1)), "p224-bezout"),
             "cert", ""))
# The bugs in the point calls from any state, each planted in the file that
# holds its guards and elaborated there, cut off before the next kernel check
# or proof (below, SECT).
compose = rd("Tests/Compose.lean")
p256any = rd("GoFips140Lean/Gate/P256PointAny.lean")
p384any = rd("GoFips140Lean/Gate/P384PointAny.lean")
pstub = rd("GoFips140Lean/Compose/PointStub.lean")
RHO = "def ρA : RelocA := RelocA.ofRoots realSt.frames.length [(1, [.idx 1]), (3, [])] realSt.heap.length 1\n"
bugs.append(("fresh-base", "lean", "Tests/Compose.lean", "-", "Tests/Compose.lean",
             once(compose, RHO, RHO.replace("realSt.heap.length 1", "(realSt.heap.length + 1) 1"), "fresh-base"),
             "guard", ""))
ADDF = "    { recv := some (.proj (addL P1 P2)), ret := none, fresh := (addCells P1 P2).map .elem }\n"
bugs.append(("p256-add-double", "lean", "GoFips140Lean/Gate/P256PointAny.lean", "-",
             "GoFips140Lean/Gate/P256PointAny.lean",
             once(p256any, ADDF, ADDF.replace("addL P1 P2", "doubleL P1"), "p256-add-double"), "guard", ""))
# P-384's stubs through a copy of `pointStub` whose checks leave out the
# disjointness of the roots.
DISJ = "sh.pats.contains pat && pwDisj (R.map fun r => .idx r.1 :: r.2) && decide (bv = bL) &&"
i0 = pstub.index("def callOk ")
i1 = pstub.index("/-! ## Elements, points and made cells hold no pointer -/")
nodisj = once(pstub[i0:i1], DISJ, "sh.pats.contains pat && decide (bv = bL) &&", "p384-no-disj")
for a, b in [("callOk", "callOkND"), ("pointAnswer", "pointAnswerND"), ("pointStub", "pointStubND")]:
    nodisj = re.sub(rf"\b{a}\b", b, nodisj)
STUBS = "/-- **The P-384 point stubs.** -/\ndef p384PointStubs : List (String × Stub) :=\n"
j0 = p384any.index(STUBS)
j1 = p384any.index("\n\n", j0)
assert p384any[j0:j1].count("pointStub 6 ") == 3, "p384-no-disj: three stubs not found"
p384nd = p384any[:j0] + nodisj + p384any[j0:j1].replace("pointStub 6 ", "pointStubND 6 ") + p384any[j1:]
bugs.append(("p384-no-disj", "lean", "GoFips140Lean/Gate/P384PointAny.lean", "-",
             "GoFips140Lean/Gate/P384PointAny.lean", p384nd, "guard", ""))

open(f"{tmp}/certcheck.py", "w").write(f'''import importlib.util, sys
spec = importlib.util.spec_from_file_location("gen_certs", sys.argv[1])
gc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gc)
name = sys.argv[2]
consts = gc.curve_constants()
def load(curve):
    p, b, table = gc.load(curve, consts)
    return p, b, gc.build(p, table)
if name == "p256-witness":
    p, b, c = load("p256")
    bad = (c[0], c[1], c[2] - 1, c[3])
    ok, rej, what = gc.check_prime(c), not gc.check_prime(bad), "witness %d" % bad[2]
elif name == "p384-drop":
    p, b, c = load("p384")
    bad = (c[0], c[1], c[2], [f for f in c[3] if f[0] != {BIG384}])
    assert len(bad[3]) == len(c[3]) - 1
    ok, rej, what = gc.check_prime(c), not gc.check_prime(bad), "the 101-digit factor dropped"
elif name == "p521-root-b":
    p, b, _ = gc.load("p521", consts)
    rc = gc.root_cert(p, b)
    ok, rej, what = gc.check_root(p, b, rc), not gc.check_root(p, b + 1, rc), "b + 1"
elif name == "p224-bezout":
    p, b, _ = gc.load("p224", consts)
    rc = gc.root_cert(p, b)
    ok, rej, what = gc.check_root(p, b, rc), not gc.check_root(p, b, (rc[0] + 1,) + rc[1:]), "a0 + 1"
else:
    sys.exit("certcheck: unknown bug " + name)
print("CERT the unchanged certificate is %s; with %s it is %s" %
      ("accepted" if ok else "REJECTED", what, "rejected" if rej else "ACCEPTED"))
sys.exit(0 if ok and rej else 1)
''')

# What each bug must break: the lines from a start marker through the end of
# the named declaration (up to the next top-level command). The run counts as
# catching the bug only if it reports an error on one of these lines.
EXPECT = {
    "add-op": ("theorem rcbAdd_closed ", "rcbAdd_closed"),
    "mixed-op": ("theorem rcbAddMixed_closed ", "rcbAddMixed_closed"),
    "double-op": ("theorem rcbDouble_closed ", "rcbDouble_closed"),
    "c256-b": ("#guard c256.dec Go.Phase1.Nistec.Vars.p256BLimbs == c256.bF", "b_ok"),
    "c521-b": ("#guard c521.dec Go.Phase1.Nistec.Vars.p521BLimbs == c521.bF", "b_ok"),
    "select-flip": ("theorem select_correct ", "select_correct"),
    "p521-row-op": ("theorem row0_eq ", "row0_eq"),
    "p521-cut": ("#guard (runWith row0Out (evalStmtList (row0State g2 g3) p521MulRow0))", "mulRow0_lit"),
    "p256-witness": ("#guard checkPrime p256Prime && p256Prime.n == c256.p", "c256_prime"),
    "p384-drop": ("#guard checkPrime p384Prime && p384Prime.n == c384.p", "c384_prime"),
    "p521-root-b": ("#guard checkNoRoot c521.p ", "c521_noRoot"),
    "p224-bezout": ("#guard checkNoRoot c224.p c224.b p224Root", "c224_noRoot"),
}
TOP = re.compile(r"^((theorem|lemma|def|abbrev|instance|example|kernel_rfl|#guard|#eval|end|namespace|section|"
                 r"set_option|open|private)\b|/--|/-!)")

def span(text, marker, decl):
    """1-based first and last line of the expected declaration, and the line
    to cut the file after: the declaration's last line or, for a kernel_rfl
    or a theorem proved `by decide` (a decision the guard before it has
    already shown false under the bug), the line before it, its docstring
    and its `set_option … in` prefix."""
    lines = text.split("\n")
    lo = next(k for k, ln in enumerate(lines) if ln.startswith(marker))
    d = next(k for k in range(lo, len(lines)) if re.match(rf"^(theorem|kernel_rfl) {re.escape(decl)}\b", lines[k]))
    hi = next((k for k in range(d + 1, len(lines)) if TOP.match(lines[k])), len(lines)) - 1
    stop = hi
    body = "\n".join(lines[d:hi + 1])
    if lines[d].startswith("kernel_rfl ") or re.search(r":=\s*by\s+decide\b", body):
        stop = d - 1
        while lines[stop].startswith("set_option ") and lines[stop].endswith(" in"):
            stop -= 1
        if lines[stop].rstrip().endswith("-/"):
            while not lines[stop].startswith("/--"):
                stop -= 1
            stop -= 1
        assert stop >= lo, "the cut falls before the expected declaration's guard"
    return lo + 1, hi + 1, stop + 1

# The point-call bugs are caught by guards, not by a declaration: each must
# make a `#guard` fail between the first marker and the second, and the file
# is cut off before the second (the next proof or kernel check after them).
SECT = {
    "fresh-base": ("#guard [GoValue.hptr 0 []].map (mapV ρA.toReloc) == [.hptr 1 [.idx 1]]",
                   "-- The fragment: `F` and `Copy` pass;"),
    "p256-add-double": ("/-! ## The stubs answer as the program runs", "/-! ## Soundness"),
    "p384-no-disj": ("/-! ## The stubs answer as the program runs", "/-! ## Soundness"),
}

def sect(text, first, last):
    """1-based first and last line of the guards, and the line to cut after."""
    lines = text.split("\n")
    lo = next(k for k, ln in enumerate(lines) if ln.startswith(first))
    hi = next(k for k in range(lo, len(lines)) if lines[k].startswith(last)) - 1
    return lo + 1, hi + 1, hi + 1

def where(name, text):
    if name in SECT:
        return sect(text, *SECT[name])
    return span(text, *EXPECT[name])

open(f"{tmp}/baseline.lean", "w").write(PRE + algs + agree)
open(f"{tmp}/fiatbase.lean", "w").write(ref + FIAT)
with open(f"{tmp}/bugs", "w") as f:
    for name, run, path, mod, epath, planted, kind, scratch in bugs:
        open(f"{tmp}/{name}.planted", "w").write(planted)
        if scratch:
            open(f"{tmp}/{name}.lean", "w").write(scratch)
        decl = EXPECT[name][1] if name in EXPECT else "guards"
        etext = planted if epath == path else rd(epath)
        lo, hi, stop = where(name, etext)
        if run == "lean":
            # The file cut off after the declaration, with the bug and without.
            open(f"{tmp}/{name}.cut", "w").write("\n".join(etext.split("\n")[:stop]) + "\n")
            orig = rd(epath)
            _, _, bstop = where(name, orig)
            open(f"{tmp}/{name}.base", "w").write("\n".join(orig.split("\n")[:bstop]) + "\n")
        f.write(f"{name} {run} {path} {mod} {epath} {decl} {lo} {hi} {kind}\n")
PY

scratch() {
  local rc
  set +e; ${TIMEL[@]+"${TIMEL[@]}"} lake env lean "$TMP/$1.lean" > "$TMP/$1.out" 2>&1; rc=$?; set -e
  [[ $rc == 0 ]] || {
    cat "$TMP/$1.out" >&2; echo "formula-mutations: the scratch check for $1 did not elaborate" >&2; exit 1; }
}
agree_line() { grep '^AGREE ' "$TMP/$1.out" || true; }
gencheck() { set +e; python3 "$COPY/tools/gen-p521-rows.py" --check > "$1" 2>&1; RC=$?; set -e; }

# The unchanged copy builds the modules a bug is planted in, the cut-off
# files elaborate, every vector agrees and the generator passes.
(cd "$COPY" && for m in GoFips140Lean.Spec.RCB GoFips140Lean.Spec.Curve GoFips140Lean.Gate.P256Points \
                        GoFips140Lean.Phase1.P521Ref GoFips140Lean.Gate.P521Rows GoFips140Lean.Gate.P521MulRows \
                        GoFips140Lean.Generated.Certs GoFips140Lean.Gate.Group \
                        GoFips140Lean.Gate.P256Any GoFips140Lean.Compose.RelocAlloc \
                        GoFips140Lean.Gate.P256PointAny GoFips140Lean.Gate.P384PointAny; do
   lake build "$m" || exit 1; done) \
  > "$TMP/copy.log" 2>&1 || { tail -40 "$TMP/copy.log" >&2; echo "formula-mutations: the unchanged copy does not build" >&2; exit 1; }
while read -r name run _ _ epath _; do
  [[ "$run" == lean ]] || continue
  cp "$TMP/$name.base" "$COPY/$epath"
  incopy "$TMP/$name.basebuild" lake env lean -M 6000 "$epath"
  cp "$ROOT/$epath" "$COPY/$epath"
  if [[ $RC != 0 ]] || grep -q ": error" "$TMP/$name.basebuild"; then
    cat "$TMP/$name.basebuild" >&2; echo "formula-mutations: $epath, cut off as for $name, does not elaborate unchanged" >&2; exit 1
  fi
  echo "formula-mutations: unchanged: $epath, cut off as for $name, elaborates (exit 0$(peak "$TMP/$name.basebuild"))"
done < "$TMP/bugs"
scratch baseline
[[ "$(agree_line baseline)" == "AGREE 110 of 110" ]] || {
  cat "$TMP/baseline.out" >&2; echo "formula-mutations: the unchanged specification does not agree with every vector" >&2; exit 1; }
scratch fiatbase
[[ "$(agree_line fiatbase)" == "AGREE 16 of 16" ]] || {
  cat "$TMP/fiatbase.out" >&2; echo "formula-mutations: the unchanged P-521 reference does not agree with every vector" >&2; exit 1; }
gencheck "$TMP/genbase.out"
[[ $RC == 0 ]] || { cat "$TMP/genbase.out" >&2; echo "formula-mutations: gen-p521-rows.py --check fails unchanged" >&2; exit 1; }
set +e; python3 "$COPY/tools/gen-certs.py" --check > "$TMP/certsbase.out" 2>&1; RC=$?; set -e
[[ $RC == 0 ]] || { cat "$TMP/certsbase.out" >&2; echo "formula-mutations: gen-certs.py --check fails unchanged" >&2; exit 1; }
echo "formula-mutations: unchanged: the modules build in the copy, all 110 point vectors and all 16 P-521 field vectors agree, and gen-p521-rows.py --check and gen-certs.py --check pass"

BAD=0
# The bugs run without `lake build` first: none leaves a failed build
# behind. Then select-flip, before the bugs in Spec.RCB: a failed build of
# Spec.RCB may leave the copy to rebuild its dependents, P256Points among
# them.
ALL="p521-cut p521-row-op c256-b c521-b p256-witness p384-drop p521-root-b p224-bezout
     fresh-base p256-add-double p384-no-disj select-flip add-op mixed-op double-op"
SELECTED="${MUTATIONS-$ALL}"
for name in $SELECTED; do
  grep -q "^$name " "$TMP/bugs" || { echo "formula-mutations: unknown bug $name" >&2; exit 2; }
  read -r _ run path mod epath decl lo hi kind < <(grep "^$name " "$TMP/bugs")
  cp "$TMP/$name.planted" "$COPY/$path"
  HIT="" WHAT="$mod"
  if [[ "$run" == build ]]; then
    incopy "$TMP/$name.build" lake build "$mod"
    # lake reports `error: FILE:LINE:COL: …`.
    HIT="$(grep -o "error[^:]*: $epath:[0-9]*:[0-9]*: .*" "$TMP/$name.build" \
           | awk -F: -v lo="$lo" -v hi="$hi" '{ for (i = 1; i < NF; i++) if ($i ~ /\.lean$/) {
               if ($(i + 1) + 0 >= lo && $(i + 1) + 0 <= hi) { print; exit } } }' || true)"
  else
    if [[ "$mod" != - ]]; then
      incopy "$TMP/$name.dep" lake build "$mod"
      [[ $RC == 0 ]] || { cat "$TMP/$name.dep" >&2; echo "formula-mutations: $name: $mod does not build with the bug" >&2; exit 1; }
    fi
    cp "$TMP/$name.cut" "$COPY/$epath"
    WHAT="$epath (cut off at $decl)"
    incopy "$TMP/$name.build" lake env lean -M 6000 "$epath"
    # lean reports `FILE:LINE:COL: error: …`.
    HIT="$(grep -E "^$epath:[0-9]+:[0-9]+: error" "$TMP/$name.build" \
           | awk -F: -v lo="$lo" -v hi="$hi" '$2 + 0 >= lo && $2 + 0 <= hi { print; exit }' || true)"
  fi
  BRC=$RC
  RUN="exit $RC$(peak "$TMP/$name.build")"
  if [[ $RC == 0 ]]; then
    BUILD="NOT CAUGHT: $WHAT elaborates ($RUN)"; BAD=1
  elif [[ -n "$HIT" ]]; then
    BUILD="caught by $WHAT, in $decl (lines $lo-$hi; $RUN): $(echo "$HIT" | cut -c1-80)"
  else
    ERR="$(grep -m1 -o 'error[^:]*: .*' "$TMP/$name.build" | cut -c1-90 || true)"
    BUILD="NOT CAUGHT: $WHAT fails ($RUN), but not in $decl (lines $lo-$hi of $epath): ${ERR:-no error line}"; BAD=1
  fi
  cp "$ROOT/$path" "$COPY/$path"
  cp "$ROOT/$epath" "$COPY/$epath"
  if [[ "$run" == lean && "$mod" != - ]]; then
    incopy "$TMP/$name.undo" lake build "$mod"
    [[ $RC == 0 ]] || { cat "$TMP/$name.undo" >&2; echo "formula-mutations: $mod does not rebuild once restored" >&2; exit 1; }
  fi
  case "$kind" in
    agree|fiat)
      scratch "$name"
      if [[ "$kind" == agree ]]; then TOTAL=110; else TOTAL=16; fi
      A="$(agree_line "$name")"
      D="$(grep -c '^DISAGREE ' "$TMP/$name.out" || true)"
      BY="$(grep '^DISAGREE ' "$TMP/$name.out" | sed 's/^DISAGREE //; s/\/[0-9]*$//' | sort | uniq -c \
            | awk '{ printf "%s%s %d", (NR > 1 ? ", " : ""), $2, $1 }')"
      if [[ "$D" -gt 0 ]]; then
        KAT="caught by the known answers: $D of $TOTAL disagree ($BY$(peak "$TMP/$name.out"))"
      else
        KAT="NOT CAUGHT by the known answers: ${A:-no result}"; BAD=1
      fi ;;
    gen)
      # The block with the moved cut is not what the generator writes, and
      # the generator with its cut moved refuses the source.
      cp "$TMP/$name.planted" "$COPY/$path"
      gencheck "$TMP/$name.gen1"; RC1=$RC
      cp "$ROOT/$path" "$COPY/$path"
      cp "$TMP/$name.gen" "$COPY/tools/gen-p521-rows.py"
      gencheck "$TMP/$name.gen2"; RC2=$RC
      cp "$ROOT/tools/gen-p521-rows.py" "$COPY/tools/gen-p521-rows.py"
      MSG="$(tail -1 "$TMP/$name.gen2" | cut -c1-70)"
      if [[ $RC1 != 0 && $RC2 != 0 ]] && grep -q "does not start at statement" "$TMP/$name.gen2"; then
        KAT="caught by the generator: --check refuses the moved block (exit $RC1); moved, it refuses the source (exit $RC2): $MSG"
      else
        KAT="NOT CAUGHT by the generator: --check on the moved block exit $RC1; moved generator exit $RC2: $MSG"; BAD=1
      fi ;;
    cert)
      # gen-certs.py's Python checks, on the certificate it builds from the
      # JSON with the same bug: they must accept it unchanged and reject it.
      set +e; python3 "$TMP/certcheck.py" "$ROOT/tools/gen-certs.py" "$name" > "$TMP/$name.cert" 2>&1; RC=$?; set -e
      MSG="$(grep '^CERT ' "$TMP/$name.cert" | sed 's/^CERT //' || true)"
      if [[ $RC == 0 ]]; then
        KAT="caught by gen-certs.py's checks: $MSG"
      else
        KAT="NOT CAUGHT by gen-certs.py's checks (exit $RC): ${MSG:-$(tail -1 "$TMP/$name.cert")}"; BAD=1
      fi ;;
    guard)
      # Every error the run reports is a failing `#guard` inside the guards,
      # and the run ended as Lean ends on errors (exit 1): a run stopped by
      # the -M cap, a signal or a watchdog never counts, whatever it printed
      # before it stopped.
      NERR="$(grep -cE "^$epath:[0-9]+:[0-9]+: error" "$TMP/$name.build" || true)"
      NGUARD="$(grep -c "did not evaluate to" "$TMP/$name.build" || true)"
      OUTSIDE="$(grep -E "^$epath:[0-9]+:[0-9]+: error" "$TMP/$name.build" \
                 | awk -F: -v lo="$lo" -v hi="$hi" '$2 + 0 < lo || $2 + 0 > hi { print; exit }' || true)"
      STRAY="$(grep -iE "error|out of memory|memory limit|killed|WATCHDOG|terminated" "$TMP/$name.build" \
               | grep -vE "^$epath:[0-9]+:[0-9]+: error" | head -1 || true)"
      if [[ $BRC == 1 && -z "$STRAY" && -n "$HIT" && -z "$OUTSIDE" && "$NERR" -gt 0 && "$NERR" == "$NGUARD" ]]; then
        KAT="every error is a failing guard inside lines $lo-$hi ($NGUARD guards fail), and lean exited 1"
      else
        KAT="NOT CAUGHT by guards alone: exit $BRC, $NERR errors, $NGUARD failing guards, outside lines $lo-$hi: ${OUTSIDE:-none}, other: ${STRAY:-none}"; BAD=1
      fi ;;
  esac
  printf 'formula-mutations: %-11s %s\n' "$name" "$BUILD"
  printf 'formula-mutations: %-11s %s\n' "" "$KAT"
done

if [[ "$BAD" != 0 ]]; then
  echo "formula-mutations: FAIL: a planted bug was not caught" >&2
  exit 1
fi
if [[ -n "${MUTATIONS+x}" ]]; then
  echo "formula-mutations: PASS (selected bugs only: $SELECTED): each is caught as above; the other planted bugs were not run"
else
  echo "formula-mutations: PASS: every planted bug is caught by a build and by a second check, or (the point-call bugs) by failing guards and nothing else"
fi
