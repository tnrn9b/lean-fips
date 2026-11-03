#!/usr/bin/env bash
# Planted bugs in the specification of the nistec point functions and in the
# statements about them, each of which a proof, and the check of the
# specification against Go's known answers, must catch.
#
# Each bug is checked twice.
#
# 1. The build. The bug is planted in a copy of the repository, made with
#    its build directory (copy-on-write where the file system allows it), and
#    the module it is planted in is rebuilt there. It is caught when that
#    build reports an error in the planted file inside the declaration the
#    bug is expected to break (below); a failure anywhere else counts as not
#    caught. The file is then restored from the repository, so each bug
#    is planted alone. The repository itself is never written.
#
# 2. The known answers. The check of Tests/NistecFormulas.lean (the section
#    `Tests.NistecFormulas.Agree`: the decoded specification against the 157
#    vectors of Tests/NistecKAT.lean, through Tests/NistecFormulaKAT.lean)
#    is copied into a scratch file with the same bug, and run. It is caught
#    when at least one of the 110 vectors in the table disagrees. The scratch
#    file holds its own copy of the algorithms of GoFips140Lean/Spec/RCB.lean
#    (everything before the closed forms), so a bug in an algorithm needs
#    none of the proofs that it breaks.
#
# The unchanged copy and the unchanged scratch file come first: the modules
# must build and every vector must agree, so a failure under a bug is the
# bug's doing.
#
# The bugs:
#   add-op      rcbAddWith (Algorithm 4): step 8, `t3 ← t3 − t4`, an addition
#   mixed-op    rcbAddMixedWith (Algorithm 5): step 13, `X3 ← Y3 − Z3`, an
#               addition
#   double-op   rcbDoubleWith (Algorithm 6): step 9, `Y3 ← Y3 − Z3`, an
#               addition
#   c256-b      c256 (GoFips140Lean/Spec/Curve.lean): the last hex digit of b
#               changed, 0x…604b to 0x…604c
#   select-flip the condition of `Select`, `if c = 1` read as `if c = 0`: in
#               the statement of P-256's `select_correct`
#               (GoFips140Lean/Gate/P256Points.lean) for the build, and in the
#               check's `Select` clause for the known answers
#
# The declarations expected to break: for a bug in an algorithm its closed
# form in GoFips140Lean/Spec/RCB.lean (`rcbAdd_closed`, `rcbAddMixed_closed`,
# `rcbDouble_closed`); for the changed b, `c256.b_ok` or the guard just
# before it in GoFips140Lean/Spec/Curve.lean; for the flipped condition,
# `select_correct` in GoFips140Lean/Gate/P256Points.lean.
#
# Requires the library built and Tests/NistecFormulaKAT.lean current
# (tools/gen-formula-kat.py --check); the script builds the modules it uses.
# Every Lean step runs one at a time.
#
# Usage:  tools/formula-mutations.sh
set -eu
cd "$(dirname "$0")/.." || exit 1
ROOT="$(pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT INT TERM

MODS=(GoFips140Lean.Spec.RCB GoFips140Lean.Spec.Curve GoFips140Lean.Gate.P256Points Tests.NistecFormulaKAT)
lake build "${MODS[@]}" > "$TMP/build.log" 2>&1 \
  || { cat "$TMP/build.log" >&2; echo "formula-mutations: build failed" >&2; exit 1; }

# The copy, with its build.
COPY="$TMP/repo"
cp -cR "$ROOT" "$COPY" 2>/dev/null || cp -R --reflink=auto "$ROOT" "$COPY" 2>/dev/null \
  || cp -R "$ROOT" "$COPY"

# Write the scratch files, and the planted files for the build.
python3 - "$ROOT" "$TMP" <<'PY'
import re, sys
root, tmp = sys.argv[1], sys.argv[2]

rcb = open(f"{root}/GoFips140Lean/Spec/RCB.lean").read()
curve = open(f"{root}/GoFips140Lean/Spec/Curve.lean").read()
points = open(f"{root}/GoFips140Lean/Gate/P256Points.lean").read()
tests = open(f"{root}/Tests/NistecFormulas.lean").read()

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

B = "0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b"
B2 = B[:-1] + "c"
SEL = "if c = 1 then c256.decP P1 else c256.decP P2"
i = points.index("theorem select_correct ")
j = points.index(":=", i)

# (name, file planted for the build, module built, its changed text,
#  algorithms for the scratch file, extra definitions, check section)
bugs = []
for name, old, new in [
        ("add-op", "let t3 := sub t3 t4   -- 8.", "let t3 := add t3 t4   -- 8."),
        ("mixed-op", "let X3 := sub Y3 Z3   -- 13.", "let X3 := add Y3 Z3   -- 13."),
        ("double-op", "let Y3 := sub Y3 Z3   -- 9.", "let Y3 := add Y3 Z3   -- 9.")]:
    bugs.append((name, "GoFips140Lean/Spec/RCB.lean", "GoFips140Lean.Spec.RCB",
                 once(rcb, old, new, name), once(algs, old, new, name), "", agree))
bugs.append(("c256-b", "GoFips140Lean/Spec/Curve.lean", "GoFips140Lean.Spec.Curve",
             once(curve, f"  b := {B}\n", f"  b := {B2}\n", "c256-b"), algs,
             f"/-- c256 with the changed b. -/\ndef mutC256 : Go.Spec.Curve := {{ Go.Spec.c256 with b := {B2} }}\n",
             once(agree, "some c256", "some mutC256", "c256-b")))
assert points[i:j].count(SEL) == 1, "select-flip: the condition is not in select_correct's statement once"
bugs.append(("select-flip", "GoFips140Lean/Gate/P256Points.lean", "GoFips140Lean.Gate.P256Points",
             points[:i] + points[i:j].replace(SEL, SEL.replace("c = 1", "c = 0")) + points[j:], algs, "",
             once(agree, "c.decP R == if k == 1 then c.decP P1 else c.decP P2",
                  "c.decP R == if k == 0 then c.decP P1 else c.decP P2", "select-flip")))

# What each bug must break: the lines from a start marker through the end of
# the named theorem (up to the next top-level command). The build counts as
# catching the bug only if it reports an error on one of these lines.
EXPECT = {
    "add-op": ("theorem rcbAdd_closed ", "rcbAdd_closed"),
    "mixed-op": ("theorem rcbAddMixed_closed ", "rcbAddMixed_closed"),
    "double-op": ("theorem rcbDouble_closed ", "rcbDouble_closed"),
    "c256-b": ("#guard c256.dec Go.Phase1.Nistec.Vars.p256BLimbs == c256.bF", "b_ok"),
    "select-flip": ("theorem select_correct ", "select_correct"),
}
TOP = re.compile(r"^(theorem|lemma|def|abbrev|instance|example|#guard|#eval|end|namespace|section|"
                 r"set_option|open|/--|/-!)\b")

def span(text, marker, decl):
    lines = text.split("\n")
    lo = next(k for k, ln in enumerate(lines) if ln.startswith(marker))
    d = next(k for k in range(lo, len(lines)) if re.match(rf"^theorem {re.escape(decl)}\b", lines[k]))
    hi = next((k for k in range(d + 1, len(lines)) if TOP.match(lines[k])), len(lines)) - 1
    return lo + 1, hi + 1          # 1-based, inclusive

open(f"{tmp}/baseline.lean", "w").write(PRE + algs + agree)
with open(f"{tmp}/bugs", "w") as f:
    for name, path, mod, planted, a, extra, ag in bugs:
        open(f"{tmp}/{name}.planted", "w").write(planted)
        open(f"{tmp}/{name}.lean", "w").write(PRE + extra + a + ag)
        marker, decl = EXPECT[name]
        lo, hi = span(planted, marker, decl)
        f.write(f"{name} {path} {mod} {decl} {lo} {hi}\n")
PY

scratch() {
  lake env lean "$TMP/$1.lean" > "$TMP/$1.out" 2>&1 || {
    cat "$TMP/$1.out" >&2; echo "formula-mutations: the scratch check for $1 did not elaborate" >&2; exit 1; }
}
agree_line() { grep '^AGREE ' "$TMP/$1.out" || true; }

# The unchanged copy builds the modules a bug is planted in, and every vector agrees.
(cd "$COPY" && lake build GoFips140Lean.Spec.RCB GoFips140Lean.Spec.Curve GoFips140Lean.Gate.P256Points) \
  > "$TMP/copy.log" 2>&1 || { tail -40 "$TMP/copy.log" >&2; echo "formula-mutations: the unchanged copy does not build" >&2; exit 1; }
scratch baseline
[[ "$(agree_line baseline)" == "AGREE 110 of 110" ]] || {
  cat "$TMP/baseline.out" >&2; echo "formula-mutations: the unchanged specification does not agree with every vector" >&2; exit 1; }
echo "formula-mutations: unchanged: the modules build in the copy, and all 110 vectors agree"

BAD=0
# select-flip first: a failed build of Spec.Curve or Spec.RCB may leave the
# copy to rebuild their dependents, P256Points among them.
for name in select-flip add-op mixed-op double-op c256-b; do
  read -r _ path mod decl lo hi < <(grep "^$name " "$TMP/bugs")
  cp "$TMP/$name.planted" "$COPY/$path"
  if (cd "$COPY" && lake build "$mod") > "$TMP/$name.build" 2>&1; then
    BUILD="NOT CAUGHT: $mod builds"; BAD=1
  else
    # An error must be reported in the planted file, on a line of `decl`
    # (or of the guard before it): any other failure is not this bug's.
    HIT="$(grep -o "error[^:]*: $path:[0-9]*:[0-9]*: .*" "$TMP/$name.build" \
           | awk -F: -v lo="$lo" -v hi="$hi" '{ for (i = 1; i < NF; i++) if ($i ~ /\.lean$/) {
               if ($(i + 1) + 0 >= lo && $(i + 1) + 0 <= hi) { print; exit } } }' || true)"
    if [[ -n "$HIT" ]]; then
      BUILD="caught by the build of $mod, in $decl (lines $lo-$hi): $(echo "$HIT" | cut -c1-80)"
    else
      ERR="$(grep -m1 -o 'error[^:]*: .*' "$TMP/$name.build" | cut -c1-90 || true)"
      BUILD="NOT CAUGHT: $mod fails, but not in $decl (lines $lo-$hi of $path): ${ERR:-no error line}"; BAD=1
    fi
  fi
  cp "$ROOT/$path" "$COPY/$path"
  scratch "$name"
  A="$(agree_line "$name")"
  D="$(grep -c '^DISAGREE ' "$TMP/$name.out" || true)"
  BY="$(grep '^DISAGREE ' "$TMP/$name.out" | sed 's/^DISAGREE //; s/\/[0-9]*$//' | sort | uniq -c \
        | awk '{ printf "%s%s %d", (NR > 1 ? ", " : ""), $2, $1 }')"
  if [[ "$D" -gt 0 ]]; then
    KAT="caught by the known answers: $D of 110 disagree ($BY)"
  else
    KAT="NOT CAUGHT by the known answers: ${A:-no result}"; BAD=1
  fi
  printf 'formula-mutations: %-11s %s\n' "$name" "$BUILD"
  printf 'formula-mutations: %-11s %s\n' "" "$KAT"
done

if [[ "$BAD" != 0 ]]; then
  echo "formula-mutations: FAIL: a planted bug was not caught" >&2
  exit 1
fi
echo "formula-mutations: PASS: every planted bug is caught by a build and by the known answers"
