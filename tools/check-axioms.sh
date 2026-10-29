#!/bin/zsh
# Axiom gate.
#
# `bv_decide` is not axiom-free: it discharges its SAT certificate via
# nativeEqTrue, which mints a per-theorem `..._native.bv_decide.ax_*` axiom
# and moves the LRAT check out of the kernel into compiled code. A theorem
# carrying that axiom is checked by less than it looks like.
#
# This script prints the axiom footprint of every exported theorem and fails
# if anything outside the allowed set appears. Theorems that are knowingly
# allowed to carry the native axiom are listed in ALLOW_NATIVE below; the
# point is that adding to that list has to be a deliberate edit, reviewed,
# rather than something that drifts in unnoticed.
#
# Usage:  tools/check-axioms.sh
set -u
cd "$(dirname "$0")/.." || exit 1
export PATH="$HOME/.elan/bin:$PATH"

# Theorems permitted to depend on a native bv_decide axiom.
ALLOW_NATIVE=(
  # empty: every theorem is now kernel-checked. Adding an entry here means
  # accepting a native axiom and must be a reviewed, deliberate change.
)

THEOREMS=(
  "Go.Fips140.Subtle.constantTimeByteEq_spec"
  "Go.Fips140.Subtle.constantTimeByteEq_self"
  "Go.Fips140.Subtle.constantTimeByteEq_ne"
  "Go.Fips140.Subtle.constantTimeEq_spec"
  "Go.Fips140.Subtle.constantTimeEq_self"
  "Go.Fips140.Subtle.constantTimeEq_ne"
  "Go.Fips140.Subtle.constantTimeSelect_one"
  "Go.Fips140.Subtle.constantTimeSelect_zero"
  "Go.Fips140.Subtle.KAT.byteEq_kat"
  "Go.Fips140.Subtle.KAT.eq_kat"
  "Go.Fips140.Subtle.KAT.select_kat"
  "Go.Fips140.Subtle.KAT.lessOrEq_kat"
  "Go.Fips140.Subtle.KAT.compare_kat"
  "Go.Fips140.Subtle.KAT.copy_kat"
  # Task 9's bridge theorems: the derived definitions agree with the
  # hand-written transliterations now in Go.Fips140.Subtle.Legacy. These are
  # the evidence that derivation reproduces the reviewed, KAT-tested
  # embedding, so they belong in the gate alongside the specs and the KAT.
  #
  # The four scalar ones close by `rfl`. The two loop ones take an induction
  # and so carry `Classical.choice` as well, from `omega` and from the
  # `dite`/`ite` lemmas — standard, kernel-checked, and not a native axiom.
  "Go.Fips140.Subtle.Derived.byteEq_derived_eq"
  "Go.Fips140.Subtle.Derived.eq_derived_eq"
  "Go.Fips140.Subtle.Derived.select_derived_eq"
  "Go.Fips140.Subtle.Derived.lessOrEq_derived_eq"
  "Go.Fips140.Subtle.Derived.compare_derived_eq"
  "Go.Fips140.Subtle.Derived.compare_derived_eq_of_size"
  "Go.Fips140.Subtle.Derived.compare_derived_eq_of_ne"
  "Go.Fips140.Subtle.Derived.copy_derived_eq"
  "Go.Fips140.Subtle.Derived.copy_panics_of_ne"
  # The exact-AST assertions, in theorem form. These are the controller's
  # replacement for the brief's `toExternal` round-trip; see Tests/Derived.lean.
  "Go.Fips140.Subtle.Derived.compareAst_eq"
  "Go.Fips140.Subtle.Derived.copyAst_eq"
  # Task 10's loop-to-fold theorem — spec SUCCESS CRITERION 3. The headline is
  # `forCount_eq_foldl`; `iterate_eq_foldl` is the induction it rests on and is
  # listed separately because it is the axiom-free core (the loop really is a
  # fold, with nothing assumed about the step), while the two `forCount` forms
  # pick up `Classical.choice` from the `ite`/`dite` lemmas on the way out.
  # `forCount_pure_eq_foldl` is the plain-`List.foldl` reading, for the
  # return-free bodies where it holds.
  "Go.iterate_eq_foldl"
  "Go.iterate_eq_foldl_range"
  "Go.forCount_iterate"
  "Go.forCount_eq_foldl"
  "Go.iterate_pure_eq_foldl"
  "Go.forCount_pure_eq_foldl"
  # Fix round 1: `loopBound bv = some n` already IMPLIES `n < 2 ^ 63`, so
  # `forCount_eq_foldl` carrying no arithmetic hypothesis is redundancy rather
  # than luck. In the gate because it is the justification for an absent
  # hypothesis, which is exactly the kind of claim that should be checked.
  "Go.loopBound_lt"
  # Fix round 1: the plain-`foldl` reading's hypothesis used to be
  # unsatisfiable for every real body. These are the two impossibility proofs
  # and the REAL instance that replaced the vacuous one, so a regression to the
  # `∀ s` form would show up here. They live in `Fips140/SubtleDerived.lean`
  # and not in `Tests/` precisely so this gate can see them — it imports
  # `GoFips140Lean` alone, and a theorem the gate cannot see is one whose axiom
  # footprint nobody checks.
  "Go.Fips140.Subtle.Derived.no_total_f_accBody"
  "Go.Fips140.Subtle.Derived.no_total_f_cpyBody"
  "Go.Fips140.Subtle.Derived.accT_accEnv"
  "Go.Fips140.Subtle.Derived.accT_pure"
  "Go.Fips140.Subtle.Derived.compare_pure_fold"
  # Task 10's re-pointing: the differential KAT, stated against the DERIVED
  # definitions rather than only against the transliterations in `Legacy`. This
  # is what makes the derived route the one the project's Go-agreement evidence
  # is attached to. The four scalar ones `decide` the evaluator over the parsed
  # Go AST directly; the two loop ones chain their bridge with the KAT, because
  # `decide` over the loop evaluator does not finish at acceptable cost.
  "Go.Fips140.Subtle.Derived.byteEq_derived_kat"
  "Go.Fips140.Subtle.Derived.eq_derived_kat"
  "Go.Fips140.Subtle.Derived.select_derived_kat"
  "Go.Fips140.Subtle.Derived.lessOrEq_derived_kat"
  "Go.Fips140.Subtle.Derived.cmpVec_bounded"
  "Go.Fips140.Subtle.Derived.cpyVec_ok"
  "Go.Fips140.Subtle.Derived.compare_derived_kat"
  "Go.Fips140.Subtle.Derived.copy_derived_kat"
)

mkdir -p .build
{
  echo "import GoFips140Lean"
  for t in $THEOREMS; do echo "#print axioms $t"; done
} > .build/AxiomCheck.lean

echo "axiom gate: checking ${#THEOREMS} theorems"
out="$(lake env lean .build/AxiomCheck.lean 2>&1)" || {
  echo "axiom gate: FAILED to elaborate"; echo "$out"; exit 1
}
echo "$out"

rc=0

# Nothing may be proved by sorry, ever.
if echo "$out" | grep -q "sorryAx"; then
  echo "axiom gate: FAIL — sorryAx present"
  rc=1
fi

# Native bv_decide axioms only where explicitly allowed.
echo "$out" | tr ',' '\n' | grep -o "[A-Za-z0-9_.]*_native\.bv_decide\.ax[A-Za-z0-9_]*" | while read -r ax; do
  thm="${ax%%._native*}"
  if (( ${ALLOW_NATIVE[(I)$thm]} == 0 )); then
    echo "axiom gate: FAIL — $thm carries a native bv_decide axiom and is not in ALLOW_NATIVE"
    echo 1 > .build/axiom-gate-failed
  fi
done

[[ -f .build/axiom-gate-failed ]] && { rm -f .build/axiom-gate-failed; rc=1; }

if (( rc == 0 )); then
  echo "axiom gate: PASS"
else
  echo "axiom gate: FAIL"
fi
exit $rc
