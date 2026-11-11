/-
  Tests/SHA512Indicator.lean — which proofs use the declared
  `fips140.RecordApproved` body.

  The gate's `GATE-DECLARED-VIA` list over-approximates: every theorem about
  `sha512Prog` reaches the program's entry, which contains the declared
  function. This module is exact for the lemmas it names (`declaredUsers`):
  `reachedThms` walks a theorem's statement
  and proof through the constants they use, following a reached constant
  further only when it is a theorem (never through a definition), and the
  checks below fail unless the general forms (`generalForms`) do not reach
  the lemmas that unfold the declared body, while the discharged forms
  (`dischargedForms`) do, so the walk is shown able to find them.

  Limit: the walk follows theorems only. A Prop-valued definition or instance
  wrapping one of the lemmas would hide the reliance from it; there is none
  today.
-/
import GoFips140Lean.Gate.Sha512Hash
import GoFips140Lean.Gate.Sha512Steps

open Lean Meta

namespace Go.Tests.SHA512Indicator

/-- Every constant reached from `start`'s statement and proof by
    `Expr.getUsedConstants`, following a reached constant further only when
    it is a theorem (its type and value). -/
def reachedThms (env : Environment) (start : Name) (fuel : Nat := 1000000) :
    Except String NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : List Name := [start]
  let mut fuel := fuel
  while !todo.isEmpty do
    if fuel == 0 then
      return .error s!"the walk from {start} ran out of fuel with {todo.length} constants still to visit"
    fuel := fuel - 1
    match todo with
    | [] => break
    | c :: rest =>
      todo := rest
      if seen.contains c then continue
      seen := seen.insert c
      match env.find? c with
      | some (.thmInfo t) =>
        todo := (t.type.getUsedConstants ++ t.value.getUsedConstants).toList ++ todo
      | _ => pure ()
  return .ok seen

/-- `reachedThms`, failing when the walk runs out of fuel. -/
def reached (env : Environment) (start : Name) (fuel : Nat := 1000000) : MetaM NameSet := do
  match reachedThms env start fuel with
  | .ok r => pure r
  | .error e => throwError "{e}"

/-- The forms that take the indicator as a hypothesis. -/
def generalForms : List Name :=
  [`Go.Gate.Sha512Hash.sum_eq_of, `Go.Gate.Sha512Steps.steps_ref,
   `Go.Gate.Sha512Steps.sha_steps_of]

/-- The forms that discharge it from the linked program. -/
def dischargedForms : List Name := [`Go.Gate.Sha512Hash.sum_eq, `Go.Gate.Sha512Steps.sha_steps]

/-- The lemmas in which the declared body is used. -/
def declaredUsers : List Name :=
  [`Go.Gate.Sha512Hash.lookup_recordApproved, `Go.Gate.Sha512Hash.recordApproved_eq,
   `Go.Gate.Indicator.indicatorNoop_of_lookup, `Go.Phase2.Indicator.recordApprovedFn]

-- (a) no general form reaches a lemma that uses the declared body
#eval show MetaM Unit from do
  let env ← getEnv
  for t in generalForms do
    unless env.contains t do throwError "{t} is not in the environment"
    let r ← reached env t
    for u in declaredUsers do
      if r.contains u then throwError "{t} reaches {u}"

-- (b) every discharged form does reach `recordApproved_eq`
#eval show MetaM Unit from do
  let env ← getEnv
  for t in dischargedForms do
    unless env.contains t do throwError "{t} is not in the environment"
    unless (← reached env t).contains `Go.Gate.Sha512Hash.recordApproved_eq do
      throwError "{t} does not reach Go.Gate.Sha512Hash.recordApproved_eq"

end Go.Tests.SHA512Indicator
