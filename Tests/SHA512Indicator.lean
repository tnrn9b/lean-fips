/-
  Tests/SHA512Indicator.lean — which proofs use the declared
  `fips140.RecordApproved` body.

  The gate's `GATE-DECLARED-VIA` list over-approximates: every theorem about
  `sha512Prog` reaches the program's entry, which contains the declared
  function. This module is exact. `reachedThms` walks a theorem's statement
  and proof through the constants they use, following a reached constant
  further only when it is a theorem (never through a definition), and the
  checks below fail unless the general forms (`generalForms`) do not reach
  the lemmas that unfold the declared body, while the discharged forms
  (`dischargedForms`) do, so the walk is shown able to find them.
-/
import GoFips140Lean.Gate.Sha512Hash

open Lean Meta

namespace Go.Tests.SHA512Indicator

/-- Every constant reached from `start`'s statement and proof by
    `Expr.getUsedConstants`, following a reached constant further only when
    it is a theorem (its type and value). -/
def reachedThms (env : Environment) (start : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : List Name := [start]
  let mut fuel := 1000000
  while fuel > 0 do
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
  return seen

/-- The forms that take the indicator as a hypothesis. -/
def generalForms : List Name := [`Go.Gate.Sha512Hash.sum_eq_of]

/-- The forms that discharge it from the linked program. -/
def dischargedForms : List Name := [`Go.Gate.Sha512Hash.sum_eq]

/-- The lemmas in which the declared body is used. -/
def declaredUsers : List Name :=
  [`Go.Gate.Sha512Hash.lookup_recordApproved, `Go.Gate.Sha512Hash.recordApproved_eq,
   `Go.Gate.Indicator.indicatorNoop_of_lookup]

-- (a) no general form reaches a lemma that uses the declared body
#eval show MetaM Unit from do
  let env ← getEnv
  for t in generalForms do
    unless env.contains t do throwError "{t} is not in the environment"
    let r := reachedThms env t
    for u in declaredUsers do
      if r.contains u then throwError "{t} reaches {u}"

-- (b) every discharged form does reach `recordApproved_eq`
#eval show MetaM Unit from do
  let env ← getEnv
  for t in dischargedForms do
    unless env.contains t do throwError "{t} is not in the environment"
    unless (reachedThms env t).contains `Go.Gate.Sha512Hash.recordApproved_eq do
      throwError "{t} does not reach Go.Gate.Sha512Hash.recordApproved_eq"

end Go.Tests.SHA512Indicator
