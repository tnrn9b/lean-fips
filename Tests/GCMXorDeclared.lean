/-
  Tests/GCMXorDeclared.lean — which proofs use the declared
  `subtle.XORBytes` body.

  The GCM theorems take `XorBytesSpec gcmProg` as a hypothesis, stated in
  Go's terms; `xorBytesSpec_gcm` discharges it from the linked entry
  (`lookup_xorBytes`, a literal the kernel pins to the declared
  `xorBytesFn`). As in Tests/SHA512Indicator.lean, `reachedThms` walks a
  theorem's statement and proof through the constants they use, following a
  reached constant further only when it is a theorem, and the checks below
  fail unless the general forms (`generalForms`) do not reach the lemmas
  that use the declared body (`declaredUsers`), while the harness's
  theorems (`dischargedForms`) reach `xorBytesSpec_gcm`, so the walk is
  shown able to find it.

  Limit: the walk follows theorems only. A Prop-valued definition or
  instance wrapping one of the lemmas would hide the reliance from it; there
  is none today.
-/
import GoFips140Lean.Gate.GcmHarness

open Lean Meta

namespace Go.Tests.GCMXorDeclared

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

/-- The forms that take `XorBytesSpec gcmProg` as a hypothesis. -/
def generalForms : List Name :=
  [`Go.Gate.GcmCtr.gcmCounterCrypt_call, `Go.Gate.GcmAuth.gcmAuth_call,
   `Go.Gate.GcmSeal.gcmSeal_eq, `Go.Gate.GcmSeal.gcmOpen_ok, `Go.Gate.GcmSeal.gcmOpen_fail]

/-- The forms that discharge it from the linked program. -/
def dischargedForms : List Name :=
  [`Go.Gate.GcmHarness.gcmSeal_ok, `Go.Gate.GcmHarness.gcmOpen_ok',
   `Go.Gate.GcmHarness.gcmOpen_fail', `Go.Gate.GcmHarness.gcm_roundTrip]

/-- The lemmas in which the declared body is used. -/
def declaredUsers : List Name :=
  [`Go.Gate.GcmBody.lookup_xorBytes, `Go.Gate.GcmCtr.xorBytesSpec_of_lookup,
   `Go.Gate.GcmCtr.xorBytesSpec_gcm, `Go.Phase2.XorBytes.xorBytesFn]

-- (a) no general form reaches a lemma that uses the declared body
#eval show MetaM Unit from do
  let env ← getEnv
  for u in declaredUsers do
    unless env.contains u do throwError "{u} is not in the environment"
  for t in generalForms do
    unless env.contains t do throwError "{t} is not in the environment"
    let r ← reached env t
    for u in declaredUsers do
      if r.contains u then throwError "{t} reaches {u}"

-- (b) every discharged form does reach `xorBytesSpec_gcm`
#eval show MetaM Unit from do
  let env ← getEnv
  for t in dischargedForms do
    unless env.contains t do throwError "{t} is not in the environment"
    unless (← reached env t).contains `Go.Gate.GcmCtr.xorBytesSpec_gcm do
      throwError "{t} does not reach Go.Gate.GcmCtr.xorBytesSpec_gcm"

end Go.Tests.GCMXorDeclared
