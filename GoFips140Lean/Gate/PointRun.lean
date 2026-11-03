import GoFips140Lean.Compose.Calls
import GoFips140Lean.Arith.ModArith
import GoFips140Lean.Phase1.NistecHarness
import GoFips140Lean.Spec.Curve

/-! # Running a nistec point function with patched calls

What the point theorems of every curve share, independent of the curve and
of how its points hold their coordinates:

* `runProgS` and `runNistecS`: `runProg` and `runNistec` with every call
  answered by `stubbed prog stubs`, and `runProg_eq_S`, `runNistec_eq_S`:
  they equal the real runs whenever the stubs are sound (`stubbed_eq`,
  GoFips140Lean/Compose/Calls.lean);
* `obs k`: what a run leaves that a harness reads, the returned value and
  the first `k` heap cells;
* `ptP P`: the point `P` as a struct of three Elements, the harness's
  operand value (`nPoint`);
* `selP c P1 P2`: the point a coordinate-wise `Select(p1, p2, c)` leaves, as
  the `Select` stub computes it.

GoFips140Lean/Gate/P256Points.lean keeps its own names for these, as
abbreviations of the ones here.
-/

namespace Go.Gate.PointRun

open Go Go.Compose Go.Arith Go.Spec
open Go.Phase1.NistecFiat (elementValue)

/-- `runProg` with every call answered by `stubbed prog stubs`. -/
def runProgS (prog : Program) (stubs : List (String × Stub)) (fuel : Nat) (f : String)
    (args : List GoValue) (st : State) : Except GoPanic (Option GoValue × State) :=
  match fuel with
  | 0 => .error .outOfFuel
  | n + 1 => invoke prog (stubbed prog stubs n) f args st

/-- `runNistec` with every call answered by `stubbed prog stubs`. -/
def runNistecS (stubs : List (String × Stub)) (prog : Program) (vars : List (String × GoValue))
    (fn : String) (args : List GoValue) (ops : List GoValue := [])
    (fuel : Nat := Phase1.Nistec.nistecFuel) : Option (Option GoValue × State) := do
  match runProgS prog stubs fuel fn args (← Phase1.Nistec.loadState vars ops) with
  | .ok r => some r
  | .error _ => none

theorem runProg_eq_S {prog : Program} {stubs : List (String × Stub)} (h : StubSound prog stubs)
    (fuel : Nat) (f : String) (args : List GoValue) (st : State) :
    runProg prog fuel f args st = runProgS prog stubs fuel f args st := by
  cases fuel <;> simp only [runProg, runProgS, stubbed_eq h]

theorem runNistec_eq_S {prog : Program} {stubs : List (String × Stub)} (h : StubSound prog stubs)
    (vars : List (String × GoValue)) (fn : String) (args ops : List GoValue) (fuel : Nat) :
    Phase1.Nistec.runNistec prog vars fn args ops fuel = runNistecS stubs prog vars fn args ops fuel := by
  simp only [Phase1.Nistec.runNistec, runNistecS, runProg_eq_S h]
  cases Phase1.Nistec.loadState vars ops with
  | none => rfl
  | some st => cases runProgS prog stubs fuel fn args st <;> rfl

/-- What a run leaves that the harness reads: the returned value and the
    first `k` heap cells. -/
def obs (k : Nat) (o : Option (Option GoValue × State)) : Option (Option GoValue × List GoValue) :=
  o.map fun r => (r.1, r.2.heap.take k)

/-- The point `P` as the harness's operand value (`nPoint`): a struct of three
    Elements. -/
def ptP {n : Nat} (P : MPoint n) : GoValue :=
  .strct [("x", elementValue P.x), ("y", elementValue P.y), ("z", elementValue P.z)]

/-- The point a coordinate-wise `Select(p1, p2, c)` leaves, written as the
    stub computes it: `modSelect c` of `p2`'s and `p1`'s coordinates. -/
def selP {n : Nat} (c : UInt64) (P1 P2 : MPoint n) : MPoint n :=
  ⟨modSelect c P2.x P1.x, modSelect c P2.y P1.y, modSelect c P2.z P1.z⟩

theorem selP_zero {n : Nat} (P1 P2 : MPoint n) : selP 0 P1 P2 = P2 := by
  simp only [selP, (modSelect_correct _ _).1]

theorem selP_one {n : Nat} (P1 P2 : MPoint n) : selP 1 P1 P2 = P1 := by
  simp only [selP, (modSelect_correct _ _).2]

end Go.Gate.PointRun
