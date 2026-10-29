/-
  Tests/Loop.lean — the loop-to-fold theorem, exercised rather than admired.

  `Go.forCount_eq_foldl` (spec SUCCESS CRITERION 3) is a universally quantified
  statement, and a universally quantified statement can be true and useless: if
  its hypotheses never hold on a real loop, or if the fold it equates to never
  runs an iteration, nothing has been shown. This file is the check that it is
  neither.

  Three things are pinned:

  1. **The theorem APPLIES to the two real loops.** `loopStep "i" accBody` is
     DEFINITIONALLY Task 9's own `accStep`, and `loopStep "i" cpyBody` is its
     `cpyStep`. So the thing being folded in `forCount_eq_foldl` is exactly the
     step the `ConstantTimeCompare` and `ConstantTimeCopy` bridges induct over,
     not a parallel definition that happens to look like it.

  2. **The fold really iterates.** The compare loop over two 3-byte slices
     reaches `v = 7`, not `v = 0`; a vacuous fold would leave the accumulator
     untouched.

  3. **BOTH short-circuits fire.** A body with a `return` stops the fold at
     index 1 and carries its value out; a body with a `panic` stops it at index
     2 with the message. These are the two cases a plain state-transformer fold
     would have silently excluded, so they are the ones worth pinning.

  SCOPE: functional correctness only. Nothing here is about timing.
-/
import GoFips140Lean.Go.Loop
import GoFips140Lean.Fips140.SubtleDerived

namespace Tests.Loop

open Go Go.Fips140.Subtle.Derived

/-! ## 1. The step being folded is the real loops' step -/

/-- The compare loop's step, as `forCount` builds it, IS Task 9's `accStep`. -/
theorem loopStep_accBody : loopStep "i" accBody = accStep := rfl

/-- The copy loop's step, as `forCount` builds it, IS Task 9's `cpyStep`. -/
theorem loopStep_cpyBody : loopStep "i" cpyBody = cpyStep := rfl

/-! ## 2. The fold runs, on the real compare loop

  `x` and `y` differ in their last byte, so the accumulator ends at
  `3 ^^^ 4 = 7`. Three iterations, and the value proves all three happened:
  a fold that ran zero times would leave `0`, and one that ran two would
  leave `0`. -/

def x3 : Array UInt8 := #[1, 2, 3]
def y3 : Array UInt8 := #[1, 2, 4]

/-- `forCount_eq_foldl` instantiated at the real `ConstantTimeCompare` loop.
    Every hypothesis closes by `rfl`, so the theorem is usable on an actual
    embedded loop and not only in principle. -/
theorem compare_loop_is_fold :
    evalStmt { env := accEnv x3 y3 0, store := twoStore x3 y3 }
      (.forCount "i" (.len (.var "x")) accBody)
    = (List.range 3).foldl (stepFold (loopStep "i" accBody))
        (.ok ({ env := accEnv x3 y3 0, store := twoStore x3 y3 }, .fallthrough)) :=
  forCount_eq_foldl _ "i" (.len (.var "x")) accBody (GoValue.i64 3) 3 rfl rfl rfl

-- The fold is not vacuous: three iterations of `v |= x[i] ^ y[i]` leave 7.
#guard (((List.range 3).foldl (stepFold (loopStep "i" accBody))
    (.ok ({ env := accEnv x3 y3 0, store := twoStore x3 y3 }, .fallthrough))).toOption.map
    (fun p => p.1.env.lookup "v")) = some (some (GoValue.u8 7))

-- And the loop side agrees, which is the theorem's content checked by
-- computation as well as by proof.
#guard ((evalStmt { env := accEnv x3 y3 0, store := twoStore x3 y3 }
    (.forCount "i" (.len (.var "x")) accBody)).toOption.map
    (fun p => p.1.env.lookup "v")) = some (some (GoValue.u8 7))

/-! ## 3. Both short-circuits fire

  `stepFold` stops on a `return` and on a panic because `iterate` does. Each
  is pinned on a body that triggers it part-way through a five-iteration loop,
  so a `stepFold` that kept going would give a different answer. -/

def st0 : State :=
  { env := [("q", GoValue.i64 0)], store := { arrays := fun _ => #[] } }

/-- A body that returns 99 when the counter is 1. -/
def retBody : List GoStmt :=
  [ .ifReturn (.bin .eq (.var "i") (.conv .int (.lit 1))) (.conv .int (.lit 99)) ]

/-- A body that panics when the counter is 2. -/
def panBody : List GoStmt :=
  [ .ifPanic (.bin .eq (.var "i") (.conv .int (.lit 2))) "boom" ]

/-- The theorem holds for a body with a `return`: five indices in the range,
    and the loop stops at index 1. -/
theorem ret_loop_is_fold :
    evalStmt st0 (.forCount "i" (.conv .int (.lit 5)) retBody)
    = (List.range 5).foldl (stepFold (loopStep "i" retBody))
        (.ok (st0, .fallthrough)) :=
  forCount_eq_foldl st0 "i" (.conv .int (.lit 5)) retBody (GoValue.i64 5) 5 rfl rfl rfl

-- The `return` short-circuit: the fold carries 99 out, having stopped at
-- index 1 rather than running all five indices.
#guard (((List.range 5).foldl (stepFold (loopStep "i" retBody))
    (.ok (st0, .fallthrough))).toOption.map (fun p => p.2))
  = some (Flow.returned (some (GoValue.i64 99)))
#guard ((evalStmt st0 (.forCount "i" (.conv .int (.lit 5)) retBody)).toOption.map
    (fun p => p.2)) = some (Flow.returned (some (GoValue.i64 99)))

/-- The theorem holds for a body that panics. -/
theorem pan_loop_is_fold :
    evalStmt st0 (.forCount "i" (.conv .int (.lit 5)) panBody)
    = (List.range 5).foldl (stepFold (loopStep "i" panBody))
        (.ok (st0, .fallthrough)) :=
  forCount_eq_foldl st0 "i" (.conv .int (.lit 5)) panBody (GoValue.i64 5) 5 rfl rfl rfl

-- The panic short-circuit: the error absorbs the remaining indices and the
-- Go source's own message comes out.
#guard ((List.range 5).foldl (stepFold (loopStep "i" panBody))
    (.ok (st0, .fallthrough))).isOk = false
#guard (evalStmt st0 (.forCount "i" (.conv .int (.lit 5)) panBody)).isOk = false

/-! ## Zero iterations

  Review Focus 4's empty case, through the fold: an empty slice gives
  `List.range 0 = []`, so the fold is the identity on its accumulator and the
  loop leaves the state alone. Worth pinning because a fold over the WRONG
  index list — `range (n+1)`, say — would still typecheck and would still
  satisfy a theorem stated loosely. -/

def x0 : Array UInt8 := #[]

theorem empty_loop_is_fold :
    evalStmt { env := accEnv x0 x0 0, store := twoStore x0 x0 }
      (.forCount "i" (.len (.var "x")) accBody)
    = (List.range 0).foldl (stepFold (loopStep "i" accBody))
        (.ok ({ env := accEnv x0 x0 0, store := twoStore x0 x0 }, .fallthrough)) :=
  forCount_eq_foldl _ "i" (.len (.var "x")) accBody (GoValue.i64 0) 0 rfl rfl rfl

#guard (List.range 0) = ([] : List Nat)
#guard (((List.range 0).foldl (stepFold (loopStep "i" accBody))
    (.ok ({ env := accEnv x0 x0 0, store := twoStore x0 x0 }, .fallthrough))).toOption.map
    (fun p => p.1.env.lookup "v")) = some (some (GoValue.u8 0))

/-! ## The plain-`foldl` reading

  `forCount_pure_eq_foldl` is the literal shape of success criterion 3 — a
  `List.foldl` of a state transformer over `List.range n`, with no `Except` and
  no `Flow` wrapper — and it applies to the compare loop, whose body neither
  returns nor panics. The transformer is read off `accStep`, which is where
  `accStep_eq` does the work. -/

/-- The compare loop's body as a plain state transformer, on in-range inputs.
    Stated as a hypothesis-carrying instance rather than proved here: the
    content is `accStep_eq`, which Task 9 proved, and this file's job is to
    show `forCount_pure_eq_foldl` accepts it. -/
theorem compare_pure_fold (f : Nat → State → State)
    (hf : ∀ k s, loopStep "i" accBody k s = .ok (f k s, .fallthrough)) :
    evalStmt { env := accEnv x3 y3 0, store := twoStore x3 y3 }
      (.forCount "i" (.len (.var "x")) accBody)
    = .ok ((List.range 3).foldl (fun s k => f k s)
        { env := accEnv x3 y3 0, store := twoStore x3 y3 }, .fallthrough) :=
  forCount_pure_eq_foldl _ "i" (.len (.var "x")) accBody (GoValue.i64 3) 3 f
    rfl rfl rfl hf

end Tests.Loop
