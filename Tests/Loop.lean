/-
  Tests/Loop.lean — the loop-to-fold theorem, exercised rather than admired.

  `Go.forCount_eq_foldl` (spec SUCCESS CRITERION 3) is a universally quantified
  statement, and a universally quantified statement can be true and useless: if
  its hypotheses never hold on a real loop, or if the fold it equates to never
  runs an iteration, nothing has been shown. This file is the check that it is
  neither.

  Four things are pinned:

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

  4. **The plain-`foldl` reading has a REAL instance.** Section 5 exercises
     `compare_pure_fold` — the library's instance for
     `ConstantTimeCompare`'s loop, with nothing left assumed beyond the two
     side conditions Task 9's own bridges carry — and records why the EARLIER
     version of that theorem had no real instance at all.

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

/-! ## 4. Zero iterations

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

/-! ## 5. The plain-`foldl` reading, and its REAL instance

  ### FIX ROUND 1: this section used to be VACUOUS

  **It used to contain a theorem that constrained nothing, placed under a
  header promising to exclude exactly that.** It read

  ```lean
  theorem compare_pure_fold (f : Nat → State → State)
      (hf : ∀ k s, loopStep "i" accBody k s = .ok (f k s, .fallthrough)) : …
  ```

  and `hf` is **unsatisfiable**: step `accBody` in a state with no `x`/`y`
  bindings and the index lookup fails, so the step is `.error .typeError` and
  no total `f` exists. The prose that went with it claimed
  `forCount_pure_eq_foldl` "applies to the compare loop", which was false, and
  the task report suggested each caller supply "its own `accStep_eq`-style
  lemma", which cannot work either — `accStep_eq` is stated at `accEnv x y acc`
  and never for all states, which is precisely the information the `∀ s`
  hypothesis was pretending not to need.

  `Go/Loop.lean`'s `forCount_pure_eq_foldl` now takes its purity hypothesis
  RELATIVE to an invariant and an index bound, and there is a genuine instance
  of it for `ConstantTimeCompare` with nothing left assumed.

  ### The instance lives in the LIBRARY, not here

  `Fips140/SubtleDerived.lean` holds `no_total_f_accBody`,
  `no_total_f_cpyBody`, `accT`, `AccShape`, `accT_accEnv`, `accT_pure` and
  `compare_pure_fold`, and all five theorems are in `tools/check-axioms.sh`.
  That placement is deliberate: **the axiom gate imports `GoFips140Lean`
  alone**, so a theorem in `Tests/` is one whose axiom footprint nobody
  checks — and the whole point of this round was that an unchecked claim had
  gone wrong. Re-proving them here would be a second copy that could drift, so
  this section exercises the library's versions instead. -/

/-- The impossibility really is about the embedded bodies and not a quirk of
    how it was stated: re-derived here from the library theorem. -/
theorem no_pure_f_for_compare :
    ¬ ∃ f : Nat → State → State,
      ∀ k s, loopStep "i" accBody k s = .ok (f k s, .fallthrough) :=
  Go.Fips140.Subtle.Derived.no_total_f_accBody

/-- And for the copy loop. -/
theorem no_pure_f_for_copy :
    ¬ ∃ f : Nat → State → State,
      ∀ k s, loopStep "i" cpyBody k s = .ok (f k s, .fallthrough) :=
  Go.Fips140.Subtle.Derived.no_total_f_cpyBody

/-- The library's `compare_pure_fold`, instantiated at the concrete 3-byte
    case, so the plain-`foldl` reading is exercised on real data and not only
    quantified over. -/
theorem compare_pure_fold_x3 :
    evalStmt { env := accEnv x3 y3 0, store := twoStore x3 y3 }
      (.forCount "i" (.len (.var "x")) accBody)
    = .ok ((List.range 3).foldl (fun s k => accT x3 y3 k s)
        { env := accEnv x3 y3 0, store := twoStore x3 y3 }, .fallthrough) :=
  compare_pure_fold x3 y3 rfl (by decide) 0

-- NOT vacuous: the plain fold reaches `v = 7`, the same answer the wrapped
-- fold and the loop itself give in section 2. If the three disagreed, one of
-- them would be about a different loop.
#guard (((List.range 3).foldl (fun s k => accT x3 y3 k s)
    { env := accEnv x3 y3 0, store := twoStore x3 y3 }).env.lookup "v")
  = some (GoValue.u8 7)

-- The empty case through the plain fold too: zero iterations, `v` untouched.
#guard (((List.range 0).foldl (fun s k => accT x0 x0 k s)
    { env := accEnv x0 x0 0, store := twoStore x0 x0 }).env.lookup "v")
  = some (GoValue.u8 0)

/-! ## 6. `hn` already implies the `< 2 ^ 63` bound

  `loopBound_lt` is fix round 1's other addition: `forCount_eq_foldl` needing
  no arithmetic hypothesis is REDUNDANCY and not luck, because `hn` carries the
  fact already. Instantiated here on a real bound. -/

theorem bound_lt_instance : (3 : Nat) < 2 ^ 63 :=
  loopBound_lt (GoValue.i64 3) 3 rfl

end Tests.Loop
