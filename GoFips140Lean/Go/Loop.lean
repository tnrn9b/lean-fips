/-
  Go/Loop.lean — the loop-to-fold theorem.

  `Go.forCount_eq_foldl`, which the spec names as SUCCESS CRITERION 3: running
  `for i := 0; i < bound; i++ { body }` equals folding the body's state
  transformer over `List.range bound`.

  ## Why this file exists at all, rather than a declared rewrite rule

  The design chose STAGED LOWERING over a declared loop-to-fold rule. A
  declared rule would be an axiom about the fragment: the loop is a fold
  BECAUSE WE SAID SO, and nothing would check it. Staged lowering makes the
  loop a plain structural recursion (`Go.iterate`) and leaves the fold
  equation to be PROVED. This file is the proof, and `iterate`'s shape — a
  `Nat` recursion lifted out of the mutual group, taking `step` as a
  parameter — is what makes the induction available. See the "Termination"
  note in `Go/Semantics.lean`.

  ## Why a new file and not `Go/Semantics.lean`

  The brief's file list says to modify `Go/Semantics.lean`. A Task 7 ruling
  froze that file, so the theorem lives here instead and `Semantics.lean` is
  untouched. Nothing is lost: `iterate` is already `def`ined there with `step`
  as a parameter, which is exactly the interface this proof needs, so no
  change to it was required.

  ## What "the body's state transformer" is, precisely

  `forCount` hands `iterate` a closure that does three things per iteration:
  binds the counter `i` to `GoValue.i64 (Int64.ofNat k)`, runs
  `evalStmtList body`, and cuts the iteration's own bindings back off with
  `scopeOut`. `loopStep` below is that closure, named. It is NOT just
  `evalStmtList body`: the binding and the scoping are part of one iteration,
  and a fold statement that dropped them would be about a different loop.

  ## The fold SHORT-CIRCUITS, because the loop does

  A Go loop body can `return`, and it can `panic`. `iterate` stops on either.
  So the fold's combining function (`stepFold`) carries the same two stops:
  once the accumulator is a `.returned` or an `.error`, every later index is a
  no-op. Folding a plain state transformer would be a strictly weaker claim
  that silently excluded every body with a `return` in it — which includes
  `ConstantTimeCompare`'s sibling guards and anything the fragment grows next.
  `iterate_pure_eq_foldl` at the end of this file is the plain-`foldl` reading,
  stated for the return-free bodies where it is actually true.

  ## WHAT HYPOTHESES THIS THEOREM CARRIES, AND WHY NOT MORE

  `forCount_eq_foldl` carries exactly the two side conditions `forCount`'s own
  rule imposes, and no arithmetic bound:

  * `loopBoundSafe i bound body` — the bound-evaluated-once guard. Without it
    `forCount` refuses the loop outright, so there is no fold to equate it to.
  * `evalExpr st bound = some bv` and `loopBound bv = some n` — the bound
    evaluates, to an `int`, giving `n` iterations. Without it the loop is
    `.error .typeError` and again there is nothing to equate.

  **It does NOT carry the `< 2 ^ 63` bound that Task 9's two loop bridges
  carry, and that is not an oversight.** That bound is there because those
  bridges relate the counter BACK TO A `Nat` INDEX: `countOf` refuses a
  negative signed count, `Int64.ofNat (2 ^ 63)` is negative, so `x[i]` is
  refused past that point and the model and the transliteration genuinely
  disagree. This theorem never reads the counter. `Int64.ofNat k` appears
  inside `loopStep` on BOTH sides of the equation, identically, so whatever
  the body does with a wrapped counter it does the same way in the loop and in
  the fold. Adding the bound here would be stating a restriction the proof
  does not need, which is its own kind of dishonesty.

  ## SCOPE

  Functional correctness only. Nothing here says anything about timing.
-/
import GoFips140Lean.Go.Analysis
import GoFips140Lean.Go.Semantics
import GoFips140Lean.Go.Syntax
import GoFips140Lean.Go.Value

namespace Go

/-! ## The two halves of the statement -/

/-- One iteration of `forCount i _ body`, named. **Definitionally the closure
    `Semantics.lean`'s `forCount` case passes to `iterate`** — `forCount_iterate`
    below closes on that, so this is a name for it and not a second copy that
    could drift.

    The three things it does are the counter binding, the body, and
    `scopeOut`; see this file's header on why all three belong to "the body's
    state transformer". -/
def loopStep (i : String) (body : List GoStmt) (k : Nat) (stk : State) :
    Except GoPanic (State × Flow) := do
  let stIn : State :=
    { stk with env := (i, GoValue.i64 (Int64.ofNat k)) :: stk.env }
  let (stOut, fl) ← evalStmtList stIn body
  .ok ({ stOut with env := scopeOut stk.env.length stOut.env }, fl)

/-- The fold's combining function: run `step` at index `k` on the accumulated
    state, UNLESS the accumulator has already stopped.

    The two stopped cases are the loop's own two stops, and they are why the
    fold is over `Except GoPanic (State × Flow)` rather than over `State`:

    * `.error p` — the body panicked (`GoPanic.msg`) or the fragment refused
      it (`.typeError`). Nothing after it runs.
    * `.ok (st, .returned v)` — the body executed a `return`. The loop stops
      and carries the value out.

    A `.ok (st, .fallthrough)` is the only accumulator that advances. -/
def stepFold (step : Nat → State → Except GoPanic (State × Flow))
    (acc : Except GoPanic (State × Flow)) (k : Nat) :
    Except GoPanic (State × Flow) :=
  match acc with
  | .error p => .error p
  | .ok (st, .returned v) => .ok (st, .returned v)
  | .ok (st, .fallthrough) => step k st

/-! ## The two absorbing accumulators

  Both stopped accumulators are FIXED POINTS of the fold, which is what makes
  the short-circuit in `stepFold` match `iterate`'s early exit rather than
  merely resemble it. Each is an induction over the index list. -/

/-- A panic absorbs the rest of the fold. -/
theorem foldl_stepFold_error (step : Nat → State → Except GoPanic (State × Flow)) :
    ∀ (l : List Nat) (p : GoPanic),
      l.foldl (stepFold step) (.error p) = .error p := by
  intro l
  induction l with
  | nil => intro p; rfl
  | cons a rest ih =>
      intro p
      show rest.foldl (stepFold step) (stepFold step (.error p) a) = _
      show rest.foldl (stepFold step) (.error p) = _
      exact ih p

/-- A `return` absorbs the rest of the fold. -/
theorem foldl_stepFold_returned (step : Nat → State → Except GoPanic (State × Flow)) :
    ∀ (l : List Nat) (st : State) (v : Option GoValue),
      l.foldl (stepFold step) (.ok (st, .returned v)) = .ok (st, .returned v) := by
  intro l
  induction l with
  | nil => intro st v; rfl
  | cons a rest ih =>
      intro st v
      show rest.foldl (stepFold step) (stepFold step (.ok (st, Flow.returned v)) a) = _
      show rest.foldl (stepFold step) (.ok (st, Flow.returned v)) = _
      exact ih st v

/-! ## The induction

  **This is the whole point of `iterate` being a plain structural recursion on
  its own `Nat`.** The induction is on the fuel, with the start index and the
  state both generalised — both move, which is why the statement is in this
  shape rather than fixed at `k = 0`.

  `List.range' k n` is the index window `[k, k+n)`, which is what a run of
  `iterate step k n` visits. `List.range' k (n+1) = k :: List.range' (k+1) n`
  holds by `rfl`, so the cons step lines up with `iterate`'s own. -/

/-- **`iterate` is a fold over its index window.** Unconditional: no bound on
    `n`, on `k`, or on the state, and nothing assumed about `step`. -/
theorem iterate_eq_foldl (step : Nat → State → Except GoPanic (State × Flow)) :
    ∀ (n k : Nat) (st : State),
      iterate step k n st
        = (List.range' k n).foldl (stepFold step) (.ok (st, .fallthrough)) := by
  intro n
  induction n with
  | zero => intro k st; rfl
  | succ m ih =>
      intro k st
      have hrange : List.range' k (m + 1) = k :: List.range' (k + 1) m := rfl
      have hrhs : (List.range' k (m + 1)).foldl (stepFold step)
            (.ok (st, Flow.fallthrough))
          = (List.range' (k + 1) m).foldl (stepFold step) (step k st) := by
        rw [hrange]
        show (List.range' (k + 1) m).foldl (stepFold step)
          (stepFold step (.ok (st, Flow.fallthrough)) k) = _
        rfl
      have hlhs : iterate step k (m + 1) st
          = (match step k st with
             | .error p => .error p
             | .ok (st', .returned v) => .ok (st', Flow.returned v)
             | .ok (st', .fallthrough) => iterate step (k + 1) m st') := by
        show (do match ← step k st with
              | (st', .returned v) => Except.ok (st', Flow.returned v)
              | (st', .fallthrough) => iterate step (k + 1) m st') = _
        cases step k st with
        | error p => rfl
        | ok pr => obtain ⟨st', fl⟩ := pr; cases fl with
          | fallthrough => rfl
          | returned v => rfl
      rw [hlhs, hrhs]
      cases hs : step k st with
      | error p => rw [foldl_stepFold_error step _ p]
      | ok pr =>
          obtain ⟨st', fl⟩ := pr
          cases fl with
          | returned v => rw [foldl_stepFold_returned step _ st' v]
          | fallthrough => exact ih (k + 1) st'

/-- `iterate` from zero is a fold over `List.range n`. The `k = 0`
    instantiation, which is the only one `forCount` uses. -/
theorem iterate_eq_foldl_range (step : Nat → State → Except GoPanic (State × Flow))
    (n : Nat) (st : State) :
    iterate step 0 n st
      = (List.range n).foldl (stepFold step) (.ok (st, .fallthrough)) := by
  rw [List.range_eq_range']
  exact iterate_eq_foldl step n 0 st

/-! ## From `iterate` to `forCount` -/

/-- `forCount` IS `iterate (loopStep i body) 0 n`, once its two side
    conditions hold. This is where `loopStep` is identified with the closure
    in `Semantics.lean`: the `show` spells that closure out and `rfl` closes
    the identification, so `loopStep` cannot drift away from it without this
    theorem failing. -/
theorem forCount_iterate (st : State) (i : String) (bound : GoExpr)
    (body : List GoStmt) (bv : GoValue) (n : Nat)
    (hsafe : loopBoundSafe i bound body = true)
    (hbv : evalExpr st bound = some bv) (hn : loopBound bv = some n) :
    evalStmt st (.forCount i bound body) = iterate (loopStep i body) 0 n st := by
  show (if !loopBoundSafe i bound body then .error GoPanic.typeError
        else do
          let b ← reqVal (evalExpr st bound)
          let m ← reqVal (loopBound b)
          iterate (fun k stk => do
              let stIn : State :=
                { stk with env := (i, GoValue.i64 (Int64.ofNat k)) :: stk.env }
              let (stOut, fl) ← evalStmtList stIn body
              .ok ({ stOut with env := scopeOut stk.env.length stOut.env }, fl))
            0 m st) = _
  rw [hsafe]
  show (do
      let b ← reqVal (evalExpr st bound)
      let m ← reqVal (loopBound b)
      iterate (loopStep i body) 0 m st) = _
  rw [hbv]
  show (do
      let m ← reqVal (loopBound bv)
      iterate (loopStep i body) 0 m st) = _
  rw [hn]
  rfl

/-- **SUCCESS CRITERION 3.** Running `forCount i bound body` — Go's
    `for i := 0; i < bound; i++ { body }` — equals folding the body's state
    transformer over `List.range bound`.

    `n` is the bound's value as an iteration count, so `List.range n` is
    literally `0, 1, …, n-1`: the indices the counter takes. `loopStep i body`
    is one iteration (counter binding, body, scope restoration) and `stepFold`
    threads it with the loop's own two stops, a `return` and a panic.

    The hypotheses are `forCount`'s own two side conditions and nothing more;
    in particular there is NO `< 2 ^ 63` bound, and this file's header says
    why that is honest rather than lucky. -/
theorem forCount_eq_foldl (st : State) (i : String) (bound : GoExpr)
    (body : List GoStmt) (bv : GoValue) (n : Nat)
    (hsafe : loopBoundSafe i bound body = true)
    (hbv : evalExpr st bound = some bv) (hn : loopBound bv = some n) :
    evalStmt st (.forCount i bound body)
      = (List.range n).foldl (stepFold (loopStep i body))
          (.ok (st, .fallthrough)) := by
  rw [forCount_iterate st i bound body bv n hsafe hbv hn]
  exact iterate_eq_foldl_range (loopStep i body) n st

/-! ## The plain-`foldl` reading, for the bodies where it holds

  `forCount_eq_foldl` folds over `Except GoPanic (State × Flow)` because a Go
  body can `return` or panic. For a body that does NEITHER — a pure state
  transformer, which is what `ConstantTimeCompare`'s and `ConstantTimeCopy`'s
  loop bodies are — the `Except` and the `Flow` both fall away and the loop is
  a `List.foldl` of that transformer over the index range, with no wrapper at
  all. That is the shape the phrase "folding the body's state transformer over
  `List.range bound`" most directly describes, so it is stated here too rather
  than left as a consequence a reader has to extract.

  It is a SPECIALISATION and not a weakening: it is about a step of the
  restricted form, not about a restricted range of `n`. -/

/-- A return-free, panic-free iteration folds with no wrapper. -/
theorem iterate_pure_eq_foldl (f : Nat → State → State) :
    ∀ (n k : Nat) (st : State),
      iterate (fun j s => .ok (f j s, .fallthrough)) k n st
        = .ok ((List.range' k n).foldl (fun s j => f j s) st, .fallthrough) := by
  intro n
  induction n with
  | zero => intro k st; rfl
  | succ m ih =>
      intro k st
      show iterate (fun j s => Except.ok (f j s, Flow.fallthrough)) (k + 1) m (f k st) = _
      rw [ih (k + 1) (f k st)]
      have hrange : List.range' k (m + 1) = k :: List.range' (k + 1) m := rfl
      rw [hrange]
      rfl

/-- `forCount` on a return-free, panic-free body is `List.foldl` of that
    body's state transformer over `List.range n`. The literal reading of
    success criterion 3, for the bodies it applies to. -/
theorem forCount_pure_eq_foldl (st : State) (i : String) (bound : GoExpr)
    (body : List GoStmt) (bv : GoValue) (n : Nat) (f : Nat → State → State)
    (hsafe : loopBoundSafe i bound body = true)
    (hbv : evalExpr st bound = some bv) (hn : loopBound bv = some n)
    (hpure : ∀ k s, loopStep i body k s = .ok (f k s, .fallthrough)) :
    evalStmt st (.forCount i bound body)
      = .ok ((List.range n).foldl (fun s k => f k s) st, .fallthrough) := by
  rw [forCount_iterate st i bound body bv n hsafe hbv hn]
  have hstep : loopStep i body = fun j s => Except.ok (f j s, Flow.fallthrough) := by
    funext j s; exact hpure j s
  rw [hstep, List.range_eq_range']
  exact iterate_pure_eq_foldl f n 0 st

end Go
