/-
  Compose/LoopBreak.lean — a condition loop that ends by `break`; a counted
  loop whose step depends on the iteration number.

  Go's `for ; i < n(); i++ { … }`, with a call in the condition, is lowered to
  `forCond true [call; if i < %t {} else {break}; …]`: the condition is
  always true and the loop is left by the `break`. `iterCond_break_eq` reads
  such a loop as a counted iteration followed by one last step: given a
  measure `μ` (the full iterations left), an invariant `P`, a step that is
  pure and lowers `μ` by one while `μ` is positive, and a step that breaks
  (to `g`) when `μ` is zero, the loop from `st` is `g` after `f` applied
  `μ st` times, and it reports `broke`.

  ## The fuel accounting

  The condition is always true, so every pass spends one unit of loop fuel,
  the breaking pass included: the loop needs exactly `μ st + 1` units.
  `iterCond_break_eq` takes `μ st < n` and `iterCond_break_outOfFuel` is its
  converse, `n ≤ μ st` gives `.error .outOfFuel`.

  A loop that a `break` left reports `broke`; the statement list holding the
  loop carries on after it (`evalStmtList_loop_broke`), so the `break` leaves
  exactly the one loop.

  `forCount_pure_eq_foldl_calls_idx` is Compose/LoopFold.lean's
  `forCount_pure_eq_foldl_calls` with an invariant indexed by the iteration
  number: `P j s` says that `s` is the state at the start of iteration `j`.
  The un-indexed form cannot say that, and a step `f j` that is only right
  from the state of iteration `j` needs it.
-/
import GoFips140Lean.Compose.LoopFold

namespace Go.Compose

open Go

/-! ## The condition loop that ends by `break` -/

/-- **The condition loop that ends by `break`, as a counted iteration.** With
    the condition always true, a pure step lowering the measure by one while
    it is positive, and a step that breaks when it is zero, `μ st + 1` units
    of fuel run the loop to `g` after `f` applied `μ st` times. -/
theorem iterCond_break_eq (cond : State → Except GoPanic Bool)
    (step : State → Except GoPanic (State × Flow)) (f g : State → State)
    (μ : State → Nat) (P : State → Prop)
    (hcond : ∀ s, P s → cond s = .ok true)
    (hstep : ∀ s, P s → 0 < μ s →
      step s = .ok (f s, .fallthrough) ∧ P (f s) ∧ μ (f s) = μ s - 1)
    (hbrk : ∀ s, P s → μ s = 0 → step s = .ok (g s, .broke)) :
    ∀ (n : Nat) (st : State), P st → μ st < n →
      iterCond cond step n st = .ok (g (Nat.repeat f (μ st) st), .broke) := by
  intro n
  induction n with
  | zero => intro st _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ m ih =>
      intro st hP hlt
      rw [iterCond_succ, hcond st hP]
      cases hμ : μ st with
      | zero =>
          rw [hbrk st hP hμ]
          rfl
      | succ k =>
          obtain ⟨hs, hP', hμ'⟩ := hstep st hP (by omega)
          rw [hs]
          show iterCond cond step m (f st) = _
          have hk : μ (f st) = k := by omega
          rw [ih (f st) hP' (by omega), hk, repeat_succ_inner]

/-- The converse accounting: under the same hypotheses, `μ st` units of fuel
    or fewer run out. (The breaking step is never reached then; its
    hypothesis is taken only so that both lemmas are applied alike.) -/
theorem iterCond_break_outOfFuel (cond : State → Except GoPanic Bool)
    (step : State → Except GoPanic (State × Flow)) (f g : State → State)
    (μ : State → Nat) (P : State → Prop)
    (hcond : ∀ s, P s → cond s = .ok true)
    (hstep : ∀ s, P s → 0 < μ s →
      step s = .ok (f s, .fallthrough) ∧ P (f s) ∧ μ (f s) = μ s - 1)
    (_hbrk : ∀ s, P s → μ s = 0 → step s = .ok (g s, .broke)) :
    ∀ (n : Nat) (st : State), P st → n ≤ μ st →
      iterCond cond step n st = .error .outOfFuel := by
  intro n
  induction n with
  | zero =>
      intro st hP _
      rw [iterCond_zero, hcond st hP]
      rfl
  | succ m ih =>
      intro st hP hle
      obtain ⟨hs, hP', hμ'⟩ := hstep st hP (by omega)
      rw [iterCond_succ, hcond st hP, hs]
      show iterCond cond step m (f st) = _
      exact ih (f st) hP' (by omega)

/-- `forCond c body` that ends by `break`, under loop fuel `fuel`. -/
theorem forCond_break_eq (st : State) (c : GoExpr) (body : List GoStmt) (calls : Calls)
    (fuel : Nat) (f g : State → State) (μ : State → Nat) (P : State → Prop)
    (hcond : ∀ s, P s → condOf c s = .ok true)
    (hstep : ∀ s, P s → 0 < μ s →
      condStep body calls fuel s = .ok (f s, .fallthrough) ∧ P (f s) ∧ μ (f s) = μ s - 1)
    (hbrk : ∀ s, P s → μ s = 0 → condStep body calls fuel s = .ok (g s, .broke))
    (hP : P st) (hfuel : μ st < fuel) :
    evalStmt st (.forCond c body) calls fuel = .ok (g (Nat.repeat f (μ st) st), .broke) := by
  rw [forCond_iterCond]
  exact iterCond_break_eq (condOf c) (condStep body calls fuel) f g μ P hcond hstep hbrk fuel st
    hP hfuel

/-- A loop that a `break` left: the statement list carries on after it. -/
theorem evalStmtList_loop_broke (st st' : State) (s : GoStmt) (rest : List GoStmt)
    (calls : Calls) (fuel : Nat) (hl : s.isLoop = true)
    (h : evalStmt st s calls fuel = .ok (st', .broke)) :
    evalStmtList st (s :: rest) calls fuel = evalStmtList st' rest calls fuel := by
  simp [evalStmtList, h, hl, bind, Except.bind]

/-! ## The counted loop with an indexed invariant -/

/-- `iterate` on a pure step, with an invariant that knows the iteration
    number. -/
theorem iterate_pure_eq_foldl_idx (step : Nat → State → Except GoPanic (State × Flow))
    (f : Nat → State → State) (P : Nat → State → Prop) (bnd : Nat)
    (hstep : ∀ j s, j < bnd → P j s →
      step j s = .ok (f j s, .fallthrough) ∧ P (j + 1) (f j s)) :
    ∀ (n k : Nat) (st : State), P k st → k + n ≤ bnd →
      iterate step k n st
        = .ok ((List.range' k n).foldl (fun s j => f j s) st, .fallthrough) := by
  intro n
  induction n with
  | zero => intro k st _ _; rfl
  | succ m ih =>
      intro k st hP hle
      obtain ⟨hs, hP'⟩ := hstep k st (by omega) hP
      show (do match ← step k st with
            | (st', .returned v) => Except.ok (st', Flow.returned v)
            | (st', .fallthrough) => iterate step (k + 1) m st'
            | (st', .broke) => Except.ok (st', Flow.broke)) = _
      rw [hs]
      show iterate step (k + 1) m (f k st) = _
      rw [ih (k + 1) (f k st) hP' (by omega)]
      have hrange : List.range' k (m + 1) = k :: List.range' (k + 1) m := rfl
      rw [hrange]
      rfl

/-- **A counted loop with calls and loop fuel whose step depends on the
    iteration number** is `List.foldl` of the steps over `List.range n`,
    relative to an invariant `P j` of the state at iteration `j`. -/
theorem forCount_pure_eq_foldl_calls_idx (st : State) (i : String) (bound : GoExpr)
    (body : List GoStmt) (calls : Calls) (fuel : Nat) (bv : GoValue) (n : Nat)
    (f : Nat → State → State) (P : Nat → State → Prop)
    (hsafe : loopBoundSafe i bound body = true)
    (hbv : evalExpr st bound = some bv) (hn : loopBound bv = some n)
    (hP : P 0 st)
    (hpure : ∀ j s, j < n → P j s →
      loopStepC i body calls fuel j s = .ok (f j s, .fallthrough) ∧ P (j + 1) (f j s)) :
    evalStmt st (.forCount i bound body) calls fuel
      = .ok ((List.range n).foldl (fun s k => f k s) st, .fallthrough) := by
  rw [forCount_iterate_calls st i bound body calls fuel bv n hsafe hbv hn,
    List.range_eq_range']
  exact iterate_pure_eq_foldl_idx (loopStepC i body calls fuel) f P n hpure n 0 st hP
    (by omega)

/-! ## Tests

  `for { if n > 0 {} else { break }; n = n - 1 }` over an `int` local `n`,
  as Go's lowering writes a loop whose condition is tested in the body. From
  `n = 2` it runs two full iterations and a third that breaks: three units of
  loop fuel. -/

/-- The loop's body. -/
def brBody : List GoStmt :=
  [.ifElse (.bin .gt (.var "n") (.lit 0)) [] [.brk],
   .assign "n" (.bin .sub (.var "n") (.lit 1))]

/-- The loop. -/
def brLoop : GoStmt := .forCond (.boolLit true) brBody

/-- `n` after a run that a `break` left. -/
def brN : Except GoPanic (State × Flow) → Option Int64
  | .ok (s, .broke) =>
      match s.env.lookup "n" with
      | some (.i64 v) => some v
      | _ => none
  | _ => none

-- Three units of fuel: two full iterations and the one that breaks.
#guard brN (evalStmt (cdSt 2) brLoop Calls.none 3) == some 0
#guard (evalStmt (cdSt 2) brLoop Calls.none 3 |>.toOption.map (·.1.env.length)) == some 1
#guard brN (evalStmt (cdSt 2) brLoop Calls.none 4) == some 0
-- One short, it runs out.
#guard isOutOfFuel (evalStmt (cdSt 2) brLoop Calls.none 2)
#guard isOutOfFuel (evalStmt (cdSt 2) brLoop Calls.none 0)
-- From `n = 0` it breaks at once, with one unit.
#guard brN (evalStmt (cdSt 0) brLoop Calls.none 1) == some 0
#guard isOutOfFuel (evalStmt (cdSt 0) brLoop Calls.none 0)
-- The list holding the loop carries on after it, and falls through.
#guard cdN (evalStmtList (cdSt 2) [brLoop, .assign "n" (.bin .add (.var "n") (.lit 7))]
    Calls.none 3) == some 7
-- A bare `break` in a list (not a loop) leaves the list.
#guard (match evalStmtList (cdSt 2) [.brk, .assign "n" (.lit 7)] Calls.none 3 with
    | .ok (_, .broke) => true | _ => false)

-- The states the loop from `2` visits satisfy the countdown's invariant
-- `cdInv`; the step is `cdF` while `n > 0` and the identity when it breaks.
#guard [0, 1, 2].all fun k => condVal (condOf (.boolLit true) (cdSt k)) == some true
#guard [1, 2].all fun k =>
  (match condStep brBody Calls.none 3 (cdSt k) with
    | .ok (s, .fallthrough) => s.env == (cdF (cdSt k)).env && s.heap.isEmpty
        && s.frames.isEmpty && s.globals.isEmpty
    | _ => false)
#guard (match condStep brBody Calls.none 3 (cdSt 0) with
    | .ok (s, .broke) => s.env == (cdSt 0).env && s.heap.isEmpty && s.frames.isEmpty
        && s.globals.isEmpty
    | _ => false)

theorem br_cond : ∀ s, cdInv s → condOf (.boolLit true) s = .ok true := by
  intro s hs
  rcases hs with rfl | rfl | rfl <;> rfl

theorem br_step (calls : Calls) (fuel : Nat) :
    ∀ s, cdInv s → 0 < cdMu s →
      condStep brBody calls fuel s = .ok (cdF s, .fallthrough) ∧ cdInv (cdF s)
        ∧ cdMu (cdF s) = cdMu s - 1 := by
  intro s hs hpos
  rcases hs with rfl | rfl | rfl
  · exact absurd (hpos : 0 < 0) (Nat.lt_irrefl 0)
  · exact ⟨rfl, Or.inl rfl, rfl⟩
  · exact ⟨rfl, Or.inr (Or.inl rfl), rfl⟩

theorem br_brk (calls : Calls) (fuel : Nat) :
    ∀ s, cdInv s → cdMu s = 0 → condStep brBody calls fuel s = .ok (id s, .broke) := by
  intro s hs hz
  rcases hs with rfl | rfl | rfl
  · rfl
  · exact absurd (hz : 1 = 0) Nat.one_ne_zero
  · exact absurd (hz : 2 = 0) (Nat.succ_ne_zero 1)

/-- `forCond_break_eq`'s instance: the loop from `2` under any calls and any
    loop fuel above `2` is the countdown's step applied twice, then the
    break. -/
theorem brLoop_eq (calls : Calls) (fuel : Nat) (hfuel : 2 < fuel) :
    evalStmt (cdSt 2) brLoop calls fuel
      = .ok (id (Nat.repeat cdF (cdMu (cdSt 2)) (cdSt 2)), .broke) := by
  exact forCond_break_eq (cdSt 2) (.boolLit true) brBody calls fuel cdF id cdMu cdInv br_cond
    (br_step calls fuel) (br_brk calls fuel) (Or.inr (Or.inr rfl)) hfuel

/-- Two units of fuel or fewer, the loop from `2` runs out. -/
theorem brLoop_outOfFuel (calls : Calls) (fuel : Nat) (hfuel : fuel ≤ 2) :
    evalStmt (cdSt 2) brLoop calls fuel = .error .outOfFuel := by
  rw [brLoop, forCond_iterCond]
  exact iterCond_break_outOfFuel (condOf (.boolLit true)) (condStep brBody calls fuel) cdF id cdMu
    cdInv br_cond (br_step calls fuel) (br_brk calls fuel) fuel (cdSt 2) (Or.inr (Or.inr rfl))
    hfuel

/-- The list holding the loop carries on after it. -/
theorem brLoop_list (calls : Calls) (fuel : Nat) (hfuel : 2 < fuel) (rest : List GoStmt) :
    evalStmtList (cdSt 2) (brLoop :: rest) calls fuel = evalStmtList (cdSt 0) rest calls fuel := by
  have h : evalStmt (cdSt 2) brLoop calls fuel = .ok (cdSt 0, .broke) := by
    rw [brLoop_eq calls fuel hfuel]
    rfl
  exact evalStmtList_loop_broke (cdSt 2) (cdSt 0) brLoop rest calls fuel rfl h

end Go.Compose
