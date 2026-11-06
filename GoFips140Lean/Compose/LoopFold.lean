/-
  Compose/LoopFold.lean — loops with calls and loop fuel; the condition loop
  as a counted iteration.

  Go/Loop.lean's `forCount_iterate` and `forCount_pure_eq_foldl` are stated
  at `evalStmt`'s default `calls` (`Calls.none`) and default loop fuel. A
  loop whose body calls a function (SHA-512's `blockGeneric` calls
  `bits.RotateLeft64` in both of its counted loops) runs under a real
  `calls`, and a callee's condition loops run under whatever fuel the caller
  hands down, so the same two theorems are restated here with `calls` and
  `fuel` as parameters: `loopStepC` is the closure `forCount` passes to
  `iterate`, and `forCount_iterate_calls` identifies the two by `show`, as
  `forCount_iterate` does. `iterate_pure_eq_foldl` is generic in its step and
  is reused as it is.

  `forCond c body`, Go's `for c { body }`, runs `iterCond` under the loop
  fuel. `condOf` and `condStep` are the two closures `evalStmt` passes it,
  and `forCond_iterCond` is their identification (`rfl`).
  `iterCond_pure_eq` reads the loop as a counted iteration: given a measure
  `μ` (the iterations left), an invariant `P`, a condition that is true
  exactly when `μ` is positive and a step that is pure and lowers `μ` by one,
  the loop from `st` is `f` applied `μ st` times, PROVIDED `μ st ≤ n`.

  ## The fuel accounting

  `iterCond` tests the condition BEFORE it looks at the fuel: with the
  condition false it finishes with no fuel at all, and with the condition
  true and no fuel left it gives `.outOfFuel`. So a loop that runs `k`
  iterations needs exactly `k` units, and the hypothesis `μ st ≤ n` is
  exact, not merely sufficient: `iterCond_pure_outOfFuel` is its converse,
  `n < μ st` gives `.error .outOfFuel`. The `#guard`s below run a
  two-iteration loop with fuel 2 (it finishes) and fuel 1 (it runs out), and
  `countdown_fold` is `forCond_pure_eq`'s instance on that loop.
-/
import GoFips140Lean.Go.Loop
import GoFips140Lean.Go.Program
import GoFips140Lean.Gate.Sha512Deps

namespace Go.Compose

open Go

/-! ## Counted loops with calls and loop fuel -/

/-- One iteration of `forCount i _ body` run with `calls` and loop fuel
    `fuel`: bind the counter, run the body, cut the iteration's bindings back
    off. Definitionally the closure `evalStmt`'s `forCount` case passes to
    `iterate` (`forCount_iterate_calls`); `Go.loopStep` is its instance at
    the defaults. -/
def loopStepC (i : String) (body : List GoStmt) (calls : Calls) (fuel : Nat)
    (k : Nat) (stk : State) : Except GoPanic (State × Flow) := do
  let stIn : State :=
    { stk with env := (i, GoValue.i64 (Int64.ofNat k)) :: stk.env }
  let (stOut, fl) ← evalStmtList stIn body calls fuel
  .ok ({ stOut with env := scopeOut stk.env.length stOut.env }, fl)

/-- `Go.loopStep` is `loopStepC` at the defaults: no calls, default loop
    fuel. -/
theorem loopStepC_default (i : String) (body : List GoStmt) :
    loopStepC i body Calls.none defaultLoopFuel = loopStep i body := rfl

/-- `forCount` with `calls` and loop fuel IS `iterate (loopStepC …) 0 n`,
    once its side conditions hold. -/
theorem forCount_iterate_calls (st : State) (i : String) (bound : GoExpr)
    (body : List GoStmt) (calls : Calls) (fuel : Nat) (bv : GoValue) (n : Nat)
    (hsafe : loopBoundSafe i bound body = true)
    (hbv : evalExpr st bound = some bv) (hn : loopBound bv = some n) :
    evalStmt st (.forCount i bound body) calls fuel
      = iterate (loopStepC i body calls fuel) 0 n st := by
  show (if !loopBoundSafe i bound body then .error GoPanic.typeError
        else do
          let b ← reqVal (evalExpr st bound)
          let m ← reqVal (loopBound b)
          iterate (fun k stk => do
              let stIn : State :=
                { stk with env := (i, GoValue.i64 (Int64.ofNat k)) :: stk.env }
              let (stOut, fl) ← evalStmtList stIn body calls fuel
              .ok ({ stOut with env := scopeOut stk.env.length stOut.env }, fl))
            0 m st) = _
  rw [hsafe]
  show (do
      let b ← reqVal (evalExpr st bound)
      let m ← reqVal (loopBound b)
      iterate (loopStepC i body calls fuel) 0 m st) = _
  rw [hbv]
  show (do
      let m ← reqVal (loopBound bv)
      iterate (loopStepC i body calls fuel) 0 m st) = _
  rw [hn]
  rfl

/-- A return-free, panic-free counted loop with calls and loop fuel is
    `List.foldl` of its step's state transformer over `List.range n`,
    relative to an invariant `P` (Go/Loop.lean's `forCount_pure_eq_foldl`
    explains why the invariant is needed). -/
theorem forCount_pure_eq_foldl_calls (st : State) (i : String) (bound : GoExpr)
    (body : List GoStmt) (calls : Calls) (fuel : Nat) (bv : GoValue) (n : Nat)
    (f : Nat → State → State) (P : State → Prop)
    (hsafe : loopBoundSafe i bound body = true)
    (hbv : evalExpr st bound = some bv) (hn : loopBound bv = some n)
    (hP : P st)
    (hpure : ∀ j s, j < n → P s →
      loopStepC i body calls fuel j s = .ok (f j s, .fallthrough) ∧ P (f j s)) :
    evalStmt st (.forCount i bound body) calls fuel
      = .ok ((List.range n).foldl (fun s k => f k s) st, .fallthrough) := by
  rw [forCount_iterate_calls st i bound body calls fuel bv n hsafe hbv hn,
    List.range_eq_range']
  exact iterate_pure_eq_foldl (loopStepC i body calls fuel) f P n hpure n 0 st hP
    (by omega)

/-! ## The condition loop -/

/-- The condition closure of `forCond c _`: `c`, which must be a `bool`. -/
def condOf (c : GoExpr) : State → Except GoPanic Bool := fun stk => do
  match ← reqVal (evalExpr stk c) with
  | .bool b => .ok b
  | _ => .error .typeError

/-- The step closure of `forCond _ body` with `calls` and loop fuel `fuel`:
    run the body as a block. -/
def condStep (body : List GoStmt) (calls : Calls) (fuel : Nat) :
    State → Except GoPanic (State × Flow) := fun stk => do
  let (stOut, fl) ← evalStmtList stk body calls fuel
  .ok ({ stOut with env := scopeOut stk.env.length stOut.env }, fl)

/-- `forCond c body` IS `iterCond (condOf c) (condStep body calls fuel) fuel`. -/
theorem forCond_iterCond (st : State) (c : GoExpr) (body : List GoStmt)
    (calls : Calls) (fuel : Nat) :
    evalStmt st (.forCond c body) calls fuel
      = iterCond (condOf c) (condStep body calls fuel) fuel st := rfl

/-- `Nat.repeat` peels its FIRST application off as well as its last. -/
theorem repeat_succ_inner (f : State → State) :
    ∀ (n : Nat) (a : State), Nat.repeat f (n + 1) a = Nat.repeat f n (f a) := by
  intro n
  induction n with
  | zero => intro a; rfl
  | succ m ih =>
      intro a
      show f (Nat.repeat f (m + 1) a) = f (Nat.repeat f m (f a))
      rw [ih a]

/-- `iterCond` with no fuel: one test of the condition. -/
theorem iterCond_zero (cond : State → Except GoPanic Bool)
    (step : State → Except GoPanic (State × Flow)) (st : State) :
    iterCond cond step 0 st
      = (do if ← cond st then .error .outOfFuel else .ok (st, .fallthrough)) := rfl

/-- `iterCond` with fuel left: test, then step and go round. -/
theorem iterCond_succ (cond : State → Except GoPanic Bool)
    (step : State → Except GoPanic (State × Flow)) (n : Nat) (st : State) :
    iterCond cond step (n + 1) st
      = (do
          if ← cond st then
            match ← step st with
            | (st', .returned v) => .ok (st', .returned v)
            | (st', .fallthrough) => iterCond cond step n st'
            | (st', .broke) => .ok (st', .broke)
          else .ok (st, .fallthrough)) := rfl

/-- A condition loop whose condition is false falls through at any fuel. -/
theorem iterCond_false (cond : State → Except GoPanic Bool)
    (step : State → Except GoPanic (State × Flow)) (N : Nat) (st : State)
    (h : cond st = .ok false) : iterCond cond step N st = .ok (st, .fallthrough) := by
  cases N with
  | zero => rw [iterCond_zero, h]; rfl
  | succ N => rw [iterCond_succ, h]; rfl

/-- **The condition loop as a counted iteration.** With the condition true
    exactly when the measure is positive and a pure step that lowers the
    measure by one, `μ st ≤ n` units of fuel run the loop to `f` applied
    `μ st` times. -/
theorem iterCond_pure_eq (cond : State → Except GoPanic Bool)
    (step : State → Except GoPanic (State × Flow)) (f : State → State)
    (μ : State → Nat) (P : State → Prop)
    (hcond : ∀ s, P s → cond s = .ok (decide (0 < μ s)))
    (hstep : ∀ s, P s → 0 < μ s →
      step s = .ok (f s, .fallthrough) ∧ P (f s) ∧ μ (f s) = μ s - 1) :
    ∀ (n : Nat) (st : State), P st → μ st ≤ n →
      iterCond cond step n st = .ok (Nat.repeat f (μ st) st, .fallthrough) := by
  intro n
  induction n with
  | zero =>
      intro st hP hle
      have h0 : μ st = 0 := by omega
      rw [iterCond_zero, hcond st hP, h0]
      rfl
  | succ m ih =>
      intro st hP hle
      rw [iterCond_succ, hcond st hP]
      cases hμ : μ st with
      | zero => rfl
      | succ k =>
          obtain ⟨hs, hP', hμ'⟩ := hstep st hP (by omega)
          have h1 : decide (0 < k + 1) = true := decide_eq_true (Nat.succ_pos k)
          rw [h1, hs]
          show iterCond cond step m (f st) = _
          have hk : μ (f st) = k := by omega
          rw [ih (f st) hP' (by omega), hk, repeat_succ_inner]

/-- The converse accounting: under the same hypotheses, fewer than `μ st`
    units of fuel run out. -/
theorem iterCond_pure_outOfFuel (cond : State → Except GoPanic Bool)
    (step : State → Except GoPanic (State × Flow)) (f : State → State)
    (μ : State → Nat) (P : State → Prop)
    (hcond : ∀ s, P s → cond s = .ok (decide (0 < μ s)))
    (hstep : ∀ s, P s → 0 < μ s →
      step s = .ok (f s, .fallthrough) ∧ P (f s) ∧ μ (f s) = μ s - 1) :
    ∀ (n : Nat) (st : State), P st → n < μ st →
      iterCond cond step n st = .error .outOfFuel := by
  intro n
  induction n with
  | zero =>
      intro st hP hlt
      have h1 : decide (0 < μ st) = true := decide_eq_true hlt
      rw [iterCond_zero, hcond st hP, h1]
      rfl
  | succ m ih =>
      intro st hP hlt
      obtain ⟨hs, hP', hμ'⟩ := hstep st hP (by omega)
      have h1 : decide (0 < μ st) = true := decide_eq_true (by omega)
      rw [iterCond_succ, hcond st hP, h1, hs]
      show iterCond cond step m (f st) = _
      exact ih (f st) hP' (by omega)

/-- `forCond c body` under loop fuel `fuel` as a counted iteration. -/
theorem forCond_pure_eq (st : State) (c : GoExpr) (body : List GoStmt)
    (calls : Calls) (fuel : Nat) (f : State → State) (μ : State → Nat)
    (P : State → Prop)
    (hcond : ∀ s, P s → condOf c s = .ok (decide (0 < μ s)))
    (hstep : ∀ s, P s → 0 < μ s →
      condStep body calls fuel s = .ok (f s, .fallthrough) ∧ P (f s)
        ∧ μ (f s) = μ s - 1)
    (hP : P st) (hfuel : μ st ≤ fuel) :
    evalStmt st (.forCond c body) calls fuel
      = .ok (Nat.repeat f (μ st) st, .fallthrough) := by
  rw [forCond_iterCond]
  exact iterCond_pure_eq (condOf c) (condStep body calls fuel) f μ P hcond hstep
    fuel st hP hfuel

/-! ## Tests

  `for n > 0 { n = n - 1 }` over an `int` local `n`. -/

/-- The countdown loop's condition, `n > 0`. -/
def cdCond : GoExpr := .bin .gt (.var "n") (.lit 0)

/-- The countdown loop's body, `n = n - 1`. -/
def cdBody : List GoStmt := [.assign "n" (.bin .sub (.var "n") (.lit 1))]

/-- The state with `n` bound to `k` and nothing else. -/
def cdSt (k : Nat) : State :=
  { env := [("n", .i64 (Int64.ofNat k))], store := { arrays := fun _ => #[] } }

/-- `n` after a run: `some v` when the loop fell through with `n = v`. -/
def cdN : Except GoPanic (State × Flow) → Option Int64
  | .ok (s, .fallthrough) =>
      match s.env.lookup "n" with
      | some (.i64 v) => some v
      | _ => none
  | _ => none

/-- Whether a run stopped with `.outOfFuel`. -/
def isOutOfFuel : Except GoPanic (State × Flow) → Bool
  | .error .outOfFuel => true
  | _ => false

-- Two iterations need exactly two units of loop fuel.
#guard cdN (evalStmt (cdSt 2) (.forCond cdCond cdBody) Calls.none 2) == some 0
#guard (evalStmt (cdSt 2) (.forCond cdCond cdBody) Calls.none 2 |>.toOption.map (·.1.env.length)) == some 1
#guard isOutOfFuel (evalStmt (cdSt 2) (.forCond cdCond cdBody) Calls.none 1)
#guard isOutOfFuel (evalStmt (cdSt 2) (.forCond cdCond cdBody) Calls.none 0)
#guard cdN (evalStmt (cdSt 2) (.forCond cdCond cdBody) Calls.none 3) == some 0
-- A loop whose condition is false needs no fuel.
#guard cdN (evalStmt (cdSt 0) (.forCond cdCond cdBody) Calls.none 0) == some 0
-- The default fuel is plenty here.
#guard cdN (evalStmt (cdSt 2) (.forCond cdCond cdBody)) == some 0

/-! ### The fold lemma's instance on the countdown loop

  The measure is `n` itself, the step sets `n` to `n - 1`, and the invariant
  is `n ∈ {0, 1, 2}` (the states the loop passes through from `n = 2`). -/

/-- The countdown's measure: the value of `n`, negatives read as `0`. -/
def cdMu (s : State) : Nat :=
  match s.env.lookup "n" with
  | some (.i64 v) => v.toInt.toNat
  | _ => 0

/-- The countdown's step on the states it visits. -/
def cdF (s : State) : State := cdSt (cdMu s - 1)

/-- The states the countdown from `2` visits. -/
def cdInv (s : State) : Prop := s = cdSt 0 ∨ s = cdSt 1 ∨ s = cdSt 2

/-- `condOf`'s answer, as a `Bool` when it is one. -/
def condVal : Except GoPanic Bool → Option Bool
  | .ok b => some b
  | .error _ => none

#guard [0, 1, 2].all fun k => condVal (condOf cdCond (cdSt k)) == some (decide (0 < cdMu (cdSt k)))
#guard [1, 2].all fun k => cdN (condStep cdBody Calls.none 2 (cdSt k)) == some (Int64.ofNat (k - 1))
#guard [1, 2].all fun k =>
  (condStep cdBody Calls.none 2 (cdSt k)).toOption.map (·.1.env.length) == some 1
#guard [1, 2].all fun k => cdMu (cdF (cdSt k)) == cdMu (cdSt k) - 1
#guard cdMu (cdSt 0) == 0 && cdMu (cdSt 1) == 1 && cdMu (cdSt 2) == 2

theorem cd_cond : ∀ s, cdInv s → condOf cdCond s = .ok (decide (0 < cdMu s)) := by
  intro s hs
  rcases hs with rfl | rfl | rfl <;> rfl

theorem cd_step (calls : Calls) (fuel : Nat) :
    ∀ s, cdInv s → 0 < cdMu s →
      condStep cdBody calls fuel s = .ok (cdF s, .fallthrough) ∧ cdInv (cdF s)
        ∧ cdMu (cdF s) = cdMu s - 1 := by
  intro s hs hpos
  rcases hs with rfl | rfl | rfl
  · exact absurd (hpos : 0 < 0) (Nat.lt_irrefl 0)
  · exact ⟨rfl, Or.inl rfl, rfl⟩
  · exact ⟨rfl, Or.inr (Or.inl rfl), rfl⟩

#guard cdN (evalStmt (cdSt 2) (.forCond cdCond cdBody) Calls.none 2)
  == cdN (.ok (Nat.repeat cdF (cdMu (cdSt 2)) (cdSt 2), .fallthrough))

/-- `forCond_pure_eq`'s instance: the countdown from `2` under any calls and
    any loop fuel of at least `2` is the step applied twice. -/
theorem countdown_fold (calls : Calls) (fuel : Nat) (hfuel : 2 ≤ fuel) :
    evalStmt (cdSt 2) (.forCond cdCond cdBody) calls fuel
      = .ok (Nat.repeat cdF (cdMu (cdSt 2)) (cdSt 2), .fallthrough) :=
  forCond_pure_eq (cdSt 2) cdCond cdBody calls fuel cdF cdMu cdInv cd_cond
    (cd_step calls fuel) (Or.inr (Or.inr rfl)) hfuel

/-- One unit of loop fuel short, the countdown from `2` runs out. -/
theorem countdown_outOfFuel (calls : Calls) (fuel : Nat) (hfuel : fuel < 2) :
    evalStmt (cdSt 2) (.forCond cdCond cdBody) calls fuel = .error .outOfFuel := by
  rw [forCond_iterCond]
  exact iterCond_pure_outOfFuel (condOf cdCond) (condStep cdBody calls fuel) cdF cdMu
    cdInv cd_cond (cd_step calls fuel) fuel (cdSt 2) (Or.inr (Or.inr rfl)) hfuel

/-- A counted loop whose body calls `bits.RotateLeft64`:
    `for i := 0; i < 3; i++ { x = bits.RotateLeft64(x, 1) }`. -/
def rotLoop : GoStmt :=
  .forCount "i" (.conv .int (.lit 3))
    [.callTo (some (.var "x")) "bits.RotateLeft64" [.var "x", .conv .int (.lit 1)]]

/-- The state with `x` bound to the word `w`. -/
def rotSt (w : UInt64) : State :=
  { env := [("x", .u64 w)], store := { arrays := fun _ => #[] } }

/-- `x` after a run that fell through. -/
def rotX : Except GoPanic (State × Flow) → Option UInt64
  | .ok (s, .fallthrough) =>
      match s.env.lookup "x" with
      | some (.u64 v) => some v
      | _ => none
  | _ => none

#guard rotX (evalStmt (rotSt 1) rotLoop (callWith Go.Gate.Sha512Deps.bitsProg 2)) == some 8
#guard rotX (evalStmt (rotSt 0x8000000000000001) rotLoop
    (callWith Go.Gate.Sha512Deps.bitsProg 2)) == some 0x000000000000000c
-- Without the calls the body is refused.
#guard rotX (evalStmt (rotSt 1) rotLoop) == none
-- The same loop through `loopStepC` and `iterate`, as `forCount_iterate_calls` states.
#guard rotX (iterate (loopStepC "i" [.callTo (some (.var "x")) "bits.RotateLeft64"
    [.var "x", .conv .int (.lit 1)]] (callWith Go.Gate.Sha512Deps.bitsProg 2) defaultLoopFuel)
    0 3 (rotSt 1)) == some 8

end Go.Compose
