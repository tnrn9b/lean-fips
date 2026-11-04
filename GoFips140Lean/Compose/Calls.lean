/-
  Compose/Calls.lean — calls answered by Lean functions, and when that is sound.

  `runProg` answers every call with `callWith prog n`, which runs the callee's
  body. `stubbed prog stubs n` answers a call the same way, except that a
  call whose name has a stub in `stubs` is first offered to the stub: a stub
  is a Lean function of the fuel, the arguments and the caller's state, and
  either answers with the call's whole outcome or declines (`none`), and the
  call then runs the body as before.

  A stub list is sound for a program (`StubSound`) when every answer a stub
  gives is the outcome running the body would give, at the same fuel. Then
  `stubbed prog stubs n = callWith prog n` (`stubbed_eq`), for every fuel: a
  run of the program can be rewritten into a run with the stubs, in which
  each stubbed call is one step.

  Nothing here is trusted: the definitions are ordinary Lean functions over
  the evaluator of Go/Program.lean, and `stubbed_eq` is a theorem.
-/
import GoFips140Lean.Go.Program

namespace Go.Compose

open Go

/-- A stub for one function: given the fuel the call runs its callee with,
    the arguments and the caller's state, the call's outcome, or `none` for
    "not this shape of call, or too little fuel: run the body". -/
abbrev Stub := Nat → List GoValue → State → Option (Except GoPanic (Option GoValue × State))

/-- The `Calls` of `prog` with `n` units of fuel in which a call to a function
    with a stub in `stubs` is first offered to the stub. With no fuel left a
    call is `.outOfFuel`, as for `callWith`; otherwise the stub, given the
    fuel the callee would run with, answers or declines, and a declined call
    runs the callee's body with `stubbed prog stubs (n - 1)`. -/
def stubbed (prog : Program) (stubs : List (String × Stub)) : Nat → Calls
  | 0 => callWith prog 0
  | n + 1 => fun f args st =>
      match (stubs.lookup f).bind (fun s => s n args st) with
      | some r => r
      | none => invoke prog (stubbed prog stubs n) f args st

/-- Every answer a stub gives is what running the function's body gives: for
    every key `f` with stub `s`, every fuel `n`, arguments and state, if `s`
    answers `some r` then `r` is `invoke prog (callWith prog n) f args st`,
    the outcome of `callWith prog (n + 1)` on that call. -/
def StubSound (prog : Program) (stubs : List (String × Stub)) : Prop :=
  ∀ (f : String) (s : Stub), stubs.lookup f = some s →
    ∀ (n : Nat) (args : List GoValue) (st : State) r, s n args st = some r →
      r = invoke prog (callWith prog n) f args st

/-- A lookup in an appended list: the first list wins, so a key found in the
    result is found in the first list, or is absent there and found in the
    second. -/
theorem stubLookup_append_some {l1 l2 : List (String × Stub)} {f : String} {s : Stub}
    (h : (l1 ++ l2).lookup f = some s) :
    l1.lookup f = some s ∨ (l1.lookup f = none ∧ l2.lookup f = some s) := by
  induction l1 with
  | nil => exact Or.inr ⟨rfl, h⟩
  | cons p l ih =>
    obtain ⟨k, v⟩ := p
    cases hk : (f == k) with
    | true =>
      left
      simp only [List.cons_append, List.lookup, hk] at h ⊢
      exact h
    | false =>
      simp only [List.cons_append, List.lookup, hk] at h ⊢
      exact ih h

/-- Sound stub lists append: the combined list is sound, since a lookup in
    it is a lookup in one of the two. -/
theorem StubSound.append {prog : Program} {s1 s2 : List (String × Stub)}
    (h1 : StubSound prog s1) (h2 : StubSound prog s2) : StubSound prog (s1 ++ s2) := by
  intro f s hs n args st r hr
  rcases stubLookup_append_some hs with h | ⟨_, h⟩
  · exact h1 f s h n args st r hr
  · exact h2 f s h n args st r hr

/-- With sound stubs, the patched calls are the program's calls, at every
    fuel. -/
theorem stubbed_eq {prog : Program} {stubs : List (String × Stub)} (h : StubSound prog stubs)
    (n : Nat) : stubbed prog stubs n = callWith prog n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext f args st
    show (match (stubs.lookup f).bind (fun s => s n args st) with
      | some r => r
      | none => invoke prog (stubbed prog stubs n) f args st) =
      invoke prog (callWith prog n) f args st
    cases hs : stubs.lookup f with
    | none => simp only [Option.bind_none]; rw [ih]
    | some s =>
      cases hr : s n args st with
      | none => simp only [Option.bind_some, hr]; rw [ih]
      | some r => simp only [Option.bind_some, hr]; exact h f s hs n args st r hr

end Go.Compose
