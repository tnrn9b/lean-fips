import GoFips140Lean.Go.KernelRfl

/-! # `kernel_rfl` refuses what it must

`kernel_rfl` adds a theorem whose proof is `Eq.refl lhs` and leaves the check
to the kernel. These pin that a false equation, a statement with a hole and a
statement with `sorry` are all refused, with the message each produces. -/

namespace Tests.KernelRfl

open Lean Elab Command in
/-- `kernel_rfl_expect_error "s" in cmd` runs `cmd` and succeeds exactly when
    it logs an error whose text contains `s`; that error is swallowed and any
    other message is kept. -/
elab "kernel_rfl_expect_error " s:str " in " c:command : command => do
  let before := (← get).messages
  modify fun st => { st with messages := {} }
  elabCommand c
  let msgs := (← get).messages.toList
  modify fun st => { st with messages := before }
  let mut found := false
  for m in msgs do
    let t ← m.data.toString
    if m.severity == .error && (t.splitOn s.getString).length > 1 then
      found := true
    else
      logMessage m
  unless found do
    throwError "expected an error containing {repr s.getString}, but the command gave none"

-- A true definitional equality is accepted.
kernel_rfl two_eq : (1 : Nat) + 1 = 2

-- A false one is refused by the kernel.
/--
error: (kernel) declaration type mismatch, 'Tests.KernelRfl.one_eq_two' has type
  1 = 1
but it is expected to have type
  1 = 2
-/
#guard_msgs in
kernel_rfl one_eq_two : (1 : Nat) = 2

-- A statement with an unresolved hole is refused before anything is added.
-- The message prints the hole's metavariable, whose number is not stable,
-- so this checks only that the command fails with the refusal's text.
kernel_rfl_expect_error "kernel_rfl: the statement still has metavariables" in
kernel_rfl hole : ∀ x : Nat, x = _

-- So is a statement containing `sorry`.
/-- error: kernel_rfl: the statement contains `sorry` -/
#guard_msgs in
kernel_rfl with_sorry : (sorry : Nat) = sorry

-- What happens to a refused declaration: Lean records one the kernel refuses
-- as an AXIOM of the same name (to avoid follow-up errors), so anything that
-- used `one_eq_two` would carry it in `#print axioms` and fail the axiom
-- gate's allowlist. `hole` and `with_sorry` are refused before the kernel is asked
-- and are not recorded at all.

end Tests.KernelRfl
