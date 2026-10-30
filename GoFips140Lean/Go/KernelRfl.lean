/-
  Go/KernelRfl.lean — `kernel_rfl`, a definitional equality checked by the
  kernel alone.

  `kernel_rfl n : ∀ xs, lhs = rhs` elaborates the statement, builds the proof
  `fun xs => Eq.refl lhs` and adds the theorem `n`, in the current namespace,
  with `addDecl`. The kernel then checks that the proof has the stated type,
  which holds exactly when `lhs` and `rhs` are definitionally equal; if they
  are not, the declaration is refused with a kernel type mismatch. Nothing is
  assumed and no native code runs, so the theorem's axioms are those of the
  definitions it mentions.

  WHY IT EXISTS. The elaborator's `rfl` and `decide` first try the same
  equality with the unifier, which on the evaluator's terms does not finish
  (on fiat's `p256Mul` it passed 8 GB on the first 14 statements), while the
  kernel checks the whole function in about a second. See NOTES.md,
  "Amendment, 2026-10-30".

  THIS IS THE ONE FILE ALLOWED TO CALL `addDecl`. tools/check-axioms.sh fails
  on `addDecl` anywhere else in the Lean sources, and on the option and the
  function that add a declaration without kernel checking anywhere at all
  (this file included), so kernel checking cannot be switched off without
  the gate noticing.

  A declaration the kernel refuses is an error, so the module fails to build.
  Lean also records it as an AXIOM of the same name, to avoid follow-up
  errors; if the error were caught (by `#guard_msgs`, say) and the name then
  used, that axiom would appear in `#print axioms` and fail the axiom gate.

  The statement is refused before anything is added if, after elaboration
  and synthesis of pending instances, it still contains a metavariable or
  `sorry`.
-/
import Lean

namespace Go

open Lean Elab Command Term Meta

/-- `kernel_rfl n : ∀ xs, lhs = rhs` adds the theorem `n`, in the current
    namespace, with the proof `fun xs => Eq.refl lhs`, checked by the kernel
    alone: the declaration is refused unless `lhs` and `rhs` are
    definitionally equal. -/
elab "kernel_rfl " n:ident " : " t:term : command => do
  liftTermElabM do
    let ty ← elabType t
    Term.synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    if ty.hasMVar then
      throwError "kernel_rfl: the statement still has metavariables:{indentExpr ty}"
    if ty.hasSorry then
      throwError "kernel_rfl: the statement contains `sorry`"
    let pf ← forallTelescope ty fun xs body => do
      let some (_, lhs, _) := body.eq? | throwError "kernel_rfl: not an equation"
      mkLambdaFVars xs (← mkEqRefl lhs)
    let name := (← getCurrNamespace) ++ n.getId
    addDecl (.thmDecl { name, levelParams := [], type := ty, value := pf })
    addDeclarationRangesFromSyntax name (← getRef) n

end Go
