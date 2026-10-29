/-
  Go/Decide.lean — kernel-checked decision procedures for small Go types.

  WHY THIS EXISTS

  `bv_decide` is the obvious tactic for these goals, but it is not axiom-free:
  it discharges the SAT certificate with `nativeEqTrue`, which mints a
  per-theorem `..._native.bv_decide.ax_*` axiom and moves the LRAT check out
  of the kernel and into compiled code. A theorem proved that way rests on
  Lean's compiler as well as its kernel. That is allowed only for a theorem
  listed by name in `ALLOW_NATIVE` in `tools/check-axioms.sh`; where the domain
  is small enough we prefer plain `decide`, which needs no such entry.

  Lean core has `BitVec.instDecidableForallBitVec` but no corresponding
  instance for `UInt8`, and Mathlib has no `Fintype UInt8`. The instance below
  bridges the two so specs can be stated over Go's own types and still be
  closed by `decide`.

  COST: ~48s of kernel reduction for a two-variable `UInt8` goal (65536
  cases), against ~0.3s for `bv_decide`. Worth it at this size; not viable
  beyond 2^16, where the choice is a hand proof or a listed native theorem.
-/

namespace Go

instance instDecidableForallUInt8 (p : UInt8 → Prop) [DecidablePred p] :
    Decidable (∀ x : UInt8, p x) :=
  decidable_of_iff (∀ b : BitVec 8, p (UInt8.ofBitVec b))
    ⟨fun h x => match x with | ⟨b⟩ => h b, fun h b => h (UInt8.ofBitVec b)⟩

end Go
