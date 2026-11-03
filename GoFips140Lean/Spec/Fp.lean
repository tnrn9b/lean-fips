/-
  Spec/Fp.lean — the integers mod p, and projective points over them.

  The specification of the nistec point functions is written over `Fp p`, a
  natural number below p with `+`, `-` and `*` mod p. That is `Fin p` with
  core Lean's arithmetic: `(a + b).val = (a.val + b.val) % p`,
  `(a * b).val = a.val * b.val % p`, and `a - b` is `a + (p - b)` mod p. For
  p > 0 (`NeZero p`) `Fin p` is a commutative ring, which is what `grind`
  uses to prove the closed forms in Spec/RCB.lean.

  Nothing here is about Go. A point is three coordinates (X : Y : Z), as the
  complete formulas of Renes, Costello and Batina (eprint 2015/1060) take
  them; nothing is said about which of them lie on a curve.
-/

namespace Go.Spec

/-- The integers mod `p`, for `p > 0`. -/
abbrev Fp (p : Nat) := Fin p

/-- A point in projective coordinates (X : Y : Z) over `Fp p`. -/
structure Proj (p : Nat) where
  x : Fp p
  y : Fp p
  z : Fp p
  deriving DecidableEq, Repr

/-- The point with coordinates the three components of `t`. -/
def Proj.ofTriple {p : Nat} (t : Fp p × Fp p × Fp p) : Proj p := ⟨t.1, t.2.1, t.2.2⟩

theorem Fp.zero_sub {p : Nat} [NeZero p] (a : Fp p) : 0 - a = -a := by grind

end Go.Spec
