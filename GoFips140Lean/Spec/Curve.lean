/-
  Spec/Curve.lean — a curve's field as the fiat code holds it, and decoding
  out of the Montgomery domain.

  A `Curve` records the limb count, the prime p as a number and as limbs,
  the Montgomery constant m', R⁻¹ mod p for R = 2^(64·limbs), and the curve's
  constant b as a number (FIPS 186-5). The fiat code keeps an element x as
  limbs holding x·R mod p, so the element limbs `v` stand for is
  `dec v = val v · R⁻¹ mod p` (`Curve.dec`). Montgomery multiplication then
  reads as multiplication: `dec (montMul a b) = dec a * dec b`.

  For each curve: `rInv_ok` (R · R⁻¹ = 1 mod p) and the other constants are
  checked by `decide`; `dec_montMul`, `dec_modAdd` and `dec_modSub` carry the
  generic word-level arithmetic of GoFips140Lean/Arith/Curves.lean to `Fp p`;
  `b_ok` says that the package constant `_p256B`, as Go's `p256B()` leaves
  it (GoFips140Lean/Phase1/NistecVars.lean, generated from Go), decodes to
  the FIPS 186-5 b.

  Points as the fiat code holds them are `MPoint n` (three limb vectors) and
  `MAffine n` (two); `Curve.decP` decodes each coordinate, and `Curve.LtP`
  says that every coordinate is below p.
-/
import GoFips140Lean.Spec.Fp
import GoFips140Lean.Arith.Curves
import GoFips140Lean.Phase1.NistecVars

namespace Go.Spec

open Go.Arith

/-- A curve's field, as the fiat code holds it. -/
structure Curve where
  limbs : Nat
  p : Nat
  pv : Vector UInt64 limbs
  m' : UInt64
  rInv : Nat
  b : Nat
  pos : 0 < p

/-- A projective point in the Montgomery domain: three limb vectors. -/
structure MPoint (n : Nat) where
  x : Vector UInt64 n
  y : Vector UInt64 n
  z : Vector UInt64 n
  deriving DecidableEq, Repr

/-- An affine point in the Montgomery domain: two limb vectors. -/
structure MAffine (n : Nat) where
  x : Vector UInt64 n
  y : Vector UInt64 n
  deriving DecidableEq, Repr

/-- The point with coordinates the three components of `t`. -/
def MPoint.ofTriple {n : Nat} (t : Vector UInt64 n × Vector UInt64 n × Vector UInt64 n) : MPoint n :=
  ⟨t.1, t.2.1, t.2.2⟩

namespace Curve

instance (c : Curve) : NeZero c.p := ⟨Nat.pos_iff_ne_zero.mp c.pos⟩

/-- The element of `Fp p` the limbs `x` stand for: `val x · R⁻¹ mod p`. -/
def dec (c : Curve) (x : Vector UInt64 c.limbs) : Fp c.p := ⟨val x * c.rInv % c.p, Nat.mod_lt _ c.pos⟩

/-- The curve's constant b in `Fp p`. -/
def bF (c : Curve) : Fp c.p := ⟨c.b % c.p, Nat.mod_lt _ c.pos⟩

/-- A point decoded coordinate by coordinate. -/
def decP (c : Curve) (P : MPoint c.limbs) : Proj c.p := ⟨c.dec P.x, c.dec P.y, c.dec P.z⟩

/-- Every coordinate of `P` is below p. -/
def LtP (c : Curve) (P : MPoint c.limbs) : Prop := val P.x < c.p ∧ val P.y < c.p ∧ val P.z < c.p

/-- Both coordinates of `A` are below p. -/
def LtA (c : Curve) (A : MAffine c.limbs) : Prop := val A.x < c.p ∧ val A.y < c.p

/-! ### Decoding the generic arithmetic -/

/-- A Montgomery product, `m · R ≡ a · b`, decodes to the product. -/
theorem dec_of_mont (c : Curve) (hR : 2 ^ (64 * c.limbs) * c.rInv % c.p = 1)
    {a b m : Vector UInt64 c.limbs}
    (h : val m * 2 ^ (64 * c.limbs) % c.p = val a * val b % c.p) :
    c.dec m = c.dec a * c.dec b := by
  apply Fin.ext
  simp only [dec, Fin.val_mul]
  rw [← Nat.mul_mod]
  generalize 2 ^ (64 * c.limbs) = R at hR h
  generalize c.rInv = r at hR h ⊢
  generalize c.p = p at hR h ⊢
  calc val m * r % p = val m * r * (R * r % p) % p := by rw [hR, Nat.mul_one]
    _ = val m * R * (r * r) % p := by
        rw [Nat.mul_mod_mod, show val m * r * (R * r) = val m * R * (r * r) by
          simp only [Nat.mul_assoc, Nat.mul_left_comm r R r]]
    _ = val m * R % p * (r * r) % p := by rw [Nat.mod_mul_mod]
    _ = val a * val b % p * (r * r) % p := by rw [h]
    _ = val a * r * (val b * r) % p := by
        rw [Nat.mod_mul_mod, show val a * val b * (r * r) = val a * r * (val b * r) by
          simp only [Nat.mul_assoc, Nat.mul_left_comm r (val b) r]]

/-- A sum mod p decodes to the sum. -/
theorem dec_of_add (c : Curve) {a b s : Vector UInt64 c.limbs}
    (h : val s = (val a + val b) % c.p) : c.dec s = c.dec a + c.dec b := by
  apply Fin.ext
  simp only [dec, Fin.val_add]
  rw [h, Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod]

/-- A difference mod p decodes to the difference. -/
theorem dec_of_sub (c : Curve) {a b d : Vector UInt64 c.limbs} (hb : val b < c.p)
    (h : val d = (val a + c.p - val b) % c.p) : c.dec d = c.dec a - c.dec b := by
  have hsum : c.dec d + c.dec b = c.dec a := by
    apply Fin.ext
    simp only [dec, Fin.val_add]
    rw [← Nat.add_mod, ← Nat.add_mul, ← Nat.mod_mul_mod, h, Nat.mod_add_mod,
      show val a + c.p - val b + val b = val a + c.p by omega, Nat.mod_mul_mod, Nat.add_mul,
      Nat.add_mul_mod_self_left]
  rw [← hsum]
  grind

end Curve

/-! ## P-256 -/

#guard 0 < 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff

/-- P-256: the prime and m' of GoFips140Lean/Arith/Curves.lean, R⁻¹ mod p,
    and b from FIPS 186-5 (§3.2.1.3). -/
def c256 : Curve where
  limbs := 4
  p := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
  pv := Curves.p256.p
  m' := Curves.p256.m'
  rInv := 0xfffffffe00000003fffffffd0000000200000001fffffffe0000000300000000
  b := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
  pos := by decide

namespace c256

#guard val c256.pv == c256.p

theorem pv_eq : val c256.pv = c256.p := by decide

theorem val_p : val Curves.p256.p = c256.p := pv_eq

#guard c256.p == 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1

theorem p_eq : c256.p = 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1 := by decide

#guard 2 ^ (64 * c256.limbs) * c256.rInv % c256.p == 1

theorem rInv_ok : 2 ^ (64 * c256.limbs) * c256.rInv % c256.p = 1 := by decide

#guard c256.b < c256.p

theorem b_lt : c256.b < c256.p := by decide

/-- Montgomery multiplication decodes to multiplication; the result is below
    p when the second operand is. -/
theorem dec_montMul {a b : Vector UInt64 4} (hb : val b < c256.p) :
    val (montMul Curves.p256.p 1 a b) < c256.p ∧
      c256.dec (montMul Curves.p256.p 1 a b) = c256.dec a * c256.dec b := by
  have h := Curves.p256.mul_correct (a := a) (b := b) (by rw [val_p]; exact hb)
  rw [val_p] at h
  exact ⟨h.1, c256.dec_of_mont rInv_ok h.2⟩

/-- Squaring is multiplication of an element by itself. -/
theorem dec_montSquare {a : Vector UInt64 4} (ha : val a < c256.p) :
    val (montSquare Curves.p256.p 1 a) < c256.p ∧
      c256.dec (montSquare Curves.p256.p 1 a) = c256.dec a * c256.dec a :=
  dec_montMul ha

theorem dec_modAdd {a b : Vector UInt64 4} (ha : val a < c256.p) (hb : val b < c256.p) :
    val (modAdd Curves.p256.p a b) < c256.p ∧
      c256.dec (modAdd Curves.p256.p a b) = c256.dec a + c256.dec b := by
  have h := Curves.p256.add_correct (a := a) (b := b) (by rw [val_p]; exact ha) (by rw [val_p]; exact hb)
  rw [val_p] at h
  exact ⟨by rw [h]; exact Nat.mod_lt _ c256.pos, c256.dec_of_add h⟩

theorem dec_modSub {a b : Vector UInt64 4} (ha : val a < c256.p) (hb : val b < c256.p) :
    val (modSub Curves.p256.p a b) < c256.p ∧
      c256.dec (modSub Curves.p256.p a b) = c256.dec a - c256.dec b := by
  have h := Curves.p256.sub_correct (a := a) (b := b) (by rw [val_p]; exact ha) (by rw [val_p]; exact hb)
  rw [val_p] at h
  exact ⟨by rw [h]; exact Nat.mod_lt _ c256.pos, c256.dec_of_sub hb h⟩

#guard val Go.Phase1.Nistec.Vars.p256BLimbs < c256.p

/-- `_p256B`, as Go's `p256B()` leaves it, is below p. -/
theorem bLimbs_lt : val Go.Phase1.Nistec.Vars.p256BLimbs < c256.p := by decide

#guard c256.dec Go.Phase1.Nistec.Vars.p256BLimbs == c256.bF

/-- `_p256B` decodes to the FIPS 186-5 b. -/
theorem b_ok : c256.dec Go.Phase1.Nistec.Vars.p256BLimbs = c256.bF := by decide

/-- The limbs `One()` writes: R mod p, the Montgomery form of 1. -/
def oneLimbs : Vector UInt64 4 := #v[1, 18446744069414584320, 18446744073709551615, 4294967294]

#guard val oneLimbs < c256.p

theorem oneLimbs_lt : val oneLimbs < c256.p := by decide

#guard c256.dec oneLimbs == 1

theorem dec_one : c256.dec oneLimbs = 1 := by decide

/-- The limbs of `new(P256Element)`: zero. -/
def zeroLimbs : Vector UInt64 4 := #v[0, 0, 0, 0]

#guard val zeroLimbs < c256.p

theorem zeroLimbs_lt : val zeroLimbs < c256.p := by decide

#guard c256.dec zeroLimbs == 0

theorem dec_zero : c256.dec zeroLimbs = 0 := by decide

end c256

end Go.Spec
