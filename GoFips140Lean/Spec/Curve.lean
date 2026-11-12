/-
  Spec/Curve.lean — a curve's field as the fiat code holds it, and decoding
  out of the Montgomery domain.

  A `Curve` records the limb count, the prime p as a number and as limbs,
  the Montgomery constant m', R⁻¹ mod p for R = 2^(64·limbs), and the curve's
  constant b as a number (NIST SP 800-186, to which FIPS 186-5 defers for
  the curves). The fiat code keeps an element x as limbs holding x·R mod p,
  so the element limbs `v` stand for is
  `dec v = val v · R⁻¹ mod p` (`Curve.dec`). Montgomery multiplication then
  reads as multiplication: `dec (montMul a b) = dec a * dec b`.

  For each curve: `rInv_ok` (R · R⁻¹ = 1 mod p) and the other constants are
  checked by `decide`; `dec_montMul`, `dec_modAdd` and `dec_modSub` carry the
  generic word-level arithmetic of GoFips140Lean/Arith/Curves.lean to `Fp p`;
  `b_ok` says that the package constant `_p256B`, as Go's `p256B()` leaves
  it (GoFips140Lean/Phase1/NistecVars.lean, generated from Go), decodes to
  the SP 800-186 b.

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

#guard decide (0 < 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff)
/-- P-256: the prime and m' of GoFips140Lean/Arith/Curves.lean, R⁻¹ mod p,
    and b from NIST SP 800-186 (§3.2.1.3). -/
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

/-- `_p256B` decodes to the SP 800-186 b. -/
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

/-! ## P-384 -/

/- `decide` evaluates `2 ^ 384` in the elaborator before the kernel re-checks
   it; the default exponent threshold of 256 is too low. -/
set_option exponentiation.threshold 1024

#guard 0 < 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff

#guard decide (0 < 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff)
/-- P-384: the prime and m' of GoFips140Lean/Arith/Curves.lean, R⁻¹ mod p
    for R = 2^384, and b from NIST SP 800-186 (§3.2.1.4). -/
def c384 : Curve where
  limbs := 6
  p := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff
  pv := Curves.p384.p
  m' := Curves.p384.m'
  rInv := 0x14000000140000000c00000002fffffffcfffffffafffffffbfffffffdffffffebffffffd8ffffffe100000006
  b := 0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef
  pos := by decide

namespace c384

#guard val c384.pv == c384.p

theorem pv_eq : val c384.pv = c384.p := by decide

theorem val_p : val Curves.p384.p = c384.p := pv_eq

#guard c384.p == 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1

theorem p_eq : c384.p = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1 := by decide

#guard 2 ^ (64 * c384.limbs) * c384.rInv % c384.p == 1

theorem rInv_ok : 2 ^ (64 * c384.limbs) * c384.rInv % c384.p = 1 := by decide

#guard c384.b < c384.p

theorem b_lt : c384.b < c384.p := by decide

/-- Montgomery multiplication decodes to multiplication; the result is below
    p when the second operand is. -/
theorem dec_montMul {a b : Vector UInt64 6} (hb : val b < c384.p) :
    val (montMul Curves.p384.p Curves.p384.m' a b) < c384.p ∧
      c384.dec (montMul Curves.p384.p Curves.p384.m' a b) = c384.dec a * c384.dec b := by
  have h := Curves.p384.mul_correct (a := a) (b := b) (by rw [val_p]; exact hb)
  rw [val_p] at h
  exact ⟨h.1, c384.dec_of_mont rInv_ok h.2⟩

/-- Squaring is multiplication of an element by itself. -/
theorem dec_montSquare {a : Vector UInt64 6} (ha : val a < c384.p) :
    val (montSquare Curves.p384.p Curves.p384.m' a) < c384.p ∧
      c384.dec (montSquare Curves.p384.p Curves.p384.m' a) = c384.dec a * c384.dec a :=
  dec_montMul ha

theorem dec_modAdd {a b : Vector UInt64 6} (ha : val a < c384.p) (hb : val b < c384.p) :
    val (modAdd Curves.p384.p a b) < c384.p ∧
      c384.dec (modAdd Curves.p384.p a b) = c384.dec a + c384.dec b := by
  have h := Curves.p384.add_correct (a := a) (b := b) (by rw [val_p]; exact ha) (by rw [val_p]; exact hb)
  rw [val_p] at h
  exact ⟨by rw [h]; exact Nat.mod_lt _ c384.pos, c384.dec_of_add h⟩

theorem dec_modSub {a b : Vector UInt64 6} (ha : val a < c384.p) (hb : val b < c384.p) :
    val (modSub Curves.p384.p a b) < c384.p ∧
      c384.dec (modSub Curves.p384.p a b) = c384.dec a - c384.dec b := by
  have h := Curves.p384.sub_correct (a := a) (b := b) (by rw [val_p]; exact ha) (by rw [val_p]; exact hb)
  rw [val_p] at h
  exact ⟨by rw [h]; exact Nat.mod_lt _ c384.pos, c384.dec_of_sub hb h⟩

#guard val Go.Phase1.Nistec.Vars.p384BLimbs < c384.p

/-- `_p384B`, as Go's `p384B()` leaves it, is below p. -/
theorem bLimbs_lt : val Go.Phase1.Nistec.Vars.p384BLimbs < c384.p := by decide

#guard c384.dec Go.Phase1.Nistec.Vars.p384BLimbs == c384.bF

/-- `_p384B` decodes to the SP 800-186 b. -/
theorem b_ok : c384.dec Go.Phase1.Nistec.Vars.p384BLimbs = c384.bF := by decide

/-- R mod p, the Montgomery form of 1: the limbs fiat's `p384SetOne` writes. -/
def oneLimbs : Vector UInt64 6 := #v[18446744069414584321, 4294967295, 1, 0, 0, 0]

#guard val oneLimbs < c384.p

theorem oneLimbs_lt : val oneLimbs < c384.p := by decide

#guard c384.dec oneLimbs == 1

theorem dec_one : c384.dec oneLimbs = 1 := by decide

/-- The limbs of `new(P384Element)`: zero. -/
def zeroLimbs : Vector UInt64 6 := #v[0, 0, 0, 0, 0, 0]

#guard val zeroLimbs < c384.p

theorem zeroLimbs_lt : val zeroLimbs < c384.p := by decide

#guard c384.dec zeroLimbs == 0

theorem dec_zero : c384.dec zeroLimbs = 0 := by decide

end c384

/-! ## P-224 -/

#guard 0 < 0xffffffffffffffffffffffffffffffff000000000000000000000001

#guard decide (0 < 0xffffffffffffffffffffffffffffffff000000000000000000000001)
/-- P-224: the prime and m' of GoFips140Lean/Arith/Curves.lean, R⁻¹ mod p
    for R = 2^256 (fiat holds the 224-bit field in four 64-bit limbs), and b
    from NIST SP 800-186 (§3.2.1.2). -/
def c224 : Curve where
  limbs := 4
  p := 0xffffffffffffffffffffffffffffffff000000000000000000000001
  pv := Curves.p224.p
  m' := Curves.p224.m'
  rInv := 0xfffffffefffffffffffffffffffffffe0000000100000000
  b := 0xb4050a850c04b3abf54132565044b0b7d7bfd8ba270b39432355ffb4
  pos := by decide

namespace c224

#guard val c224.pv == c224.p

theorem pv_eq : val c224.pv = c224.p := by decide

theorem val_p : val Curves.p224.p = c224.p := pv_eq

#guard c224.p == 2 ^ 224 - 2 ^ 96 + 1

theorem p_eq : c224.p = 2 ^ 224 - 2 ^ 96 + 1 := by decide

#guard 2 ^ (64 * c224.limbs) * c224.rInv % c224.p == 1

theorem rInv_ok : 2 ^ (64 * c224.limbs) * c224.rInv % c224.p = 1 := by decide

#guard c224.b < c224.p

theorem b_lt : c224.b < c224.p := by decide

/-- Montgomery multiplication decodes to multiplication; the result is below
    p when the second operand is. -/
theorem dec_montMul {a b : Vector UInt64 4} (hb : val b < c224.p) :
    val (montMul Curves.p224.p Curves.p224.m' a b) < c224.p ∧
      c224.dec (montMul Curves.p224.p Curves.p224.m' a b) = c224.dec a * c224.dec b := by
  have h := Curves.p224.mul_correct (a := a) (b := b) (by rw [val_p]; exact hb)
  rw [val_p] at h
  exact ⟨h.1, c224.dec_of_mont rInv_ok h.2⟩

/-- Squaring is multiplication of an element by itself. -/
theorem dec_montSquare {a : Vector UInt64 4} (ha : val a < c224.p) :
    val (montSquare Curves.p224.p Curves.p224.m' a) < c224.p ∧
      c224.dec (montSquare Curves.p224.p Curves.p224.m' a) = c224.dec a * c224.dec a :=
  dec_montMul ha

theorem dec_modAdd {a b : Vector UInt64 4} (ha : val a < c224.p) (hb : val b < c224.p) :
    val (modAdd Curves.p224.p a b) < c224.p ∧
      c224.dec (modAdd Curves.p224.p a b) = c224.dec a + c224.dec b := by
  have h := Curves.p224.add_correct (a := a) (b := b) (by rw [val_p]; exact ha) (by rw [val_p]; exact hb)
  rw [val_p] at h
  exact ⟨by rw [h]; exact Nat.mod_lt _ c224.pos, c224.dec_of_add h⟩

theorem dec_modSub {a b : Vector UInt64 4} (ha : val a < c224.p) (hb : val b < c224.p) :
    val (modSub Curves.p224.p a b) < c224.p ∧
      c224.dec (modSub Curves.p224.p a b) = c224.dec a - c224.dec b := by
  have h := Curves.p224.sub_correct (a := a) (b := b) (by rw [val_p]; exact ha) (by rw [val_p]; exact hb)
  rw [val_p] at h
  exact ⟨by rw [h]; exact Nat.mod_lt _ c224.pos, c224.dec_of_sub hb h⟩

#guard val Go.Phase1.Nistec.Vars.p224BLimbs < c224.p

/-- `_p224B`, as Go's `p224B()` leaves it, is below p. -/
theorem bLimbs_lt : val Go.Phase1.Nistec.Vars.p224BLimbs < c224.p := by decide

#guard c224.dec Go.Phase1.Nistec.Vars.p224BLimbs == c224.bF

/-- `_p224B` decodes to the SP 800-186 b. -/
theorem b_ok : c224.dec Go.Phase1.Nistec.Vars.p224BLimbs = c224.bF := by decide

/-- R mod p, the Montgomery form of 1: the limbs fiat's `p224SetOne` writes. -/
def oneLimbs : Vector UInt64 4 := #v[18446744069414584320, 18446744073709551615, 0, 0]

#guard val oneLimbs < c224.p

theorem oneLimbs_lt : val oneLimbs < c224.p := by decide

#guard c224.dec oneLimbs == 1

theorem dec_one : c224.dec oneLimbs = 1 := by decide

/-- The limbs of `new(P224Element)`: zero. -/
def zeroLimbs : Vector UInt64 4 := #v[0, 0, 0, 0]

#guard val zeroLimbs < c224.p

theorem zeroLimbs_lt : val zeroLimbs < c224.p := by decide

#guard c224.dec zeroLimbs == 0

theorem dec_zero : c224.dec zeroLimbs = 0 := by decide

end c224

/-! ## P-521 -/

#guard 0 < 2 ^ 521 - 1

#guard decide (0 < 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
/-- P-521: the prime and m' of GoFips140Lean/Arith/Curves.lean, R⁻¹ mod p
    for R = 2^576 (fiat holds the 521-bit field in nine 64-bit limbs), and b
    from NIST SP 800-186 (§3.2.1.5). -/
def c521 : Curve where
  limbs := 9
  p := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  pv := Curves.p521.p
  m' := Curves.p521.m'
  rInv := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  b := 0x0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00
  pos := by decide

namespace c521

#guard val c521.pv == c521.p

theorem pv_eq : val c521.pv = c521.p := by decide

theorem val_p : val Curves.p521.p = c521.p := pv_eq

#guard c521.p == 2 ^ 521 - 1

theorem p_eq : c521.p = 2 ^ 521 - 1 := by decide

#guard 2 ^ (64 * c521.limbs) * c521.rInv % c521.p == 1

theorem rInv_ok : 2 ^ (64 * c521.limbs) * c521.rInv % c521.p = 1 := by decide

#guard c521.b < c521.p

theorem b_lt : c521.b < c521.p := by decide

/-- Montgomery multiplication decodes to multiplication; the result is below
    p when the second operand is. -/
theorem dec_montMul {a b : Vector UInt64 9} (hb : val b < c521.p) :
    val (montMul Curves.p521.p Curves.p521.m' a b) < c521.p ∧
      c521.dec (montMul Curves.p521.p Curves.p521.m' a b) = c521.dec a * c521.dec b := by
  have h := Curves.p521.mul_correct (a := a) (b := b) (by rw [val_p]; exact hb)
  rw [val_p] at h
  exact ⟨h.1, c521.dec_of_mont rInv_ok h.2⟩

/-- Squaring is multiplication of an element by itself. -/
theorem dec_montSquare {a : Vector UInt64 9} (ha : val a < c521.p) :
    val (montSquare Curves.p521.p Curves.p521.m' a) < c521.p ∧
      c521.dec (montSquare Curves.p521.p Curves.p521.m' a) = c521.dec a * c521.dec a :=
  dec_montMul ha

theorem dec_modAdd {a b : Vector UInt64 9} (ha : val a < c521.p) (hb : val b < c521.p) :
    val (modAdd Curves.p521.p a b) < c521.p ∧
      c521.dec (modAdd Curves.p521.p a b) = c521.dec a + c521.dec b := by
  have h := Curves.p521.add_correct (a := a) (b := b) (by rw [val_p]; exact ha) (by rw [val_p]; exact hb)
  rw [val_p] at h
  exact ⟨by rw [h]; exact Nat.mod_lt _ c521.pos, c521.dec_of_add h⟩

theorem dec_modSub {a b : Vector UInt64 9} (ha : val a < c521.p) (hb : val b < c521.p) :
    val (modSub Curves.p521.p a b) < c521.p ∧
      c521.dec (modSub Curves.p521.p a b) = c521.dec a - c521.dec b := by
  have h := Curves.p521.sub_correct (a := a) (b := b) (by rw [val_p]; exact ha) (by rw [val_p]; exact hb)
  rw [val_p] at h
  exact ⟨by rw [h]; exact Nat.mod_lt _ c521.pos, c521.dec_of_sub hb h⟩

#guard val Go.Phase1.Nistec.Vars.p521BLimbs < c521.p

/-- `_p521B`, as Go's `p521B()` leaves it, is below p. -/
theorem bLimbs_lt : val Go.Phase1.Nistec.Vars.p521BLimbs < c521.p := by decide

#guard c521.dec Go.Phase1.Nistec.Vars.p521BLimbs == c521.bF

/-- `_p521B` decodes to the SP 800-186 b. -/
theorem b_ok : c521.dec Go.Phase1.Nistec.Vars.p521BLimbs = c521.bF := by decide

/-- R mod p, the Montgomery form of 1: the limbs fiat's `p521SetOne` writes. -/
def oneLimbs : Vector UInt64 9 := #v[36028797018963968, 0, 0, 0, 0, 0, 0, 0, 0]

#guard val oneLimbs < c521.p

theorem oneLimbs_lt : val oneLimbs < c521.p := by decide

#guard c521.dec oneLimbs == 1

theorem dec_one : c521.dec oneLimbs = 1 := by decide

/-- The limbs of `new(P521Element)`: zero. -/
def zeroLimbs : Vector UInt64 9 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0]

#guard val zeroLimbs < c521.p

theorem zeroLimbs_lt : val zeroLimbs < c521.p := by decide

#guard c521.dec zeroLimbs == 0

theorem dec_zero : c521.dec zeroLimbs = 0 := by decide

end c521

end Go.Spec
