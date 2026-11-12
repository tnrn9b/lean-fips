import GoFips140Lean.Arith.Montgomery

/-! The four NIST prime fields as instances of the generic word-level
arithmetic.

For each curve `c` the limb count, the prime's limbs and the Montgomery
constant `m'` are copied from the pinned files
`reference/go1.24.7/nistec/fiat/<c>_fiat64.go`. Then:

* `c.p_eq` states that the limbs are the published prime, and
* `c.limbs_pos` and `c.m'_inv` discharge the hypotheses of the generic
  theorems by kernel `decide`; `c.odd`, `c.pos` and `c.lt_R` are further facts
  about the prime, proved the same way,
* `c.mul_correct`, `c.square_correct`, `c.add_correct`, `c.sub_correct` and
  `c.select_correct` are the generic theorems at the instance.

Where fiat elides the multiplication by `m'` (P-256 and P-521, where
`m' = 1`), `c.m'_inv` proves the constant rather than trusting the elision. -/

/- `decide` evaluates the 2^576-sized literals in the elaborator before the
kernel re-checks them; the default exponent threshold of 256 is too low. -/
set_option exponentiation.threshold 1024

namespace Go.Arith.Curves

open Go.Arith

namespace p224

/-- Limb count. -/
def limbs : Nat := 4

/-- The prime's limbs, least significant first. Source: p224_fiat64.go lines 359-368 (the `Sub64(..., <limb>, ...)` chain of `p224Mul`; the same limbs are at lines 718-727 of `p224Add`). -/
def p : Vector UInt64 limbs := #v[0x1, 0xffffffff00000000, 0xffffffffffffffff, 0xffffffff]

/-- The Montgomery constant `-p⁻¹ mod 2^64`. Source: p224_fiat64.go line 116: `bits.Mul64(x11, 0xffffffffffffffff)`. -/
def m' : UInt64 := 0xffffffffffffffff

#guard decide (val p = 2^224 - 2^96 + 1)
theorem p_eq : val p = 2^224 - 2^96 + 1 := by decide

#guard decide (val p % 2 = 1)
theorem odd : val p % 2 = 1 := by decide

theorem pos : 0 < val p := by have := odd; omega

#guard decide (val p < 2 ^ (64 * limbs))
theorem lt_R : val p < 2 ^ (64 * limbs) := by decide

#guard decide (0 < limbs)
theorem limbs_pos : 0 < limbs := by decide

#guard decide ((m'.toNat * (p[0]'limbs_pos).toNat + 1) % 2 ^ 64 = 0)
theorem m'_inv : (m'.toNat * (p[0]'limbs_pos).toNat + 1) % 2 ^ 64 = 0 := by decide

theorem mul_correct {a b : Vector UInt64 limbs} (hb : val b < val p) :
    val (montMul p m' a b) < val p ∧
      val (montMul p m' a b) * 2 ^ (64 * limbs) % val p = val a * val b % val p :=
  montMul_correct limbs_pos m'_inv hb

theorem square_correct {a : Vector UInt64 limbs} (ha : val a < val p) :
    val (montSquare p m' a) < val p ∧
      val (montSquare p m' a) * 2 ^ (64 * limbs) % val p = val a * val a % val p :=
  montSquare_correct limbs_pos m'_inv ha

theorem add_correct {a b : Vector UInt64 limbs} (ha : val a < val p) (hb : val b < val p) :
    val (modAdd p a b) = (val a + val b) % val p :=
  modAdd_correct ha hb

theorem sub_correct {a b : Vector UInt64 limbs} (ha : val a < val p) (hb : val b < val p) :
    val (modSub p a b) = (val a + val p - val b) % val p :=
  modSub_correct ha hb

theorem select_correct (x y : Vector UInt64 limbs) :
    modSelect 0 x y = x ∧ modSelect 1 x y = y :=
  modSelect_correct x y

end p224

namespace p256

/-- Limb count. -/
def limbs : Nat := 4

/-- The prime's limbs, least significant first. Source: p256_fiat64.go lines 339-348 (the `Sub64` chain of `p256Mul`; the same limbs are at lines 678-687 of `p256Add`). -/
def p : Vector UInt64 limbs := #v[0xffffffffffffffff, 0xffffffff, 0x0, 0xffffffff00000001]

/-- The Montgomery constant `-p⁻¹ mod 2^64`. Source: p256_fiat64.go: elided. `p256Mul` multiplies by the prime limbs directly (line 117 starts with `bits.Mul64(x11, 0xffffffff00000001)`), so `m' = 1`. -/
def m' : UInt64 := 0x1

#guard decide (val p = 2^256 - 2^224 + 2^192 + 2^96 - 1)
theorem p_eq : val p = 2^256 - 2^224 + 2^192 + 2^96 - 1 := by decide

#guard decide (val p % 2 = 1)
theorem odd : val p % 2 = 1 := by decide

theorem pos : 0 < val p := by have := odd; omega

#guard decide (val p < 2 ^ (64 * limbs))
theorem lt_R : val p < 2 ^ (64 * limbs) := by decide

#guard decide (0 < limbs)
theorem limbs_pos : 0 < limbs := by decide

#guard decide ((m'.toNat * (p[0]'limbs_pos).toNat + 1) % 2 ^ 64 = 0)
theorem m'_inv : (m'.toNat * (p[0]'limbs_pos).toNat + 1) % 2 ^ 64 = 0 := by decide

theorem mul_correct {a b : Vector UInt64 limbs} (hb : val b < val p) :
    val (montMul p m' a b) < val p ∧
      val (montMul p m' a b) * 2 ^ (64 * limbs) % val p = val a * val b % val p :=
  montMul_correct limbs_pos m'_inv hb

theorem square_correct {a : Vector UInt64 limbs} (ha : val a < val p) :
    val (montSquare p m' a) < val p ∧
      val (montSquare p m' a) * 2 ^ (64 * limbs) % val p = val a * val a % val p :=
  montSquare_correct limbs_pos m'_inv ha

theorem add_correct {a b : Vector UInt64 limbs} (ha : val a < val p) (hb : val b < val p) :
    val (modAdd p a b) = (val a + val b) % val p :=
  modAdd_correct ha hb

theorem sub_correct {a b : Vector UInt64 limbs} (ha : val a < val p) (hb : val b < val p) :
    val (modSub p a b) = (val a + val p - val b) % val p :=
  modSub_correct ha hb

theorem select_correct (x y : Vector UInt64 limbs) :
    modSelect 0 x y = x ∧ modSelect 1 x y = y :=
  modSelect_correct x y

end p256

namespace p384

/-- Limb count. -/
def limbs : Nat := 6

/-- The prime's limbs, least significant first. Source: p384_fiat64.go lines 747-762 (the `Sub64` chain of `p384Mul`; the same limbs are at lines 1524-1539 of `p384Add`). -/
def p : Vector UInt64 limbs := #v[0xffffffff, 0xffffffff00000000, 0xfffffffffffffffe, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]

/-- The Montgomery constant `-p⁻¹ mod 2^64`. Source: p384_fiat64.go line 130: `bits.Mul64(x17, 0x100000001)`. -/
def m' : UInt64 := 0x100000001

#guard decide (val p = 2^384 - 2^128 - 2^96 + 2^32 - 1)
theorem p_eq : val p = 2^384 - 2^128 - 2^96 + 2^32 - 1 := by decide

#guard decide (val p % 2 = 1)
theorem odd : val p % 2 = 1 := by decide

theorem pos : 0 < val p := by have := odd; omega

#guard decide (val p < 2 ^ (64 * limbs))
theorem lt_R : val p < 2 ^ (64 * limbs) := by decide

#guard decide (0 < limbs)
theorem limbs_pos : 0 < limbs := by decide

#guard decide ((m'.toNat * (p[0]'limbs_pos).toNat + 1) % 2 ^ 64 = 0)
theorem m'_inv : (m'.toNat * (p[0]'limbs_pos).toNat + 1) % 2 ^ 64 = 0 := by decide

theorem mul_correct {a b : Vector UInt64 limbs} (hb : val b < val p) :
    val (montMul p m' a b) < val p ∧
      val (montMul p m' a b) * 2 ^ (64 * limbs) % val p = val a * val b % val p :=
  montMul_correct limbs_pos m'_inv hb

theorem square_correct {a : Vector UInt64 limbs} (ha : val a < val p) :
    val (montSquare p m' a) < val p ∧
      val (montSquare p m' a) * 2 ^ (64 * limbs) % val p = val a * val a % val p :=
  montSquare_correct limbs_pos m'_inv ha

theorem add_correct {a b : Vector UInt64 limbs} (ha : val a < val p) (hb : val b < val p) :
    val (modAdd p a b) = (val a + val b) % val p :=
  modAdd_correct ha hb

theorem sub_correct {a b : Vector UInt64 limbs} (ha : val a < val p) (hb : val b < val p) :
    val (modSub p a b) = (val a + val p - val b) % val p :=
  modSub_correct ha hb

theorem select_correct (x y : Vector UInt64 limbs) :
    modSelect 0 x y = x ∧ modSelect 1 x y = y :=
  modSelect_correct x y

end p384

namespace p521

/-- Limb count. -/
def limbs : Nat := 9

/-- The prime's limbs, least significant first. Source: p521_fiat64.go lines 1545-1569 (the `Sub64` chain of `p521Mul`; the same limbs are at lines 3165-3189 of `p521Add`). -/
def p : Vector UInt64 limbs := #v[0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x1ff]

/-- The Montgomery constant `-p⁻¹ mod 2^64`. Source: p521_fiat64.go: elided. `p521Mul` multiplies by the prime limbs directly (line 152 starts with `bits.Mul64(x26, 0x1ff)`), so `m' = 1`. -/
def m' : UInt64 := 0x1

#guard decide (val p = 2^521 - 1)
theorem p_eq : val p = 2^521 - 1 := by decide

#guard decide (val p % 2 = 1)
theorem odd : val p % 2 = 1 := by decide

theorem pos : 0 < val p := by have := odd; omega

#guard decide (val p < 2 ^ (64 * limbs))
theorem lt_R : val p < 2 ^ (64 * limbs) := by decide

#guard decide (0 < limbs)
theorem limbs_pos : 0 < limbs := by decide

#guard decide ((m'.toNat * (p[0]'limbs_pos).toNat + 1) % 2 ^ 64 = 0)
theorem m'_inv : (m'.toNat * (p[0]'limbs_pos).toNat + 1) % 2 ^ 64 = 0 := by decide

theorem mul_correct {a b : Vector UInt64 limbs} (hb : val b < val p) :
    val (montMul p m' a b) < val p ∧
      val (montMul p m' a b) * 2 ^ (64 * limbs) % val p = val a * val b % val p :=
  montMul_correct limbs_pos m'_inv hb

theorem square_correct {a : Vector UInt64 limbs} (ha : val a < val p) :
    val (montSquare p m' a) < val p ∧
      val (montSquare p m' a) * 2 ^ (64 * limbs) % val p = val a * val a % val p :=
  montSquare_correct limbs_pos m'_inv ha

theorem add_correct {a b : Vector UInt64 limbs} (ha : val a < val p) (hb : val b < val p) :
    val (modAdd p a b) = (val a + val b) % val p :=
  modAdd_correct ha hb

theorem sub_correct {a b : Vector UInt64 limbs} (ha : val a < val p) (hb : val b < val p) :
    val (modSub p a b) = (val a + val p - val b) % val p :=
  modSub_correct ha hb

theorem select_correct (x y : Vector UInt64 limbs) :
    modSelect 0 x y = x ∧ modSelect 1 x y = y :=
  modSelect_correct x y

end p521

end Go.Arith.Curves
