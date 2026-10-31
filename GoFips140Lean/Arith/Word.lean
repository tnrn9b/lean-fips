/-! # 64-bit word operations

The word-level primitives of generic Montgomery arithmetic: the results of Go's
`math/bits` `Mul64`, `Add64` and `Sub64` (go1.24.7), and the conditional move
fiat-crypto calls `cmovznz`. Each is stated through its `toNat` value, with no
inverses and no `ZMod`.
-/

namespace Go.Arith

/-- Go `bits.Mul64(x, y) (hi, lo uint64)` (go1.24.7 `math/bits`): the 128-bit
product `x * y` split into its high and low words. Returns `(hi, lo)`. -/
def mul64 (a b : UInt64) : UInt64 × UInt64 :=
  let p := a.toNat * b.toNat
  (UInt64.ofNat (p / 2 ^ 64), UInt64.ofNat p)

/-- Go `bits.Add64(x, y, carry uint64) (sum, carryOut uint64)` (go1.24.7
`math/bits`), exactly as Go's body computes it:

    sum = x + y + carry
    carryOut = ((x & y) | ((x | y) &^ sum)) >> 63

Returns `(sum, carryOut)`. This agrees with Go's source (`bits.go`) for every
input, including a carry-in above 1, which Go documents as undefined; compiled
Go on amd64/arm64 can differ there (see Gate/Bits.lean). For a carry-in of at most 1
`carryOut` is the bit carried out of the 64-bit sum (`add64_carry_toNat`); the
specifications (`add64_spec`, `add64_carry_le`) assume that bound. -/
def add64 (x y carry : UInt64) : UInt64 × UInt64 :=
  let sum := x + y + carry
  (sum, ((x &&& y) ||| ((x ||| y) &&& ~~~sum)) >>> 63)

/-- Go `bits.Sub64(x, y, borrow uint64) (diff, borrowOut uint64)` (go1.24.7
`math/bits`), exactly as Go's body computes it:

    diff = x - y - borrow
    borrowOut = ((^x & y) | (^(x ^ y) & diff)) >> 63

Returns `(diff, borrowOut)`. This agrees with Go's source (`bits.go`) for every
input, including a borrow-in above 1, which Go documents as undefined; compiled
Go on amd64/arm64 can differ there (see Gate/Bits.lean). For a borrow-in of at most
1 `borrowOut` is 1 exactly when `x < y + borrow` (`sub64_borrow_eq`); the
specification `sub64_spec` assumes that bound. (`sub64_borrow_le` holds for any
borrow-in.) -/
def sub64 (x y borrow : UInt64) : UInt64 × UInt64 :=
  let diff := x - y - borrow
  (diff, ((~~~x &&& y) ||| (~~~(x ^^^ y) &&& diff)) >>> 63)

/-- fiat-crypto `cmovznz(out, c, x, y)`: `x` when `c = 0`, `y` when `c = 1`.

This models fiat's `cmovznz` only for a condition of 0 or 1. Fiat computes the
mask `c * 0xffffffffffffffff`, which for a larger `c` mixes `x` and `y` bit by
bit. Returning `y` for every nonzero `c` is a convention of this definition,
not fiat's behaviour there. -/
def cmov (c x y : UInt64) : UInt64 :=
  if c = 0 then x else y

theorem mul64_spec (a b : UInt64) :
    (mul64 a b).1.toNat * 2 ^ 64 + (mul64 a b).2.toNat = a.toNat * b.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hp : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
  have hd : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul hp
  simp only [mul64, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by exact_mod_cast hd)]
  have := Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 64)
  omega

/-- The high word of a 64-bit product is at most `2^64 - 2`, since
`(2^64 - 1)^2 = (2^64 - 2) * 2^64 + 1`. So adding a carry of at most 1 to it
cannot overflow. -/
theorem mul64_hi_le (a b : UInt64) : (mul64 a b).1.toNat ≤ 2 ^ 64 - 2 := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hs := mul64_spec a b
  have hle : a.toNat * b.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

theorem uint64_eq_zero_of_toNat_eq_zero {c : UInt64} (h : c.toNat = 0) : c = 0 :=
  UInt64.toNat_inj.mp (by simpa using h)

theorem uint64_eq_one_of_toNat_eq_one {c : UInt64} (h : c.toNat = 1) : c = 1 :=
  UInt64.toNat_inj.mp (by simpa using h)

/-! ## The top bit

Go's carry and borrow formulas compute the bit carried out by combining the
top bits of their operands and result. These lemmas read a top bit as the
number `n / 2 ^ 63 % 2`, so `omega` can relate it to the sums. -/

/-- Shifting a word right by 63 leaves its top bit. -/
theorem shiftRight_63_toNat (v : UInt64) : (v >>> 63).toNat = v.toNat / 2 ^ 63 % 2 := by
  have h := v.toNat_lt
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  show v.toNat / 2 ^ 63 = _
  omega

/-- Bit `i` of `x &&& y`, as a number. -/
theorem and_div_two_pow_mod_two (x y i : Nat) :
    (x &&& y) / 2 ^ i % 2 = min (x / 2 ^ i % 2) (y / 2 ^ i % 2) := by
  rw [← Nat.toNat_testBit, ← Nat.toNat_testBit, ← Nat.toNat_testBit, Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> rfl

/-- Bit `i` of `x ||| y`, as a number. -/
theorem or_div_two_pow_mod_two (x y i : Nat) :
    (x ||| y) / 2 ^ i % 2 = max (x / 2 ^ i % 2) (y / 2 ^ i % 2) := by
  rw [← Nat.toNat_testBit, ← Nat.toNat_testBit, ← Nat.toNat_testBit, Nat.testBit_or]
  cases x.testBit i <;> cases y.testBit i <;> rfl

/-- Bit `i` of `x ^^^ y`, as a number. -/
theorem xor_div_two_pow_mod_two (x y i : Nat) :
    (x ^^^ y) / 2 ^ i % 2 = (x / 2 ^ i % 2 + y / 2 ^ i % 2) % 2 := by
  rw [← Nat.toNat_testBit, ← Nat.toNat_testBit, ← Nat.toNat_testBit, Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> rfl

/-- For a carry-in of at most 1, Go's carry is the bit carried out of the sum. -/
theorem add64_carry_toNat {a b c : UInt64} (h : c.toNat ≤ 1) :
    (add64 a b c).2.toNat = (a.toNat + b.toNat + c.toNat) / 2 ^ 64 := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  simp only [add64, shiftRight_63_toNat, UInt64.toNat_or, UInt64.toNat_and,
    UInt64.toNat_not, UInt64.toNat_add, and_div_two_pow_mod_two,
    or_div_two_pow_mod_two, UInt64.size]
  omega

/-- For a borrow-in of at most 1, Go's borrow is 1 exactly when `a < b + c`. -/
theorem sub64_borrow_eq {a b c : UInt64} (h : c.toNat ≤ 1) :
    (sub64 a b c).2 = if a.toNat < b.toNat + c.toNat then 1 else 0 := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hx : a.toNat ^^^ b.toNat < 2 ^ 64 := Nat.xor_lt_two_pow ha hb
  have hxb := xor_div_two_pow_mod_two a.toNat b.toNat 63
  apply UInt64.toNat_inj.mp
  simp only [sub64, shiftRight_63_toNat, UInt64.toNat_or, UInt64.toNat_and,
    UInt64.toNat_not, UInt64.toNat_xor, UInt64.toNat_sub, and_div_two_pow_mod_two,
    or_div_two_pow_mod_two, UInt64.size]
  split
  · simp only [UInt64.toNat_one]; omega
  · simp only [UInt64.toNat_zero]; omega

theorem add64_carry_le {a b c : UInt64} (h : c.toNat ≤ 1) :
    (add64 a b c).2.toNat ≤ 1 := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  rw [add64_carry_toNat h]
  omega

theorem add64_spec {a b c : UInt64} (h : c.toNat ≤ 1) :
    (add64 a b c).1.toNat + (add64 a b c).2.toNat * 2 ^ 64
      = a.toNat + b.toNat + c.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hs : (add64 a b c).1.toNat = (a.toNat + b.toNat + c.toNat) % 2 ^ 64 := by
    simp only [add64, UInt64.toNat_add]
    omega
  rw [hs, add64_carry_toNat h]
  omega

theorem sub64_borrow_le {a b c : UInt64} :
    (sub64 a b c).2.toNat ≤ 1 := by
  simp only [sub64, shiftRight_63_toNat]
  omega

theorem sub64_spec {a b c : UInt64} (h : c.toNat ≤ 1) :
    a.toNat + (sub64 a b c).2.toNat * 2 ^ 64
      = (sub64 a b c).1.toNat + b.toNat + c.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hd : (a - b - c).toNat
      = (2 ^ 64 - c.toNat + (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64) % 2 ^ 64 := by
    rw [UInt64.toNat_sub, UInt64.toNat_sub]
  have h1 : (sub64 a b c).1 = a - b - c := rfl
  rw [sub64_borrow_eq h, h1]
  split
  · simp only [UInt64.toNat_one]; omega
  · simp only [UInt64.toNat_zero]; omega

/-- The borrow of `c - 0 - b`: 1 exactly when `c < b`, for a borrow-in `b` of at
most 1. -/
theorem sub64_zero_borrow (c b : UInt64) (hb : b.toNat ≤ 1) :
    (sub64 c 0 b).2 = if c.toNat < b.toNat then 1 else 0 := by
  rw [sub64_borrow_eq hb, UInt64.toNat_zero, Nat.zero_add]

/-- Multiplying by 1: the high word is 0 and the low word is `x`. -/
theorem mul64_one (x : UInt64) : mul64 x 1 = (0, x) := by
  have h := x.toNat_lt
  simp only [mul64, UInt64.toNat_one, Nat.mul_one, Nat.div_eq_of_lt h]
  simp

/-- Multiplying by 0: both words are 0. -/
theorem mul64_zero (x : UInt64) : mul64 x 0 = (0, 0) := by
  simp [mul64]

/-- Adding 0 and a carry of 0 to `x` gives `x` and no carry. -/
theorem add64_zero_left_noCarry (x : UInt64) : add64 0 x 0 = (x, 0) := by
  have h := x.toNat_lt
  refine Prod.ext (by simp [add64]) ?_
  apply UInt64.toNat_inj.mp
  rw [add64_carry_toNat (by simp)]
  simp only [UInt64.toNat_zero, Nat.zero_add, Nat.add_zero, Nat.div_eq_of_lt h]

/-- Adding 0 to `h` with carry-in `c` gives `h + c` and no carry out, when the
sum does not overflow. -/
theorem add64_zero_right_of_lt {h c : UInt64} (hlt : h.toNat + c.toNat < 2 ^ 64) :
    add64 h 0 c = (h + c, 0) := by
  refine Prod.ext (by simp [add64]) ?_
  apply UInt64.toNat_inj.mp
  simp only [add64, shiftRight_63_toNat, UInt64.toNat_or, UInt64.toNat_and,
    UInt64.toNat_not, UInt64.toNat_add, UInt64.toNat_zero, and_div_two_pow_mod_two,
    or_div_two_pow_mod_two, UInt64.size]
  omega

theorem cmov_zero (x y : UInt64) : cmov 0 x y = x := by simp [cmov]

theorem cmov_one (x y : UInt64) : cmov 1 x y = y := by
  simp [cmov]

end Go.Arith
