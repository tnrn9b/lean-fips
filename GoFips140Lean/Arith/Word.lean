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
`math/bits`): `sum = x + y + carry` modulo `2^64`, and `carryOut` the bit
carried out, for `carry` in `{0, 1}`. Returns `(sum, carryOut)`.

For a carry-in above 1 the result is unspecified: it may differ from Go's
`bits.Add64`, which Go documents as undefined there. Callers must supply a
carry of at most 1; the specifications (`add64_spec`, `add64_carry_le`) assume
it, and so do the equality proofs that rely on them. -/
def add64 (a b c : UInt64) : UInt64 × UInt64 :=
  let s := a.toNat + b.toNat + c.toNat
  (UInt64.ofNat s, UInt64.ofNat (s / 2 ^ 64))

/-- Go `bits.Sub64(x, y, borrow uint64) (diff, borrowOut uint64)` (go1.24.7
`math/bits`): `diff = x - y - borrow` modulo `2^64`, and `borrowOut` the bit
borrowed, for `borrow` in `{0, 1}`. Returns `(diff, borrowOut)`.

For a borrow-in above 1 the result is unspecified: it may differ from Go's
`bits.Sub64`, which Go documents as undefined there. Callers must supply a
borrow of at most 1; the specification `sub64_spec` assumes it, and so do the
equality proofs that rely on it. (`sub64_borrow_le` holds for any borrow-in.) -/
def sub64 (a b c : UInt64) : UInt64 × UInt64 :=
  (a - b - c, if a.toNat < b.toNat + c.toNat then 1 else 0)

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

theorem add64_carry_le {a b c : UInt64} (h : c.toNat ≤ 1) :
    (add64 a b c).2.toNat ≤ 1 := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  simp only [add64, UInt64.toNat_ofNat']
  omega

theorem add64_spec {a b c : UInt64} (h : c.toNat ≤ 1) :
    (add64 a b c).1.toNat + (add64 a b c).2.toNat * 2 ^ 64
      = a.toNat + b.toNat + c.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  simp only [add64, UInt64.toNat_ofNat']
  omega

theorem sub64_borrow_le {a b c : UInt64} :
    (sub64 a b c).2.toNat ≤ 1 := by
  simp only [sub64]
  split <;> simp

theorem sub64_spec {a b c : UInt64} (h : c.toNat ≤ 1) :
    a.toNat + (sub64 a b c).2.toNat * 2 ^ 64
      = (sub64 a b c).1.toNat + b.toNat + c.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hd : (a - b - c).toNat
      = (2 ^ 64 - c.toNat + (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64) % 2 ^ 64 := by
    rw [UInt64.toNat_sub, UInt64.toNat_sub]
  simp only [sub64]
  split
  · simp only [UInt64.toNat_one]; omega
  · simp only [UInt64.toNat_zero]; omega

/-- The borrow of `c - 0 - b`: 1 exactly when `c < b`. -/
theorem sub64_zero_borrow (c b : UInt64) :
    (sub64 c 0 b).2 = if c.toNat < b.toNat then 1 else 0 := by
  simp [sub64]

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
  simp only [add64, UInt64.toNat_zero, Nat.zero_add, Nat.add_zero,
    Nat.div_eq_of_lt h]
  simp

/-- Adding 0 to `h` with carry-in `c` gives `h + c` and no carry out, when the
sum does not overflow. -/
theorem add64_zero_right_of_lt {h c : UInt64} (hlt : h.toNat + c.toNat < 2 ^ 64) :
    add64 h 0 c = (h + c, 0) := by
  have hd : (h.toNat + 0 + c.toNat) / 2 ^ 64 = 0 := Nat.div_eq_of_lt (by omega)
  simp only [add64, UInt64.toNat_zero, hd]
  refine Prod.ext ?_ (by simp)
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_ofNat', UInt64.toNat_add]
  omega

theorem cmov_zero (x y : UInt64) : cmov 0 x y = x := by simp [cmov]

theorem cmov_one (x y : UInt64) : cmov 1 x y = y := by
  simp [cmov]

end Go.Arith
