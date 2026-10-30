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
borrow of at most 1; the specifications (`sub64_spec`, `sub64_borrow_le`)
assume it, and so do the equality proofs that rely on them. -/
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

theorem sub64_borrow_le {a b c : UInt64} (_h : c.toNat ≤ 1) :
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

theorem cmov_zero (x y : UInt64) : cmov 0 x y = x := by simp [cmov]

theorem cmov_one (x y : UInt64) : cmov 1 x y = y := by
  simp [cmov]

end Go.Arith
