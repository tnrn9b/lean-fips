/-
  Go/Idioms.lean — reusable lemmas about the branch-free idioms that recur
  throughout crypto/internal/fips140.

  Constant-time Go code is written from a small vocabulary: widen a value,
  subtract one, and read the sign bit to turn "is this zero" into a 0/1 mask;
  build an all-ones or all-zeros mask from a 0/1 flag and select with it. The
  same shapes appear in subtle, bigmod, nistec and mlkem, so the lemmas are
  proved once here rather than per call site.

  All proofs here are kernel-checked: none uses `bv_decide` or `native_decide`,
  so none carries a native axiom and none needs an `ALLOW_NATIVE` entry.

  `Go/Decide.lean` is imported for `instDecidableForallUInt8`, which is what
  lets `mask_recombine` below be closed by plain `decide` over 2^16 cases
  instead of by `bv_decide`, which would add a native axiom.
-/
import GoFips140Lean.Go.Decide


namespace Go.Idioms

/-- `Int32.toUInt32` is injective: it reinterprets the bits and changes no
    width, so it loses nothing. -/
theorem int32_toUInt32_inj {x y : Int32} (h : x.toUInt32 = y.toUInt32) : x = y :=
  Int32.toBitVec_inj.1 (by
    rw [← Int32.toBitVec_toUInt32, ← Int32.toBitVec_toUInt32, h])

/-- The borrow idiom.

    For a 64-bit value already known to fit in 32 bits, subtracting one and
    taking the top bit decides whether the value was zero: only `0 - 1` borrows
    all the way into bit 63.

    This is what Go's `(uint64(uint32(x^y)) - 1) >> 63` is doing, and the
    32-bit-range hypothesis is what makes it sound — without it, any value with
    bit 63 already set would also report 1. -/
theorem sub_one_shiftRight_63 (u : UInt64) (hu : u.toNat < 4294967296) :
    ((u - 1) >>> 63) = if u = 0 then 1 else 0 := by
  rw [← UInt64.toNat_inj, UInt64.toNat_shiftRight, UInt64.toNat_sub]
  by_cases h : u = 0
  · subst h; simp
  · have hne : u.toNat ≠ 0 := fun hc => h (UInt64.toNat_inj.1 (by simpa using hc))
    simp [h, Nat.shiftRight_eq_div_pow]
    omega

#guard decide (((31 : Int32).toBitVec.smod 32).toNat = 31)
/-- The borrow idiom at width 31, SIGNED.

    `ConstantTimeLessOrEq`'s body is `((x32 - y32 - 1) >> 31) & 1`. That is the
    SAME SHAPE as `sub_one_shiftRight_63` but over a DIFFERENT TYPE, and the
    difference is not cosmetic:

    * `sub_one_shiftRight_63` is on `UInt64`, where `>>>` is a LOGICAL shift and
      the question is whether `u` was zero. Its hypothesis `u.toNat < 2^32`
      confines the value to the low half so that only `0 - 1` can set bit 63.
    * This lemma is on `Int32`, where `>>>` is an ARITHMETIC shift (Prelude A3),
      so `d >>> 31` is all-ones or all-zeros, and the `& 1` reads it back as
      0/1. The question is not whether `d` is zero but whether `d` is NEGATIVE,
      and there is NO range hypothesis: the statement holds for every `Int32`.

    So the "same proof shape" predicted earlier is the right description of
    the structure and the wrong description of the content: the sign-bit read
    needs `BitVec.sshiftRight'` and `BitVec.msb_eq_toInt`, where the unsigned
    one needed only `Nat` division. The shift count `31` is carried as an
    `Int32`, which is what the Go source's `>> 31` elaborates to here, and
    `(31 : Int32).toBitVec.smod 32 = 31` is discharged by `decide`.

    **What the CALLER still has to supply, and why.** This lemma says the body
    computes the sign bit of `x32 - y32 - 1`. It does NOT say that sign bit
    equals `x ≤ y`, because at `int32` width the subtraction WRAPS: the caller
    must rule the wrap out, which is exactly what
    `constantTimeLessOrEq_spec`'s domain hypothesis does. See the note there. -/
theorem sub_one_shiftRight_31 (d : Int32) :
    ((d >>> (31 : Int32)) &&& 1) = if d.toInt < 0 then 1 else 0 := by
  rw [← Int32.toBitVec_inj, Int32.toBitVec_and, Int32.toBitVec_shiftRight,
    ← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_sshiftRight']
  -- The shift count is an `Int32`; `smod 32` is Lean's own count reduction,
  -- which at 31 is the identity. (Go has NO shift-count reduction: its
  -- out-of-range behaviour is handled in `shrVal`, not here.)
  have h31 : ((31 : Int32).toBitVec.smod 32).toNat = 31 := by decide
  rw [h31]
  have hmsb : d.toBitVec.msb = decide (d.toBitVec.toInt < 0) := BitVec.msb_eq_toInt
  have hdi : d.toBitVec.toInt = d.toInt := by rfl
  rw [hmsb, hdi]
  by_cases h : d.toInt < 0
  · -- Negative: the arithmetic shift fills with ones, so the low bit is 1.
    simp only [h, decide_true, ite_true]
    have hz : (2 ^ 32 - 1 - d.toBitVec.toNat) >>> 31 = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      have := BitVec.toInt_neg_iff.mp h
      omega
    rw [hz]; simp
  · -- Non-negative: the value is below 2^31, so every bit from 31 up is 0.
    simp only [h, decide_false, Bool.false_eq_true, ite_false]
    have hn : d.toBitVec.toNat >>> 31 = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      have : ¬ (2 ^ 32 ≤ 2 * d.toBitVec.toNat) :=
        fun hc => h (BitVec.toInt_neg_iff.mpr hc)
      omega
    rw [hn]; simp

/-! ## The mask idiom

  `ConstantTimeCopy` builds a complementary mask pair from a 0/1 flag and
  selects with it. Two lemmas, and the second is what the aliasing spec in
  `Fips140/Subtle.lean` turns on. -/

/-- `byte(^(v-1))` is the bitwise complement of `byte(v-1)`.

    Go's `^` here is unary bitwise NOT. The point is that the truncation to
    `byte` and the complement COMMUTE, so the two masks really are
    complementary at width 8 and not merely at width 64 before truncation.
    Without this the mask pair would have to be reasoned about through two
    independent truncations. -/
theorem byte_not_sub_one (v : Int64) :
    (~~~ (v - 1)).toUInt64.toUInt8 = ~~~ ((v - 1).toUInt64.toUInt8) := by
  rw [← UInt64.toUInt8_not]
  congr 1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
#guard decide (∀ a m : UInt8, (a &&& m) ||| (a &&& (~~~ m)) = a)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- **A byte masked by `m` ORed with itself masked by `~~~m` is itself.**

    This is why `ConstantTimeCopy` is the IDENTITY when `x` and `y` are the
    SAME slice, for EVERY `v` and not only for `v ∈ {0, 1}`: the two reads see
    one byte, and the two masks partition its bits. See
    `constantTimeCopy_alias_self` in `Fips140/Subtle.lean`.

    Exhaustive over all 65536 pairs; kernel-checked, no `bv_decide`, via
    `Go.instDecidableForallUInt8`. Costs about 27s. -/
theorem mask_recombine : ∀ a m : UInt8, (a &&& m) ||| (a &&& (~~~ m)) = a := by
  decide

#guard decide (∀ a : UInt8, a &&& 255 = a)
/-- The all-ones mask keeps the byte: `xmask` at `v = 0`, `ymask` at `v = 1`.
    256 cases. -/
theorem and_all_ones : ∀ a : UInt8, a &&& 255 = a := by decide

#guard decide (∀ a : UInt8, a &&& 0 = 0)
/-- The zero mask discards the byte: `xmask` at `v = 1`, `ymask` at `v = 0`.
    256 cases. -/
theorem and_zero_mask : ∀ a : UInt8, a &&& 0 = 0 := by decide

end Go.Idioms
