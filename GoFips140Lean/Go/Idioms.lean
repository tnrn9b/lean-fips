/-
  Go/Idioms.lean — reusable lemmas about the branch-free idioms that recur
  throughout crypto/internal/fips140.

  Constant-time Go code is written from a small vocabulary: widen a value,
  subtract one, and read the sign bit to turn "is this zero" into a 0/1 mask;
  build an all-ones or all-zeros mask from a 0/1 flag and select with it. The
  same shapes appear in subtle, bigmod, nistec and mlkem, so the lemmas are
  proved once here rather than per call site.

  All proofs are kernel-checked: no `bv_decide`, hence no native axiom.
-/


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

end Go.Idioms
