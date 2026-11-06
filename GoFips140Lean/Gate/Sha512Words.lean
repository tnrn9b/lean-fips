import GoFips140Lean.Gate.Sha512Deps
import GoFips140Lean.Spec.SHA512

/-! # The SHA-512 word functions: Go's rotation is FIPS 180-4's `ROTR`

`blockGeneric` (crypto/internal/fips140/sha512/sha512block.go at go1.24.7)
rotates right by calling `bits.RotateLeft64(x, -n)` with a constant `n`; the
evaluator reaches that call as `rotateLeft64Go x (-(Int64.ofNat n))`
(`rotateLeft64_source`, Gate/Sha512Deps.lean). The reference
(Spec/SHA512.lean) rotates with `BitVec.rotateRight`. This module gives

* `rotR x n`, what the evaluator computes for `bits.RotateLeft64(x, -n)`;
* `rotR_eq_ROTR_<n>`: for each of the ten counts the block uses (1, 8, 14,
  18, 19, 28, 34, 39, 41, 61), `rotR x n = ROTR n x` for every word `x`;
* `bigSigma0_go`, `bigSigma1_go`, `sigma0_go`, `sigma1_go`, `ch_go`,
  `maj_go`: each of the six logical functions of FIPS 180-4 §4.1.3, written
  as `blockGeneric` writes it, equals the reference's.

Each count's closed facts (the masked shift `uint(-n) & 63` is `64 - n`, and
`64 - (64 - n)` is `n`) are checked by `decide`, after a `#guard` of the same
claim; the rest is one lemma, `rotR_of_countOk`, for any count passing
`countOk`.
-/

namespace Go.Gate.Sha512Words

open Go Go.Gate.Sha512Deps

/-- What the evaluator computes for `bits.RotateLeft64(x, -n)`: the count
    `-n` reaches the call as the `int` value `-(Int64.ofNat n)`. -/
def rotR (x : UInt64) (n : Nat) : UInt64 := rotateLeft64Go x (-(Int64.ofNat n))

/-! ## The rotation against FIPS 180-4's `ROTR`, on concrete words -/

#guard rotR 0x0123456789abcdef 14 = Spec.SHA512.ROTR 14 0x0123456789abcdef
#guard rotR 0x0123456789abcdef 1 = Spec.SHA512.ROTR 1 0x0123456789abcdef
#guard rotR 0x0123456789abcdef 8 = Spec.SHA512.ROTR 8 0x0123456789abcdef
#guard rotR 0x0123456789abcdef 61 = Spec.SHA512.ROTR 61 0x0123456789abcdef
#guard rotR 0x8000000000000001 41 = Spec.SHA512.ROTR 41 0x8000000000000001
-- The evaluator's own call of the lowered `bits.RotateLeft64`.
#guard rotateLeft64 bitsProg 0x0123456789abcdef (-19)
  = some (Spec.SHA512.ROTR 19 0x0123456789abcdef)

/-! ## Any count passing `countOk` -/

/-- The closed facts about a count `n` that `rotR_of_countOk` needs: Go's
    masked shift `uint64(-n) & 63` is `64 - n`, the right shift `64 - s` is
    `n`, and `0 < n < 64`. -/
def countOk (n : Nat) : Bool :=
  (int_to_u64 (-(Int64.ofNat n)) &&& UInt64.ofNat 63 == UInt64.ofNat (64 - n)) &&
  (UInt64.ofNat 64 - UInt64.ofNat (64 - n) == UInt64.ofNat n) &&
  decide (0 < n) && decide (n < 64)

-- Out-of-range counts fail the check, so it is not vacuous.
#guard !countOk 0
#guard !countOk 64

/-- For a count whose closed facts hold, the evaluator's rotation is
    FIPS 180-4's `ROTR` on every word. -/
theorem rotR_of_countOk (x : UInt64) (n : Nat) (h : countOk n = true) :
    rotR x n = Spec.SHA512.ROTR n x := by
  simp only [countOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs, hr⟩, hn0⟩, hn⟩ := h
  simp only [rotR, rotateLeft64Go, hs, hr]
  have e1 : (UInt64.ofNat (64 - n)).toNat = 64 - n :=
    UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  have e2 : (UInt64.ofNat n).toNat = n :=
    UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  simp only [e1, e2, show ¬(64 - n ≥ 64) by omega, show ¬(n ≥ 64) by omega, ↓reduceIte]
  apply UInt64.toBitVec_inj.1
  simp only [Spec.SHA512.ROTR, BitVec.rotateRight_def, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, UInt64.toBitVec_ofBitVec]
  rw [BitVec.or_comm, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
  have m1 : ((UInt64.ofNat n).toBitVec % 64).toNat = n % 64 := by
    rw [BitVec.toNat_umod, UInt64.toNat_toBitVec, e2]; rfl
  have m2 : ((UInt64.ofNat (64 - n)).toBitVec % 64).toNat = 64 - n % 64 := by
    rw [BitVec.toNat_umod, UInt64.toNat_toBitVec, e1]
    show (64 - n) % 64 = 64 - n % 64
    rw [Nat.mod_eq_of_lt (by omega : 64 - n < 64), Nat.mod_eq_of_lt hn]
  rw [m1, m2]

/-! ## The ten counts -/

#guard countOk 1
theorem rotR_eq_ROTR_1 (x : UInt64) : rotR x 1 = Spec.SHA512.ROTR 1 x :=
  rotR_of_countOk x 1 (by decide)
#guard countOk 8
theorem rotR_eq_ROTR_8 (x : UInt64) : rotR x 8 = Spec.SHA512.ROTR 8 x :=
  rotR_of_countOk x 8 (by decide)
#guard countOk 14
theorem rotR_eq_ROTR_14 (x : UInt64) : rotR x 14 = Spec.SHA512.ROTR 14 x :=
  rotR_of_countOk x 14 (by decide)
#guard countOk 18
theorem rotR_eq_ROTR_18 (x : UInt64) : rotR x 18 = Spec.SHA512.ROTR 18 x :=
  rotR_of_countOk x 18 (by decide)
#guard countOk 19
theorem rotR_eq_ROTR_19 (x : UInt64) : rotR x 19 = Spec.SHA512.ROTR 19 x :=
  rotR_of_countOk x 19 (by decide)
#guard countOk 28
theorem rotR_eq_ROTR_28 (x : UInt64) : rotR x 28 = Spec.SHA512.ROTR 28 x :=
  rotR_of_countOk x 28 (by decide)
#guard countOk 34
theorem rotR_eq_ROTR_34 (x : UInt64) : rotR x 34 = Spec.SHA512.ROTR 34 x :=
  rotR_of_countOk x 34 (by decide)
#guard countOk 39
theorem rotR_eq_ROTR_39 (x : UInt64) : rotR x 39 = Spec.SHA512.ROTR 39 x :=
  rotR_of_countOk x 39 (by decide)
#guard countOk 41
theorem rotR_eq_ROTR_41 (x : UInt64) : rotR x 41 = Spec.SHA512.ROTR 41 x :=
  rotR_of_countOk x 41 (by decide)
#guard countOk 61
theorem rotR_eq_ROTR_61 (x : UInt64) : rotR x 61 = Spec.SHA512.ROTR 61 x :=
  rotR_of_countOk x 61 (by decide)

/-! ## The six logical functions (FIPS 180-4 §4.1.3), as `blockGeneric` writes them -/

/-- `bits.RotateLeft64(e, -14) ^ bits.RotateLeft64(e, -18) ^ bits.RotateLeft64(e, -41)`
    is Σ₁{512}(e), FIPS 180-4 (4.11). -/
theorem bigSigma1_go (e : UInt64) :
    rotR e 14 ^^^ rotR e 18 ^^^ rotR e 41 = Spec.SHA512.bigSigma1 e := by
  rw [rotR_eq_ROTR_14, rotR_eq_ROTR_18, rotR_eq_ROTR_41]; rfl

/-- `bits.RotateLeft64(a, -28) ^ bits.RotateLeft64(a, -34) ^ bits.RotateLeft64(a, -39)`
    is Σ₀{512}(a), FIPS 180-4 (4.10). -/
theorem bigSigma0_go (a : UInt64) :
    rotR a 28 ^^^ rotR a 34 ^^^ rotR a 39 = Spec.SHA512.bigSigma0 a := by
  rw [rotR_eq_ROTR_28, rotR_eq_ROTR_34, rotR_eq_ROTR_39]; rfl

/-- `bits.RotateLeft64(v1, -19) ^ bits.RotateLeft64(v1, -61) ^ (v1 >> 6)` is
    σ₁{512}(v1), FIPS 180-4 (4.13). -/
theorem sigma1_go (v : UInt64) :
    rotR v 19 ^^^ rotR v 61 ^^^ (v >>> UInt64.ofNat 6) = Spec.SHA512.sigma1 v := by
  rw [rotR_eq_ROTR_19, rotR_eq_ROTR_61]; rfl

/-- `bits.RotateLeft64(v2, -1) ^ bits.RotateLeft64(v2, -8) ^ (v2 >> 7)` is
    σ₀{512}(v2), FIPS 180-4 (4.12). -/
theorem sigma0_go (v : UInt64) :
    rotR v 1 ^^^ rotR v 8 ^^^ (v >>> UInt64.ofNat 7) = Spec.SHA512.sigma0 v := by
  rw [rotR_eq_ROTR_1, rotR_eq_ROTR_8]; rfl

/-- `(e & f) ^ (^e & g)` is Ch(e, f, g), FIPS 180-4 (4.8). -/
theorem ch_go (e f g : UInt64) : (e &&& f) ^^^ (~~~e &&& g) = Spec.SHA512.Ch e f g := rfl

/-- `(a & b) ^ (a & c) ^ (b & c)` is Maj(a, b, c), FIPS 180-4 (4.9). -/
theorem maj_go (a b c : UInt64) :
    (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c) = Spec.SHA512.Maj a b c := rfl

end Go.Gate.Sha512Words
