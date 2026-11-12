/-
  Shallow embedding of go1.24.7 crypto/internal/fips140/subtle/constant_time.go.

  Each definition is a transliteration of one Go function through Go.Prelude.
  The Go source is reproduced in the docstring so a reader can diff the two
  by eye; that eyeball diff plus the differential KAT harness is the evidence
  that the embedding is faithful. The embedding itself is trusted.

  SCOPE NOTE: these theorems are about FUNCTIONAL correctness only. They say
  nothing about timing. Constant-time behaviour is a property of emitted
  machine code, not of Go source, and is out of scope for this file.

  PROOF STYLE: no native tactic (`bv_decide`, `native_decide`) is used in this
  file, so every theorem below reduces to `propext`, `Classical.choice` and
  `Quot.sound`. A native-tactic proof would need an `ALLOW_NATIVE` entry. Small
  domains go to `decide`; the rest to hand proofs over the idiom lemmas in
  Go/Idioms.lean.
-/
import GoFips140Lean.Go.Prelude
import GoFips140Lean.Go.Decide
import GoFips140Lean.Go.Idioms

namespace Go.Fips140.Subtle

open Go

/-! ## The hand-written transliterations: `Legacy`

  **Why these six definitions sit in a `Legacy` namespace.**

  `SubtleDerived.lean` derives each of them a second time, from the Go source text, and
  bridges the two with a `<name>_derived_eq` theorem. It then makes the
  DERIVED definition authoritative. If the transliteration were deleted at
  that point, or if the derived definition simply took its name, every bridge
  theorem would become `rfl` and the evidence it carries — that two
  independent routes from the same Go source agree — would be destroyed
  silently, by a rename rather than by a decision.

  So the transliterations are kept, under their own namespace, and the bridge
  theorems in `Fips140/SubtleDerived.lean` point at `Legacy.*` by name. They
  are the hand-checked, KAT-tested artefact that derivation is checked against.

  **The `export` below is what keeps the existing names working.** The specs
  in this file, `Fips140/SubtleKAT.lean` (AUTO-GENERATED — regenerating it
  needs a go1.24.7 toolchain this machine does not have) and
  `tools/check-axioms.sh` all name `Go.Fips140.Subtle.constantTime*`. `export`
  makes each of those an alias for the `Legacy` definition, so the move is a
  relocation of the definitions and not a rename of the interface. -/

namespace Legacy

/-- `func ConstantTimeByteEq(x, y uint8) int {`
    `  return int((uint32(x^y) - 1) >> 31)`
    `}` -/
def constantTimeByteEq (x y : uint8) : int :=
  u32_to_int ((u8_to_u32 (x ^^^ y) - 1) >>> 31)

/-- `func ConstantTimeEq(x, y int32) int {`
    `  return int((uint64(uint32(x^y)) - 1) >> 63)`
    `}` -/
def constantTimeEq (x y : int32) : int :=
  u64_to_int ((u32_to_u64 (i32_to_u32 (x ^^^ y)) - 1) >>> 63)

/-- `func ConstantTimeSelect(v, x, y int) int { return ^(v-1)&x | (v-1)&y }`
    Note `^` is Go's unary bitwise NOT here, not xor. -/
def constantTimeSelect (v x y : int) : int :=
  (~~~ (v - 1) &&& x) ||| ((v - 1) &&& y)

/-- `func ConstantTimeLessOrEq(x, y int) int {`
    `  x32 := int32(x); y32 := int32(y)`
    `  return int(((x32 - y32 - 1) >> 31) & 1)`
    `}` -/
def constantTimeLessOrEq (x y : int) : int :=
  i32_to_int (((int_to_i32 x - int_to_i32 y - 1) >>> 31) &&& 1)

/-- `func ConstantTimeCompare(x, y []byte) int` — the accumulator loop
    `v |= x[i] ^ y[i]` read functionally. -/
def constantTimeCompare (x y : slice byte) : int :=
  if x.size ≠ y.size then 0
  else constantTimeByteEq
    ((List.zipWith (· ^^^ ·) x.toList y.toList).foldl (· ||| ·) 0) 0

/-- `func ConstantTimeCopy(v int, x, y []byte)`.
    Go mutates `x` in place and panics on a length mismatch. Modelled as a
    total function returning the new `x`, with the length equality as a
    dependent precondition instead of a panic.

    FAITHFULNESS CAVEAT: Go's version is unsound to model this way if `x` and
    `y` alias, since the reads of `y[i]` would observe earlier writes to
    `x[i]`.

    THE ALIASED CASE IS NOW MEASURED, NOT ASSUMED. This definition is a
    faithful model only for non-aliased `x` and `y`; on aliased slices it
    disagrees with the derived, store-model semantics of the same Go text. The
    disagreement is pinned in `Fips140/SubtleDerived.lean` as
    `Derived.copy_alias_backward_cascades`: with `x = a[1..4)` and
    `y = a[0..3)` over `a = #[1,2,3,4]` and `v = 1`, the store model gives
    `#[1,1,1,1]` (each write is seen by the next read) while this definition,
    applied to the same two slices read out as values, gives `x' = #[1,2,3]`,
    i.e. `#[1,1,2,3]` for the array. The exactly-aliased case, where the loop
    is the identity, is `Derived.copy_alias_self`. No claim in this module
    rests on a "callers never alias" argument. -/
def constantTimeCopy (v : int) (x y : slice byte) (_h : x.size = y.size) :
    slice byte :=
  let xmask := int_to_byte (v - 1)
  let ymask := int_to_byte (~~~ (v - 1))
  Array.ofFn (n := x.size) fun i =>
    (x[i]! &&& xmask) ||| (y[i]! &&& ymask)

end Legacy

/-! ### The unqualified names

  `Go.Fips140.Subtle.constantTimeByteEq` and the other five remain usable, as
  aliases for the `Legacy` definitions. Everything downstream — the specs
  below, the generated KAT, the axiom gate's theorem list — keeps working, and
  the bridge theorems in `Fips140/SubtleDerived.lean` still name `Legacy.*`
  explicitly so they cannot be collapsed by a later rename. -/

export Legacy (constantTimeByteEq constantTimeEq constantTimeSelect
  constantTimeLessOrEq constantTimeCompare constantTimeCopy)

/-! ## Specifications -/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
#guard decide (∀ x y : uint8, constantTimeByteEq x y = (if x = y then 1 else 0))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The result is exactly the indicator of equality. Exhaustive over all
    65536 pairs; kernel-checked. -/
theorem constantTimeByteEq_spec :
    ∀ x y : uint8, constantTimeByteEq x y = (if x = y then 1 else 0) := by
  decide

theorem constantTimeByteEq_self (x : uint8) : constantTimeByteEq x x = 1 := by
  have := constantTimeByteEq_spec x x; simpa using this

theorem constantTimeByteEq_ne {x y : uint8} (h : x ≠ y) :
    constantTimeByteEq x y = 0 := by
  have := constantTimeByteEq_spec x y; simpa [h] using this

/-- The `int32` domain is 2^64 pairs, far out of reach for `decide`. Proved by
    hand instead, via the borrow idiom: `x ^^^ y` is zero exactly when the
    arguments agree, and widening it to 64 bits puts it in range for
    `sub_one_shiftRight_63`. -/
theorem constantTimeEq_spec (x y : int32) :
    constantTimeEq x y = (if x = y then 1 else 0) := by
  unfold constantTimeEq u64_to_int u32_to_u64 i32_to_u32
  have hu : ((x ^^^ y).toUInt32).toUInt64.toNat < 4294967296 := by
    rw [UInt32.toNat_toUInt64]; exact UInt32.toNat_lt_size _
  rw [Go.Idioms.sub_one_shiftRight_63 _ hu]
  have hz0 : ((x ^^^ y).toUInt32).toUInt64 = 0 ↔ (x ^^^ y).toUInt32 = 0 := by
    rw [← UInt64.toNat_inj, ← UInt32.toNat_inj, UInt32.toNat_toUInt64]
    simp
  have hiff : ((x ^^^ y).toUInt32) = 0 ↔ x = y := by
    rw [Int32.toUInt32_xor, UInt32.xor_eq_zero_iff]
    exact ⟨Go.Idioms.int32_toUInt32_inj, fun h => by rw [h]⟩
  by_cases h : x = y
  · have hc : ((x ^^^ y).toUInt32).toUInt64 = 0 := hz0.2 (hiff.2 h)
    rw [ite_eq_left hc, ite_eq_left h]; rfl
  · have hc : ¬ (((x ^^^ y).toUInt32).toUInt64 = 0) :=
      fun hcc => h (hiff.1 (hz0.1 hcc))
    rw [ite_eq_right hc, ite_eq_right h]; rfl

theorem constantTimeEq_self (x : int32) : constantTimeEq x x = 1 := by
  have := constantTimeEq_spec x x; simpa using this

theorem constantTimeEq_ne {x y : int32} (h : x ≠ y) :
    constantTimeEq x y = 0 := by
  have := constantTimeEq_spec x y; simpa [h] using this

theorem constantTimeSelect_one (x y : int) : constantTimeSelect 1 x y = x := by
  unfold constantTimeSelect; simp

theorem constantTimeSelect_zero (x y : int) : constantTimeSelect 0 x y = y := by
  unfold constantTimeSelect; simp

/-! ### `ConstantTimeLessOrEq`

  **The domain hypothesis is load-bearing, and it is where the Go function's
  own "behavior is undefined" comment becomes a Lean obligation.**

  Go's comment reads "Its behavior is undefined if x or y are negative or
  > 2**31 - 1". That is not a caveat about edge-case precision: outside the
  domain the function genuinely computes something other than `≤`. The
  measured counter-example, against the real toolchain, is
  `le(MinInt32, 0) = 0` where `MinInt32 ≤ 0` holds — so a version of this
  theorem without the hypothesis would be FALSE, not merely harder to prove.

  The hypothesis is therefore stated at exactly Go's own domain,
  `0 ≤ x, y ≤ 2^31 - 1`, and not at anything weaker.

  **Where it is CONSUMED, which is the test that it is not decoration.** The
  body is `((x32 - y32 - 1) >> 31) & 1`. `Go.Idioms.sub_one_shiftRight_31`
  says that expression is the SIGN BIT of `x32 - y32 - 1`, and that lemma
  needs no hypothesis at all. The hypothesis is spent entirely on the three
  `Int.bmod` steps below, which is to say on excluding WRAPAROUND:

  * `int32(x)` must not lose information — `hx32`, `hy32`;
  * `x32 - y32` must not wrap — needs both in `[0, 2^31)`, so the difference
    is in `(-2^31, 2^31)`;
  * subtracting one must not wrap either.

  Drop the hypothesis and the second step is what fails: at `x = MinInt32`,
  `y = 0` the difference `x - y - 1` wraps to a POSITIVE `Int32`, the sign bit
  reads 0, and the function answers 0 where `≤` answers 1. The counter-example
  is not an artefact of the model; it is the Go function. -/

#guard decide (((1 : Int32)).toInt = 1)
/-- **`ConstantTimeLessOrEq` is the indicator of `≤` on Go's own stated
    domain.** See the note above on why the hypothesis cannot be dropped and
    where each half of it is spent. -/
theorem constantTimeLessOrEq_spec (x y : int)
    (hx : 0 ≤ x.toInt ∧ x.toInt ≤ 2147483647)
    (hy : 0 ≤ y.toInt ∧ y.toInt ≤ 2147483647) :
    constantTimeLessOrEq x y = (if x.toInt ≤ y.toInt then 1 else 0) := by
  unfold Legacy.constantTimeLessOrEq i32_to_int int_to_i32
  rw [Go.Idioms.sub_one_shiftRight_31]
  -- The three no-wrap steps. Each is where the domain hypothesis is spent.
  have hx32 : x.toInt32.toInt = x.toInt := by
    rw [Int64.toInt_toInt32]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hy32 : y.toInt32.toInt = y.toInt := by
    rw [Int64.toInt_toInt32]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hd : (x.toInt32 - y.toInt32 - 1).toInt = x.toInt - y.toInt - 1 := by
    rw [Int32.toInt_sub, Int32.toInt_sub, hx32, hy32]
    have h1 : (x.toInt - y.toInt).bmod (2 ^ 32) = x.toInt - y.toInt :=
      Int.bmod_eq_of_le (by omega) (by omega)
    rw [h1]
    have hone : ((1 : Int32)).toInt = 1 := by decide
    rw [hone]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [hd]
  by_cases h : x.toInt ≤ y.toInt
  · rw [ite_eq_left (by omega : x.toInt - y.toInt - 1 < 0), ite_eq_left h]; rfl
  · rw [ite_eq_right (by omega : ¬(x.toInt - y.toInt - 1 < 0)), ite_eq_right h]; rfl

/-- The two corners of the domain, pinned so a regression in the arithmetic
    shows up as a failing `decide` and not only as a failing proof. -/
theorem constantTimeLessOrEq_corners :
    (constantTimeLessOrEq 0 0, constantTimeLessOrEq 2147483647 0,
     constantTimeLessOrEq 0 2147483647, constantTimeLessOrEq 2147483647 2147483647)
    = (1, 0, 1, 1) := by rfl

#guard decide (constantTimeLessOrEq (-2147483648) 0 = 0
    ∧ ((-2147483648 : int)).toInt ≤ ((0 : int)).toInt)
/-- **The counter-example that makes the domain hypothesis necessary**, pinned
    in the library rather than described in a comment.

    `-2147483648` is `MinInt32`, which is OUTSIDE the hypothesis' `0 ≤ x`.
    There `x ≤ y` holds and the function answers 0, so
    `constantTimeLessOrEq_spec` with the hypothesis dropped would be refuted by
    this very line. It matches the measured behaviour of the real go1.24.7
    function, which is why the hypothesis is Go's domain and not Lean's
    convenience. -/
theorem constantTimeLessOrEq_outside_domain :
    constantTimeLessOrEq (-2147483648) 0 = 0
    ∧ ((-2147483648 : int)).toInt ≤ ((0 : int)).toInt := by
  refine ⟨by rfl, by decide⟩

/-! ### `ConstantTimeCompare`

  Two lemmas then the spec. Each is stated separately so a reader can check
  the induction without the Go function in view. -/

/-- A left fold of `|||` is zero exactly when the seed and every element are.
    Induction on the list; `UInt8.or_eq_zero_iff` does the one-step work. -/
theorem foldl_or_eq_zero : ∀ (l : List uint8) (a : uint8),
    l.foldl (· ||| ·) a = 0 ↔ (a = 0 ∧ ∀ b ∈ l, b = 0) := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons c rest ih =>
      intro a
      rw [List.foldl_cons, ih (a ||| c)]
      constructor
      · intro ⟨h1, h2⟩
        rw [UInt8.or_eq_zero_iff] at h1
        exact ⟨h1.1, by
          intro b hb
          cases List.mem_cons.mp hb with
          | inl h => exact h ▸ h1.2
          | inr h => exact h2 b h⟩
      · intro ⟨h1, h2⟩
        refine ⟨?_, fun b hb => h2 b (List.mem_cons_of_mem _ hb)⟩
        rw [UInt8.or_eq_zero_iff]
        exact ⟨h1, h2 c (List.mem_cons_self ..)⟩

/-- Every pointwise XOR vanishing is the same thing as the arrays being equal
    — GIVEN that the sizes agree.

    **The size hypothesis is not slack.** `zipWith` truncates to the shorter
    list, so without it `#[]` and `#[1]` would satisfy the left side (the
    zipped list is empty, so "every element is zero" holds vacuously) and
    refute the right. That is the empty-slice case, and it is the
    reason `ConstantTimeCompare`'s own length guard exists in the Go source. -/
theorem zipxor_zero_iff (x y : slice byte) (hs : x.size = y.size) :
    (∀ b ∈ List.zipWith (· ^^^ ·) x.toList y.toList, b = 0) ↔ x = y := by
  constructor
  · intro h
    apply Array.ext_getElem?
    intro j
    by_cases hj : j < x.size
    · have hjy : j < y.size := by omega
      have hmem : (x[j] ^^^ y[j]) ∈ List.zipWith (· ^^^ ·) x.toList y.toList := by
        rw [List.mem_iff_getElem]
        refine ⟨j, by simp [List.length_zipWith]; omega, ?_⟩
        rw [List.getElem_zipWith]; simp
      have hz := UInt8.xor_eq_zero_iff.mp (h _ hmem)
      rw [Array.getElem?_eq_getElem hj, Array.getElem?_eq_getElem hjy, hz]
    · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
  · intro h b hb
    subst h
    rw [List.mem_iff_getElem] at hb
    obtain ⟨j, hj, hbj⟩ := hb
    rw [List.getElem_zipWith] at hbj
    rw [← hbj]; simp

/-- **`ConstantTimeCompare` is exactly the indicator of array equality.**

    UNCONDITIONAL: no length hypothesis and no size bound. The length guard is
    inside the function, so the mismatched case is handled by the theorem
    rather than excluded from it, and the `2 ^ 63` bounds that the loop
    BRIDGES carry are absent here because this is a statement about the
    transliteration alone, which never reads a loop counter back as a `Nat`.

    the `ConstantTimeCompare #[] #[] = 1` is the `x = y` branch at
    the empty array; `constantTimeCompare_empty` below pins it by computation
    as well. -/
theorem constantTimeCompare_spec (x y : slice byte) :
    constantTimeCompare x y = (if x = y then 1 else 0) := by
  unfold Legacy.constantTimeCompare
  by_cases hs : x.size = y.size
  · rw [ite_eq_right (by simp [hs])]
    rw [constantTimeByteEq_spec]
    have hf := foldl_or_eq_zero (List.zipWith (· ^^^ ·) x.toList y.toList) 0
    by_cases hxy : x = y
    · rw [ite_eq_left hxy, ite_eq_left (hf.mpr ⟨rfl, (zipxor_zero_iff x y hs).mpr hxy⟩)]
    · rw [ite_eq_right hxy]
      refine ite_eq_right (fun hc => hxy ?_)
      exact (zipxor_zero_iff x y hs).mp (hf.mp hc).2
  · rw [ite_eq_left (by simp [hs] : x.size ≠ y.size)]
    exact (ite_eq_right (fun hc => hs (by rw [hc]))).symm

/-- the empty-slice case, pinned by computation: two EMPTY slices compare equal, so
    the loop runs zero iterations and the accumulator stays 0. -/
theorem constantTimeCompare_empty : constantTimeCompare #[] #[] = 1 := by rfl

/-- The mismatched-length case, pinned: the guard returns 0 before the loop. -/
theorem constantTimeCompare_ne_size : constantTimeCompare #[] #[0] = 0 := by rfl

/-! ### `ConstantTimeCopy`

  **THE UNCONSTRAINED STATEMENT IS FALSE AS WRITTEN, AND THIS IS THE CORRECTION.**

  The unconstrained form is

      constantTimeCopy v x y h = if v = 1 then y else x

  with `v` unconstrained. That is refuted by computation: at `v = 7` the masks
  are `xm 7 = 6` and `ym 7 = 249`, and

      constantTimeCopy 7 #[1,2,3] #[9,9,9] = #[9, 11, 11]

  which is neither `y` nor `x`. At `v = 2` it is `#[9, 8, 9]`. Both are pinned
  below as `constantTimeCopy_undefined_v`.

  This is not a defect in the model. The Go source says so itself: "Its
  behavior is undefined if v takes any other value." The unconstrained form simply omits
  the hypothesis that comment corresponds to, exactly as it would have omitted
  `LessOrEq`'s domain if that one had not been flagged. So the theorem carries
  `v = 0 ∨ v = 1`, and the `v ∉ {0,1}` case is PINNED rather than quietly
  dropped — which is the difference between a hypothesis and a silent
  weakening.

  The mask polarity runs OPPOSITE to the names, which is a separate trap:
  `v = 1` gives `xmask = 0x00`, `ymask = 0xFF`, so `v = 1` copies `y` INTO
  `x`. That matches `Derived.mask_polarity`, which pins the four mask bytes,
  and the two directions are stated as separate corollaries below so neither
  can be read off the names. -/

#guard decide (¬((0 : int) = 1))
/-- **`ConstantTimeCopy` selects `y` at `v = 1` and keeps `x` at `v = 0`.**

    The `v = 0 ∨ v = 1` hypothesis is Go's own "behavior is undefined if v
    takes any other value", and it is NECESSARY: see
    `constantTimeCopy_undefined_v` for the refutation of the unconstrained
    form. -/
theorem constantTimeCopy_spec (v : int) (x y : slice byte) (h : x.size = y.size)
    (hv : v = 0 ∨ v = 1) :
    constantTimeCopy v x y h = if v = 1 then y else x := by
  cases hv with
  | inl h0 =>
      subst h0
      rw [ite_eq_right (by decide : ¬((0 : int) = 1))]
      show Array.ofFn (n := x.size) (fun i =>
        (x[i]! &&& int_to_byte ((0 : int) - 1))
          ||| (y[i]! &&& int_to_byte (~~~ ((0 : int) - 1)))) = x
      have hm : (int_to_byte ((0 : int) - 1), int_to_byte (~~~ ((0 : int) - 1)))
          = ((255 : byte), (0 : byte)) := by rfl
      apply Array.ext_getElem?
      intro j
      by_cases hj : j < x.size
      · rw [Array.getElem?_eq_getElem (by simpa using hj), Array.getElem_ofFn,
          Array.getElem?_eq_getElem hj]
        show some ((x[j]! &&& 255) ||| (y[j]! &&& 0)) = some x[j]
        simp only [getElem!_pos, hj, Go.Idioms.and_all_ones,
          Go.Idioms.and_zero_mask, UInt8.or_zero]
      · rw [Array.getElem?_eq_none (by simpa using hj),
          Array.getElem?_eq_none (by omega)]
  | inr h1 =>
      subst h1
      rw [ite_eq_left (rfl : (1 : int) = 1)]
      show Array.ofFn (n := x.size) (fun i =>
        (x[i]! &&& int_to_byte ((1 : int) - 1))
          ||| (y[i]! &&& int_to_byte (~~~ ((1 : int) - 1)))) = y
      apply Array.ext_getElem?
      intro j
      by_cases hj : j < x.size
      · have hjy : j < y.size := by omega
        rw [Array.getElem?_eq_getElem (by simpa using hj), Array.getElem_ofFn,
          Array.getElem?_eq_getElem hjy]
        show some ((x[j]! &&& 0) ||| (y[j]! &&& 255)) = some y[j]
        simp only [getElem!_pos, hj, hjy, Go.Idioms.and_all_ones,
          Go.Idioms.and_zero_mask, UInt8.zero_or]
      · rw [Array.getElem?_eq_none (by simpa using hj),
          Array.getElem?_eq_none (by omega)]

/-- `v = 1` copies `y` into `x`. Named so the polarity is readable without
    tracing the masks; see the section header. -/
theorem constantTimeCopy_one (x y : slice byte) (h : x.size = y.size) :
    constantTimeCopy 1 x y h = y := by
  rw [constantTimeCopy_spec 1 x y h (Or.inr rfl)]; rfl

/-- `v = 0` leaves `x` unchanged. -/
theorem constantTimeCopy_zero (x y : slice byte) (h : x.size = y.size) :
    constantTimeCopy 0 x y h = x := by
  rw [constantTimeCopy_spec 0 x y h (Or.inl rfl)]; rfl

/-- **The refutation of the unconstrained form**, pinned in the library.

    At `v = 7` and at `v = 2` the result is neither `y` nor `x`, so
    `constantTimeCopy_spec` WITHOUT its `v = 0 ∨ v = 1` hypothesis would be
    false. Go's own comment says the behaviour there is undefined; this is that
    comment turned into a checked statement, so the hypothesis cannot be
    dropped by a later edit without this theorem contradicting the result. -/
theorem constantTimeCopy_undefined_v :
    constantTimeCopy 7 #[1, 2, 3] #[9, 9, 9] rfl = #[9, 11, 11]
    ∧ constantTimeCopy 2 #[1, 2, 3] #[9, 9, 9] rfl = #[9, 8, 9] := by
  refine ⟨by rfl, by rfl⟩

/-- the empty-slice case for `ConstantTimeCopy`: the empty slice, where the loop runs
    zero iterations. -/
theorem constantTimeCopy_empty (v : int) :
    constantTimeCopy v #[] #[] rfl = #[] := by rfl

/-! ### `constantTimeCopy` on ALIASED slices, over `Array`: WHAT CANNOT BE SAID

  `Legacy.constantTimeCopy` takes two `Array UInt8` VALUES. Lean arrays are
  immutable values, so "x and y are the same slice" is expressible here ONLY
  as `x = y`, and at that the function is the identity for every `v`:

      constantTimeCopy v a a rfl = a

  which `constantTimeCopy_alias_self` below proves. But that is a statement
  about two EQUAL VALUES, not about two slices over ONE BACKING ARRAY, and the
  distinction is the whole reason the store model exists. Over `Array`:

  * exact overlap and value-equality are the same thing, so the aliasing
    caveat on `Legacy.constantTimeCopy` survives intact;
  * PARTIAL overlap is not expressible at all. Two slices at offsets 0 and 1
    into one array have no `Array`-level description, so the case where Go's
    writes cascade into later reads cannot even be stated here, let alone
    proved or refuted.

  **This is why the store-model statements in `Fips140/SubtleDerived.lean` are
  the real content of aliasing** and these two theorems are its `Array`
  shadow. `Derived.copy_alias_self` is the store-model version of the first,
  and `Derived.copy_alias_shift_forward` and
  `Derived.copy_alias_backward_cascades` are the two partial-overlap cases
  (forward and backward shift) that have no counterpart here. -/

/-- At a single `Array` VALUE, `constantTimeCopy` is the identity for EVERY
    `v`, with no `v = 0 ∨ v = 1` hypothesis: the two reads see one byte and
    `Go.Idioms.mask_recombine` says the masks partition its bits.

    The absence of the `v` hypothesis is the interesting part. For distinct
    arrays the `v ∉ {0,1}` case is genuinely undefined
    (`constantTimeCopy_undefined_v`); here it is not, because the undefined
    behaviour consists of MIXING two different bytes and there is only one. -/
theorem constantTimeCopy_alias_self (v : int) (a : slice byte) :
    constantTimeCopy v a a rfl = a := by
  show Array.ofFn (n := a.size) (fun i =>
    (a[i]! &&& int_to_byte (v - 1)) ||| (a[i]! &&& int_to_byte (~~~ (v - 1)))) = a
  have hnot : int_to_byte (~~~ (v - 1)) = ~~~ (int_to_byte (v - 1)) := by
    show (~~~ (v - 1)).toUInt64.toUInt8 = ~~~ ((v - 1).toUInt64.toUInt8)
    exact Go.Idioms.byte_not_sub_one v
  apply Array.ext_getElem?
  intro j
  by_cases hj : j < a.size
  · rw [Array.getElem?_eq_getElem (by simpa using hj), Array.getElem_ofFn,
      Array.getElem?_eq_getElem hj]
    rw [hnot]
    simp only [getElem!_pos, hj]
    -- The index arrives in `Fin` form, so `rw` cannot place the lemma; `congr`
    -- descends under the `some` and `exact` matches up to that coercion.
    congr 1
    exact Go.Idioms.mask_recombine _ (int_to_byte (v - 1))
  · rw [Array.getElem?_eq_none (by simpa using hj), Array.getElem?_eq_none (by omega)]

#guard decide (constantTimeCopy 1 #[1, 2, 3] #[9, 9, 9] rfl ≠ #[1, 2, 3]
    ∧ constantTimeCopy 1 #[1, 2, 3] #[1, 2, 3] rfl = #[1, 2, 3])
/-- The aliased case is DISTINGUISHABLE from the non-aliased one — the
    Focus 5's requirement, in the weakest form the `Array` model can state.

    At `v = 1` and distinct contents the function returns `y`; at the same `v`
    with `x` and `y` the same value it returns that value. So the two cases
    have different answers on the same `v`, which is what "distinguishable"
    means. The store-model version, where the two slices really do share a
    backing array, is `Derived.copy_alias_distinguishable`. -/
theorem constantTimeCopy_alias_distinguishable :
    constantTimeCopy 1 #[1, 2, 3] #[9, 9, 9] rfl ≠ #[1, 2, 3]
    ∧ constantTimeCopy 1 #[1, 2, 3] #[1, 2, 3] rfl = #[1, 2, 3] := by
  refine ⟨by decide, by rfl⟩

end Go.Fips140.Subtle
