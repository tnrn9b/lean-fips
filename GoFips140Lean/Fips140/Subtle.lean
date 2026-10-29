/-
  Shallow embedding of go1.24.7 crypto/internal/fips140/subtle/constant_time.go.

  Each definition is a transliteration of one Go function through Go.Prelude.
  The Go source is reproduced in the docstring so a reviewer can diff the two
  by eye; that eyeball diff plus the differential KAT harness is the evidence
  that the embedding is faithful. The embedding itself is trusted.

  SCOPE NOTE: these theorems are about FUNCTIONAL correctness only. They say
  nothing about timing. Constant-time behaviour is a property of emitted
  machine code, not of Go source, and is out of scope for this file.

  PROOF POLICY: no `bv_decide` anywhere in this file, so every theorem below
  reduces to the standard axioms. Small domains go to `decide`; the rest to
  hand proofs over the idiom lemmas in Go/Idioms.lean.
-/
import GoFips140Lean.Go.Prelude
import GoFips140Lean.Go.Decide
import GoFips140Lean.Go.Idioms

namespace Go.Fips140.Subtle

open Go

/-! ## The hand-written transliterations: `Legacy`

  **Why these six definitions sit in a `Legacy` namespace.**

  Task 9 derives each of them a second time, from the Go source text, and
  bridges the two with a `<name>_derived_eq` theorem. Task 10 then makes the
  DERIVED definition authoritative. If the transliteration were deleted at
  that point, or if the derived definition simply took its name, every bridge
  theorem would become `rfl` and the evidence it carries — that two
  independent routes from the same Go source agree — would be destroyed
  silently, by a rename rather than by a decision.

  So the transliterations are kept, under their own namespace, and the bridge
  theorems in `Fips140/SubtleDerived.lean` point at `Legacy.*` by name. They
  are the reviewed, KAT-tested artefact that derivation is checked against.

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
    `x[i]`. Callers in this module never alias; that obligation is discharged
    outside Lean. -/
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

end Go.Fips140.Subtle
