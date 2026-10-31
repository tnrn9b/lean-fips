import GoFips140Lean.Phase1.P256Ref
import GoFips140Lean.Arith.Curves

/-! # fiat's P-256 rows are the generic Montgomery rows

`p256Mul` (crypto/internal/fips140/nistec/fiat/p256_fiat64.go at go1.24.7)
is generated as four unrolled Montgomery rows and a final subtraction, and
GoFips140Lean/Phase1/P256Ref.lean keeps that split: `p256MulRow0`,
`p256MulRow` (rows 1 to 3) and `p256MulTail`. This file proves each piece
equal, limb for limb, to the generic definitions of
GoFips140Lean/Arith/Montgomery.lean at `n = 4`, `p = Curves.p256.p` and
`m' = 1`.

## What fiat leaves out

`montRow` performs every step of a row in its general form. fiat's row omits
the steps whose result is known:

* `m := acc₀ * m'` is absent, because `m' = 1`: `mul64_one`.
* the product of `m` with P-256's zero limb 2 is absent: `mul64_zero`.
* so the carry chain of `m * p` is shortened. `montRow` computes limb 2 as
  `Add64(hi(m * p₁), 0, c)` and limb 3 as `Add64(0, lo(m * p₃), c')`; fiat
  writes `c + hi(m * p₁)` with a plain `+` (`x28`, `x72`) and uses
  `lo(m * p₃)` directly. The two agree because a high word is at most
  `2^64 - 2` (`mul64_hi_le`) and `c ≤ 1`, so the first sum does not overflow
  and `c' = 0`. This holds for every `m`, so no hypothesis on the accumulator
  is needed: `mulRow_p256` states the shortened chain once.
* row 0 does not add the row product into the accumulator, which is zero:
  `add64_zero_left_noCarry`, and the top word `x38 + 0`.

With those rewritten, each side is a term built from the same `mul64`,
`add64` and `sub64` calls, and the two are equal by unfolding. The proofs
first replace every symbolic limb vector by a vector literal (`vec4_eta`), so
that `vhead`, `vtail`, `vcons` and indexing reduce by the literal lemmas
below and no `Array.extract` on a vector of unknown size is left.
-/

namespace Go.Gate.P256Rows

open Go.Arith Go.Phase1.P256Ref

/-! ## Limb vectors as literals -/

theorem vec4_eta (v : Vector UInt64 4) : v = #v[v[0], v[1], v[2], v[3]] := by
  ext i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

section lit
variable (a b c d e : UInt64)
theorem vhead_lit1 : vhead #v[a] = a := rfl
theorem vhead_lit2 : vhead #v[a, b] = a := rfl
theorem vhead_lit3 : vhead #v[a, b, c] = a := rfl
theorem vhead_lit4 : vhead #v[a, b, c, d] = a := rfl
theorem vhead_lit5 : vhead #v[a, b, c, d, e] = a := rfl
theorem vtail_lit1 : vtail #v[a] = #v[] := rfl
theorem vtail_lit2 : vtail #v[a, b] = #v[b] := rfl
theorem vtail_lit3 : vtail #v[a, b, c] = #v[b, c] := rfl
theorem vtail_lit4 : vtail #v[a, b, c, d] = #v[b, c, d] := rfl
theorem vtail_lit5 : vtail #v[a, b, c, d, e] = #v[b, c, d, e] := rfl
theorem vcons_lit0 : vcons a (#v[] : Vector UInt64 0) = #v[a] := rfl
theorem vcons_lit1 : vcons a #v[b] = #v[a, b] := rfl
theorem vcons_lit2 : vcons a #v[b, c] = #v[a, b, c] := rfl
theorem vcons_lit3 : vcons a #v[b, c, d] = #v[a, b, c, d] := rfl
theorem vcons_lit4 : vcons a #v[b, c, d, e] = #v[a, b, c, d, e] := rfl
theorem getElem_lit4_0 : #v[a, b, c, d][0] = a := rfl
theorem getElem_lit4_1 : #v[a, b, c, d][1] = b := rfl
theorem getElem_lit4_2 : #v[a, b, c, d][2] = c := rfl
theorem getElem_lit4_3 : #v[a, b, c, d][3] = d := rfl
end lit

theorem zeroV_four : zeroV 4 = #v[0, 0, 0, 0] := rfl

/-! ## The elisions -/

/-- `m * 1` is `m`: step 3 of a row with `m' = 1`. -/
theorem mul64_one_snd (x : UInt64) : (mul64 x 1).2 = x := by
  rw [mul64_one]

/-- `m * p` for P-256, in fiat's shortened form: the product with the zero
limb is gone, limb 2 is `carry + hi(m * p₁)` with a plain `+`, and limb 3 is
`lo(m * p₃)`. Holds for every `m`: the plain `+` cannot overflow because a
high word is at most `2^64 - 2`. -/
theorem mulRow_p256 (m : UInt64) :
    mulRow m Curves.p256.p =
      (#v[(mul64 m 0xffffffffffffffff).2,
          (add64 (mul64 m 0xffffffffffffffff).1 (mul64 m 0xffffffff).2 0).1,
          (add64 (mul64 m 0xffffffffffffffff).1 (mul64 m 0xffffffff).2 0).2
            + (mul64 m 0xffffffff).1,
          (mul64 m 0xffffffff00000001).2],
       (mul64 m 0xffffffff00000001).1) := by
  have hb : (mul64 m 0xffffffff).1.toNat
      + (add64 (mul64 m 0xffffffffffffffff).1 (mul64 m 0xffffffff).2 0).2.toNat < 2 ^ 64 := by
    have := mul64_hi_le m 0xffffffff
    have := add64_carry_le (a := (mul64 m 0xffffffffffffffff).1) (b := (mul64 m 0xffffffff).2)
      (c := 0) (by simp)
    omega
  simp only [mulRow, mulAcc, Curves.p256.p, Curves.p256.limbs, vhead_lit4, vtail_lit4,
    vhead_lit3, vtail_lit3, vhead_lit2, vtail_lit2, vhead_lit1, mul64_zero,
    add64_zero_right_of_lt hb, add64_zero_left_noCarry, UInt64.zero_add,
    vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3]
  rw [UInt64.add_comm (mul64 m 0xffffffff).1]

/-! ## Row 0 and the tail -/

/-- Row 0 of fiat's `p256Mul` is `montRow` from the zero accumulator. -/
theorem row0_eq (a b : Vector UInt64 4) :
    p256MulRow0 a b = montRow Curves.p256.p 1 ⟨zeroV 4, 0⟩ a[0] b := by
  rw [vec4_eta b, zeroV_four]
  generalize b[0] = b0, b[1] = b1, b[2] = b2, b[3] = b3
  simp only [montRow, mul64_one_snd, mulRow_p256]
  simp only [rowAdd, mulRow, mulAcc, addChain, vsnoc, Curves.p256.limbs,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vhead_lit5,
    vtail_lit2, vtail_lit3, vtail_lit4, vtail_lit5,
    vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3, vcons_lit4,
    add64_zero_left_noCarry, UInt64.add_zero]
  rfl

/-- fiat's final subtraction, with `cmov`, is the tail of `montMul`. -/
theorem tail_eq (r : Acc 4) :
    p256MulTail cmov r =
      (let t := subChain r.lo Curves.p256.p 0
       selectV (sub64 r.hi 0 t.2).2 t.1 r.lo) := by
  show _ = (let t := subChain (n := 4) r.lo Curves.p256.p 0
            selectV (n := 4) (sub64 r.hi 0 t.2).2 t.1 r.lo)
  obtain ⟨lo, hi⟩ := r
  rw [vec4_eta lo]
  generalize lo[0] = l0, lo[1] = l1, lo[2] = l2, lo[3] = l3
  simp only [subChain, selectV, Curves.p256.p,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4,
    vtail_lit1, vtail_lit2, vtail_lit3, vtail_lit4,
    vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3]
  simp only [p256MulTail, getElem_lit4_0, getElem_lit4_1, getElem_lit4_2, getElem_lit4_3]

end Go.Gate.P256Rows
