import GoFips140Lean.Phase1.P256Ref
import GoFips140Lean.Arith.Curves

/-! # fiat's P-256 rows are the generic Montgomery rows

`p256Mul` (crypto/internal/fips140/nistec/fiat/p256_fiat64.go at go1.24.7)
is generated as four unrolled Montgomery rows and a final subtraction, and
GoFips140Lean/Phase1/P256Ref.lean keeps that split: `p256MulRow0`,
`p256MulRow` (rows 1 to 3) and `p256MulTail`. This file proves each part
equal, limb for limb, to the generic definitions of
GoFips140Lean/Arith/Montgomery.lean at `n = 4`, `p = Curves.p256.p` and
`m' = 1`, and from that `p256MulRef a b = montMul Curves.p256.p 1 a b`
(`mul_eq`), for every pair of limb vectors.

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

/-! ## Rows 1 to 3 -/

/-- Rows 1 to 3 of fiat's `p256Mul` are `montRow`, for every accumulator: the
shortened chain needs no bound on `acc` (see `mulRow_p256`). -/
theorem row_eq (acc : Acc 4) (ai : UInt64) (b : Vector UInt64 4) :
    p256MulRow acc ai b = montRow Curves.p256.p 1 acc ai b := by
  obtain ⟨lo, hi⟩ := acc
  rw [vec4_eta lo, vec4_eta b]
  generalize lo[0] = l0, lo[1] = l1, lo[2] = l2, lo[3] = l3
  generalize b[0] = b0, b[1] = b1, b[2] = b2, b[3] = b3
  simp only [montRow, mul64_one_snd, mulRow_p256]
  simp only [rowAdd, mulRow, mulAcc, addChain, vsnoc, Curves.p256.limbs,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vhead_lit5,
    vtail_lit2, vtail_lit3, vtail_lit4, vtail_lit5,
    vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3, vcons_lit4]
  rfl

/-! ## fiat's masked move

The references take the conditional move as a parameter. fiat's masked
`p256CmovznzU64` agrees with the generic `cmov` for a condition of 0 or 1,
and the condition is always the borrow of a `Sub64`, so the reference with
fiat's move is `p256MulRef`. -/

#guard decide ((0xffffffffffffffff : UInt64).toBitVec = BitVec.allOnes 64)
/-- `0xffffffffffffffff &&& z = z`. -/
theorem allOnes_and (z : UInt64) : (0xffffffffffffffff : UInt64) &&& z = z := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_and]
  rw [show (0xffffffffffffffff : UInt64).toBitVec = BitVec.allOnes 64 by decide]
  exact BitVec.allOnes_and

#guard decide (~~~(0xffffffffffffffff : UInt64) = 0)
/-- fiat's masked conditional move is the generic `cmov` for a condition of 0
    or 1. -/
theorem p256CmovznzU64Ref_eq_cmov {c : UInt64} (hc : c.toNat ≤ 1) (x y : UInt64) :
    p256CmovznzU64Ref c x y = cmov c x y := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h | h
  · rw [uint64_eq_zero_of_toNat_eq_zero h]
    simp [p256CmovznzU64Ref, cmov]
  · rw [uint64_eq_one_of_toNat_eq_one h]
    have h1 : ~~~(0xffffffffffffffff : UInt64) = 0 := by decide
    simp [p256CmovznzU64Ref, cmov, h1, allOnes_and]

/-- The tail of `p256Mul` gives the same result with any two conditional
    moves that agree on a condition of 0 or 1: every move's condition is the
    borrow of the final `Sub64`, which is 0 or 1 whatever its inputs. -/
theorem p256MulTail_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (r : Acc 4) : p256MulTail f r = p256MulTail g r := by
  unfold p256MulTail
  dsimp only
  rcases sub64 r.lo[0] 0xffffffffffffffff 0 with ⟨x174, x175⟩
  rcases sub64 r.lo[1] 0xffffffff x175 with ⟨x176, x177⟩
  rcases sub64 r.lo[2] 0 x177 with ⟨x178, x179⟩
  rcases sub64 r.lo[3] 0xffffffff00000001 x179 with ⟨x180, x181⟩
  have hc := sub64_borrow_le (a := r.hi) (b := 0) (c := x181)
  revert hc
  rcases sub64 r.hi 0 x181 with ⟨d, c⟩
  intro hc
  show #v[f c x174 r.lo[0], f c x176 r.lo[1], f c x178 r.lo[2], f c x180 r.lo[3]]
    = #v[g c x174 r.lo[0], g c x176 r.lo[1], g c x178 r.lo[2], g c x180 r.lo[3]]
  rw [hfg c hc, hfg c hc, hfg c hc, hfg c hc]

/-- The whole reference, likewise. -/
theorem p256MulRefWith_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (a b : Vector UInt64 4) :
    p256MulRefWith f a b = p256MulRefWith g a b :=
  p256MulTail_congr f g hfg _

/-- The reference with fiat's masked move is `p256MulRef`. -/
theorem p256MulRefWith_cmov (a b : Vector UInt64 4) :
    p256MulRefWith p256CmovznzU64Ref a b = p256MulRef a b :=
  p256MulRefWith_congr _ _ (fun _ hc x y => p256CmovznzU64Ref_eq_cmov hc x y) a b

/-! ## The whole multiplication -/

/-- **fiat's `p256Mul` is the generic Montgomery multiplication** at P-256
with `m' = 1`, for all limb vectors: there is no `< p` hypothesis. With
`p256MulRefWith_cmov` it holds for fiat's masked move as well. -/
theorem mul_eq (a b : Vector UInt64 4) : p256MulRef a b = montMul Curves.p256.p 1 a b := by
  -- The statements above, with the limb count `Curves.p256.limbs` written
  -- as 4, so that they rewrite inside `montMul` unfolded at `n = 4`.
  have h0 : ∀ a b, p256MulRow0 a b = montRow (n := 4) Curves.p256.p 1 ⟨zeroV 4, 0⟩ a[0] b :=
    row0_eq
  have h1 : ∀ acc ai b, p256MulRow acc ai b = montRow (n := 4) Curves.p256.p 1 acc ai b :=
    row_eq
  have h2 : ∀ r, p256MulTail cmov r = (let t := subChain (n := 4) r.lo Curves.p256.p 0
      selectV (n := 4) (sub64 r.hi 0 t.2).2 t.1 r.lo) := tail_eq
  show _ = montMul (n := 4) Curves.p256.p 1 a b
  rw [vec4_eta a]
  generalize a[0] = a0, a[1] = a1, a[2] = a2, a[3] = a3
  simp only [p256MulRef, p256MulRefWith, h0, h1, h2,
    getElem_lit4_0, getElem_lit4_1, getElem_lit4_2, getElem_lit4_3]
  simp only [montMul, montLoop, vhead_lit4, vtail_lit4, vhead_lit3, vtail_lit3,
    vhead_lit2, vtail_lit2, vhead_lit1]

/-! ## Square, Add, Sub and Select -/

/-- The Montgomery constant of P-256 is 1. -/
theorem m'_eq_one : Curves.p256.m' = 1 := rfl

/-- fiat's `p256Square` is `p256Mul` with both arguments the same. -/
theorem square_eq_mul (a : Vector UInt64 4) : p256SquareRef a = p256MulRef a a := rfl

/-- fiat's `p256Square` is the generic Montgomery squaring. -/
theorem square_eq (a : Vector UInt64 4) : p256SquareRef a = montSquare Curves.p256.p 1 a := by
  rw [square_eq_mul, mul_eq]
  rfl

/-- `0 &&& z = 0`. -/
theorem zero_and_u64 (z : UInt64) : (0 : UInt64) &&& z = 0 := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_and]
  exact BitVec.zero_and

/-- fiat's `p256Add` is the generic modular addition, for all limb vectors. -/
theorem add_eq (a b : Vector UInt64 4) : p256AddRef a b = modAdd Curves.p256.p a b := by
  show _ = modAdd (n := 4) Curves.p256.p a b
  rw [vec4_eta a, vec4_eta b]
  generalize a[0] = a0, a[1] = a1, a[2] = a2, a[3] = a3
  generalize b[0] = b0, b[1] = b1, b[2] = b2, b[3] = b3
  simp only [p256AddRef, p256AddRefWith, modAdd, addChain, subChain, selectV, Curves.p256.p,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vtail_lit1, vtail_lit2, vtail_lit3,
    vtail_lit4, vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3,
    getElem_lit4_0, getElem_lit4_1, getElem_lit4_2, getElem_lit4_3]

/-- fiat writes the mask on the left of `&&&`, `maskV` on the right. -/
theorem and_comm_p1 (m : UInt64) : m &&& (0xffffffff : UInt64) = 0xffffffff &&& m :=
  UInt64.and_comm _ _

theorem and_comm_p3 (m : UInt64) :
    m &&& (0xffffffff00000001 : UInt64) = 0xffffffff00000001 &&& m :=
  UInt64.and_comm _ _

/-- The part of `p256Sub` after the borrow chain: the masked addition of
`p`, with the mask `m` and the differences `x1`, `x3`, `x5`, `x7` as
variables. -/
theorem sub_core (x1 x3 x5 x7 m : UInt64) :
    #v[(add64 x1 m 0).1,
       (add64 x3 (m &&& 0xffffffff) (add64 x1 m 0).2).1,
       (add64 x5 0 (add64 x3 (m &&& 0xffffffff) (add64 x1 m 0).2).2).1,
       (add64 x7 (m &&& 0xffffffff00000001)
         (add64 x5 0 (add64 x3 (m &&& 0xffffffff) (add64 x1 m 0).2).2).2).1]
      = (addChain (n := 4) #v[x1, x3, x5, x7] (maskV m Curves.p256.p) 0).1 := by
  rw [and_comm_p1, and_comm_p3]
  simp only [addChain, maskV, Curves.p256.p,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vtail_lit1, vtail_lit2, vtail_lit3,
    vtail_lit4, vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3,
    allOnes_and, zero_and_u64]

/-- fiat's `p256Sub` is the generic modular subtraction, for all limb vectors. -/
theorem sub_eq (a b : Vector UInt64 4) : p256SubRef a b = modSub Curves.p256.p a b := by
  show _ = modSub (n := 4) Curves.p256.p a b
  rw [vec4_eta a, vec4_eta b]
  generalize a[0] = a0, a[1] = a1, a[2] = a2, a[3] = a3
  generalize b[0] = b0, b[1] = b1, b[2] = b2, b[3] = b3
  simp only [p256SubRef, p256SubRefWith, modSub, subChain,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vtail_lit2, vtail_lit3,
    vtail_lit4, vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3,
    getElem_lit4_0, getElem_lit4_1, getElem_lit4_2, getElem_lit4_3]
  exact sub_core _ _ _ _ _

/-- fiat's `p256Selectznz` with the generic `cmov` is the generic select, for
every condition. -/
theorem selectznz_eq (c : UInt64) (x y : Vector UInt64 4) :
    p256SelectznzRef c x y = modSelect c x y := by
  show _ = modSelect (n := 4) c x y
  rw [vec4_eta x, vec4_eta y]
  generalize x[0] = x0, x[1] = x1, x[2] = x2, x[3] = x3
  generalize y[0] = y0, y[1] = y1, y[2] = y2, y[3] = y3
  simp only [p256SelectznzRef, p256SelectznzRefWith, modSelect, selectV,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vtail_lit1, vtail_lit2, vtail_lit3,
    vtail_lit4, vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3,
    getElem_lit4_0, getElem_lit4_1, getElem_lit4_2, getElem_lit4_3]

/-! ## Bridges from fiat's masked move

The evaluator runs fiat's masked `p256CmovznzU64`. For Add and Sub the move's
condition is a borrow, at most 1 whatever the operands; for Select it comes
from the caller and must be 0 or 1 (for 2 the masked move mixes `x` and `y`). -/

/-- Everything in `p256Add` after the four additions, as a function of their
results `x1`, `x3`, `x5`, `x7` and the final carry `x8`. -/
def addTail (f : UInt64 → UInt64 → UInt64 → UInt64) (x1 x3 x5 x7 x8 : UInt64) :
    Vector UInt64 4 :=
  let (x9, x10) := sub64 x1 (0xffffffffffffffff : UInt64) (0x0 : UInt64)
  let (x11, x12) := sub64 x3 (0xffffffff : UInt64) x10
  let (x13, x14) := sub64 x5 (0x0 : UInt64) x12
  let (x15, x16) := sub64 x7 (0xffffffff00000001 : UInt64) x14
  let (_, x18) := sub64 x8 (0x0 : UInt64) x16
  #v[f x18 x9 x1, f x18 x11 x3, f x18 x13 x5, f x18 x15 x7]

theorem addTail_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (x1 x3 x5 x7 x8 : UInt64) : addTail f x1 x3 x5 x7 x8 = addTail g x1 x3 x5 x7 x8 := by
  unfold addTail
  dsimp only
  rcases sub64 x1 0xffffffffffffffff 0 with ⟨x9, x10⟩
  rcases sub64 x3 0xffffffff x10 with ⟨x11, x12⟩
  rcases sub64 x5 0 x12 with ⟨x13, x14⟩
  rcases sub64 x7 0xffffffff00000001 x14 with ⟨x15, x16⟩
  have hc := sub64_borrow_le (a := x8) (b := 0) (c := x16)
  revert hc
  rcases sub64 x8 0 x16 with ⟨d, c⟩
  intro hc
  show #v[f c x9 x1, f c x11 x3, f c x13 x5, f c x15 x7]
    = #v[g c x9 x1, g c x11 x3, g c x13 x5, g c x15 x7]
  rw [hfg c hc, hfg c hc, hfg c hc, hfg c hc]

theorem p256AddRefWith_eq_tail (f : UInt64 → UInt64 → UInt64 → UInt64) (a b : Vector UInt64 4) :
    p256AddRefWith f a b =
      (let s0 := add64 a[0] b[0] 0
       let s1 := add64 a[1] b[1] s0.2
       let s2 := add64 a[2] b[2] s1.2
       let s3 := add64 a[3] b[3] s2.2
       addTail f s0.1 s1.1 s2.1 s3.1 s3.2) := rfl

theorem p256AddRefWith_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (a b : Vector UInt64 4) : p256AddRefWith f a b = p256AddRefWith g a b := by
  rw [p256AddRefWith_eq_tail, p256AddRefWith_eq_tail]
  exact addTail_congr f g hfg _ _ _ _ _

/-- Add with fiat's masked move is `p256AddRef`, for all operands. -/
theorem add_refWith_cmov (a b : Vector UInt64 4) :
    p256AddRefWith p256CmovznzU64Ref a b = p256AddRef a b :=
  p256AddRefWith_congr _ _ (fun _ hc x y => p256CmovznzU64Ref_eq_cmov hc x y) a b

/-- Everything in `p256Sub` after the four subtractions, as a function of
their results `x1`, `x3`, `x5`, `x7` and the final borrow `x8`. -/
def subTail (f : UInt64 → UInt64 → UInt64 → UInt64) (x1 x3 x5 x7 x8 : UInt64) :
    Vector UInt64 4 :=
  let x9 := f x8 (0x0 : UInt64) (0xffffffffffffffff : UInt64)
  let (x10, x11) := add64 x1 x9 (0x0 : UInt64)
  let (x12, x13) := add64 x3 (x9 &&& (0xffffffff : UInt64)) x11
  let (x14, x15) := add64 x5 (0x0 : UInt64) x13
  let (x16, _) := add64 x7 (x9 &&& (0xffffffff00000001 : UInt64)) x15
  #v[x10, x12, x14, x16]

theorem subTail_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (c : UInt64) (hc : c.toNat ≤ 1) (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (x1 x3 x5 x7 : UInt64) : subTail f x1 x3 x5 x7 c = subTail g x1 x3 x5 x7 c := by
  unfold subTail
  rw [hfg c hc]

theorem p256SubRefWith_eq_tail (f : UInt64 → UInt64 → UInt64 → UInt64) (a b : Vector UInt64 4) :
    p256SubRefWith f a b =
      (let (x1, x2) := sub64 a[0] b[0] 0
       let (x3, x4) := sub64 a[1] b[1] x2
       let (x5, x6) := sub64 a[2] b[2] x4
       let (x7, x8) := sub64 a[3] b[3] x6
       subTail f x1 x3 x5 x7 x8) := rfl

theorem p256SubRefWith_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (a b : Vector UInt64 4) : p256SubRefWith f a b = p256SubRefWith g a b := by
  rw [p256SubRefWith_eq_tail, p256SubRefWith_eq_tail]
  rcases sub64 a[0] b[0] 0 with ⟨x1, x2⟩
  dsimp only
  rcases sub64 a[1] b[1] x2 with ⟨x3, x4⟩
  dsimp only
  rcases sub64 a[2] b[2] x4 with ⟨x5, x6⟩
  dsimp only
  have hc := sub64_borrow_le (a := a[3]) (b := b[3]) (c := x6)
  revert hc
  rcases sub64 a[3] b[3] x6 with ⟨x7, x8⟩
  dsimp only
  intro hc
  exact subTail_congr f g x8 hc hfg x1 x3 x5 x7

/-- Sub with fiat's masked move is `p256SubRef`, for all operands. -/
theorem sub_refWith_cmov (a b : Vector UInt64 4) :
    p256SubRefWith p256CmovznzU64Ref a b = p256SubRef a b :=
  p256SubRefWith_congr _ _ (fun _ hc x y => p256CmovznzU64Ref_eq_cmov hc x y) a b

/-- Square with fiat's masked move is `p256SquareRef`, for all operands. -/
theorem square_refWith_cmov (a : Vector UInt64 4) :
    p256SquareRefWith p256CmovznzU64Ref a = p256SquareRef a := by
  have h : ∀ f, p256SquareRefWith f a = p256MulRefWith f a a := fun _ => rfl
  rw [p256SquareRef, h, h]
  exact p256MulRefWith_cmov a a

/-- Select with fiat's masked move is `p256SelectznzRef` when the condition is
0 or 1. -/
theorem selectznz_refWith_cmov {c : UInt64} (hc : c.toNat ≤ 1) (x y : Vector UInt64 4) :
    p256SelectznzRefWith p256CmovznzU64Ref c x y = p256SelectznzRef c x y := by
  show #v[p256CmovznzU64Ref c x[0] y[0], p256CmovznzU64Ref c x[1] y[1],
          p256CmovznzU64Ref c x[2] y[2], p256CmovznzU64Ref c x[3] y[3]]
    = #v[cmov c x[0] y[0], cmov c x[1] y[1], cmov c x[2] y[2], cmov c x[3] y[3]]
  rw [p256CmovznzU64Ref_eq_cmov hc x[0] y[0], p256CmovznzU64Ref_eq_cmov hc x[1] y[1],
    p256CmovznzU64Ref_eq_cmov hc x[2] y[2], p256CmovznzU64Ref_eq_cmov hc x[3] y[3]]

end Go.Gate.P256Rows
