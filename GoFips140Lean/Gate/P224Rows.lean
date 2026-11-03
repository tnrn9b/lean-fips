import GoFips140Lean.Phase1.P224Ref
import GoFips140Lean.Gate.P256Rows

/-! # fiat's P-224 rows are the generic Montgomery rows

`p224Mul` (crypto/internal/fips140/nistec/fiat/p224_fiat64.go at go1.24.7)
is generated as four unrolled Montgomery rows and a final subtraction, and
GoFips140Lean/Phase1/P224Ref.lean keeps that split: `p224MulRow0`,
`p224MulRow` (rows 1 to 3) and `p224MulTail`. This file proves each part
equal, limb for limb, to the generic definitions of
GoFips140Lean/Arith/Montgomery.lean at `n = 4`, `p = Curves.p224.p` and
`m' = Curves.p224.m' = 0xffffffffffffffff`, and from that
`p224MulRef a b = montMul Curves.p224.p Curves.p224.m' a b` (`mul_eq`), for
every pair of limb vectors.

## What fiat leaves out

* The lowest limb of P-224's prime is 1, so fiat writes no product `m * 1`:
  the low word of `m * p` is `m` itself and the high word 0 (`mul64_one`).
  The first step of the `m * p` carry chain then adds that 0 with carry 0,
  and fiat uses the low word of `m * p₁` directly
  (`add64_zero_left_noCarry`).
* Row 0 does not add the row product into the accumulator, which is zero
  (`add64_zero_left_noCarry`, and the top word `x42` with `+ 0` left out).

The proofs follow GoFips140Lean/Gate/P256Rows.lean, whose four-limb literal
lemmas (`vec4_eta`, `vhead_lit1` … `getElem_lit4_3`) they reuse.
-/

namespace Go.Gate.P224Rows

open Go.Arith Go.Phase1.P224Ref Go.Gate.P256Rows

/- `vec4_eta` is P-256's; it is exported here so that the P-224 files need
   not open P256Rows, whose theorem names this file repeats. -/
export Go.Gate.P256Rows (vec4_eta)

/-! ## Row 0 and the tail -/

/-- Row 0 of fiat's `p224Mul` is `montRow` from the zero accumulator. -/
theorem row0_eq (a b : Vector UInt64 4) :
    p224MulRow0 a b = montRow Curves.p224.p Curves.p224.m' ⟨zeroV 4, 0⟩ a[0] b := by
  rw [vec4_eta b, zeroV_four]
  generalize b[0] = b0, b[1] = b1, b[2] = b2, b[3] = b3
  simp only [montRow, rowAdd, mulRow, mulAcc, addChain, vsnoc, Curves.p224.limbs,
    Curves.p224.p, Curves.p224.m',
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vhead_lit5,
    vtail_lit2, vtail_lit3, vtail_lit4, vtail_lit5,
    vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3, vcons_lit4,
    mul64_one, add64_zero_left_noCarry, UInt64.add_zero]
  rfl

/-- fiat's final subtraction, with `cmov`, is the tail of `montMul`. -/
theorem tail_eq (r : Acc 4) :
    p224MulTail cmov r =
      (let t := subChain r.lo Curves.p224.p 0
       selectV (sub64 r.hi 0 t.2).2 t.1 r.lo) := by
  show _ = (let t := subChain (n := 4) r.lo Curves.p224.p 0
            selectV (n := 4) (sub64 r.hi 0 t.2).2 t.1 r.lo)
  obtain ⟨lo, hi⟩ := r
  rw [vec4_eta lo]
  generalize lo[0] = l0, lo[1] = l1, lo[2] = l2, lo[3] = l3
  simp only [subChain, selectV, Curves.p224.p,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4,
    vtail_lit1, vtail_lit2, vtail_lit3, vtail_lit4,
    vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3]
  simp only [p224MulTail, getElem_lit4_0, getElem_lit4_1, getElem_lit4_2, getElem_lit4_3]

/-! ## Rows 1 to 3 -/

/-- Rows 1 to 3 of fiat's `p224Mul` are `montRow`, for every accumulator. -/
theorem row_eq (acc : Acc 4) (ai : UInt64) (b : Vector UInt64 4) :
    p224MulRow acc ai b = montRow Curves.p224.p Curves.p224.m' acc ai b := by
  obtain ⟨lo, hi⟩ := acc
  rw [vec4_eta lo, vec4_eta b]
  generalize lo[0] = l0, lo[1] = l1, lo[2] = l2, lo[3] = l3
  generalize b[0] = b0, b[1] = b1, b[2] = b2, b[3] = b3
  simp only [montRow, rowAdd, mulRow, mulAcc, addChain, vsnoc, Curves.p224.limbs,
    Curves.p224.p, Curves.p224.m',
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vhead_lit5,
    vtail_lit2, vtail_lit3, vtail_lit4, vtail_lit5,
    vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3, vcons_lit4,
    mul64_one, add64_zero_left_noCarry]
  rfl

/-! ## fiat's masked move -/

/-- fiat's masked conditional move is the generic `cmov` for a condition of 0
    or 1. The P-224 move is the same function as the P-256 one, so the P-256
    lemma applies by definitional equality. -/
theorem p224CmovznzU64Ref_eq_cmov {c : UInt64} (hc : c.toNat ≤ 1) (x y : UInt64) :
    p224CmovznzU64Ref c x y = cmov c x y :=
  p256CmovznzU64Ref_eq_cmov hc x y

/-- The tail of `p224Mul` gives the same result with any two conditional
    moves that agree on a condition of 0 or 1: every move's condition is the
    borrow of the final `Sub64`. -/
theorem p224MulTail_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (r : Acc 4) : p224MulTail f r = p224MulTail g r := by
  unfold p224MulTail
  dsimp only
  rcases sub64 r.lo[0] 1 0 with ⟨x190, x191⟩
  rcases sub64 r.lo[1] 0xffffffff00000000 x191 with ⟨x192, x193⟩
  rcases sub64 r.lo[2] 0xffffffffffffffff x193 with ⟨x194, x195⟩
  rcases sub64 r.lo[3] 0xffffffff x195 with ⟨x196, x197⟩
  have hc := sub64_borrow_le (a := r.hi) (b := 0) (c := x197)
  revert hc
  rcases sub64 r.hi 0 x197 with ⟨d, c⟩
  intro hc
  show #v[f c x190 r.lo[0], f c x192 r.lo[1], f c x194 r.lo[2], f c x196 r.lo[3]]
    = #v[g c x190 r.lo[0], g c x192 r.lo[1], g c x194 r.lo[2], g c x196 r.lo[3]]
  rw [hfg c hc, hfg c hc, hfg c hc, hfg c hc]

/-- The whole reference, likewise. -/
theorem p224MulRefWith_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (a b : Vector UInt64 4) :
    p224MulRefWith f a b = p224MulRefWith g a b :=
  p224MulTail_congr f g hfg _

/-- The reference with fiat's masked move is `p224MulRef`. -/
theorem p224MulRefWith_cmov (a b : Vector UInt64 4) :
    p224MulRefWith p224CmovznzU64Ref a b = p224MulRef a b :=
  p224MulRefWith_congr _ _ (fun _ hc x y => p224CmovznzU64Ref_eq_cmov hc x y) a b

/-! ## The whole multiplication -/

/-- **fiat's `p224Mul` is the generic Montgomery multiplication** at P-224,
for all limb vectors: there is no `< p` hypothesis. -/
theorem mul_eq (a b : Vector UInt64 4) :
    p224MulRef a b = montMul Curves.p224.p Curves.p224.m' a b := by
  have h0 : ∀ a b, p224MulRow0 a b =
      montRow (n := 4) Curves.p224.p Curves.p224.m' ⟨zeroV 4, 0⟩ a[0] b := row0_eq
  have h1 : ∀ acc ai b, p224MulRow acc ai b =
      montRow (n := 4) Curves.p224.p Curves.p224.m' acc ai b := row_eq
  have h2 : ∀ r, p224MulTail cmov r = (let t := subChain (n := 4) r.lo Curves.p224.p 0
      selectV (n := 4) (sub64 r.hi 0 t.2).2 t.1 r.lo) := tail_eq
  show _ = montMul (n := 4) Curves.p224.p Curves.p224.m' a b
  rw [vec4_eta a]
  generalize a[0] = a0, a[1] = a1, a[2] = a2, a[3] = a3
  simp only [p224MulRef, p224MulRefWith, h0, h1, h2,
    getElem_lit4_0, getElem_lit4_1, getElem_lit4_2, getElem_lit4_3]
  simp only [montMul, montLoop, vhead_lit4, vtail_lit4, vhead_lit3, vtail_lit3,
    vhead_lit2, vtail_lit2, vhead_lit1]

/-! ## Square, Add, Sub and Select -/

/-- fiat's `p224Square` is `p224Mul` with both arguments the same. -/
theorem square_eq_mul (a : Vector UInt64 4) : p224SquareRef a = p224MulRef a a := rfl

/-- fiat's `p224Square` is the generic Montgomery squaring. -/
theorem square_eq (a : Vector UInt64 4) :
    p224SquareRef a = montSquare Curves.p224.p Curves.p224.m' a := by
  rw [square_eq_mul, mul_eq]
  rfl

/-- fiat's `p224Add` is the generic modular addition, for all limb vectors. -/
theorem add_eq (a b : Vector UInt64 4) : p224AddRef a b = modAdd Curves.p224.p a b := by
  show _ = modAdd (n := 4) Curves.p224.p a b
  rw [vec4_eta a, vec4_eta b]
  generalize a[0] = a0, a[1] = a1, a[2] = a2, a[3] = a3
  generalize b[0] = b0, b[1] = b1, b[2] = b2, b[3] = b3
  simp only [p224AddRef, p224AddRefWith, modAdd, addChain, subChain, selectV, Curves.p224.p,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vtail_lit1, vtail_lit2, vtail_lit3,
    vtail_lit4, vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3,
    getElem_lit4_0, getElem_lit4_1, getElem_lit4_2, getElem_lit4_3]

/-- The part of `p224Sub` after the borrow chain: the masked addition of
`p`, with the mask `m` and the differences as variables. fiat writes the mask
on the left of `&&&` and leaves out the mask with the all-ones limb;
`maskV` writes the limb on the left. -/
theorem sub_core (x1 x3 x5 x7 m : UInt64) :
    #v[(add64 x1 (m &&& 0x1) 0).1,
       (add64 x3 (m &&& 0xffffffff00000000) (add64 x1 (m &&& 0x1) 0).2).1,
       (add64 x5 m (add64 x3 (m &&& 0xffffffff00000000) (add64 x1 (m &&& 0x1) 0).2).2).1,
       (add64 x7 (m &&& 0xffffffff)
         (add64 x5 m (add64 x3 (m &&& 0xffffffff00000000) (add64 x1 (m &&& 0x1) 0).2).2).2).1]
      = (addChain (n := 4) #v[x1, x3, x5, x7] (maskV m Curves.p224.p) 0).1 := by
  rw [UInt64.and_comm m 0x1, UInt64.and_comm m 0xffffffff00000000,
    UInt64.and_comm m 0xffffffff]
  simp only [addChain, maskV, Curves.p224.p,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vtail_lit1, vtail_lit2, vtail_lit3,
    vtail_lit4, vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3, allOnes_and]

/-- fiat's `p224Sub` is the generic modular subtraction, for all limb vectors. -/
theorem sub_eq (a b : Vector UInt64 4) : p224SubRef a b = modSub Curves.p224.p a b := by
  show _ = modSub (n := 4) Curves.p224.p a b
  rw [vec4_eta a, vec4_eta b]
  generalize a[0] = a0, a[1] = a1, a[2] = a2, a[3] = a3
  generalize b[0] = b0, b[1] = b1, b[2] = b2, b[3] = b3
  simp only [p224SubRef, p224SubRefWith, modSub, subChain,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vtail_lit2, vtail_lit3,
    vtail_lit4, vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3,
    getElem_lit4_0, getElem_lit4_1, getElem_lit4_2, getElem_lit4_3]
  exact sub_core _ _ _ _ _

/-- fiat's `p224Selectznz` with the generic `cmov` is the generic select, for
every condition. -/
theorem selectznz_eq (c : UInt64) (x y : Vector UInt64 4) :
    p224SelectznzRef c x y = modSelect c x y := by
  show _ = modSelect (n := 4) c x y
  rw [vec4_eta x, vec4_eta y]
  generalize x[0] = x0, x[1] = x1, x[2] = x2, x[3] = x3
  generalize y[0] = y0, y[1] = y1, y[2] = y2, y[3] = y3
  simp only [p224SelectznzRef, p224SelectznzRefWith, modSelect, selectV,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vtail_lit1, vtail_lit2, vtail_lit3,
    vtail_lit4, vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3,
    getElem_lit4_0, getElem_lit4_1, getElem_lit4_2, getElem_lit4_3]

/-! ## Bridges from fiat's masked move -/

/-- Everything in `p224Add` after the four additions, as a function of their
results `x1`, `x3`, `x5`, `x7` and the final carry `x8`. -/
def addTail (f : UInt64 → UInt64 → UInt64 → UInt64) (x1 x3 x5 x7 x8 : UInt64) :
    Vector UInt64 4 :=
  let (x9, x10) := sub64 x1 (0x1 : UInt64) (0x0 : UInt64)
  let (x11, x12) := sub64 x3 (0xffffffff00000000 : UInt64) x10
  let (x13, x14) := sub64 x5 (0xffffffffffffffff : UInt64) x12
  let (x15, x16) := sub64 x7 (0xffffffff : UInt64) x14
  let (_, x18) := sub64 x8 (0x0 : UInt64) x16
  #v[f x18 x9 x1, f x18 x11 x3, f x18 x13 x5, f x18 x15 x7]

theorem addTail_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (x1 x3 x5 x7 x8 : UInt64) : addTail f x1 x3 x5 x7 x8 = addTail g x1 x3 x5 x7 x8 := by
  unfold addTail
  dsimp only
  rcases sub64 x1 1 0 with ⟨x9, x10⟩
  rcases sub64 x3 0xffffffff00000000 x10 with ⟨x11, x12⟩
  rcases sub64 x5 0xffffffffffffffff x12 with ⟨x13, x14⟩
  rcases sub64 x7 0xffffffff x14 with ⟨x15, x16⟩
  have hc := sub64_borrow_le (a := x8) (b := 0) (c := x16)
  revert hc
  rcases sub64 x8 0 x16 with ⟨d, c⟩
  intro hc
  show #v[f c x9 x1, f c x11 x3, f c x13 x5, f c x15 x7]
    = #v[g c x9 x1, g c x11 x3, g c x13 x5, g c x15 x7]
  rw [hfg c hc, hfg c hc, hfg c hc, hfg c hc]

theorem p224AddRefWith_eq_tail (f : UInt64 → UInt64 → UInt64 → UInt64) (a b : Vector UInt64 4) :
    p224AddRefWith f a b =
      (let s0 := add64 a[0] b[0] 0
       let s1 := add64 a[1] b[1] s0.2
       let s2 := add64 a[2] b[2] s1.2
       let s3 := add64 a[3] b[3] s2.2
       addTail f s0.1 s1.1 s2.1 s3.1 s3.2) := rfl

theorem p224AddRefWith_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (a b : Vector UInt64 4) : p224AddRefWith f a b = p224AddRefWith g a b := by
  rw [p224AddRefWith_eq_tail, p224AddRefWith_eq_tail]
  exact addTail_congr f g hfg _ _ _ _ _

/-- Add with fiat's masked move is `p224AddRef`, for all operands. -/
theorem add_refWith_cmov (a b : Vector UInt64 4) :
    p224AddRefWith p224CmovznzU64Ref a b = p224AddRef a b :=
  p224AddRefWith_congr _ _ (fun _ hc x y => p224CmovznzU64Ref_eq_cmov hc x y) a b

/-- Everything in `p224Sub` after the four subtractions, as a function of
their results `x1`, `x3`, `x5`, `x7` and the final borrow `x8`. -/
def subTail (f : UInt64 → UInt64 → UInt64 → UInt64) (x1 x3 x5 x7 x8 : UInt64) :
    Vector UInt64 4 :=
  let x9 := f x8 (0x0 : UInt64) (0xffffffffffffffff : UInt64)
  let (x10, x11) := add64 x1 (x9 &&& (0x1 : UInt64)) (0x0 : UInt64)
  let (x12, x13) := add64 x3 (x9 &&& (0xffffffff00000000 : UInt64)) x11
  let (x14, x15) := add64 x5 x9 x13
  let (x16, _) := add64 x7 (x9 &&& (0xffffffff : UInt64)) x15
  #v[x10, x12, x14, x16]

theorem subTail_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (c : UInt64) (hc : c.toNat ≤ 1) (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (x1 x3 x5 x7 : UInt64) : subTail f x1 x3 x5 x7 c = subTail g x1 x3 x5 x7 c := by
  unfold subTail
  rw [hfg c hc]

theorem p224SubRefWith_eq_tail (f : UInt64 → UInt64 → UInt64 → UInt64) (a b : Vector UInt64 4) :
    p224SubRefWith f a b =
      (let (x1, x2) := sub64 a[0] b[0] 0
       let (x3, x4) := sub64 a[1] b[1] x2
       let (x5, x6) := sub64 a[2] b[2] x4
       let (x7, x8) := sub64 a[3] b[3] x6
       subTail f x1 x3 x5 x7 x8) := rfl

theorem p224SubRefWith_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (a b : Vector UInt64 4) : p224SubRefWith f a b = p224SubRefWith g a b := by
  rw [p224SubRefWith_eq_tail, p224SubRefWith_eq_tail]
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

/-- Sub with fiat's masked move is `p224SubRef`, for all operands. -/
theorem sub_refWith_cmov (a b : Vector UInt64 4) :
    p224SubRefWith p224CmovznzU64Ref a b = p224SubRef a b :=
  p224SubRefWith_congr _ _ (fun _ hc x y => p224CmovznzU64Ref_eq_cmov hc x y) a b

/-- Square with fiat's masked move is `p224SquareRef`, for all operands. -/
theorem square_refWith_cmov (a : Vector UInt64 4) :
    p224SquareRefWith p224CmovznzU64Ref a = p224SquareRef a := by
  have h : ∀ f, p224SquareRefWith f a = p224MulRefWith f a a := fun _ => rfl
  rw [p224SquareRef, h, h]
  exact p224MulRefWith_cmov a a

/-- Select with fiat's masked move is `p224SelectznzRef` when the condition is
0 or 1. -/
theorem selectznz_refWith_cmov {c : UInt64} (hc : c.toNat ≤ 1) (x y : Vector UInt64 4) :
    p224SelectznzRefWith p224CmovznzU64Ref c x y = p224SelectznzRef c x y := by
  show #v[p224CmovznzU64Ref c x[0] y[0], p224CmovznzU64Ref c x[1] y[1],
          p224CmovznzU64Ref c x[2] y[2], p224CmovznzU64Ref c x[3] y[3]]
    = #v[cmov c x[0] y[0], cmov c x[1] y[1], cmov c x[2] y[2], cmov c x[3] y[3]]
  rw [p224CmovznzU64Ref_eq_cmov hc x[0] y[0], p224CmovznzU64Ref_eq_cmov hc x[1] y[1],
    p224CmovznzU64Ref_eq_cmov hc x[2] y[2], p224CmovznzU64Ref_eq_cmov hc x[3] y[3]]

end Go.Gate.P224Rows
