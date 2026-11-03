import GoFips140Lean.Phase1.P384Ref
import GoFips140Lean.Gate.P256Rows

/-! # fiat's P-384 rows are the generic Montgomery rows

`p384Mul` (crypto/internal/fips140/nistec/fiat/p384_fiat64.go at go1.24.7)
is generated as six unrolled Montgomery rows and a final subtraction, and
GoFips140Lean/Phase1/P384Ref.lean keeps that split: `p384MulRow0`,
`p384MulRow` (rows 1 to 5) and `p384MulTail`. This file proves each part
equal, limb for limb, to the generic definitions of
GoFips140Lean/Arith/Montgomery.lean at `n = 6`, `p = Curves.p384.p` and
`m' = Curves.p384.m' = 0x100000001`, and from that
`p384MulRef a b = montMul Curves.p384.p Curves.p384.m' a b` (`mul_eq`), for
every pair of limb vectors.

## What fiat leaves out

Less than for P-256. P-384's `m'` is not 1, so fiat computes
`m := lo(acc₀ * m')` as `montRow` does, and no limb of P-384's prime is zero,
so the product `m * p` is the full chain. The one elision is row 0's: it does
not add the row product into the accumulator, which is zero
(`add64_zero_left_noCarry`, and the top word `x68 + 0`).

The proofs follow GoFips140Lean/Gate/P256Rows.lean, whose literal lemmas
(`vhead_lit1` … `vcons_lit4`) they reuse, with the six- and seven-limb ones
added here.
-/

namespace Go.Gate.P384Rows

open Go.Arith Go.Phase1.P384Ref Go.Gate.P256Rows

/-! ## Limb vectors as literals -/

theorem vec6_eta (v : Vector UInt64 6) : v = #v[v[0], v[1], v[2], v[3], v[4], v[5]] := by
  ext i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

section lit
variable (a b c d e f g : UInt64)
theorem vhead_lit6 : vhead #v[a, b, c, d, e, f] = a := rfl
theorem vhead_lit7 : vhead #v[a, b, c, d, e, f, g] = a := rfl
theorem vtail_lit6 : vtail #v[a, b, c, d, e, f] = #v[b, c, d, e, f] := rfl
theorem vtail_lit7 : vtail #v[a, b, c, d, e, f, g] = #v[b, c, d, e, f, g] := rfl
theorem vcons_lit5 : vcons a #v[b, c, d, e, f] = #v[a, b, c, d, e, f] := rfl
theorem vcons_lit6 : vcons a #v[b, c, d, e, f, g] = #v[a, b, c, d, e, f, g] := rfl
theorem getElem_lit6_0 : #v[a, b, c, d, e, f][0] = a := rfl
theorem getElem_lit6_1 : #v[a, b, c, d, e, f][1] = b := rfl
theorem getElem_lit6_2 : #v[a, b, c, d, e, f][2] = c := rfl
theorem getElem_lit6_3 : #v[a, b, c, d, e, f][3] = d := rfl
theorem getElem_lit6_4 : #v[a, b, c, d, e, f][4] = e := rfl
theorem getElem_lit6_5 : #v[a, b, c, d, e, f][5] = f := rfl
end lit

theorem zeroV_six : zeroV 6 = #v[0, 0, 0, 0, 0, 0] := rfl

/-! ## Row 0 and the tail -/

/-- Row 0 of fiat's `p384Mul` is `montRow` from the zero accumulator. -/
theorem row0_eq (a b : Vector UInt64 6) :
    p384MulRow0 a b = montRow Curves.p384.p Curves.p384.m' ⟨zeroV 6, 0⟩ a[0] b := by
  rw [vec6_eta b, zeroV_six]
  generalize b[0] = b0, b[1] = b1, b[2] = b2, b[3] = b3, b[4] = b4, b[5] = b5
  simp only [montRow, rowAdd, mulRow, mulAcc, addChain, vsnoc, Curves.p384.limbs,
    Curves.p384.p, Curves.p384.m',
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vhead_lit5, vhead_lit6, vhead_lit7,
    vtail_lit2, vtail_lit3, vtail_lit4, vtail_lit5, vtail_lit6, vtail_lit7,
    vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3, vcons_lit4, vcons_lit5, vcons_lit6,
    add64_zero_left_noCarry, UInt64.add_zero]
  rfl

/-- fiat's final subtraction, with `cmov`, is the tail of `montMul`. -/
theorem tail_eq (r : Acc 6) :
    p384MulTail cmov r =
      (let t := subChain r.lo Curves.p384.p 0
       selectV (sub64 r.hi 0 t.2).2 t.1 r.lo) := by
  show _ = (let t := subChain (n := 6) r.lo Curves.p384.p 0
            selectV (n := 6) (sub64 r.hi 0 t.2).2 t.1 r.lo)
  obtain ⟨lo, hi⟩ := r
  rw [vec6_eta lo]
  generalize lo[0] = l0, lo[1] = l1, lo[2] = l2, lo[3] = l3, lo[4] = l4, lo[5] = l5
  simp only [subChain, selectV, Curves.p384.p,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vhead_lit5, vhead_lit6,
    vtail_lit1, vtail_lit2, vtail_lit3, vtail_lit4, vtail_lit5, vtail_lit6,
    vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3, vcons_lit4, vcons_lit5]
  simp only [p384MulTail, getElem_lit6_0, getElem_lit6_1, getElem_lit6_2, getElem_lit6_3,
    getElem_lit6_4, getElem_lit6_5]

/-! ## Rows 1 to 5 -/

/-- Rows 1 to 5 of fiat's `p384Mul` are `montRow`, for every accumulator. -/
theorem row_eq (acc : Acc 6) (ai : UInt64) (b : Vector UInt64 6) :
    p384MulRow acc ai b = montRow Curves.p384.p Curves.p384.m' acc ai b := by
  obtain ⟨lo, hi⟩ := acc
  rw [vec6_eta lo, vec6_eta b]
  generalize lo[0] = l0, lo[1] = l1, lo[2] = l2, lo[3] = l3, lo[4] = l4, lo[5] = l5
  generalize b[0] = b0, b[1] = b1, b[2] = b2, b[3] = b3, b[4] = b4, b[5] = b5
  simp only [montRow, rowAdd, mulRow, mulAcc, addChain, vsnoc, Curves.p384.limbs,
    Curves.p384.p, Curves.p384.m',
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vhead_lit5, vhead_lit6, vhead_lit7,
    vtail_lit2, vtail_lit3, vtail_lit4, vtail_lit5, vtail_lit6, vtail_lit7,
    vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3, vcons_lit4, vcons_lit5, vcons_lit6]
  rfl

/-! ## fiat's masked move -/

/-- fiat's P-384 masked move is the same function as its P-256 one. -/
theorem p384CmovznzU64Ref_eq_p256 :
    p384CmovznzU64Ref = Go.Phase1.P256Ref.p256CmovznzU64Ref := rfl

/-- fiat's masked conditional move is the generic `cmov` for a condition of 0
    or 1. -/
theorem p384CmovznzU64Ref_eq_cmov {c : UInt64} (hc : c.toNat ≤ 1) (x y : UInt64) :
    p384CmovznzU64Ref c x y = cmov c x y :=
  p256CmovznzU64Ref_eq_cmov hc x y

/-- The tail of `p384Mul` gives the same result with any two conditional
    moves that agree on a condition of 0 or 1: every move's condition is the
    borrow of the final `Sub64`. -/
theorem p384MulTail_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (r : Acc 6) : p384MulTail f r = p384MulTail g r := by
  unfold p384MulTail
  dsimp only
  rcases sub64 r.lo[0] 0xffffffff 0 with ⟨x454, x455⟩
  rcases sub64 r.lo[1] 0xffffffff00000000 x455 with ⟨x456, x457⟩
  rcases sub64 r.lo[2] 0xfffffffffffffffe x457 with ⟨x458, x459⟩
  rcases sub64 r.lo[3] 0xffffffffffffffff x459 with ⟨x460, x461⟩
  rcases sub64 r.lo[4] 0xffffffffffffffff x461 with ⟨x462, x463⟩
  rcases sub64 r.lo[5] 0xffffffffffffffff x463 with ⟨x464, x465⟩
  have hc := sub64_borrow_le (a := r.hi) (b := 0) (c := x465)
  revert hc
  rcases sub64 r.hi 0 x465 with ⟨d, c⟩
  intro hc
  show #v[f c x454 r.lo[0], f c x456 r.lo[1], f c x458 r.lo[2], f c x460 r.lo[3],
          f c x462 r.lo[4], f c x464 r.lo[5]]
    = #v[g c x454 r.lo[0], g c x456 r.lo[1], g c x458 r.lo[2], g c x460 r.lo[3],
          g c x462 r.lo[4], g c x464 r.lo[5]]
  rw [hfg c hc, hfg c hc, hfg c hc, hfg c hc, hfg c hc, hfg c hc]

/-- The whole reference, likewise. -/
theorem p384MulRefWith_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (a b : Vector UInt64 6) :
    p384MulRefWith f a b = p384MulRefWith g a b :=
  p384MulTail_congr f g hfg _

/-- The reference with fiat's masked move is `p384MulRef`. -/
theorem p384MulRefWith_cmov (a b : Vector UInt64 6) :
    p384MulRefWith p384CmovznzU64Ref a b = p384MulRef a b :=
  p384MulRefWith_congr _ _ (fun _ hc x y => p384CmovznzU64Ref_eq_cmov hc x y) a b

/-! ## The whole multiplication -/

/-- **fiat's `p384Mul` is the generic Montgomery multiplication** at P-384,
for all limb vectors: there is no `< p` hypothesis. -/
theorem mul_eq (a b : Vector UInt64 6) :
    p384MulRef a b = montMul Curves.p384.p Curves.p384.m' a b := by
  have h0 : ∀ a b, p384MulRow0 a b =
      montRow (n := 6) Curves.p384.p Curves.p384.m' ⟨zeroV 6, 0⟩ a[0] b := row0_eq
  have h1 : ∀ acc ai b, p384MulRow acc ai b =
      montRow (n := 6) Curves.p384.p Curves.p384.m' acc ai b := row_eq
  have h2 : ∀ r, p384MulTail cmov r = (let t := subChain (n := 6) r.lo Curves.p384.p 0
      selectV (n := 6) (sub64 r.hi 0 t.2).2 t.1 r.lo) := tail_eq
  show _ = montMul (n := 6) Curves.p384.p Curves.p384.m' a b
  rw [vec6_eta a]
  generalize a[0] = a0, a[1] = a1, a[2] = a2, a[3] = a3, a[4] = a4, a[5] = a5
  simp only [p384MulRef, p384MulRefWith, h0, h1, h2,
    getElem_lit6_0, getElem_lit6_1, getElem_lit6_2, getElem_lit6_3, getElem_lit6_4,
    getElem_lit6_5]
  simp only [montMul, montLoop, vhead_lit6, vtail_lit6, vhead_lit5, vtail_lit5,
    vhead_lit4, vtail_lit4, vhead_lit3, vtail_lit3, vhead_lit2, vtail_lit2, vhead_lit1]

/-! ## Square, Add, Sub and Select -/

/-- fiat's `p384Square` is `p384Mul` with both arguments the same. -/
theorem square_eq_mul (a : Vector UInt64 6) : p384SquareRef a = p384MulRef a a := rfl

/-- fiat's `p384Square` is the generic Montgomery squaring. -/
theorem square_eq (a : Vector UInt64 6) :
    p384SquareRef a = montSquare Curves.p384.p Curves.p384.m' a := by
  rw [square_eq_mul, mul_eq]
  rfl

/-- fiat's `p384Add` is the generic modular addition, for all limb vectors. -/
theorem add_eq (a b : Vector UInt64 6) : p384AddRef a b = modAdd Curves.p384.p a b := by
  show _ = modAdd (n := 6) Curves.p384.p a b
  rw [vec6_eta a, vec6_eta b]
  generalize a[0] = a0, a[1] = a1, a[2] = a2, a[3] = a3, a[4] = a4, a[5] = a5
  generalize b[0] = b0, b[1] = b1, b[2] = b2, b[3] = b3, b[4] = b4, b[5] = b5
  simp only [p384AddRef, p384AddRefWith, modAdd, addChain, subChain, selectV, Curves.p384.p,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vhead_lit5, vhead_lit6,
    vtail_lit1, vtail_lit2, vtail_lit3, vtail_lit4, vtail_lit5, vtail_lit6,
    vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3, vcons_lit4, vcons_lit5,
    getElem_lit6_0, getElem_lit6_1, getElem_lit6_2, getElem_lit6_3, getElem_lit6_4,
    getElem_lit6_5]

/-- The part of `p384Sub` after the borrow chain: the masked addition of
`p`, with the mask `m` and the differences as variables. fiat writes the mask
on the left of `&&&` and leaves out the mask with an all-ones limb; `maskV`
writes the limb on the left. -/
theorem sub_core (x1 x3 x5 x7 x9 x11 m : UInt64) :
    #v[(add64 x1 (m &&& 0xffffffff) 0).1,
       (add64 x3 (m &&& 0xffffffff00000000) (add64 x1 (m &&& 0xffffffff) 0).2).1,
       (add64 x5 (m &&& 0xfffffffffffffffe)
         (add64 x3 (m &&& 0xffffffff00000000) (add64 x1 (m &&& 0xffffffff) 0).2).2).1,
       (add64 x7 m (add64 x5 (m &&& 0xfffffffffffffffe)
         (add64 x3 (m &&& 0xffffffff00000000) (add64 x1 (m &&& 0xffffffff) 0).2).2).2).1,
       (add64 x9 m (add64 x7 m (add64 x5 (m &&& 0xfffffffffffffffe)
         (add64 x3 (m &&& 0xffffffff00000000) (add64 x1 (m &&& 0xffffffff) 0).2).2).2).2).1,
       (add64 x11 m (add64 x9 m (add64 x7 m (add64 x5 (m &&& 0xfffffffffffffffe)
         (add64 x3 (m &&& 0xffffffff00000000)
           (add64 x1 (m &&& 0xffffffff) 0).2).2).2).2).2).1]
      = (addChain (n := 6) #v[x1, x3, x5, x7, x9, x11] (maskV m Curves.p384.p) 0).1 := by
  rw [UInt64.and_comm m 0xffffffff, UInt64.and_comm m 0xffffffff00000000,
    UInt64.and_comm m 0xfffffffffffffffe]
  simp only [addChain, maskV, Curves.p384.p,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vhead_lit5, vhead_lit6,
    vtail_lit1, vtail_lit2, vtail_lit3, vtail_lit4, vtail_lit5, vtail_lit6,
    vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3, vcons_lit4, vcons_lit5, allOnes_and]

/-- fiat's `p384Sub` is the generic modular subtraction, for all limb vectors. -/
theorem sub_eq (a b : Vector UInt64 6) : p384SubRef a b = modSub Curves.p384.p a b := by
  show _ = modSub (n := 6) Curves.p384.p a b
  rw [vec6_eta a, vec6_eta b]
  generalize a[0] = a0, a[1] = a1, a[2] = a2, a[3] = a3, a[4] = a4, a[5] = a5
  generalize b[0] = b0, b[1] = b1, b[2] = b2, b[3] = b3, b[4] = b4, b[5] = b5
  simp only [p384SubRef, p384SubRefWith, modSub, subChain,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vhead_lit5, vhead_lit6,
    vtail_lit2, vtail_lit3, vtail_lit4, vtail_lit5, vtail_lit6,
    vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3, vcons_lit4, vcons_lit5,
    getElem_lit6_0, getElem_lit6_1, getElem_lit6_2, getElem_lit6_3, getElem_lit6_4,
    getElem_lit6_5]
  exact sub_core _ _ _ _ _ _ _

/-- fiat's `p384Selectznz` with the generic `cmov` is the generic select, for
every condition. -/
theorem selectznz_eq (c : UInt64) (x y : Vector UInt64 6) :
    p384SelectznzRef c x y = modSelect c x y := by
  show _ = modSelect (n := 6) c x y
  rw [vec6_eta x, vec6_eta y]
  generalize x[0] = x0, x[1] = x1, x[2] = x2, x[3] = x3, x[4] = x4, x[5] = x5
  generalize y[0] = y0, y[1] = y1, y[2] = y2, y[3] = y3, y[4] = y4, y[5] = y5
  simp only [p384SelectznzRef, p384SelectznzRefWith, modSelect, selectV,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vhead_lit5, vhead_lit6,
    vtail_lit1, vtail_lit2, vtail_lit3, vtail_lit4, vtail_lit5, vtail_lit6,
    vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3, vcons_lit4, vcons_lit5,
    getElem_lit6_0, getElem_lit6_1, getElem_lit6_2, getElem_lit6_3, getElem_lit6_4,
    getElem_lit6_5]

/-! ## Bridges from fiat's masked move -/

/-- Everything in `p384Add` after the six additions, as a function of their
results and the final carry `x12`. -/
def addTail (f : UInt64 → UInt64 → UInt64 → UInt64) (x1 x3 x5 x7 x9 x11 x12 : UInt64) :
    Vector UInt64 6 :=
  let (x13, x14) := sub64 x1 (0xffffffff : UInt64) (0x0 : UInt64)
  let (x15, x16) := sub64 x3 (0xffffffff00000000 : UInt64) x14
  let (x17, x18) := sub64 x5 (0xfffffffffffffffe : UInt64) x16
  let (x19, x20) := sub64 x7 (0xffffffffffffffff : UInt64) x18
  let (x21, x22) := sub64 x9 (0xffffffffffffffff : UInt64) x20
  let (x23, x24) := sub64 x11 (0xffffffffffffffff : UInt64) x22
  let (_, x26) := sub64 x12 (0x0 : UInt64) x24
  #v[f x26 x13 x1, f x26 x15 x3, f x26 x17 x5, f x26 x19 x7, f x26 x21 x9, f x26 x23 x11]

theorem addTail_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (x1 x3 x5 x7 x9 x11 x12 : UInt64) :
    addTail f x1 x3 x5 x7 x9 x11 x12 = addTail g x1 x3 x5 x7 x9 x11 x12 := by
  unfold addTail
  dsimp only
  rcases sub64 x1 0xffffffff 0 with ⟨x13, x14⟩
  rcases sub64 x3 0xffffffff00000000 x14 with ⟨x15, x16⟩
  rcases sub64 x5 0xfffffffffffffffe x16 with ⟨x17, x18⟩
  rcases sub64 x7 0xffffffffffffffff x18 with ⟨x19, x20⟩
  rcases sub64 x9 0xffffffffffffffff x20 with ⟨x21, x22⟩
  rcases sub64 x11 0xffffffffffffffff x22 with ⟨x23, x24⟩
  have hc := sub64_borrow_le (a := x12) (b := 0) (c := x24)
  revert hc
  rcases sub64 x12 0 x24 with ⟨d, c⟩
  intro hc
  show #v[f c x13 x1, f c x15 x3, f c x17 x5, f c x19 x7, f c x21 x9, f c x23 x11]
    = #v[g c x13 x1, g c x15 x3, g c x17 x5, g c x19 x7, g c x21 x9, g c x23 x11]
  rw [hfg c hc, hfg c hc, hfg c hc, hfg c hc, hfg c hc, hfg c hc]

theorem p384AddRefWith_eq_tail (f : UInt64 → UInt64 → UInt64 → UInt64)
    (a b : Vector UInt64 6) :
    p384AddRefWith f a b =
      (let s0 := add64 a[0] b[0] 0
       let s1 := add64 a[1] b[1] s0.2
       let s2 := add64 a[2] b[2] s1.2
       let s3 := add64 a[3] b[3] s2.2
       let s4 := add64 a[4] b[4] s3.2
       let s5 := add64 a[5] b[5] s4.2
       addTail f s0.1 s1.1 s2.1 s3.1 s4.1 s5.1 s5.2) := rfl

theorem p384AddRefWith_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (a b : Vector UInt64 6) : p384AddRefWith f a b = p384AddRefWith g a b := by
  rw [p384AddRefWith_eq_tail, p384AddRefWith_eq_tail]
  exact addTail_congr f g hfg _ _ _ _ _ _ _

/-- Add with fiat's masked move is `p384AddRef`, for all operands. -/
theorem add_refWith_cmov (a b : Vector UInt64 6) :
    p384AddRefWith p384CmovznzU64Ref a b = p384AddRef a b :=
  p384AddRefWith_congr _ _ (fun _ hc x y => p384CmovznzU64Ref_eq_cmov hc x y) a b

/-- Everything in `p384Sub` after the six subtractions, as a function of
their results and the final borrow `x12`. -/
def subTail (f : UInt64 → UInt64 → UInt64 → UInt64) (x1 x3 x5 x7 x9 x11 x12 : UInt64) :
    Vector UInt64 6 :=
  let x13 := f x12 (0x0 : UInt64) (0xffffffffffffffff : UInt64)
  let (x14, x15) := add64 x1 (x13 &&& (0xffffffff : UInt64)) (0x0 : UInt64)
  let (x16, x17) := add64 x3 (x13 &&& (0xffffffff00000000 : UInt64)) x15
  let (x18, x19) := add64 x5 (x13 &&& (0xfffffffffffffffe : UInt64)) x17
  let (x20, x21) := add64 x7 x13 x19
  let (x22, x23) := add64 x9 x13 x21
  let (x24, _) := add64 x11 x13 x23
  #v[x14, x16, x18, x20, x22, x24]

theorem subTail_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (c : UInt64) (hc : c.toNat ≤ 1) (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (x1 x3 x5 x7 x9 x11 : UInt64) :
    subTail f x1 x3 x5 x7 x9 x11 c = subTail g x1 x3 x5 x7 x9 x11 c := by
  unfold subTail
  rw [hfg c hc]

theorem p384SubRefWith_eq_tail (f : UInt64 → UInt64 → UInt64 → UInt64)
    (a b : Vector UInt64 6) :
    p384SubRefWith f a b =
      (let (x1, x2) := sub64 a[0] b[0] 0
       let (x3, x4) := sub64 a[1] b[1] x2
       let (x5, x6) := sub64 a[2] b[2] x4
       let (x7, x8) := sub64 a[3] b[3] x6
       let (x9, x10) := sub64 a[4] b[4] x8
       let (x11, x12) := sub64 a[5] b[5] x10
       subTail f x1 x3 x5 x7 x9 x11 x12) := rfl

theorem p384SubRefWith_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (a b : Vector UInt64 6) : p384SubRefWith f a b = p384SubRefWith g a b := by
  rw [p384SubRefWith_eq_tail, p384SubRefWith_eq_tail]
  rcases sub64 a[0] b[0] 0 with ⟨x1, x2⟩
  dsimp only
  rcases sub64 a[1] b[1] x2 with ⟨x3, x4⟩
  dsimp only
  rcases sub64 a[2] b[2] x4 with ⟨x5, x6⟩
  dsimp only
  rcases sub64 a[3] b[3] x6 with ⟨x7, x8⟩
  dsimp only
  rcases sub64 a[4] b[4] x8 with ⟨x9, x10⟩
  dsimp only
  have hc := sub64_borrow_le (a := a[5]) (b := b[5]) (c := x10)
  revert hc
  rcases sub64 a[5] b[5] x10 with ⟨x11, x12⟩
  dsimp only
  intro hc
  exact subTail_congr f g x12 hc hfg x1 x3 x5 x7 x9 x11

/-- Sub with fiat's masked move is `p384SubRef`, for all operands. -/
theorem sub_refWith_cmov (a b : Vector UInt64 6) :
    p384SubRefWith p384CmovznzU64Ref a b = p384SubRef a b :=
  p384SubRefWith_congr _ _ (fun _ hc x y => p384CmovznzU64Ref_eq_cmov hc x y) a b

/-- Square with fiat's masked move is `p384SquareRef`, for all operands. -/
theorem square_refWith_cmov (a : Vector UInt64 6) :
    p384SquareRefWith p384CmovznzU64Ref a = p384SquareRef a := by
  have h : ∀ f, p384SquareRefWith f a = p384MulRefWith f a a := fun _ => rfl
  rw [p384SquareRef, h, h]
  exact p384MulRefWith_cmov a a

/-- Select with fiat's masked move is `p384SelectznzRef` when the condition is
0 or 1. -/
theorem selectznz_refWith_cmov {c : UInt64} (hc : c.toNat ≤ 1) (x y : Vector UInt64 6) :
    p384SelectznzRefWith p384CmovznzU64Ref c x y = p384SelectznzRef c x y := by
  show #v[p384CmovznzU64Ref c x[0] y[0], p384CmovznzU64Ref c x[1] y[1],
          p384CmovznzU64Ref c x[2] y[2], p384CmovznzU64Ref c x[3] y[3],
          p384CmovznzU64Ref c x[4] y[4], p384CmovznzU64Ref c x[5] y[5]]
    = #v[cmov c x[0] y[0], cmov c x[1] y[1], cmov c x[2] y[2], cmov c x[3] y[3],
          cmov c x[4] y[4], cmov c x[5] y[5]]
  rw [p384CmovznzU64Ref_eq_cmov hc x[0] y[0], p384CmovznzU64Ref_eq_cmov hc x[1] y[1],
    p384CmovznzU64Ref_eq_cmov hc x[2] y[2], p384CmovznzU64Ref_eq_cmov hc x[3] y[3],
    p384CmovznzU64Ref_eq_cmov hc x[4] y[4], p384CmovznzU64Ref_eq_cmov hc x[5] y[5]]

end Go.Gate.P384Rows
