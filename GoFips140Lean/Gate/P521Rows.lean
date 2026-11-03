import GoFips140Lean.Phase1.P521Ref
import GoFips140Lean.Gate.P384Rows

/-! # fiat's P-521 rows are the generic Montgomery rows

`p521Mul` (crypto/internal/fips140/nistec/fiat/p521_fiat64.go at go1.24.7)
is generated as nine unrolled Montgomery rows and a final subtraction, and
GoFips140Lean/Phase1/P521Ref.lean keeps that split: `p521MulRow0`,
`p521MulRow` (rows 1 to 8) and `p521MulTail`. This file proves each part
equal, limb for limb, to the generic definitions of
GoFips140Lean/Arith/Montgomery.lean at `n = 9`, `p = Curves.p521.p` and
`m' = Curves.p521.m' = 1`, and from that
`p521MulRef a b = montMul Curves.p521.p Curves.p521.m' a b` (`mul_eq`), for
every pair of limb vectors.

## What fiat leaves out

* `m := acc₀ * m'` is absent, because `m' = 1`: `mul64_one_snd`.
* Row 0 does not add the row product into the accumulator, which is zero
  (`add64_zero_left_noCarry`, and the top word `x98` with `+ 0` left out).

No limb of P-521's prime is zero, so the product `m * p` is the full chain.
The proofs follow GoFips140Lean/Gate/P384Rows.lean, reusing the literal
lemmas of P256Rows and P384Rows, with the eight- to ten-limb ones added here.
-/

namespace Go.Gate.P521Rows

open Go.Arith Go.Phase1.P521Ref Go.Gate.P256Rows Go.Gate.P384Rows

/-! ## Limb vectors as literals -/

theorem vec9_eta (v : Vector UInt64 9) :
    v = #v[v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8]] := by
  ext i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

section lit
variable (a b c d e f g h i j : UInt64)
theorem vhead_lit8 : vhead #v[a, b, c, d, e, f, g, h] = a := rfl
theorem vhead_lit9 : vhead #v[a, b, c, d, e, f, g, h, i] = a := rfl
theorem vhead_lit10 : vhead #v[a, b, c, d, e, f, g, h, i, j] = a := rfl
theorem vtail_lit8 : vtail #v[a, b, c, d, e, f, g, h] = #v[b, c, d, e, f, g, h] := rfl
theorem vtail_lit9 : vtail #v[a, b, c, d, e, f, g, h, i] = #v[b, c, d, e, f, g, h, i] := rfl
theorem vtail_lit10 : vtail #v[a, b, c, d, e, f, g, h, i, j] = #v[b, c, d, e, f, g, h, i, j] := rfl
theorem vcons_lit7 : vcons a #v[b, c, d, e, f, g, h] = #v[a, b, c, d, e, f, g, h] := rfl
theorem vcons_lit8 : vcons a #v[b, c, d, e, f, g, h, i] = #v[a, b, c, d, e, f, g, h, i] := rfl
theorem vcons_lit9 : vcons a #v[b, c, d, e, f, g, h, i, j] = #v[a, b, c, d, e, f, g, h, i, j] := rfl
theorem getElem_lit9_0 : #v[a, b, c, d, e, f, g, h, i][0] = a := rfl
theorem getElem_lit9_1 : #v[a, b, c, d, e, f, g, h, i][1] = b := rfl
theorem getElem_lit9_2 : #v[a, b, c, d, e, f, g, h, i][2] = c := rfl
theorem getElem_lit9_3 : #v[a, b, c, d, e, f, g, h, i][3] = d := rfl
theorem getElem_lit9_4 : #v[a, b, c, d, e, f, g, h, i][4] = e := rfl
theorem getElem_lit9_5 : #v[a, b, c, d, e, f, g, h, i][5] = f := rfl
theorem getElem_lit9_6 : #v[a, b, c, d, e, f, g, h, i][6] = g := rfl
theorem getElem_lit9_7 : #v[a, b, c, d, e, f, g, h, i][7] = h := rfl
theorem getElem_lit9_8 : #v[a, b, c, d, e, f, g, h, i][8] = i := rfl
end lit

theorem zeroV_nine : zeroV 9 = #v[0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

/-! ## Row 0 and the tail -/

/-- Row 0 of fiat's `p521Mul` is `montRow` from the zero accumulator. -/
theorem row0_eq (a b : Vector UInt64 9) :
    p521MulRow0 a b = montRow Curves.p521.p Curves.p521.m' ⟨zeroV 9, 0⟩ a[0] b := by
  rw [vec9_eta b, zeroV_nine]
  generalize b[0] = b0, b[1] = b1, b[2] = b2, b[3] = b3, b[4] = b4, b[5] = b5, b[6] = b6, b[7] = b7, b[8] = b8
  simp only [montRow, rowAdd, mulRow, mulAcc, addChain, vsnoc, Curves.p521.limbs,
    Curves.p521.p, Curves.p521.m', mul64_one_snd,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vhead_lit5, vhead_lit6, vhead_lit7, vhead_lit8, vhead_lit9, vhead_lit10,
    vtail_lit2, vtail_lit3, vtail_lit4, vtail_lit5, vtail_lit6, vtail_lit7, vtail_lit8, vtail_lit9, vtail_lit10,
    vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3, vcons_lit4, vcons_lit5, vcons_lit6, vcons_lit7, vcons_lit8, vcons_lit9,
    add64_zero_left_noCarry, UInt64.add_zero]
  rfl

/-- fiat's final subtraction, with `cmov`, is the tail of `montMul`. -/
theorem tail_eq (r : Acc 9) :
    p521MulTail cmov r =
      (let t := subChain r.lo Curves.p521.p 0
       selectV (sub64 r.hi 0 t.2).2 t.1 r.lo) := by
  show _ = (let t := subChain (n := 9) r.lo Curves.p521.p 0
            selectV (n := 9) (sub64 r.hi 0 t.2).2 t.1 r.lo)
  obtain ⟨lo, hi⟩ := r
  rw [vec9_eta lo]
  generalize lo[0] = l0, lo[1] = l1, lo[2] = l2, lo[3] = l3, lo[4] = l4, lo[5] = l5, lo[6] = l6, lo[7] = l7, lo[8] = l8
  simp only [subChain, selectV, Curves.p521.p,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vhead_lit5, vhead_lit6, vhead_lit7, vhead_lit8, vhead_lit9,
    vtail_lit1, vtail_lit2, vtail_lit3, vtail_lit4, vtail_lit5, vtail_lit6, vtail_lit7, vtail_lit8, vtail_lit9,
    vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3, vcons_lit4, vcons_lit5, vcons_lit6, vcons_lit7, vcons_lit8]
  simp only [p521MulTail, getElem_lit9_0, getElem_lit9_1, getElem_lit9_2, getElem_lit9_3, getElem_lit9_4, getElem_lit9_5, getElem_lit9_6, getElem_lit9_7, getElem_lit9_8]

/-! ## Rows 1 to 8 -/

/-- Rows 1 to 8 of fiat's `p521Mul` are `montRow`, for every accumulator. -/
theorem row_eq (acc : Acc 9) (ai : UInt64) (b : Vector UInt64 9) :
    p521MulRow acc ai b = montRow Curves.p521.p Curves.p521.m' acc ai b := by
  obtain ⟨lo, hi⟩ := acc
  rw [vec9_eta lo, vec9_eta b]
  generalize lo[0] = l0, lo[1] = l1, lo[2] = l2, lo[3] = l3, lo[4] = l4, lo[5] = l5, lo[6] = l6, lo[7] = l7, lo[8] = l8
  generalize b[0] = b0, b[1] = b1, b[2] = b2, b[3] = b3, b[4] = b4, b[5] = b5, b[6] = b6, b[7] = b7, b[8] = b8
  simp only [montRow, rowAdd, mulRow, mulAcc, addChain, vsnoc, Curves.p521.limbs,
    Curves.p521.p, Curves.p521.m', mul64_one_snd,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vhead_lit5, vhead_lit6, vhead_lit7, vhead_lit8, vhead_lit9, vhead_lit10,
    vtail_lit2, vtail_lit3, vtail_lit4, vtail_lit5, vtail_lit6, vtail_lit7, vtail_lit8, vtail_lit9, vtail_lit10,
    vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3, vcons_lit4, vcons_lit5, vcons_lit6, vcons_lit7, vcons_lit8, vcons_lit9]
  rfl

/-! ## fiat's masked move -/

/-- fiat's masked conditional move is the generic `cmov` for a condition of 0
    or 1. The P-521 move is the same function as the P-256 one, so the P-256
    lemma applies by definitional equality. -/
theorem p521CmovznzU64Ref_eq_cmov {c : UInt64} (hc : c.toNat ≤ 1) (x y : UInt64) :
    p521CmovznzU64Ref c x y = cmov c x y :=
  p256CmovznzU64Ref_eq_cmov hc x y

/-- The tail of `p521Mul` gives the same result with any two conditional
    moves that agree on a condition of 0 or 1: every move's condition is the
    borrow of the final `Sub64`. -/
theorem p521MulTail_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (r : Acc 9) : p521MulTail f r = p521MulTail g r := by
  unfold p521MulTail
  dsimp only
  rcases sub64 r.lo[0] 0xffffffffffffffff 0 with ⟨d0, c0⟩
  rcases sub64 r.lo[1] 0xffffffffffffffff c0 with ⟨d1, c1⟩
  rcases sub64 r.lo[2] 0xffffffffffffffff c1 with ⟨d2, c2⟩
  rcases sub64 r.lo[3] 0xffffffffffffffff c2 with ⟨d3, c3⟩
  rcases sub64 r.lo[4] 0xffffffffffffffff c3 with ⟨d4, c4⟩
  rcases sub64 r.lo[5] 0xffffffffffffffff c4 with ⟨d5, c5⟩
  rcases sub64 r.lo[6] 0xffffffffffffffff c5 with ⟨d6, c6⟩
  rcases sub64 r.lo[7] 0xffffffffffffffff c6 with ⟨d7, c7⟩
  rcases sub64 r.lo[8] 0x1ff c7 with ⟨d8, c8⟩
  have hc := sub64_borrow_le (a := r.hi) (b := 0) (c := c8)
  revert hc
  rcases sub64 r.hi 0 c8 with ⟨d, c⟩
  intro hc
  show #v[f c d0 r.lo[0], f c d1 r.lo[1], f c d2 r.lo[2], f c d3 r.lo[3], f c d4 r.lo[4], f c d5 r.lo[5], f c d6 r.lo[6], f c d7 r.lo[7], f c d8 r.lo[8]]
    = #v[g c d0 r.lo[0], g c d1 r.lo[1], g c d2 r.lo[2], g c d3 r.lo[3], g c d4 r.lo[4], g c d5 r.lo[5], g c d6 r.lo[6], g c d7 r.lo[7], g c d8 r.lo[8]]
  rw [hfg c hc, hfg c hc, hfg c hc, hfg c hc, hfg c hc, hfg c hc, hfg c hc, hfg c hc, hfg c hc]

/-- The whole reference, likewise. -/
theorem p521MulRefWith_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (a b : Vector UInt64 9) :
    p521MulRefWith f a b = p521MulRefWith g a b :=
  p521MulTail_congr f g hfg _

/-- The reference with fiat's masked move is `p521MulRef`. -/
theorem p521MulRefWith_cmov (a b : Vector UInt64 9) :
    p521MulRefWith p521CmovznzU64Ref a b = p521MulRef a b :=
  p521MulRefWith_congr _ _ (fun _ hc x y => p521CmovznzU64Ref_eq_cmov hc x y) a b

/-! ## The whole multiplication -/

/-- **fiat's `p521Mul` is the generic Montgomery multiplication** at P-521,
for all limb vectors: there is no `< p` hypothesis. -/
theorem mul_eq (a b : Vector UInt64 9) :
    p521MulRef a b = montMul Curves.p521.p Curves.p521.m' a b := by
  have h0 : ∀ a b, p521MulRow0 a b =
      montRow (n := 9) Curves.p521.p Curves.p521.m' ⟨zeroV 9, 0⟩ a[0] b := row0_eq
  have h1 : ∀ acc ai b, p521MulRow acc ai b =
      montRow (n := 9) Curves.p521.p Curves.p521.m' acc ai b := row_eq
  have h2 : ∀ r, p521MulTail cmov r = (let t := subChain (n := 9) r.lo Curves.p521.p 0
      selectV (n := 9) (sub64 r.hi 0 t.2).2 t.1 r.lo) := tail_eq
  show _ = montMul (n := 9) Curves.p521.p Curves.p521.m' a b
  rw [vec9_eta a]
  generalize a[0] = a0, a[1] = a1, a[2] = a2, a[3] = a3, a[4] = a4, a[5] = a5, a[6] = a6, a[7] = a7, a[8] = a8
  simp only [p521MulRef, p521MulRefWith, h0, h1, h2,
    getElem_lit9_0, getElem_lit9_1, getElem_lit9_2, getElem_lit9_3, getElem_lit9_4, getElem_lit9_5, getElem_lit9_6, getElem_lit9_7, getElem_lit9_8]
  simp only [montMul, montLoop, vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vhead_lit5, vhead_lit6, vhead_lit7, vhead_lit8, vhead_lit9, vtail_lit2, vtail_lit3, vtail_lit4, vtail_lit5, vtail_lit6, vtail_lit7, vtail_lit8, vtail_lit9]

/-! ## Square, Add, Sub and Select -/

/-- fiat's `p521Square` is `p521Mul` with both arguments the same. -/
theorem square_eq_mul (a : Vector UInt64 9) : p521SquareRef a = p521MulRef a a := rfl

/-- fiat's `p521Square` is the generic Montgomery squaring. -/
theorem square_eq (a : Vector UInt64 9) :
    p521SquareRef a = montSquare Curves.p521.p Curves.p521.m' a := by
  rw [square_eq_mul, mul_eq]
  rfl

/-- fiat's `p521Add` is the generic modular addition, for all limb vectors. -/
theorem add_eq (a b : Vector UInt64 9) : p521AddRef a b = modAdd Curves.p521.p a b := by
  show _ = modAdd (n := 9) Curves.p521.p a b
  rw [vec9_eta a, vec9_eta b]
  generalize a[0] = a0, a[1] = a1, a[2] = a2, a[3] = a3, a[4] = a4, a[5] = a5, a[6] = a6, a[7] = a7, a[8] = a8
  generalize b[0] = b0, b[1] = b1, b[2] = b2, b[3] = b3, b[4] = b4, b[5] = b5, b[6] = b6, b[7] = b7, b[8] = b8
  simp only [p521AddRef, p521AddRefWith, modAdd, addChain, subChain, selectV, Curves.p521.p,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vhead_lit5, vhead_lit6, vhead_lit7, vhead_lit8, vhead_lit9,
    vtail_lit1, vtail_lit2, vtail_lit3, vtail_lit4, vtail_lit5, vtail_lit6, vtail_lit7, vtail_lit8, vtail_lit9,
    vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3, vcons_lit4, vcons_lit5, vcons_lit6, vcons_lit7, vcons_lit8,
    getElem_lit9_0, getElem_lit9_1, getElem_lit9_2, getElem_lit9_3, getElem_lit9_4, getElem_lit9_5, getElem_lit9_6, getElem_lit9_7, getElem_lit9_8]

/-- The part of `p521Sub` after the borrow chain: the masked addition of
`p`, with the mask `m` and the differences as variables. fiat writes the mask
on the left of `&&&` and leaves out the mask with an all-ones limb; `maskV`
writes the limb on the left. -/
theorem sub_core (x1 x3 x5 x7 x9 x11 x13 x15 x17 m : UInt64) :
    #v[(add64 x1 m 0).1,
       (add64 x3 m (add64 x1 m 0).2).1,
       (add64 x5 m (add64 x3 m (add64 x1 m 0).2).2).1,
       (add64 x7 m (add64 x5 m (add64 x3 m (add64 x1 m 0).2).2).2).1,
       (add64 x9 m (add64 x7 m (add64 x5 m (add64 x3 m (add64 x1 m 0).2).2).2).2).1,
       (add64 x11 m (add64 x9 m (add64 x7 m (add64 x5 m (add64 x3 m (add64 x1 m 0).2).2).2).2).2).1,
       (add64 x13 m (add64 x11 m (add64 x9 m (add64 x7 m (add64 x5 m (add64 x3 m (add64 x1 m 0).2).2).2).2).2).2).1,
       (add64 x15 m (add64 x13 m (add64 x11 m (add64 x9 m (add64 x7 m (add64 x5 m (add64 x3 m (add64 x1 m 0).2).2).2).2).2).2).2).1,
       (add64 x17 (m &&& 0x1ff) (add64 x15 m (add64 x13 m (add64 x11 m (add64 x9 m (add64 x7 m (add64 x5 m (add64 x3 m (add64 x1 m 0).2).2).2).2).2).2).2).2).1]
      = (addChain (n := 9) #v[x1, x3, x5, x7, x9, x11, x13, x15, x17] (maskV m Curves.p521.p) 0).1 := by
  rw [UInt64.and_comm m 0x1ff]
  simp only [addChain, maskV, Curves.p521.p,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vhead_lit5, vhead_lit6, vhead_lit7, vhead_lit8, vhead_lit9,
    vtail_lit1, vtail_lit2, vtail_lit3, vtail_lit4, vtail_lit5, vtail_lit6, vtail_lit7, vtail_lit8, vtail_lit9,
    vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3, vcons_lit4, vcons_lit5, vcons_lit6, vcons_lit7, vcons_lit8, allOnes_and]

/-- fiat's `p521Sub` is the generic modular subtraction, for all limb vectors. -/
theorem sub_eq (a b : Vector UInt64 9) : p521SubRef a b = modSub Curves.p521.p a b := by
  show _ = modSub (n := 9) Curves.p521.p a b
  rw [vec9_eta a, vec9_eta b]
  generalize a[0] = a0, a[1] = a1, a[2] = a2, a[3] = a3, a[4] = a4, a[5] = a5, a[6] = a6, a[7] = a7, a[8] = a8
  generalize b[0] = b0, b[1] = b1, b[2] = b2, b[3] = b3, b[4] = b4, b[5] = b5, b[6] = b6, b[7] = b7, b[8] = b8
  simp only [p521SubRef, p521SubRefWith, modSub, subChain,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vhead_lit5, vhead_lit6, vhead_lit7, vhead_lit8, vhead_lit9,
    vtail_lit2, vtail_lit3, vtail_lit4, vtail_lit5, vtail_lit6, vtail_lit7, vtail_lit8, vtail_lit9,
    vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3, vcons_lit4, vcons_lit5, vcons_lit6, vcons_lit7, vcons_lit8,
    getElem_lit9_0, getElem_lit9_1, getElem_lit9_2, getElem_lit9_3, getElem_lit9_4, getElem_lit9_5, getElem_lit9_6, getElem_lit9_7, getElem_lit9_8]
  exact sub_core _ _ _ _ _ _ _ _ _ _

/-- fiat's `p521Selectznz` with the generic `cmov` is the generic select, for
every condition. -/
theorem selectznz_eq (c : UInt64) (x y : Vector UInt64 9) :
    p521SelectznzRef c x y = modSelect c x y := by
  show _ = modSelect (n := 9) c x y
  rw [vec9_eta x, vec9_eta y]
  generalize x[0] = x0, x[1] = x1, x[2] = x2, x[3] = x3, x[4] = x4, x[5] = x5, x[6] = x6, x[7] = x7, x[8] = x8
  generalize y[0] = y0, y[1] = y1, y[2] = y2, y[3] = y3, y[4] = y4, y[5] = y5, y[6] = y6, y[7] = y7, y[8] = y8
  simp only [p521SelectznzRef, p521SelectznzRefWith, modSelect, selectV,
    vhead_lit1, vhead_lit2, vhead_lit3, vhead_lit4, vhead_lit5, vhead_lit6, vhead_lit7, vhead_lit8, vhead_lit9,
    vtail_lit1, vtail_lit2, vtail_lit3, vtail_lit4, vtail_lit5, vtail_lit6, vtail_lit7, vtail_lit8, vtail_lit9,
    vcons_lit0, vcons_lit1, vcons_lit2, vcons_lit3, vcons_lit4, vcons_lit5, vcons_lit6, vcons_lit7, vcons_lit8,
    getElem_lit9_0, getElem_lit9_1, getElem_lit9_2, getElem_lit9_3, getElem_lit9_4, getElem_lit9_5, getElem_lit9_6, getElem_lit9_7, getElem_lit9_8]

/-! ## Bridges from fiat's masked move -/

/-- Everything in `p521Add` after the nine additions, as a function of their
results and the final carry `x18`. -/
def addTail (f : UInt64 → UInt64 → UInt64 → UInt64) (x1 x3 x5 x7 x9 x11 x13 x15 x17 x18 : UInt64) :
    Vector UInt64 9 :=
  let (x19, x20) := sub64 x1 (0xffffffffffffffff : UInt64) (0x0 : UInt64)
  let (x21, x22) := sub64 x3 (0xffffffffffffffff : UInt64) x20
  let (x23, x24) := sub64 x5 (0xffffffffffffffff : UInt64) x22
  let (x25, x26) := sub64 x7 (0xffffffffffffffff : UInt64) x24
  let (x27, x28) := sub64 x9 (0xffffffffffffffff : UInt64) x26
  let (x29, x30) := sub64 x11 (0xffffffffffffffff : UInt64) x28
  let (x31, x32) := sub64 x13 (0xffffffffffffffff : UInt64) x30
  let (x33, x34) := sub64 x15 (0xffffffffffffffff : UInt64) x32
  let (x35, x36) := sub64 x17 (0x1ff : UInt64) x34
  let (_, x38) := sub64 x18 (0x0 : UInt64) x36
  #v[f x38 x19 x1, f x38 x21 x3, f x38 x23 x5, f x38 x25 x7, f x38 x27 x9, f x38 x29 x11, f x38 x31 x13, f x38 x33 x15, f x38 x35 x17]

theorem addTail_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (x1 x3 x5 x7 x9 x11 x13 x15 x17 x18 : UInt64) :
    addTail f x1 x3 x5 x7 x9 x11 x13 x15 x17 x18 = addTail g x1 x3 x5 x7 x9 x11 x13 x15 x17 x18 := by
  unfold addTail
  dsimp only
  rcases sub64 x1 0xffffffffffffffff 0 with ⟨x19, x20⟩
  rcases sub64 x3 0xffffffffffffffff x20 with ⟨x21, x22⟩
  rcases sub64 x5 0xffffffffffffffff x22 with ⟨x23, x24⟩
  rcases sub64 x7 0xffffffffffffffff x24 with ⟨x25, x26⟩
  rcases sub64 x9 0xffffffffffffffff x26 with ⟨x27, x28⟩
  rcases sub64 x11 0xffffffffffffffff x28 with ⟨x29, x30⟩
  rcases sub64 x13 0xffffffffffffffff x30 with ⟨x31, x32⟩
  rcases sub64 x15 0xffffffffffffffff x32 with ⟨x33, x34⟩
  rcases sub64 x17 0x1ff x34 with ⟨x35, x36⟩
  have hc := sub64_borrow_le (a := x18) (b := 0) (c := x36)
  revert hc
  rcases sub64 x18 0 x36 with ⟨d, c⟩
  intro hc
  show #v[f c x19 x1, f c x21 x3, f c x23 x5, f c x25 x7, f c x27 x9, f c x29 x11, f c x31 x13, f c x33 x15, f c x35 x17]
    = #v[g c x19 x1, g c x21 x3, g c x23 x5, g c x25 x7, g c x27 x9, g c x29 x11, g c x31 x13, g c x33 x15, g c x35 x17]
  rw [hfg c hc, hfg c hc, hfg c hc, hfg c hc, hfg c hc, hfg c hc, hfg c hc, hfg c hc, hfg c hc]

theorem p521AddRefWith_eq_tail (f : UInt64 → UInt64 → UInt64 → UInt64)
    (a b : Vector UInt64 9) :
    p521AddRefWith f a b =
      (let s0 := add64 a[0] b[0] 0
       let s1 := add64 a[1] b[1] s0.2
       let s2 := add64 a[2] b[2] s1.2
       let s3 := add64 a[3] b[3] s2.2
       let s4 := add64 a[4] b[4] s3.2
       let s5 := add64 a[5] b[5] s4.2
       let s6 := add64 a[6] b[6] s5.2
       let s7 := add64 a[7] b[7] s6.2
       let s8 := add64 a[8] b[8] s7.2
       addTail f s0.1 s1.1 s2.1 s3.1 s4.1 s5.1 s6.1 s7.1 s8.1 s8.2) := rfl

theorem p521AddRefWith_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (a b : Vector UInt64 9) : p521AddRefWith f a b = p521AddRefWith g a b := by
  rw [p521AddRefWith_eq_tail, p521AddRefWith_eq_tail]
  exact addTail_congr f g hfg _ _ _ _ _ _ _ _ _ _

/-- Add with fiat's masked move is `p521AddRef`, for all operands. -/
theorem add_refWith_cmov (a b : Vector UInt64 9) :
    p521AddRefWith p521CmovznzU64Ref a b = p521AddRef a b :=
  p521AddRefWith_congr _ _ (fun _ hc x y => p521CmovznzU64Ref_eq_cmov hc x y) a b

/-- Everything in `p521Sub` after the nine subtractions, as a function of
their results and the final borrow `x18`. -/
def subTail (f : UInt64 → UInt64 → UInt64 → UInt64) (x1 x3 x5 x7 x9 x11 x13 x15 x17 x18 : UInt64) :
    Vector UInt64 9 :=
  let x19 := f x18 (0x0 : UInt64) (0xffffffffffffffff : UInt64)
  let (x20, x21) := add64 x1 x19 (0x0 : UInt64)
  let (x22, x23) := add64 x3 x19 x21
  let (x24, x25) := add64 x5 x19 x23
  let (x26, x27) := add64 x7 x19 x25
  let (x28, x29) := add64 x9 x19 x27
  let (x30, x31) := add64 x11 x19 x29
  let (x32, x33) := add64 x13 x19 x31
  let (x34, x35) := add64 x15 x19 x33
  let (x36, _) := add64 x17 (x19 &&& (0x1ff : UInt64)) x35
  #v[x20, x22, x24, x26, x28, x30, x32, x34, x36]

theorem subTail_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (c : UInt64) (hc : c.toNat ≤ 1) (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (x1 x3 x5 x7 x9 x11 x13 x15 x17 : UInt64) :
    subTail f x1 x3 x5 x7 x9 x11 x13 x15 x17 c = subTail g x1 x3 x5 x7 x9 x11 x13 x15 x17 c := by
  unfold subTail
  rw [hfg c hc]

theorem p521SubRefWith_eq_tail (f : UInt64 → UInt64 → UInt64 → UInt64)
    (a b : Vector UInt64 9) :
    p521SubRefWith f a b =
      (let (x1, x2) := sub64 a[0] b[0] 0
       let (x3, x4) := sub64 a[1] b[1] x2
       let (x5, x6) := sub64 a[2] b[2] x4
       let (x7, x8) := sub64 a[3] b[3] x6
       let (x9, x10) := sub64 a[4] b[4] x8
       let (x11, x12) := sub64 a[5] b[5] x10
       let (x13, x14) := sub64 a[6] b[6] x12
       let (x15, x16) := sub64 a[7] b[7] x14
       let (x17, x18) := sub64 a[8] b[8] x16
       subTail f x1 x3 x5 x7 x9 x11 x13 x15 x17 x18) := rfl

theorem p521SubRefWith_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (a b : Vector UInt64 9) : p521SubRefWith f a b = p521SubRefWith g a b := by
  rw [p521SubRefWith_eq_tail, p521SubRefWith_eq_tail]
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
  rcases sub64 a[5] b[5] x10 with ⟨x11, x12⟩
  dsimp only
  rcases sub64 a[6] b[6] x12 with ⟨x13, x14⟩
  dsimp only
  rcases sub64 a[7] b[7] x14 with ⟨x15, x16⟩
  dsimp only
  have hc := sub64_borrow_le (a := a[8]) (b := b[8]) (c := x16)
  revert hc
  rcases sub64 a[8] b[8] x16 with ⟨x17, x18⟩
  dsimp only
  intro hc
  exact subTail_congr f g x18 hc hfg x1 x3 x5 x7 x9 x11 x13 x15 x17

/-- Sub with fiat's masked move is `p521SubRef`, for all operands. -/
theorem sub_refWith_cmov (a b : Vector UInt64 9) :
    p521SubRefWith p521CmovznzU64Ref a b = p521SubRef a b :=
  p521SubRefWith_congr _ _ (fun _ hc x y => p521CmovznzU64Ref_eq_cmov hc x y) a b

/-- Square with fiat's masked move is `p521SquareRef`, for all operands. -/
theorem square_refWith_cmov (a : Vector UInt64 9) :
    p521SquareRefWith p521CmovznzU64Ref a = p521SquareRef a := by
  have h : ∀ f, p521SquareRefWith f a = p521MulRefWith f a a := fun _ => rfl
  rw [p521SquareRef, h, h]
  exact p521MulRefWith_cmov a a

/-- Select with fiat's masked move is `p521SelectznzRef` when the condition is
0 or 1. -/
theorem selectznz_refWith_cmov {c : UInt64} (hc : c.toNat ≤ 1) (x y : Vector UInt64 9) :
    p521SelectznzRefWith p521CmovznzU64Ref c x y = p521SelectznzRef c x y := by
  show #v[p521CmovznzU64Ref c x[0] y[0],
          p521CmovznzU64Ref c x[1] y[1],
          p521CmovznzU64Ref c x[2] y[2],
          p521CmovznzU64Ref c x[3] y[3],
          p521CmovznzU64Ref c x[4] y[4],
          p521CmovznzU64Ref c x[5] y[5],
          p521CmovznzU64Ref c x[6] y[6],
          p521CmovznzU64Ref c x[7] y[7],
          p521CmovznzU64Ref c x[8] y[8]]
    = #v[cmov c x[0] y[0], cmov c x[1] y[1], cmov c x[2] y[2], cmov c x[3] y[3], cmov c x[4] y[4], cmov c x[5] y[5], cmov c x[6] y[6], cmov c x[7] y[7], cmov c x[8] y[8]]
  rw [p521CmovznzU64Ref_eq_cmov hc x[0] y[0],
    p521CmovznzU64Ref_eq_cmov hc x[1] y[1],
    p521CmovznzU64Ref_eq_cmov hc x[2] y[2],
    p521CmovznzU64Ref_eq_cmov hc x[3] y[3],
    p521CmovznzU64Ref_eq_cmov hc x[4] y[4],
    p521CmovznzU64Ref_eq_cmov hc x[5] y[5],
    p521CmovznzU64Ref_eq_cmov hc x[6] y[6],
    p521CmovznzU64Ref_eq_cmov hc x[7] y[7],
    p521CmovznzU64Ref_eq_cmov hc x[8] y[8]]

end Go.Gate.P521Rows
