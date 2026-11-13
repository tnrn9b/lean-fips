/-
  Spec/GCMField.lean — facts about the multiplication of `GF(2^128)` as
  SP 800-38D defines it (§6.3, Algorithm 1, in Spec/GCM.lean).

  The step `vstep` of Algorithm 1 multiplies a block by `x`: the standard's
  bit `i` is the coefficient of `x^i`, so `dblN i Y` is `Y • x^i`. Proved
  here, about the reference only:

  * `vstep` and `dblN` are linear for XOR; `dblN` composes by addition;
  * the closed form of Algorithm 1: `X • Y` is the XOR of `dblN i Y` over
    the set bits `x_i` of `X` (`mul_closed`), so the product is linear in
    `X` (`mul_xor_left`);
  * four doublings of a block whose bottom four bits are clear are a right
    shift by four (`dbl4_shift`), and four doublings of a block that is a
    single four-bit value `m` in its bottom bits are the sixteen-bit value
    `redVal m` in its top bits (`dbl4_nib`), `redVal` computed from `R`;
  * the product four bits of `X` at a time, the highest degrees first, as
    Horner's rule (`mul_horner`);
  * `GCTR` is its own inverse (`gctr_gctr`), so `GCM-AD` of what `GCM-AE`
    gives is the plaintext (`gcmAD_gcmAE`).

  Kept apart from Spec/GCM.lean so that a change to a definition there
  shows as failing guards in that file before any proof here is looked at.
-/

import GoFips140Lean.Spec.GCM

namespace Go.Spec.GCM

/-! ## Doubling -/

/-- `n` steps of Algorithm 1's `V`: the block times `x^n`. -/
def dblN (n : Nat) (V : Block) : Block := Nat.repeat vstep n V

/-- The XOR of `f 0, …, f (n - 1)`. -/
def xorSum (f : Nat → Block) (n : Nat) : Block :=
  (List.range n).foldl (fun Z i => Z ^^^ f i) 0

/-- The four coefficients of `x^0 … x^3` as a block: the top bit of `j` is
    the coefficient of `x^0` (the block's most significant bit). -/
def nibPoly (j : Nat) : Block := BitVec.ofNat 128 (j <<< 124)

/-- The four coefficients of `x^(4k')`, …, `x^(4k'+3)` of `X`, `k' = 31 - k`,
    as a number whose top bit is the coefficient of `x^(4k')`: the bits
    `4k … 4k+3` of `X` counted from the least significant. `k = 0` holds the
    highest degrees. -/
def nibbleAt (X : Block) (k : Nat) : Nat := (X >>> (4 * k)).toNat % 16

/-- Four doublings of the block `m < 16` (bits `x^124 … x^127`): bit `b` of
    `m` is shifted out on doubling `b + 1`, which adds `R`, and the other
    `3 - b` doublings shift that `R` right; the result lies in the top
    sixteen bits, and this is their value. -/
def redVal (m : Nat) : Nat :=
  (List.range 4).foldl (fun acc b => if m.testBit b then acc ^^^ (R >>> (115 - b)).toNat else acc) 0

/-! ## Checks of every statement on concrete blocks -/

private def h2 : Block := toBlock (hexBytes "66e94bd4ef8a2c3b884cfa59ca342b2e")
private def c2 : Block := toBlock (hexBytes "0388dace60b6a392f328c2b971b2fe78")
private def b5a : Block := toBlock (List.replicate 16 0x5a)
private def blks : List Block := [h2, c2, b5a]

#guard (List.range 16).map redVal =
  [0x0000, 0x1c20, 0x3840, 0x2460, 0x7080, 0x6ca0, 0x48c0, 0x54e0,
   0xe100, 0xfd20, 0xd940, 0xc560, 0x9180, 0x8da0, 0xa9c0, 0xb5e0]

#guard blks.all fun a => blks.all fun b => vstep (a ^^^ b) == (vstep a ^^^ vstep b)
#guard [0, 1, 5, 64, 128].all fun n => blks.all fun a => blks.all fun b =>
  dblN n (a ^^^ b) == (dblN n a ^^^ dblN n b)
#guard [(0, 3), (3, 0), (1, 1), (4, 9), (60, 70)].all fun (m, n) => blks.all fun V =>
  dblN (m + n) V == dblN m (dblN n V)
#guard blks.all fun X => blks.all fun Y =>
  mul X Y == (List.range 128).foldl (fun Z i => if X.getMsbD i then Z ^^^ dblN i Y else Z) 0
#guard blks.all fun X => blks.all fun X' => blks.all fun Y =>
  mul (X ^^^ X') Y == (mul X Y ^^^ mul X' Y)
#guard blks.all fun Y => mul 0 Y == 0
#guard (List.range 16).all fun j => blks.all fun Y =>
  mul (nibPoly j) Y == (List.range 4).foldl (fun Z r => if j.testBit (3 - r) then Z ^^^ dblN r Y else Z) 0
#guard (List.range 16).all fun j => (nibPoly j).getMsbD 0 == j.testBit 3
#guard blks.all fun V => dblN 4 (V &&& ~~~15) == (V &&& ~~~15) >>> 4
#guard blks.all fun V => (V &&& ~~~15) &&& 15 == 0
#guard decide (∀ m : Nat, m < 16 → dblN 4 (BitVec.ofNat 128 m) = BitVec.ofNat 128 (redVal m <<< 112))
#guard blks.all fun X => blks.all fun Y =>
  mul X Y == (List.range 32).foldl (fun Z k => dblN 4 Z ^^^ mul (nibPoly (nibbleAt X k)) Y) 0
-- `nibbleAt X 0` holds `x^124 … x^127`, `nibbleAt X 31` holds `x^0 … x^3`.
#guard nibbleAt (toBlock (hexBytes "a00000000000000000000000000000f5")) 0 = 5
#guard nibbleAt (toBlock (hexBytes "a00000000000000000000000000000f5")) 31 = 10

/-! ## XOR on blocks, with the literal `0` -/

theorem bxor_zero (a : Block) : a ^^^ 0 = a := BitVec.xor_zero
theorem bzero_xor (a : Block) : 0 ^^^ a = a := BitVec.zero_xor
theorem bxor_self (a : Block) : a ^^^ a = 0 := BitVec.xor_self
theorem bgetLsbD_zero (i : Nat) : (0 : Block).getLsbD i = false := BitVec.getLsbD_zero

/-! ## Doubling is linear, and composes by addition -/

theorem vstep_xor (a b : Block) : vstep (a ^^^ b) = vstep a ^^^ vstep b := by
  unfold vstep
  rw [BitVec.getLsbD_xor, BitVec.ushiftRight_xor_distrib]
  cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> simp only [Bool.xor_true, Bool.xor_false,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] <;>
  apply BitVec.eq_of_getLsbD_eq <;> intro i _ <;> simp only [BitVec.getLsbD_xor] <;>
  cases (a >>> 1).getLsbD i <;> cases (b >>> 1).getLsbD i <;> cases R.getLsbD i <;> rfl

theorem dblN_succ (n : Nat) (V : Block) : dblN (n + 1) V = vstep (dblN n V) := rfl

theorem dblN_xor (n : Nat) (a b : Block) : dblN n (a ^^^ b) = dblN n a ^^^ dblN n b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dblN_succ, dblN_succ, dblN_succ, ih, vstep_xor]

theorem dblN_add (m n : Nat) (V : Block) : dblN (m + n) V = dblN m (dblN n V) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add, dblN_succ, dblN_succ, ih]

theorem dblN_zero (n : Nat) : dblN n 0 = 0 := by
  have h := dblN_xor n 0 0
  rw [bxor_self, bxor_self] at h
  exact h

/-! ## XOR sums -/

theorem xorSum_succ (f : Nat → Block) (n : Nat) : xorSum f (n + 1) = xorSum f n ^^^ f n := by
  simp only [xorSum, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem xorSum_add (f : Nat → Block) (k n : Nat) :
    xorSum f (k + n) = xorSum f k ^^^ xorSum (fun i => f (k + i)) n := by
  induction n with
  | zero => show xorSum f k = xorSum f k ^^^ 0; rw [bxor_zero]
  | succ n ih => rw [← Nat.add_assoc, xorSum_succ, ih, xorSum_succ, BitVec.xor_assoc]

theorem xorSum_split (f : Nat → Block) (k n N : Nat) (h : N = k + n) :
    xorSum f N = xorSum f k ^^^ xorSum (fun i => f (k + i)) n := by
  subst h; exact xorSum_add f k n

theorem xorSum_congr (f g : Nat → Block) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    xorSum f n = xorSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [xorSum_succ, xorSum_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem xorSum_eq_zero (f : Nat → Block) (n : Nat) (h : ∀ i, i < n → f i = 0) :
    xorSum f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [xorSum_succ, ih (fun i hi => h i (by omega)), h n (by omega), bxor_zero]

theorem xorSum_xor (f g : Nat → Block) (n : Nat) :
    xorSum (fun i => f i ^^^ g i) n = xorSum f n ^^^ xorSum g n := by
  induction n with
  | zero => show (0 : Block) = 0 ^^^ 0; rw [bxor_zero]
  | succ n ih => rw [xorSum_succ, xorSum_succ, xorSum_succ, ih]; ac_rfl

theorem dblN_xorSum (m : Nat) (f : Nat → Block) (n : Nat) :
    dblN m (xorSum f n) = xorSum (fun i => dblN m (f i)) n := by
  induction n with
  | zero => exact dblN_zero m
  | succ n ih => rw [xorSum_succ, xorSum_succ, dblN_xor, ih]

theorem foldl_cond_eq_xorSum (c : Nat → Bool) (v : Nat → Block) (n : Nat) :
    (List.range n).foldl (fun Z i => if c i then Z ^^^ v i else Z) 0
      = xorSum (fun i => if c i then v i else 0) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, xorSum_succ]
    simp only [List.foldl_cons, List.foldl_nil]
    cases c n <;> simp only [Bool.false_eq_true, ite_true, ite_false, bxor_zero]

/-! ## The closed form of Algorithm 1 -/

theorem mul_fold (X Y : Block) (n : Nat) :
    (List.range n).foldl
        (fun (zv : Block × Block) i => (if X.getMsbD i then zv.1 ^^^ zv.2 else zv.1, vstep zv.2))
        (0, Y)
      = ((List.range n).foldl (fun Z i => if X.getMsbD i then Z ^^^ dblN i Y else Z) 0,
          dblN n Y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, List.foldl_append, ih]; rfl

/-- Algorithm 1 in closed form: `X • Y` is the XOR of `Y • x^i` over the set
    bits `x_i` of `X`. -/
theorem mul_closed (X Y : Block) :
    mul X Y = (List.range 128).foldl (fun Z i => if X.getMsbD i then Z ^^^ dblN i Y else Z) 0 := by
  unfold mul
  rw [mul_fold]

theorem mul_eq_xorSum (X Y : Block) :
    mul X Y = xorSum (fun i => if X.getMsbD i then dblN i Y else 0) 128 := by
  rw [mul_closed, foldl_cond_eq_xorSum]

theorem mul_xor_left (X X' Y : Block) : mul (X ^^^ X') Y = mul X Y ^^^ mul X' Y := by
  rw [mul_eq_xorSum, mul_eq_xorSum, mul_eq_xorSum, ← xorSum_xor]
  apply xorSum_congr
  intro i _
  rw [BitVec.getMsbD_xor]
  cases X.getMsbD i <;> cases X'.getMsbD i <;>
    simp only [Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_true, ite_false, bxor_zero, bzero_xor, bxor_self]

theorem mul_zero_left (Y : Block) : mul 0 Y = 0 := by
  have h := mul_xor_left 0 0 Y
  rw [bxor_self, bxor_self] at h
  exact h

/-! ## Four bits of `X` -/

theorem nibPoly_getMsbD (j i : Nat) :
    (nibPoly j).getMsbD i = (decide (i < 4) && j.testBit (3 - i)) := by
  rw [nibPoly, BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft]
  by_cases h : i < 4
  · have h1 : i < 128 := by omega
    have h2 : 128 - 1 - i < 128 := by omega
    have h3 : 128 - 1 - i ≥ 124 := by omega
    have h4 : 128 - 1 - i - 124 = 3 - i := by omega
    rw [h4]; simp only [h, h1, h2, h3, decide_true, Bool.true_and]
  · have h2 : ¬ (128 - 1 - i ≥ 124) := by omega
    simp only [h, h2, decide_false, Bool.false_and, Bool.and_false]

/-- The product by the four-bit block `nibPoly j`: the XOR of `Y • x^r` over
    the set coefficients of `x^r`, `r < 4`. (It holds for every `j`; the bound
    is the form in which callers have it.) -/
theorem mul_nib (j : Nat) (_hj : j < 16) (Y : Block) :
    mul (nibPoly j) Y =
      (List.range 4).foldl (fun Z r => if j.testBit (3 - r) then Z ^^^ dblN r Y else Z) 0 := by
  rw [mul_eq_xorSum, foldl_cond_eq_xorSum, xorSum_split _ 4 124 128 rfl,
    xorSum_eq_zero (n := 124), bxor_zero]
  · apply xorSum_congr
    intro i hi
    rw [nibPoly_getMsbD]
    simp only [hi, decide_true, Bool.true_and]
  · intro i _
    rw [nibPoly_getMsbD]
    have h : ¬ (4 + i < 4) := by omega
    simp only [h, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]

/-! ## Four doublings -/

theorem lowBits_of_and15 (V : Block) (h : V &&& 15 = 0) (k : Nat) (hk : k < 4) :
    V.getLsbD k = false := by
  have e := congrArg (fun W : Block => W.getLsbD k) h
  simp only [BitVec.getLsbD_and, bgetLsbD_zero] at e
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk' with rfl | rfl | rfl | rfl <;> simpa using e

theorem vstep_of_lsb (V : Block) (h : V.getLsbD 0 = false) : vstep V = V >>> 1 := by
  simp only [vstep, h, Bool.false_eq_true, ite_false]

theorem ushiftRight_ushiftRight_add (V : Block) (a b : Nat) : V >>> a >>> b = V >>> (a + b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_ushiftRight, Nat.add_assoc]

theorem vstep_shr (V : Block) (a : Nat) (h : V.getLsbD a = false) :
    vstep (V >>> a) = V >>> (a + 1) := by
  rw [vstep_of_lsb, ushiftRight_ushiftRight_add]
  rw [BitVec.getLsbD_ushiftRight, Nat.add_zero]; exact h

theorem dbl4_shift (V : Block) (h : V &&& 15 = 0) : dblN 4 V = V >>> 4 := by
  have hb := lowBits_of_and15 V h
  show vstep (vstep (vstep (vstep V))) = V >>> 4
  rw [vstep_of_lsb V (hb 0 (by omega)), vstep_shr V 1 (hb 1 (by omega)),
    vstep_shr V 2 (hb 2 (by omega)), vstep_shr V 3 (hb 3 (by omega))]
  all_goals rfl

#guard decide (∀ m : Nat, m < 16 → dblN 4 (BitVec.ofNat 128 m) = BitVec.ofNat 128 (redVal m <<< 112))

/-- The sixteen reduction values: four doublings of `m < 16` are `redVal m`
    in the top sixteen bits. -/
theorem dbl4_nib : ∀ m < 16, dblN 4 (BitVec.ofNat 128 m) = BitVec.ofNat 128 (redVal m <<< 112) := by
  decide

/-! ## Horner's rule, four bits at a time -/

/-- Multiplying by `x^4` a product whose bottom four bits of `A` are clear
    shifts `A` right by four. -/
theorem mul_shr4 (A Y : Block) (h : A &&& 15 = 0) : dblN 4 (mul A Y) = mul (A >>> 4) Y := by
  have hb := lowBits_of_and15 A h
  rw [mul_eq_xorSum, mul_eq_xorSum, dblN_xorSum]
  let g : Nat → Block := fun i => if A.getMsbD i then dblN (4 + i) Y else 0
  have lhs : xorSum (fun i => dblN 4 (if A.getMsbD i then dblN i Y else 0)) 128 = xorSum g 124 := by
    rw [xorSum_split _ 124 4 128 rfl, xorSum_eq_zero (n := 4), bxor_zero]
    · apply xorSum_congr
      intro i _
      simp only [g]
      cases A.getMsbD i
      · simp only [Bool.false_eq_true, ite_false]; exact dblN_zero 4
      · simp only [ite_true]; rw [dblN_add]
    · intro i hi
      have e : A.getMsbD (124 + i) = false := by
        rw [BitVec.getMsbD_eq_getLsbD, hb (128 - 1 - (124 + i)) (by omega), Bool.and_false]
      simp only [e, Bool.false_eq_true, ite_false]; exact dblN_zero 4
  have rhs : xorSum (fun i => if (A >>> 4).getMsbD i then dblN i Y else 0) 128 = xorSum g 124 := by
    rw [xorSum_split _ 4 124 128 rfl, xorSum_eq_zero (n := 4), bzero_xor]
    · apply xorSum_congr
      intro i hi
      have e1 : 4 + i < 128 := by omega
      have e2 : ¬ (4 + i < 4) := by omega
      have e3 : 4 + i - 4 = i := by omega
      simp only [BitVec.getMsbD_ushiftRight, e1, e2, e3, decide_true, decide_false,
        Bool.not_false, Bool.true_and, g]
    · intro i hi
      have e2 : i < 4 := hi
      simp only [BitVec.getMsbD_ushiftRight, e2, decide_true, Bool.not_true, Bool.false_and,
        Bool.and_false, Bool.false_eq_true, ite_false]
  rw [lhs, rhs]

theorem shiftLeft_low_clear (X : Block) (n : Nat) (hn : n < 32) :
    (X <<< (4 * (32 - n))) &&& 15 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, bgetLsbD_zero]
  by_cases h : i < 4
  · have h1 : i < 4 * (32 - n) := by omega
    simp only [h1, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
  · have e : (15 : Block).getLsbD i = false := by
      rw [show (15 : Block) = BitVec.ofNat 128 (2 ^ 4 - 1) from rfl, BitVec.getLsbD_ofNat,
        Nat.testBit_two_pow_sub_one]
      simp only [h, decide_false, Bool.and_false]
    rw [e, Bool.and_false]

theorem horner_step (X : Block) (n : Nat) (hn : n < 32) :
    (X <<< (4 * (32 - n))) >>> 4 ^^^ nibPoly (nibbleAt X n) = X <<< (4 * (32 - (n + 1))) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, nibPoly,
    nibbleAt, BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft, show (16 : Nat) = 2 ^ 4 from rfl,
    Nat.testBit_mod_two_pow, BitVec.testBit_toNat]
  by_cases h1 : i < 124
  · have a1 : 4 + i < 128 := by omega
    have a2 : ¬ (i ≥ 124) := by omega
    by_cases h2 : i < 4 * (32 - (n + 1))
    · have a3 : 4 + i < 4 * (32 - n) := by omega
      simp only [a1, a2, a3, h2, hi, decide_true, decide_false, Bool.not_true, Bool.and_false,
        Bool.false_and, Bool.xor_false]
    · have a3 : ¬ (4 + i < 4 * (32 - n)) := by omega
      have a4 : 4 + i - 4 * (32 - n) = i - 4 * (32 - (n + 1)) := by omega
      simp only [a1, a2, a3, h2, hi, a4, decide_true, decide_false, Bool.not_false,
        Bool.and_false, Bool.false_and, Bool.true_and, Bool.xor_false]
  · have a1 : ¬ (4 + i < 128) := by omega
    have a2 : i ≥ 124 := by omega
    have a3 : i - 124 < 4 := by omega
    have a4 : ¬ (i < 4 * (32 - (n + 1))) := by omega
    have a5 : 4 * n + (i - 124) = i - 4 * (32 - (n + 1)) := by omega
    simp only [a1, a2, a3, a4, a5, hi, decide_true, decide_false, Bool.not_false,
      Bool.false_and, Bool.true_and, Bool.false_xor]

theorem horner_inv (X Y : Block) (n : Nat) (hn : n ≤ 32) :
    (List.range n).foldl (fun Z k => dblN 4 Z ^^^ mul (nibPoly (nibbleAt X k)) Y) 0
      = mul (X <<< (4 * (32 - n))) Y := by
  induction n with
  | zero =>
    have e : X <<< (4 * (32 - 0)) = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have h : i < 4 * (32 - 0) := by omega
      simp only [BitVec.getLsbD_shiftLeft, bgetLsbD_zero, h, decide_true, Bool.not_true,
        Bool.and_false, Bool.false_and]
    rw [e, mul_zero_left]; rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [mul_shr4 _ _ (shiftLeft_low_clear X n (by omega)), ← mul_xor_left,
      horner_step X n (by omega)]

/-- Horner's rule four coefficients at a time: start from zero, and for
    `k = 0 … 31` multiply by `x^4` and add `nibPoly (nibbleAt X k) • Y`, the
    highest degrees first. -/
theorem mul_horner (X Y : Block) :
    mul X Y = (List.range 32).foldl (fun Z k => dblN 4 Z ^^^ mul (nibPoly (nibbleAt X k)) Y) 0 := by
  rw [horner_inv X Y 32 (Nat.le_refl _), show 4 * (32 - 32) = 0 from rfl, BitVec.shiftLeft_zero]

/-! ## `GCM-AD` opens what `GCM-AE` sealed

  `GCTR_K(ICB, X)` is `X` XORed with a keystream that depends on `ICB` and on
  the number of blocks of `X` only (`gctr_eq`), so applying it twice gives
  `X` back (`gctr_gctr`); and the tag `GCM-AD` recomputes from the
  ciphertext is the one `GCM-AE` computed from it (`gcmAD_gcmAE`). The block
  cipher is any function giving sixteen bytes. -/

/-- The keystream of `k` blocks from `ICB`: `CIPH_K(CB_1) ‖ … ‖ CIPH_K(CB_k)`,
    with the counter block that comes next. -/
def ctrStream (ciph : List UInt8 → List UInt8) (ICB : Block) (k : Nat) : Block × List UInt8 :=
  (List.range k).foldl (fun (st : Block × List UInt8) _ => (inc32 st.1, st.2 ++ ciph (ofBlock st.1)))
    (ICB, [])

theorem ctrStream_succ (ciph : List UInt8 → List UInt8) (ICB : Block) (k : Nat) :
    ctrStream ciph ICB (k + 1)
      = (inc32 (ctrStream ciph ICB k).1,
         (ctrStream ciph ICB k).2 ++ ciph (ofBlock (ctrStream ciph ICB k).1)) := by
  simp only [ctrStream, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem ctrStream_length (ciph : List UInt8 → List UInt8) (hc : ∀ b, (ciph b).length = 16)
    (ICB : Block) (k : Nat) : (ctrStream ciph ICB k).2.length = 16 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ctrStream_succ, List.length_append, ih, hc]
    omega

/-- The first `k` steps of `GCTR`'s loop: the counter after `k` blocks, and
    the first `16 k` bytes of `X` XORed with the keystream. -/
theorem gctr_fold (ciph : List UInt8 → List UInt8) (hc : ∀ b, (ciph b).length = 16) (ICB : Block)
    (X : List UInt8) (k : Nat) (hk : 16 * k ≤ X.length + 16) :
    (List.range k).foldl
      (fun (st : Block × List UInt8) i =>
        (inc32 st.1,
         st.2 ++ List.zipWith (· ^^^ ·) ((X.drop (16 * i)).take 16) (ciph (ofBlock st.1))))
      (ICB, [])
      = ((ctrStream ciph ICB k).1,
         List.zipWith (· ^^^ ·) (X.take (16 * k)) (ctrStream ciph ICB k).2) := by
  induction k with
  | zero => simp [ctrStream]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ctrStream_succ, show 16 * (k + 1) = 16 * k + 16 by omega, List.take_add,
      List.zipWith_append (by rw [List.length_take, ctrStream_length ciph hc]; omega)]

/-- `GCTR_K(ICB, X)` is `X` XORed with the keystream of its blocks. -/
theorem gctr_eq (ciph : List UInt8 → List UInt8) (hc : ∀ b, (ciph b).length = 16) (ICB : Block)
    (X : List UInt8) :
    gctr ciph ICB X
      = List.zipWith (· ^^^ ·) X (ctrStream ciph ICB ((X.length + 15) / 16)).2 := by
  unfold gctr
  rw [gctr_fold ciph hc ICB X _ (by omega), List.take_of_length_le (by omega)]

theorem gctr_length (ciph : List UInt8 → List UInt8) (hc : ∀ b, (ciph b).length = 16) (ICB : Block)
    (X : List UInt8) : (gctr ciph ICB X).length = X.length := by
  rw [gctr_eq ciph hc, List.length_zipWith, ctrStream_length ciph hc]
  omega

/-- XORing twice with a key at least as long. -/
theorem zipWith_xor_xor : ∀ (X K : List UInt8), X.length ≤ K.length →
    List.zipWith (· ^^^ ·) (List.zipWith (· ^^^ ·) X K) K = X
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | x :: X, k :: K, h => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at h
    simp only [List.zipWith_cons_cons, UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero,
      zipWith_xor_xor X K h]

/-- `GCTR_K(ICB, ·)` is its own inverse. -/
theorem gctr_gctr (ciph : List UInt8 → List UInt8) (hc : ∀ b, (ciph b).length = 16) (ICB : Block)
    (X : List UInt8) : gctr ciph ICB (gctr ciph ICB X) = X := by
  have hl := gctr_length ciph hc ICB X
  rw [gctr_eq ciph hc ICB (gctr ciph ICB X), hl, gctr_eq ciph hc ICB X]
  apply zipWith_xor_xor
  rw [ctrStream_length ciph hc]
  omega

theorem ofBlock_len (x : Block) : (ofBlock x).length = 16 := by
  simp [ofBlock]

/-- **`GCM-AD` opens what `GCM-AE` sealed**: for a tag of `ts ≤ 16` bytes,
    `GCM-AD_K(IV, C, A, T)` of `(C, T) = GCM-AE_K(IV, P, A)` is `P`. -/
theorem gcmAD_gcmAE (ciph : List UInt8 → List UInt8) (hc : ∀ b, (ciph b).length = 16)
    (IV P A : List UInt8) (ts : Nat) (hts : ts ≤ 16) :
    gcmAD ciph IV (gcmAE ciph IV P A (8 * ts)).1 A (gcmAE ciph IV P A (8 * ts)).2 (8 * ts)
      = some P := by
  have h8 : 8 * ts / 8 = ts := by omega
  have hT : 8 * (List.take ts (gctr ciph (j0 (toBlock (ciph (List.replicate 16 0))) IV)
      (ofBlock (authBlock (toBlock (ciph (List.replicate 16 0))) A
        (gctr ciph (inc32 (j0 (toBlock (ciph (List.replicate 16 0))) IV)) P))))).length = 8 * ts := by
    rw [List.length_take, gctr_length ciph hc, ofBlock_len]
    omega
  simp only [gcmAD, gcmAE, h8, hT, ne_eq, not_true_eq_false, ite_false, ite_true]
  rw [gctr_gctr ciph hc]

end Go.Spec.GCM
