import GoFips140Lean.Gate.GcmBody
import GoFips140Lean.Spec.GCMField
import GoFips140Lean.Compose.FramePtr

namespace Go.Gate.GcmField

open Go Go.Compose Go.Gate.GcmBody
open Go.Phase2.GCM (gcmProg)
open Go.Spec.GCM (Block vstep mul dblN nibPoly nibbleAt redVal)

set_option autoImplicit false

/-! ## Field elements and the references -/

/-- Go's `gcmFieldElement`: `(low, high)`. -/
abbrev FE := UInt64 × UInt64

/-- A field element as the evaluator holds it. -/
def feVal (x : FE) : GoValue := .strct [("low", .u64 x.1), ("high", .u64 x.2)]

/-- The standard's block of a field element: `low`, then `high`. -/
def feBlock (x : FE) : Spec.GCM.Block := x.1.toBitVec ++ x.2.toBitVec

/-- `ghashDouble`: shift right by one, `0xe1` into the top byte of `low` when
    the bit shifted out of `high` was set. -/
def dblRef (x : FE) : FE :=
  if x.2 &&& 1 == 1 then ((x.1 >>> 1) ^^^ 0xe100000000000000, (x.2 >>> 1) ||| (x.1 <<< 63))
  else (x.1 >>> 1, (x.2 >>> 1) ||| (x.1 <<< 63))

/-- One iteration of ghashMul's inner loop on `(z, word)`. -/
def nibStep (tab : List FE) (zw : FE × UInt64) : FE × UInt64 :=
  (((zw.1.1 >>> 4) ^^^ ((redTable.getD (zw.1.2 &&& 15).toNat 0).toUInt64 <<< 48)
      ^^^ (tab.getD (zw.2 &&& 15).toNat (0, 0)).1,
    ((zw.1.2 >>> 4) ||| (zw.1.1 <<< 60)) ^^^ (tab.getD (zw.2 &&& 15).toNat (0, 0)).2),
   zw.2 >>> 4)

/-- `ghashMul`: sixteen steps over `y.high` from zero, then sixteen over
    `y.low`. -/
def mulRef (tab : List FE) (y : FE) : FE :=
  (Nat.repeat (nibStep tab) 16 ((Nat.repeat (nibStep tab) 16 ((0, 0), y.2)).1, y.1)).1

/-- The four bits of `i` reversed. -/
def rev4 (i : Nat) : Nat := (i % 2) * 8 + (i / 2 % 2) * 4 + (i / 4 % 2) * 2 + i / 8 % 2

/-- The product table of `h`: entry `j` is `h` times the four-bit polynomial
    `nibPoly j`. -/
def ProdTableOK (tab : List FE) (h : FE) : Prop :=
  tab.length = 16 ∧ ∀ j < 16, feBlock (tab.getD j (0, 0)) = Spec.GCM.mul (Spec.GCM.nibPoly j) (feBlock h)

/-! ## Bits of the two words -/

theorem feBlock_xor (a b : FE) : feBlock (a.1 ^^^ b.1, a.2 ^^^ b.2) = feBlock a ^^^ feBlock b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [feBlock, BitVec.getLsbD_append, BitVec.getLsbD_xor, UInt64.toBitVec_xor]
  split <;> rfl

#guard (UInt64.toBitVec 4 % 64) == 4#64
theorem sh4 : (UInt64.toBitVec 4 % 64) = 4#64 := by decide
#guard (UInt64.toBitVec 60 % 64) == 60#64
theorem sh60 : (UInt64.toBitVec 60 % 64) = 60#64 := by decide

theorem t15 (i : Nat) : Nat.testBit 15 i = decide (i < 4) := by
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.testBit_two_pow_sub_one]

theorem b15 (i : Nat) : (15 : Block).getLsbD i = decide (i < 4) := by
  show (BitVec.ofNat 128 15).getLsbD i = _
  rw [BitVec.getLsbD_ofNat, t15]
  by_cases h : i < 4
  · simp [h, show i < 128 by omega]
  · simp [h]

theorem feBlock_shr4 (l h : UInt64) :
    feBlock (l >>> 4, (h >>> 4) ||| (l <<< 60)) = feBlock (l, h) >>> 4 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [feBlock, BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_or]
  rw [sh4, sh60, BitVec.ushiftRight_eq', BitVec.ushiftRight_eq', BitVec.shiftLeft_eq']
  by_cases h1 : i < 64
  · by_cases h2 : i < 60
    · have h3 : 4 + i < 64 := by omega
      simp only [h1, h3, ite_true, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
      simp [h2]
    · have h3 : ¬ 4 + i < 64 := by omega
      simp only [h1, h3, ite_true, ite_false, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_shiftLeft]
      have h5 : (h.toBitVec).getLsbD (4 + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp only [show (4#64).toNat = 4 from rfl, show (60#64).toNat = 60 from rfl]
      rw [h5, show 4 + i - 64 = i - 60 by omega]
      simp [h2]
  · have h3 : ¬ 4 + i < 64 := by omega
    simp only [h1, h3, ite_false, BitVec.getLsbD_ushiftRight]
    rw [show 4 + i - 64 = 4 + (i - 64) by omega]
    simp

theorem feBlock_and15 (l h : UInt64) :
    feBlock (l, h) &&& 15 = BitVec.ofNat 128 (h &&& 15).toNat := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [feBlock, BitVec.getLsbD_and, BitVec.getLsbD_append, BitVec.getLsbD_ofNat,
    UInt64.toNat_and, show (15 : UInt64).toNat = 15 from rfl, Nat.testBit_and, t15, b15]
  by_cases h4 : i < 4
  · have h64 : i < 64 := by omega
    simp only [h4, h64, hi, ite_true, decide_true, Bool.true_and, Bool.and_true]
    rw [← BitVec.testBit_toNat, UInt64.toNat_toBitVec]
  · simp [h4]

theorem split15 (V : Block) : V = ((V >>> 4) <<< 4) ^^^ (V &&& 15) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, b15]
  by_cases h4 : i < 4
  · simp [h4, hi]
  · rw [show 4 + (i - 4) = i by omega]
    cases V.getLsbD i <;> simp [h4, hi]

theorem clear15_and (V : Block) : ((V >>> 4) <<< 4) &&& 15 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, b15]
  by_cases h4 : i < 4 <;> simp [h4]

theorem clear15_shr (V : Block) : ((V >>> 4) <<< 4) >>> 4 = V >>> 4 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  rw [show 4 + i - 4 = i + 0 by omega]
  by_cases h : 4 + i < 128
  · simp [Nat.add_comm]
    intro _; omega
  · rw [BitVec.getLsbD_of_ge V (4 + i) (by omega)]
    simp [h]

#guard decide (∀ m : Nat, m < 16 →
  feBlock ((redTable.getD m 0).toUInt64 <<< 48, 0) = BitVec.ofNat 128 (redVal m <<< 112))
theorem redTable_redVal : ∀ m < 16,
    feBlock ((redTable.getD m 0).toUInt64 <<< 48, 0) = BitVec.ofNat 128 (redVal m <<< 112) := by
  decide

theorem nib_low (a b : Nat) (k : Nat) (hk : k < 16) :
    ((a <<< 64 ||| b) >>> (4 * k)) % 16 = (b >>> (4 * k)) % 16 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h4 : i < 4
  · have : ¬ 64 ≤ 4 * k + i := by omega
    simp [h4, this]
  · simp [h4]

theorem nib_high (a b : Nat) (hb : b < 2 ^ 64) (k : Nat) :
    ((a <<< 64 ||| b) >>> (4 * (16 + k))) % 16 = (a >>> (4 * k)) % 16 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h4 : i < 4
  · have h1 : 64 ≤ 4 * (16 + k) + i := by omega
    have h2 : b.testBit (4 * (16 + k) + i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [show 4 * (16 + k) + i - 64 = 4 * k + i by omega]
    simp [h4, h1, h2]
  · simp [h4]



/-! ## Doubling -/

#guard Spec.GCM.R == (0xe100000000000000#64 ++ 0#64)
theorem R_eq : Spec.GCM.R = 0xe100000000000000#64 ++ 0#64 := by decide

theorem and1_eq (h : UInt64) : (h &&& 1 = 1) ↔ h.toBitVec.getLsbD 0 = true := by
  constructor
  · intro e
    have := congrArg (fun x : UInt64 => x.toBitVec.getLsbD 0) e
    simpa using this
  · intro e
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt64.toBitVec_and]
    by_cases h0 : i = 0
    · subst h0; simp [e]
    · simp [BitVec.getLsbD_one, h0]

#guard (UInt64.toBitVec 1 % 64) == 1#64
theorem sh1 : (UInt64.toBitVec 1 % 64) = 1#64 := by decide
#guard (UInt64.toBitVec 63 % 64) == 63#64
theorem sh63 : (UInt64.toBitVec 63 % 64) = 63#64 := by decide

theorem dbl_bits (lo hi : UInt64) (c : BitVec 64) (i : Nat) (hi128 : i < 128) :
    (if i < 64 then
        (hi.toBitVec >>> (UInt64.toBitVec 1 % 64)).getLsbD i
          || (lo.toBitVec <<< (UInt64.toBitVec 63 % 64)).getLsbD i
      else (lo.toBitVec >>> (UInt64.toBitVec 1 % 64)).getLsbD (i - 64) ^^ c.getLsbD (i - 64))
      = ((if 1 + i < 64 then hi.toBitVec.getLsbD (1 + i) else lo.toBitVec.getLsbD (1 + i - 64)) ^^
          if i < 64 then (0#64).getLsbD i else c.getLsbD (i - 64)) := by
  rw [sh1, sh63, BitVec.ushiftRight_eq', BitVec.ushiftRight_eq', BitVec.shiftLeft_eq']
  by_cases h1 : i < 64
  · by_cases h2 : i < 63
    · have h3 : 1 + i < 64 := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ 1 + i < 64 := by omega
      have hi63 : i = 63 := by omega
      subst hi63
      simp
  · have h3 : ¬ 1 + i < 64 := by omega
    simp only [h1, h3, ite_false, BitVec.getLsbD_ushiftRight]
    rw [show 1 + i - 64 = 1 + (i - 64) by omega]
    simp

theorem dblRef_spec (x : FE) : feBlock (dblRef x) = vstep (feBlock x) := by
  obtain ⟨lo, hi⟩ := x
  have hb : (feBlock (lo, hi)).getLsbD 0 = hi.toBitVec.getLsbD 0 := by
    simp only [feBlock, BitVec.getLsbD_append]; simp
  unfold dblRef vstep
  simp only [hb]
  by_cases hm : hi &&& 1 = 1
  · have hm' := (and1_eq hi).mp hm
    have hq : (hi &&& 1 == 1) = true := by rw [hm]; rfl
    simp only [hq, hm', ite_true]
    rw [R_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi128
    simp only [feBlock, BitVec.getLsbD_append, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      UInt64.toBitVec_xor, UInt64.toBitVec_or, UInt64.toBitVec_shiftRight,
      UInt64.toBitVec_shiftLeft, BitVec.getLsbD_or]
    exact dbl_bits lo hi _ i hi128
  · have hm' : hi.toBitVec.getLsbD 0 = false := by
      cases h : hi.toBitVec.getLsbD 0
      · rfl
      · exact absurd ((and1_eq hi).mpr h) hm
    have hq : (hi &&& 1 == 1) = false := beq_eq_false_iff_ne.mpr hm
    simp only [hq, hm', ite_false, Bool.false_eq_true]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi128
    have := dbl_bits lo hi 0#64 i hi128
    simp only [BitVec.getLsbD_zero, Bool.xor_false, ite_self] at this
    simp only [feBlock, BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight,
      UInt64.toBitVec_or, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_or]
    rw [this]

/-! ## The four-bit step and the product -/

theorem and15_lt (w : UInt64) : (w &&& 15).toNat < 16 := by
  rw [UInt64.toNat_and]
  have := Nat.and_le_right (n := w.toNat) (m := (15 : UInt64).toNat)
  have h15 : (15 : UInt64).toNat = 15 := rfl
  omega

theorem and15_toNat (w : UInt64) : (w &&& 15).toNat = w.toNat % 16 := by
  rw [UInt64.toNat_and, show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem nibStep_spec (tab : List FE) (zw : FE × UInt64) :
    feBlock (nibStep tab zw).1
      = dblN 4 (feBlock zw.1) ^^^ feBlock (tab.getD (zw.2 &&& 15).toNat (0, 0)) := by
  obtain ⟨⟨l, h⟩, w⟩ := zw
  have hm : (h &&& 15).toNat < 16 := and15_lt h
  have hV : dblN 4 (feBlock (l, h))
      = feBlock (l, h) >>> 4 ^^^ BitVec.ofNat 128 (redVal (h &&& 15).toNat <<< 112) := by
    conv => lhs; rw [split15 (feBlock (l, h))]
    rw [Spec.GCM.dblN_xor, Spec.GCM.dbl4_shift _ (clear15_and _), clear15_shr, feBlock_and15,
      Spec.GCM.dbl4_nib _ hm]
  simp only
  rw [hV, ← redTable_redVal _ hm, ← feBlock_shr4, ← feBlock_xor, ← feBlock_xor]
  simp only [nibStep, UInt64.xor_zero]

theorem nibRep_word (tab : List FE) (z : FE) (w : UInt64) (j : Nat) :
    (Nat.repeat (nibStep tab) j (z, w)).2.toNat = w.toNat >>> (4 * j) := by
  induction j with
  | zero => simp [Nat.repeat]
  | succ j ih =>
    show ((Nat.repeat (nibStep tab) j (z, w)).2 >>> 4).toNat = _
    rw [UInt64.toNat_shiftRight, ih, show (4 : UInt64).toNat % 64 = 4 from rfl,
      ← Nat.shiftRight_add, Nat.mul_succ]

theorem nibbleAt_lt (X : Block) (k : Nat) : nibbleAt X k < 16 := Nat.mod_lt _ (by omega)

theorem nibRep_fold (tab : List FE) (h : FE) (ht : ProdTableOK tab h) (X : Block) (off : Nat)
    (z : FE) (w : UInt64)
    (hX : ∀ k < 16, (w.toNat >>> (4 * k)) % 16 = nibbleAt X (off + k)) :
    ∀ j ≤ 16, feBlock (Nat.repeat (nibStep tab) j (z, w)).1
      = (List.range j).foldl
          (fun Z k => dblN 4 Z ^^^ mul (nibPoly (nibbleAt X (off + k))) (feBlock h)) (feBlock z) := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ, List.foldl_append, ← ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    show feBlock (nibStep tab (Nat.repeat (nibStep tab) j (z, w))).1 = _
    have hw : ((Nat.repeat (nibStep tab) j (z, w)).2 &&& 15).toNat = nibbleAt X (off + j) := by
      rw [and15_toNat, nibRep_word, hX j (by omega)]
    rw [nibStep_spec, hw, ht.2 _ (nibbleAt_lt X _)]

theorem nibbleAt_low (y : FE) (k : Nat) (hk : k < 16) :
    (y.2.toNat >>> (4 * k)) % 16 = nibbleAt (feBlock y) (0 + k) := by
  rw [Nat.zero_add, nibbleAt, BitVec.toNat_ushiftRight, feBlock, BitVec.toNat_append,
    UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, nib_low _ _ _ hk]

theorem nibbleAt_high (y : FE) (k : Nat) :
    (y.1.toNat >>> (4 * k)) % 16 = nibbleAt (feBlock y) (16 + k) := by
  rw [nibbleAt, BitVec.toNat_ushiftRight, feBlock, BitVec.toNat_append,
    UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, nib_high _ _ (UInt64.toNat_lt _)]

#guard feBlock (0, 0) == 0
theorem feBlock_zero : feBlock (0, 0) = 0 := by decide

theorem mulRef_spec (tab : List FE) (h y : FE) (ht : ProdTableOK tab h) :
    feBlock (mulRef tab y) = mul (feBlock y) (feBlock h) := by
  have h1 := nibRep_fold tab h ht (feBlock y) 0 (0, 0) y.2 (nibbleAt_low y) 16 (Nat.le_refl _)
  have h2 := nibRep_fold tab h ht (feBlock y) 16 (Nat.repeat (nibStep tab) 16 ((0, 0), y.2)).1 y.1
    (fun k _ => nibbleAt_high y k) 16 (Nat.le_refl _)
  have hr : List.range 32 = List.range 16 ++ (List.range 16).map (16 + ·) := by
    rw [show (32 : Nat) = 16 + 16 from rfl, List.range_add]
  unfold mulRef
  rw [h2, h1, Spec.GCM.mul_horner, hr, List.foldl_append, List.foldl_map, feBlock_zero]
  simp only [Nat.zero_add]


/-! ## A location seen from a callee -/

open Go.Gate.Sha512Put (bind_eq_some_inv)

/-- A location the caller reads reads the same from its callee, whose
    frames are the caller's with the caller's environment on top. -/
theorem readLoc_caller (e E : List (String × GoValue)) (s : Store)
    (fs : List (List (String × GoValue))) (hp : List GoValue) (g : List (String × Nat))
    (l : Loc) (v : GoValue) (h : readLoc (mkSt e s fs hp g) l = some v) :
    readLoc (mkSt E s (fs ++ [e]) hp g) l = some v := by
  cases l with
  | heap c q => exact h
  | frame p =>
    simp only [readLoc, readPtr, frameEnv, mkSt] at h ⊢
    by_cases hk : p.frame = fs.length
    · simp only [hk, ite_true] at h
      have hk' : p.frame ≠ (fs ++ [e]).length := by simp; omega
      simp only [hk', ite_false]
      rw [hk, show fs.length = fs.length + 0 from rfl, nth?_append_right]
      exact h
    · simp only [hk, ite_false] at h
      obtain ⟨fr, h1, h2⟩ := bind_eq_some_inv h
      have hlt := nth?_lt _ _ _ h1
      have hk' : p.frame ≠ (fs ++ [e]).length := by simp; omega
      simp only [hk', ite_false]
      rw [nth?_append_left _ _ _ hlt, h1]
      exact h2

/-- A write the caller could make, made from its callee: when the callee
    returns, the caller sees the state the write would have given it. -/
theorem writeLoc_caller (e E : List (String × GoValue)) (s : Store)
    (fs : List (List (String × GoValue))) (hp : List GoValue) (g : List (String × Nat))
    (l : Loc) (v : GoValue) (st' : State) (h : writeLoc (mkSt e s fs hp g) l v = some st') :
    ∃ e' fs' hp', st' = mkSt e' s fs' hp' g ∧ fs'.length = fs.length ∧
      writeLoc (mkSt E s (fs ++ [e]) hp g) l v = some (mkSt E s (fs' ++ [e']) hp' g) := by
  cases l with
  | heap c q =>
    simp only [writeLoc, mkSt] at h ⊢
    obtain ⟨w0, h1, h⟩ := bind_eq_some_inv h
    obtain ⟨w, h2, h⟩ := bind_eq_some_inv h
    obtain ⟨hp', h3, h⟩ := bind_eq_some_inv h
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨e, fs, hp', rfl, rfl, ?_⟩
    simp [h1, h2, h3]
  | frame p =>
    simp only [writeLoc, writePtr, mkSt] at h ⊢
    by_cases hk : p.frame = fs.length
    · simp only [hk, ite_true] at h
      obtain ⟨env', h1, h⟩ := bind_eq_some_inv h
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨env', fs, hp, rfl, rfl, ?_⟩
      have hk' : p.frame ≠ (fs ++ [e]).length := by simp; omega
      have hn : nth? (fs ++ [e]) p.frame = some e := by
        rw [hk, show fs.length = fs.length + 0 from rfl, nth?_append_right]; rfl
      have hs : setNth? (fs ++ [e]) p.frame env' = some (fs ++ [env']) := by
        rw [hk, show fs.length = fs.length + 0 from rfl, setNth?_append_right]; rfl
      have hk2 : ¬ p.frame = fs.length + 1 := by omega
      simp [hk2, hn, h1, hs]
    · simp only [hk, ite_false] at h
      obtain ⟨fr, h1, h⟩ := bind_eq_some_inv h
      obtain ⟨fr', h2, h⟩ := bind_eq_some_inv h
      obtain ⟨fs', h3, h⟩ := bind_eq_some_inv h
      simp only [Option.some.injEq] at h
      subst h
      have hlt := nth?_lt _ _ _ h1
      refine ⟨e, fs', hp, rfl, setNth?_length _ _ _ _ h3, ?_⟩
      have hk' : p.frame ≠ (fs ++ [e]).length := by simp; omega
      have hk2 : ¬ p.frame = fs.length + 1 := by omega
      simp [hk2, nth?_append_left _ _ _ hlt, h1, h2, setNth?_append_left [e] _ _ _ _ h3]

/-! ## reverseBits -/

#guard decide (1 < 2 ^ 64)
theorem lt1 : 1 < 2 ^ 64 := by decide
#guard decide (2 < 2 ^ 64)
theorem lt2 : 2 < 2 ^ 64 := by decide
#guard decide (4 < 2 ^ 64)
theorem lt4 : 4 < 2 ^ 64 := by decide
#guard decide (48 < 2 ^ 64)
theorem lt48 : 48 < 2 ^ 64 := by decide
#guard decide (60 < 2 ^ 64)
theorem lt60 : 60 < 2 ^ 64 := by decide
#guard decide (63 < 2 ^ 64)
theorem lt63 : 63 < 2 ^ 64 := by decide


def rbA (v : Int64) : Int64 :=
  ((v <<< Int64.ofNat 2) &&& Int64.ofNat 12) ||| ((v >>> Int64.ofNat 2) &&& Int64.ofNat 3)
def rbB (v : Int64) : Int64 :=
  ((v <<< Int64.ofNat 1) &&& Int64.ofNat 10) ||| ((v >>> Int64.ofNat 1) &&& Int64.ofNat 5)

#guard decide (∀ i : Nat, i < 16 → rbB (rbA (Int64.ofNat i)) = Int64.ofNat (rev4 i))
theorem rb_rev : ∀ i < 16, rbB (rbA (Int64.ofNat i)) = Int64.ofNat (rev4 i) := by decide


theorem reverseBits_call (n : Nat) (st : State) (i : Nat) (hi : i < 16) :
    invoke gcmProg (callWith gcmProg n) "reverseBits" [.i64 (Int64.ofNat i)] st
      = .ok (some (.i64 (Int64.ofNat (rev4 i))), st) := by
  have h1 : evalExpr (mkSt [("i", .i64 (Int64.ofNat i))] st.store (st.frames ++ [st.env]) st.heap
      st.globals) (.bin .or (.bin .and (.bin .shl (.var "i") (.lit 2)) (.lit 12))
        (.bin .and (.bin .shr (.var "i") (.lit 2)) (.lit 3)))
      = some (.i64 (rbA (Int64.ofNat i))) := by
    rw [evalExpr_bin_plain _ .or _ _ rfl rfl nofun nofun, evalExpr_bin_litr _ .and _ 12 rfl nofun nofun,
      evalExpr_bin_litr _ .and _ 3 rfl nofun nofun, rd_shl_lit _ _ 2 lt2, rd_shr_lit _ _ 2 lt2]
    rfl
  have h2 : evalExpr (mkSt [("i", .i64 (rbA (Int64.ofNat i)))] st.store (st.frames ++ [st.env])
      st.heap st.globals) (.bin .or (.bin .and (.bin .shl (.var "i") (.lit 1)) (.lit 10))
        (.bin .and (.bin .shr (.var "i") (.lit 1)) (.lit 5)))
      = some (.i64 (rbB (rbA (Int64.ofNat i)))) := by
    rw [evalExpr_bin_plain _ .or _ _ rfl rfl nofun nofun, evalExpr_bin_litr _ .and _ 10 rfl nofun nofun,
      evalExpr_bin_litr _ .and _ 5 rfl nofun nofun, rd_shl_lit _ _ 1 lt1, rd_shr_lit _ _ 1 lt1]
    rfl
  have h3 : evalExpr (mkSt [("i", .i64 (rbB (rbA (Int64.ofNat i))))] st.store
      (st.frames ++ [st.env]) st.heap st.globals) (.var "i")
      = some (.i64 (rbB (rbA (Int64.ofNat i)))) := rfl
  have hb := invoke_S gcmProg (callWith gcmProg n) "reverseBits" _ [.i64 (Int64.ofNat i)] st _
    [("i", .i64 (Int64.ofNat i))] [("i", .i64 (rbB (rbA (Int64.ofNat i))))] st.heap
    lookup_reverseBits reverseBits_distinct rfl
    (evalStmts_of_returned _ _ _ _ _ _ (by
      rw [show ({ params := reverseBitsParams, body := reverseBitsBody } : GoFunc).body
          = reverseBitsBody from rfl, reverseBitsBody,
        evalStmtList_cons _ _ _ _ _ _ (assign_S "i" _ _ _ _ _ h1 rfl rfl),
        evalStmtList_cons _ _ _ _ _ _ (assign_S "i" _ _ _ _ _ h2 rfl rfl)]
      exact evalStmtList_cons_ret _ _ _ _ _ _ _ (ret_S _ _ _ _ h3 rfl)))
  rw [rb_rev i hi] at hb
  exact hb


/-! ## ghashAdd, ghashDouble -/

theorem evalExpr_strctLit (st : State) (fs : List (String × GoExpr)) :
    evalExpr st (.strctLit fs) = (evalFields st fs).bind fun vs => some (.strct vs) := by
  simp [evalExpr]

/-- A field of a field element read through a pointer whose location, seen
    from the caller, holds it: the callee's frame sees the same value. -/
theorem rd_fe_ptr (e E : List (String × GoValue)) (s : Store)
    (fs : List (List (String × GoValue))) (hp : List GoValue) (g : List (String × Nat))
    (x f : String) (p : GoValue) (l : Loc) (v : FE) (hx : E.lookup x = some p)
    (hl : ptrLoc p = some l) (hr : readLoc (mkSt e s fs hp g) l = some (feVal v)) :
    evalExpr (mkSt E s (fs ++ [e]) hp g) (.load (.fld (.deref (.var x)) f))
      = [("low", GoValue.u64 v.1), ("high", .u64 v.2)].lookup f :=
  evalExpr_load_fld_ptr _ x f p l _ hx hl (readLoc_caller e E s fs hp g l _ hr)

theorem ghashAdd_call (n : Nat) (st : State) (px py : GoValue) (lx ly : Loc) (x y : FE)
    (hlx : ptrLoc px = some lx) (hly : ptrLoc py = some ly)
    (hx : readLoc st lx = some (feVal x)) (hy : readLoc st ly = some (feVal y)) :
    invoke gcmProg (callWith gcmProg n) "ghashAdd" [px, py] st
      = .ok (some (feVal (x.1 ^^^ y.1, x.2 ^^^ y.2)), st) := by
  let E : List (String × GoValue) := [("x", px), ("y", py)]
  have rx := fun f => rd_fe_ptr st.env E st.store st.frames st.heap st.globals "x" f px lx x rfl hlx hx
  have ry := fun f => rd_fe_ptr st.env E st.store st.frames st.heap st.globals "y" f py ly y rfl hly hy
  have hv : evalExpr (mkSt E st.store (st.frames ++ [st.env]) st.heap st.globals)
      (.strctLit
        [("low", .bin .xor (.load (.fld (.deref (.var "x")) "low"))
          (.load (.fld (.deref (.var "y")) "low"))),
         ("high", .bin .xor (.load (.fld (.deref (.var "x")) "high"))
          (.load (.fld (.deref (.var "y")) "high")))])
      = some (feVal (x.1 ^^^ y.1, x.2 ^^^ y.2)) := by
    have hlo : evalExpr (mkSt E st.store (st.frames ++ [st.env]) st.heap st.globals)
        (.bin .xor (.load (.fld (.deref (.var "x")) "low")) (.load (.fld (.deref (.var "y")) "low")))
        = some (.u64 (x.1 ^^^ y.1)) := by
      rw [evalExpr_bin_plain _ .xor _ _ rfl rfl nofun nofun, rx, ry]; rfl
    have hhi : evalExpr (mkSt E st.store (st.frames ++ [st.env]) st.heap st.globals)
        (.bin .xor (.load (.fld (.deref (.var "x")) "high")) (.load (.fld (.deref (.var "y")) "high")))
        = some (.u64 (x.2 ^^^ y.2)) := by
      rw [evalExpr_bin_plain _ .xor _ _ rfl rfl nofun nofun, rx, ry]; rfl
    rw [evalExpr_strctLit]
    simp only [evalFields, hlo, hhi]
    rfl
  exact invoke_S gcmProg (callWith gcmProg n) "ghashAdd" _ [px, py] st _ E E st.heap
    lookup_ghashAdd ghashAdd_distinct rfl
    (evalStmts_of_returned _ _ _ _ _ _
      (evalStmtList_cons_ret _ _ _ _ _ _ _ (ret_S _ _ _ _ hv rfl)))

theorem ghashDouble_call (n : Nat) (st : State) (p : GoValue) (l : Loc) (x : FE)
    (hl : ptrLoc p = some l) (hr : readLoc st l = some (feVal x)) :
    invoke gcmProg (callWith gcmProg n) "ghashDouble" [p] st
      = .ok (some (feVal (dblRef x)), st) := by
  have rx := fun E f (h : List.lookup "x" E = some p) =>
    rd_fe_ptr st.env E st.store st.frames st.heap st.globals "x" f p l x h hl hr
  let F := st.frames ++ [st.env]
  let hs := st.heap
  let S := st.store
  let G := st.globals
  let H := (x.2 >>> 1) ||| (x.1 <<< 63)
  let b := (x.2 &&& 1 == 1)
  let E1 : List (String × GoValue) := [("double", feVal (0, 0)), ("x", p)]
  let E2 : List (String × GoValue) := ("msbSet", .bool b) :: E1
  let E3 : List (String × GoValue) := [("msbSet", .bool b), ("double", feVal (0, x.2 >>> 1)), ("x", p)]
  let E4 : List (String × GoValue) := [("msbSet", .bool b), ("double", feVal (0, H)), ("x", p)]
  let E5 : List (String × GoValue) := [("msbSet", .bool b), ("double", feVal (x.1 >>> 1, H)), ("x", p)]
  let E6 : List (String × GoValue) := [("msbSet", .bool b), ("double", feVal (dblRef x)), ("x", p)]
  have s1 : evalStmt (mkSt [("x", p)] S F hs G) (.varDecl "double" feT) (callWith gcmProg n)
      defaultLoopFuel = .ok (mkSt E1 S F hs G, .fallthrough) := varDecl_S _ _ _ _ _ rfl
  have s2 : evalStmt (mkSt E1 S F hs G)
      (.define "msbSet"
        (.bin .eq (.bin .and (.load (.fld (.deref (.var "x")) "high")) (.lit 1)) (.lit 1)))
      (callWith gcmProg n) defaultLoopFuel = .ok (mkSt E2 S F hs G, .fallthrough) := by
    refine define_val_S _ _ _ _ _ ?_ rfl
    rw [evalExpr_bin_litr _ .eq _ 1 rfl nofun nofun, evalExpr_bin_litr _ .and _ 1 rfl nofun nofun,
      rx E1 "high" rfl]
    rfl
  have s3 : evalStmt (mkSt E2 S F hs G)
      (.store (.fld (.var "double") "high") (.bin .shr (.load (.fld (.deref (.var "x")) "high")) (.lit 1)))
      (callWith gcmProg n) defaultLoopFuel = .ok (mkSt E3 S F hs G, .fallthrough) := by
    refine store_local_fld_S _ _ _ _ _ _ _ _ _ (.u64 (x.2 >>> 1)) _ _ ?_ rfl rfl
    rw [rd_shr_lit _ _ 1 lt1, rx E2 "high" rfl]
    rfl
  have s4 : evalStmt (mkSt E3 S F hs G)
      (.store (.fld (.var "double") "high")
        (.bin .or (.load (.fld (.var "double") "high"))
          (.bin .shl (.load (.fld (.deref (.var "x")) "low")) (.lit 63))))
      (callWith gcmProg n) defaultLoopFuel = .ok (mkSt E4 S F hs G, .fallthrough) := by
    refine store_local_fld_S _ _ _ _ _ _ _ _ _ (.u64 H) _ _ ?_ rfl rfl
    rw [evalExpr_bin_plain _ .or _ _ rfl rfl nofun nofun, rd_local_fld, rd_shl_lit _ _ 63 lt63,
      rx E3 "low" rfl]
    rfl
  have s5 : evalStmt (mkSt E4 S F hs G)
      (.store (.fld (.var "double") "low") (.bin .shr (.load (.fld (.deref (.var "x")) "low")) (.lit 1)))
      (callWith gcmProg n) defaultLoopFuel = .ok (mkSt E5 S F hs G, .fallthrough) := by
    refine store_local_fld_S _ _ _ _ _ _ _ _ _ (.u64 (x.1 >>> 1)) _ _ ?_ rfl rfl
    rw [rd_shr_lit _ _ 1 lt1, rx E4 "low" rfl]
    rfl
  have s6 : evalStmt (mkSt E5 S F hs G)
      (.ifElse (.var "msbSet")
        [.store (.fld (.var "double") "low")
          (.bin .xor (.load (.fld (.var "double") "low")) (.lit 16212958658533785600))] [])
      (callWith gcmProg n) defaultLoopFuel = .ok (mkSt E6 S F hs G, .fallthrough) := by
    cases hb : b
    · have e6 : E6 = E5 := by
        simp only [E6, E5, dblRef]
        rw [show (x.2 &&& 1 == 1) = false from hb]
        rfl
      rw [e6]
      exact ifElse_false_S _ _ _ E5 _ _ _ _ (by simp [E5, evalExpr, mkSt, hb]) (evalStmtList_nil _ _ _)
    · have e6 : dblRef x = ((x.1 >>> 1) ^^^ 16212958658533785600, H) := by
        simp only [dblRef]
        rw [show (x.2 &&& 1 == 1) = true from hb]
        rfl
      have hst : evalStmt (mkSt E5 S F hs G)
          (.store (.fld (.var "double") "low")
            (.bin .xor (.load (.fld (.var "double") "low")) (.lit 16212958658533785600)))
          (callWith gcmProg n) defaultLoopFuel = .ok (mkSt E6 S F hs G, .fallthrough) := by
        refine store_local_fld_S _ _ _ _ _ _ _ _ _ (.u64 ((x.1 >>> 1) ^^^ 16212958658533785600)) _ _
          ?_ rfl ?_
        · rw [evalExpr_bin_litr _ .xor _ _ rfl nofun nofun, rd_local_fld]
          rfl
        · simp only [E6, e6]; rfl
      exact ifElse_true_S _ _ _ E6 _ _ _ _ (by simp [E5, evalExpr, mkSt, hb])
        ((evalStmtList_cons _ _ _ _ _ _ hst).trans (evalStmtList_nil _ _ _))
  have s7 : evalStmt (mkSt E6 S F hs G) (.ret (.var "double")) (callWith gcmProg n) defaultLoopFuel
      = .ok (mkSt E6 S F hs G, .returned (some (feVal (dblRef x)))) := ret_S _ _ _ _ rfl rfl
  exact invoke_S gcmProg (callWith gcmProg n) "ghashDouble" _ [p] st _ [("x", p)] E6 st.heap
    lookup_ghashDouble ghashDouble_distinct rfl
    (evalStmts_of_returned _ _ _ _ _ _ (by
      rw [show ({ params := fePtrParams, body := ghashDoubleBody } : GoFunc).body
          = ghashDoubleBody from rfl, ghashDoubleBody,
        evalStmtList_cons _ _ _ _ _ _ s1, evalStmtList_cons _ _ _ _ _ _ s2,
        evalStmtList_cons _ _ _ _ _ _ s3, evalStmtList_cons _ _ _ _ _ _ s4,
        evalStmtList_cons _ _ _ _ _ _ s5, evalStmtList_cons _ _ _ _ _ _ s6]
      exact evalStmtList_cons_ret _ _ _ _ _ _ _ s7))


/-! ## ghashMul -/

/-- `(*x)[k]` for `x` a heap pointer to an array at any path of its cell. -/
theorem evalExpr_load_deref_idx_at (st : State) (x : String) (c : Nat) (q : List Step)
    (es : List GoValue) (k : GoExpr) (n : Nat) (hx : st.env.lookup x = some (.hptr c q))
    (hc : readPath (.arr st.heap) (.idx c :: q) = some (.arr es))
    (hk : natOperand k (evalExpr st k) = some n) :
    evalExpr st (.load (.idx (.deref (.var x)) k)) = nth? es n := by
  rw [readPath_arr] at hc
  obtain ⟨cell, h1, h2⟩ := bind_eq_some_inv hc
  simp only [evalExpr, resolvePlace, hx, hk, Option.bind_eq_bind, Option.bind_some, Loc.push,
    readLoc, h1, readPath_append, h2, readPath_arr]
  cases nth? es n <;> rfl

/-- ghashMul's environment between inner iterations, without `j`. -/
def oEnv (W : UInt64) (I : Int64) (z : FE) (pt py : GoValue) : List (String × GoValue) :=
  [("word", .u64 W), ("i", .i64 I), ("z", feVal z), ("productTable", pt), ("y", py)]

/-- With `j` and the bindings `pre` an iteration made. -/
def mEnv (pre : List (String × GoValue)) (J : Int64) (W : UInt64) (I : Int64) (z : FE)
    (pt py : GoValue) : List (String × GoValue) :=
  pre ++ ("j", .i64 J) :: oEnv W I z pt py

/-- The bindings one inner iteration adds. -/
def mPre (tab : List FE) (z : FE) (W : UInt64) : List (String × GoValue) :=
  [("t", feVal (tab.getD (W &&& 15).toNat (0, 0))),
   ("%t1", .u16 (redTable.getD (z.2 &&& 15).toNat 0)), ("%t0", .hptr 12 []),
   ("msw", .u64 (z.2 &&& 15))]

set_option maxRecDepth 100000 in
theorem mulInner_body (s : Store) (fs : List (List (String × GoValue))) (hp : List GoValue)
    (g : List (String × Nat)) (hG : GcmOK hp g) (ct : Nat) (qt : List Step) (tab : List FE)
    (htab : readPath (.arr hp) (.idx ct :: qt) = some (.arr (tab.map feVal)))
    (htl : tab.length = 16) (J : Int64) (W : UInt64) (I : Int64) (z : FE) (py : GoValue)
    (calls : Calls) (fuel : Nat) :
    evalStmtList (mkSt (mEnv [] J W I z (.hptr ct qt) py) s fs hp g) mulInnerBody calls fuel
      = .ok (mkSt (mEnv (mPre tab z W) (J + 4) (nibStep tab (z, W)).2 I (nibStep tab (z, W)).1
          (.hptr ct qt) py) s fs hp g, .fallthrough) := by
  obtain ⟨zl, zh⟩ := z
  have hg : g.lookup "ghashReductionTable" = some 12 := hG.2.2.1
  have h12 : nth? hp 12 = some (.arr (redTable.map .u16)) := hG.2.2.2.2
  have hred : redTable.length = 16 := rfl
  let pt : GoValue := .hptr ct qt
  let m := zh &&& 15
  let r := redTable.getD m.toNat 0
  let nn := (W &&& 15).toNat
  let tq := tab.getD nn (0, 0)
  unfold mulInnerBody
  -- msw := z.high & 0xf
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "msw" _ (.u64 m) calls fuel
    (by rw [evalExpr_bin_litr _ .and _ _ rfl nofun nofun, rd_local_fld]; rfl) rfl)).trans ?_
  -- z.high >>= 4
  refine (evalStmtList_cons _ _ _ _ calls fuel (store_local_fld_S _
    (mEnv [("msw", .u64 m)] J W I (zl, zh >>> 4) pt py)
    _ _ _ _ "z" "high" _ (.u64 (zh >>> 4)) calls fuel
    (by rw [rd_shr_lit _ _ _ lt4, rd_local_fld]; rfl) rfl rfl)).trans ?_
  -- z.high |= z.low << 60
  refine (evalStmtList_cons _ _ _ _ calls fuel (store_local_fld_S _
    (mEnv [("msw", .u64 m)] J W I (zl, (zh >>> 4) ||| (zl <<< 60)) pt py)
    _ _ _ _ "z" "high" _ (.u64 ((zh >>> 4) ||| (zl <<< 60))) calls fuel
    (by rw [evalExpr_bin_plain _ .or _ _ rfl rfl nofun nofun, rd_local_fld, rd_shl_lit _ _ _ lt60,
          rd_local_fld]; rfl) rfl rfl)).trans ?_
  -- z.low >>= 4
  refine (evalStmtList_cons _ _ _ _ calls fuel (store_local_fld_S _
    (mEnv [("msw", .u64 m)] J W I (zl >>> 4, (zh >>> 4) ||| (zl <<< 60)) pt py)
    _ _ _ _ "z" "low" _ (.u64 (zl >>> 4)) calls fuel
    (by rw [rd_shr_lit _ _ _ lt4, rd_local_fld]; rfl) rfl rfl)).trans ?_
  -- %t0 := ghashReductionTable
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t0" "ghashReductionTable" 12
    calls fuel hg)).trans ?_
  -- %t1 := (*%t0)[msw]
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t1" _ (.u16 r) calls fuel
    (by rw [evalExpr_load_deref_idx _ "%t0" 12 _ _ m.toNat rfl h12 (natOperand_u64 _ _ m rfl),
          nth?_map_getD _ _ _ 0 (by rw [hred]; exact and15_lt zh)]) rfl)).trans ?_
  -- z.low ^= uint64(%t1) << 48
  refine (evalStmtList_cons _ _ _ _ calls fuel (store_local_fld_S _
    (mEnv [("%t1", .u16 r), ("%t0", .hptr 12 []), ("msw", .u64 m)] J W I
      ((zl >>> 4) ^^^ (r.toUInt64 <<< 48), (zh >>> 4) ||| (zl <<< 60)) pt py)
    _ _ _ _ "z" "low" _ (.u64 ((zl >>> 4) ^^^ (r.toUInt64 <<< 48))) calls fuel
    (by rw [evalExpr_bin_plain _ .xor _ _ rfl rfl nofun nofun, rd_local_fld, rd_shl_lit _ _ _ lt48]
        rfl) rfl rfl)).trans ?_
  -- t := productTable[word & 0xf]
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "t" _ (feVal tq) calls fuel
    (by rw [evalExpr_load_deref_idx_at _ "productTable" ct qt _ _ nn rfl htab
          (natOperand_u64 _ _ (W &&& 15) rfl),
          nth?_map_getD _ _ _ (0, 0) (by rw [htl]; exact and15_lt W)]) rfl)).trans ?_
  -- z.low ^= t.low
  refine (evalStmtList_cons _ _ _ _ calls fuel (store_local_fld_S _
    (mEnv [("t", feVal tq), ("%t1", .u16 r), ("%t0", .hptr 12 []), ("msw", .u64 m)] J W I
      ((zl >>> 4) ^^^ (r.toUInt64 <<< 48) ^^^ tq.1, (zh >>> 4) ||| (zl <<< 60)) pt py)
    _ _ _ _ "z" "low" _ (.u64 ((zl >>> 4) ^^^ (r.toUInt64 <<< 48) ^^^ tq.1)) calls fuel
    (by rw [evalExpr_bin_plain _ .xor _ _ rfl rfl nofun nofun, rd_local_fld, rd_local_fld]; rfl)
    rfl rfl)).trans ?_
  -- z.high ^= t.high
  refine (evalStmtList_cons _ _ _ _ calls fuel (store_local_fld_S _
    (mEnv [("t", feVal tq), ("%t1", .u16 r), ("%t0", .hptr 12 []), ("msw", .u64 m)] J W I
      ((zl >>> 4) ^^^ (r.toUInt64 <<< 48) ^^^ tq.1, ((zh >>> 4) ||| (zl <<< 60)) ^^^ tq.2) pt py)
    _ _ _ _ "z" "high" _ (.u64 (((zh >>> 4) ||| (zl <<< 60)) ^^^ tq.2)) calls fuel
    (by rw [evalExpr_bin_plain _ .xor _ _ rfl rfl nofun nofun, rd_local_fld, rd_local_fld]; rfl)
    rfl rfl)).trans ?_
  -- word >>= 4
  refine (evalStmtList_cons _ _ _ _ calls fuel (compound_S .shr "word" (.lit 4) (.u64 (W >>> 4))
    (mEnv [("t", feVal tq), ("%t1", .u16 r), ("%t0", .hptr 12 []), ("msw", .u64 m)] J (W >>> 4) I
      ((zl >>> 4) ^^^ (r.toUInt64 <<< 48) ^^^ tq.1, ((zh >>> 4) ||| (zl <<< 60)) ^^^ tq.2) pt py)
    calls fuel rfl rfl)).trans ?_
  -- j += 4
  refine (evalStmtList_cons _ _ _ _ calls fuel (compound_S .add "j" (.lit 4) (.i64 (J + 4))
    (mEnv [("t", feVal tq), ("%t1", .u16 r), ("%t0", .hptr 12 []), ("msw", .u64 m)] (J + 4)
      (W >>> 4) I
      ((zl >>> 4) ^^^ (r.toUInt64 <<< 48) ^^^ tq.1, ((zh >>> 4) ||| (zl <<< 60)) ^^^ tq.2) pt py)
    calls fuel rfl rfl)).trans ?_
  exact evalStmtList_nil _ _ _

#guard decide (∀ j : Nat, j ≤ 16 → decide (Int64.ofNat (4 * j) < Int64.ofNat 64) = decide (j < 16))
theorem j_lt : ∀ j : Nat, j ≤ 16 → decide (Int64.ofNat (4 * j) < Int64.ofNat 64) = decide (j < 16) := by
  decide

/-- ghashMul's inner loop: sixteen four-bit steps. -/
theorem mulInner_loop (s : Store) (fs : List (List (String × GoValue))) (hp : List GoValue)
    (g : List (String × Nat)) (hG : GcmOK hp g) (ct : Nat) (qt : List Step) (tab : List FE)
    (htab : readPath (.arr hp) (.idx ct :: qt) = some (.arr (tab.map feVal)))
    (htl : tab.length = 16) (W : UInt64) (I : Int64) (z : FE) (py : GoValue)
    (calls : Calls) (fuel : Nat) (hfuel : 16 ≤ fuel) :
    evalStmt (mkSt (("j", .i64 (Int64.ofNat 0)) :: oEnv W I z (.hptr ct qt) py) s fs hp g)
        (.forCond (.bin .lt (.var "j") (.lit 64)) mulInnerBody) calls fuel
      = .ok (mkSt (("j", .i64 (Int64.ofNat (4 * 16))) ::
          oEnv (Nat.repeat (nibStep tab) 16 (z, W)).2 I (Nat.repeat (nibStep tab) 16 (z, W)).1
            (.hptr ct qt) py) s fs hp g, .fallthrough) := by
  let P : Nat → State → Prop := fun j st =>
    st = mkSt (mEnv [] (Int64.ofNat (4 * j)) (Nat.repeat (nibStep tab) j (z, W)).2 I
      (Nat.repeat (nibStep tab) j (z, W)).1 (.hptr ct qt) py) s fs hp g
  have hcond : ∀ j st, j ≤ 16 → P j st →
      condOf (.bin .lt (.var "j") (.lit 64)) st = .ok (decide (j < 16)) := by
    intro j st hj hst
    subst hst
    have he : evalExpr (mkSt (mEnv [] (Int64.ofNat (4 * j)) (Nat.repeat (nibStep tab) j (z, W)).2 I
        (Nat.repeat (nibStep tab) j (z, W)).1 (.hptr ct qt) py) s fs hp g)
        (.bin .lt (.var "j") (.lit 64))
        = some (.bool (decide (Int64.ofNat (4 * j) < Int64.ofNat 64))) := by
      rw [evalExpr_bin_litr _ .lt _ 64 rfl nofun nofun]; rfl
    simp only [condOf, he, reqVal, bind, Except.bind, j_lt j hj]
  have hstep : ∀ j st, j < 16 → P j st →
      ∃ st', condStep mulInnerBody calls fuel st = .ok (st', .fallthrough) ∧ P (j + 1) st' := by
    intro j st hj hst
    subst hst
    refine ⟨_, ?_, rfl⟩
    simp only [condStep, mulInner_body s fs hp g hG ct qt tab htab htl, bind, Except.bind]
    rw [show 4 * (j + 1) = 4 * j + 4 by omega, Int64.ofNat_add]
    rfl
  obtain ⟨st', h, hP⟩ := forCond_pure_idx _ (.bin .lt (.var "j") (.lit 64)) mulInnerBody calls fuel
    16 P hcond hstep rfl hfuel
  rw [hP] at h
  exact h


#guard decide (16 ≤ defaultLoopFuel)
theorem fuel16 : 16 ≤ defaultLoopFuel := by decide

/-- One round of ghashMul's outer loop: the word of `y` for round `j`, then
    sixteen four-bit steps on `z`. -/
theorem mulOuter_step (e : List (String × GoValue)) (s : Store)
    (fs : List (List (String × GoValue))) (hp : List GoValue) (g : List (String × Nat))
    (hG : GcmOK hp g) (ct : Nat) (qt : List Step) (tab : List FE)
    (htab : readPath (.arr hp) (.idx ct :: qt) = some (.arr (tab.map feVal)))
    (htl : tab.length = 16) (py : GoValue) (ly : Loc) (y : FE) (hly : ptrLoc py = some ly)
    (hy : readLoc (mkSt e s fs hp g) ly = some (feVal y)) (calls : Calls) (j : Nat) (hj : j < 2)
    (z : FE) :
    loopStepC "i" mulOuterBody calls defaultLoopFuel j
        (mkSt [("z", feVal z), ("productTable", .hptr ct qt), ("y", py)] s (fs ++ [e]) hp g)
      = .ok (mkSt [("z", feVal (Nat.repeat (nibStep tab) 16 (z, if j = 1 then y.1 else y.2)).1),
          ("productTable", .hptr ct qt), ("y", py)] s (fs ++ [e]) hp g, .fallthrough) := by
  let F := fs ++ [e]
  let pt : GoValue := .hptr ct qt
  let I := Int64.ofNat j
  let w := if j = 1 then y.1 else y.2
  let Ei : List (String × GoValue) := [("i", .i64 I), ("z", feVal z), ("productTable", pt), ("y", py)]
  have ry := fun E f (h : List.lookup "y" E = some py) =>
    rd_fe_ptr e E s fs hp g "y" f py ly y h hly hy
  -- word := y.high; if i == 1 { word = y.low }
  have hw : evalStmtList (mkSt Ei s F hp g) (mulOuterBody.take 2) calls defaultLoopFuel
      = .ok (mkSt (("word", .u64 w) :: Ei) s F hp g, .fallthrough) := by
    have hd := define_val_S (e := Ei) (s := s) (fs := F) (hp := hp) (g := g) "word"
      (.load (.fld (.deref (.var "y")) "high")) (.u64 y.2) calls defaultLoopFuel
      (by rw [ry Ei "high" rfl]; rfl) rfl
    rw [show mulOuterBody.take 2 = [.define "word" (.load (.fld (.deref (.var "y")) "high")),
        .ifElse (.bin .eq (.var "i") (.lit 1))
          [.assign "word" (.load (.fld (.deref (.var "y")) "low"))] []] from rfl,
      evalStmtList_cons _ _ _ _ _ _ hd]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [evalStmtList_cons _ _ _ _ _ _ (ifElse_false_S _ _ _ (("word", .u64 y.2) :: Ei) hp
        .fallthrough calls defaultLoopFuel
        (by rw [evalExpr_bin_litr _ .eq _ 1 rfl nofun nofun]; rfl) (evalStmtList_nil _ _ _))]
      exact evalStmtList_nil _ _ _
    · have ha := assign_S (e := ("word", .u64 y.2) :: Ei) (s := s) (fs := F) (hp := hp) (g := g)
        "word" (.load (.fld (.deref (.var "y")) "low")) (.u64 y.1) (("word", .u64 y.1) :: Ei)
        calls defaultLoopFuel (by rw [ry _ "low" rfl]; rfl) rfl rfl
      rw [evalStmtList_cons _ _ _ _ _ _ (ifElse_true_S _ _ _ (("word", .u64 y.1) :: Ei) hp
        .fallthrough calls defaultLoopFuel
        (by rw [evalExpr_bin_litr _ .eq _ 1 rfl nofun nofun]; rfl)
        ((evalStmtList_cons _ _ _ _ _ _ ha).trans (evalStmtList_nil _ _ _)))]
      exact evalStmtList_nil _ _ _
  -- the inner loop, in its scope
  have hi : evalStmt (mkSt (("word", .u64 w) :: Ei) s F hp g) mulInner calls defaultLoopFuel
      = .ok (mkSt (oEnv (Nat.repeat (nibStep tab) 16 (z, w)).2 I
          (Nat.repeat (nibStep tab) 16 (z, w)).1 pt py) s F hp g, .fallthrough) := by
    have hd := define_val_S (e := oEnv w I z pt py) (s := s) (fs := F) (hp := hp) (g := g) "j"
      (.conv .int (.lit 0)) (.i64 (Int64.ofNat 0)) calls defaultLoopFuel rfl rfl
    exact ifElse_true_S _ _ _ _ hp .fallthrough calls defaultLoopFuel rfl
      ((evalStmtList_cons _ _ _ _ _ _ hd).trans
        ((evalStmtList_cons _ _ _ _ _ _
          (mulInner_loop s F hp g hG ct qt tab htab htl w I z py calls defaultLoopFuel fuel16)).trans
          (evalStmtList_nil _ _ _)))
  have hb : evalStmtList (mkSt Ei s F hp g) mulOuterBody calls defaultLoopFuel
      = .ok (mkSt (oEnv (Nat.repeat (nibStep tab) 16 (z, w)).2 I
          (Nat.repeat (nibStep tab) 16 (z, w)).1 pt py) s F hp g, .fallthrough) := by
    rw [show mulOuterBody = mulOuterBody.take 2 ++ [mulInner] from rfl,
      evalStmtList_append_fuel _ _ _ _ _ _ hw, evalStmtList_cons _ _ _ _ _ _ hi]
    exact evalStmtList_nil _ _ _
  simp only [loopStepC]
  erw [hb]
  rfl


theorem ghashMul_call (n : Nat) (st : State) (hG : GcmOK st.heap st.globals) (pt py : GoValue)
    (ct : Nat) (qt : List Step) (ly : Loc) (tab : List FE) (y : FE) (st' : State)
    (hpt : pt = .hptr ct qt)
    (htab : readPath (.arr st.heap) (.idx ct :: qt) = some (.arr (tab.map feVal)))
    (htl : tab.length = 16) (hly : ptrLoc py = some ly) (hy : readLoc st ly = some (feVal y))
    (hw : writeLoc st ly (feVal (mulRef tab y)) = some st') :
    invoke gcmProg (callWith gcmProg n) "ghashMul" [pt, py] st = .ok (none, st') := by
  subst hpt
  let pt : GoValue := .hptr ct qt
  let E0 : List (String × GoValue) := [("productTable", pt), ("y", py)]
  let Ez : List (String × GoValue) := ("z", feVal (mulRef tab y)) :: E0
  obtain ⟨e', fs', hp', rfl, hlen, hw'⟩ :=
    writeLoc_caller st.env Ez st.store st.frames st.heap st.globals ly _ st' hw
  let F := st.frames ++ [st.env]
  let calls := callWith gcmProg n
  let zOut : Nat → FE := fun j =>
    if j = 0 then (0, 0) else if j = 1 then (Nat.repeat (nibStep tab) 16 ((0, 0), y.2)).1
    else mulRef tab y
  let P : Nat → State → Prop := fun j s =>
    s = mkSt (("z", feVal (zOut j)) :: E0) st.store F st.heap st.globals
  have hloop : evalStmt (mkSt (("z", feVal (0, 0)) :: E0) st.store F st.heap st.globals) mulOuter
      calls defaultLoopFuel = .ok (mkSt Ez st.store F st.heap st.globals, .fallthrough) := by
    have hstep : ∀ j s, j < 2 → P j s →
        ∃ s', loopStepC "i" mulOuterBody calls defaultLoopFuel j s = .ok (s', .fallthrough)
          ∧ P (j + 1) s' := by
      intro j s hj hs
      subst hs
      refine ⟨_, mulOuter_step st.env st.store st.frames st.heap st.globals hG ct qt tab htab htl
        py ly y hly hy calls j hj (zOut j), ?_⟩
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
    obtain ⟨s2, h2, hP2⟩ := forCount_exists_idx _ "i" (.conv .int (.lit 2)) mulOuterBody calls
      defaultLoopFuel (.i64 (Int64.ofNat 2)) 2 P mulOuter_safe rfl (i64_small_bound 2 (by omega))
      rfl hstep
    rw [hP2] at h2
    exact h2
  refine invoke_SF gcmProg calls "ghashMul" _ [pt, py] st.env st.store st.frames st.heap st.globals
    none E0 Ez fs' e' hp' lookup_ghashMul ghashMul_distinct rfl ?_ hlen
  refine evalStmts_of_fallthrough _ _ _ _ _ ?_
  rw [show ({ params := ghashMulParams, body := ghashMulBody } : GoFunc).body = ghashMulBody
      from rfl, ghashMulBody,
    evalStmtList_cons _ _ _ _ _ _ (varDecl_S "z" feT (feVal (0, 0)) calls defaultLoopFuel rfl),
    evalStmtList_cons _ _ _ _ _ _ hloop,
    evalStmtList_cons _ _ _ _ _ _ (store_deref_ptr _ _ "y" py ly (.var "z") (feVal (mulRef tab y))
      calls defaultLoopFuel rfl hly rfl rfl hw')]
  exact evalStmtList_nil _ _ _


/-! ## byteorder, eight bytes -/

open Go.Gate.AesDeps (evalExpr_conv_nonlit evalExpr_shl_lit evalExpr_or_nonlit)

/-- `byteorder.BEUint64`'s expression: the big-endian word of the first
    eight bytes. -/
def be64Of (bs : List UInt8) : UInt64 :=
  (bs.getD 7 0).toUInt64 ||| (bs.getD 6 0).toUInt64 <<< 8 ||| (bs.getD 5 0).toUInt64 <<< 16 |||
    (bs.getD 4 0).toUInt64 <<< 24 ||| (bs.getD 3 0).toUInt64 <<< 32 |||
    (bs.getD 2 0).toUInt64 <<< 40 ||| (bs.getD 1 0).toUInt64 <<< 48 ||| (bs.getD 0 0).toUInt64 <<< 56

theorem beUint64_call (n : Nat) (st : State) (c : Nat) (q : List Step) (off len cap : Nat)
    (bs : List UInt8) (hr : readRange st c q off len = some (bs.map .u8)) (h8 : 8 ≤ len) :
    invoke gcmProg (callWith gcmProg n) "byteorder.BEUint64" [.hslice c q off len cap] st
      = .ok (some (.u64 (be64Of bs)), st) := by
  have hbl : bs.length = len := by simpa using Go.Gate.AesDeps.readRange_len hr
  have hidx : ∀ (e' : List (String × GoValue)) (k : Nat),
      e'.lookup "b" = some (.hslice c q off len cap) → k < 8 →
      evalExpr (mkSt e' st.store (st.frames ++ [st.env]) st.heap st.globals)
        (.conv .uint64 (.index (.var "b") (.lit k))) = some (.u64 (bs.getD k 0).toUInt64) := by
    intro e' k hb hk
    have hR : readRange (mkSt e' st.store (st.frames ++ [st.env]) st.heap st.globals) c q off len
        = some (bs.map .u8) := (readRange_of_heap_eq _ st rfl c q off len).trans hr
    rw [evalExpr_conv_nonlit _ _ _ rfl,
      evalExpr_index_hslice_nat _ "b" c q off len cap _ (.lit k) k hb hR
        (by simp [natOperand, litLike]; omega) (by omega),
      nth?_map_getD _ _ _ 0 (by omega)]
    rfl
  let E1 : List (String × GoValue) := [("%t0", .u8 (bs.getD 7 0)), ("b", .hslice c q off len cap)]
  have hdef : evalStmt (mkSt [("b", .hslice c q off len cap)] st.store (st.frames ++ [st.env])
      st.heap st.globals) (.define "%t0" (.index (.var "b") (.lit 7))) (callWith gcmProg n)
      defaultLoopFuel = .ok (mkSt E1 st.store (st.frames ++ [st.env]) st.heap st.globals,
        .fallthrough) := by
    refine define_val_S "%t0" _ _ _ _ ?_ rfl
    have hR : readRange (mkSt [("b", .hslice c q off len cap)] st.store (st.frames ++ [st.env])
        st.heap st.globals) c q off len = some (bs.map .u8) :=
      (readRange_of_heap_eq _ st rfl c q off len).trans hr
    rw [evalExpr_index_hslice_nat _ "b" c q off len cap _ (.lit 7) 7 rfl hR
        (by simp [natOperand, litLike]) (by omega),
      nth?_map_getD _ _ _ 0 (by omega)]
  have hv : evalExpr (mkSt E1 st.store (st.frames ++ [st.env]) st.heap st.globals)
      (.bin .or (.bin .or (.bin .or (.bin .or (.bin .or (.bin .or (.bin .or
        (.conv .uint64 (.index (.var "b") (.lit 7)))
        (.bin .shl (.conv .uint64 (.index (.var "b") (.lit 6))) (.lit 8)))
        (.bin .shl (.conv .uint64 (.index (.var "b") (.lit 5))) (.lit 16)))
        (.bin .shl (.conv .uint64 (.index (.var "b") (.lit 4))) (.lit 24)))
        (.bin .shl (.conv .uint64 (.index (.var "b") (.lit 3))) (.lit 32)))
        (.bin .shl (.conv .uint64 (.index (.var "b") (.lit 2))) (.lit 40)))
        (.bin .shl (.conv .uint64 (.index (.var "b") (.lit 1))) (.lit 48)))
        (.bin .shl (.conv .uint64 (.index (.var "b") (.lit 0))) (.lit 56)))
      = some (.u64 (be64Of bs)) := by
    rw [evalExpr_or_nonlit _ _ _ rfl rfl, evalExpr_or_nonlit _ _ _ rfl rfl,
      evalExpr_or_nonlit _ _ _ rfl rfl, evalExpr_or_nonlit _ _ _ rfl rfl,
      evalExpr_or_nonlit _ _ _ rfl rfl, evalExpr_or_nonlit _ _ _ rfl rfl,
      evalExpr_or_nonlit _ _ _ rfl rfl,
      evalExpr_shl_lit _ _ 56 (by omega), evalExpr_shl_lit _ _ 48 (by omega),
      evalExpr_shl_lit _ _ 40 (by omega), evalExpr_shl_lit _ _ 32 (by omega),
      evalExpr_shl_lit _ _ 24 (by omega), evalExpr_shl_lit _ _ 16 (by omega),
      evalExpr_shl_lit _ _ 8 (by omega),
      hidx _ 0 rfl (by omega), hidx _ 1 rfl (by omega), hidx _ 2 rfl (by omega),
      hidx _ 3 rfl (by omega), hidx _ 4 rfl (by omega), hidx _ 5 rfl (by omega),
      hidx _ 6 rfl (by omega), hidx _ 7 rfl (by omega)]
    rfl
  have hret := ret_S (e := E1) (s := st.store) (fs := st.frames ++ [st.env]) (hp := st.heap)
    (g := st.globals) _ _ (callWith gcmProg n) defaultLoopFuel hv rfl
  exact invoke_S gcmProg (callWith gcmProg n) "byteorder.BEUint64" _ _ st _
    [("b", .hslice c q off len cap)] E1 st.heap lookup_beUint64 beUint64_distinct rfl
    (evalStmts_of_returned _ _ _ _ _ _ (by
      rw [show ({ params := Go.Gate.AesBody.beGetParams, body := beUint64Body } : GoFunc).body = beUint64Body
        from rfl, beUint64Body, evalStmtList_cons _ _ _ _ _ _ hdef]
      exact evalStmtList_cons_ret _ _ _ _ _ _ _ hret))

open Go.Gate.Sha512Put (putStores putStores_run nth_seven sameKindList_u8 modP_heap_of_read)
open Go.Gate.Sha512Deps (beBytes)

theorem bePutUint64_call (n : Nat) (st : State) (c : Nat) (q : List Step) (off len cap : Nat)
    (bs : List UInt8) (v : UInt64)
    (hc : readPath (.arr st.heap) (.idx c :: q) = some (.arr (bs.map .u8)))
    (h8 : 8 ≤ len) (hl : off + len ≤ bs.length) :
    ∃ heap',
      modP (.arr st.heap) (.idx c :: q)
        (fun _ => some (.arr ((bs.take off ++ beBytes v ++ bs.drop (off + 8)).map .u8)))
          = some (.arr heap') ∧
      readPath (.arr heap') (.idx c :: q)
        = some (.arr ((bs.take off ++ beBytes v ++ bs.drop (off + 8)).map .u8)) ∧
      invoke gcmProg (callWith gcmProg n) "byteorder.BEPutUint64"
          [.hslice c q off len cap, .u64 v] st
        = .ok (none, { st with heap := heap' }) := by
  obtain ⟨heap', hh⟩ := modP_heap_of_read st.heap c q _
    (.arr ((bs.take off ++ beBytes v ++ bs.drop (off + 8)).map .u8)) hc
  obtain ⟨a, b, -, hb, hr⟩ := readPath_modP _ _ _ _ hh
  simp only [Option.some.injEq] at hb
  subst hb
  refine ⟨heap', hh, hr, ?_⟩
  rw [readPath_arr] at hc
  obtain ⟨x0, hx0, hq⟩ := bind_eq_some_inv hc
  rcases modP_cons hh with ⟨es, i, x, e1, es', h1, h2, h3, h4, h5, h6⟩ | ⟨_, _, _, _, _, h1, _⟩
  rotate_left
  · cases h1
  cases h1; cases h2; cases h6
  rw [hx0] at h3; cases h3
  let env : List (String × GoValue) := [("b", .hslice c q off len cap), ("v", .u64 v)]
  let st0 : State := { st with env := env, frames := st.frames ++ [st.env] }
  have hr0 : readRange st0 c q off len = some (((bs.map GoValue.u8).drop off).take len) :=
    readRange_eq st0 c q off len x0 _ hx0 hq (by simp; omega)
  have hidx : evalExpr st0 (.index (.var "b") (.lit 7)) = some (.u8 (bs[off + 7]'(by omega))) := by
    rw [evalExpr_index_hslice_nat st0 "b" c q off len cap _ (.lit 7) 7 rfl hr0
      (by simp [natOperand, litLike]) (by omega)]
    exact nth_seven bs off len h8 hl
  have hdef := define_val_eq st0 "%t0" _ _ (callWith gcmProg n) defaultLoopFuel hidx rfl
  let st1 : State := { st0 with env := ("%t0", .u8 (bs[off + 7]'(by omega))) :: st0.env }
  have hw : writeRange c q st1 off ((beBytes v).map .u8) = some { st1 with heap := heap' } := by
    refine writeRange_splice c q _ st1 off x0 (bs.map .u8) e1 heap' hx0 hq ?_ ?_ ?_ h5
    · simp [beBytes]; omega
    · have hk : ((bs.map GoValue.u8).drop off).take ((beBytes v).map GoValue.u8).length
          = ((bs.drop off).take 8).map GoValue.u8 := by
        simp [beBytes, List.map_drop, List.map_take]
      rw [hk]
      exact sameKindList_u8 _ _ (by simp [beBytes]; omega)
    · have hs : (bs.map GoValue.u8).take off ++ (beBytes v).map GoValue.u8 ++
          (bs.map GoValue.u8).drop (off + ((beBytes v).map GoValue.u8).length)
          = (bs.take off ++ beBytes v ++ bs.drop (off + 8)).map GoValue.u8 := by
        simp [beBytes, List.map_take, List.map_drop]
      rw [hs]
      exact h4
  have hst := putStores_run st1 _ st1.env c q off len cap v (callWith gcmProg n)
    defaultLoopFuel rfl rfl rfl h8 hw
  have hb : evalStmts st0 bePutUint64Body (callWith gcmProg n)
      = .ok ({ st1 with heap := heap' }, none) := by
    refine evalStmts_of_fallthrough _ _ _ _ _ ?_
    rw [show bePutUint64Body = .define "%t0" (.index (.var "b") (.lit 7)) :: putStores from rfl,
      evalStmtList_cons _ _ _ _ _ _ hdef]
    exact hst
  exact (invoke_eq gcmProg (callWith gcmProg n) _ { params := bePut64Params, body := bePutUint64Body }
    _ st _ none env lookup_bePutUint64 bePutUint64_distinct rfl hb rfl).trans rfl

/-! ## Checks

  The references against the program run by the evaluator and against the
  standard, on concrete values; and the claim of `ghashMul_call` with `y`
  in a frame below the running one (the state `ghash` → `updateBlocks` →
  `ghashMul` reaches) and with `y` in a heap cell. -/

/-- The field element of sixteen bytes, as `ghash` loads `H` and the blocks. -/
def feOfBytes (b : List UInt8) : FE := (be64Of b, be64Of (b.drop 8))

/-- The product table `ghash` builds for `h`: `table[reverseBits(1)] = h`,
    then for even `i` from 2 to 14 the double of entry `reverseBits(i/2)`
    and that plus `h`. -/
def tableRef (h : FE) : List FE :=
  (List.range 7).foldl (fun t k =>
      let d := dblRef (t.getD (rev4 (k + 1)) (0, 0))
      (t.set (rev4 (2 * (k + 1))) d).set (rev4 (2 * (k + 1) + 1)) (d.1 ^^^ h.1, d.2 ^^^ h.2))
    ((List.replicate 16 ((0, 0) : FE)).set (rev4 1) h)

/-- The cell holding `ghash`'s product table after `ghashRun h inputs`'s call
    (the first cell the call allocates). -/
def ghashTableCell (h : List UInt8) (inputs : List (List UInt8)) : Option GoValue := do
  let st ← Go.Phase2.GCM.startState
  let c := st.heap.length
  let k := inputs.length
  let hdrs := GoValue.arr ((List.range k).zip inputs |>.map fun (i, b) =>
    Go.Phase2.GCM.fullSlice (c + 2 + i) b.length)
  let cells := inputs.map Go.Phase2.AES.byteCell
  let st1 := { st with heap := st.heap ++
    [Go.Phase2.AES.byteCell (List.replicate 16 0), Go.Phase2.AES.byteCell h] ++ cells ++ [hdrs] }
  match runProg gcmProg Go.Phase2.GCM.gcmFuel "ghash"
      [.hptr c [], .hptr (c + 1) [], Go.Phase2.GCM.fullSlice (c + 2 + k) k] st1 with
  | .ok (_, st') => nth? st'.heap st1.heap.length
  | _ => none

/-- The value a field function of one pointer returns, run on a fresh cell. -/
def fieldRaw (f : String) (xs : List FE) : Option GoValue := do
  let st ← Go.Phase2.GCM.startState
  let c := st.heap.length
  let st1 := { st with heap := st.heap ++ xs.map feVal }
  match runProg gcmProg Go.Phase2.GCM.gcmFuel f ((List.range xs.length).map fun i => .hptr (c + i) [])
      st1 with
  | .ok (some v, _) => some v
  | _ => none

def chkPairs : List FE :=
  [(0, 0), (0x123456789abcdef, 0xfedcba9876543210), (0x8000000000000001, 1),
   (0xffffffffffffffff, 0xffffffffffffffff), (0, 1)]

-- `dblRef` is `ghashDouble`, on five pairs; the function returns the struct
-- itself, not a named-result wrapper.
#guard chkPairs.all fun p => Go.Phase2.GCM.doubleRun p == some (dblRef p)
#guard chkPairs.all fun p => fieldRaw "ghashDouble" [p] == some (feVal (dblRef p))
-- `(0, 1)` is `x^127`: it doubles into `R`.
#guard feBlock (dblRef (0, 1)) == vstep (feBlock (0, 1)) && feBlock (dblRef (0, 1)) == Spec.GCM.R
#guard chkPairs.all fun p => feBlock (dblRef p) == vstep (feBlock p)
-- `ghashAdd` is the XOR, and returns the struct.
#guard chkPairs.all fun p => chkPairs.all fun q =>
  fieldRaw "ghashAdd" [p, q] == some (feVal (p.1 ^^^ q.1, p.2 ^^^ q.2)) &&
    feBlock (p.1 ^^^ q.1, p.2 ^^^ q.2) == (feBlock p ^^^ feBlock q)
-- `reverseBits` on all sixteen values.
#guard (List.range 16).all fun i =>
  Go.Phase2.GCM.reverseBitsRun (Int64.ofNat i) == some (Int64.ofNat (rev4 i))
#guard (List.range 16).map rev4 == [0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15]

/-- Test case 2's `H` and the `H` of the GHASH known answers. -/
def h2 : FE := feOfBytes (Spec.GCM.hexBytes "66e94bd4ef8a2c3b884cfa59ca342b2e")
def hK : FE := feOfBytes (Spec.GCM.hexBytes "93b2d1f00f2e4d6c8baac9e807264564")

-- The table `ghash` builds is `tableRef`, and it is the standard's
-- products by the sixteen four-bit polynomials (`ProdTableOK`).
#guard ghashTableCell (Spec.GCM.hexBytes "66e94bd4ef8a2c3b884cfa59ca342b2e") [[1]]
  == some (.arr ((tableRef h2).map feVal))
#guard ghashTableCell (Spec.GCM.hexBytes "93b2d1f00f2e4d6c8baac9e807264564") [[1]]
  == some (.arr ((tableRef hK).map feVal))
#guard [h2, hK].all fun h => (tableRef h).length == 16 &&
  (List.range 16).all fun j => feBlock ((tableRef h).getD j (0, 0)) == mul (nibPoly j) (feBlock h)

-- `mulRef` against the GHASH known answers: one block (`ghash-16`), two
-- blocks (`ghash-16-16`), and test case 2's GHASH of `C ‖ [0]_64 ‖ [128]_64`.
#guard mulRef (tableRef hK) (feOfBytes (Spec.GCM.hexBytes "afceed0c2b4a6988a7c6e50423426180"))
  == feOfBytes (Spec.GCM.hexBytes "725fa90fca4f53a027c414f086aa1448")
#guard
  let y1 := mulRef (tableRef hK) (feOfBytes (Spec.GCM.hexBytes "afceed0c2b4a6988a7c6e50423426180"))
  let x2 := feOfBytes (Spec.GCM.hexBytes "cbea0928476685a4c3e201203f5e7d9c")
  mulRef (tableRef hK) (y1.1 ^^^ x2.1, y1.2 ^^^ x2.2)
    == feOfBytes (Spec.GCM.hexBytes "f9d8f41164323797ee934cecbe9577b5")
#guard
  let y1 := mulRef (tableRef h2) (feOfBytes (Spec.GCM.hexBytes "0388dace60b6a392f328c2b971b2fe78"))
  let l := feOfBytes (Spec.GCM.hexBytes "00000000000000000000000000000080")
  mulRef (tableRef h2) (y1.1 ^^^ l.1, y1.2 ^^^ l.2)
    == feOfBytes (Spec.GCM.hexBytes "f38cbb1ad69223dcc3457ae5b6b0f885")
-- `mulRef_spec` on concrete values, and `nibStep_spec`.
#guard [h2, hK].all fun h => chkPairs.all fun y =>
  feBlock (mulRef (tableRef h) y) == mul (feBlock y) (feBlock h)
#guard chkPairs.all fun z => chkPairs.all fun w =>
  feBlock (nibStep (tableRef h2) (z, w.2)).1
    == (dblN 4 (feBlock z) ^^^ feBlock ((tableRef h2).getD (w.2 &&& 15).toNat (0, 0)))

/-- `ghashMul(&table, y)` from a state holding the start state's cells, the
    table in cell 13 and a field element in cell 14: with `y` in frame 0 below
    the running function (`inFrame`), or in cell 14. The claim of
    `ghashMul_call`: the call returns nothing and its state is the caller's
    with `mulRef` written through `y`. -/
def mulClaim (tab : List FE) (y : FE) (inFrame : Bool) : Bool :=
  let c := gcmCells.length
  let hp := gcmCells ++ [.arr (tab.map feVal), feVal (0x55, 0xaa)]
  let ghashEnv : List (String × GoValue) :=
    [("y", feVal y), ("productTable", .hptr c []), ("out", .hptr 0 [])]
  let (st, py) : State × GoValue :=
    if inFrame then
      (mkSt [("blocks", .i64 0), ("productTable", .hptr c []), ("y", .ptr ⟨0, "y", []⟩)]
        ⟨fun _ => #[]⟩ [ghashEnv] hp gcmGlobalIdx, .ptr ⟨0, "y", []⟩)
    else
      (mkSt [("x", .i64 1)] ⟨fun _ => #[]⟩ [] (hp.set (c + 1) (feVal y)) gcmGlobalIdx,
        .hptr (c + 1) [])
  match ptrLoc py with
  | none => false
  | some ly =>
    readLoc st ly == some (feVal y) &&
    match invoke gcmProg (callWith gcmProg 0) "ghashMul" [.hptr c [], py] st,
        writeLoc st ly (feVal (mulRef tab y)) with
    | .ok (none, s1), some s2 =>
        s1.env == s2.env && s1.frames == s2.frames && s1.heap == s2.heap && s1.globals == s2.globals
          && readLoc s1 ly == some (feVal (mulRef tab y))
    | _, _ => false

#guard [true, false].all fun b => chkPairs.all fun y => mulClaim (tableRef h2) y b
#guard mulRef (tableRef h2) (0x123456789abcdef, 0xfedcba9876543210) != (0x123456789abcdef, 0xfedcba9876543210)

-- `beUint64_call`, `bePutUint64_call`: the word of eight bytes, big-endian.
#guard be64Of [1, 2, 3, 4, 5, 6, 7, 8] == 0x0102030405060708
#guard be64Of (Go.Gate.Sha512Deps.beBytes 0xfedcba9876543210) == 0xfedcba9876543210

end Go.Gate.GcmField
