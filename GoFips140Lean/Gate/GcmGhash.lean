/-
  Gate/GcmGhash.lean — GHASH: `updateBlocks`, `ghashUpdate`, the product
  table and `ghash` from any state, against SP 800-38D's Algorithm 2.

  * `ghashFrom H Y X` is Algorithm 2's fold started at `Y` (`ghashFrom_zero`:
    from zero it is `Spec.GCM.ghash`); it splits at any multiple of sixteen
    bytes (`ghashFrom_append`), and a zero-padded string splits into its full
    blocks and its padded rest (`ghashFrom_zpad`).
  * Sixteen bytes and a field element: `feBlock_be` (the two big-endian
    words of a block are its `toBlock`), `ofBlock_fe` (the bytes `ghash`
    stores are `ofBlock`), `feOf` (the field element of a block).
  * `y` is written through a pointer the caller passes, into a caller's frame
    or a heap cell: `writeLoc_read`, `writeLoc_twice`, `writeLoc_self`,
    `writeLoc_low`/`writeLoc_high` (a store to one word is a store of the
    whole element), and their view from a callee (`wr`, `cv`). `YSafe` keeps
    `y` off the package variables, the table and the data.
  * `updateBlocks_call` (a condition loop, `len(blocks)/16` iterations, by
    `forCond_pure_idx`), `ghashUpdate_call` (the full blocks, then the rest
    zero-padded in a fresh cell), `ghashTable_eq` (seven iterations; the
    table is `tableRef x`, and `tableRef_ok` shows it holds the products by
    the sixteen four-bit polynomials for every `x`), `ghash_call`
    (theorem 2).
  * The checks run the three calls on concrete states and the `ghash`
    known answers of go1.24.7 and the GCM specification's test case 2.
-/
import GoFips140Lean.Gate.GcmField

namespace Go.Gate.GcmGhash

open Go Go.Compose Go.Gate.GcmBody Go.Gate.GcmField
open Go.Phase2.GCM (gcmProg)
open Go.Spec.GCM (Block toBlock ofBlock zpad blocksOf mul vstep dblN nibPoly)
open Go.Gate.Sha512Deps (beBytes)
open Go.Gate.Sha512Put (bind_eq_some_inv)

set_option autoImplicit false


/-! ## `int` facts for lengths up to `2^36` -/

#guard (Int64.ofNat 4).toBitVec.smod 64 == 4#64
theorem smod4 : (Int64.ofNat 4).toBitVec.smod 64 = 4#64 := by decide

theorem i64_shr4_shl4 (L : Nat) (h : L < 2 ^ 36) :
    (Int64.ofNat L >>> Int64.ofNat 4) <<< Int64.ofNat 4 = Int64.ofNat (L / 16 * 16) := by
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_shiftLeft, Int64.toBitVec_shiftRight, smod4]
  have e1 : (Int64.ofNat L).toBitVec = BitVec.ofNat 64 L := rfl
  have e2 : (Int64.ofNat (L / 16 * 16)).toBitVec = BitVec.ofNat 64 (L / 16 * 16) := rfl
  rw [e1, e2]
  have hL : (BitVec.ofNat 64 L).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [decide_eq_false_iff_not]; omega
  unfold BitVec.sshiftRight'
  rw [BitVec.sshiftRight_eq_of_msb_false hL]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := L) (by omega), Nat.mod_eq_of_lt (a := 4) (by omega),
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]

theorem i64_lt (a b : Nat) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    decide (Int64.ofNat a < Int64.ofNat b) = decide (a < b) := by
  simp only [Int64.lt_iff_toInt_lt, toInt_ofNat_of_lt a ha, toInt_ofNat_of_lt b hb]
  simp

theorem i64_beq (a b : Nat) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (Int64.ofNat a == Int64.ofNat b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : Int64.ofNat a ≠ Int64.ofNat b := by
      intro e
      have := congrArg Int64.toInt e
      rw [toInt_ofNat_of_lt a ha, toInt_ofNat_of_lt b hb] at this
      omega
    simp [h, this]



/-! ## Sixteen bytes and a field element -/

theorem range16 : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := rfl

theorem toBlock_congr (a b : List UInt8) (h : ∀ i < 16, a.getD i 0 = b.getD i 0) :
    toBlock a = toBlock b := by
  simp only [toBlock, range16, List.foldl_cons, List.foldl_nil, h 0 (by omega), h 1 (by omega),
    h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega),
    h 7 (by omega), h 8 (by omega), h 9 (by omega), h 10 (by omega), h 11 (by omega),
    h 12 (by omega), h 13 (by omega), h 14 (by omega), h 15 (by omega)]

theorem toBlock_take (b : List UInt8) : toBlock (b.take 16) = toBlock b :=
  toBlock_congr _ _ fun i hi => by simp [List.getD, hi]

/-- One step of `toBlock`'s fold, as a number. -/
theorem tb_step (acc : Block) (x : UInt8) :
    ((acc <<< 8) ||| BitVec.ofNat 128 x.toNat).toNat = acc.toNat % 2 ^ 120 * 256 + x.toNat := by
  have hx := x.toNat_lt
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := x.toNat)
    (by omega), Nat.shiftLeft_eq,
    show (2 : Nat) ^ 128 = 2 ^ 120 * 2 ^ 8 from rfl, Nat.mul_mod_mul_right,
    ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]

theorem tb_toNat (b : List UInt8) : (toBlock b).toNat =
    (((((((((((((((b.getD 0 0).toNat * 256 + (b.getD 1 0).toNat) * 256 + (b.getD 2 0).toNat) * 256
      + (b.getD 3 0).toNat) * 256 + (b.getD 4 0).toNat) * 256 + (b.getD 5 0).toNat) * 256
      + (b.getD 6 0).toNat) * 256 + (b.getD 7 0).toNat) * 256 + (b.getD 8 0).toNat) * 256
      + (b.getD 9 0).toNat) * 256 + (b.getD 10 0).toNat) * 256 + (b.getD 11 0).toNat) * 256
      + (b.getD 12 0).toNat) * 256 + (b.getD 13 0).toNat) * 256 + (b.getD 14 0).toNat) * 256
      + (b.getD 15 0).toNat := by
  have h := fun i => (b.getD i 0).toNat_lt
  simp only [toBlock, range16, List.foldl_cons, List.foldl_nil, tb_step]
  have hz : (0 : Block).toNat = 0 := rfl
  rw [hz]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  have h9 := h 9
  have h10 := h 10
  have h11 := h 11
  have h12 := h 12
  have h13 := h 13
  have h14 := h 14
  omega

theorem orShl (A c s : Nat) (hA : A < 2 ^ s) : A ||| c <<< s = A + c * 2 ^ s := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hA, Nat.shiftLeft_eq, Nat.add_comm]

theorem u8shl (x : UInt8) (n : UInt64) (h : n.toNat + 8 ≤ 64) :
    (x.toUInt64 <<< n).toNat = x.toNat <<< n.toNat := by
  have hx := x.toNat_lt
  rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt (a := n.toNat) (by omega),
    Nat.mod_eq_of_lt]
  rw [Nat.shiftLeft_eq]
  calc x.toNat * 2 ^ n.toNat < 2 ^ 8 * 2 ^ n.toNat :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
    _ = 2 ^ (8 + n.toNat) := (Nat.pow_add 2 8 _).symm
    _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)

theorem be64_toNat (b : List UInt8) : (be64Of b).toNat =
    (b.getD 7 0).toNat + (b.getD 6 0).toNat * 2 ^ 8 + (b.getD 5 0).toNat * 2 ^ 16
      + (b.getD 4 0).toNat * 2 ^ 24 + (b.getD 3 0).toNat * 2 ^ 32 + (b.getD 2 0).toNat * 2 ^ 40
      + (b.getD 1 0).toNat * 2 ^ 48 + (b.getD 0 0).toNat * 2 ^ 56 := by
  have h := fun i => (b.getD i 0).toNat_lt
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  simp only [be64Of, UInt64.toNat_or, UInt8.toNat_toUInt64]
  simp (disch := simp) only [u8shl]
  simp only [UInt64.reduceToNat]
  simp (disch := omega) only [orShl]

theorem feBlock_toNat (y : FE) : (feBlock y).toNat = y.1.toNat * 2 ^ 64 + y.2.toNat := by
  rw [feBlock, BitVec.toNat_append, UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, Nat.or_comm,
    orShl _ _ _ (UInt64.toNat_lt _)]
  omega

theorem getD_drop8 (b : List UInt8) (i : Nat) : (b.drop 8).getD i 0 = b.getD (8 + i) 0 := by
  simp [List.getD, List.getElem?_drop]

theorem feBlock_be (b : List UInt8) : feBlock (be64Of b, be64Of (b.drop 8)) = toBlock b := by
  apply BitVec.eq_of_toNat_eq
  rw [feBlock_toNat, tb_toNat]
  simp only [be64_toNat, getD_drop8, Nat.reduceAdd]
  have h := fun i => (b.getD i 0).toNat_lt
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  have h9 := h 9
  have h10 := h 10
  have h11 := h 11
  have h12 := h 12
  have h13 := h 13
  have h14 := h 14
  have h15 := h 15
  omega

theorem ofBlock_fe (y : FE) : ofBlock (feBlock y) = beBytes y.1 ++ beBytes y.2 := by
  have ha := y.1.toNat_lt
  have hb := y.2.toNat_lt
  have key : ∀ k, ((feBlock y) >>> k).toNat.toUInt8
      = UInt8.ofNat ((y.1.toNat * 2 ^ 64 + y.2.toNat) / 2 ^ k) := by
    intro k
    rw [BitVec.toNat_ushiftRight, feBlock_toNat, Nat.shiftRight_eq_div_pow]
  simp only [ofBlock, range16, List.map_cons, List.map_nil, key, beBytes, List.cons_append,
    List.nil_append, List.cons.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
  · apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat', u64_to_u8, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
      UInt64.reduceToNat, Nat.reduceMod, Nat.reduceMul, Nat.reduceSub, Nat.reducePow,
      Nat.shiftRight_eq_div_pow]
    omega



/-! ## Algorithm 2 from any start -/

/-- Algorithm 2's fold, started at `Y`. -/
def ghashFrom (H Y : Block) (X : List UInt8) : Block :=
  (blocksOf X).foldl (fun Y Xi => mul (Y ^^^ Xi) H) Y

theorem ghashFrom_zero (H : Block) (X : List UInt8) : ghashFrom H 0 X = Spec.GCM.ghash H X := rfl

theorem blocksOf_cons (X : List UInt8) (h : 16 ≤ X.length) :
    blocksOf X = toBlock (X.take 16) :: blocksOf (X.drop 16) := by
  have hl : X.length / 16 = (X.drop 16).length / 16 + 1 := by
    rw [List.length_drop]; omega
  simp only [blocksOf, hl, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero,
    List.drop_zero, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, List.drop_drop]
  congr 3
  omega

theorem blocksOf_short (X : List UInt8) (h : X.length < 16) : blocksOf X = [] := by
  simp [blocksOf, Nat.div_eq_of_lt h]

theorem ghashFrom_short (H Y : Block) (X : List UInt8) (h : X.length < 16) :
    ghashFrom H Y X = Y := by
  simp [ghashFrom, blocksOf_short X h]

theorem ghashFrom_cons (H Y : Block) (X : List UInt8) (h : 16 ≤ X.length) :
    ghashFrom H Y X = ghashFrom H (mul (Y ^^^ toBlock (X.take 16)) H) (X.drop 16) := by
  simp [ghashFrom, blocksOf_cons X h]

theorem ghashFrom_append (H : Block) : ∀ (k : Nat) (Y : Block) (X X' : List UInt8),
    X.length = 16 * k → ghashFrom H Y (X ++ X') = ghashFrom H (ghashFrom H Y X) X'
  | 0, Y, X, X', h => by
    have : X = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [ghashFrom_short H Y [] (by simp)]
  | k + 1, Y, X, X', h => by
    rw [ghashFrom_cons H Y (X ++ X') (by simp; omega), ghashFrom_cons H Y X (by omega),
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
    exact ghashFrom_append H k _ (X.drop 16) X' (by simp; omega)

theorem zpad_len (X : List UInt8) : (zpad X).length % 16 = 0 := by
  simp only [zpad, List.length_append, List.length_replicate]
  omega

theorem zpad_of_mod (X : List UInt8) (h : X.length % 16 = 0) : zpad X = X := by
  simp [zpad, h]

theorem zpad_split (X : List UInt8) :
    zpad X = X.take (X.length / 16 * 16) ++ zpad (X.drop (X.length / 16 * 16)) := by
  simp only [zpad, List.length_drop, ← List.append_assoc, List.take_append_drop]
  congr 3
  omega

theorem zpad_tail (r : List UInt8) (h0 : r.length ≠ 0) (h : r.length < 16) :
    zpad r = r ++ List.replicate (16 - r.length) 0 := by
  simp only [zpad]
  congr 2
  omega

/-- GHASH of the whole of `X` zero-padded, from `Y`, through its full blocks and
    then the padded rest. -/
theorem ghashFrom_zpad (H Y : Block) (X : List UInt8) :
    ghashFrom H Y (zpad X)
      = ghashFrom H (ghashFrom H Y (X.take (X.length / 16 * 16)))
          (zpad (X.drop (X.length / 16 * 16))) := by
  rw [zpad_split X]
  exact ghashFrom_append H (X.length / 16) Y _ _ (by simp; omega)



/-! ## Writes along a path -/

theorem wleaf_some {v w b : GoValue} (h : wleaf v w = some b) : b = v ∧ sameKind w v = true := by
  unfold wleaf at h
  split at h
  · simp only [Option.some.injEq] at h; exact ⟨h.symm, by assumption⟩
  · cases h

theorem writePath_read (a : GoValue) (p : List Step) (v a' : GoValue)
    (h : writePath a p v = some a') : readPath a' p = some v := by
  rw [writePath_eq_modP] at h
  obtain ⟨t, b, -, hb, hr⟩ := readPath_modP p a _ a' h
  rw [(wleaf_some hb).1] at hr
  exact hr

theorem writePath_exists (a : GoValue) (p : List Step) (t w : GoValue)
    (hr : readPath a p = some t) (hk : sameKind t w = true) : ∃ a', writePath a p w = some a' := by
  rw [writePath_eq_modP]
  exact modP_of_read p a _ t w hr (by simp [wleaf, hk])

theorem writePath_twice (a : GoValue) (p : List Step) (v w a1 a2 : GoValue)
    (h1 : writePath a p v = some a1) (h2 : writePath a p w = some a2)
    (hk : sameKind v w = true) : writePath a1 p w = some a2 := by
  rw [writePath_eq_modP] at h1 h2 ⊢
  rw [modP_modP p a _ _ a1 h1, ← h2]
  obtain ⟨t, b, ht, hb, -⟩ := readPath_modP p a _ a1 h1
  obtain ⟨t', b', ht', hb', -⟩ := readPath_modP p a _ a2 h2
  rw [ht] at ht'
  cases ht'
  apply modP_congr_at p a t _ _ ht
  rw [hb, (wleaf_some hb).1, hb']
  simp [wleaf, hk, (wleaf_some hb').1]

theorem writePath_self (a : GoValue) (p : List Step) (v : GoValue) (hr : readPath a p = some v)
    (hk : sameKind v v = true) : writePath a p v = some a := by
  rw [writePath_eq_modP, ← modP_self p a v hr]
  apply modP_congr_at p a v _ _ hr
  simp [wleaf, hk]

theorem feVal_kind (a b : FE) : sameKind (feVal a) (feVal b) = true := rfl

theorem writePath_low (a : GoValue) (p : List Step) (y : FE) (x : UInt64)
    (hr : readPath a p = some (feVal y)) :
    writePath a (p ++ [.fld "low"]) (.u64 x) = writePath a p (feVal (x, y.2)) := by
  rw [writePath_eq_modP, writePath_eq_modP, modP_append]
  exact modP_congr_at p a _ _ _ hr rfl

theorem writePath_high (a : GoValue) (p : List Step) (y : FE) (x : UInt64)
    (hr : readPath a p = some (feVal y)) :
    writePath a (p ++ [.fld "high"]) (.u64 x) = writePath a p (feVal (y.1, x)) := by
  rw [writePath_eq_modP, writePath_eq_modP, modP_append]
  exact modP_congr_at p a _ _ _ hr rfl

/-! ## Environments -/

abbrev Env := List (String × GoValue)

theorem lookup_cons_ne (y x : String) (w : GoValue) (rest : Env) (h : y ≠ x) :
    ((y, w) :: rest).lookup x = rest.lookup x := by
  have : (x == y) = false := by simp; exact fun e => h e.symm
  simp [List.lookup, this]

theorem lookup_mid (pre rest : Env) (x : String) (a : GoValue) (hpre : pre.lookup x = none) :
    (pre ++ (x, a) :: rest).lookup x = some a := by
  induction pre with
  | nil => simp
  | cons q pre ih =>
    obtain ⟨y, w⟩ := q
    by_cases hy : y = x
    · subst hy; simp [List.lookup] at hpre
    · rw [lookup_cons_ne y x w _ hy] at hpre
      rw [List.cons_append, lookup_cons_ne y x w _ hy]
      exact ih hpre

theorem updVar_mid (pre rest : Env) (x : String) (a : GoValue) (F : GoValue → Option GoValue)
    (hpre : pre.lookup x = none) :
    updVar (pre ++ (x, a) :: rest) x F = (F a).map (fun c => pre ++ (x, c) :: rest) := by
  induction pre with
  | nil => simp [updVar]
  | cons q pre ih =>
    obtain ⟨y, w⟩ := q
    by_cases hy : y = x
    · subst hy; simp [List.lookup] at hpre
    · rw [lookup_cons_ne y x w _ hy] at hpre
      have hb : (y == x) = false := by simp [hy]
      rw [List.cons_append]
      simp only [updVar, hb, Bool.false_eq_true, ite_false, ih hpre, Option.map_map]
      rfl

theorem updVar_inv : ∀ (e : Env) (x : String) (F : GoValue → Option GoValue) (e' : Env),
    updVar e x F = some e' → ∃ pre rest a b, e = pre ++ (x, a) :: rest ∧ pre.lookup x = none ∧
      F a = some b ∧ e' = pre ++ (x, b) :: rest
  | [], _, _, _, h => by simp [updVar] at h
  | (y, w) :: rest, x, F, e', h => by
    by_cases hy : y = x
    · subst hy
      simp only [updVar, beq_self_eq_true, ite_true] at h
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨[], rest, w, b, rfl, rfl, hb, rfl⟩
    · have hb : (y == x) = false := by simp [hy]
      simp only [updVar, hb, Bool.false_eq_true, ite_false] at h
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨pre, rest', a, b, h1, h2, h3, h4⟩ := updVar_inv rest x F t ht
      refine ⟨(y, w) :: pre, rest', a, b, by rw [h1]; rfl, ?_, h3, by rw [h4]; rfl⟩
      rw [lookup_cons_ne y x w _ hy]; exact h2

theorem updVar_of_lookup : ∀ (e : Env) (x : String) (a : GoValue), e.lookup x = some a →
    ∃ pre rest, e = pre ++ (x, a) :: rest ∧ pre.lookup x = none
  | [], _, _, h => by simp [List.lookup] at h
  | (y, w) :: rest, x, a, h => by
    by_cases hy : y = x
    · subst hy
      simp [List.lookup] at h
      subst h
      exact ⟨[], rest, rfl, rfl⟩
    · rw [lookup_cons_ne y x w _ hy] at h
      obtain ⟨pre, rest', h1, h2⟩ := updVar_of_lookup rest x a h
      refine ⟨(y, w) :: pre, rest', by rw [h1]; rfl, ?_⟩
      rw [lookup_cons_ne y x w _ hy]; exact h2

/-! ## Writes to a location -/

theorem writeLoc_read (st : State) (l : Loc) (v : GoValue) (st' : State)
    (h : writeLoc st l v = some st') : readLoc st' l = some v := by
  cases l with
  | heap c q =>
    simp only [writeLoc] at h
    obtain ⟨a, ha, h⟩ := bind_eq_some_inv h
    obtain ⟨w, hw, h⟩ := bind_eq_some_inv h
    obtain ⟨hp', hs, h⟩ := bind_eq_some_inv h
    simp only [Option.some.injEq] at h; subst h
    simp only [readLoc, nth?_setNth? _ _ _ _ _ hs, ite_true, Option.bind_eq_bind, Option.bind_some]
    exact writePath_read _ _ _ _ hw
  | frame p =>
    simp only [writeLoc, writePtr] at h
    by_cases hk : p.frame = st.frames.length
    · simp only [hk, ite_true] at h
      obtain ⟨e', he, h⟩ := bind_eq_some_inv h
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨pre, rest, a, b, -, hpre, hb, rfl⟩ := updVar_inv _ _ _ _ he
      simp only [readLoc, readPtr, frameEnv, hk, ite_true, Option.bind_eq_bind, Option.bind_some,
        lookup_mid _ _ _ _ hpre]
      exact writePath_read _ _ _ _ hb
    · simp only [hk, ite_false] at h
      obtain ⟨fr, h1, h⟩ := bind_eq_some_inv h
      obtain ⟨fr', h2, h⟩ := bind_eq_some_inv h
      obtain ⟨fs', h3, h⟩ := bind_eq_some_inv h
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨pre, rest, a, b, -, hpre, hb, rfl⟩ := updVar_inv _ _ _ _ h2
      have hk' : p.frame ≠ fs'.length := by rw [setNth?_length _ _ _ _ h3]; exact hk
      simp only [readLoc, readPtr, frameEnv, hk', ite_false, nth?_setNth? _ _ _ _ _ h3, ite_true,
        Option.bind_eq_bind, Option.bind_some, lookup_mid _ _ _ _ hpre]
      exact writePath_read _ _ _ _ hb

theorem writeLoc_twice (st : State) (l : Loc) (v w : GoValue) (s1 s2 : State)
    (h1 : writeLoc st l v = some s1) (h2 : writeLoc st l w = some s2)
    (hk : sameKind v w = true) : writeLoc s1 l w = some s2 := by
  cases l with
  | heap c q =>
    simp only [writeLoc] at h1 h2 ⊢
    obtain ⟨a, ha, h1⟩ := bind_eq_some_inv h1
    obtain ⟨w1, hw1, h1⟩ := bind_eq_some_inv h1
    obtain ⟨hp1, hs1, h1⟩ := bind_eq_some_inv h1
    simp only [Option.some.injEq] at h1; subst h1
    obtain ⟨a', ha', h2⟩ := bind_eq_some_inv h2
    rw [ha] at ha'; cases ha'
    obtain ⟨w2, hw2, h2⟩ := bind_eq_some_inv h2
    obtain ⟨hp2, hs2, h2⟩ := bind_eq_some_inv h2
    simp only [Option.some.injEq] at h2; subst h2
    simp only [nth?_setNth? _ _ _ _ _ hs1, ite_true, Option.bind_eq_bind, Option.bind_some,
      writePath_twice _ _ _ _ _ _ hw1 hw2 hk, setNth?_setNth? _ _ _ _ _ hs1, hs2]
  | frame p =>
    simp only [writeLoc, writePtr] at h1 h2 ⊢
    by_cases hk' : p.frame = st.frames.length
    · simp only [hk', ite_true] at h1 h2
      obtain ⟨e1, he1, h1⟩ := bind_eq_some_inv h1
      simp only [Option.some.injEq] at h1; subst h1
      obtain ⟨e2, he2, h2⟩ := bind_eq_some_inv h2
      simp only [Option.some.injEq] at h2; subst h2
      obtain ⟨pre, rest, a, b, he, hpre, hb, rfl⟩ := updVar_inv _ _ _ _ he1
      rw [he, updVar_mid _ _ _ _ _ hpre] at he2
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp he2
      simp only [hk', ite_true, updVar_mid _ _ _ _ _ hpre,
        writePath_twice _ _ _ _ _ _ hb hc hk, Option.map_some, Option.bind_eq_bind, Option.bind_some]
    · simp only [hk', ite_false] at h1 h2
      obtain ⟨fr, hf, h1⟩ := bind_eq_some_inv h1
      obtain ⟨fr1, hu1, h1⟩ := bind_eq_some_inv h1
      obtain ⟨fs1, hs1, h1⟩ := bind_eq_some_inv h1
      simp only [Option.some.injEq] at h1; subst h1
      obtain ⟨fr', hf', h2⟩ := bind_eq_some_inv h2
      rw [hf] at hf'; cases hf'
      obtain ⟨fr2, hu2, h2⟩ := bind_eq_some_inv h2
      obtain ⟨fs2, hs2, h2⟩ := bind_eq_some_inv h2
      simp only [Option.some.injEq] at h2; subst h2
      obtain ⟨pre, rest, a, b, rfl, hpre, hb, rfl⟩ := updVar_inv _ _ _ _ hu1
      rw [updVar_mid _ _ _ _ _ hpre] at hu2
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hu2
      have hk2 : p.frame ≠ fs1.length := by rw [setNth?_length _ _ _ _ hs1]; exact hk'
      simp only [hk2, ite_false, nth?_setNth? _ _ _ _ _ hs1, ite_true, Option.bind_eq_bind, Option.bind_some,
        updVar_mid _ _ _ _ _ hpre, writePath_twice _ _ _ _ _ _ hb hc hk, Option.map_some,
        setNth?_setNth? _ _ _ _ _ hs1, hs2]

theorem writeLoc_self (st : State) (l : Loc) (v : GoValue) (hr : readLoc st l = some v)
    (hk : sameKind v v = true) : writeLoc st l v = some st := by
  cases l with
  | heap c q =>
    simp only [readLoc] at hr
    obtain ⟨a, ha, hr⟩ := bind_eq_some_inv hr
    simp only [writeLoc, ha, Option.bind_eq_bind, Option.bind_some, writePath_self _ _ _ hr hk,
      setNth?_self _ _ _ ha]
  | frame p =>
    simp only [readLoc, readPtr, frameEnv] at hr
    simp only [writeLoc, writePtr]
    by_cases hk' : p.frame = st.frames.length
    · simp only [hk', ite_true, Option.bind_eq_bind, Option.bind_some] at hr ⊢
      obtain ⟨a, ha, hr⟩ := bind_eq_some_inv hr
      obtain ⟨pre, rest, he, hpre⟩ := updVar_of_lookup _ _ _ ha
      rw [he, updVar_mid _ _ _ _ _ hpre, writePath_self _ _ _ hr hk]
      simp only [Option.map_some, Option.bind_some, ← he]
    · simp only [hk', ite_false] at hr ⊢
      obtain ⟨fr, hf, hr1⟩ := bind_eq_some_inv hr
      obtain ⟨a, ha, hr2⟩ := bind_eq_some_inv hr1
      obtain ⟨pre, rest, he, hpre⟩ := updVar_of_lookup _ _ _ ha
      subst he
      simp only [hf, Option.bind_eq_bind, Option.bind_some, updVar_mid _ _ _ _ _ hpre, writePath_self _ _ _ hr2 hk,
        Option.map_some, setNth?_self _ _ _ hf]

theorem writeLoc_exists (st : State) (l : Loc) (t w : GoValue) (hr : readLoc st l = some t)
    (hk : sameKind t w = true) : ∃ st', writeLoc st l w = some st' := by
  cases l with
  | heap c q =>
    simp only [readLoc] at hr
    obtain ⟨a, ha, hr⟩ := bind_eq_some_inv hr
    obtain ⟨a', ha'⟩ := writePath_exists _ _ _ _ hr hk
    obtain ⟨hp', hs⟩ := setNth?_of_nth? _ _ _ a' ha
    exact ⟨_, by simp only [writeLoc, ha, Option.bind_eq_bind, Option.bind_some, ha', hs]; rfl⟩
  | frame p =>
    simp only [readLoc, readPtr, frameEnv] at hr
    simp only [writeLoc, writePtr]
    by_cases hk' : p.frame = st.frames.length
    · simp only [hk', ite_true, Option.bind_eq_bind, Option.bind_some] at hr ⊢
      obtain ⟨a, ha, hr⟩ := bind_eq_some_inv hr
      obtain ⟨pre, rest, he, hpre⟩ := updVar_of_lookup _ _ _ ha
      obtain ⟨a', ha'⟩ := writePath_exists _ _ _ _ hr hk
      rw [he, updVar_mid _ _ _ _ _ hpre, ha']
      exact ⟨_, rfl⟩
    · simp only [hk', ite_false] at hr ⊢
      obtain ⟨fr, hf, hr1⟩ := bind_eq_some_inv hr
      obtain ⟨a, ha, hr2⟩ := bind_eq_some_inv hr1
      obtain ⟨pre, rest, he, hpre⟩ := updVar_of_lookup _ _ _ ha
      subst he
      obtain ⟨a', ha'⟩ := writePath_exists _ _ _ _ hr2 hk
      obtain ⟨fs', hs⟩ := setNth?_of_nth? _ _ _ (pre ++ (p.var, a') :: rest) hf
      exact ⟨_, by simp only [hf, Option.bind_eq_bind, Option.bind_some, updVar_mid _ _ _ _ _ hpre, ha',
        Option.map_some, hs]; rfl⟩

theorem updVar_congr_at (e : Env) (x : String) (a : GoValue) (F G : GoValue → Option GoValue)
    (ha : e.lookup x = some a) (h : F a = G a) : updVar e x F = updVar e x G := by
  obtain ⟨pre, rest, he, hpre⟩ := updVar_of_lookup _ _ _ ha
  rw [he, updVar_mid _ _ _ _ _ hpre, updVar_mid _ _ _ _ _ hpre, h]

/-- A store to one field of a field element is a store of the whole element. -/
theorem writeLoc_push_fe (st : State) (l : Loc) (y v : FE) (f : String) (x : UInt64)
    (hr : readLoc st l = some (feVal y))
    (hpath : ∀ (a : GoValue) (p : List Step), readPath a p = some (feVal y) →
      writePath a (p ++ [.fld f]) (.u64 x) = writePath a p (feVal v)) :
    writeLoc st (l.push (.fld f)) (.u64 x) = writeLoc st l (feVal v) := by
  cases l with
  | heap c q =>
    simp only [readLoc] at hr
    obtain ⟨a, ha, hr⟩ := bind_eq_some_inv hr
    simp only [writeLoc, Loc.push, ha, Option.bind_eq_bind, Option.bind_some, hpath a q hr]
  | frame p =>
    simp only [readLoc, readPtr, frameEnv] at hr
    simp only [writeLoc, writePtr, Loc.push]
    by_cases hk : p.frame = st.frames.length
    · simp only [hk, ite_true, Option.bind_eq_bind, Option.bind_some] at hr ⊢
      obtain ⟨a, ha, hr⟩ := bind_eq_some_inv hr
      rw [updVar_congr_at _ _ a _ (fun w => writePath w p.path (feVal v)) ha (hpath a _ hr)]
    · simp only [hk, ite_false] at hr ⊢
      obtain ⟨fr, hf, hr1⟩ := bind_eq_some_inv hr
      obtain ⟨a, ha, hr2⟩ := bind_eq_some_inv hr1
      simp only [hf, Option.bind_eq_bind, Option.bind_some]
      rw [updVar_congr_at _ _ a _ (fun w => writePath w p.path (feVal v)) ha (hpath a _ hr2)]

theorem writeLoc_low (st : State) (l : Loc) (y : FE) (x : UInt64)
    (hr : readLoc st l = some (feVal y)) :
    writeLoc st (l.push (.fld "low")) (.u64 x) = writeLoc st l (feVal (x, y.2)) :=
  writeLoc_push_fe st l y _ "low" x hr fun a p h => writePath_low a p y x h

theorem writeLoc_high (st : State) (l : Loc) (y : FE) (x : UInt64)
    (hr : readLoc st l = some (feVal y)) :
    writeLoc st (l.push (.fld "high")) (.u64 x) = writeLoc st l (feVal (y.1, x)) :=
  writeLoc_push_fe st l y _ "high" x hr fun a p h => writePath_high a p y x h

/-- A read with cells appended to the heap. -/
theorem readLoc_app (e : Env) (s : Store) (fs : List Env) (hp : List GoValue)
    (g : List (String × Nat)) (l : Loc) (a : GoValue) (xs : List GoValue)
    (h : readLoc (mkSt e s fs hp g) l = some a) : readLoc (mkSt e s fs (hp ++ xs) g) l = some a := by
  cases l with
  | heap c q =>
    simp only [readLoc, mkSt] at h ⊢
    obtain ⟨b, hb, h⟩ := bind_eq_some_inv h
    rw [nth?_append_left _ _ _ (nth?_lt _ _ _ hb), hb]
    exact h
  | frame p => exact h

/-- A write with cells appended to the heap. -/
theorem writeLoc_app (e : Env) (s : Store) (fs : List Env) (hp : List GoValue)
    (g : List (String × Nat)) (l : Loc) (v : GoValue) (e' : Env) (fs' : List Env)
    (hp' : List GoValue) (xs : List GoValue)
    (h : writeLoc (mkSt e s fs hp g) l v = some (mkSt e' s fs' hp' g)) :
    writeLoc (mkSt e s fs (hp ++ xs) g) l v = some (mkSt e' s fs' (hp' ++ xs) g) := by
  cases l with
  | heap c q =>
    simp only [writeLoc, mkSt] at h ⊢
    obtain ⟨a, ha, h⟩ := bind_eq_some_inv h
    obtain ⟨w, hw, h⟩ := bind_eq_some_inv h
    obtain ⟨hp1, hs, h⟩ := bind_eq_some_inv h
    simp only [Option.some.injEq, State.mk.injEq] at h
    obtain ⟨rfl, -, rfl, rfl, -⟩ := h
    simp only [nth?_append_left _ _ _ (nth?_lt _ _ _ ha), ha, Option.bind_eq_bind,
      Option.bind_some, hw, setNth?_append_left xs _ _ _ _ hs]
  | frame p =>
    simp only [writeLoc, writePtr, mkSt] at h ⊢
    by_cases hk : p.frame = fs.length
    · simp only [hk, ite_true] at h ⊢
      obtain ⟨e1, he, h⟩ := bind_eq_some_inv h
      simp only [Option.some.injEq, State.mk.injEq] at h
      obtain ⟨rfl, -, rfl, rfl, -⟩ := h
      simp only [he, Option.bind_eq_bind, Option.bind_some]
    · simp only [hk, ite_false] at h ⊢
      obtain ⟨fr, hf, h⟩ := bind_eq_some_inv h
      obtain ⟨fr', hu, h⟩ := bind_eq_some_inv h
      obtain ⟨fs1, hs, h⟩ := bind_eq_some_inv h
      simp only [Option.some.injEq, State.mk.injEq] at h
      obtain ⟨rfl, -, rfl, rfl, -⟩ := h
      simp only [hf, hu, hs, Option.bind_eq_bind, Option.bind_some]

/-- What a write keeps: the store, the globals, the number of frames and of
    cells, and every cell it does not write. -/
theorem writeLoc_keeps (st : State) (l : Loc) (v : GoValue) (st' : State)
    (h : writeLoc st l v = some st') :
    st'.store = st.store ∧ st'.globals = st.globals ∧ st'.frames.length = st.frames.length ∧
      st'.heap.length = st.heap.length ∧
      ∀ c, (∀ q, l ≠ .heap c q) → nth? st'.heap c = nth? st.heap c := by
  cases l with
  | heap c q =>
    simp only [writeLoc] at h
    obtain ⟨a, ha, h⟩ := bind_eq_some_inv h
    obtain ⟨w, hw, h⟩ := bind_eq_some_inv h
    obtain ⟨hp1, hs, h⟩ := bind_eq_some_inv h
    simp only [Option.some.injEq] at h; subst h
    refine ⟨rfl, rfl, rfl, setNth?_length _ _ _ _ hs, fun c' hc' => ?_⟩
    have hne : c ≠ c' := fun e => hc' q (by rw [e])
    simp only [nth?_setNth? _ _ _ _ _ hs, hne, ite_false]
  | frame p =>
    simp only [writeLoc, writePtr] at h
    by_cases hk : p.frame = st.frames.length
    · simp only [hk, ite_true] at h
      obtain ⟨e1, he, h⟩ := bind_eq_some_inv h
      simp only [Option.some.injEq] at h; subst h
      exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    · simp only [hk, ite_false] at h
      obtain ⟨fr, hf, h⟩ := bind_eq_some_inv h
      obtain ⟨fr', hu, h⟩ := bind_eq_some_inv h
      obtain ⟨fs1, hs, h⟩ := bind_eq_some_inv h
      simp only [Option.some.injEq] at h; subst h
      exact ⟨rfl, rfl, setNth?_length _ _ _ _ hs, rfl, fun _ _ => rfl⟩

/-! ## A field element written through a pointer, seen from a callee -/

/-- `st` with `v` written through `l` (`st` itself if that write fails). -/
def wr (st : State) (l : Loc) (v : FE) : State := (writeLoc st l (feVal v)).getD st

/-- A callee's state over `wr st l v`: environment `E`, the caller's frames
    with its environment on top, and cells `xs` appended to the heap. -/
def cv (st : State) (l : Loc) (v : FE) (E : Env) (xs : List GoValue) : State :=
  mkSt E st.store ((wr st l v).frames ++ [(wr st l v).env]) ((wr st l v).heap ++ xs) st.globals

theorem wr_eq (st : State) (l : Loc) (y : FE) (hy : readLoc st l = some (feVal y)) (v : FE) :
    writeLoc st l (feVal v) = some (wr st l v) := by
  obtain ⟨st', h⟩ := writeLoc_exists st l _ (feVal v) hy (feVal_kind y v)
  simp [wr, h]

theorem wr_y (st : State) (l : Loc) (y : FE) (hy : readLoc st l = some (feVal y)) :
    wr st l y = st := by
  simp [wr, writeLoc_self st l _ hy (feVal_kind y y)]

theorem wr_read (st : State) (l : Loc) (y : FE) (hy : readLoc st l = some (feVal y)) (v : FE) :
    readLoc (wr st l v) l = some (feVal v) :=
  writeLoc_read st l _ _ (wr_eq st l y hy v)

theorem wr_wr (st : State) (l : Loc) (y : FE) (hy : readLoc st l = some (feVal y)) (v w : FE) :
    writeLoc (wr st l v) l (feVal w) = some (wr st l w) :=
  writeLoc_twice st l _ _ _ _ (wr_eq st l y hy v) (wr_eq st l y hy w) (feVal_kind v w)

theorem wr_mk (st : State) (l : Loc) (y : FE) (hy : readLoc st l = some (feVal y)) (v : FE) :
    mkSt (wr st l v).env st.store (wr st l v).frames (wr st l v).heap st.globals = wr st l v := by
  obtain ⟨h1, h2, -⟩ := writeLoc_keeps st l _ _ (wr_eq st l y hy v)
  rw [← h1, ← h2]; rfl

theorem wr_frames (st : State) (l : Loc) (y : FE) (hy : readLoc st l = some (feVal y)) (v : FE) :
    (wr st l v).frames.length = st.frames.length :=
  (writeLoc_keeps st l _ _ (wr_eq st l y hy v)).2.2.1

theorem wr_cell (st : State) (l : Loc) (y : FE) (hy : readLoc st l = some (feVal y)) (v : FE)
    (c : Nat) (hc : ∀ q, l ≠ .heap c q) : nth? (wr st l v).heap c = nth? st.heap c :=
  (writeLoc_keeps st l _ _ (wr_eq st l y hy v)).2.2.2.2 c hc

theorem wr_len (st : State) (l : Loc) (y : FE) (hy : readLoc st l = some (feVal y)) (v : FE) :
    (wr st l v).heap.length = st.heap.length :=
  (writeLoc_keeps st l _ _ (wr_eq st l y hy v)).2.2.2.1

theorem cv_read (st : State) (l : Loc) (y : FE) (hy : readLoc st l = some (feVal y)) (v : FE)
    (E : Env) (xs : List GoValue) : readLoc (cv st l v E xs) l = some (feVal v) :=
  readLoc_app _ _ _ _ _ _ _ xs (readLoc_caller (wr st l v).env E st.store (wr st l v).frames
    (wr st l v).heap st.globals l _ (by rw [wr_mk st l y hy]; exact wr_read st l y hy v))

theorem cv_write (st : State) (l : Loc) (y : FE) (hy : readLoc st l = some (feVal y)) (v w : FE)
    (E : Env) (xs : List GoValue) :
    writeLoc (cv st l v E xs) l (feVal w) = some (cv st l w E xs) := by
  obtain ⟨e', fs', hp', h1, -, h3⟩ := writeLoc_caller (wr st l v).env E st.store
    (wr st l v).frames (wr st l v).heap st.globals l (feVal w) (wr st l w)
    (by rw [wr_mk st l y hy]; exact wr_wr st l y hy v w)
  have h4 := writeLoc_app _ _ _ _ _ _ _ _ _ _ xs h3
  simp only [cv]
  rw [h4, h1]
  rfl

theorem cv_low (st : State) (l : Loc) (y : FE) (hy : readLoc st l = some (feVal y)) (v : FE)
    (x : UInt64) (E : Env) (xs : List GoValue) :
    writeLoc (cv st l v E xs) (l.push (.fld "low")) (.u64 x) = some (cv st l (x, v.2) E xs) := by
  rw [writeLoc_low _ _ v x (cv_read st l y hy v E xs)]
  exact cv_write st l y hy v _ E xs

theorem cv_high (st : State) (l : Loc) (y : FE) (hy : readLoc st l = some (feVal y)) (v : FE)
    (x : UInt64) (E : Env) (xs : List GoValue) :
    writeLoc (cv st l v E xs) (l.push (.fld "high")) (.u64 x) = some (cv st l (v.1, x) E xs) := by
  rw [writeLoc_high _ _ v x (cv_read st l y hy v E xs)]
  exact cv_write st l y hy v _ E xs

theorem cv_y (st : State) (l : Loc) (y : FE) (hy : readLoc st l = some (feVal y)) (E : Env) :
    cv st l y E [] = mkSt E st.store (st.frames ++ [st.env]) st.heap st.globals := by
  simp only [cv, wr_y st l y hy, List.append_nil]

/-- Where `y` may live: a frame, or a heap cell from 13 on that is neither
    the table's nor the data's. -/
def YSafe : Loc → Nat → Nat → Prop
  | .frame _, _, _ => True
  | .heap c _, a, b => 13 ≤ c ∧ c ≠ a ∧ c ≠ b

theorem ysafe_ne (l : Loc) (a b : Nat) (h : YSafe l a b) (c : Nat) (hc : c < 13 ∨ c = a ∨ c = b) :
    ∀ q, l ≠ .heap c q := by
  intro q e
  subst e
  simp only [YSafe] at h
  omega

theorem take_of_nth (a b : List GoValue) (n : Nat) (h : ∀ i < n, nth? a i = nth? b i) :
    a.take n = b.take n := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_take]
  split
  · rw [← nth?_eq_getElem?, ← nth?_eq_getElem?, h i (by assumption)]
  · rfl

theorem wr_gcm (st : State) (l : Loc) (y : FE) (hy : readLoc st l = some (feVal y)) (v : FE)
    (a b : Nat) (hs : YSafe l a b) (hG : GcmOK st.heap st.globals) :
    GcmOK (wr st l v).heap st.globals :=
  hG.of_take (take_of_nth _ _ 13 fun i hi =>
    wr_cell st l y hy v i (ysafe_ne l a b hs i (Or.inl hi)))



/-! ## `updateBlocks` -/

theorem feBlock_inj (a b : FE) (h : feBlock a = feBlock b) : a = b := by
  have e := congrArg BitVec.toNat h
  rw [feBlock_toNat, feBlock_toNat] at e
  have ha1 := a.1.toNat_lt
  have ha2 := a.2.toNat_lt
  have hb1 := b.1.toNat_lt
  have hb2 := b.2.toNat_lt
  have e1 : a.1.toNat = b.1.toNat := by omega
  have e2 : a.2.toNat = b.2.toNat := by omega
  exact Prod.ext (UInt64.toNat_inj.mp e1) (UInt64.toNat_inj.mp e2)

theorem binVal_gt0 (a : Nat) (ha : a < 2 ^ 63) :
    binVal .gt (.i64 (Int64.ofNat a)) (.i64 (Int64.ofNat 0)) = some (.bool (decide (0 < a))) := by
  have := i64_lt 0 a (by omega) ha
  simp only [binVal, applyIntOp, i64Ops] at this ⊢
  rw [this]

theorem readPath_cell_eq (hp hp' : List GoValue) (c : Nat) (q : List Step)
    (h : nth? hp c = nth? hp' c) :
    readPath (.arr hp) (.idx c :: q) = readPath (.arr hp') (.idx c :: q) := by
  simp only [readPath_arr, h]

/-- `updateBlocks`' environment: the table, `y`, and the blocks left. -/
def ubEnv (pt py : GoValue) (cb : Nat) (qb : List Step) (o l c : Nat) : Env :=
  [("productTable", pt), ("y", py), ("blocks", .hslice cb qb o l c)]

/-- One block of `updateBlocks`: XOR it into `y`, multiply by `H`, drop it. -/
theorem ub_body (n : Nat) (st : State) (hG : GcmOK st.heap st.globals) (pt py : GoValue)
    (ct : Nat) (qt : List Step) (ly : Loc) (tab : List FE) (y : FE)
    (cb : Nat) (qb : List Step) (o l c : Nat) (B : List UInt8)
    (hpt : pt = .hptr ct qt)
    (htab : readPath (.arr st.heap) (.idx ct :: qt) = some (.arr (tab.map feVal)))
    (htl : tab.length = 16) (hly : ptrLoc py = some ly) (hy : readLoc st ly = some (feVal y))
    (hsafe : YSafe ly ct cb)
    (hB : readRange st cb qb o l = some (B.map .u8)) (h16 : 16 ≤ l) (hlc : l ≤ c)
    (hl : l < 2 ^ 63) (v : FE) :
    evalStmtList (cv st ly v (ubEnv pt py cb qb o l c) []) updateBody (callWith gcmProg (n + 1))
        defaultLoopFuel
      = .ok (cv st ly (mulRef tab (v.1 ^^^ be64Of B, v.2 ^^^ be64Of (B.drop 8)))
          ([("%t1", .u64 (be64Of (B.drop 8))), ("%t0", .u64 (be64Of B))]
            ++ ubEnv pt py cb qb (o + 16) (l - 16) (c - 16)) [], .fallthrough) := by
  have hBl : B.length = l := by simpa using Go.Gate.AesDeps.readRange_len hB
  let calls := callWith gcmProg (n + 1)
  let w0 := be64Of B
  let w1 := be64Of (B.drop 8)
  let v1 : FE := (v.1 ^^^ w0, v.2)
  let v2 : FE := (v.1 ^^^ w0, v.2 ^^^ w1)
  let E0 := ubEnv pt py cb qb o l c
  let E1 : Env := ("%t0", .u64 w0) :: E0
  let E2 : Env := ("%t1", .u64 w1) :: E1
  have hR : ∀ (w : FE) (E : Env) (o' l' : Nat),
      readRange (cv st ly w E []) cb qb o' l' = readRange st cb qb o' l' := by
    intro w E o' l'
    apply readRange_cell
    simp only [cv, mkSt, List.append_nil]
    exact wr_cell st ly y hy w cb (ysafe_ne ly ct cb hsafe cb (Or.inr (Or.inr rfl)))
  -- %t0 := byteorder.BEUint64(blocks)
  have s1 : evalStmt (cv st ly v E0 []) (.callTo (some (.var "%t0")) "byteorder.BEUint64"
      [.var "blocks"]) calls defaultLoopFuel = .ok (cv st ly v E1 [], .fallthrough) :=
    callTo_fresh_S "%t0" "byteorder.BEUint64" _ [.hslice cb qb o l c] (.u64 w0) _ calls
      defaultLoopFuel rfl
      (beUint64_call n _ cb qb o l c B ((hR v E0 o l).trans hB) (by omega)) rfl rfl
  -- y.low ^= %t0
  have s2 : evalStmt (cv st ly v E1 []) (.store (.fld (.deref (.var "y")) "low")
      (.bin .xor (.load (.fld (.deref (.var "y")) "low")) (.var "%t0"))) calls defaultLoopFuel
      = .ok (cv st ly v1 E1 [], .fallthrough) := by
    refine store_fld_ptr _ _ "y" "low" py ly _ (.u64 (v.1 ^^^ w0)) calls _ rfl hly ?_ rfl
      (cv_low st ly y hy v _ E1 [])
    rw [evalExpr_bin_plain _ .xor _ _ rfl rfl nofun nofun,
      evalExpr_load_fld_ptr _ "y" "low" py ly _ rfl hly (cv_read st ly y hy v E1 [])]
    rfl
  -- %t1 := byteorder.BEUint64(blocks[8:len(blocks)])
  have hsl : evalExpr (cv st ly v1 E1 []) (.slice (.var "blocks") (.lit 8) (.len (.var "blocks")))
      = some (.hslice cb qb (o + 8) (l - 8) (c - 8)) :=
    evalExpr_slice_hslice _ "blocks" cb qb o l c _ _ 8 l rfl (by simp [natOperand, litLike])
      (natOperand_i64 _ _ l (evalExpr_len_hslice _ "blocks" cb qb o l c rfl hl) hl) (by omega) hlc
  have hB8 : readRange (cv st ly v1 E1 []) cb qb (o + 8) (l - 8) = some ((B.drop 8).map .u8) := by
    rw [hR, readRange_sub st cb qb o l _ 8 (l - 8) hB (by omega), List.map_drop,
      List.take_of_length_le (by simp; omega)]
  have s3 : evalStmt (cv st ly v1 E1 []) (.callTo (some (.var "%t1")) "byteorder.BEUint64"
      [.slice (.var "blocks") (.lit 8) (.len (.var "blocks"))]) calls defaultLoopFuel
      = .ok (cv st ly v1 E2 [], .fallthrough) :=
    callTo_fresh_S "%t1" "byteorder.BEUint64" _ [.hslice cb qb (o + 8) (l - 8) (c - 8)] (.u64 w1)
      _ calls defaultLoopFuel (by simp only [cv] at hsl; simp only [evalArgs, hsl]; rfl)
      (beUint64_call n _ cb qb (o + 8) (l - 8) (c - 8) (B.drop 8) hB8 (by omega)) rfl rfl
  -- y.high ^= %t1
  have s4 : evalStmt (cv st ly v1 E2 []) (.store (.fld (.deref (.var "y")) "high")
      (.bin .xor (.load (.fld (.deref (.var "y")) "high")) (.var "%t1"))) calls defaultLoopFuel
      = .ok (cv st ly v2 E2 [], .fallthrough) := by
    refine store_fld_ptr _ _ "y" "high" py ly _ (.u64 (v.2 ^^^ w1)) calls _ rfl hly ?_ rfl
      (cv_high st ly y hy v1 _ E2 [])
    rw [evalExpr_bin_plain _ .xor _ _ rfl rfl nofun nofun,
      evalExpr_load_fld_ptr _ "y" "high" py ly _ rfl hly (cv_read st ly y hy v1 E2 [])]
    rfl
  -- ghashMul(productTable, y)
  have hG2 : GcmOK (cv st ly v2 E2 []).heap (cv st ly v2 E2 []).globals := by
    simp only [cv, mkSt, List.append_nil]
    exact wr_gcm st ly y hy v2 ct cb hsafe hG
  have htab2 : readPath (.arr (cv st ly v2 E2 []).heap) (.idx ct :: qt)
      = some (.arr (tab.map feVal)) := by
    rw [← htab]
    apply readPath_cell_eq
    simp only [cv, mkSt, List.append_nil]
    exact wr_cell st ly y hy v2 ct (ysafe_ne ly ct cb hsafe ct (Or.inr (Or.inl rfl)))
  have s5 : evalStmt (cv st ly v2 E2 []) (.call "ghashMul" [.var "productTable", .var "y"]) calls
      defaultLoopFuel = .ok (cv st ly (mulRef tab v2) E2 [], .fallthrough) :=
    call_SF _ _ _ _ _ _ _ _ "ghashMul" _ [pt, py] none calls defaultLoopFuel rfl
      (ghashMul_call n _ hG2 pt py ct qt ly tab v2 _ hpt htab2 htl hly
        (cv_read st ly y hy v2 E2 []) (cv_write st ly y hy v2 _ E2 []))
  -- blocks = blocks[16:len(blocks)]
  have hsl2 : evalExpr (cv st ly (mulRef tab v2) E2 [])
      (.slice (.var "blocks") (.lit 16) (.len (.var "blocks")))
      = some (.hslice cb qb (o + 16) (l - 16) (c - 16)) :=
    evalExpr_slice_hslice _ "blocks" cb qb o l c _ _ 16 l rfl (by simp [natOperand, litLike])
      (natOperand_i64 _ _ l (evalExpr_len_hslice _ "blocks" cb qb o l c rfl hl) hl) h16 hlc
  have s6 : evalStmt (cv st ly (mulRef tab v2) E2 [])
      (.assign "blocks" (.slice (.var "blocks") (.lit 16) (.len (.var "blocks")))) calls
      defaultLoopFuel
      = .ok (cv st ly (mulRef tab v2) ([("%t1", .u64 w1), ("%t0", .u64 w0)]
          ++ ubEnv pt py cb qb (o + 16) (l - 16) (c - 16)) [], .fallthrough) :=
    assign_S "blocks" _ _ _ calls defaultLoopFuel hsl2 rfl rfl
  rw [updateBody, evalStmtList_cons _ _ _ _ _ _ s1, evalStmtList_cons _ _ _ _ _ _ s2,
    evalStmtList_cons _ _ _ _ _ _ s3, evalStmtList_cons _ _ _ _ _ _ s4,
    evalStmtList_cons _ _ _ _ _ _ s5, evalStmtList_cons _ _ _ _ _ _ s6]
  exact evalStmtList_nil _ _ _

theorem ghashFrom_nil (H Y : Block) : ghashFrom H Y [] = Y := ghashFrom_short H Y [] (by simp)

/-- **`updateBlocks`**: `y` becomes GHASH of the blocks, started at `y`. -/
theorem updateBlocks_call (n : Nat) (st : State) (hG : GcmOK st.heap st.globals)
    (pt py : GoValue) (ct : Nat) (qt : List Step) (ly : Loc) (tab : List FE) (h y y' : FE)
    (cb : Nat) (qb : List Step) (ob lb capb : Nat) (bs : List UInt8) (st' : State)
    (hpt : pt = .hptr ct qt)
    (htab : readPath (.arr st.heap) (.idx ct :: qt) = some (.arr (tab.map feVal)))
    (ht : ProdTableOK tab h) (hly : ptrLoc py = some ly) (hy : readLoc st ly = some (feVal y))
    (hsafe : YSafe ly ct cb)
    (hbs : readRange st cb qb ob lb = some (bs.map .u8)) (hcap : lb ≤ capb)
    (h16 : lb % 16 = 0) (hlen : lb < 2 ^ 36)
    (hy' : feBlock y' = ghashFrom (feBlock h) (feBlock y) bs)
    (hw : writeLoc st ly (feVal y') = some st') :
    invoke gcmProg (callWith gcmProg (n + 1)) "updateBlocks" [pt, py, .hslice cb qb ob lb capb] st
      = .ok (none, st') := by
  have hbl : bs.length = lb := by simpa using Go.Gate.AesDeps.readRange_len hbs
  let N := lb / 16
  let P : Nat → State → Prop := fun j S => ∃ v : FE,
      ghashFrom (feBlock h) (feBlock v) (bs.drop (16 * j)) = ghashFrom (feBlock h) (feBlock y) bs ∧
      S = cv st ly v (ubEnv pt py cb qb (ob + 16 * j) (lb - 16 * j) (capb - 16 * j)) []
  have hcond : ∀ j S, j ≤ N → P j S →
      condOf (.bin .gt (.len (.var "blocks")) (.lit 0)) S = .ok (decide (j < N)) := by
    rintro j S hj ⟨v, -, hS⟩
    subst hS
    have he : evalExpr (cv st ly v (ubEnv pt py cb qb (ob + 16 * j) (lb - 16 * j) (capb - 16 * j)) [])
        (.bin .gt (.len (.var "blocks")) (.lit 0)) = some (.bool (decide (j < N))) := by
      rw [evalExpr_bin_litr _ .gt _ 0 rfl nofun nofun,
        evalExpr_len_hslice _ "blocks" cb qb _ _ _ rfl (by omega)]
      simp only [Option.bind_some, coerceLit, Nat.two_pow_pos 63, ite_true]
      rw [binVal_gt0 _ (by omega)]
      congr 2
      exact decide_eq_decide.mpr (by omega)
    simp only [condOf, he, reqVal, bind, Except.bind]
  have hstep : ∀ j S, j < N → P j S →
      ∃ S', condStep updateBody (callWith gcmProg (n + 1)) defaultLoopFuel S = .ok (S', .fallthrough)
        ∧ P (j + 1) S' := by
    rintro j S hj ⟨v, hv, hS⟩
    subst hS
    have hB : readRange st cb qb (ob + 16 * j) (lb - 16 * j) = some ((bs.drop (16 * j)).map .u8) := by
      rw [readRange_sub st cb qb ob lb _ (16 * j) (lb - 16 * j) hbs (by omega), List.map_drop,
        List.take_of_length_le (by simp; omega)]
    have hb := ub_body n st hG pt py ct qt ly tab y cb qb (ob + 16 * j) (lb - 16 * j) (capb - 16 * j)
      (bs.drop (16 * j)) hpt htab ht.1 hly hy hsafe hB (by omega) (by omega) (by omega) v
    let v' : FE := mulRef tab (v.1 ^^^ be64Of (bs.drop (16 * j)),
      v.2 ^^^ be64Of ((bs.drop (16 * j)).drop 8))
    refine ⟨cv st ly v' (ubEnv pt py cb qb (ob + 16 * (j + 1)) (lb - 16 * (j + 1))
      (capb - 16 * (j + 1))) [], ?_, ⟨v', ?_, rfl⟩⟩
    · simp only [cv, mkSt] at hb ⊢
      simp only [condStep, hb, bind, Except.bind]
      rw [show (ubEnv pt py cb qb (ob + 16 * j) (lb - 16 * j) (capb - 16 * j)).length
          = (ubEnv pt py cb qb (ob + 16 * j + 16) (lb - 16 * j - 16) (capb - 16 * j - 16)).length
          from rfl, scopeOut_append]
      simp only [ubEnv]
      congr 7 <;> omega
    · rw [← hv, ghashFrom_cons _ (feBlock v) (bs.drop (16 * j)) (by simp; omega),
        mulRef_spec tab h _ ht,
        feBlock_xor v (be64Of (bs.drop (16 * j)), be64Of ((bs.drop (16 * j)).drop 8)), feBlock_be,
        toBlock_take, List.drop_drop]
      congr 2
  have hfuel : N ≤ defaultLoopFuel := by unfold defaultLoopFuel; omega
  obtain ⟨Sf, hloop, ⟨vf, hvf, hSf⟩⟩ := forCond_pure_idx
    (cv st ly y (ubEnv pt py cb qb ob lb capb) []) (.bin .gt (.len (.var "blocks")) (.lit 0))
    updateBody (callWith gcmProg (n + 1)) defaultLoopFuel N P hcond hstep
    ⟨y, by simp, by simp⟩ hfuel
  rw [List.drop_eq_nil_of_le (by omega), ghashFrom_nil, ← hy'] at hvf
  have hvy : vf = y' := feBlock_inj _ _ hvf
  subst hvy hSf
  have hst' : wr st ly vf = st' := by
    have := wr_eq st ly y hy vf
    rw [hw] at this
    exact (Option.some.inj this).symm
  rw [cv_y st ly y hy] at hloop
  have hinv := invoke_SF gcmProg (callWith gcmProg (n + 1)) "updateBlocks" _
    [pt, py, .hslice cb qb ob lb capb] st.env st.store st.frames st.heap st.globals none
    (ubEnv pt py cb qb ob lb capb) _ (wr st ly vf).frames (wr st ly vf).env (wr st ly vf).heap
    lookup_updateBlocks updateBlocks_distinct rfl
    (evalStmts_of_fallthrough _ _ _ _ _ (by
      rw [show ({ params := updateBlocksParams, body := updateBlocksBody } : GoFunc).body
          = updateBlocksBody from rfl, updateBlocksBody, evalStmtList_cons _ _ _ _ _ _ hloop]
      simp only [cv, List.append_nil]
      exact evalStmtList_nil _ _ _))
    (wr_frames st ly y hy vf)
  rw [mkSt_eta, wr_mk st ly y hy, hst'] at hinv
  exact hinv

/-! ## `ghashUpdate` -/

/-- The field element of a block. -/
def feOf (B : Block) : FE := (UInt64.ofNat (B.toNat / 2 ^ 64), UInt64.ofNat (B.toNat % 2 ^ 64))

theorem feBlock_feOf (B : Block) : feBlock (feOf B) = B := by
  apply BitVec.eq_of_toNat_eq
  rw [feBlock_toNat]
  simp only [feOf, UInt64.toNat_ofNat']
  have := B.isLt
  omega

theorem binVal_ne (a b : Nat) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    binVal .ne (.i64 (Int64.ofNat a)) (.i64 (Int64.ofNat b)) = some (.bool (!decide (a = b))) := by
  have := i64_beq a b ha hb
  simp only [binVal, applyIntOp, i64Ops] at this ⊢
  rw [this]

/-- `ghashUpdate`'s environment. -/
def guEnv (pt py : GoValue) (cd : Nat) (qd : List Step) (od ld capd F : Nat) : Env :=
  [("fullBlocks", .i64 (Int64.ofNat F)), ("productTable", pt), ("y", py),
   ("data", .hslice cd qd od ld capd)]

theorem readLoc_heap_lt (st : State) (c : Nat) (q : List Step) (v : GoValue)
    (h : readLoc st (.heap c q) = some v) : c < st.heap.length := by
  simp only [readLoc] at h
  obtain ⟨a, ha, -⟩ := bind_eq_some_inv h
  exact nth?_lt _ _ _ ha

/-- **`ghashUpdate`**: `y` becomes GHASH of the data zero-padded, started at
    `y`; the heap gains at most the zero-padded last block's cell. -/
theorem ghashUpdate_call (n : Nat) (st : State) (hG : GcmOK st.heap st.globals)
    (pt py : GoValue) (ct : Nat) (qt : List Step) (ly : Loc) (tab : List FE) (h y : FE)
    (cd : Nat) (qd : List Step) (od ld capd : Nat) (ds : List UInt8)
    (hpt : pt = .hptr ct qt)
    (htab : readPath (.arr st.heap) (.idx ct :: qt) = some (.arr (tab.map feVal)))
    (ht : ProdTableOK tab h) (hly : ptrLoc py = some ly) (hy : readLoc st ly = some (feVal y))
    (hsafe : YSafe ly ct cd)
    (hds : readRange st cd qd od ld = some (ds.map .u8)) (hcap : ld ≤ capd) (hlen : ld < 2 ^ 36) :
    ∃ (y' : FE) (st1 : State) (xs : List GoValue),
      feBlock y' = ghashFrom (feBlock h) (feBlock y) (zpad ds) ∧
      writeLoc st ly (feVal y') = some st1 ∧
      invoke gcmProg (callWith gcmProg (n + 2)) "ghashUpdate" [pt, py, .hslice cd qd od ld capd] st
        = .ok (none, { st1 with heap := st1.heap ++ xs }) := by
  have hdl : ds.length = ld := by simpa using Go.Gate.AesDeps.readRange_len hds
  let F := ld / 16 * 16
  let H := feBlock h
  let y1 := feOf (ghashFrom H (feBlock y) (ds.take F))
  let calls := callWith gcmProg (n + 2)
  let E0 : Env := [("productTable", pt), ("y", py), ("data", .hslice cd qd od ld capd)]
  let E1 := guEnv pt py cd qd od ld capd F
  have hcdl : cd < st.heap.length := by
    obtain ⟨v0, es, hc, -⟩ := readRange_inv hds
    exact nth?_lt _ _ _ hc
  have hctl : ct < st.heap.length := by
    rw [readPath_arr] at htab
    obtain ⟨a, ha, -⟩ := bind_eq_some_inv htab
    exact nth?_lt _ _ _ ha
  -- the data and the table are read alike from every state the body reaches
  have hcell : ∀ (w : FE) (xs : List GoValue) (c : Nat), c < st.heap.length →
      (∀ q, ly ≠ .heap c q) → nth? ((wr st ly w).heap ++ xs) c = nth? st.heap c := by
    intro w xs c hc hne
    rw [nth?_append_left _ _ _ (by rw [wr_len st ly y hy]; exact hc), wr_cell st ly y hy w c hne]
  have hcdne := ysafe_ne ly ct cd hsafe cd (Or.inr (Or.inr rfl))
  have hctne := ysafe_ne ly ct cd hsafe ct (Or.inr (Or.inl rfl))
  -- fullBlocks := (len(data) >> 4) << 4
  have s1 : evalStmt (cv st ly y E0 []) (.define "fullBlocks"
      (.bin .shl (.bin .shr (.len (.var "data")) (.lit 4)) (.lit 4))) calls defaultLoopFuel
      = .ok (cv st ly y E1 [], .fallthrough) := by
    refine define_val_S "fullBlocks" _ (.i64 (Int64.ofNat F)) calls defaultLoopFuel ?_ rfl
    rw [rd_shl_lit _ _ 4 lt4, rd_shr_lit _ _ 4 lt4,
      evalExpr_len_hslice _ "data" cd qd od ld capd rfl (by omega)]
    simp only [Option.bind_some, shrVal, shlVal, show ¬ (4 ≥ 64) from by omega, ite_false]
    rw [i64_shr4_shl4 ld hlen]
  -- updateBlocks(productTable, y, data[0:fullBlocks])
  have hsl : evalExpr (cv st ly y E1 []) (.slice (.var "data") (.lit 0) (.var "fullBlocks"))
      = some (.hslice cd qd od F capd) := by
    rw [evalExpr_slice_hslice _ "data" cd qd od ld capd _ _ 0 F rfl (by simp [natOperand, litLike])
      (natOperand_i64 _ _ F rfl (by omega)) (by omega) (by omega)]
    simp
  have hR1 : readRange (cv st ly y E1 []) cd qd od F = some ((ds.take F).map .u8) := by
    rw [readRange_cell _ st cd qd od F (hcell y [] cd hcdl hcdne),
      show od = od + 0 from rfl, readRange_sub st cd qd od ld _ 0 F hds (by omega)]
    simp [List.map_take]
  have hG1 : GcmOK (cv st ly y E1 []).heap (cv st ly y E1 []).globals := by
    simp only [cv, mkSt, List.append_nil]
    exact wr_gcm st ly y hy y ct cd hsafe hG
  have htab1 : ∀ (w : FE) (E : Env) (xs : List GoValue),
      readPath (.arr (cv st ly w E xs).heap) (.idx ct :: qt) = some (.arr (tab.map feVal)) := by
    intro w E xs
    rw [← htab]
    exact readPath_cell_eq _ _ ct qt (hcell w xs ct hctl hctne)
  have s2 : evalStmt (cv st ly y E1 []) (.call "updateBlocks"
      [.var "productTable", .var "y", .slice (.var "data") (.lit 0) (.var "fullBlocks")]) calls
      defaultLoopFuel = .ok (cv st ly y1 E1 [], .fallthrough) :=
    call_SF _ _ _ _ _ _ _ _ "updateBlocks" _ [pt, py, .hslice cd qd od F capd] none calls
      defaultLoopFuel (by simp only [cv] at hsl; simp only [evalArgs, hsl]; rfl)
      (updateBlocks_call n _ hG1 pt py ct qt ly tab h y y1 cd qd od F capd (ds.take F) _ hpt
        (htab1 y E1 []) ht hly (cv_read st ly y hy y E1 []) hsafe hR1 (by omega) (by omega)
        (by omega) (feBlock_feOf _) (cv_write st ly y hy y y1 E1 []))
  have hfb : evalExpr (cv st ly y1 E1 []) (.var "fullBlocks") = some (.i64 (Int64.ofNat F)) := rfl
  have hne : evalExpr (cv st ly y1 E1 []) (.bin .ne (.len (.var "data")) (.var "fullBlocks"))
      = some (.bool (!decide (ld = F))) := by
    rw [evalExpr_bin_plain _ .ne _ _ rfl rfl nofun nofun,
      evalExpr_len_hslice _ "data" cd qd od ld capd rfl (by omega), hfb]
    simp only [Option.bind_some]
    exact binVal_ne ld F (by omega) (by omega)
  have hstart : cv st ly y E0 [] = mkSt E0 st.store (st.frames ++ [st.env]) st.heap st.globals :=
    cv_y st ly y hy E0
  have hfin : ∀ (w : FE) (xs : List GoValue),
      mkSt (wr st ly w).env st.store (wr st ly w).frames ((wr st ly w).heap ++ xs) st.globals
        = { wr st ly w with heap := (wr st ly w).heap ++ xs } := by
    intro w xs
    rw [← wr_mk st ly y hy w]
    rfl
  by_cases hF : ld = F
  · -- no partial block
    have s3 : evalStmt (cv st ly y1 E1 []) (.ifElse (.bin .ne (.len (.var "data")) (.var "fullBlocks"))
        [.varDeclHeap "partialBlock" (.array 16 .byte),
         .copyTo none (.slice (.addr (.deref (.var "partialBlock"))) (.lit 0) (.lit 16))
           (.slice (.var "data") (.var "fullBlocks") (.len (.var "data"))),
         .call "updateBlocks" [.var "productTable", .var "y",
           .slice (.addr (.deref (.var "partialBlock"))) (.lit 0) (.lit 16)]] [])
        calls defaultLoopFuel = .ok (cv st ly y1 E1 [], .fallthrough) := by
      have hcf : evalExpr (cv st ly y1 E1 []) (.bin .ne (.len (.var "data")) (.var "fullBlocks"))
          = some (.bool false) := by rw [hne]; simp [hF]
      rw [show cv st ly y1 E1 [] = mkSt (scopeOut E1.length E1) st.store
          ((wr st ly y1).frames ++ [(wr st ly y1).env]) ((wr st ly y1).heap ++ []) st.globals
          by rw [scopeOut_self]; rfl]
      exact ifElse_false_S _ _ [] E1 _ .fallthrough calls defaultLoopFuel hcf
        (evalStmtList_nil _ _ _)
    have hb : evalStmts (mkSt E0 st.store (st.frames ++ [st.env]) st.heap st.globals) ghashUpdateBody
        calls = .ok (cv st ly y1 E1 [], none) := by
      refine evalStmts_of_fallthrough _ _ _ _ _ ?_
      rw [← hstart, ghashUpdateBody, evalStmtList_cons _ _ _ _ _ _ s1,
        evalStmtList_cons _ _ _ _ _ _ s2, evalStmtList_cons _ _ _ _ _ _ s3]
      exact evalStmtList_nil _ _ _
    refine ⟨y1, wr st ly y1, [], ?_, wr_eq st ly y hy y1, ?_⟩
    · rw [feBlock_feOf, zpad_of_mod ds (by omega), List.take_of_length_le (by omega)]
    · have hinv := invoke_SF gcmProg calls "ghashUpdate" _ [pt, py, .hslice cd qd od ld capd]
        st.env st.store st.frames st.heap st.globals none E0 E1 (wr st ly y1).frames
        (wr st ly y1).env ((wr st ly y1).heap ++ []) lookup_ghashUpdate ghashUpdate_distinct rfl hb
        (wr_frames st ly y hy y1)
      rw [mkSt_eta, hfin] at hinv
      exact hinv
  · -- the zero-padded last block, in a fresh cell
    have hFl : F < ld := by omega
    let r := ds.drop F
    have hrl : r.length = ld - F := by simp [r, hdl]
    let cp := (wr st ly y1).heap.length
    have hcp : cp = st.heap.length := wr_len st ly y hy y1
    let z16 : GoValue := .arr (List.replicate 16 (.u8 0))
    let pl : List GoValue := (List.replicate 16 (GoValue.u8 0)).take 0 ++ r.map .u8
      ++ (List.replicate 16 (GoValue.u8 0)).drop (0 + (r.map GoValue.u8).length)
    have hpl : pl = (zpad r).map .u8 := by
      simp only [pl, zpad_tail r (by omega) (by omega), List.take_zero, List.nil_append,
        List.length_map, hrl, Nat.zero_add, List.drop_replicate, List.map_append,
        List.map_replicate]
    have hpll : pl.length = 16 := by rw [hpl]; simp [zpad_tail r (by omega) (by omega), hrl]; omega
    let E2 : Env := ("partialBlock", .hptr cp []) :: E1
    let y2 := feOf (ghashFrom H (feBlock y1) (zpad r))
    have t1 : evalStmt (cv st ly y1 E1 []) (.varDeclHeap "partialBlock" (.array 16 .byte)) calls
        defaultLoopFuel = .ok (cv st ly y1 E2 [z16], .fallthrough) := by
      rw [varDeclHeap_eq _ _ _ z16 _ _ rfl]
      simp [cv, mkSt, E2, cp]
    have hz : nth? ((wr st ly y1).heap ++ [z16]) cp = some z16 := by
      exact (nth?_append_right (wr st ly y1).heap [z16] 0).trans rfl
    have hd : evalExpr (cv st ly y1 E2 [z16])
        (.slice (.addr (.deref (.var "partialBlock"))) (.lit 0) (.lit 16))
        = some (.hslice cp [] 0 16 16) :=
      evalExpr_slice_deref _ "partialBlock" cp (List.replicate 16 (.u8 0)) (.lit 0) (.lit 16) 0 16
        rfl hz (by simp [natOperand, litLike]) (by simp [natOperand, litLike]) (by omega) (by simp)
    have hs : evalExpr (cv st ly y1 E2 [z16]) (.slice (.var "data") (.var "fullBlocks")
        (.len (.var "data"))) = some (.hslice cd qd (od + F) (ld - F) (capd - F)) :=
      evalExpr_slice_hslice _ "data" cd qd od ld capd _ _ F ld rfl
        (natOperand_i64 _ _ F rfl (by omega))
        (natOperand_i64 _ _ ld (evalExpr_len_hslice _ "data" cd qd od ld capd rfl (by omega))
          (by omega)) (by omega) hcap
    have hr : readRange (cv st ly y1 E2 [z16]) cd qd (od + F) (min 16 (ld - F)) = some (r.map .u8) := by
      rw [Nat.min_eq_right (by omega),
        readRange_cell _ st cd qd _ _ (hcell y1 [z16] cd hcdl hcdne),
        readRange_sub st cd qd od ld _ F (ld - F) hds (by omega), List.map_drop,
        List.take_of_length_le (by simp; omega)]
    have hw : writeRange cp [] (cv st ly y1 E2 [z16]) 0 (r.map .u8)
        = some (cv st ly y1 E2 [.arr pl]) := by
      refine writeRange_splice cp [] (r.map .u8) _ 0 z16 (List.replicate 16 (.u8 0)) (.arr pl) _
        hz rfl (by simp [hrl]; omega) ?_ rfl ?_
      · have e : (List.replicate 16 (GoValue.u8 0)) = (List.replicate 16 (0 : UInt8)).map .u8 := by
          simp
        rw [e, ← List.map_drop, ← List.map_take]
        exact Go.Gate.Sha512Put.sameKindList_u8 _ _ (by simp [hrl]; omega)
      · exact (setNth?_append_right (wr st ly y1).heap [z16] 0 (.arr pl)).trans rfl
    have t2 : evalStmt (cv st ly y1 E2 [z16]) (.copyTo none
        (.slice (.addr (.deref (.var "partialBlock"))) (.lit 0) (.lit 16))
        (.slice (.var "data") (.var "fullBlocks") (.len (.var "data")))) calls defaultLoopFuel
        = .ok (cv st ly y1 E2 [.arr pl], .fallthrough) :=
      copyTo_none_eq _ _ _ _ cp [] 0 16 16 cd qd (od + F) (ld - F) (capd - F) _ calls _ hd hs hr hw
    -- updateBlocks(productTable, y, partialBlock[0:16])
    have hpc : nth? ((wr st ly y1).heap ++ [.arr pl]) cp = some (.arr pl) :=
      (nth?_append_right (wr st ly y1).heap [.arr pl] 0).trans rfl
    have hd2 : evalExpr (cv st ly y1 E2 [.arr pl])
        (.slice (.addr (.deref (.var "partialBlock"))) (.lit 0) (.lit 16))
        = some (.hslice cp [] 0 16 16) := by
      rw [evalExpr_slice_deref _ "partialBlock" cp pl (.lit 0) (.lit 16) 0 16
        rfl hpc (by simp [natOperand, litLike]) (by simp [natOperand, litLike]) (by omega)
        (by omega), hpll]
    have hR3 : readRange (cv st ly y1 E2 [.arr pl]) cp [] 0 16 = some ((zpad r).map .u8) := by
      rw [readRange_eq _ cp [] 0 16 (.arr pl) pl hpc rfl (by omega), List.drop_zero,
        List.take_of_length_le (by omega), hpl]
    have hG3 : GcmOK (cv st ly y1 E2 [.arr pl]).heap (cv st ly y1 E2 [.arr pl]).globals := by
      simp only [cv, mkSt]
      exact (wr_gcm st ly y hy y1 ct cd hsafe hG).append _
    have hsafe3 : YSafe ly ct cp := by
      cases ly with
      | frame p => trivial
      | heap c q =>
        have := readLoc_heap_lt st c q _ hy
        simp only [YSafe] at hsafe ⊢
        omega
    have t3 : evalStmt (cv st ly y1 E2 [.arr pl]) (.call "updateBlocks" [.var "productTable",
        .var "y", .slice (.addr (.deref (.var "partialBlock"))) (.lit 0) (.lit 16)]) calls
        defaultLoopFuel = .ok (cv st ly y2 E2 [.arr pl], .fallthrough) :=
      call_SF _ _ _ _ _ _ _ _ "updateBlocks" _ [pt, py, .hslice cp [] 0 16 16] none calls
        defaultLoopFuel (by simp only [cv] at hd2; simp only [evalArgs, hd2]; rfl)
        (updateBlocks_call n _ hG3 pt py ct qt ly tab h y1 y2 cp [] 0 16 16 (zpad r) _ hpt
          (htab1 y1 E2 [.arr pl]) ht hly (cv_read st ly y hy y1 E2 [.arr pl]) hsafe3 hR3
          (by omega) (by omega) (by omega) (feBlock_feOf _) (cv_write st ly y hy y1 y2 E2 [.arr pl]))
    have htrue : evalExpr (cv st ly y1 E1 []) (.bin .ne (.len (.var "data")) (.var "fullBlocks"))
        = some (.bool true) := by rw [hne]; simp [hF]
    have s3 := ifElse_true (cv st ly y1 E1 []) (cv st ly y2 E2 [.arr pl]) _ _ [] .fallthrough calls
      defaultLoopFuel htrue
      ((evalStmtList_cons _ _ _ _ _ _ t1).trans ((evalStmtList_cons _ _ _ _ _ _ t2).trans
        ((evalStmtList_cons _ _ _ _ _ _ t3).trans (evalStmtList_nil _ _ _))))
    have hsc : { cv st ly y2 E2 [.arr pl] with
        env := scopeOut (cv st ly y1 E1 []).env.length (cv st ly y2 E2 [.arr pl]).env }
        = cv st ly y2 E1 [.arr pl] := by
      simp only [cv, mkSt, E2]
      rw [scopeOut_cons _ _ _ rfl]
    rw [hsc] at s3
    have hb : evalStmts (mkSt E0 st.store (st.frames ++ [st.env]) st.heap st.globals) ghashUpdateBody
        calls = .ok (cv st ly y2 E1 [.arr pl], none) := by
      refine evalStmts_of_fallthrough _ _ _ _ _ ?_
      rw [← hstart, ghashUpdateBody, evalStmtList_cons _ _ _ _ _ _ s1,
        evalStmtList_cons _ _ _ _ _ _ s2, evalStmtList_cons _ _ _ _ _ _ s3]
      exact evalStmtList_nil _ _ _
    refine ⟨y2, wr st ly y2, [.arr pl], ?_, wr_eq st ly y hy y2, ?_⟩
    · rw [feBlock_feOf, feBlock_feOf, ghashFrom_zpad (feBlock h) (feBlock y) ds, hdl]
    · have hinv := invoke_SF gcmProg calls "ghashUpdate" _ [pt, py, .hslice cd qd od ld capd]
        st.env st.store st.frames st.heap st.globals none E0 E1 (wr st ly y2).frames
        (wr st ly y2).env ((wr st ly y2).heap ++ [GoValue.arr pl]) lookup_ghashUpdate ghashUpdate_distinct
        rfl hb (wr_frames st ly y hy y2)
      rw [mkSt_eta, hfin] at hinv
      exact hinv



/-! ## The product table -/

def fx (a b : FE) : FE := (a.1 ^^^ b.1, a.2 ^^^ b.2)

/-- The sixteen entries of `tableRef x`. -/
def tabList (x : FE) : List FE :=
  [(0, 0), dblRef (dblRef (dblRef x)), dblRef (dblRef x), dblRef (dblRef (fx (dblRef x) x)),
   dblRef x, dblRef (fx (dblRef (dblRef x)) x), dblRef (fx (dblRef x) x),
   dblRef (fx (dblRef (fx (dblRef x) x)) x),
   x, fx (dblRef (dblRef (dblRef x))) x, fx (dblRef (dblRef x)) x,
   fx (dblRef (dblRef (fx (dblRef x) x))) x,
   fx (dblRef x) x, fx (dblRef (fx (dblRef (dblRef x)) x)) x, fx (dblRef (fx (dblRef x) x)) x,
   fx (dblRef (fx (dblRef (fx (dblRef x) x)) x)) x]

#guard [h2, hK, (0x123456789abcdef, 0xfedcba9876543210)].all fun x => tableRef x == tabList x

theorem tab_entries (x : FE) : tableRef x = tabList x := rfl

theorem feBlock_fx (a b : FE) : feBlock (fx a b) = feBlock a ^^^ feBlock b := feBlock_xor a b

theorem range4 : List.range 4 = [0, 1, 2, 3] := rfl

theorem tabList_ok (x : FE) : ∀ j < 16,
    feBlock ((tabList x).getD j (0, 0)) = mul (nibPoly j) (feBlock x) := by
  intro j hj
  rw [Spec.GCM.mul_nib j hj, range4]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
      j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
  simp only [tabList, List.getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some, List.foldl_cons, List.foldl_nil, Nat.testBit,
    Nat.reduceSub, Nat.reduceShiftRight, Nat.shiftRight_zero, Nat.one_and_eq_mod_two,
    Nat.reduceMod, Nat.reduceBNe, bne_self_eq_false, ite_true, ite_false, Bool.false_eq_true, feBlock_fx, dblRef_spec, Spec.GCM.vstep_xor, dblN, Nat.repeat, feBlock_zero,
    Spec.GCM.bzero_xor] <;>
  ac_rfl

theorem tableRef_ok (x : FE) : ProdTableOK (tableRef x) x := by
  rw [tab_entries]
  exact ⟨rfl, tabList_ok x⟩

theorem rev4_lt (i : Nat) : rev4 i < 16 := by unfold rev4; omega

theorem setNth?_eq_set {α : Type} : ∀ (l : List α) (i : Nat) (b : α), i < l.length →
    setNth? l i b = some (l.set i b)
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => rfl
  | a :: l, i + 1, b, h => by
    simp only [setNth?, setNth?_eq_set l i b (by simp at h; omega), Option.map_some, List.set_cons_succ]

theorem readLoc_tab (e : Env) (s : Store) (fs : List Env) (hp0 : List GoValue)
    (g : List (String × Nat)) (t : List FE) (r : Nat) (hr : r < t.length) :
    readLoc (mkSt e s fs (hp0 ++ [.arr (t.map feVal)]) g) (.heap hp0.length [.idx r])
      = some (feVal (t.getD r (0, 0))) := by
  have h1 : nth? (hp0 ++ [GoValue.arr (t.map feVal)]) hp0.length = some (.arr (t.map feVal)) :=
    (nth?_append_right hp0 _ 0).trans rfl
  simp only [readLoc, mkSt, h1, Option.bind_eq_bind, Option.bind_some, readPath_arr,
    nth?_map_getD feVal t r (0, 0) hr]
  rfl

theorem writeLoc_tab (e : Env) (s : Store) (fs : List Env) (hp0 : List GoValue)
    (g : List (String × Nat)) (t : List FE) (r : Nat) (hr : r < t.length) (d : FE) :
    writeLoc (mkSt e s fs (hp0 ++ [.arr (t.map feVal)]) g) (.heap hp0.length [.idx r]) (feVal d)
      = some (mkSt e s fs (hp0 ++ [.arr ((t.set r d).map feVal)]) g) := by
  have h1 : nth? (hp0 ++ [GoValue.arr (t.map feVal)]) hp0.length = some (.arr (t.map feVal)) :=
    (nth?_append_right hp0 _ 0).trans rfl
  have h2 : setNth? (t.map feVal) r (feVal d) = some ((t.set r d).map feVal) := by
    rw [setNth?_map, setNth?_eq_set t r d hr, Option.map_some, List.map_set]
  have h3 : setNth? (hp0 ++ [GoValue.arr (t.map feVal)]) hp0.length (.arr ((t.set r d).map feVal))
      = some (hp0 ++ [.arr ((t.set r d).map feVal)]) :=
    (setNth?_append_right hp0 _ 0 _).trans rfl
  simp only [writeLoc, mkSt, h1, Option.bind_eq_bind, Option.bind_some, writePath,
    nth?_map_getD feVal t r (0, 0) hr, feVal_kind, ite_true, h2, Option.pure_def, h3]

/-- `ghash`'s environment once `x` and `table[reverseBits(1)]` are set. -/
def preEnv (cT : Nat) (x : FE) (w0 w1 : UInt64) (out hv iv : GoValue) : Env :=
  [("%t2", .i64 (Int64.ofNat 8)), ("x", feVal x), ("%t1", .u64 w1), ("%t0", .u64 w0),
   ("productTable", .hptr cT []), ("out", out), ("H", hv), ("inputs", iv)]

/-- One iteration of the table loop, on the table. -/
def tabStep (x : FE) (t : List FE) (k : Nat) : List FE :=
  let d := dblRef (t.getD (rev4 (k + 1)) (0, 0))
  (t.set (rev4 (2 * (k + 1))) d).set (rev4 (2 * (k + 1) + 1)) (d.1 ^^^ x.1, d.2 ^^^ x.2)

/-- The table after `k` iterations. -/
def tabK (x : FE) (k : Nat) : List FE :=
  (List.range k).foldl (tabStep x) ((List.replicate 16 ((0, 0) : FE)).set (rev4 1) x)

theorem tabK_seven (x : FE) : tabK x 7 = tableRef x := rfl

theorem tabK_len (x : FE) (k : Nat) : (tabK x k).length = 16 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tabK, List.range_succ, List.foldl_append, ← tabK]
    simp only [List.foldl_cons, List.foldl_nil, tabStep, List.length_set, ih]

theorem resolve_tab (S : State) (v : String) (c r : Nat)
    (hx : S.env.lookup "productTable" = some (.hptr c []))
    (hr : S.env.lookup v = some (.i64 (Int64.ofNat r))) (hr' : r < 2 ^ 63) :
    resolvePlace S (.idx (.deref (.var "productTable")) (.var v)) = some (.heap c [.idx r]) := by
  have hn := natOperand_i64 S (.var v) r hr hr'
  have hd : resolvePlace S (.deref (.var "productTable")) = some (.heap c []) :=
    resolvePlace_deref_var S _ _ _ hx rfl
  show (do let q ← resolvePlace S (.deref (.var "productTable"))
           let n ← natOperand (.var v) (evalExpr S (.var v))
           some (q.push (.idx n))) = _
  rw [hd, hn]
  rfl

#guard decide (∀ k : Nat, k < 7 →
  binVal .div (.i64 (Int64.ofNat (2 * (k + 1)))) (.i64 (Int64.ofNat 2))
    = some (.i64 (Int64.ofNat (k + 1))))
theorem tbl_div : ∀ k : Nat, k < 7 →
    binVal .div (.i64 (Int64.ofNat (2 * (k + 1)))) (.i64 (Int64.ofNat 2))
      = some (.i64 (Int64.ofNat (k + 1))) := by decide

#guard decide (∀ k : Nat, k < 7 →
  binVal .add (.i64 (Int64.ofNat (2 * (k + 1)))) (.i64 (Int64.ofNat 1))
    = some (.i64 (Int64.ofNat (2 * (k + 1) + 1))))
theorem tbl_add1 : ∀ k : Nat, k < 7 →
    binVal .add (.i64 (Int64.ofNat (2 * (k + 1)))) (.i64 (Int64.ofNat 1))
      = some (.i64 (Int64.ofNat (2 * (k + 1) + 1))) := by decide

#guard decide (∀ k : Nat, k < 7 →
  binVal .add (.i64 (Int64.ofNat (2 * (k + 1)))) (.i64 (Int64.ofNat 2))
    = some (.i64 (Int64.ofNat (2 * (k + 1 + 1)))))
theorem tbl_add2 : ∀ k : Nat, k < 7 →
    binVal .add (.i64 (Int64.ofNat (2 * (k + 1)))) (.i64 (Int64.ofNat 2))
      = some (.i64 (Int64.ofNat (2 * (k + 1 + 1)))) := by decide

#guard decide (∀ k : Nat, k ≤ 7 →
  binVal .lt (.i64 (Int64.ofNat (2 * (k + 1)))) (.i64 (Int64.ofNat 16))
    = some (.bool (decide (k < 7))))
theorem tbl_lt : ∀ k : Nat, k ≤ 7 →
    binVal .lt (.i64 (Int64.ofNat (2 * (k + 1)))) (.i64 (Int64.ofNat 16))
      = some (.bool (decide (k < 7))) := by decide

theorem evalArgs1 (st : State) (e : GoExpr) (v : GoValue) (h : evalExpr st e = some v) :
    evalArgs st [e] = some [v] := by
  simp [evalArgs, h]

theorem ev_i_lit (S : State) (op : GoBinOp) (n a : Nat) (v : GoValue) (hn : n < 2 ^ 63)
    (h1 : op ≠ .shl) (h2 : op ≠ .shr)
    (hi : S.env.lookup "i" = some (.i64 (Int64.ofNat a)))
    (hb : binVal op (.i64 (Int64.ofNat a)) (.i64 (Int64.ofNat n)) = some v) :
    evalExpr S (.bin op (.var "i") (.lit n)) = some v := by
  rw [evalExpr_bin_litr _ op _ n rfl h1 h2]
  simp only [evalExpr, hi, Option.bind_some, coerceLit, hn, ite_true]
  exact hb

theorem ev_addr_var (e : Env) (s : Store) (fs : List Env) (hp : List GoValue)
    (g : List (String × Nat)) (x : String) (v : GoValue) (hx : e.lookup x = some v) :
    evalExpr (mkSt e s fs hp g) (.addr (.var x)) = some (.ptr ⟨fs.length, x, []⟩) := by
  simp only [evalExpr, resolvePlace, Option.bind_eq_bind, Option.bind_some]
  rw [readLoc_frame_cur _ _ _ _ _ _ rfl]
  simp only [hx, Option.bind_some, readPath]
  rfl

theorem getD_set_self (t : List FE) (i : Nat) (a : FE) (h : i < t.length) :
    (t.set i a).getD i (0, 0) = a := by
  simp [List.getD, h]

/-- One iteration of `ghash`'s table loop. -/
theorem tbl_body (m : Nat) (x : FE) (w0 w1 : UInt64) (out hv iv : GoValue) (s : Store)
    (fs : List Env) (hp0 : List GoValue) (g : List (String × Nat)) (t : List FE)
    (ht : t.length = 16) (k : Nat) (hk : k < 7) (fuel : Nat) :
    ∃ pre : Env, evalStmtList (mkSt (("i", .i64 (Int64.ofNat (2 * (k + 1)))) ::
        preEnv hp0.length x w0 w1 out hv iv) s fs (hp0 ++ [.arr (t.map feVal)]) g)
        ghashTableBody (callWith gcmProg (m + 1)) fuel
      = .ok (mkSt (pre ++ ("i", .i64 (Int64.ofNat (2 * (k + 1 + 1)))) ::
          preEnv hp0.length x w0 w1 out hv iv) s fs
          (hp0 ++ [.arr ((tabStep x t k).map feVal)]) g, .fallthrough) := by
  let calls := callWith gcmProg (m + 1)
  let I := 2 * (k + 1)
  let r3 := rev4 I
  let r4 := rev4 (k + 1)
  let r6 := rev4 (I + 1)
  let d := dblRef (t.getD r4 (0, 0))
  let t1 := t.set r3 d
  let cT := hp0.length
  have h3 : r3 < 16 := rev4_lt _
  have h4 : r4 < 16 := rev4_lt _
  have h6 : r6 < 16 := rev4_lt _
  refine ⟨[("%t8", feVal (d.1 ^^^ x.1, d.2 ^^^ x.2)), ("%t7", .i64 (Int64.ofNat r3)),
    ("%t6", .i64 (Int64.ofNat r6)), ("%t5", feVal d), ("%t4", .i64 (Int64.ofNat r4)),
    ("%t3", .i64 (Int64.ofNat r3))], ?_⟩
  unfold ghashTableBody
  -- %t3 := reverseBits(i)
  refine (evalStmtList_cons _ _ _ _ calls fuel (callTo_fresh_S "%t3" "reverseBits" _
    [.i64 (Int64.ofNat I)] _ _ calls fuel rfl (reverseBits_call m _ I (by omega)) rfl rfl)).trans ?_
  -- %t4 := reverseBits(i / 2)
  refine (evalStmtList_cons _ _ _ _ calls fuel (callTo_fresh_S "%t4" "reverseBits" _
    [.i64 (Int64.ofNat (k + 1))] _ _ calls fuel
    (evalArgs1 _ _ _ (ev_i_lit _ .div 2 _ _ (by omega) nofun nofun rfl (tbl_div k hk)))
    (reverseBits_call m _ (k + 1) (by omega)) rfl rfl)).trans ?_
  -- %t5 := ghashDouble(&productTable[%t4])
  refine (evalStmtList_cons _ _ _ _ calls fuel (callTo_fresh_S "%t5" "ghashDouble" _
    [.hptr cT [.idx r4]] _ _ calls fuel
    (evalArgs1 _ _ _ (by
      simp only [evalExpr, Option.bind_eq_bind]
      rw [resolve_tab _ "%t4" cT r4 rfl rfl (by omega), Option.bind_some,
        readLoc_tab _ _ _ _ _ t r4 (by omega)]
      rfl))
    (ghashDouble_call m _ (.hptr cT [.idx r4]) (.heap cT [.idx r4]) _ rfl
      (readLoc_tab _ _ _ _ _ t r4 (by omega))) rfl rfl)).trans ?_
  -- productTable[%t3] = %t5
  refine (evalStmtList_cons _ _ _ _ calls fuel (store_S _ (.var "%t5") (feVal d)
    (.heap cT [.idx r3]) _ calls fuel rfl rfl (resolve_tab _ "%t3" cT r3 rfl rfl (by omega))
    (writeLoc_tab _ _ _ _ _ t r3 (by omega) d))).trans ?_
  -- %t6 := reverseBits(i + 1)
  refine (evalStmtList_cons _ _ _ _ calls fuel (callTo_fresh_S "%t6" "reverseBits" _
    [.i64 (Int64.ofNat (I + 1))] _ _ calls fuel
    (evalArgs1 _ _ _ (ev_i_lit _ .add 1 _ _ (by omega) nofun nofun rfl (tbl_add1 k hk)))
    (reverseBits_call m _ (I + 1) (by omega)) rfl rfl)).trans ?_
  -- %t7 := reverseBits(i)
  refine (evalStmtList_cons _ _ _ _ calls fuel (callTo_fresh_S "%t7" "reverseBits" _
    [.i64 (Int64.ofNat I)] _ _ calls fuel rfl (reverseBits_call m _ I (by omega)) rfl rfl)).trans ?_
  -- %t8 := ghashAdd(&productTable[%t7], &x)
  have ht1 : t1.length = 16 := by simp [t1, ht]
  have hd1 : t1.getD r3 (0, 0) = d := getD_set_self t r3 d (by omega)
  refine (evalStmtList_cons _ _ _ _ calls fuel (callTo_fresh_S "%t8" "ghashAdd" _
    [.hptr cT [.idx r3], .ptr ⟨fs.length, "x", []⟩] _ _ calls fuel
    (by
      simp only [evalArgs]
      rw [ev_addr_var _ _ _ _ _ "x" (feVal x) rfl]
      simp only [evalExpr, Option.bind_eq_bind]
      rw [resolve_tab _ "%t7" cT r3 rfl rfl (by omega), Option.bind_some,
        readLoc_tab _ _ _ _ _ t1 r3 (by omega)]
      rfl)
    (ghashAdd_call m _ (.hptr cT [.idx r3]) (.ptr ⟨fs.length, "x", []⟩) (.heap cT [.idx r3])
      (.frame ⟨fs.length, "x", []⟩) _ x rfl rfl (readLoc_tab _ _ _ _ _ t1 r3 (by omega))
      (by rw [readLoc_frame_cur _ _ _ _ _ _ rfl]; rfl)) rfl rfl)).trans ?_
  -- productTable[%t6] = %t8
  rw [hd1]
  refine (evalStmtList_cons _ _ _ _ calls fuel (store_S _ (.var "%t8") (feVal (d.1 ^^^ x.1, d.2 ^^^ x.2))
    (.heap cT [.idx r6]) _ calls fuel rfl rfl (resolve_tab _ "%t6" cT r6 rfl rfl (by omega))
    (writeLoc_tab _ _ _ _ _ t1 r6 (by omega) _))).trans ?_
  -- i += 2
  refine (evalStmtList_cons _ _ _ _ calls fuel (compound_S .add "i" (.lit 2)
    (.i64 (Int64.ofNat (2 * (k + 1 + 1)))) _ calls fuel
    (ev_i_lit _ .add 2 _ _ (by omega) nofun nofun rfl (tbl_add2 k hk)) rfl)).trans ?_
  exact evalStmtList_nil _ _ _

theorem tabK_succ (x : FE) (k : Nat) : tabK x (k + 1) = tabStep x (tabK x k) k := by
  rw [tabK, List.range_succ, List.foldl_append]
  rfl

#guard decide (7 ≤ defaultLoopFuel)
theorem fuel7 : 7 ≤ defaultLoopFuel := by decide

/-- **`ghash`'s table loop**: from `table[reverseBits(1)] = x`, seven
    iterations leave `tableRef x`, the products of `x` by the sixteen
    four-bit polynomials. -/
theorem ghashTable_eq (m : Nat) (x : FE) (w0 w1 : UInt64) (out hv iv : GoValue) (s : Store)
    (fs : List Env) (hp0 : List GoValue) (g : List (String × Nat)) :
    evalStmt (mkSt (preEnv hp0.length x w0 w1 out hv iv) s fs
        (hp0 ++ [.arr (((List.replicate 16 ((0, 0) : FE)).set (rev4 1) x).map feVal)]) g)
        ghashTableLoop (callWith gcmProg (m + 1)) defaultLoopFuel
      = .ok (mkSt (preEnv hp0.length x w0 w1 out hv iv) s fs
          (hp0 ++ [.arr ((tableRef x).map feVal)]) g, .fallthrough) ∧
    ProdTableOK (tableRef x) x := by
  refine ⟨?_, tableRef_ok x⟩
  let P : Nat → State → Prop := fun k S =>
    S = mkSt (("i", .i64 (Int64.ofNat (2 * (k + 1)))) :: (preEnv hp0.length x w0 w1 out hv iv)) s fs
      (hp0 ++ [.arr ((tabK x k).map feVal)]) g
  have hcond : ∀ k S, k ≤ 7 → P k S →
      condOf (.bin .lt (.var "i") (.lit 16)) S = .ok (decide (k < 7)) := by
    intro k S hk hS
    subst hS
    have he := ev_i_lit (mkSt (("i", .i64 (Int64.ofNat (2 * (k + 1)))) :: (preEnv hp0.length x w0 w1 out hv iv)) s fs
      (hp0 ++ [.arr ((tabK x k).map feVal)]) g) .lt 16 (2 * (k + 1)) _ (by omega) nofun nofun rfl
      (tbl_lt k hk)
    simp only [condOf, he, reqVal, bind, Except.bind]
  have hstep : ∀ k S, k < 7 → P k S →
      ∃ S', condStep ghashTableBody (callWith gcmProg (m + 1)) defaultLoopFuel S = .ok (S', .fallthrough) ∧
        P (k + 1) S' := by
    intro k S hk hS
    subst hS
    obtain ⟨pre, hb⟩ := tbl_body m x w0 w1 out hv iv s fs hp0 g (tabK x k) (tabK_len x k) k hk
      defaultLoopFuel
    refine ⟨_, ?_, rfl⟩
    simp only [mkSt] at hb ⊢
    simp only [condStep, hb, bind, Except.bind]
    rw [show ((("i", GoValue.i64 (Int64.ofNat (2 * (k + 1)))) :: (preEnv hp0.length x w0 w1 out hv iv)) : Env).length
        = ((("i", GoValue.i64 (Int64.ofNat (2 * (k + 1 + 1)))) :: (preEnv hp0.length x w0 w1 out hv iv)) : Env).length from rfl,
      scopeOut_append, tabK_succ]
  obtain ⟨S7, hloop, hS7⟩ := forCond_pure_idx (mkSt (("i", .i64 (Int64.ofNat 2)) :: (preEnv hp0.length x w0 w1 out hv iv)) s fs
    (hp0 ++ [.arr ((tabK x 0).map feVal)]) g) (.bin .lt (.var "i") (.lit 16)) ghashTableBody
    (callWith gcmProg (m + 1)) defaultLoopFuel 7 P hcond hstep rfl fuel7
  subst hS7
  have hd := define_val_S (e := (preEnv hp0.length x w0 w1 out hv iv)) (s := s) (fs := fs)
    (hp := hp0 ++ [.arr ((tabK x 0).map feVal)]) (g := g) "i" (.conv .int (.lit 2))
    (.i64 (Int64.ofNat 2)) (callWith gcmProg (m + 1)) defaultLoopFuel rfl rfl
  have := ifElse_true_S (e := (preEnv hp0.length x w0 w1 out hv iv)) (s := s) (fs := fs) (hp := hp0 ++ [.arr ((tabK x 0).map feVal)])
    (g := g) (.boolLit true) _ [] _ _ .fallthrough (callWith gcmProg (m + 1)) defaultLoopFuel rfl
    ((evalStmtList_cons _ _ _ _ _ _ hd).trans ((evalStmtList_cons _ _ _ _ _ _ hloop).trans
      (evalStmtList_nil _ _ _)))
  rw [scopeOut_cons _ _ _ rfl, tabK_seven] at this
  exact this



/-! ## `ghash` -/

theorem be64Of_take8 (b : List UInt8) : be64Of (b.take 8) = be64Of b := by
  have h : ∀ i < 8, (b.take 8).getD i 0 = b.getD i 0 := fun i hi => by
    simp [List.getD, hi]
  simp only [be64Of, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
    h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

/-- `x[a:b]` for `x` a heap pointer to an array at any path. -/
theorem evalExpr_slice_ptr (st : State) (x : String) (c : Nat) (q : List Step) (es : List GoValue)
    (lo hi : GoExpr) (a b : Nat) (hx : st.env.lookup x = some (.hptr c q))
    (hr : readLoc st (.heap c q) = some (.arr es))
    (ha : natOperand lo (evalExpr st lo) = some a) (hb : natOperand hi (evalExpr st hi) = some b)
    (hab : a ≤ b) (hbx : b ≤ es.length) :
    evalExpr st (.slice (.var x) lo hi) = some (.hslice c q a (b - a) (es.length - a)) := by
  simp only [evalExpr, hx, ha, hb, Option.bind_eq_bind, Option.bind_some, sliceVal, hr, hab, hbx,
    and_self, ite_true]

theorem natOperand_lit (st : State) (n : Nat) (h : n < 2 ^ 64) :
    natOperand (.lit n) (evalExpr st (.lit n)) = some n := by
  simp [natOperand, litLike, h]

/-- The heap cell of a range read lies in the heap. -/
theorem readRange_cell_lt (st : State) (c : Nat) (q : List Step) (o l : Nat) (vs : List GoValue)
    (h : readRange st c q o l = some vs) : c < st.heap.length := by
  obtain ⟨v0, es, hc, -⟩ := readRange_inv h
  exact nth?_lt _ _ _ hc

/-- `ghash` up to its table loop: the table cell, `x` from the two big-endian
    words of `H`, and `table[reverseBits(1)] = x`. -/
theorem ghash_pre (m : Nat) (out iv : GoValue) (s : Store) (F : List Env) (hp : List GoValue)
    (g : List (String × Nat)) (ch : Nat) (qh : List Step) (hb : List UInt8)
    (hh : readRange (mkSt [] s F hp g) ch qh 0 16 = some (hb.map .u8)) (fuel : Nat) :
    evalStmtList (mkSt [("out", out), ("H", .hptr ch qh), ("inputs", iv)] s F hp g) ghashPre
        (callWith gcmProg (m + 1)) fuel
      = .ok (mkSt (preEnv hp.length (feOfBytes hb) (be64Of hb) (be64Of (hb.drop 8)) out
          (.hptr ch qh) iv) s F
          (hp ++ [.arr (((List.replicate 16 ((0, 0) : FE)).set (rev4 1) (feOfBytes hb)).map feVal)])
          g, .fallthrough) := by
  let calls := callWith gcmProg (m + 1)
  let z := GoValue.arr ((List.replicate 16 ((0, 0) : FE)).map feVal)
  obtain ⟨v0, es, hc0, hq, hl, hes⟩ := readRange_inv hh
  have hc : nth? hp ch = some v0 := hc0
  have hrl : ∀ e : Env, readLoc (mkSt e s F (hp ++ [z]) g) (.heap ch qh) = some (.arr es) := by
    intro e
    simp only [readLoc, mkSt, nth?_append_left _ _ _ (nth?_lt _ _ _ hc), hc, Option.bind_eq_bind,
      Option.bind_some, hq]
  have hR : ∀ (e : Env) (o l : Nat), readRange (mkSt e s F (hp ++ [z]) g) ch qh o l
      = readRange (mkSt [] s F hp g) ch qh o l := fun e o l =>
    readRange_cell _ _ ch qh o l (nth?_append_left _ _ _ (nth?_lt _ _ _ hc))
  have hb8 : readRange (mkSt [] s F hp g) ch qh 0 8 = some ((hb.take 8).map .u8) := by
    rw [show (0 : Nat) = 0 + 0 from rfl, readRange_sub _ ch qh 0 16 _ 0 8 hh (by omega)]
    simp [List.map_take]
  have hb8' : readRange (mkSt [] s F hp g) ch qh 8 8 = some ((hb.drop 8).map .u8) := by
    have hbl : hb.length = 16 := by simpa using Go.Gate.AesDeps.readRange_len hh
    rw [show (8 : Nat) = 0 + 8 from rfl, readRange_sub _ ch qh 0 16 _ 8 8 hh (by omega),
      List.map_drop, List.take_of_length_le (by simp; omega)]
  let E0 : Env := [("out", out), ("H", .hptr ch qh), ("inputs", iv)]
  let cT := hp.length
  let E1 : Env := ("productTable", .hptr cT []) :: E0
  let w0 := be64Of hb
  let w1 := be64Of (hb.drop 8)
  have s1 : evalStmt (mkSt E0 s F hp g) (.varDeclHeap "productTable" (.array 16 feT)) calls fuel
      = .ok (mkSt E1 s F (hp ++ [z]) g, .fallthrough) := by
    rw [varDeclHeap_eq _ _ _ z _ _ rfl]
    rfl
  have hc0 := beUint64_call m (mkSt E1 s F (hp ++ [z]) g) ch qh 0 8 (es.length - 0) (hb.take 8)
    ((hR _ 0 8).trans hb8) (by omega)
  rw [be64Of_take8] at hc0
  have s2 : evalStmt (mkSt E1 s F (hp ++ [z]) g) (.callTo (some (.var "%t0")) "byteorder.BEUint64"
      [.slice (.var "H") (.lit 0) (.lit 8)]) calls fuel
      = .ok (mkSt (("%t0", .u64 w0) :: E1) s F (hp ++ [z]) g, .fallthrough) :=
    callTo_fresh_S "%t0" "byteorder.BEUint64" _ [.hslice ch qh 0 8 (es.length - 0)] _ _ calls fuel
      (evalArgs1 _ _ _ (evalExpr_slice_ptr _ "H" ch qh es (.lit 0) (.lit 8) 0 8 rfl (hrl _)
        (natOperand_lit _ 0 (by omega)) (natOperand_lit _ 8 (by omega)) (by omega) (by omega)))
      hc0 rfl rfl
  have hc1 := beUint64_call m (mkSt (("%t0", .u64 w0) :: E1) s F (hp ++ [z]) g) ch qh 8 8
    (es.length - 8) (hb.drop 8) ((hR _ 8 8).trans hb8') (by omega)
  have s3 : evalStmt (mkSt (("%t0", .u64 w0) :: E1) s F (hp ++ [z]) g)
      (.callTo (some (.var "%t1")) "byteorder.BEUint64" [.slice (.var "H") (.lit 8) (.lit 16)])
      calls fuel
      = .ok (mkSt (("%t1", .u64 w1) :: ("%t0", .u64 w0) :: E1) s F (hp ++ [z]) g, .fallthrough) :=
    callTo_fresh_S "%t1" "byteorder.BEUint64" _ [.hslice ch qh 8 8 (es.length - 8)] _ _ calls fuel
      (evalArgs1 _ _ _ (evalExpr_slice_ptr _ "H" ch qh es (.lit 8) (.lit 16) 8 16 rfl (hrl _)
        (natOperand_lit _ 8 (by omega)) (natOperand_lit _ 16 (by omega)) (by omega) (by omega)))
      hc1 rfl rfl
  have s4 : evalStmt (mkSt (("%t1", .u64 w1) :: ("%t0", .u64 w0) :: E1) s F (hp ++ [z]) g)
      (.define "x" (.strctLit [("low", .var "%t0"), ("high", .var "%t1")])) calls fuel
      = .ok (mkSt (("x", feVal (w0, w1)) :: ("%t1", .u64 w1) :: ("%t0", .u64 w0) :: E1) s F
          (hp ++ [z]) g, .fallthrough) :=
    define_val_S "x" _ _ calls fuel (by rw [evalExpr_strctLit]; rfl) rfl
  have s5 : evalStmt (mkSt (("x", feVal (w0, w1)) :: ("%t1", .u64 w1) :: ("%t0", .u64 w0) :: E1) s F
      (hp ++ [z]) g) (.callTo (some (.var "%t2")) "reverseBits" [.conv .int (.lit 1)]) calls fuel
      = .ok (mkSt (preEnv cT (w0, w1) w0 w1 out (.hptr ch qh) iv) s F (hp ++ [z]) g,
          .fallthrough) :=
    callTo_fresh_S "%t2" "reverseBits" _ [.i64 (Int64.ofNat 1)] _ _ calls fuel rfl
      (reverseBits_call m _ 1 (by omega)) rfl rfl
  have s6 : evalStmt (mkSt (preEnv cT (w0, w1) w0 w1 out (.hptr ch qh) iv) s F (hp ++ [z]) g)
      (.store (.idx (.deref (.var "productTable")) (.var "%t2")) (.var "x")) calls fuel
      = .ok (mkSt (preEnv cT (w0, w1) w0 w1 out (.hptr ch qh) iv) s F
          (hp ++ [.arr (((List.replicate 16 ((0, 0) : FE)).set (rev4 1) (w0, w1)).map feVal)]) g,
          .fallthrough) :=
    store_S _ (.var "x") (feVal (w0, w1)) (.heap cT [.idx (rev4 1)]) _ calls fuel rfl rfl
      (resolve_tab _ "%t2" cT (rev4 1) rfl rfl (Nat.lt_trans (rev4_lt 1) (by omega)))
      (writeLoc_tab _ _ _ hp _ (List.replicate 16 ((0, 0) : FE)) (rev4 1)
        (by rw [List.length_replicate]; exact rev4_lt 1) (w0, w1))
  rw [ghashPre, evalStmtList_cons _ _ _ _ _ _ s1, evalStmtList_cons _ _ _ _ _ _ s2,
    evalStmtList_cons _ _ _ _ _ _ s3, evalStmtList_cons _ _ _ _ _ _ s4,
    evalStmtList_cons _ _ _ _ _ _ s5, evalStmtList_cons _ _ _ _ _ _ s6]
  exact evalStmtList_nil _ _ _

theorem grows_nth (a b : List GoValue) (h : Grows a b) (c : Nat) (hc : c < a.length) :
    nth? b c = nth? a c := by
  rw [← h.2, nth?_eq_getElem?, nth?_eq_getElem?, List.getElem?_take_of_lt hc]

theorem grows_gcm (a b : List GoValue) (g : List (String × Nat)) (hG : GcmOK a g) (h : Grows a b) :
    GcmOK b g := by
  have h12 := nth?_lt _ _ _ hG.2.2.2.2
  exact hG.of_take (take_of_nth _ _ 13 fun i hi => grows_nth a b h i (by omega))

theorem flatten_zpad_len (ds : List (List UInt8)) : (ds.map zpad).flatten.length % 16 = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append]
    have := zpad_len d
    omega

theorem take_succ_flatten (ds : List (List UInt8)) (j : Nat) (hj : j < ds.length) :
    ((ds.take (j + 1)).map zpad).flatten = ((ds.take j).map zpad).flatten ++ zpad (ds.getD j []) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.map_append, List.flatten_append]
  simp [List.getD, List.getElem?_eq_getElem hj]

/-- `ghash`'s loop over its inputs: `y` from zero, `ghashUpdate` on each. -/
theorem ghash_range (n : Nat) (x : FE) (w0 w1 : UInt64) (out hv : GoValue) (s : Store)
    (F : List Env) (hp : List GoValue) (g : List (String × Nat)) (hG : GcmOK hp g) (ci : Nat)
    (ins : List GoValue) (ds : List (List UInt8)) (hin : nth? hp ci = some (.arr ins))
    (hdl : ds.length = ins.length)
    (hds : ∀ j < ins.length, ∃ (c : Nat) (q : List Step) (o l cp : Nat),
      nth? ins j = some (.hslice c q o l cp) ∧ l ≤ cp ∧ l < 2 ^ 36 ∧
      readRange (mkSt [] s F hp g) c q o l = some ((ds.getD j []).map .u8))
    (hk : ins.length < 2 ^ 63) :
    ∃ (Y : FE) (hp' : List GoValue),
      feBlock Y = ghashFrom (feBlock x) 0 (ds.map zpad).flatten ∧
      Grows (hp ++ [.arr ((tableRef x).map feVal)]) hp' ∧
      evalStmtList (mkSt (preEnv hp.length x w0 w1 out hv (.hslice ci [] 0 ins.length ins.length)) s
          F (hp ++ [.arr ((tableRef x).map feVal)]) g) ghashRange (callWith gcmProg (n + 3))
          defaultLoopFuel
        = .ok (mkSt (("y", feVal Y) :: preEnv hp.length x w0 w1 out hv
            (.hslice ci [] 0 ins.length ins.length)) s F hp' g, .fallthrough) := by
  let K := ins.length
  let cT := hp.length
  let hp1 := hp ++ [GoValue.arr ((tableRef x).map feVal)]
  let EP := preEnv cT x w0 w1 out hv (.hslice ci [] 0 K K)
  let H := feBlock x
  let calls := callWith gcmProg (n + 3)
  have hcT : nth? hp1 cT = some (.arr ((tableRef x).map feVal)) :=
    (nth?_append_right hp _ 0).trans rfl
  have hci : ci < hp.length := nth?_lt _ _ _ hin
  let P : Nat → State → Prop := fun j S => ∃ (Y : FE) (hpj : List GoValue),
    feBlock Y = ghashFrom H 0 ((ds.take j).map zpad).flatten ∧ Grows hp1 hpj ∧
    S = mkSt (("y", feVal Y) :: EP) s F hpj g
  have hstep : ∀ j S, j < K → P j S → ∃ S', rangeStep "%t9" (some "input")
      (.hslice ci [] 0 K K) ghashRangeBody calls defaultLoopFuel j S = .ok (S', .fallthrough) ∧
      P (j + 1) S' := by
    rintro j S hj ⟨Y, hpj, hY, hgr, rfl⟩
    obtain ⟨c, q, o, l, cp, hjh, hlc, hl36, hrr⟩ := hds j hj
    let h : GoValue := .hslice c q o l cp
    let E : Env := ("y", feVal Y) :: EP
    let Ej : Env := ("input", h) :: ("%t9", .i64 (Int64.ofNat j)) :: E
    have hcj : nth? hpj ci = some (.arr ins) := by
      rw [grows_nth _ _ hgr ci (by simp [hp1]; omega), nth?_append_left _ _ _ hci, hin]
    have hGj : GcmOK hpj g := grows_gcm hp1 hpj g (hG.append _) hgr
    have htabj : readPath (.arr hpj) (.idx cT :: []) = some (.arr ((tableRef x).map feVal)) := by
      rw [readPath_arr, grows_nth _ _ hgr cT (by simp [hp1, cT]), hcT]
      rfl
    have hcl : c < hp.length := readRange_cell_lt _ c q o l _ hrr
    have hrrj : readRange (mkSt Ej s F hpj g) c q o l = some ((ds.getD j []).map .u8) := by
      rw [readRange_cell _ (mkSt [] s F hp g) c q o l
        (by simp only [mkSt]; rw [grows_nth _ _ hgr c (by simp [hp1]; omega),
          nth?_append_left _ _ _ hcl])]
      exact hrr
    have hyj : readLoc (mkSt Ej s F hpj g) (.frame ⟨F.length, "y", []⟩) = some (feVal Y) := by
      rw [readLoc_frame_cur _ _ _ _ _ _ rfl]
      rfl
    obtain ⟨Y', st1, xs, hY', hw1, hinv⟩ := ghashUpdate_call n (mkSt Ej s F hpj g) hGj
      (.hptr cT []) (.ptr ⟨F.length, "y", []⟩) cT [] (.frame ⟨F.length, "y", []⟩) (tableRef x) x Y
      c q o l cp (ds.getD j []) rfl htabj (tableRef_ok x) rfl hyj trivial hrrj hlc hl36
    let Ej' : Env := ("input", h) :: ("%t9", .i64 (Int64.ofNat j)) :: ("y", feVal Y') :: EP
    have hw2 : writeLoc (mkSt Ej s F hpj g) (.frame ⟨F.length, "y", []⟩) (feVal Y')
        = some (mkSt Ej' s F hpj g) :=
      writeLoc_frame_cur _ _ _ _ _ _ ⟨F.length, "y", []⟩ _ rfl
        (updVar_append_cons [("input", h), ("%t9", .i64 (Int64.ofNat j))] EP "y" (feVal Y)
          (feVal Y') _ rfl rfl)
    rw [hw2] at hw1
    cases hw1
    have ha : evalArgs (mkSt Ej s F hpj g)
        [.addr (.deref (.var "productTable")), .addr (.var "y"), .var "input"]
        = some [.hptr cT [], .ptr ⟨F.length, "y", []⟩, h] := by
      have h1 : evalExpr (mkSt Ej s F hpj g) (.addr (.deref (.var "productTable")))
          = some (.hptr cT []) := by
        simp only [evalExpr, Option.bind_eq_bind]
        rw [resolvePlace_deref_var _ "productTable" (.hptr cT []) (.heap cT []) rfl rfl]
        simp only [Option.bind_some, readLoc, mkSt]
        rw [grows_nth _ _ hgr cT (by simp [hp1, cT]), hcT]
        rfl
      simp only [evalArgs, h1, ev_addr_var Ej s F hpj g "y" (feVal Y) rfl, Option.bind_eq_bind,
        Option.bind_some]
      rfl
    have hb : evalStmtList (mkSt Ej s F hpj g) ghashRangeBody calls defaultLoopFuel
        = .ok (mkSt Ej' s F (hpj ++ xs) g, .fallthrough) := by
      rw [ghashRangeBody, evalStmtList_cons _ _ _ _ _ _
        (call_SF _ _ _ _ _ _ _ _ "ghashUpdate" _ _ none calls defaultLoopFuel ha hinv)]
      exact evalStmtList_nil _ _ _
    refine ⟨_, rangeStep_hslice "%t9" "input" ci K ghashRangeBody calls defaultLoopFuel j E s F hpj
      g ins h hcj hjh rfl (("y", feVal Y') :: EP) (hpj ++ xs) Ej' hb
      (scopeOut_append [("input", h), ("%t9", .i64 (Int64.ofNat j))] (("y", feVal Y') :: EP)),
      Y', hpj ++ xs, ?_, hgr.trans (Grows.append hpj xs), rfl⟩
    have hj' : j < ds.length := by omega
    rw [hY', hY, take_succ_flatten ds j hj']
    have hm := flatten_zpad_len (ds.take j)
    exact (ghashFrom_append H (((ds.take j).map zpad).flatten.length / 16) 0 _ _
      (by omega)).symm
  have hP0 : P 0 (mkSt (("y", feVal (0, 0)) :: EP) s F hp1 g) :=
    ⟨(0, 0), hp1, by rw [feBlock_zero, List.take_zero, List.map_nil, List.flatten_nil,
      ghashFrom_nil], Grows.refl _, rfl⟩
  obtain ⟨Sk, hloop, ⟨Y, hpk, hY, hgr, rfl⟩⟩ := forRange_hslice_idx
    (mkSt (("y", feVal (0, 0)) :: EP) s F hp1 g) "%t9" "input" (.var "inputs") ghashRangeBody calls
    defaultLoopFuel ci K hk rfl P hP0 hstep
  refine ⟨Y, hpk, ?_, hgr, ?_⟩
  · rw [hY, List.take_of_length_le (by omega)]
  · rw [ghashRange, evalStmtList_cons _ _ _ _ _ _ (varDecl_S "y" feT (feVal (0, 0)) _ _ rfl),
      evalStmtList_cons _ _ _ _ _ _ hloop]
    exact evalStmtList_nil _ _ _

/-- A change at a cell, with cells appended after it. -/
theorem modP_cells_append (a a' r : List GoValue) (c : Nat) (q : List Step)
    (f : GoValue → Option GoValue) (h : modP (.arr a) (.idx c :: q) f = some (.arr a')) :
    modP (.arr (a ++ r)) (.idx c :: q) f = some (.arr (a' ++ r)) := by
  rcases modP_cons h with ⟨es, i, x, e, es', h1, h2, h3, h4, h5, h6⟩ | ⟨_, _, _, _, _, h1, _⟩
  · cases h1; cases h2; cases h6
    simp only [modP, nth?_append_left _ _ _ (nth?_lt _ _ _ h3), h3, h4,
      setNth?_append_left r _ _ _ _ h5, Option.bind_eq_bind, Option.bind_some]
    rfl
  · cases h1

theorem grows_split (a b : List GoValue) (h : Grows a b) : b = a ++ b.drop a.length := by
  conv => lhs; rw [← List.take_append_drop a.length b, h.2]

/-- `ghash`'s two stores of `y` into `out`. -/
theorem ghash_post (n : Nat) (Y : FE) (E : Env) (s : Store) (F : List Env) (hp : List GoValue)
    (g : List (String × Nat)) (co : Nat) (qo : List Step) (ob : List UInt8)
    (hy : E.lookup "y" = some (feVal Y)) (hout : E.lookup "out" = some (.hptr co qo))
    (hc : readPath (.arr hp) (.idx co :: qo) = some (.arr (ob.map .u8))) (hob : ob.length = 16) :
    ∃ hp2, modP (.arr hp) (.idx co :: qo) (fun _ => some (.arr ((beBytes Y.1 ++ beBytes Y.2).map .u8)))
        = some (.arr hp2) ∧
      evalStmtList (mkSt E s F hp g) ghashPost (callWith gcmProg (n + 3)) defaultLoopFuel
        = .ok (mkSt E s F hp2 g, .fallthrough) := by
  let calls := callWith gcmProg (n + 3)
  have hr0 : readLoc (mkSt E s F hp g) (.heap co qo) = some (.arr (ob.map .u8)) := hc
  obtain ⟨hp1, hm1, hr1, hi1⟩ := bePutUint64_call (n + 2) (mkSt E s F hp g) co qo 0 (16 - 0)
    ((ob.map GoValue.u8).length - 0) ob Y.1 hc (by omega) (by omega)
  let ob1 := ob.take 0 ++ beBytes Y.1 ++ ob.drop (0 + 8)
  have hob1 : ob1.length = 16 := by simp [ob1, Go.Gate.Sha512Put.beBytes_length, hob]
  have s1 : evalStmt (mkSt E s F hp g) (.call "byteorder.BEPutUint64"
      [.slice (.var "out") (.lit 0) (.lit 16), .load (.fld (.var "y") "low")]) calls defaultLoopFuel
      = .ok (mkSt E s F hp1 g, .fallthrough) :=
    call_S _ _ [.hslice co qo 0 (16 - 0) ((ob.map GoValue.u8).length - 0), .u64 Y.1] none hp1 calls
      defaultLoopFuel
      (by
        simp only [evalArgs, evalExpr_slice_ptr _ "out" co qo _ (.lit 0) (.lit 16) 0 16 hout hr0
          (natOperand_lit _ 0 (by omega)) (natOperand_lit _ 16 (by omega)) (by omega)
          (by simp [hob]), rd_local_fld, hy, Option.bind_eq_bind, Option.bind_some]
        rfl)
      hi1
  have hr1' : readLoc (mkSt E s F hp1 g) (.heap co qo) = some (.arr (ob1.map .u8)) := hr1
  obtain ⟨hp2, hm2, -, hi2⟩ := bePutUint64_call (n + 2) (mkSt E s F hp1 g) co qo 8 (16 - 8)
    ((ob1.map GoValue.u8).length - 8) ob1 Y.2 hr1 (by omega) (by omega)
  have s2 : evalStmt (mkSt E s F hp1 g) (.call "byteorder.BEPutUint64"
      [.slice (.var "out") (.lit 8) (.lit 16), .load (.fld (.var "y") "high")]) calls defaultLoopFuel
      = .ok (mkSt E s F hp2 g, .fallthrough) :=
    call_S _ _ [.hslice co qo 8 (16 - 8) ((ob1.map GoValue.u8).length - 8), .u64 Y.2] none hp2 calls
      defaultLoopFuel
      (by
        simp only [evalArgs, evalExpr_slice_ptr _ "out" co qo _ (.lit 8) (.lit 16) 8 16 hout hr1'
          (natOperand_lit _ 8 (by omega)) (natOperand_lit _ 16 (by omega)) (by omega)
          (by simp [hob1]), rd_local_fld, hy, Option.bind_eq_bind, Option.bind_some]
        rfl)
      hi2
  have hbytes : ob1.take 8 ++ beBytes Y.2 ++ ob1.drop (8 + 8) = beBytes Y.1 ++ beBytes Y.2 := by
    have hl := Go.Gate.Sha512Put.beBytes_length Y.1
    have h1 : ob1.take 8 = beBytes Y.1 := by
      simp only [ob1, List.take_zero, List.nil_append]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have h2 : ob1.drop (8 + 8) = [] := List.drop_eq_nil_of_le (by omega)
    rw [h1, h2, List.append_nil]
  refine ⟨hp2, ?_, ?_⟩
  · have hm1' : modP (.arr hp) (.idx co :: qo) (fun _ => some (.arr (ob1.map .u8)))
        = some (.arr hp1) := hm1
    have hm2' : modP (.arr hp1) (.idx co :: qo)
        (fun _ => some (.arr ((ob1.take 8 ++ beBytes Y.2 ++ ob1.drop (8 + 8)).map .u8)))
        = some (.arr hp2) := hm2
    rw [← hm2', modP_modP _ _ _ _ _ hm1', hbytes]
    rfl
  · rw [ghashPost, evalStmtList_cons _ _ _ _ _ _ s1, evalStmtList_cons _ _ _ _ _ _ s2]
    exact evalStmtList_nil _ _ _

/-- **Theorem 2: `ghash`.** From any state holding the package variables,
    `ghash(out, H, inputs...)` writes to `out` the SP 800-38D GHASH, under the
    hash subkey `H`, of the inputs each zero-padded to a multiple of sixteen
    bytes, and the heap only gains fresh cells beyond that write. -/
theorem ghash_call (n : Nat) (st : State) (hG : GcmOK st.heap st.globals)
    (co ch ci : Nat) (qo qh : List Step) (hb ob : List UInt8) (ins : List GoValue)
    (ds : List (List UInt8))
    (hin : readPath (.arr st.heap) [.idx ci] = some (.arr ins))
    (hdl : ds.length = ins.length)
    (hds : ∀ j < ins.length, ∃ (c : Nat) (q : List Step) (o l cp : Nat),
      nth? ins j = some (.hslice c q o l cp) ∧ l ≤ cp ∧ l < 2 ^ 36 ∧
      readRange st c q o l = some ((ds.getD j []).map .u8))
    (hk : ins.length < 2 ^ 63)
    (hh : readRange st ch qh 0 16 = some (hb.map .u8))
    (hout : readPath (.arr st.heap) (.idx co :: qo) = some (.arr (ob.map .u8)))
    (hob : ob.length = 16) (hco : 13 ≤ co) :
    ∃ hp0 hp',
      modP (.arr st.heap) (.idx co :: qo)
          (fun _ => some (.arr ((ofBlock (Spec.GCM.ghash (toBlock hb) (ds.map zpad).flatten)).map
            .u8))) = some (.arr hp0) ∧
      Grows hp0 hp' ∧ GcmOK hp' st.globals ∧
      invoke gcmProg (callWith gcmProg (n + 3)) "ghash"
          [.hptr co qo, .hptr ch qh, .hslice ci [] 0 ins.length ins.length] st
        = .ok (none, { st with heap := hp' }) := by
  let K := ins.length
  let s := st.store
  let F := st.frames ++ [st.env]
  let g := st.globals
  let hp := st.heap
  let x := feOfBytes hb
  let w0 := be64Of hb
  let w1 := be64Of (hb.drop 8)
  let out : GoValue := .hptr co qo
  let hv : GoValue := .hptr ch qh
  let iv : GoValue := .hslice ci [] 0 K K
  let E0 : Env := [("out", out), ("H", hv), ("inputs", iv)]
  let calls := callWith gcmProg (n + 3)
  -- the statements before the table loop
  have hpre := ghash_pre (n + 2) out iv s F hp g ch qh hb
    ((readRange_of_heap_eq _ st rfl ch qh 0 16).trans hh) defaultLoopFuel
  -- the table loop
  have htbl := (ghashTable_eq (n + 2) x w0 w1 out hv iv s F hp g).1
  -- the loop over the inputs
  obtain ⟨Y, hpk, hY, hgr, hrange⟩ := ghash_range n x w0 w1 out hv s F hp g hG ci ins ds
    (by rw [readPath_arr] at hin
        obtain ⟨a, ha, hr⟩ := bind_eq_some_inv hin
        simp only [readPath, Option.some.injEq] at hr
        rw [ha, hr])
    hdl
    (fun j hj => by
      obtain ⟨c, q, o, l, cp, h1, h2, h3, h4⟩ := hds j hj
      exact ⟨c, q, o, l, cp, h1, h2, h3, (readRange_of_heap_eq _ st rfl c q o l).trans h4⟩)
    hk
  -- the stores into `out`
  have hgr0 : Grows hp hpk := (Grows.append hp _).trans hgr
  have hcol : co < hp.length := by
    rw [readPath_arr] at hout
    obtain ⟨a, ha, -⟩ := bind_eq_some_inv hout
    exact nth?_lt _ _ _ ha
  have houtk : readPath (.arr hpk) (.idx co :: qo) = some (.arr (ob.map .u8)) := by
    rw [readPath_arr, grows_nth _ _ hgr0 co hcol, ← readPath_arr]
    exact hout
  obtain ⟨hp2, hm2, hpost⟩ := ghash_post n Y (("y", feVal Y) :: preEnv hp.length x w0 w1 out hv iv)
    s F hpk g co qo ob rfl rfl houtk hob
  -- the whole body
  have hbody : evalStmts (mkSt E0 s F hp g) ghashBody calls
      = .ok (mkSt (("y", feVal Y) :: preEnv hp.length x w0 w1 out hv iv) s F hp2 g, none) := by
    refine evalStmts_of_fallthrough _ _ _ _ _ ?_
    rw [ghashBody, List.append_assoc, List.append_assoc, evalStmtList_append_fuel _ _ _ _ _ _ hpre,
      List.singleton_append, evalStmtList_cons _ _ _ _ _ _ htbl,
      evalStmtList_append_fuel _ _ _ _ _ _ hrange]
    exact hpost
  have hinv := invoke_S gcmProg calls "ghash" _ [out, hv, iv] st none E0 _ hp2 lookup_ghash
    ghash_distinct rfl hbody
  -- the bytes written
  have hbytes : beBytes Y.1 ++ beBytes Y.2
      = ofBlock (Spec.GCM.ghash (toBlock hb) (ds.map zpad).flatten) := by
    rw [← ofBlock_fe, hY, ← ghashFrom_zero]
    show ofBlock (ghashFrom (feBlock (be64Of hb, be64Of (hb.drop 8))) 0 _) = _
    rw [feBlock_be]
  rw [hbytes] at hm2
  obtain ⟨hp0, hm0⟩ := Go.Gate.Sha512Put.modP_heap_of_read hp co qo _
    (.arr ((ofBlock (Spec.GCM.ghash (toBlock hb) (ds.map zpad).flatten)).map .u8)) hout
  have hm0' := modP_cells_append hp hp0 (hpk.drop hp.length) co qo _ hm0
  rw [← grows_split hp hpk hgr0, hm2] at hm0'
  cases hm0'
  refine ⟨hp0, hp0 ++ hpk.drop hp.length, hm0, Grows.append _ _, ?_, hinv⟩
  exact (grows_gcm hp hpk g hG hgr0).write co qo _ hco hm2

/-! ## Checks

  The claims of `updateBlocks_call`, `ghashUpdate_call` and `ghash_call` on
  concrete states, run by the evaluator, against the reference; the table
  the loop builds against `ProdTableOK`. -/

open Go.Phase2.AES (byteCell)
open Go.Phase2.GCM (fullSlice)

/-- Test case 4's `H`. -/
def h4 : FE := feOfBytes (Spec.GCM.hexBytes "b83b533708bf535d0aa6e52980d53b78")

-- The table `ghash` builds for test case 4's `H` is `tableRef`, its entries
-- are the products by the sixteen four-bit polynomials, and `tabList` lists it.
#guard ghashTableCell (Spec.GCM.hexBytes "b83b533708bf535d0aa6e52980d53b78") [[1]]
  == some (.arr ((tableRef h4).map feVal))
#guard (tableRef h4).length == 16 &&
  (List.range 16).all fun j => feBlock ((tableRef h4).getD j (0, 0)) == mul (nibPoly j) (feBlock h4)
#guard [h2, hK, h4].all fun x => tableRef x == tabList x
#guard [h2, hK, h4].all fun x => (List.range 7).all fun k => tabK x (k + 1) == tabStep x (tabK x k) k

-- The bytes of a block and back.
#guard feBlock (feOfBytes (Spec.GCM.hexBytes "afceed0c2b4a6988a7c6e50423426180"))
  == toBlock (Spec.GCM.hexBytes "afceed0c2b4a6988a7c6e50423426180")
#guard [h2, hK, h4].all fun y => ofBlock (feBlock y) == beBytes y.1 ++ beBytes y.2
#guard [h2, hK, h4].all fun y => feOf (feBlock y) == y

/-- The data the checks hash: 48 bytes. -/
def dat : List UInt8 :=
  Spec.GCM.hexBytes ("afceed0c2b4a6988a7c6e504234261809fbeddfc1b3a597897b6d5f4133251708faecdec" ++
    "0b2a4968cbea0928476685a4c3e20120")

/-- A call of `f` on `(&table, y, data[:n])` with the table of `h` in cell 13,
    a field element `y` in cell 14 (or in frame 0 below the running
    function) and the data in cell 15; the claim of `updateBlocks_call` and
    `ghashUpdate_call`: the call returns nothing, `y` holds `feOf` of GHASH of
    `pad data` from `y`, and otherwise the state is the caller's with `y`
    written, cells appended. -/
def updClaim (f : String) (fuel : Nat) (pad : List UInt8 → List UInt8) (h y : FE)
    (data : List UInt8) (inFrame : Bool) : Bool :=
  let c := gcmCells.length
  let hp := gcmCells ++ [.arr ((tableRef h).map feVal), feVal (0x55, 0xaa), byteCell data]
  let (st, py) : State × GoValue :=
    if inFrame then
      (mkSt [("q", .i64 0)] ⟨fun _ => #[]⟩ [[("y", feVal y), ("z", .u64 3)]] hp gcmGlobalIdx,
        .ptr ⟨0, "y", []⟩)
    else
      (mkSt [("q", .i64 0)] ⟨fun _ => #[]⟩ [] (hp.set (c + 1) (feVal y)) gcmGlobalIdx,
        .hptr (c + 1) [])
  let y' := feOf (ghashFrom (feBlock h) (feBlock y) (pad data))
  match ptrLoc py with
  | none => false
  | some ly =>
    match invoke gcmProg (callWith gcmProg fuel) f [.hptr c [], py, fullSlice (c + 2) data.length] st,
        writeLoc st ly (feVal y') with
    | .ok (none, s1), some s2 =>
        s1.env == s2.env && s1.frames == s2.frames && s1.globals == s2.globals &&
          s1.heap.take s2.heap.length == s2.heap && readLoc s1 ly == some (feVal y')
    | _, _ => false

-- `updateBlocks` on 0, 16 and 48 bytes, `y` in a heap cell and in a frame.
#guard [true, false].all fun b => [0, 16, 48].all fun n =>
  updClaim "updateBlocks" 1 id h4 (0x0123456789abcdef, 0xfedcba9876543210) (dat.take n) b
-- `ghashUpdate` on 0, 15, 16, 17 and 33 bytes: the last block zero-padded.
#guard [true, false].all fun b => [0, 15, 16, 17, 33].all fun n =>
  updClaim "ghashUpdate" 2 zpad h4 (0x0123456789abcdef, 0xfedcba9876543210) (dat.take n) b

/-- `ghash(&out, &H, inputs...)` with the cells laid out as `ghashRun` lays
    them out (`out` holding `0x5a`s): the claim of `ghash_call`. The run
    returns nothing; its heap is the caller's with `out`'s cell replaced by
    the reference GHASH of the zero-padded inputs, then fresh cells; and that
    GHASH is `want`. -/
def ghashClaim (h : String) (inputs : List String) (want : String) : Bool :=
  match Go.Phase2.GCM.startState with
  | none => false
  | some st0 =>
    let hb := Spec.GCM.hexBytes h
    let ds := inputs.map Spec.GCM.hexBytes
    let c := st0.heap.length
    let k := ds.length
    let hdrs := GoValue.arr ((List.range k).zip ds |>.map fun (i, b) => fullSlice (c + 2 + i) b.length)
    let cells := [byteCell (List.replicate 16 0x5a), byteCell hb] ++ ds.map byteCell ++ [hdrs]
    let st := { st0 with heap := st0.heap ++ cells }
    let out := ofBlock (Spec.GCM.ghash (toBlock hb) (ds.map zpad).flatten)
    out == Spec.GCM.hexBytes want &&
    match invoke gcmProg (callWith gcmProg 3) "ghash"
        [.hptr c [], .hptr (c + 1) [], fullSlice (c + 2 + k) k] st with
    | .ok (none, st') =>
        st'.heap.take st.heap.length == st.heap.set c (byteCell out) &&
          st'.env == st.env && st'.frames == st.frames && st'.globals == st.globals
    | _ => false

-- The `ghash` vectors of the known answers (go1.24.7), and test case 2's
-- `GHASH(H, {}, C)` (the length block as the third input).
#guard ghashClaim "93b2d1f00f2e4d6c8baac9e807264564" [] "00000000000000000000000000000000"
#guard ghashClaim "93b2d1f00f2e4d6c8baac9e807264564" [""] "00000000000000000000000000000000"
#guard ghashClaim "93b2d1f00f2e4d6c8baac9e807264564" ["af"] "93e170f8ac4cad256e9e7ff7b6b657df"
#guard ghashClaim "93b2d1f00f2e4d6c8baac9e807264564" ["afceed0c2b4a6988a7c6e504234261"]
  "b4377ee4a6eb4895a58ee125f4101113"
#guard ghashClaim "93b2d1f00f2e4d6c8baac9e807264564" ["afceed0c2b4a6988a7c6e50423426180"]
  "725fa90fca4f53a027c414f086aa1448"
#guard ghashClaim "93b2d1f00f2e4d6c8baac9e807264564" ["afceed0c2b4a6988a7c6e504234261809f"]
  "8174d04b521d17c634fdb3e58746f33f"
#guard ghashClaim "93b2d1f00f2e4d6c8baac9e807264564"
  ["afceed0c2b4a6988a7c6e50423426180", "cbea0928476685a4c3e201203f5e7d9c"]
  "f9d8f41164323797ee934cecbe9577b5"
#guard ghashClaim "93b2d1f00f2e4d6c8baac9e807264564"
  ["afceed0c2b4a6988a7c6e504234261809fbeddfc",
   "cbea0928476685a4c3e201203f5e7d9cbbdaf91837567594b3d2f1102f4e6d8cab",
   "e70625446382a1c0dffe1d3c5b7a99b8"]
  "ab648ec058c7f130b07ee11fb57a04ec"
#guard ghashClaim "00000000000000000000000000000000"
  ["afceed0c2b4a6988a7c6e504234261809fbeddfc1b3a597897b6d5f4133251708faecdec0b2a4968"]
  "00000000000000000000000000000000"
#guard ghashClaim "ffffffffffffffffffffffffffffffff"
  ["afceed0c2b4a6988a7c6e504234261809fbeddfc1b3a597897b6d5f4133251708faecdec0b2a4968"]
  "725eb35c8149a45e9372381ad065dcab"
#guard ghashClaim "66e94bd4ef8a2c3b884cfa59ca342b2e"
  ["", "0388dace60b6a392f328c2b971b2fe78", "00000000000000000000000000000080"]
  "f38cbb1ad69223dcc3457ae5b6b0f885"

end Go.Gate.GcmGhash
