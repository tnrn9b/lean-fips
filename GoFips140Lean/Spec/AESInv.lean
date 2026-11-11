/-
  Spec/AESInv.lean — the reference's inverse (FIPS 197 §5.3).

  Two facts about the definitions of Spec/AES.lean, proved from them alone:
  the Equivalent Inverse Cipher with the key schedule of Algorithm 5 computes
  `InvCipher` (§5.3.5), and `InvCipher` undoes `Cipher`.
-/

import GoFips140Lean.Spec.AES
import GoFips140Lean.Spec.AESSbox

namespace Go.Spec.AES

/-! ## Concrete data for the guards -/

private def hexNib (c : Char) : Nat := if c.toNat ≥ 97 then c.toNat - 87 else c.toNat - 48

private def hexB : List Char → List UInt8
  | a :: b :: r => (16 * hexNib a + hexNib b).toUInt8 :: hexB r
  | _ => []

private def hx (s : String) : List UInt8 := hexB s.toList

private def kA1 : List UInt8 := hx "2b7e151628aed2a6abf7158809cf4f3c"
private def kA2 : List UInt8 := hx "8e73b0f7da0e6452c810f32b809079e562f8ead2522c6b7b"
private def kA3 : List UInt8 := hx "603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4"
private def wA1 : List Word := keyExpansion 4 10 kA1
private def wA2 : List Word := keyExpansion 6 12 kA2
private def wA3 : List Word := keyExpansion 8 14 kA3
private def bX : List UInt8 := hx "00112233445566778899aabbccddeeff"
private def bY : List UInt8 := hx "0f1e2d3c4b5a69788796a5b4c3d2e1f0"
private def kC1 : List UInt8 := hx "000102030405060708090a0b0c0d0e0f"
private def kC2 : List UInt8 := hx "000102030405060708090a0b0c0d0e0f1011121314151617"
private def kC3 : List UInt8 :=
  hx "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"
private def sX : St := St.ofBytes bX
private def sY : St := St.ofBytes bY
private def bytesU : List UInt8 := [0x00, 0x01, 0x57, 0x80, 0x83, 0xca, 0xfe, 0xff]

/-! ## GF(2^8) is additive -/

-- The top bit of a byte is clear or set: 256 cases.
#guard (List.range 256).all fun n => n.toUInt8 &&& 0x80 == 0 || n.toUInt8 &&& 0x80 == 0x80
theorem byte_topBit_all :
    ((List.range 256).all fun n => n.toUInt8 &&& 0x80 == 0 || n.toUInt8 &&& 0x80 == 0x80) = true := by
  decide +kernel

#guard bytesU.all fun a => a &&& 0x80 == 0 || a &&& 0x80 == 0x80
theorem byte_topBit (a : UInt8) : a &&& 0x80 = 0 ∨ a &&& 0x80 = 0x80 := by
  obtain ⟨hm, hb⟩ := byte_mem_range256 a
  have h := List.all_eq_true.mp byte_topBit_all _ hm
  rw [hb] at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  exact h

#guard bytesU.all fun a => bytesU.all fun b =>
  (a ^^^ b) &&& 0x80 == (a &&& 0x80) ^^^ (b &&& 0x80)
theorem xor_and_0x80 (a b : UInt8) : (a ^^^ b) &&& 0x80 = (a &&& 0x80) ^^^ (b &&& 0x80) := by
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_and, UInt8.toNat_xor, Nat.and_xor_distrib_right]

#guard bytesU.all fun a => bytesU.all fun b => xtime (a ^^^ b) == xtime a ^^^ xtime b
/-- `xtime` is additive: the shift distributes over XOR, and the reduction
    term depends only on the top bit, which XOR adds. -/
theorem xtime_xor (a b : UInt8) : xtime (a ^^^ b) = xtime a ^^^ xtime b := by
  unfold xtime
  rw [UInt8.shiftLeft_xor, xor_and_0x80]
  have h80 : ((0x80 : UInt8) = 0) = False := eq_false (by simp)
  rcases byte_topBit a with ha | ha <;> rcases byte_topBit b with hb | hb <;> rw [ha, hb] <;>
    simp only [UInt8.xor_self, UInt8.zero_xor, UInt8.xor_zero, h80, ↓reduceIte]
  · ac_rfl
  · ac_rfl
  · rw [show ∀ x y : UInt8, (x ^^^ 0x1b) ^^^ (y ^^^ 0x1b) = x ^^^ y ^^^ (0x1b ^^^ 0x1b)
      from fun x y => by ac_rfl, UInt8.xor_self, UInt8.xor_zero]

#guard bytesU.all fun a => bytesU.all fun b => (List.range 8).all fun i =>
  Nat.repeat xtime i (a ^^^ b) == Nat.repeat xtime i a ^^^ Nat.repeat xtime i b
theorem repeat_xtime_xor (i : Nat) (a b : UInt8) :
    Nat.repeat xtime i (a ^^^ b) = Nat.repeat xtime i a ^^^ Nat.repeat xtime i b := by
  induction i with
  | zero => rfl
  | succ n ih => simp only [Nat.repeat, ih, xtime_xor]

#guard bytesU.all fun a => bytesU.all fun a' => bytesU.all fun b =>
  [[0, 3], [7, 1, 2], [], [5, 5]].all fun l => [0, 0x5a].all fun acc =>
  (l.foldl (fun acc i => if b &&& ((1 : UInt8) <<< i.toUInt8) = 0 then acc
      else acc ^^^ Nat.repeat xtime i a) acc ^^^
    l.foldl (fun acc i => if b &&& ((1 : UInt8) <<< i.toUInt8) = 0 then acc
      else acc ^^^ Nat.repeat xtime i a') 0x33) ==
    l.foldl (fun acc i => if b &&& ((1 : UInt8) <<< i.toUInt8) = 0 then acc
      else acc ^^^ Nat.repeat xtime i (a ^^^ a')) (acc ^^^ 0x33)
/-- `gmul`'s fold is additive in the multiplicand, for any list of bit
    positions and any starting accumulators. -/
theorem gmulFold_xor (a a' b : UInt8) (l : List Nat) (acc acc' : UInt8) :
    (l.foldl (fun acc i => if b &&& ((1 : UInt8) <<< i.toUInt8) = 0 then acc
        else acc ^^^ Nat.repeat xtime i a) acc ^^^
      l.foldl (fun acc i => if b &&& ((1 : UInt8) <<< i.toUInt8) = 0 then acc
        else acc ^^^ Nat.repeat xtime i a') acc') =
      l.foldl (fun acc i => if b &&& ((1 : UInt8) <<< i.toUInt8) = 0 then acc
        else acc ^^^ Nat.repeat xtime i (a ^^^ a')) (acc ^^^ acc') := by
  induction l generalizing acc acc' with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    by_cases hc : b &&& ((1 : UInt8) <<< i.toUInt8) = 0
    · simp only [hc, ite_true]
    · simp only [hc, ite_false, repeat_xtime_xor]
      ac_rfl

#guard bytesU.all fun a => bytesU.all fun a' => bytesU.all fun b =>
  gmul (a ^^^ a') b == gmul a b ^^^ gmul a' b
theorem gmul_xor (a a' b : UInt8) : gmul (a ^^^ a') b = gmul a b ^^^ gmul a' b := by
  unfold gmul
  rw [gmulFold_xor, UInt8.xor_self]

/-! ## The state transformations and their inverses -/

#guard (sX.c0.xor sY.c1).xor sY.c1 == sX.c0
theorem Word.xor_xor_cancel (a k : Word) : (a.xor k).xor k = a := by
  cases a
  cases k
  simp only [Word.xor, UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

#guard addRoundKey (addRoundKey sX sY) sY == sX
theorem addRoundKey_cancel (s k : St) : addRoundKey (addRoundKey s k) k = s := by
  cases s
  simp only [addRoundKey, Word.xor_xor_cancel]

#guard invSubBytes (subBytes sX) == sX && invSubBytes (subBytes sY) == sY
theorem invSubBytes_subBytes (s : St) : invSubBytes (subBytes s) = s := by
  rcases s with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  simp only [invSubBytes, subBytes, invSubWord, subWord, invSbox_sbox]

#guard invShiftRows (shiftRows sX) == sX && invShiftRows (shiftRows sY) == sY
theorem invShiftRows_shiftRows (s : St) : invShiftRows (shiftRows s) = s := by
  rcases s with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  rfl

#guard invSubBytes (invShiftRows sX) == invShiftRows (invSubBytes sX)
theorem invSubBytes_invShiftRows (s : St) :
    invSubBytes (invShiftRows s) = invShiftRows (invSubBytes s) := by
  rcases s with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  rfl

/-! The product of the two column matrices is the identity (§5.3.3). After
    `gmul_xor` distributes, each output byte is an XOR of sixteen products,
    four for each input byte; the four for the input byte on the diagonal
    XOR to that byte, and the other three groups to zero. The four groups
    are fixed by the offset of the input byte from the output byte (the
    matrices are circulant), so four single-byte identities over the 256
    bytes cover all sixteen. -/

#guard (List.range 256).all fun n =>
  gmul (gmul n.toUInt8 2) 14 ^^^ gmul n.toUInt8 11 ^^^ gmul n.toUInt8 13 ^^^
    gmul (gmul n.toUInt8 3) 9 == n.toUInt8
theorem invMix_d0_all : ((List.range 256).all fun n =>
    gmul (gmul n.toUInt8 2) 14 ^^^ gmul n.toUInt8 11 ^^^ gmul n.toUInt8 13 ^^^
      gmul (gmul n.toUInt8 3) 9 == n.toUInt8) = true := by
  decide +kernel

#guard (List.range 256).all fun n =>
  gmul (gmul n.toUInt8 3) 14 ^^^ gmul (gmul n.toUInt8 2) 11 ^^^ gmul n.toUInt8 13 ^^^
    gmul n.toUInt8 9 == 0
theorem invMix_d1_all : ((List.range 256).all fun n =>
    gmul (gmul n.toUInt8 3) 14 ^^^ gmul (gmul n.toUInt8 2) 11 ^^^ gmul n.toUInt8 13 ^^^
      gmul n.toUInt8 9 == 0) = true := by
  decide +kernel

#guard (List.range 256).all fun n =>
  gmul n.toUInt8 14 ^^^ gmul (gmul n.toUInt8 3) 11 ^^^ gmul (gmul n.toUInt8 2) 13 ^^^
    gmul n.toUInt8 9 == 0
theorem invMix_d2_all : ((List.range 256).all fun n =>
    gmul n.toUInt8 14 ^^^ gmul (gmul n.toUInt8 3) 11 ^^^ gmul (gmul n.toUInt8 2) 13 ^^^
      gmul n.toUInt8 9 == 0) = true := by
  decide +kernel

#guard (List.range 256).all fun n =>
  gmul n.toUInt8 14 ^^^ gmul n.toUInt8 11 ^^^ gmul (gmul n.toUInt8 3) 13 ^^^
    gmul (gmul n.toUInt8 2) 9 == 0
theorem invMix_d3_all : ((List.range 256).all fun n =>
    gmul n.toUInt8 14 ^^^ gmul n.toUInt8 11 ^^^ gmul (gmul n.toUInt8 3) 13 ^^^
      gmul (gmul n.toUInt8 2) 9 == 0) = true := by
  decide +kernel

#guard bytesU.all fun a =>
  gmul (gmul a 2) 14 ^^^ gmul a 11 ^^^ gmul a 13 ^^^ gmul (gmul a 3) 9 == a
theorem invMix_d0 (a : UInt8) :
    gmul (gmul a 2) 14 ^^^ gmul a 11 ^^^ gmul a 13 ^^^ gmul (gmul a 3) 9 = a := by
  obtain ⟨hm, hb⟩ := byte_mem_range256 a
  have h := List.all_eq_true.mp invMix_d0_all _ hm
  rw [hb] at h
  exact beq_iff_eq.mp h

#guard bytesU.all fun a =>
  gmul (gmul a 3) 14 ^^^ gmul (gmul a 2) 11 ^^^ gmul a 13 ^^^ gmul a 9 == 0
theorem invMix_d1 (a : UInt8) :
    gmul (gmul a 3) 14 ^^^ gmul (gmul a 2) 11 ^^^ gmul a 13 ^^^ gmul a 9 = 0 := by
  obtain ⟨hm, hb⟩ := byte_mem_range256 a
  have h := List.all_eq_true.mp invMix_d1_all _ hm
  rw [hb] at h
  exact beq_iff_eq.mp h

#guard bytesU.all fun a =>
  gmul a 14 ^^^ gmul (gmul a 3) 11 ^^^ gmul (gmul a 2) 13 ^^^ gmul a 9 == 0
theorem invMix_d2 (a : UInt8) :
    gmul a 14 ^^^ gmul (gmul a 3) 11 ^^^ gmul (gmul a 2) 13 ^^^ gmul a 9 = 0 := by
  obtain ⟨hm, hb⟩ := byte_mem_range256 a
  have h := List.all_eq_true.mp invMix_d2_all _ hm
  rw [hb] at h
  exact beq_iff_eq.mp h

#guard bytesU.all fun a =>
  gmul a 14 ^^^ gmul a 11 ^^^ gmul (gmul a 3) 13 ^^^ gmul (gmul a 2) 9 == 0
theorem invMix_d3 (a : UInt8) :
    gmul a 14 ^^^ gmul a 11 ^^^ gmul (gmul a 3) 13 ^^^ gmul (gmul a 2) 9 = 0 := by
  obtain ⟨hm, hb⟩ := byte_mem_range256 a
  have h := List.all_eq_true.mp invMix_d3_all _ hm
  rw [hb] at h
  exact beq_iff_eq.mp h

#guard bytesU.all fun a => bytesU.all fun b =>
  (gmul (gmul a 2) 14 ^^^ gmul a 11 ^^^ gmul a 13 ^^^ gmul (gmul a 3) 9) ^^^
  (gmul (gmul b 3) 14 ^^^ gmul (gmul b 2) 11 ^^^ gmul b 13 ^^^ gmul b 9) ^^^
  (gmul 0x5a 14 ^^^ gmul (gmul 0x5a 3) 11 ^^^ gmul (gmul 0x5a 2) 13 ^^^ gmul 0x5a 9) ^^^
  (gmul b 14 ^^^ gmul b 11 ^^^ gmul (gmul b 3) 13 ^^^ gmul (gmul b 2) 9) == a
/-- One output byte of `InvMixColumns ∘ MixColumns`, its sixteen products
    grouped by input byte. -/
theorem invMix_row (a b c d : UInt8) :
    (gmul (gmul a 2) 14 ^^^ gmul a 11 ^^^ gmul a 13 ^^^ gmul (gmul a 3) 9) ^^^
    (gmul (gmul b 3) 14 ^^^ gmul (gmul b 2) 11 ^^^ gmul b 13 ^^^ gmul b 9) ^^^
    (gmul c 14 ^^^ gmul (gmul c 3) 11 ^^^ gmul (gmul c 2) 13 ^^^ gmul c 9) ^^^
    (gmul d 14 ^^^ gmul d 11 ^^^ gmul (gmul d 3) 13 ^^^ gmul (gmul d 2) 9) = a := by
  rw [invMix_d0, invMix_d1, invMix_d2, invMix_d3, UInt8.xor_zero, UInt8.xor_zero, UInt8.xor_zero]

#guard invMixColumn (mixColumn sX.c1) == sX.c1 && invMixColumn (mixColumn sY.c3) == sY.c3
theorem invMixColumn_mixColumn (w : Word) : invMixColumn (mixColumn w) = w := by
  obtain ⟨a, b, c, d⟩ := w
  simp only [invMixColumn, mixColumn, gmul_xor, Word.mk.injEq]
  refine ⟨Eq.trans (by ac_rfl) (invMix_row a b c d), Eq.trans (by ac_rfl) (invMix_row b c d a),
    Eq.trans (by ac_rfl) (invMix_row c d a b), Eq.trans (by ac_rfl) (invMix_row d a b c)⟩

#guard invMixColumns (mixColumns sX) == sX && invMixColumns (mixColumns sY) == sY
theorem invMixColumns_mixColumns (s : St) : invMixColumns (mixColumns s) = s := by
  cases s
  simp only [invMixColumns, mixColumns, invMixColumn_mixColumn]

#guard invMixColumn (sX.c2.xor sY.c0) == (invMixColumn sX.c2).xor (invMixColumn sY.c0)
theorem invMixColumn_xor (a b : Word) :
    invMixColumn (a.xor b) = (invMixColumn a).xor (invMixColumn b) := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [invMixColumn, Word.xor, gmul_xor, Word.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ac_rfl

#guard invMixColumns (addRoundKey sX sY) == addRoundKey (invMixColumns sX) (invMixColumns sY)
theorem invMixColumns_addRoundKey (s k : St) :
    invMixColumns (addRoundKey s k) = addRoundKey (invMixColumns s) (invMixColumns k) := by
  cases s
  cases k
  simp only [invMixColumns, addRoundKey, invMixColumn_xor]

#guard St.ofBytes sX.toBytes == sX && St.ofBytes sY.toBytes == sY
theorem ofBytes_toBytes (s : St) : St.ofBytes s.toBytes = s := by
  rcases s with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  rfl

#guard (St.ofBytes bX).toBytes == bX && (St.ofBytes bY).toBytes == bY
theorem toBytes_ofBytes (b : List UInt8) (h : b.length = 16) : (St.ofBytes b).toBytes = b := by
  rcases b with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ |
    ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, b⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | rfl
    | (simp only [List.length_cons, List.length_nil] at h; omega)

/-! ## The Equivalent Inverse Cipher (§5.3.5) -/

-- Out of range, `getD`'s default is `Word.zero` on both sides.
#guard invMixColumn Word.zero == Word.zero
theorem invMixColumn_zero : invMixColumn Word.zero = Word.zero := by
  decide +kernel

#guard [(10, wA1), (12, wA2), (14, wA3), (10, wA1.take 13), (12, [])].all fun (Nr, w) =>
  (List.range (4 * (Nr + 2))).all fun i =>
    (dwOf Nr w).getD i .zero ==
      if 4 ≤ i ∧ i < 4 * Nr then invMixColumn (w.getD i .zero) else w.getD i .zero
theorem getD_dwOf (Nr : Nat) (w : List Word) (i : Nat) :
    (dwOf Nr w).getD i .zero =
      if 4 ≤ i ∧ i < 4 * Nr then invMixColumn (w.getD i .zero) else w.getD i .zero := by
  simp only [dwOf, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  cases w[i]? with
  | none => split <;> simp only [Option.map_none, Option.getD_none, invMixColumn_zero]
  | some x => split <;> simp only [Option.map_some, Option.getD_some, *]

#guard [(10, wA1), (12, wA2), (14, wA3), (10, wA1.take 13), (12, [])].all fun (Nr, w) =>
  [0, 1, Nr - 1, Nr, Nr + 1].all fun r =>
    roundKey (dwOf Nr w) r ==
      if 1 ≤ r ∧ r < Nr then invMixColumns (roundKey w r) else roundKey w r
theorem roundKey_dwOf (Nr : Nat) (w : List Word) (r : Nat) :
    roundKey (dwOf Nr w) r =
      if 1 ≤ r ∧ r < Nr then invMixColumns (roundKey w r) else roundKey w r := by
  simp only [roundKey, getD_dwOf]
  by_cases h : 1 ≤ r ∧ r < Nr
  · rw [ite_eq_left h, ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨by omega, by omega⟩,
      ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨by omega, by omega⟩]
    rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨by omega, by omega⟩),
      ite_eq_right (fun h' => h ⟨by omega, by omega⟩), ite_eq_right (fun h' => h ⟨by omega, by omega⟩),
      ite_eq_right (fun h' => h ⟨by omega, by omega⟩)]

#guard [[], [0, 3, 1]].all fun l =>
  l.foldl (fun s j => addRoundKey s (roundKey wA1 j)) sX ==
    l.foldl (fun s j => addRoundKey (addRoundKey (addRoundKey s (roundKey wA1 j)) sY) sY) sX
/-- Two folds over the same list agree when their steps agree on its members. -/
theorem aes_foldl_congr_mem {α β : Type} (f g : β → α → β) (l : List α) (b : β)
    (h : ∀ x ∈ l, ∀ s, f s x = g s x) : l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldl_cons]
    rw [h x List.mem_cons_self b]
    exact ih _ (fun y hy s => h y (List.mem_cons_of_mem _ hy) s)

#guard [(10, wA1), (12, wA2), (14, wA3)].all fun (Nr, w) =>
  eqInvCipher Nr (dwOf Nr w) bX == invCipher Nr w bX &&
  eqInvCipher Nr (dwOf Nr w) bY == invCipher Nr w bY
/-- The Equivalent Inverse Cipher with the schedule of Algorithm 5 computes
    `InvCipher` (§5.3.5): round by round, `InvMixColumns` moves across
    `AddRoundKey` onto the round key, and `InvSubBytes` commutes with
    `InvShiftRows`. -/
theorem eqInvCipher_dwOf (Nr : Nat) (w : List Word) (inp : List UInt8) :
    eqInvCipher Nr (dwOf Nr w) inp = invCipher Nr w inp := by
  simp only [eqInvCipher, invCipher]
  rw [roundKey_dwOf Nr w Nr, ite_eq_right (fun h' => Nat.lt_irrefl _ h'.2),
    roundKey_dwOf Nr w 0, ite_eq_right (fun h' => Nat.not_succ_le_zero _ h'.1),
    invSubBytes_invShiftRows]
  congr 4
  apply aes_foldl_congr_mem
  intro j hj s
  have hj' := List.mem_range.mp hj
  rw [roundKey_dwOf, ite_eq_left ⟨by omega, by omega⟩, invMixColumns_addRoundKey,
    invSubBytes_invShiftRows]

#guard [kC1, kC2, kC3, kA1, kA2, kA3].all fun k =>
  decryptEIC k bX == decrypt k bX && decryptEIC k bY == decrypt k bY
theorem decryptEIC_eq (key inp : List UInt8) : decryptEIC key inp = decrypt key inp := by
  unfold decryptEIC decrypt keyExpansionEIC
  exact eqInvCipher_dwOf _ _ _

/-! ## `InvCipher` undoes `Cipher` -/

#guard [(10, wA1), (12, wA2), (14, wA3)].all fun (Nr, w) => (List.range Nr).all fun n =>
  (List.range n).foldl
      (fun s j => invMixColumns (addRoundKey (invSubBytes (invShiftRows s)) (roundKey w (n - j))))
      (shiftRows (subBytes ((List.range n).foldl
        (fun s r => addRoundKey (mixColumns (shiftRows (subBytes s))) (roundKey w (r + 1))) sX))) ==
    shiftRows (subBytes sX)
/-- The fold reversal: `InvCipher`'s middle rounds, which take the round keys
    last first (`n - j`), undo `Cipher`'s middle rounds (`r + 1`), for every
    number of rounds `n`. Both folds are seen through the last round's
    `ShiftRows ∘ SubBytes`, which is what `InvCipher`'s first step receives. -/
theorem invRounds_encRounds (w : List Word) (n : Nat) (s : St) :
    (List.range n).foldl
      (fun s j => invMixColumns (addRoundKey (invSubBytes (invShiftRows s)) (roundKey w (n - j))))
      (shiftRows (subBytes ((List.range n).foldl
        (fun s r => addRoundKey (mixColumns (shiftRows (subBytes s))) (roundKey w (r + 1))) s))) =
    shiftRows (subBytes s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hi : ∀ X : St, (List.range (n + 1)).foldl
        (fun s j => invMixColumns (addRoundKey (invSubBytes (invShiftRows s))
          (roundKey w (n + 1 - j)))) X =
        (List.range n).foldl
          (fun s j => invMixColumns (addRoundKey (invSubBytes (invShiftRows s)) (roundKey w (n - j))))
          (invMixColumns (addRoundKey (invSubBytes (invShiftRows X)) (roundKey w (n + 1)))) := by
      intro X
      simp only [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, Nat.sub_zero]
      apply aes_foldl_congr_mem
      intro j _ t
      simp only [Nat.succ_eq_add_one, Nat.add_sub_add_right]
    rw [hi]
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      invShiftRows_shiftRows, invSubBytes_subBytes, addRoundKey_cancel, invMixColumns_mixColumns]
    exact ih

#guard [(10, wA1), (12, wA2), (14, wA3)].all fun (Nr, w) =>
  invCipher Nr w (cipher Nr w bX) == bX && invCipher Nr w (cipher Nr w bY) == bY
/-- `InvCipher` undoes `Cipher`, for every number of rounds and every
    expanded key. -/
theorem invCipher_cipher (Nr : Nat) (w : List Word) (inp : List UInt8) (h : inp.length = 16) :
    invCipher Nr w (cipher Nr w inp) = inp := by
  simp only [invCipher, cipher, ofBytes_toBytes, addRoundKey_cancel]
  rw [invRounds_encRounds, invShiftRows_shiftRows, invSubBytes_subBytes, addRoundKey_cancel,
    toBytes_ofBytes _ h]

-- Appendix C.1–C.3: the example ciphertexts, then back to the plaintext.
#guard encrypt kC1 bX == hx "69c4e0d86a7b0430d8cdb78070b4c55a" &&
  encrypt kC2 bX == hx "dda97ca4864cdfe06eaf70a0ec0d7191" &&
  encrypt kC3 bX == hx "8ea2b7ca516745bfeafc49904b496089"
#guard [kC1, kC2, kC3, kA1, kA2, kA3].all fun k =>
  decrypt k (encrypt k bX) == bX && decrypt k (encrypt k bY) == bY
/-- `decrypt` undoes `encrypt` for every key: no key-length hypothesis is
    needed, since `invCipher_cipher` holds for any `Nr` and any key schedule
    `w`; only the block must have sixteen bytes. -/
theorem decrypt_encrypt (key inp : List UInt8) (h : inp.length = 16) :
    decrypt key (encrypt key inp) = inp := by
  unfold decrypt encrypt
  exact invCipher_cipher _ _ _ h

end Go.Spec.AES
