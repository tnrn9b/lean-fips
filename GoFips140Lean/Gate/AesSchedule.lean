/-
  Gate/AesSchedule.lean — the key schedules of crypto/internal/fips140/aes
  (go1.24.7) are FIPS 197's.

  Gate/AesExpand.lean proves that `expandKeyGeneric` leaves in `enc` and
  `dec` the Go-shaped references `expandEncRef` and `expandDecRef`, written
  over `UInt32` with Go's own tables. This file carries them to the
  standard:

  * one word at a time, under `packW`: `subw` is `SubWord`
    (`subwRef_pack`), `rotw` is `RotWord` (`rotwRef_pack`), `powx[j-1]`
    shifted into the top byte is `Rcon[j]` (`rcon_pack`), and the
    decryption tables applied to `sbox0` are `InvMixColumns` of a column
    (`invMixRef_pack`, through the `td` identities and
    `InvSubBytes ∘ SubBytes = id`);
  * the encryption schedule: one pass of Go's second loop appends one word
    of `KeyExpansion` (Algorithm 2), so the sixty words of `enc` are the
    `4 (Nr + 1)` words of `KeyExpansion`, packed, then what the array held
    (`expandEncRef_spec`);
  * the decryption schedule: group `r` of `dec` is round key `Nr - r` of
    the Equivalent Inverse Cipher's expanded key (`KeyExpansionEIC`,
    Algorithm 5), so `dec` is those round keys, last set first, packed,
    then what the array held (`expandDecRef_spec`);
  * the function: `expandKeyGeneric` from any state writes exactly those
    two schedules into the block (`expandKeyGeneric_fips`).
-/
import GoFips140Lean.Gate.AesExpand

namespace Go.Gate.AesSchedule

open Go Go.Compose Go.Phase2.AES Go.Gate.AesTables Go.Gate.AesBody Go.Gate.AesWords
  Go.Gate.AesDeps Go.Gate.AesExpand
open Go.Spec.AES (Word)

/-! ## Concrete checks

  FIPS 197 Appendix A's three keys: every word of each expanded key under
  the four word lemmas, the round constants, both schedules against the
  standard's, and Appendix C.1's equivalent-inverse schedule `ik_sch`. -/

private def kA1 : List UInt8 :=
  [0x2b, 0x7e, 0x15, 0x16, 0x28, 0xae, 0xd2, 0xa6, 0xab, 0xf7, 0x15, 0x88, 0x09, 0xcf, 0x4f, 0x3c]
private def kA2 : List UInt8 :=
  [0x8e, 0x73, 0xb0, 0xf7, 0xda, 0x0e, 0x64, 0x52, 0xc8, 0x10, 0xf3, 0x2b, 0x80, 0x90, 0x79, 0xe5,
   0x62, 0xf8, 0xea, 0xd2, 0x52, 0x2c, 0x6b, 0x7b]
private def kA3 : List UInt8 :=
  [0x60, 0x3d, 0xeb, 0x10, 0x15, 0xca, 0x71, 0xbe, 0x2b, 0x73, 0xae, 0xf0, 0x85, 0x7d, 0x77, 0x81,
   0x1f, 0x35, 0x2c, 0x07, 0x3b, 0x61, 0x08, 0xd7, 0x2d, 0x98, 0x10, 0xa3, 0x09, 0x14, 0xdf, 0xf4]
private def kC1 : List UInt8 :=
  [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f]

private def wA1 : List Word := Spec.AES.keyExpansion 4 10 kA1
private def wA2 : List Word := Spec.AES.keyExpansion 6 12 kA2
private def wA3 : List Word := Spec.AES.keyExpansion 8 14 kA3
private def allW : List Word := wA1 ++ wA2 ++ wA3

private def dead60 : List UInt32 := List.replicate 60 0xdeadbeef
private def pad16 : List UInt32 := List.replicate 16 0x01234567

-- The word lemmas, on every word of the three expanded keys.
#guard allW.length == 156
#guard allW.all fun w => subwRef (packW w) == packW (Spec.AES.subWord w)
#guard allW.all fun w => rotwRef (packW w) == packW (Spec.AES.rotWord w)
#guard allW.all fun w => invMixRef (packW w) == packW (Spec.AES.invMixColumn w)
-- The round constants Go reads (`powx[0 … 9]`).
#guard (List.range 11).all fun j => j == 0 || (powxn (j - 1)).toUInt32 <<< 24 == packW (Spec.AES.rcon j)
-- The lengths.
#guard wA1.length == 44 && wA2.length == 52 && wA3.length == 60

-- The encryption schedule, from a block of zeros and of `0xdeadbeef`s.
#guard expandEncRef 4 kA1 zeros60 == wA1.map packW ++ zeros60.drop 44
#guard expandEncRef 6 kA2 zeros60 == wA2.map packW ++ zeros60.drop 52
#guard expandEncRef 8 kA3 zeros60 == wA3.map packW ++ zeros60.drop 60
#guard expandEncRef 4 kA1 dead60 == wA1.map packW ++ dead60.drop 44
#guard expandEncRef 6 kA2 dead60 == wA2.map packW ++ dead60.drop 52
#guard expandEncRef 8 kA3 dead60 == wA3.map packW ++ dead60.drop 60

-- The decryption schedule, over the packed words and any padding.
#guard expandDecRef 4 (wA1.map packW ++ pad16) dead60 ==
  (revKeys 10 (Spec.AES.dwOf 10 wA1)).map packW ++ dead60.drop 44
#guard expandDecRef 6 (wA2.map packW ++ pad16.take 8) dead60 ==
  (revKeys 12 (Spec.AES.dwOf 12 wA2)).map packW ++ dead60.drop 52
#guard expandDecRef 8 (wA3.map packW) dead60 ==
  (revKeys 14 (Spec.AES.dwOf 14 wA3)).map packW ++ dead60.drop 60
#guard expandDecRef 4 (wA1.map packW ++ pad16) zeros60 ==
  (revKeys 10 (Spec.AES.dwOf 10 wA1)).map packW ++ zeros60.drop 44

-- Appendix C.1's `ik_sch`, round 0 first (transcribed from the standard).
#guard (expandDecRef 4 (expandEncRef 4 kC1 zeros60) zeros60).take 44 ==
  [0x13111d7f, 0xe3944a17, 0xf307a78b, 0x4d2b30c5, 0x13aa29be, 0x9c8faff6, 0xf770f580, 0x00f7bf03,
   0x1362a463, 0x8f258648, 0x6bff5a76, 0xf7874a83, 0x8d82fc74, 0x9c47222b, 0xe4dadc3e, 0x9c7810f5,
   0x72e3098d, 0x11c5de5f, 0x789dfe15, 0x78a2cccb, 0x2ec41027, 0x6326d7d2, 0x6958204a, 0x003f32de,
   0xa8a2f504, 0x4de2c7f5, 0x0a7ef798, 0x69671294, 0xc7c6e391, 0xe54032f1, 0x479c306d, 0x6319e50c,
   0xa0db0299, 0x2286d160, 0xa2dc029c, 0x2485d561, 0x8c56dff0, 0x825dd3f9, 0x805ad3fc, 0x8659d7fd,
   0x00010203, 0x04050607, 0x08090a0b, 0x0c0d0e0f]
#guard (revKeys 10 (Spec.AES.keyExpansionEIC 4 10 kC1)).map packW ==
  (expandDecRef 4 (expandEncRef 4 kC1 zeros60) zeros60).take 44

/-! ## Single-byte facts for `rotw`

  A finite check over the 256 bytes, preceded by a `#guard` of the same
  claim. -/

/-- A shifted byte, shifted again by 8 to the left or 24 to the right. -/
def rotwP (b : UInt8) : Bool :=
  (b.toUInt32 <<< 24 <<< 8) == 0 && (b.toUInt32 <<< 16 <<< 8) == b.toUInt32 <<< 24 &&
  (b.toUInt32 <<< 8 <<< 8) == b.toUInt32 <<< 16 &&
  (b.toUInt32 <<< 24 >>> 24) == b.toUInt32 && (b.toUInt32 <<< 16 >>> 24) == 0 &&
  (b.toUInt32 <<< 8 >>> 24) == 0 && (b.toUInt32 >>> 24) == 0

#guard (List.range 256).all fun n => rotwP n.toUInt8
theorem rotwP_all : ((List.range 256).all fun n => rotwP n.toUInt8) = true := by
  decide +kernel

theorem rotw_bytes (b : UInt8) :
    b.toUInt32 <<< 24 <<< 8 = 0 ∧ b.toUInt32 <<< 16 <<< 8 = b.toUInt32 <<< 24 ∧
    b.toUInt32 <<< 8 <<< 8 = b.toUInt32 <<< 16 ∧
    b.toUInt32 <<< 24 >>> 24 = b.toUInt32 ∧ b.toUInt32 <<< 16 >>> 24 = 0 ∧
    b.toUInt32 <<< 8 >>> 24 = 0 ∧ b.toUInt32 >>> 24 = 0 := by
  have h := aesW_all_bytes rotwP rotwP_all b
  simp only [rotwP, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-! ## Small helpers -/

/-- An `if` whose condition holds. -/
theorem ite_t {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  simp [h]

/-- An `if` whose condition fails. -/
theorem ite_f {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by
  simp [h]

theorem zero_toUInt32 : (0 : UInt8).toUInt32 = 0 := rfl

/-- Writing at the first index past a prefix. -/
theorem set_append_cons {α : Type} (L : List α) (a v : α) (r : List α) (i : Nat)
    (h : L.length = i) : (L ++ a :: r).set i v = L ++ v :: r := by
  subst h
  induction L with
  | nil => rfl
  | cons x L ih =>
    show x :: (L ++ a :: r).set L.length v = x :: (L ++ v :: r)
    rw [ih]

/-- `take` one more. -/
theorem take_succ_getD (R : List UInt32) (k : Nat) (h : k < R.length) :
    R.take (k + 1) = R.take k ++ [R.getD k 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h]
  rfl

/-- Entry `i` of a packed list. -/
theorem getD_map_pack (w : List Word) (i : Nat) (h : i < w.length) :
    (w.map packW).getD i 0 = packW (w.getD i .zero) := by
  have := getD_pack w [] i h
  rwa [List.append_nil] at this

/-! ## One word at a time -/

theorem subwRef_pack (w : Word) : subwRef (packW w) = packW (Spec.AES.subWord w) := by
  unfold subwRef Spec.AES.subWord
  rw [idx0_pack, idx1_pack, idx2_pack, idx3_pack, sbox0n_eq, sbox0n_eq, sbox0n_eq, sbox0n_eq,
    packW_mk]

/-- `w << 8`: the three low bytes move up. -/
theorem shl8_pack (w : Word) : packW w <<< 8 = packW ⟨w.b1, w.b2, w.b3, 0⟩ := by
  rw [packW_eq_xor w, packW_eq_xor ⟨w.b1, w.b2, w.b3, 0⟩]
  dsimp only
  rw [UInt32.shiftLeft_xor, UInt32.shiftLeft_xor, UInt32.shiftLeft_xor,
    (rotw_bytes w.b0).1, (rotw_bytes w.b1).2.1, (rotw_bytes w.b2).2.2.1, zero_toUInt32,
    UInt32.zero_xor, UInt32.xor_zero]

/-- `w >> 24`: the top byte. -/
theorem shr24_pack (w : Word) : packW w >>> 24 = w.b0.toUInt32 := by
  rw [packW_eq_xor, UInt32.shiftRight_xor, UInt32.shiftRight_xor, UInt32.shiftRight_xor,
    (rotw_bytes w.b0).2.2.2.1, (rotw_bytes w.b1).2.2.2.2.1, (rotw_bytes w.b2).2.2.2.2.2.1,
    (rotw_bytes w.b3).2.2.2.2.2.2, UInt32.xor_zero, UInt32.xor_zero, UInt32.xor_zero]

theorem rotwRef_pack (w : Word) : rotwRef (packW w) = packW (Spec.AES.rotWord w) := by
  unfold rotwRef Spec.AES.rotWord
  rw [shl8_pack, shr24_pack, packW_mk, packW_mk, zero_toUInt32, UInt32.or_zero]

theorem rcon_pack (j : Nat) (h1 : 1 ≤ j) (h2 : j ≤ 10) :
    (powxn (j - 1)).toUInt32 <<< 24 = packW (Spec.AES.rcon j) := by
  have h := powxn_rcon (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at h
  rw [h, packW_mk]
  have z16 : (0 : UInt8).toUInt32 <<< 16 = 0 := rfl
  have z8 : (0 : UInt8).toUInt32 <<< 8 = 0 := rfl
  show _ = _ ||| (0 : UInt8).toUInt32 <<< 16 ||| (0 : UInt8).toUInt32 <<< 8 ||| (0 : UInt8).toUInt32
  rw [z16, z8, zero_toUInt32, UInt32.or_zero, UInt32.or_zero, UInt32.or_zero]

theorem invMixRef_pack (w : Word) : invMixRef (packW w) = packW (Spec.AES.invMixColumn w) := by
  unfold invMixRef
  rw [idx0_pack, idx1_pack, idx2_pack, idx3_pack, sbox0n_eq, sbox0n_eq, sbox0n_eq, sbox0n_eq,
    td0w_eq, td1w_eq, td2w_eq, td3w_eq, Spec.AES.invSbox_sbox, Spec.AES.invSbox_sbox,
    Spec.AES.invSbox_sbox, Spec.AES.invSbox_sbox, pack_xor, pack_xor, pack_xor]
  rfl

/-! ## The encryption schedule -/

theorem repeat_keyStep_length (Nk : Nat) (w : List Word) (n : Nat) :
    (Nat.repeat (Spec.AES.keyStep Nk) n w).length = w.length + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (Spec.AES.keyStep Nk (Nat.repeat (Spec.AES.keyStep Nk) n w)).length = _
    simp only [Spec.AES.keyStep, List.length_append, List.length_singleton, ih]
    omega

theorem keyExpansion_length (Nk Nr : Nat) (key : List UInt8) (h : Nk ≤ 4 * (Nr + 1)) :
    (Spec.AES.keyExpansion Nk Nr key).length = 4 * (Nr + 1) := by
  unfold Spec.AES.keyExpansion
  rw [repeat_keyStep_length, List.length_map, List.length_range]
  omega

/-- The first loop: the key words, packed. -/
theorem loadKeyRef_aux (key : List UInt8) (enc0 : List UInt32) :
    ∀ n, n ≤ enc0.length →
      (List.range n).foldl (fun e i => e.set i (be32 (key.getD (4 * i) 0) (key.getD (4 * i + 1) 0)
          (key.getD (4 * i + 2) 0) (key.getD (4 * i + 3) 0))) enc0
        = ((List.range n).map (Spec.AES.keyWord key)).map packW ++ enc0.drop n
  | 0, _ => rfl
  | n + 1, hn => by
    rw [foldl_range_succ, loadKeyRef_aux key enc0 n (by omega),
      List.drop_eq_getElem_cons (by omega : n < enc0.length),
      set_append_cons _ _ _ _ _ (by simp), be32_pack, List.range_succ, List.map_append,
      List.map_append, List.append_assoc]
    rfl

theorem loadKeyRef_pack (nk : Nat) (key : List UInt8) (enc0 : List UInt32) (h : nk ≤ enc0.length) :
    loadKeyRef nk key enc0 = ((List.range nk).map (Spec.AES.keyWord key)).map packW ++ enc0.drop nk :=
  loadKeyRef_aux key enc0 nk h

/-- The `t` of one pass of the second loop is `temp` of Algorithm 2. -/
theorem encTw_pack (nk i : Nat) (hnk : nk = 4 ∨ nk = 6 ∨ nk = 8) (h1 : nk ≤ i)
    (h2 : i < 4 * (nk + 7)) (T : Word) :
    encTw nk i (packW T) = packW (if i % nk = 0 then
        (Spec.AES.subWord (Spec.AES.rotWord T)).xor (Spec.AES.rcon (i / nk))
      else if nk > 6 ∧ i % nk = 4 then Spec.AES.subWord T else T) := by
  unfold encTw
  by_cases h : i % nk = 0
  · have hj1 : 1 ≤ i / nk := by rcases hnk with rfl | rfl | rfl <;> omega
    have hj2 : i / nk ≤ 10 := by rcases hnk with rfl | rfl | rfl <;> omega
    rw [ite_t h, ite_t h, rotwRef_pack, subwRef_pack, rcon_pack (i / nk) hj1 hj2, pack_xor]
  · rw [ite_f h, ite_f h]
    by_cases h' : nk > 6 ∧ i % nk = 4
    · rw [ite_t h', ite_t h', subwRef_pack]
    · rw [ite_f h', ite_f h']

/-- One pass of the second loop appends one word of `KeyExpansion`. -/
theorem encStep_pack (nk : Nat) (hnk : nk = 4 ∨ nk = 6 ∨ nk = 8) (W : List Word) (a : UInt32)
    (r : List UInt32) (h1 : nk ≤ W.length) (h2 : W.length < 4 * (nk + 7)) :
    encStep nk (W.map packW ++ a :: r) W.length = (Spec.AES.keyStep nk W).map packW ++ r := by
  have hpos : 0 < nk := by omega
  rw [encStep_eq, getD_pack W _ _ (by omega), getD_pack W _ _ (by omega),
    encTw_pack nk _ hnk h1 h2, pack_xor, set_append_cons _ _ _ _ _ (by simp)]
  simp only [Spec.AES.keyStep, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.cons_append, List.nil_append]

theorem expandEnc_aux (nk : Nat) (hnk : nk = 4 ∨ nk = 6 ∨ nk = 8) (key : List UInt8)
    (enc0 : List UInt32) (he : enc0.length = 60) :
    ∀ m, m ≤ 4 * (nk + 7) - nk →
      (List.range m).foldl (fun e j => encStep nk e (nk + j)) (loadKeyRef nk key enc0)
        = (Nat.repeat (Spec.AES.keyStep nk) m ((List.range nk).map (Spec.AES.keyWord key))).map packW
          ++ enc0.drop (nk + m)
  | 0, _ => loadKeyRef_pack nk key enc0 (by omega)
  | m + 1, hm => by
    have hl := repeat_keyStep_length nk ((List.range nk).map (Spec.AES.keyWord key)) m
    rw [List.length_map, List.length_range] at hl
    have hs := encStep_pack nk hnk
      (Nat.repeat (Spec.AES.keyStep nk) m ((List.range nk).map (Spec.AES.keyWord key)))
      (enc0[nk + m]'(by omega)) (enc0.drop (nk + m + 1)) (by omega) (by omega)
    rw [hl] at hs
    rw [foldl_range_succ, expandEnc_aux nk hnk key enc0 he m (by omega),
      List.drop_eq_getElem_cons (by omega : nk + m < enc0.length), hs]
    rfl

theorem expandEncRef_spec (nk : Nat) (hnk : nk = 4 ∨ nk = 6 ∨ nk = 8) (key : List UInt8)
    (enc0 : List UInt32) (he : enc0.length = 60) :
    expandEncRef nk key enc0 =
      (Spec.AES.keyExpansion nk (nk + 6) key).map packW ++ enc0.drop (4 * (nk + 7)) := by
  have h := expandEnc_aux nk hnk key enc0 he (4 * (nk + 7) - nk) (Nat.le_refl _)
  unfold expandEncRef
  rw [h, show nk + (4 * (nk + 7) - nk) = 4 * (nk + 7) by omega]
  unfold Spec.AES.keyExpansion
  rw [show 4 * (nk + 6 + 1) - nk = 4 * (nk + 7) - nk by omega]

/-! ## The decryption schedule -/

/-- Writing `R`'s entries `base … base + m - 1` in order over `R.take base ++ d0.drop base`. -/
theorem foldl_set_run (R d0 : List UInt32) (base : Nat) (V : Nat → UInt32) :
    ∀ m, base + m ≤ R.length → base + m ≤ d0.length →
      (∀ j, j < m → V j = R.getD (base + j) 0) →
      (List.range m).foldl (fun d j => d.set (base + j) (V j)) (R.take base ++ d0.drop base)
        = R.take (base + m) ++ d0.drop (base + m)
  | 0, _, _, _ => rfl
  | m + 1, hR, hd, hV => by
    rw [foldl_range_succ, foldl_set_run R d0 base V m (by omega) (by omega)
        (fun j hj => hV j (by omega)),
      List.drop_eq_getElem_cons (by omega : base + m < d0.length),
      set_append_cons _ _ _ _ _ (by rw [List.length_take]; omega), hV m (by omega),
      show base + (m + 1) = base + m + 1 from rfl, take_succ_getD R (base + m) (by omega),
      List.append_assoc]
    rfl

/-- Word `j` of group `r` of `dec` is word `j` of round key `Nr - r` of the
    Equivalent Inverse Cipher. -/
theorem decWord_pack (nk : Nat) (w : List Word) (hw : w.length = 4 * (nk + 7))
    (pad : List UInt32) (r j : Nat) (hr : r < nk + 7) (hj : j < 4) :
    decWord (4 * (nk + 7)) (w.map packW ++ pad) (4 * r) j =
      ((revKeys (nk + 6) (Spec.AES.dwOf (nk + 6) w)).map packW).getD (4 * r + j) 0 := by
  have hk : 4 * (nk + 7) - 4 * r - 4 + j = 4 * (nk + 6 - r) + j := by omega
  have hkl : 4 * (nk + 6 - r) + j < w.length := by omega
  rw [getD_map_pack _ _ (by rw [length_revKeys]; omega), revKeys_getD _ _ r j (by omega) hj]
  unfold decWord Spec.AES.dwOf
  dsimp only
  rw [hk, getD_pack w pad _ hkl]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hkl,
    Option.map_some, Option.getD_some]
  by_cases hc : 0 < 4 * r ∧ 4 * r + 4 < 4 * (nk + 7)
  · have hc' : 4 ≤ 4 * (nk + 6 - r) + j ∧ 4 * (nk + 6 - r) + j < 4 * (nk + 6) := by omega
    rw [ite_t hc, invMixRef_pack, ite_t hc']
  · have hc' : ¬(4 ≤ 4 * (nk + 6 - r) + j ∧ 4 * (nk + 6 - r) + j < 4 * (nk + 6)) := by omega
    rw [ite_f hc, ite_f hc']

theorem expandDec_aux (nk : Nat) (hnk : nk = 4 ∨ nk = 6 ∨ nk = 8) (w : List Word)
    (hw : w.length = 4 * (nk + 7)) (pad dec0 : List UInt32) (hd : dec0.length = 60) :
    ∀ r, r ≤ nk + 7 →
      (List.range r).foldl (fun d r => (List.range 4).foldl
          (fun d j => d.set (4 * r + j) (decWord (4 * (nk + 7)) (w.map packW ++ pad) (4 * r) j)) d)
          dec0
        = ((revKeys (nk + 6) (Spec.AES.dwOf (nk + 6) w)).map packW).take (4 * r) ++ dec0.drop (4 * r)
  | 0, _ => rfl
  | r + 1, hr => by
    have hR : ((revKeys (nk + 6) (Spec.AES.dwOf (nk + 6) w)).map packW).length = 4 * (nk + 7) := by
      rw [List.length_map, length_revKeys]
    rw [foldl_range_succ, expandDec_aux nk hnk w hw pad dec0 hd r (by omega),
      foldl_set_run _ dec0 (4 * r) _ 4 (by omega) (by omega)
        (fun j hj => decWord_pack nk w hw pad r j (by omega) hj)]
    rfl

theorem expandDecRef_spec (nk : Nat) (hnk : nk = 4 ∨ nk = 6 ∨ nk = 8) (w : List Word)
    (hw : w.length = 4 * (nk + 7)) (pad dec0 : List UInt32) (hd : dec0.length = 60) :
    expandDecRef nk (w.map packW ++ pad) dec0 =
      (revKeys (nk + 6) (Spec.AES.dwOf (nk + 6) w)).map packW ++ dec0.drop (4 * (nk + 7)) := by
  have hR : ((revKeys (nk + 6) (Spec.AES.dwOf (nk + 6) w)).map packW).length = 4 * (nk + 7) := by
    rw [List.length_map, length_revKeys]
  unfold expandDecRef
  rw [expandDec_aux nk hnk w hw pad dec0 hd (nk + 7) (Nat.le_refl _),
    List.take_of_length_le (by omega)]

/-! ## Both schedules from the key -/

/-- `dec` from `enc`: the round keys of `KeyExpansionEIC`, last set first. -/
theorem expandDecRef_fips (nk : Nat) (hnk : nk = 4 ∨ nk = 6 ∨ nk = 8) (key : List UInt8)
    (enc0 dec0 : List UInt32) (he : enc0.length = 60) (hd : dec0.length = 60) :
    expandDecRef nk (expandEncRef nk key enc0) dec0 =
      (revKeys (nk + 6) (Spec.AES.keyExpansionEIC nk (nk + 6) key)).map packW ++
        dec0.drop (4 * (nk + 7)) := by
  rw [expandEncRef_spec nk hnk key enc0 he]
  exact expandDecRef_spec nk hnk _ (keyExpansion_length nk (nk + 6) key (by omega)) _ dec0 hd

/-- **`expandKeyGeneric` from any state, against FIPS 197**: the block at
    `(cb, q)` receives `KeyExpansion` in `enc` and the round keys of
    `KeyExpansionEIC`, last set first, in `dec`, each packed big-endian; the
    entries from `4 (Nr + 1)` on keep what the arrays held. -/
theorem expandKeyGeneric_fips (m : Nat) (st : State) (cb : Nat) (q : List Step) (ck : Nat)
    (qk : List Step) (offk capk : Nat) (key : List UInt8) (nk : Nat) (enc0 dec0 : List UInt32)
    (hT : TablesOK st.heap st.globals) (hnk : nk = 4 ∨ nk = 6 ∨ nk = 8)
    (he : enc0.length = 60) (hd : dec0.length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (bxValue (nk + 6) enc0 dec0))
    (hkey : readRange st ck qk offk (4 * nk) = some (key.map .u8)) (hcap : 4 * nk ≤ capk)
    (hne : ck ≠ cb) (hcb : 11 ≤ cb) :
    ∃ heap', modP (.arr st.heap) (.idx cb :: q) (fun _ => some (bxValue (nk + 6)
          ((Spec.AES.keyExpansion nk (nk + 6) key).map packW ++ enc0.drop (4 * (nk + 7)))
          ((revKeys (nk + 6) (Spec.AES.keyExpansionEIC nk (nk + 6) key)).map packW ++
            dec0.drop (4 * (nk + 7)))))
        = some (.arr heap') ∧
      invoke aesProg (callWith aesProg (m + 1)) "expandKeyGeneric"
          [.hptr cb q, .hslice ck qk offk (4 * nk) capk] st
        = .ok (none, { st with heap := heap' }) := by
  have h := expandKeyGeneric_eq m st cb q ck qk offk capk key nk enc0 dec0 hT hnk he hd hb hkey
    hcap hne hcb
  rw [expandDecRef_fips nk hnk key enc0 dec0 he hd, expandEncRef_spec nk hnk key enc0 he] at h
  exact h

end Go.Gate.AesSchedule
