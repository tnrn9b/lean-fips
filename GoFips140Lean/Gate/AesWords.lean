/-
  Gate/AesWords.lean — the word algebra between crypto/internal/fips140/aes
  (go1.24.7) and the FIPS 197 reference.

  Go keeps the state as four big-endian `uint32` words and computes a round
  by table lookups; the reference keeps four columns of bytes. `packW`
  (Gate/AesTables.lean) packs a column into a word, `packSt` a state into
  four words. This file proves that the word computations Go performs are
  the reference's transformations under that packing.

  * The algebra: `packW` is a homomorphism for XOR (`pack_xor`); Go's byte
    extractions `uint8(w >> 24)` … `uint8(w)` and table indices
    `w >> 24`, `w >> 16 & 0xff`, … read the column's bytes back
    (`byte0_pack` … `byte3_pack`, `idx0_pack` … `idx3_pack`). The OR of the
    four shifted bytes is their XOR (`packW_eq_xor`), shown per bit from the
    byte masks; the single-byte facts are finite checks over the 256 bytes.
  * Go's shapes over `UInt32`: `be32` (`BEUint32`'s expression), `loadSt`,
    `storeSt`, the middle-round quarter `encQ`/`decQ`, the last-round quarter
    `lastQ`, and the whole ciphers `encRef`/`decRef` over a list of round-key
    words.
  * To FIPS 197: each Go shape is the corresponding reference
    transformation under `packSt` (`encRound_spec`, `encLast_spec`,
    `decRound_spec`, `decLast_spec`, …), and `encRef`/`decRef` are `cipher`
    and `eqInvCipher` (`encRef_spec`, `decRef_spec`).
-/

import GoFips140Lean.Gate.AesTables

namespace Go.Gate.AesWords

open Go
open Go.Gate.AesTables
open Go.Spec.AES (Word St)

/-! ## Definitions -/

/-- The state as Go holds it: four words `s0 … s3`. -/
structure W4 where
  s0 : UInt32
  s1 : UInt32
  s2 : UInt32
  s3 : UInt32
  deriving DecidableEq, Repr

/-- A reference state packed column by column. -/
def packSt (s : St) : W4 := ⟨packW s.c0, packW s.c1, packW s.c2, packW s.c3⟩

/-- Four consecutive round-key words from index `k`. -/
def keyAt (ks : List UInt32) (k : Nat) : W4 :=
  ⟨ks.getD k 0, ks.getD (k + 1) 0, ks.getD (k + 2) 0, ks.getD (k + 3) 0⟩

/-- `byteorder.BEUint32`'s expression. -/
def be32 (a b c d : UInt8) : UInt32 :=
  d.toUInt32 ||| c.toUInt32 <<< 8 ||| b.toUInt32 <<< 16 ||| a.toUInt32 <<< 24

/-- The four words of a 16-byte block, big-endian. -/
def loadSt (bs : List UInt8) : W4 :=
  let g := fun i => bs.getD i 0
  ⟨be32 (g 0) (g 1) (g 2) (g 3), be32 (g 4) (g 5) (g 6) (g 7),
   be32 (g 8) (g 9) (g 10) (g 11), be32 (g 12) (g 13) (g 14) (g 15)⟩

/-- `byteorder.BEPutUint32`'s four bytes. -/
def beBytes32 (v : UInt32) : List UInt8 :=
  [u32_to_u8 (v >>> 24), u32_to_u8 (v >>> 16), u32_to_u8 (v >>> 8), u32_to_u8 v]

/-- The 16 bytes of four words, big-endian. -/
def storeSt (s : W4) : List UInt8 :=
  beBytes32 s.s0 ++ beBytes32 s.s1 ++ beBytes32 s.s2 ++ beBytes32 s.s3

/-- Word-wise XOR. -/
def xor4 (s k : W4) : W4 := ⟨s.s0 ^^^ k.s0, s.s1 ^^^ k.s1, s.s2 ^^^ k.s2, s.s3 ^^^ k.s3⟩

/-- One word of a middle encryption round. -/
def encQ (k a b c d : UInt32) : UInt32 :=
  k ^^^ te0w (u32_to_u8 (a >>> 24)) ^^^ te1w (u32_to_u8 (b >>> 16)) ^^^
    te2w (u32_to_u8 (c >>> 8)) ^^^ te3w (u32_to_u8 d)

/-- A middle encryption round. -/
def encRoundRef (k s : W4) : W4 :=
  ⟨encQ k.s0 s.s0 s.s1 s.s2 s.s3, encQ k.s1 s.s1 s.s2 s.s3 s.s0,
   encQ k.s2 s.s2 s.s3 s.s0 s.s1, encQ k.s3 s.s3 s.s0 s.s1 s.s2⟩

/-- One word of a middle decryption round. -/
def decQ (k a b c d : UInt32) : UInt32 :=
  k ^^^ td0w (u32_to_u8 (a >>> 24)) ^^^ td1w (u32_to_u8 (b >>> 16)) ^^^
    td2w (u32_to_u8 (c >>> 8)) ^^^ td3w (u32_to_u8 d)

/-- A middle decryption round. -/
def decRoundRef (k s : W4) : W4 :=
  ⟨decQ k.s0 s.s0 s.s3 s.s2 s.s1, decQ k.s1 s.s1 s.s0 s.s3 s.s2,
   decQ k.s2 s.s2 s.s1 s.s0 s.s3, decQ k.s3 s.s3 s.s2 s.s1 s.s0⟩

/-- One word of the last round, `S` the S-box read at an index. -/
def lastQ (S : Nat → UInt8) (k a b c d : UInt32) : UInt32 :=
  ((S (a >>> 24).toNat).toUInt32 <<< 24 ||| (S (b >>> 16 &&& 255).toNat).toUInt32 <<< 16 |||
    (S (c >>> 8 &&& 255).toNat).toUInt32 <<< 8 ||| (S (d &&& 255).toNat).toUInt32) ^^^ k

/-- The last encryption round. -/
def encLastRef (k s : W4) : W4 :=
  ⟨lastQ sbox0n k.s0 s.s0 s.s1 s.s2 s.s3, lastQ sbox0n k.s1 s.s1 s.s2 s.s3 s.s0,
   lastQ sbox0n k.s2 s.s2 s.s3 s.s0 s.s1, lastQ sbox0n k.s3 s.s3 s.s0 s.s1 s.s2⟩

/-- The last decryption round. -/
def decLastRef (k s : W4) : W4 :=
  ⟨lastQ sbox1n k.s0 s.s0 s.s3 s.s2 s.s1, lastQ sbox1n k.s1 s.s1 s.s0 s.s3 s.s2,
   lastQ sbox1n k.s2 s.s2 s.s1 s.s0 s.s3, lastQ sbox1n k.s3 s.s3 s.s2 s.s1 s.s0⟩

/-- Encryption in Go's shape over the round-key words `ks`. It agrees with Go's
    `encryptBlockGeneric` only when `2 ≤ Nr`: Go's last round reads `t0`..`t3`, which hold the
    state only after at least one middle round. -/
def encRef (Nr : Nat) (ks : List UInt32) (bs : List UInt8) : List UInt8 :=
  storeSt (encLastRef (keyAt ks (4 * Nr))
    ((List.range (Nr - 1)).foldl (fun s r => encRoundRef (keyAt ks (4 * (r + 1))) s)
      (xor4 (loadSt bs) (keyAt ks 0))))

/-- Decryption in Go's shape over the round-key words `ks`. It agrees with Go's
    `decryptBlockGeneric` only when `2 ≤ Nr`: Go's last round reads `t0`..`t3`, which hold the
    state only after at least one middle round. -/
def decRef (Nr : Nat) (ks : List UInt32) (bs : List UInt8) : List UInt8 :=
  storeSt (decLastRef (keyAt ks (4 * Nr))
    ((List.range (Nr - 1)).foldl (fun s r => decRoundRef (keyAt ks (4 * (r + 1))) s)
      (xor4 (loadSt bs) (keyAt ks 0))))

/-- The round keys of an expanded key, last set first. -/
def revKeys (Nr : Nat) (dw : List Word) : List Word :=
  (List.range (Nr + 1)).flatMap fun j =>
    [dw.getD (4 * (Nr - j)) .zero, dw.getD (4 * (Nr - j) + 1) .zero,
     dw.getD (4 * (Nr - j) + 2) .zero, dw.getD (4 * (Nr - j) + 3) .zero]

/-! ## Concrete checks -/

/-- Hex digits to bytes, for the checks below. -/
private def hexB (s : String) : List UInt8 :=
  let v (c : Char) : Nat := if c.toNat ≥ 97 then c.toNat - 87 else c.toNat - 48
  let rec go : List Char → List UInt8
    | a :: b :: r => (16 * v a + v b).toUInt8 :: go r
    | _ => []
  go s.toList

/-- A state of sixteen distinct bytes. -/
private def tS : St := St.ofBytes (hexB "0123456789abcdeffedcba9876543210")
/-- A key state of sixteen other distinct bytes. -/
private def tK : St := St.ofBytes (hexB "1f2e3d4c5b6a79880817263544536271")
private def tW : Word := ⟨0x3a, 0xc5, 0x07, 0xf1⟩

#guard packW tW ^^^ packW tK.c1 == packW (tW.xor tK.c1)
#guard u32_to_u8 (packW tW >>> 24) == tW.b0
#guard u32_to_u8 (packW tW >>> 16) == tW.b1
#guard u32_to_u8 (packW tW >>> 8) == tW.b2
#guard u32_to_u8 (packW tW) == tW.b3
#guard (packW tW >>> 24).toNat == tW.b0.toNat
#guard (packW tW >>> 16 &&& 255).toNat == tW.b1.toNat
#guard (packW tW >>> 8 &&& 255).toNat == tW.b2.toNat
#guard (packW tW &&& 255).toNat == tW.b3.toNat
#guard packW tW == (tW.b0.toUInt32 <<< 24 ^^^ tW.b1.toUInt32 <<< 16 ^^^ tW.b2.toUInt32 <<< 8 ^^^
  tW.b3.toUInt32)
#guard be32 0x3a 0xc5 0x07 0xf1 == packW ⟨0x3a, 0xc5, 0x07, 0xf1⟩
#guard loadSt (hexB "0123456789abcdeffedcba9876543210") ==
  packSt (St.ofBytes (hexB "0123456789abcdeffedcba9876543210"))
#guard storeSt (packSt tS) == tS.toBytes
#guard xor4 (packSt tS) (packSt tK) == packSt (Spec.AES.addRoundKey tS tK)
#guard encRoundRef (packSt tK) (packSt tS) == packSt (Spec.AES.addRoundKey
  (Spec.AES.mixColumns (Spec.AES.shiftRows (Spec.AES.subBytes tS))) tK)
#guard encLastRef (packSt tK) (packSt tS) == packSt (Spec.AES.addRoundKey
  (Spec.AES.shiftRows (Spec.AES.subBytes tS)) tK)
#guard decRoundRef (packSt tK) (packSt tS) == packSt (Spec.AES.addRoundKey
  (Spec.AES.invMixColumns (Spec.AES.invShiftRows (Spec.AES.invSubBytes tS))) tK)
#guard decLastRef (packSt tK) (packSt tS) == packSt (Spec.AES.addRoundKey
  (Spec.AES.invShiftRows (Spec.AES.invSubBytes tS)) tK)

-- FIPS 197 C.1.
private def c1Key : List UInt8 := hexB "000102030405060708090a0b0c0d0e0f"
private def c1Pt : List UInt8 := hexB "00112233445566778899aabbccddeeff"
private def c1Ct : List UInt8 := hexB "69c4e0d86a7b0430d8cdb78070b4c55a"

#guard (List.range 11).all fun r =>
  keyAt ((Spec.AES.keyExpansion 4 10 c1Key).map packW ++ List.replicate 16 0) (4 * r) ==
    packSt (Spec.AES.roundKey (Spec.AES.keyExpansion 4 10 c1Key) r)
#guard (List.range 11).all fun j =>
  keyAt ((revKeys 10 (Spec.AES.keyExpansionEIC 4 10 c1Key)).map packW ++ List.replicate 16 0)
      (4 * j) ==
    packSt (Spec.AES.roundKey (Spec.AES.keyExpansionEIC 4 10 c1Key) (10 - j))
#guard encRef 10 ((Spec.AES.keyExpansion 4 10 c1Key).map packW ++ List.replicate 16 0) c1Pt ==
  Spec.AES.cipher 10 (Spec.AES.keyExpansion 4 10 c1Key) c1Pt
#guard encRef 10 ((Spec.AES.keyExpansion 4 10 c1Key).map packW ++ List.replicate 16 0) c1Pt ==
  c1Ct
#guard decRef 10 ((revKeys 10 (Spec.AES.keyExpansionEIC 4 10 c1Key)).map packW ++
    List.replicate 16 0) c1Ct ==
  Spec.AES.eqInvCipher 10 (Spec.AES.keyExpansionEIC 4 10 c1Key) c1Ct
#guard decRef 10 ((revKeys 10 (Spec.AES.keyExpansionEIC 4 10 c1Key)).map packW ++
    List.replicate 16 0) c1Ct ==
  c1Pt

-- FIPS 197 C.2 (Nk = 6, Nr = 12) and C.3 (Nk = 8, Nr = 14), same plaintext.
private def c2Key : List UInt8 := hexB "000102030405060708090a0b0c0d0e0f1011121314151617"
private def c2Ct : List UInt8 := hexB "dda97ca4864cdfe06eaf70a0ec0d7191"
private def c3Key : List UInt8 :=
  hexB "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"
private def c3Ct : List UInt8 := hexB "8ea2b7ca516745bfeafc49904b496089"

#guard (List.range 13).all fun r =>
  keyAt ((Spec.AES.keyExpansion 6 12 c2Key).map packW ++ List.replicate 16 0) (4 * r) ==
    packSt (Spec.AES.roundKey (Spec.AES.keyExpansion 6 12 c2Key) r)
#guard (List.range 13).all fun j =>
  keyAt ((revKeys 12 (Spec.AES.keyExpansionEIC 6 12 c2Key)).map packW ++ List.replicate 16 0)
      (4 * j) ==
    packSt (Spec.AES.roundKey (Spec.AES.keyExpansionEIC 6 12 c2Key) (12 - j))
#guard encRef 12 ((Spec.AES.keyExpansion 6 12 c2Key).map packW ++ List.replicate 16 0) c1Pt ==
  Spec.AES.cipher 12 (Spec.AES.keyExpansion 6 12 c2Key) c1Pt
#guard encRef 12 ((Spec.AES.keyExpansion 6 12 c2Key).map packW ++ List.replicate 16 0) c1Pt ==
  c2Ct
#guard decRef 12 ((revKeys 12 (Spec.AES.keyExpansionEIC 6 12 c2Key)).map packW ++
    List.replicate 16 0) c2Ct ==
  Spec.AES.eqInvCipher 12 (Spec.AES.keyExpansionEIC 6 12 c2Key) c2Ct
#guard decRef 12 ((revKeys 12 (Spec.AES.keyExpansionEIC 6 12 c2Key)).map packW ++
    List.replicate 16 0) c2Ct ==
  c1Pt

#guard (List.range 15).all fun r =>
  keyAt ((Spec.AES.keyExpansion 8 14 c3Key).map packW ++ List.replicate 16 0) (4 * r) ==
    packSt (Spec.AES.roundKey (Spec.AES.keyExpansion 8 14 c3Key) r)
#guard (List.range 15).all fun j =>
  keyAt ((revKeys 14 (Spec.AES.keyExpansionEIC 8 14 c3Key)).map packW ++ List.replicate 16 0)
      (4 * j) ==
    packSt (Spec.AES.roundKey (Spec.AES.keyExpansionEIC 8 14 c3Key) (14 - j))
#guard encRef 14 ((Spec.AES.keyExpansion 8 14 c3Key).map packW ++ List.replicate 16 0) c1Pt ==
  Spec.AES.cipher 14 (Spec.AES.keyExpansion 8 14 c3Key) c1Pt
#guard encRef 14 ((Spec.AES.keyExpansion 8 14 c3Key).map packW ++ List.replicate 16 0) c1Pt ==
  c3Ct
#guard decRef 14 ((revKeys 14 (Spec.AES.keyExpansionEIC 8 14 c3Key)).map packW ++
    List.replicate 16 0) c3Ct ==
  Spec.AES.eqInvCipher 14 (Spec.AES.keyExpansionEIC 8 14 c3Key) c3Ct
#guard decRef 14 ((revKeys 14 (Spec.AES.keyExpansionEIC 8 14 c3Key)).map packW ++
    List.replicate 16 0) c3Ct ==
  c1Pt

/-! ## Single-byte facts

Each is a finite check over the 256 bytes (`(List.range 256).all …`, read at
`b.toNat` for a free byte `b`), preceded by a `#guard` of the same claim. -/

/-- A check over the 256 bytes read at a free byte. -/
theorem aesW_all_bytes (p : UInt8 → Bool) (h : ((List.range 256).all fun n => p n.toUInt8) = true)
    (b : UInt8) : p b = true := by
  have := List.all_eq_true.mp h b.toNat (List.mem_range.mpr (by have := b.toNat_lt; omega))
  rwa [show b.toNat.toUInt8 = b from by simp] at this

/-- Each shifted byte lies in its own byte of the word. -/
def aesW_masksP (b : UInt8) : Bool :=
  (b.toUInt32 <<< 24 &&& (0xff000000 : UInt32)) == b.toUInt32 <<< 24 &&
  (b.toUInt32 <<< 16 &&& (0x00ff0000 : UInt32)) == b.toUInt32 <<< 16 &&
  (b.toUInt32 <<< 8 &&& (0x0000ff00 : UInt32)) == b.toUInt32 <<< 8 &&
  (b.toUInt32 &&& (0x000000ff : UInt32)) == b.toUInt32

/-- The byte read by `>>> 24` from each shifted byte. -/
def aesW_shr24P (b : UInt8) : Bool :=
  (b.toUInt32 <<< 24 >>> 24).toUInt8 == b && (b.toUInt32 <<< 16 >>> 24).toUInt8 == 0 &&
  (b.toUInt32 <<< 8 >>> 24).toUInt8 == 0 && (b.toUInt32 >>> 24).toUInt8 == 0

/-- The byte read by `>>> 16` from each shifted byte. -/
def aesW_shr16P (b : UInt8) : Bool :=
  (b.toUInt32 <<< 24 >>> 16).toUInt8 == 0 && (b.toUInt32 <<< 16 >>> 16).toUInt8 == b &&
  (b.toUInt32 <<< 8 >>> 16).toUInt8 == 0 && (b.toUInt32 >>> 16).toUInt8 == 0

/-- The byte read by `>>> 8` from each shifted byte. -/
def aesW_shr8P (b : UInt8) : Bool :=
  (b.toUInt32 <<< 24 >>> 8).toUInt8 == 0 && (b.toUInt32 <<< 16 >>> 8).toUInt8 == 0 &&
  (b.toUInt32 <<< 8 >>> 8).toUInt8 == b && (b.toUInt32 >>> 8).toUInt8 == 0

/-- The low byte of each shifted byte. -/
def aesW_shr0P (b : UInt8) : Bool :=
  (b.toUInt32 <<< 24).toUInt8 == 0 && (b.toUInt32 <<< 16).toUInt8 == 0 &&
  (b.toUInt32 <<< 8).toUInt8 == 0 && b.toUInt32.toUInt8 == b

#guard (List.range 256).all fun n => aesW_masksP n.toUInt8
theorem aesW_masks_all : ((List.range 256).all fun n => aesW_masksP n.toUInt8) = true := by
  decide +kernel

#guard (List.range 256).all fun n => aesW_shr24P n.toUInt8
theorem aesW_shr24_all : ((List.range 256).all fun n => aesW_shr24P n.toUInt8) = true := by
  decide +kernel

#guard (List.range 256).all fun n => aesW_shr16P n.toUInt8
theorem aesW_shr16_all : ((List.range 256).all fun n => aesW_shr16P n.toUInt8) = true := by
  decide +kernel

#guard (List.range 256).all fun n => aesW_shr8P n.toUInt8
theorem aesW_shr8_all : ((List.range 256).all fun n => aesW_shr8P n.toUInt8) = true := by
  decide +kernel

#guard (List.range 256).all fun n => aesW_shr0P n.toUInt8
theorem aesW_shr0_all : ((List.range 256).all fun n => aesW_shr0P n.toUInt8) = true := by
  decide +kernel

theorem aesW_masks (b : UInt8) :
    (b.toUInt32 <<< 24 &&& (0xff000000 : UInt32)) = b.toUInt32 <<< 24 ∧
    (b.toUInt32 <<< 16 &&& (0x00ff0000 : UInt32)) = b.toUInt32 <<< 16 ∧
    (b.toUInt32 <<< 8 &&& (0x0000ff00 : UInt32)) = b.toUInt32 <<< 8 ∧
    (b.toUInt32 &&& (0x000000ff : UInt32)) = b.toUInt32 := by
  have h := aesW_all_bytes aesW_masksP aesW_masks_all b
  simp only [aesW_masksP, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem aesW_shr24 (b : UInt8) :
    (b.toUInt32 <<< 24 >>> 24).toUInt8 = b ∧ (b.toUInt32 <<< 16 >>> 24).toUInt8 = 0 ∧
    (b.toUInt32 <<< 8 >>> 24).toUInt8 = 0 ∧ (b.toUInt32 >>> 24).toUInt8 = 0 := by
  have h := aesW_all_bytes aesW_shr24P aesW_shr24_all b
  simp only [aesW_shr24P, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem aesW_shr16 (b : UInt8) :
    (b.toUInt32 <<< 24 >>> 16).toUInt8 = 0 ∧ (b.toUInt32 <<< 16 >>> 16).toUInt8 = b ∧
    (b.toUInt32 <<< 8 >>> 16).toUInt8 = 0 ∧ (b.toUInt32 >>> 16).toUInt8 = 0 := by
  have h := aesW_all_bytes aesW_shr16P aesW_shr16_all b
  simp only [aesW_shr16P, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem aesW_shr8 (b : UInt8) :
    (b.toUInt32 <<< 24 >>> 8).toUInt8 = 0 ∧ (b.toUInt32 <<< 16 >>> 8).toUInt8 = 0 ∧
    (b.toUInt32 <<< 8 >>> 8).toUInt8 = b ∧ (b.toUInt32 >>> 8).toUInt8 = 0 := by
  have h := aesW_all_bytes aesW_shr8P aesW_shr8_all b
  simp only [aesW_shr8P, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem aesW_shr0 (b : UInt8) :
    (b.toUInt32 <<< 24).toUInt8 = 0 ∧ (b.toUInt32 <<< 16).toUInt8 = 0 ∧
    (b.toUInt32 <<< 8).toUInt8 = 0 ∧ b.toUInt32.toUInt8 = b := by
  have h := aesW_all_bytes aesW_shr0P aesW_shr0_all b
  simp only [aesW_shr0P, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-! ## OR of disjoint words is XOR -/

/-- Words inside disjoint masks have no common bit. -/
theorem and_zero_of_masks {x y mx my : UInt32} (hx : x &&& mx = x) (hy : y &&& my = y)
    (hm : mx &&& my = 0) : x &&& y = 0 := by
  rw [← hx, ← hy]
  have : (x &&& mx) &&& (y &&& my) = (x &&& y) &&& (mx &&& my) := by ac_rfl
  rw [this, hm, UInt32.and_zero]

/-- Bit `i` of two words with no common bit. -/
theorem getLsbD_and_zero {a b : UInt32} (h : a &&& b = 0) (i : Nat) :
    (a.toBitVec.getLsbD i && b.toBitVec.getLsbD i) = false := by
  have h' := congrArg (fun v => (UInt32.toBitVec v).getLsbD i) h
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_zero, BitVec.getLsbD_and,
    BitVec.getLsbD_zero] at h'
  exact h'

/-- Four pairwise disjoint words: OR is XOR. -/
theorem or4_eq_xor4 {x y z w : UInt32} (hxy : x &&& y = 0) (hxz : x &&& z = 0)
    (hxw : x &&& w = 0) (hyz : y &&& z = 0) (hyw : y &&& w = 0) (hzw : z &&& w = 0) :
    x ||| y ||| z ||| w = x ^^^ y ^^^ z ^^^ w := by
  apply UInt32.toBitVec_inj.1
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_xor]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have h1 := getLsbD_and_zero hxy i
  have h2 := getLsbD_and_zero hxz i
  have h3 := getLsbD_and_zero hxw i
  have h4 := getLsbD_and_zero hyz i
  have h5 := getLsbD_and_zero hyw i
  have h6 := getLsbD_and_zero hzw i
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor]
  revert h1 h2 h3 h4 h5 h6
  cases x.toBitVec.getLsbD i <;> cases y.toBitVec.getLsbD i <;>
    cases z.toBitVec.getLsbD i <;> cases w.toBitVec.getLsbD i <;> simp

#guard ((0xff000000 : UInt32) &&& 0x00ff0000) == 0 && ((0xff000000 : UInt32) &&& 0x0000ff00) == 0 &&
  ((0xff000000 : UInt32) &&& 0x000000ff) == 0 && ((0x00ff0000 : UInt32) &&& 0x0000ff00) == 0 &&
  ((0x00ff0000 : UInt32) &&& 0x000000ff) == 0 && ((0x0000ff00 : UInt32) &&& 0x000000ff) == 0

/-- A packed word is the XOR of its four shifted bytes. -/
theorem packW_eq_xor (w : Word) : packW w =
    w.b0.toUInt32 <<< 24 ^^^ w.b1.toUInt32 <<< 16 ^^^ w.b2.toUInt32 <<< 8 ^^^ w.b3.toUInt32 := by
  have m0 := aesW_masks w.b0
  have m1 := aesW_masks w.b1
  have m2 := aesW_masks w.b2
  have m3 := aesW_masks w.b3
  unfold packW
  exact or4_eq_xor4 (and_zero_of_masks m0.1 m1.2.1 rfl) (and_zero_of_masks m0.1 m2.2.2.1 rfl)
    (and_zero_of_masks m0.1 m3.2.2.2 rfl) (and_zero_of_masks m1.2.1 m2.2.2.1 rfl)
    (and_zero_of_masks m1.2.1 m3.2.2.2 rfl) (and_zero_of_masks m2.2.2.1 m3.2.2.2 rfl)

/-! ## The algebra -/

theorem xor_left_comm32 (a b c : UInt32) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← UInt32.xor_assoc, UInt32.xor_comm a b, UInt32.xor_assoc]

theorem or_left_comm32 (a b c : UInt32) : a ||| (b ||| c) = b ||| (a ||| c) := by
  rw [← UInt32.or_assoc, UInt32.or_comm a b, UInt32.or_assoc]

/-- `packW` of a literal word. -/
theorem packW_mk (a b c d : UInt8) :
    packW ⟨a, b, c, d⟩ = a.toUInt32 <<< 24 ||| b.toUInt32 <<< 16 ||| c.toUInt32 <<< 8 ||| d.toUInt32 :=
  rfl

/-- XOR of two bytes, widened and shifted. -/
theorem shl_xor8 (x y : UInt8) (s : UInt32) :
    (x ^^^ y).toUInt32 <<< s = x.toUInt32 <<< s ^^^ y.toUInt32 <<< s := by
  rw [UInt8.toUInt32_xor, UInt32.shiftLeft_xor]

theorem pack_xor (a b : Word) : packW a ^^^ packW b = packW (a.xor b) := by
  rw [packW_eq_xor, packW_eq_xor, packW_eq_xor]
  unfold Word.xor
  dsimp only
  rw [shl_xor8, shl_xor8, shl_xor8, UInt8.toUInt32_xor]
  simp only [UInt32.xor_assoc, xor_left_comm32]

theorem byte0_pack (w : Word) : u32_to_u8 (packW w >>> 24) = w.b0 := by
  unfold u32_to_u8
  rw [packW_eq_xor, UInt32.shiftRight_xor, UInt32.shiftRight_xor, UInt32.shiftRight_xor,
    UInt32.toUInt8_xor, UInt32.toUInt8_xor, UInt32.toUInt8_xor,
    (aesW_shr24 w.b0).1, (aesW_shr24 w.b1).2.1, (aesW_shr24 w.b2).2.2.1, (aesW_shr24 w.b3).2.2.2,
    UInt8.xor_zero, UInt8.xor_zero, UInt8.xor_zero]
theorem byte1_pack (w : Word) : u32_to_u8 (packW w >>> 16) = w.b1 := by
  unfold u32_to_u8
  rw [packW_eq_xor, UInt32.shiftRight_xor, UInt32.shiftRight_xor, UInt32.shiftRight_xor,
    UInt32.toUInt8_xor, UInt32.toUInt8_xor, UInt32.toUInt8_xor,
    (aesW_shr16 w.b0).1, (aesW_shr16 w.b1).2.1, (aesW_shr16 w.b2).2.2.1, (aesW_shr16 w.b3).2.2.2,
    UInt8.xor_zero, UInt8.xor_zero, UInt8.zero_xor]
theorem byte2_pack (w : Word) : u32_to_u8 (packW w >>> 8) = w.b2 := by
  unfold u32_to_u8
  rw [packW_eq_xor, UInt32.shiftRight_xor, UInt32.shiftRight_xor, UInt32.shiftRight_xor,
    UInt32.toUInt8_xor, UInt32.toUInt8_xor, UInt32.toUInt8_xor,
    (aesW_shr8 w.b0).1, (aesW_shr8 w.b1).2.1, (aesW_shr8 w.b2).2.2.1, (aesW_shr8 w.b3).2.2.2,
    UInt8.xor_zero, UInt8.zero_xor, UInt8.zero_xor]
theorem byte3_pack (w : Word) : u32_to_u8 (packW w) = w.b3 := by
  unfold u32_to_u8
  rw [packW_eq_xor, UInt32.toUInt8_xor, UInt32.toUInt8_xor, UInt32.toUInt8_xor,
    (aesW_shr0 w.b0).1, (aesW_shr0 w.b1).2.1, (aesW_shr0 w.b2).2.2.1, (aesW_shr0 w.b3).2.2.2,
    UInt8.zero_xor, UInt8.zero_xor, UInt8.zero_xor]

/-- `x &&& 255` as an index is the low byte. -/
theorem toNat_and255 (x : UInt32) : (x &&& 255).toNat = (u32_to_u8 x).toNat := by
  unfold u32_to_u8
  rw [UInt32.toNat_and, UInt32.toNat_toUInt8, show ((255 : UInt32).toNat) = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- A word shifted right by 24 is below 256. -/
theorem shr24_lt (x : UInt32) : (x >>> 24).toNat < 256 := by
  rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    show (24 : UInt32).toNat % 32 = 24 from rfl]
  have h : x.toNat < 2 ^ 24 * 256 := x.toNat_lt
  exact Nat.div_lt_of_lt_mul h

theorem idx0_pack (w : Word) : (packW w >>> 24).toNat = w.b0.toNat := by
  have h := congrArg UInt8.toNat (byte0_pack w)
  unfold u32_to_u8 at h
  rw [UInt32.toNat_toUInt8, Nat.mod_eq_of_lt (shr24_lt _)] at h
  exact h
theorem idx1_pack (w : Word) : (packW w >>> 16 &&& 255).toNat = w.b1.toNat := by
  rw [toNat_and255, byte1_pack]
theorem idx2_pack (w : Word) : (packW w >>> 8 &&& 255).toNat = w.b2.toNat := by
  rw [toNat_and255, byte2_pack]
theorem idx3_pack (w : Word) : (packW w &&& 255).toNat = w.b3.toNat := by
  rw [toNat_and255, byte3_pack]

theorem be32_pack (a b c d : UInt8) : be32 a b c d = packW ⟨a, b, c, d⟩ := by
  rw [packW_mk]
  unfold be32
  simp only [UInt32.or_assoc, UInt32.or_comm]

/-! ## The rounds, one word at a time -/

theorem beBytes32_pack (w : Word) : beBytes32 (packW w) = w.bytes := by
  unfold beBytes32 Word.bytes
  rw [byte0_pack, byte1_pack, byte2_pack, byte3_pack]

theorem encQ_pack (k a b c d : Word) :
    encQ (packW k) (packW a) (packW b) (packW c) (packW d) =
      packW ((Spec.AES.mixColumn ⟨Spec.AES.sbox a.b0, Spec.AES.sbox b.b1,
        Spec.AES.sbox c.b2, Spec.AES.sbox d.b3⟩).xor k) := by
  unfold encQ
  rw [byte0_pack, byte1_pack, byte2_pack, byte3_pack, te0w_eq, te1w_eq, te2w_eq, te3w_eq,
    pack_xor, pack_xor, pack_xor, pack_xor]
  congr 1
  unfold Word.xor Spec.AES.mixColumn
  dsimp only
  congr 1 <;> ac_rfl

theorem decQ_pack (k a b c d : Word) :
    decQ (packW k) (packW a) (packW b) (packW c) (packW d) =
      packW ((Spec.AES.invMixColumn ⟨Spec.AES.invSbox a.b0, Spec.AES.invSbox b.b1,
        Spec.AES.invSbox c.b2, Spec.AES.invSbox d.b3⟩).xor k) := by
  unfold decQ
  rw [byte0_pack, byte1_pack, byte2_pack, byte3_pack, td0w_eq, td1w_eq, td2w_eq, td3w_eq,
    pack_xor, pack_xor, pack_xor, pack_xor]
  congr 1
  unfold Word.xor Spec.AES.invMixColumn
  dsimp only
  congr 1 <;> ac_rfl

theorem lastQ_pack (S : Nat → UInt8) (f : UInt8 → UInt8) (hS : ∀ b : UInt8, S b.toNat = f b)
    (k a b c d : Word) :
    lastQ S (packW k) (packW a) (packW b) (packW c) (packW d) =
      packW (Word.xor ⟨f a.b0, f b.b1, f c.b2, f d.b3⟩ k) := by
  unfold lastQ
  rw [idx0_pack, idx1_pack, idx2_pack, idx3_pack, hS, hS, hS, hS, ← packW_mk, pack_xor]

/-! ## To FIPS 197 -/

theorem loadSt_spec (bs : List UInt8) : loadSt bs = packSt (St.ofBytes bs) := by
  unfold loadSt packSt St.ofBytes
  simp only [be32_pack]

theorem storeSt_spec (s : St) : storeSt (packSt s) = s.toBytes := by
  unfold storeSt packSt St.toBytes
  simp only [beBytes32_pack]

theorem xor4_spec (s k : St) :
    xor4 (packSt s) (packSt k) = packSt (Spec.AES.addRoundKey s k) := by
  unfold xor4 packSt Spec.AES.addRoundKey
  simp only [pack_xor]

theorem encRound_spec (s k : St) :
    encRoundRef (packSt k) (packSt s) = packSt (Spec.AES.addRoundKey
      (Spec.AES.mixColumns (Spec.AES.shiftRows (Spec.AES.subBytes s))) k) := by
  unfold encRoundRef packSt
  simp only [encQ_pack]
  rfl

theorem encLast_spec (s k : St) :
    encLastRef (packSt k) (packSt s) = packSt (Spec.AES.addRoundKey
      (Spec.AES.shiftRows (Spec.AES.subBytes s)) k) := by
  unfold encLastRef packSt
  simp only [lastQ_pack sbox0n Spec.AES.sbox sbox0n_eq]
  rfl

theorem decRound_spec (s k : St) :
    decRoundRef (packSt k) (packSt s) = packSt (Spec.AES.addRoundKey
      (Spec.AES.invMixColumns (Spec.AES.invShiftRows (Spec.AES.invSubBytes s))) k) := by
  unfold decRoundRef packSt
  simp only [decQ_pack]
  rfl

theorem decLast_spec (s k : St) :
    decLastRef (packSt k) (packSt s) = packSt (Spec.AES.addRoundKey
      (Spec.AES.invShiftRows (Spec.AES.invSubBytes s)) k) := by
  unfold decLastRef packSt
  simp only [lastQ_pack sbox1n Spec.AES.invSbox sbox1n_eq]
  rfl

/-! ## Round keys -/

/-- Entry `i` of the packed key words, inside the key. -/
theorem getD_pack (w : List Word) (pad : List UInt32) (i : Nat) (h : i < w.length) :
    (w.map packW ++ pad).getD i 0 = packW (w.getD i .zero) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h),
    List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem keyAt_pack (w : List Word) (pad : List UInt32) (r : Nat) (h : 4 * r + 3 < w.length) :
    keyAt (w.map packW ++ pad) (4 * r) = packSt (Spec.AES.roundKey w r) := by
  unfold keyAt packSt Spec.AES.roundKey
  rw [getD_pack w pad _ (by omega), getD_pack w pad _ (by omega), getD_pack w pad _ (by omega),
    getD_pack w pad _ (by omega)]

/-- Blocks of four, flattened: the length. -/
theorem length_flatMap_range4 {α : Type} (f : Nat → List α) (hf : ∀ j, (f j).length = 4)
    (n : Nat) : ((List.range n).flatMap f).length = 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, hf]
    omega

/-- Blocks of four, flattened: entry `4 j + i` is entry `i` of block `j`. -/
theorem getElem?_flatMap_range4 {α : Type} (f : Nat → List α) (hf : ∀ j, (f j).length = 4)
    (n j i : Nat) (hj : j < n) (hi : i < 4) :
    ((List.range n).flatMap f)[4 * j + i]? = (f j)[i]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases h : j < n
    · rw [List.getElem?_append_left (by rw [length_flatMap_range4 f hf]; omega), ih h]
    · have hjn : j = n := by omega
      subst hjn
      rw [List.getElem?_append_right (by rw [length_flatMap_range4 f hf]; omega),
        length_flatMap_range4 f hf, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      congr 1
      omega

theorem length_revKeys (Nr : Nat) (dw : List Word) : (revKeys Nr dw).length = 4 * (Nr + 1) :=
  length_flatMap_range4 _ (fun _ => rfl) _

theorem revKeys_getD (Nr : Nat) (dw : List Word) (j i : Nat) (hj : j ≤ Nr) (hi : i < 4) :
    (revKeys Nr dw).getD (4 * j + i) .zero = dw.getD (4 * (Nr - j) + i) .zero := by
  rw [List.getD_eq_getElem?_getD, revKeys,
    getElem?_flatMap_range4 _ (fun _ => rfl) _ _ _ (by omega) hi]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

theorem keyAt_revKeys (Nr : Nat) (dw : List Word) (pad : List UInt32) (j : Nat) (hj : j ≤ Nr) :
    keyAt ((revKeys Nr dw).map packW ++ pad) (4 * j) =
      packSt (Spec.AES.roundKey dw (Nr - j)) := by
  have hl := length_revKeys Nr dw
  unfold keyAt packSt Spec.AES.roundKey
  rw [getD_pack _ pad _ (by omega), getD_pack _ pad _ (by omega), getD_pack _ pad _ (by omega),
    getD_pack _ pad _ (by omega), revKeys_getD Nr dw j 1 hj (by omega),
    revKeys_getD Nr dw j 2 hj (by omega), revKeys_getD Nr dw j 3 hj (by omega)]
  have h0 := revKeys_getD Nr dw j 0 hj (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0]

/-! ## The ciphers -/

theorem foldl_enc (w : List Word) (pad : List UInt32) (Nr : Nat) (hw : w.length = 4 * (Nr + 1)) :
    ∀ (L : List Nat) (s : St), (∀ r ∈ L, r < Nr - 1) →
      L.foldl (fun s r => encRoundRef (keyAt (w.map packW ++ pad) (4 * (r + 1))) s) (packSt s) =
        packSt (L.foldl (fun s r => Spec.AES.addRoundKey
          (Spec.AES.mixColumns (Spec.AES.shiftRows (Spec.AES.subBytes s)))
          (Spec.AES.roundKey w (r + 1))) s) := by
  intro L
  induction L with
  | nil => intro s _; rfl
  | cons r L ih =>
    intro s hL
    have hr := hL r List.mem_cons_self
    rw [List.foldl_cons, List.foldl_cons, keyAt_pack w pad (r + 1) (by omega), encRound_spec]
    exact ih _ (fun q hq => hL q (List.mem_cons_of_mem r hq))

theorem foldl_dec (dw : List Word) (pad : List UInt32) (Nr : Nat) :
    ∀ (L : List Nat) (s : St), (∀ r ∈ L, r < Nr - 1) →
      L.foldl (fun s r => decRoundRef (keyAt ((revKeys Nr dw).map packW ++ pad) (4 * (r + 1))) s)
          (packSt s) =
        packSt (L.foldl (fun s j => Spec.AES.addRoundKey
          (Spec.AES.invMixColumns (Spec.AES.invShiftRows (Spec.AES.invSubBytes s)))
          (Spec.AES.roundKey dw (Nr - 1 - j))) s) := by
  intro L
  induction L with
  | nil => intro s _; rfl
  | cons r L ih =>
    intro s hL
    have hr := hL r List.mem_cons_self
    rw [List.foldl_cons, List.foldl_cons, keyAt_revKeys Nr dw pad (r + 1) (by omega),
      decRound_spec, show Nr - (r + 1) = Nr - 1 - r by omega]
    exact ih _ (fun q hq => hL q (List.mem_cons_of_mem r hq))

theorem encRef_spec (Nr : Nat) (w : List Word) (pad : List UInt32) (bs : List UInt8)
    (hw : w.length = 4 * (Nr + 1)) :
    encRef Nr (w.map packW ++ pad) bs = Spec.AES.cipher Nr w bs := by
  have h0 := keyAt_pack w pad 0 (by omega)
  rw [Nat.mul_zero] at h0
  unfold encRef Spec.AES.cipher
  rw [loadSt_spec, h0, xor4_spec,
    foldl_enc w pad Nr hw _ _ (fun r hr => List.mem_range.mp hr),
    keyAt_pack w pad Nr (by omega), encLast_spec, storeSt_spec]

theorem decRef_spec (Nr : Nat) (dw : List Word) (pad : List UInt32) (bs : List UInt8) :
    decRef Nr ((revKeys Nr dw).map packW ++ pad) bs = Spec.AES.eqInvCipher Nr dw bs := by
  have h0 := keyAt_revKeys Nr dw pad 0 (Nat.zero_le _)
  rw [Nat.mul_zero, Nat.sub_zero] at h0
  have hN := keyAt_revKeys Nr dw pad Nr (Nat.le_refl _)
  rw [Nat.sub_self] at hN
  unfold decRef Spec.AES.eqInvCipher
  rw [loadSt_spec, h0, xor4_spec,
    foldl_dec dw pad Nr _ _ (fun r hr => List.mem_range.mp hr), hN, decLast_spec, storeSt_spec]

end Go.Gate.AesWords
