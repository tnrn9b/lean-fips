/-
  Spec/AES.lean — AES-128, AES-192 and AES-256 as FIPS 197 defines them.

  Everything here is transcribed from FIPS 197 (the 2023 update, "upd1";
  the 2001 text's figure numbers are in brackets; the example vectors of
  Appendix C come from the 2001 text, since upd1 moved them to NIST's
  example-values page) and from nothing else:
  the state (§3.4) and words (§3.5), the field GF(2^8) (§4.1–4.4), `Cipher`
  (§5.1, Algorithm 1) with `SubBytes` and the S-box (§5.1.1, Table 4
  [Figure 7]), `ShiftRows` (§5.1.2), `MixColumns` (§5.1.3), `AddRoundKey`
  (§5.1.4), `KeyExpansion` (§5.2, Algorithm 2) with `Rcon` (Table 5),
  `InvCipher` (§5.3, Algorithm 3) with the inverse S-box (Table 6
  [Figure 14]), and the Equivalent Inverse Cipher with its key schedule
  (§5.3.5, Algorithms 4 and 5).

  This file holds definitions and `#guard`s only. The guards check the
  definitions against the standard's own data: the S-box and inverse S-box
  tables, the field example of §4.2, the round constants, the expanded keys
  of Appendix A (A.1–A.3), the round-by-round example of Appendix B, and
  the example vectors of Appendix C (C.1–C.3) of the 2001 text.
-/

namespace Go.Spec.AES

/-! ## GF(2^8) (§4.1–4.4) -/

/-- `xtime(b)` of §4.2: multiplication by `x` modulo `m(x) = x^8 + x^4 + x^3
    + x + 1`, i.e. a left shift, then XOR `0x1b` if the top bit was set. -/
def xtime (b : UInt8) : UInt8 := (b <<< 1) ^^^ (if b &&& 0x80 = 0 then 0 else 0x1b)

/-- `a • b` of §4.2: the XOR of `xtime^i(a)` over the bits `i` set in `b`. -/
def gmul (a b : UInt8) : UInt8 :=
  (List.range 8).foldl
    (fun acc i => if b &&& ((1 : UInt8) <<< i.toUInt8) = 0 then acc
                  else acc ^^^ (Nat.repeat xtime i a)) 0

/-- `a^n` in GF(2^8). -/
def gpow (a : UInt8) : Nat → UInt8
  | 0 => 1
  | n + 1 => gmul (gpow a n) a

/-- The multiplicative inverse of §4.4, `b^254` (the group has order 255),
    with `0` mapped to `0`; `a^254` by repeated squaring (13 products). -/
def ginv (a : UInt8) : UInt8 :=
  let a2 := gmul a a
  let a4 := gmul a2 a2
  let a8 := gmul a4 a4
  let a16 := gmul a8 a8
  let a32 := gmul a16 a16
  let a64 := gmul a32 a32
  let a128 := gmul a64 a64
  gmul a2 (gmul a4 (gmul a8 (gmul a16 (gmul a32 (gmul a64 a128)))))

/-- Rotate a byte left by `n` bits (`0 < n < 8`). -/
def rotl8 (b : UInt8) (n : Nat) : UInt8 := (b <<< n.toUInt8) ||| (b >>> (8 - n).toUInt8)

/-- The S-box (§5.1.1, equation (5.3)): the inverse in GF(2^8), then the
    affine transformation `b_i ⊕ b_(i+4) ⊕ b_(i+5) ⊕ b_(i+6) ⊕ b_(i+7) ⊕ c_i`
    with `c = 0x63`. -/
def sbox (b : UInt8) : UInt8 :=
  let x := ginv b
  x ^^^ rotl8 x 1 ^^^ rotl8 x 2 ^^^ rotl8 x 3 ^^^ rotl8 x 4 ^^^ 0x63

/-- The inverse S-box (§5.3.2, Table 6): the inverse of the affine map
    (5.3), written out as `b_(i+2) ⊕ b_(i+5) ⊕ b_(i+7) ⊕ d_i` with
    `d = 0x05` (the standard gives the table, not this formula; Table 6 is
    checked below), then the inverse in GF(2^8). -/
def invSbox (b : UInt8) : UInt8 :=
  ginv (rotl8 b 1 ^^^ rotl8 b 3 ^^^ rotl8 b 6 ^^^ 0x05)

/-! ## Words and the state (§3.4, §3.5) -/

/-- A word of four bytes, `b0` first (§3.5). -/
structure Word where
  b0 : UInt8
  b1 : UInt8
  b2 : UInt8
  b3 : UInt8
  deriving DecidableEq, Repr

/-- The zero word. -/
def Word.zero : Word := ⟨0, 0, 0, 0⟩

/-- Bitwise XOR of two words. -/
def Word.xor (a b : Word) : Word := ⟨a.b0 ^^^ b.b0, a.b1 ^^^ b.b1, a.b2 ^^^ b.b2, a.b3 ^^^ b.b3⟩

/-- The four bytes of a word, in order. -/
def Word.bytes (w : Word) : List UInt8 := [w.b0, w.b1, w.b2, w.b3]

/-- The state (§3.4): four columns; byte `r` of column `c` is `s[r,c]`. -/
structure St where
  c0 : Word
  c1 : Word
  c2 : Word
  c3 : Word
  deriving DecidableEq, Repr

/-- Input block to state (§3.4, equation (3.6)): `s[r,c] = in[r + 4c]`. -/
def St.ofBytes (b : List UInt8) : St :=
  let g := fun i => b.getD i 0
  ⟨⟨g 0, g 1, g 2, g 3⟩, ⟨g 4, g 5, g 6, g 7⟩, ⟨g 8, g 9, g 10, g 11⟩, ⟨g 12, g 13, g 14, g 15⟩⟩

/-- State to output block (§3.4, equation (3.7)): `out[r + 4c] = s[r,c]`. -/
def St.toBytes (s : St) : List UInt8 := s.c0.bytes ++ s.c1.bytes ++ s.c2.bytes ++ s.c3.bytes

/-! ## The cipher's transformations (§5.1) -/

/-- `SubWord` (§5.2): the S-box on each byte of a word. -/
def subWord (w : Word) : Word := ⟨sbox w.b0, sbox w.b1, sbox w.b2, sbox w.b3⟩

/-- `InvSubWord`: the inverse S-box on each byte of a word. -/
def invSubWord (w : Word) : Word := ⟨invSbox w.b0, invSbox w.b1, invSbox w.b2, invSbox w.b3⟩

/-- `RotWord` (§5.2): `[a0,a1,a2,a3] ↦ [a1,a2,a3,a0]`. -/
def rotWord (w : Word) : Word := ⟨w.b1, w.b2, w.b3, w.b0⟩

/-- `Rcon[j]` (Table 5, §5.2): `[x^(j-1), 0, 0, 0]`, for `j ≥ 1`. -/
def rcon (j : Nat) : Word := ⟨Nat.repeat xtime (j - 1) 1, 0, 0, 0⟩

/-- `SubBytes` (§5.1.1). -/
def subBytes (s : St) : St := ⟨subWord s.c0, subWord s.c1, subWord s.c2, subWord s.c3⟩

/-- `ShiftRows` (§5.1.2): row `r` moves left by `r`, i.e.
    `s'[r,c] = s[r, (c + r) mod 4]`. -/
def shiftRows (s : St) : St :=
  ⟨⟨s.c0.b0, s.c1.b1, s.c2.b2, s.c3.b3⟩, ⟨s.c1.b0, s.c2.b1, s.c3.b2, s.c0.b3⟩,
   ⟨s.c2.b0, s.c3.b1, s.c0.b2, s.c1.b3⟩, ⟨s.c3.b0, s.c0.b1, s.c1.b2, s.c2.b3⟩⟩

/-- One column of `MixColumns` (§5.1.3, equation (5.7)): the matrix with rows
    `2 3 1 1`, `1 2 3 1`, `1 1 2 3`, `3 1 1 2`. -/
def mixColumn (w : Word) : Word :=
  ⟨gmul w.b0 2 ^^^ gmul w.b1 3 ^^^ w.b2 ^^^ w.b3,
   w.b0 ^^^ gmul w.b1 2 ^^^ gmul w.b2 3 ^^^ w.b3,
   w.b0 ^^^ w.b1 ^^^ gmul w.b2 2 ^^^ gmul w.b3 3,
   gmul w.b0 3 ^^^ w.b1 ^^^ w.b2 ^^^ gmul w.b3 2⟩

/-- `MixColumns` (§5.1.3). -/
def mixColumns (s : St) : St := ⟨mixColumn s.c0, mixColumn s.c1, mixColumn s.c2, mixColumn s.c3⟩

/-- `AddRoundKey` (§5.1.4): XOR of the state with the round key, column by
    column. -/
def addRoundKey (s k : St) : St :=
  ⟨s.c0.xor k.c0, s.c1.xor k.c1, s.c2.xor k.c2, s.c3.xor k.c3⟩

/-- Round key `r` of an expanded key `w`: words `w[4r] … w[4r+3]` as a state
    (`round_key = w[round*Nb, (round+1)*Nb-1]`, Algorithm 1). -/
def roundKey (w : List Word) (r : Nat) : St :=
  ⟨w.getD (4 * r) .zero, w.getD (4 * r + 1) .zero, w.getD (4 * r + 2) .zero,
   w.getD (4 * r + 3) .zero⟩

/-! ## The inverse transformations (§5.3) -/

/-- `InvSubBytes` (§5.3.2). -/
def invSubBytes (s : St) : St :=
  ⟨invSubWord s.c0, invSubWord s.c1, invSubWord s.c2, invSubWord s.c3⟩

/-- `InvShiftRows` (§5.3.1): row `r` moves right by `r`, i.e.
    `s'[r,c] = s[r, (c - r) mod 4]`. -/
def invShiftRows (s : St) : St :=
  ⟨⟨s.c0.b0, s.c3.b1, s.c2.b2, s.c1.b3⟩, ⟨s.c1.b0, s.c0.b1, s.c3.b2, s.c2.b3⟩,
   ⟨s.c2.b0, s.c1.b1, s.c0.b2, s.c3.b3⟩, ⟨s.c3.b0, s.c2.b1, s.c1.b2, s.c0.b3⟩⟩

/-- One column of `InvMixColumns` (§5.3.3, equation (5.14)): the matrix with
    rows `14 11 13 9`, `9 14 11 13`, `13 9 14 11`, `11 13 9 14`. -/
def invMixColumn (w : Word) : Word :=
  ⟨gmul w.b0 14 ^^^ gmul w.b1 11 ^^^ gmul w.b2 13 ^^^ gmul w.b3 9,
   gmul w.b0 9 ^^^ gmul w.b1 14 ^^^ gmul w.b2 11 ^^^ gmul w.b3 13,
   gmul w.b0 13 ^^^ gmul w.b1 9 ^^^ gmul w.b2 14 ^^^ gmul w.b3 11,
   gmul w.b0 11 ^^^ gmul w.b1 13 ^^^ gmul w.b2 9 ^^^ gmul w.b3 14⟩

/-- `InvMixColumns` (§5.3.3). -/
def invMixColumns (s : St) : St :=
  ⟨invMixColumn s.c0, invMixColumn s.c1, invMixColumn s.c2, invMixColumn s.c3⟩

/-! ## Key expansion (§5.2, Algorithm 2) -/

/-- The `i`-th word of the key: `word(key[4i], key[4i+1], key[4i+2],
    key[4i+3])`. -/
def keyWord (key : List UInt8) (i : Nat) : Word :=
  ⟨key.getD (4 * i) 0, key.getD (4 * i + 1) 0, key.getD (4 * i + 2) 0,
   key.getD (4 * i + 3) 0⟩

/-- The loop body of Algorithm 2 at `i = w.length`: `temp := w[i-1]`;
    `SubWord(RotWord(temp)) ⊕ Rcon[i/Nk]` if `i mod Nk = 0`;
    `SubWord(temp)` if `Nk > 6` and `i mod Nk = 4`; then append
    `w[i-Nk] ⊕ temp`. -/
def keyStep (Nk : Nat) (w : List Word) : List Word :=
  let i := w.length
  let temp := w.getD (i - 1) .zero
  let temp :=
    if i % Nk = 0 then (subWord (rotWord temp)).xor (rcon (i / Nk))
    else if Nk > 6 ∧ i % Nk = 4 then subWord temp
    else temp
  w ++ [(w.getD (i - Nk) .zero).xor temp]

/-- `KeyExpansion` (Algorithm 2): the first `Nk` words are the key, then
    `4 (Nr + 1) - Nk` steps. -/
def keyExpansion (Nk Nr : Nat) (key : List UInt8) : List Word :=
  Nat.repeat (keyStep Nk) (4 * (Nr + 1) - Nk) ((List.range Nk).map (keyWord key))

/-! ## `Cipher` and `InvCipher` (§5.1, §5.3) -/

/-- `Cipher` (Algorithm 1): initial `AddRoundKey`, `Nr - 1` full rounds, and a
    final round without `MixColumns`. -/
def cipher (Nr : Nat) (w : List Word) (inp : List UInt8) : List UInt8 :=
  let s := addRoundKey (St.ofBytes inp) (roundKey w 0)
  let s := (List.range (Nr - 1)).foldl
    (fun s r => addRoundKey (mixColumns (shiftRows (subBytes s))) (roundKey w (r + 1))) s
  (addRoundKey (shiftRows (subBytes s)) (roundKey w Nr)).toBytes

/-- `InvCipher` (Algorithm 3). -/
def invCipher (Nr : Nat) (w : List Word) (inp : List UInt8) : List UInt8 :=
  let s := addRoundKey (St.ofBytes inp) (roundKey w Nr)
  let s := (List.range (Nr - 1)).foldl
    (fun s j => invMixColumns (addRoundKey (invSubBytes (invShiftRows s)) (roundKey w (Nr - 1 - j)))) s
  (addRoundKey (invSubBytes (invShiftRows s)) (roundKey w 0)).toBytes

/-- `KeyExpansionEIC` (Algorithm 5): `InvMixColumns` on every word of the
    round keys `1 … Nr - 1`. -/
def dwOf (Nr : Nat) (w : List Word) : List Word :=
  w.mapIdx fun i x => if 4 ≤ i ∧ i < 4 * Nr then invMixColumn x else x

/-- The expanded key of the Equivalent Inverse Cipher (Algorithm 5). -/
def keyExpansionEIC (Nk Nr : Nat) (key : List UInt8) : List Word :=
  dwOf Nr (keyExpansion Nk Nr key)

/-- `EqInvCipher` (Algorithm 4). -/
def eqInvCipher (Nr : Nat) (dw : List Word) (inp : List UInt8) : List UInt8 :=
  let s := addRoundKey (St.ofBytes inp) (roundKey dw Nr)
  let s := (List.range (Nr - 1)).foldl
    (fun s j => addRoundKey (invMixColumns (invShiftRows (invSubBytes s))) (roundKey dw (Nr - 1 - j))) s
  (addRoundKey (invShiftRows (invSubBytes s)) (roundKey dw 0)).toBytes

/-! ## The three block sizes (Table 3) -/

/-- `Nk`, the key length in words. -/
def nkOf (key : List UInt8) : Nat := key.length / 4

/-- `Nr`, the number of rounds: `Nk + 6` (Table 3). -/
def nrOf (key : List UInt8) : Nat := nkOf key + 6

/-- Encryption of one block. -/
def encrypt (key inp : List UInt8) : List UInt8 :=
  cipher (nrOf key) (keyExpansion (nkOf key) (nrOf key) key) inp

/-- Decryption of one block by `InvCipher`. -/
def decrypt (key inp : List UInt8) : List UInt8 :=
  invCipher (nrOf key) (keyExpansion (nkOf key) (nrOf key) key) inp

/-- Decryption of one block by the Equivalent Inverse Cipher. -/
def decryptEIC (key inp : List UInt8) : List UInt8 :=
  eqInvCipher (nrOf key) (keyExpansionEIC (nkOf key) (nrOf key) key) inp

/-! ## Checks against the standard -/

/-- Hex digits to bytes, for the guards below. -/
private def hexBytesAux : List Char → List UInt8
  | a :: b :: r =>
      let v (c : Char) : Nat := if c.toNat ≥ 97 then c.toNat - 87 else c.toNat - 48
      (16 * v a + v b).toUInt8 :: hexBytesAux r
  | _ => []

private def hexBytes (s : String) : List UInt8 := hexBytesAux s.toList

private def words (ws : List Word) : List UInt8 := ws.flatMap Word.bytes

/-- Table 4 [Figure 7]: the S-box, row `x`, column `y` at index `16 x + y`. -/
private def sboxTable : List UInt8 := hexBytes <| String.join [
  "637c777bf26b6fc53001672bfed7ab76", "ca82c97dfa5947f0add4a2af9ca472c0",
  "b7fd9326363ff7cc34a5e5f171d83115", "04c723c31896059a071280e2eb27b275",
  "09832c1a1b6e5aa0523bd6b329e32f84", "53d100ed20fcb15b6acbbe394a4c58cf",
  "d0efaafb434d338545f9027f503c9fa8", "51a3408f929d38f5bcb6da2110fff3d2",
  "cd0c13ec5f974417c4a77e3d645d1973", "60814fdc222a908846eeb814de5e0bdb",
  "e0323a0a4906245cc2d3ac629195e479", "e7c8376d8dd54ea96c56f4ea657aae08",
  "ba78252e1ca6b4c6e8dd741f4bbd8b8a", "703eb5664803f60e613557b986c11d9e",
  "e1f8981169d98e949b1e87e9ce5528df", "8ca1890dbfe6426841992d0fb054bb16"]

/-- Table 6 [Figure 14]: the inverse S-box. -/
private def invSboxTable : List UInt8 := hexBytes <| String.join [
  "52096ad53036a538bf40a39e81f3d7fb", "7ce339829b2fff87348e4344c4dee9cb",
  "547b9432a6c2233dee4c950b42fac34e", "082ea16628d924b2765ba2496d8bd125",
  "72f8f66486689816d4a45ccc5d65b692", "6c704850fdedb9da5e154657a78d9d84",
  "90d8ab008cbcd30af7e45805b8b34506", "d02c1e8fca3f0f02c1afbd0301138a6b",
  "3a9111414f67dcea97f2cfcef0b4e673", "96ac7422e7ad3585e2f937e81c75df6e",
  "47f11a711d29c5896fb7620eaa18be1b", "fc563e4bc6d279209adbc0fe78cd5af4",
  "1fdda8338807c731b11210592780ec5f", "60517fa919b54a0d2de57a9f93c99cef",
  "a0e03b4dae2af5b0c8ebbb3c83539961", "172b047eba77d626e169146355210c7d"]

#guard (List.range 256).map (fun i => sbox i.toUInt8) == sboxTable
#guard (List.range 256).map (fun i => invSbox i.toUInt8) == invSboxTable
#guard sboxTable.length == 256 && invSboxTable.length == 256
#guard (List.range 256).all fun i => ginv i.toUInt8 == gpow i.toUInt8 254

-- §4.2's examples: {57} • {13} = {fe}, and the xtime chain {57}, {ae}, {47}, {8e}, {07}.
#guard gmul 0x57 0x13 == 0xfe
#guard xtime 0x57 == 0xae
#guard (List.range 5).map (fun i => Nat.repeat xtime i (0x57 : UInt8)) ==
  [0x57, 0xae, 0x47, 0x8e, 0x07]

-- Table 5: Rcon[1..10].
#guard (List.range 10).map (fun j => (rcon (j + 1)).b0) ==
  [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36]
#guard (List.range 10).all fun j =>
  (rcon (j + 1)).b1 == 0 && (rcon (j + 1)).b2 == 0 && (rcon (j + 1)).b3 == 0

-- Appendix A.1: Nk = 4, Nr = 10.
#guard words (keyExpansion 4 10 (hexBytes "2b7e151628aed2a6abf7158809cf4f3c")) == hexBytes (String.join [
  "2b7e1516", "28aed2a6", "abf71588", "09cf4f3c", "a0fafe17", "88542cb1", "23a33939", "2a6c7605",
  "f2c295f2", "7a96b943", "5935807a", "7359f67f", "3d80477d", "4716fe3e", "1e237e44", "6d7a883b",
  "ef44a541", "a8525b7f", "b671253b", "db0bad00", "d4d1c6f8", "7c839d87", "caf2b8bc", "11f915bc",
  "6d88a37a", "110b3efd", "dbf98641", "ca0093fd", "4e54f70e", "5f5fc9f3", "84a64fb2", "4ea6dc4f",
  "ead27321", "b58dbad2", "312bf560", "7f8d292f", "ac7766f3", "19fadc21", "28d12941", "575c006e",
  "d014f9a8", "c9ee2589", "e13f0cc8", "b6630ca6"])

-- Appendix A.2: Nk = 6, Nr = 12.
#guard words (keyExpansion 6 12 (hexBytes "8e73b0f7da0e6452c810f32b809079e562f8ead2522c6b7b")) == hexBytes (String.join [
  "8e73b0f7", "da0e6452", "c810f32b", "809079e5", "62f8ead2", "522c6b7b", "fe0c91f7", "2402f5a5",
  "ec12068e", "6c827f6b", "0e7a95b9", "5c56fec2", "4db7b4bd", "69b54118", "85a74796", "e92538fd",
  "e75fad44", "bb095386", "485af057", "21efb14f", "a448f6d9", "4d6dce24", "aa326360", "113b30e6",
  "a25e7ed5", "83b1cf9a", "27f93943", "6a94f767", "c0a69407", "d19da4e1", "ec1786eb", "6fa64971",
  "485f7032", "22cb8755", "e26d1352", "33f0b7b3", "40beeb28", "2f18a259", "6747d26b", "458c553e",
  "a7e1466c", "9411f1df", "821f750a", "ad07d753", "ca400538", "8fcc5006", "282d166a", "bc3ce7b5",
  "e98ba06f", "448c773c", "8ecc7204", "01002202"])

-- Appendix A.3: Nk = 8, Nr = 14.
#guard words (keyExpansion 8 14 (hexBytes "603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4")) == hexBytes (String.join [
  "603deb10", "15ca71be", "2b73aef0", "857d7781", "1f352c07", "3b6108d7", "2d9810a3", "0914dff4",
  "9ba35411", "8e6925af", "a51a8b5f", "2067fcde", "a8b09c1a", "93d194cd", "be49846e", "b75d5b9a",
  "d59aecb8", "5bf3c917", "fee94248", "de8ebe96", "b5a9328a", "2678a647", "98312229", "2f6c79b3",
  "812c81ad", "dadf48ba", "24360af2", "fab8b464", "98c5bfc9", "bebd198e", "268c3ba7", "09e04214",
  "68007bac", "b2df3316", "96e939e4", "6c518d80", "c814e204", "76a9fb8a", "5025c02d", "59c58239",
  "de136967", "6ccc5a71", "fa256395", "9674ee15", "5886ca5d", "2e2f31d7", "7e0af1fa", "27cf73c3",
  "749c47ab", "18501dda", "e2757e4f", "7401905a", "cafaaae3", "e4d59b34", "9adf6ace", "bd10190d",
  "fe4890d1", "e6188d0b", "046df344", "706c631e"])

-- Appendix B: the state at the start of each round for the input
-- 3243f6a8885a308d313198a2e0370734 under the key of A.1.
private def bKey : List UInt8 := hexBytes "2b7e151628aed2a6abf7158809cf4f3c"
private def bIn : List UInt8 := hexBytes "3243f6a8885a308d313198a2e0370734"
private def bW : List Word := keyExpansion 4 10 bKey
private def bStart (r : Nat) : List UInt8 :=
  ((List.range (r - 1)).foldl
    (fun s q => addRoundKey (mixColumns (shiftRows (subBytes s))) (roundKey bW (q + 1)))
    (addRoundKey (St.ofBytes bIn) (roundKey bW 0))).toBytes

#guard bStart 1 == hexBytes "193de3bea0f4e22b9ac68d2ae9f84808"
#guard bStart 2 == hexBytes "a49c7ff2689f352b6b5bea43026a5049"
#guard bStart 3 == hexBytes "aa8f5f0361dde3ef82d24ad26832469a"
#guard bStart 4 == hexBytes "486c4eee671d9d0d4de3b138d65f58e7"
#guard bStart 5 == hexBytes "e0927fe8c86363c0d9b1355085b8be01"
#guard bStart 6 == hexBytes "f1006f55c1924cef7cc88b325db5d50c"
#guard bStart 7 == hexBytes "260e2e173d41b77de86472a9fdd28b25"
#guard bStart 8 == hexBytes "5a4142b11949dc1fa3e019657a8c040c"
#guard bStart 9 == hexBytes "ea835cf00445332d655d98ad8596b0c5"
#guard bStart 10 == hexBytes "eb40f21e592e38848ba113e71bc342d2"
-- Round 1 after SubBytes, ShiftRows, MixColumns, and the round key.
#guard (subBytes (St.ofBytes (bStart 1))).toBytes == hexBytes "d42711aee0bf98f1b8b45de51e415230"
#guard (shiftRows (subBytes (St.ofBytes (bStart 1)))).toBytes == hexBytes "d4bf5d30e0b452aeb84111f11e2798e5"
#guard (mixColumns (shiftRows (subBytes (St.ofBytes (bStart 1))))).toBytes == hexBytes "046681e5e0cb199a48f8d37a2806264c"
#guard (roundKey bW 1).toBytes == hexBytes "a0fafe1788542cb123a339392a6c7605"
-- Round 10 after SubBytes and ShiftRows, the last round key, and the output.
#guard (subBytes (St.ofBytes (bStart 10))).toBytes == hexBytes "e9098972cb31075f3d327d94af2e2cb5"
#guard (shiftRows (subBytes (St.ofBytes (bStart 10)))).toBytes == hexBytes "e9317db5cb322c723d2e895faf090794"
#guard (roundKey bW 10).toBytes == hexBytes "d014f9a8c9ee2589e13f0cc8b6630ca6"
#guard cipher 10 bW bIn == hexBytes "3925841d02dc09fbdc118597196a0b32"
#guard encrypt bKey bIn == hexBytes "3925841d02dc09fbdc118597196a0b32"
#guard decrypt bKey (hexBytes "3925841d02dc09fbdc118597196a0b32") == bIn

-- Appendix C.1–C.3 of the 2001 text (upd1 moved them to NIST's
-- example-values page): plaintext 00112233445566778899aabbccddeeff, key 00 01 02 …
private def cPt : List UInt8 := hexBytes "00112233445566778899aabbccddeeff"
private def cK128 : List UInt8 := hexBytes "000102030405060708090a0b0c0d0e0f"
private def cK192 : List UInt8 := hexBytes "000102030405060708090a0b0c0d0e0f1011121314151617"
private def cK256 : List UInt8 :=
  hexBytes "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"

#guard encrypt cK128 cPt == hexBytes "69c4e0d86a7b0430d8cdb78070b4c55a"
#guard encrypt cK192 cPt == hexBytes "dda97ca4864cdfe06eaf70a0ec0d7191"
#guard encrypt cK256 cPt == hexBytes "8ea2b7ca516745bfeafc49904b496089"
#guard decrypt cK128 (hexBytes "69c4e0d86a7b0430d8cdb78070b4c55a") == cPt
#guard decrypt cK192 (hexBytes "dda97ca4864cdfe06eaf70a0ec0d7191") == cPt
#guard decrypt cK256 (hexBytes "8ea2b7ca516745bfeafc49904b496089") == cPt
#guard decryptEIC cK128 (hexBytes "69c4e0d86a7b0430d8cdb78070b4c55a") == cPt
#guard decryptEIC cK192 (hexBytes "dda97ca4864cdfe06eaf70a0ec0d7191") == cPt
#guard decryptEIC cK256 (hexBytes "8ea2b7ca516745bfeafc49904b496089") == cPt

-- The 2001 text's C.1, EQUIVALENT INVERSE CIPHER: its key schedule
-- `ik_sch`, round 0 first, is the round keys of `keyExpansionEIC`, last set
-- first.
#guard (List.range 11).map (fun j => ((roundKey (keyExpansionEIC 4 10 cK128) (10 - j)).toBytes)) ==
  [ "13111d7fe3944a17f307a78b4d2b30c5", "13aa29be9c8faff6f770f58000f7bf03",
    "1362a4638f2586486bff5a76f7874a83", "8d82fc749c47222be4dadc3e9c7810f5",
    "72e3098d11c5de5f789dfe1578a2cccb", "2ec410276326d7d26958204a003f32de",
    "a8a2f5044de2c7f50a7ef79869671294", "c7c6e391e54032f1479c306d6319e50c",
    "a0db02992286d160a2dc029c2485d561", "8c56dff0825dd3f9805ad3fc8659d7fd",
    "000102030405060708090a0b0c0d0e0f" ].map hexBytes

end Go.Spec.AES
