/-
  Spec/GCM.lean — the Galois/Counter Mode as NIST SP 800-38D defines it.

  Everything here is transcribed from SP 800-38D and from nothing else:
  the bit strings and operations on them (§6.1: `len`, `MSB_t`, `0^s`),
  the incrementing function `inc_s` (§6.2), the multiplication of
  `GF(2^128)` (§6.3, Algorithm 1), `GHASH` (§6.4, Algorithm 2), `GCTR`
  (§6.5, Algorithm 3), the authenticated encryption `GCM-AE_K` (§7.1,
  Algorithm 4) and the authenticated decryption `GCM-AD_K` (§7.2,
  Algorithm 5), with the input restrictions of §5.2.1.1 and §5.2.1.2.

  The block cipher is a parameter (§5.1: GCM is defined over an approved
  block cipher `CIPH_K`); `gcmEncrypt` and `gcmDecrypt` instantiate it with
  AES, through `Spec.AES.cipher` of the expanded key.

  A block is `BitVec 128`, the first byte of the string its most
  significant byte: the standard's bit `i` (bit 0 the leftmost) is
  `getMsbD i`, so `V >> 1` of Algorithm 1 is `>>> 1` and `LSB_1(V)` is
  `getLsbD 0`.

  This file holds definitions and `#guard`s only. The guards check the
  definitions against the test cases of the GCM specification (McGrew and
  Viega, "The Galois/Counter Mode of Operation (GCM)", the revised
  submission to NIST, Appendix B): test cases 1 to 6 (AES-128), 10 and 12
  (AES-192), 13, 14, 16 and 18 (AES-256), each with its hash subkey `H`,
  `GHASH(H, A, C)`, ciphertext and tag, and `Y0` where the document gives
  it; with NIST's CAVP row `gcmEncryptExtIV128.rsp 8/128/128/128 #0` for a
  one-byte nonce.
-/

import GoFips140Lean.Spec.AES

namespace Go.Spec.GCM

/-! ## Bit strings (§6.1) -/

/-- A 128-bit block. -/
abbrev Block := BitVec 128

/-- The block of the first sixteen bytes of `b` (missing bytes are zero);
    byte 0 is the most significant, so the standard's bit 0 is `getMsbD 0`. -/
def toBlock (b : List UInt8) : Block :=
  (List.range 16).foldl (fun acc i => (acc <<< 8) ||| BitVec.ofNat 128 (b.getD i 0).toNat) 0

/-- The sixteen bytes of a block, the most significant first. -/
def ofBlock (x : Block) : List UInt8 :=
  (List.range 16).map fun i => (x >>> (8 * (15 - i))).toNat.toUInt8

/-- `[n]_64`: the 64-bit big-endian representation of `n`. -/
def be64 (n : Nat) : List UInt8 :=
  (List.range 8).map fun i => (n / 2 ^ (8 * (7 - i)) % 256).toUInt8

/-- `X ‖ 0^v`, the shortest extension of `X` to a multiple of sixteen bytes. -/
def zpad (X : List UInt8) : List UInt8 :=
  X ++ List.replicate ((16 - X.length % 16) % 16) 0

/-- The sixteen-byte blocks `X_1, …, X_m` of a string whose length is a
    multiple of 128 bits. -/
def blocksOf (X : List UInt8) : List Block :=
  (List.range (X.length / 16)).map fun i => toBlock ((X.drop (16 * i)).take 16)

/-! ## The incrementing function (§6.2) -/

/-- `inc_32`: the rightmost 32 bits as an integer plus one, modulo `2^32`;
    the leftmost 96 bits are unchanged. -/
def inc32 (x : Block) : Block :=
  BitVec.ofNat 128 ((x.toNat / 2 ^ 32) * 2 ^ 32 + (x.toNat % 2 ^ 32 + 1) % 2 ^ 32)

/-! ## Multiplication in `GF(2^128)` (§6.3, Algorithm 1) -/

/-- `R = 11100001 ‖ 0^120`. -/
def R : Block := BitVec.ofNat 128 (0xe1 <<< 120)

/-- Step 3 of Algorithm 1: `V_{i+1} = V_i >> 1` if `LSB_1(V_i) = 0`, and
    `(V_i >> 1) ⊕ R` otherwise. -/
def vstep (V : Block) : Block :=
  if V.getLsbD 0 then (V >>> 1) ^^^ R else V >>> 1

/-- `X • Y`: `Z_0 = 0`, `V_0 = Y`; for `i = 0 … 127`, `Z_{i+1} = Z_i ⊕ V_i`
    if `x_i = 1` and `Z_i` otherwise; the result is `Z_128`. -/
def mul (X Y : Block) : Block :=
  ((List.range 128).foldl
    (fun (zv : Block × Block) i => (if X.getMsbD i then zv.1 ^^^ zv.2 else zv.1, vstep zv.2))
    (0, Y)).1

/-! ## `GHASH` (§6.4, Algorithm 2) -/

/-- `GHASH_H(X)` for `X` of a multiple of 128 bits: `Y_0 = 0`,
    `Y_i = (Y_{i-1} ⊕ X_i) • H`. -/
def ghash (H : Block) (X : List UInt8) : Block :=
  (blocksOf X).foldl (fun Y Xi => mul (Y ^^^ Xi) H) 0

/-! ## `GCTR` (§6.5, Algorithm 3) -/

/-- `GCTR_K(ICB, X)`: `CB_1 = ICB`, `CB_i = inc_32(CB_{i-1})`,
    `Y_i = X_i ⊕ CIPH_K(CB_i)`, and the last block `Y_n^* = X_n^* ⊕
    MSB_{len(X_n^*)}(CIPH_K(CB_n))`. The empty string gives the empty
    string. -/
def gctr (ciph : List UInt8 → List UInt8) (ICB : Block) (X : List UInt8) : List UInt8 :=
  ((List.range ((X.length + 15) / 16)).foldl
    (fun (st : Block × List UInt8) i =>
      (inc32 st.1,
       st.2 ++ List.zipWith (· ^^^ ·) ((X.drop (16 * i)).take 16) (ciph (ofBlock st.1))))
    (ICB, [])).2

/-! ## `GCM-AE_K` and `GCM-AD_K` (§7.1, §7.2) -/

/-- Step 2 of Algorithms 4 and 5: `J_0 = IV ‖ 0^31 ‖ 1` if `len(IV) = 96`,
    and `GHASH_H(IV ‖ 0^(s+64) ‖ [len(IV)]_64)` otherwise, with `s` the least
    number of bits making `len(IV) + s` a multiple of 128. -/
def j0 (H : Block) (IV : List UInt8) : Block :=
  if 8 * IV.length = 96 then toBlock (IV ++ [0, 0, 0, 1])
  else ghash H (zpad IV ++ List.replicate 8 0 ++ be64 (8 * IV.length))

/-- `GHASH_H(A ‖ 0^v ‖ C ‖ 0^u ‖ [len(A)]_64 ‖ [len(C)]_64)`, Step 5 of
    Algorithm 4 and Step 5 of Algorithm 5. -/
def authBlock (H : Block) (A C : List UInt8) : Block :=
  ghash H (zpad A ++ zpad C ++ be64 (8 * A.length) ++ be64 (8 * C.length))

/-- `GCM-AE_K(IV, P, A)` with tag length `t` bits (a multiple of 8), as the
    pair `(C, T)`: `H = CIPH_K(0^128)`, `C = GCTR_K(inc_32(J_0), P)`,
    `S = GHASH_H(…)`, `T = MSB_t(GCTR_K(J_0, S))`. -/
def gcmAE (ciph : List UInt8 → List UInt8) (IV P A : List UInt8) (t : Nat) :
    List UInt8 × List UInt8 :=
  let H := toBlock (ciph (List.replicate 16 0))
  let J0 := j0 H IV
  let C := gctr ciph (inc32 J0) P
  let S := authBlock H A C
  (C, (gctr ciph J0 (ofBlock S)).take (t / 8))

/-- `GCM-AD_K(IV, C, A, T)`: `none` is FAIL (a tag of other than `t` bits, or
    a tag that is not `T`); otherwise the plaintext. -/
def gcmAD (ciph : List UInt8 → List UInt8) (IV C A T : List UInt8) (t : Nat) :
    Option (List UInt8) :=
  if 8 * T.length ≠ t then none
  else
    let H := toBlock (ciph (List.replicate 16 0))
    let J0 := j0 H IV
    let P := gctr ciph (inc32 J0) C
    let S := authBlock H A C
    if (gctr ciph J0 (ofBlock S)).take (t / 8) = T then some P else none

/-! ## AES-GCM -/

/-- `CIPH_K`: AES under `key`, the key schedule expanded once. -/
def ciphOf (key : List UInt8) : List UInt8 → List UInt8 :=
  Go.Spec.AES.cipher (Go.Spec.AES.nrOf key)
    (Go.Spec.AES.keyExpansion (Go.Spec.AES.nkOf key) (Go.Spec.AES.nrOf key) key)

/-- AES-GCM authenticated encryption, `t` the tag length in bits. -/
def gcmEncrypt (key IV P A : List UInt8) (t : Nat) : List UInt8 × List UInt8 :=
  gcmAE (ciphOf key) IV P A t

/-- AES-GCM authenticated decryption, `t` the tag length in bits. -/
def gcmDecrypt (key IV C A T : List UInt8) (t : Nat) : Option (List UInt8) :=
  gcmAD (ciphOf key) IV C A T t

/-- The inputs the core supports (§5.2.1.1, §5.2.1.2): a nonempty `IV`, a tag
    of 96, 104, 112, 120 or 128 bits, and every input shorter than `2^36`
    bytes. The bound on `P` is up to 31 bytes past SP 800-38D's limit
    `2^39 - 256` bits (`2^36 - 32` bytes), and past Go's panic on a message
    that long, which the harness does not model; the theorems still hold
    there because the counter wraps identically in Go and in the reference.
    The standard's bound of `2^64 - 1` bits on `A` and `IV` is not met by it
    either. -/
def Supported (IV P A : List UInt8) (t : Nat) : Prop :=
  1 ≤ IV.length ∧ (t = 96 ∨ t = 104 ∨ t = 112 ∨ t = 120 ∨ t = 128) ∧
  P.length < 2 ^ 36 ∧ A.length < 2 ^ 36 ∧ IV.length < 2 ^ 36

/-! ## Checks against the GCM specification -/

/-- Hex digits to bytes. -/
def hexBytes (s : String) : List UInt8 :=
  let v (c : Char) : Nat := if c.toNat ≥ 97 then c.toNat - 87 else c.toNat - 48
  let rec go : List Char → List UInt8
    | a :: b :: r => (16 * v a + v b).toUInt8 :: go r
    | _ => []
  go s.toList

/-- One test case of the GCM specification's Appendix B: `key`, `iv`, `pt`,
    `aad`, then `H`, `Y0` (empty when the document's value is not used),
    `GHASH(H, A, C)`, the ciphertext and the tag. -/
structure SpecCase where
  id : Nat
  key : String
  iv : String
  pt : String
  aad : String
  h : String
  y0 : String
  g : String
  ct : String
  tag : String

private def flipLast (l : List UInt8) : List UInt8 :=
  match l.getLast? with
  | some b => l.dropLast ++ [b ^^^ 1]
  | none => l

/-- What a test case asserts, one entry each: `H`; `J_0`; `GHASH(H, A, C)`;
    `GCM-AE` gives `(C, T)`; `GCM-AD` of it gives `P`; a flipped tag fails; a
    flipped ciphertext (if any) fails; a 96-bit tag is the prefix of `T` and
    opens. -/
def SpecCase.checks (c : SpecCase) : List Bool :=
  let key := hexBytes c.key
  let iv := hexBytes c.iv
  let pt := hexBytes c.pt
  let aad := hexBytes c.aad
  let ct := hexBytes c.ct
  let tag := hexBytes c.tag
  let ciph := ciphOf key
  let H := toBlock (ciph (List.replicate 16 0))
  [ ofBlock H == hexBytes c.h,
    c.y0 == "" || ofBlock (j0 H iv) == hexBytes c.y0,
    c.g == "" || ofBlock (authBlock H aad ct) == hexBytes c.g,
    gcmEncrypt key iv pt aad 128 == (ct, tag),
    gcmDecrypt key iv ct aad tag 128 == some pt,
    gcmDecrypt key iv ct aad (flipLast tag) 128 == none,
    ct.isEmpty || gcmDecrypt key iv (flipLast ct) aad tag 128 == none,
    (gcmEncrypt key iv pt aad 96).2 == tag.take 12 &&
      gcmDecrypt key iv ct aad (tag.take 12) 96 == some pt ]

private def p3 : String :=
  "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72" ++
  "1c3c0c95956809532fcf0e2449a6b525"

private def c3 : String :=
  "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e" ++
  "21d514b25466931c7d8f6a5aac84aa05"

private def k4 : String := "feffe9928665731c6d6a8f9467308308"
private def a4 : String := "feedfacedeadbeeffeedfacedeadbeefabaddad2"
private def iv60 : String :=
  "9313225df88406e555909c5aff5269aa6a7a9538534f7da1e4c303d2a318a728" ++
  "c3c0c95156809539fcf0e2429a6b525416aedbf5a0de6a57a637b39b"
private def p4 : String := p3 ++ "b16aedf5aa0de657ba637b39"
private def hb : String := "b83b533708bf535d0aa6e52980d53b78"
private def lenBlk : String := "00000000000000a000000000000001e0"

/-- The test cases transcribed from the GCM specification. -/
def specCases : List SpecCase := [
  { id := 1, key := "00000000000000000000000000000000", iv := "000000000000000000000000",
    pt := "", aad := "", h := "66e94bd4ef8a2c3b884cfa59ca342b2e",
    y0 := "00000000000000000000000000000001", g := "00000000000000000000000000000000",
    ct := "", tag := "58e2fccefa7e3061367f1d57a4e7455a" },
  { id := 2, key := "00000000000000000000000000000000", iv := "000000000000000000000000",
    pt := "00000000000000000000000000000000", aad := "", h := "66e94bd4ef8a2c3b884cfa59ca342b2e",
    y0 := "00000000000000000000000000000001", g := "f38cbb1ad69223dcc3457ae5b6b0f885",
    ct := "0388dace60b6a392f328c2b971b2fe78", tag := "ab6e47d42cec13bdf53a67b21257bddf" },
  { id := 3, key := k4, iv := "cafebabefacedbaddecaf888",
    pt := p3 ++ "b16aedf5aa0de657ba637b391aafd255", aad := "", h := "b83b533708bf535d0aa6e52980d53b78",
    y0 := "cafebabefacedbaddecaf88800000001", g := "7f1b32b81b820d02614f8895ac1d4eac",
    ct := c3 ++ "1ba30b396a0aac973d58e091473f5985", tag := "4d5c2af327cd64a62cf35abd2ba6fab4" },
  { id := 4, key := k4, iv := "cafebabefacedbaddecaf888", pt := p4, aad := a4, h := hb,
    y0 := "cafebabefacedbaddecaf88800000001", g := "698e57f70e6ecc7fd9463b7260a9ae5f",
    ct := c3 ++ "1ba30b396a0aac973d58e091", tag := "5bc94fbc3221a5db94fae95ae7121a47" },
  { id := 5, key := k4, iv := "cafebabefacedbad", pt := p4, aad := a4, h := hb,
    y0 := "c43a83c4c4badec4354ca984db252f7d", g := "df586bb4c249b92cb6922877e444d37b",
    ct := "61353b4c2806934a777ff51fa22a4755699b2a714fcdc6f83766e5f97b6c7423" ++
      "73806900e49f24b22b097544d4896b424989b5e1ebac0f07c23f4598",
    tag := "3612d2e79e3b0785561be14aaca2fccb" },
  { id := 6, key := k4, iv := iv60, pt := p4, aad := a4, h := hb,
    y0 := "3bab75780a31c059f83d2a44752f9864", g := "1c5afe9760d3932f3c9a878aac3dc3de",
    ct := "8ce24998625615b603a033aca13fb894be9112a5c3a211a8ba262a3cca7e2ca7" ++
      "01e4a9a4fba43c90ccdcb281d48c7c6fd62875d2aca417034c34aee5",
    tag := "619cc5aefffe0bfa462af43c1699d050" },
  { id := 10, key := k4 ++ "feffe9928665731c", iv := "cafebabefacedbaddecaf888", pt := p4, aad := a4,
    h := "466923ec9ae682214f2c082badb39249", y0 := "cafebabefacedbaddecaf88800000001",
    g := "ed2ce3062e4a8ec06db8b4c490e8a268",
    ct := "3980ca0b3c00e841eb06fac4872a2757859e1ceaa6efd984628593b40ca1e19c" ++
      "7d773d00c144c525ac619d18c84a3f4718e2448b2fe324d9ccda2710",
    tag := "2519498e80f1478f37ba55bd6d27618c" },
  { id := 12, key := k4 ++ "feffe9928665731c", iv := iv60, pt := p4, aad := a4,
    h := "466923ec9ae682214f2c082badb39249", y0 := "4505cdc367a054c5002820e96aebef27",
    g := "82567fb0b4cc371801eadec005968e94",
    ct := "d27e88681ce3243c4830165a8fdcf9ff1de9a1d8e6b447ef6ef7b79828666e45" ++
      "81e79012af34ddd9e2f037589b292db3e67c036745fa22e7e9b7373b",
    tag := "dcf566ff291c25bbb8568fc3d376a6d9" },
  { id := 13, key := "0000000000000000000000000000000000000000000000000000000000000000",
    iv := "000000000000000000000000", pt := "", aad := "",
    h := "dc95c078a2408989ad48a21492842087", y0 := "00000000000000000000000000000001",
    g := "00000000000000000000000000000000", ct := "",
    tag := "530f8afbc74536b9a963b4f1c4cb738b" },
  { id := 14, key := "0000000000000000000000000000000000000000000000000000000000000000",
    iv := "000000000000000000000000", pt := "00000000000000000000000000000000", aad := "",
    h := "dc95c078a2408989ad48a21492842087", y0 := "00000000000000000000000000000001",
    g := "83de425c5edc5d498f382c441041ca92", ct := "cea7403d4d606b6e074ec5d3baf39d18",
    tag := "d0d1c8a799996bf0265b98b5d48ab919" },
  { id := 16, key := k4 ++ k4, iv := "cafebabefacedbaddecaf888", pt := p4, aad := a4,
    h := "acbef20579b4b8ebce889bac8732dad7", y0 := "cafebabefacedbaddecaf88800000001",
    g := "8bd0c4d8aacd391e67cca447e8c38f65",
    ct := "522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa" ++
      "8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f662",
    tag := "76fc6ece0f4e1768cddf8853bb2d551b" },
  { id := 18, key := k4 ++ k4, iv := iv60, pt := p4, aad := a4,
    h := "acbef20579b4b8ebce889bac8732dad7", y0 := "",
    g := "d5ffcf6fc5ac4d69722187421a7f170b",
    ct := "5a8def2f0c9e53f1f75d7853659e2a20eeb2b22aafde6419a058ab4f6f746bf4" ++
      "0fc0c3b780f244452da3ebf1c5d82cdea2418997200ef82e44ae7e3f",
    tag := "a44a8266ee1c8eb0c8b5d4cf5ae9f19a" } ]

#guard specCases.length = 12
#guard (specCases.map SpecCase.checks).all (·.all id)

-- Case by case (the failing entry is the index in `checks`).
#guard (specCases.map fun c => c.checks.all id) = List.replicate 12 true

-- The block cipher alone: `H = CIPH_K(0^128)` of cases 1, 3, 10 and 13.
#guard ofBlock (toBlock (ciphOf (hexBytes "00000000000000000000000000000000") (List.replicate 16 0)))
  = hexBytes "66e94bd4ef8a2c3b884cfa59ca342b2e"

-- `inc_32` wraps only the rightmost 32 bits.
#guard ofBlock (inc32 (toBlock (hexBytes "a1b2c3d4e5f60718293a4b0bffffffff")))
  = hexBytes "a1b2c3d4e5f60718293a4b0b00000000"
#guard ofBlock (inc32 (toBlock (hexBytes "a1b2c3d4e5f60718293a4b0b00000001")))
  = hexBytes "a1b2c3d4e5f60718293a4b0b00000002"
#guard ofBlock (inc32 (toBlock (hexBytes "a1b2c3d4e5f60718293a4b0bfffffffe")))
  = hexBytes "a1b2c3d4e5f60718293a4b0bffffffff"
#guard ofBlock (inc32 (toBlock (hexBytes "ffffffffffffffffffffffffffffffff")))
  = hexBytes "ffffffffffffffffffffffff00000000"
#guard ofBlock (inc32 (toBlock (hexBytes "cafebabefacedbaddecaf88800000001")))
  = hexBytes "cafebabefacedbaddecaf88800000002"

-- Block conversions.
#guard ofBlock (toBlock (hexBytes "000102030405060708090a0b0c0d0e0f")) = hexBytes "000102030405060708090a0b0c0d0e0f"
#guard (toBlock (hexBytes "80000000000000000000000000000000")).getMsbD 0 = true
#guard (toBlock (hexBytes "00000000000000000000000000000001")).getLsbD 0 = true
#guard be64 160 = hexBytes "00000000000000a0"
#guard be64 480 = hexBytes "00000000000001e0"
#guard zpad (hexBytes "aabbcc") = hexBytes "aabbcc00000000000000000000000000"
#guard zpad (hexBytes "00112233445566778899aabbccddeeff") = hexBytes "00112233445566778899aabbccddeeff"
#guard zpad [] = []

-- Algorithm 1: the unit is `1000…0` (bit 0 set), `R` is `1110 0001 ‖ 0^120`,
-- the product is commutative, and zero is absorbing.
private def unit : Block := toBlock (0x80 :: List.replicate 15 0)
#guard R = toBlock (0xe1 :: List.replicate 15 0)
#guard vstep (toBlock (List.replicate 15 0 ++ [1])) = R
#guard vstep (toBlock (0x80 :: List.replicate 15 0)) = toBlock (0x40 :: List.replicate 15 0)
#guard mul (toBlock (hexBytes hb)) unit = toBlock (hexBytes hb)
#guard mul unit (toBlock (hexBytes hb)) = toBlock (hexBytes hb)
#guard mul (toBlock (hexBytes "5e2ec746917062882c85b0685353deb7")) unit
  = toBlock (hexBytes "5e2ec746917062882c85b0685353deb7")
#guard mul (toBlock (hexBytes "0123456789abcdeffedcba9876543210")) unit
  = toBlock (hexBytes "0123456789abcdeffedcba9876543210")
#guard mul 0 (toBlock (hexBytes hb)) = 0
#guard mul (toBlock (hexBytes hb)) 0 = 0
#guard mul (toBlock (hexBytes "0123456789abcdeffedcba9876543210")) (toBlock (hexBytes hb))
  = mul (toBlock (hexBytes hb)) (toBlock (hexBytes "0123456789abcdeffedcba9876543210"))
-- Case 2: `X_1 = C_1 • H`, and `GHASH = (X_1 ⊕ len) • H`.
#guard mul (toBlock (hexBytes "0388dace60b6a392f328c2b971b2fe78")) (toBlock (hexBytes "66e94bd4ef8a2c3b884cfa59ca342b2e"))
  = toBlock (hexBytes "5e2ec746917062882c85b0685353deb7")
#guard mul (toBlock (hexBytes "5e2ec746917062882c85b0685353de37"))
    (toBlock (hexBytes "66e94bd4ef8a2c3b884cfa59ca342b2e"))
  = toBlock (hexBytes "f38cbb1ad69223dcc3457ae5b6b0f885")

-- Algorithm 2: the empty string hashes to zero; the running values of cases
-- 3 and 4 (`X_1 … X_4` over the ciphertext, `X_2` over the additional data).
#guard ghash (toBlock (hexBytes hb)) [] = 0
#guard ofBlock (ghash (toBlock (hexBytes hb)) ((hexBytes c3).take 16)) = hexBytes "59ed3f2bb1a0aaa07c9f56c6a504647b"
#guard ofBlock (ghash (toBlock (hexBytes hb)) ((hexBytes c3).take 32)) = hexBytes "b714c9048389afd9f9bc5c1d4378e052"
#guard ofBlock (ghash (toBlock (hexBytes hb)) ((hexBytes c3).take 48)) = hexBytes "47400c6577b1ee8d8f40b2721e86ff10"
#guard ofBlock (ghash (toBlock (hexBytes hb)) (zpad (hexBytes a4))) = hexBytes "cd47221ccef0554ee4bb044c88150352"

-- `J_0`: 96-bit nonces (case 4), others (cases 5 and 6, and a one-byte nonce).
#guard ofBlock (j0 (toBlock (hexBytes hb)) (hexBytes "cafebabefacedbaddecaf888"))
  = hexBytes "cafebabefacedbaddecaf88800000001"
#guard ofBlock (j0 (toBlock (hexBytes hb)) (hexBytes "cafebabefacedbad"))
  = hexBytes "c43a83c4c4badec4354ca984db252f7d"
#guard ofBlock (j0 (toBlock (hexBytes hb)) (hexBytes iv60))
  = hexBytes "3bab75780a31c059f83d2a44752f9864"
-- Case 5's `N_1 = IV ‖ 0^64 • H` and the length block of Step 2.
#guard ofBlock (mul (toBlock (hexBytes "cafebabefacedbad0000000000000000")) (toBlock (hexBytes hb)))
  = hexBytes "6f288b846e5fed9a18376829c86a6a16"
#guard zpad (hexBytes "cafebabefacedbad") ++ List.replicate 8 0 ++ be64 64
  = hexBytes "cafebabefacedbad0000000000000000" ++ hexBytes "00000000000000000000000000000040"

-- The length block, `len(A)` first, in bits (case 4: 160 and 480).
#guard be64 (8 * (hexBytes a4).length) ++ be64 (8 * (hexBytes (c3 ++ "1ba30b396a0aac973d58e091")).length)
  = hexBytes lenBlk
#guard be64 (8 * 0) ++ be64 (8 * 16) = hexBytes "00000000000000000000000000000080"

-- Algorithm 3: counter blocks run from `ICB` by `inc_32`; the last block is partial.
#guard gctr (ciphOf (hexBytes k4)) (toBlock (hexBytes "cafebabefacedbaddecaf88800000002"))
    (hexBytes p4) = hexBytes (c3 ++ "1ba30b396a0aac973d58e091")
#guard gctr (ciphOf (hexBytes k4)) (toBlock (hexBytes "cafebabefacedbaddecaf88800000002")) [] = []
#guard (gctr (ciphOf (hexBytes k4)) (toBlock (hexBytes "cafebabefacedbaddecaf88800000002"))
    (hexBytes "d9313225f88406e5a55909c5aff5269a86")).length = 17
-- CTR wraps through `inc_32` only: a counter at `…ffffffff` continues at `…00000000`.
#guard gctr (ciphOf (hexBytes k4)) (toBlock (hexBytes "cafebabefacedbaddecaf888ffffffff"))
    (List.replicate 32 0)
  = ciphOf (hexBytes k4) (hexBytes "cafebabefacedbaddecaf888ffffffff") ++
    ciphOf (hexBytes k4) (hexBytes "cafebabefacedbaddecaf88800000000")

-- A one-byte nonce, CAVP `gcmEncryptExtIV128.rsp 8/128/128/128 #0`.
#guard gcmEncrypt (hexBytes "83f9d97d4ab759fddcc3ef54a0e2a8ec") (hexBytes "cf")
    (hexBytes "77e6329cf9424f71c808df9170bfd298") (hexBytes "6dd49eaeb4103dac8f97e3234946dd2d") 128
  = (hexBytes "50de86a7a92a8a5ea33db5696b96cd77", hexBytes "aa181e84bc8b4bf5a68927c409d422cb")
#guard gcmDecrypt (hexBytes "83f9d97d4ab759fddcc3ef54a0e2a8ec") (hexBytes "cf")
    (hexBytes "50de86a7a92a8a5ea33db5696b96cd77") (hexBytes "6dd49eaeb4103dac8f97e3234946dd2d")
    (hexBytes "aa181e84bc8b4bf5a68927c409d422cb") 128
  = some (hexBytes "77e6329cf9424f71c808df9170bfd298")
#guard gcmDecrypt (hexBytes "83f9d97d4ab759fddcc3ef54a0e2a8ec") (hexBytes "cf")
    (hexBytes "50de86a7a92a8a5ea33db5696b96cd77") (hexBytes "6dd49eaeb4103dac8f97e3234946dd2d")
    (hexBytes "aa181e84bc8b4bf5a68927c409d422ca") 128
  = none

-- A tag whose length is not `t` bits fails.
#guard gcmDecrypt (hexBytes k4) (hexBytes "cafebabefacedbaddecaf888") (hexBytes (c3 ++ "1ba30b396a0aac973d58e091"))
    (hexBytes a4) (hexBytes "5bc94fbc3221a5db94fae95ae7121a") 128 = none

end Go.Spec.GCM
