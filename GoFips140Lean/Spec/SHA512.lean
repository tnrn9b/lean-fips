/-
  Spec/SHA512.lean — SHA-384, SHA-512, SHA-512/224 and SHA-512/256 as FIPS
  180-4 (August 2015) defines them.

  Everything here is transcribed from the standard, section by section, and
  from nothing else: the operations ROTR and SHR (§3.2), the six logical
  functions (§4.1.3), the eighty constants K (§4.2.3), padding (§5.1.2),
  parsing (§5.2.2), the four initial hash values (§5.3.4–5.3.6), the hash
  computation (§6.4.2) and the truncations (§6.5–6.7). Words are `UInt64`, so
  `+` is addition modulo 2^64 as §6.4.2 requires. Messages are byte strings
  (`List UInt8`): a message of `n` bytes is a message of `8 * n` bits, the
  first byte's most significant bit first (§3.1).

  The `#guard`s at the end check the definitions against the standard's own
  worked examples (the NIST example documents for the four algorithms: the
  one-block message "abc" and the 896-bit two-block message), against the
  padding rule at every length up to 300 bytes, and against the SHA-512/t IV
  generation function of §5.3.6, which derives the SHA-512/224 and
  SHA-512/256 initial values from the SHA-512 hash itself.
-/

namespace Go.Spec.SHA512

/-! ## Operations and functions (§3.2, §4.1.3) -/

/-- The eight working variables a, b, c, d, e, f, g, h of §6.4.2; also the
    eight words H₀ … H₇ of a hash value (§5.3, §6.4.2 step 4). -/
structure Vars where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
  f : UInt64
  g : UInt64
  h : UInt64
  deriving DecidableEq, Repr

/-- ROTRⁿ(x), the rotate right (circular right shift) of §3.2 item 4:
    `(x >> n) ∨ (x << (64 - n))`, here `BitVec.rotateRight`. Faithful for
    `0 ≤ n < 64`, the range §3.2 defines (as for `SHR`); every use below has
    a constant count in that range. -/
def ROTR (n : Nat) (x : UInt64) : UInt64 := UInt64.ofBitVec (x.toBitVec.rotateRight n)

/-- SHRⁿ(x), the right shift of §3.2 item 3: `x >> n`, `0 ≤ n < 64`. -/
def SHR (n : Nat) (x : UInt64) : UInt64 := x >>> UInt64.ofNat n

/-- Ch(x, y, z) = (x ∧ y) ⊕ (¬x ∧ z), FIPS 180-4 (4.8). -/
def Ch (x y z : UInt64) : UInt64 := (x &&& y) ^^^ (~~~x &&& z)

/-- Maj(x, y, z) = (x ∧ y) ⊕ (x ∧ z) ⊕ (y ∧ z), FIPS 180-4 (4.9). -/
def Maj (x y z : UInt64) : UInt64 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- Σ₀{512}(x) = ROTR²⁸(x) ⊕ ROTR³⁴(x) ⊕ ROTR³⁹(x), FIPS 180-4 (4.10). -/
def bigSigma0 (x : UInt64) : UInt64 := ROTR 28 x ^^^ ROTR 34 x ^^^ ROTR 39 x

/-- Σ₁{512}(x) = ROTR¹⁴(x) ⊕ ROTR¹⁸(x) ⊕ ROTR⁴¹(x), FIPS 180-4 (4.11). -/
def bigSigma1 (x : UInt64) : UInt64 := ROTR 14 x ^^^ ROTR 18 x ^^^ ROTR 41 x

/-- σ₀{512}(x) = ROTR¹(x) ⊕ ROTR⁸(x) ⊕ SHR⁷(x), FIPS 180-4 (4.12). -/
def sigma0 (x : UInt64) : UInt64 := ROTR 1 x ^^^ ROTR 8 x ^^^ SHR 7 x

/-- σ₁{512}(x) = ROTR¹⁹(x) ⊕ ROTR⁶¹(x) ⊕ SHR⁶(x), FIPS 180-4 (4.13). -/
def sigma1 (x : UInt64) : UInt64 := ROTR 19 x ^^^ ROTR 61 x ^^^ SHR 6 x

/-! ## Constants (§4.2.3) -/

/-- K₀{512} … K₇₉{512}, the eighty constants of §4.2.3 (the first sixty-four
    bits of the fractional parts of the cube roots of the first eighty
    primes), in the standard's order, left to right. -/
def K : List UInt64 :=
  [0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
   0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
   0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
   0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
   0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
   0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
   0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
   0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
   0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
   0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
   0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
   0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
   0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
   0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
   0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
   0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
   0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
   0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
   0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
   0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

/-! ## Initial hash values (§5.3.4–5.3.6) -/

/-- H⁽⁰⁾ for SHA-384, §5.3.4. -/
def iv384 : Vars :=
  ⟨0xcbbb9d5dc1059ed8, 0x629a292a367cd507, 0x9159015a3070dd17, 0x152fecd8f70e5939,
   0x67332667ffc00b31, 0x8eb44a8768581511, 0xdb0c2e0d64f98fa7, 0x47b5481dbefa4fa4⟩

/-- H⁽⁰⁾ for SHA-512, §5.3.5. -/
def iv512 : Vars :=
  ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩

/-- H⁽⁰⁾ for SHA-512/224, §5.3.6.1. -/
def iv512_224 : Vars :=
  ⟨0x8c3d37c819544da2, 0x73e1996689dcd4d6, 0x1dfab7ae32ff9c82, 0x679dd514582f9fcf,
   0x0f6d2b697bd44da8, 0x77e36f7304c48942, 0x3f9d85a86a1d36c8, 0x1112e6ad91d692a1⟩

/-- H⁽⁰⁾ for SHA-512/256, §5.3.6.2. -/
def iv512_256 : Vars :=
  ⟨0x22312194fc2bf72c, 0x9f555fa3c84c64c2, 0x2393b86b6f53b151, 0x963877195940eabd,
   0x96283ee2a88effe3, 0xbe5e1e2553863992, 0x2b0199fc2c85b8aa, 0x0eb72ddc81c52ca2⟩

/-! ## Hash computation (§6.4.2) -/

/-- One iteration of §6.4.2 step 3, for round constant `k` = Kₜ{512} and
    schedule word `w` = Wₜ:
    T₁ = h + Σ₁(e) + Ch(e, f, g) + Kₜ + Wₜ, T₂ = Σ₀(a) + Maj(a, b, c),
    then h = g, g = f, f = e, e = d + T₁, d = c, c = b, b = a, a = T₁ + T₂. -/
def round (k w : UInt64) (v : Vars) : Vars :=
  let T1 := v.h + bigSigma1 v.e + Ch v.e v.f v.g + k + w
  let T2 := bigSigma0 v.a + Maj v.a v.b v.c
  { h := v.g, g := v.f, f := v.e, e := v.d + T1, d := v.c, c := v.b, b := v.a, a := T1 + T2 }

/-- §6.4.2 step 1 for one `t` with 16 ≤ t ≤ 79:
    Wₜ = σ₁(Wₜ₋₂) + Wₜ₋₇ + σ₀(Wₜ₋₁₅) + Wₜ₋₁₆, written into position `t`. -/
def scheduleStep (W : List UInt64) (t : Nat) : List UInt64 :=
  W.set t (sigma1 (W.getD (t-2) 0) + W.getD (t-7) 0 + sigma0 (W.getD (t-15) 0) + W.getD (t-16) 0)

/-- §6.4.2 step 1, the message schedule W₀ … W₇₉ of a block of sixteen words
    `M`: Wₜ = Mₜ for t ≤ 15, then `scheduleStep` for t = 16 … 79 in order. -/
def schedule (M : List UInt64) : List UInt64 :=
  (List.range 64).foldl (fun W i => scheduleStep W (16 + i)) (M ++ List.replicate 64 0)

/-- §6.4.2 steps 1–4 for one block: from the hash value `H` = H⁽ⁱ⁻¹⁾ and the
    block's sixteen words `M` = M⁽ⁱ⁾, prepare the schedule (step 1), set the
    working variables to `H` (step 2), run the eighty rounds t = 0 … 79
    (step 3), and add (step 4): H⁽ⁱ⁾ⱼ = (working variable j) + H⁽ⁱ⁻¹⁾ⱼ. -/
def compress (H : Vars) (M : List UInt64) : Vars :=
  let W := schedule M
  let v := (List.range 80).foldl (fun v t => round (K.getD t 0) (W.getD t 0) v) H
  ⟨v.a + H.a, v.b + H.b, v.c + H.c, v.d + H.d, v.e + H.e, v.f + H.f, v.g + H.g, v.h + H.h⟩

/-! ## Parsing (§5.2.2) -/

/-- The 64-bit word of bytes `j … j+7` of `bs`, the first byte most
    significant (§3.1, §5.2.2: "the first 64 bits of message block i are
    denoted M₀⁽ⁱ⁾"). -/
def be64 (bs : List UInt8) (j : Nat) : UInt64 :=
  ((bs.getD j 0).toUInt64 <<< 56) ||| ((bs.getD (j+1) 0).toUInt64 <<< 48) |||
  ((bs.getD (j+2) 0).toUInt64 <<< 40) ||| ((bs.getD (j+3) 0).toUInt64 <<< 32) |||
  ((bs.getD (j+4) 0).toUInt64 <<< 24) ||| ((bs.getD (j+5) 0).toUInt64 <<< 16) |||
  ((bs.getD (j+6) 0).toUInt64 <<< 8) ||| (bs.getD (j+7) 0).toUInt64

/-- §5.2.2: a 1024-bit block as sixteen 64-bit words M₀ … M₁₅. -/
def parseBlock (b : List UInt8) : List UInt64 :=
  (List.range 16).map fun j => be64 b (8 * j)

/-- §5.2.2: a byte string parsed into its 1024-bit (128-byte) blocks
    M⁽¹⁾ … M⁽ᴺ⁾, in order. A padded message is a whole number of blocks; on
    any other string the trailing bytes after the last whole block form no
    block. -/
def chunks (bs : List UInt8) : List (List UInt8) :=
  (List.range (bs.length / 128)).map fun i => (bs.drop (128 * i)).take 128

/-- §6.4.2's loop "for i = 1 to N" over the blocks of `bs`, from hash value
    `H`. -/
def absorb (H : Vars) (bs : List UInt8) : Vars :=
  (chunks bs).foldl (fun H b => compress H (parseBlock b)) H

/-! ## Padding (§5.1.2) -/

/-- §5.1.2 for a message of `m.length` bytes, ℓ = 8 · m.length bits: append
    the bit 1 and then k zero bits, k the least with ℓ + 1 + k ≡ 896 mod 1024,
    then ℓ as a 128-bit big-endian number. On bytes, the bit 1 and the seven
    zero bits after it are the byte `0x80`; the remaining k - 7 zero bits are
    `(111 - m.length) mod 128` zero bytes, which brings the length to 112 mod
    128 bytes; the 128-bit length is 16 bytes. -/
def pad (m : List UInt8) : List UInt8 :=
  let l : Nat := 8 * m.length
  let zeros : List UInt8 := List.replicate ((239 - m.length % 128) % 128) 0
  let lenBytes : List UInt8 := (List.range 16).map fun i => UInt8.ofNat (l >>> (8 * (15 - i)))
  m ++ [0x80] ++ zeros ++ lenBytes

/-- The final hash value H⁽ᴺ⁾ of message `m` from initial hash value `H0`:
    pad (§5.1.2), parse (§5.2.2), compute (§6.4.2). -/
def hashWords (H0 : Vars) (m : List UInt8) : Vars := absorb H0 (pad m)

/-- The 512 bits H₀ ‖ H₁ ‖ … ‖ H₇ of §6.4.2's final digest as 64 bytes, each
    word big-endian. -/
def varsBytes (v : Vars) : List UInt8 :=
  [v.a, v.b, v.c, v.d, v.e, v.f, v.g, v.h].flatMap fun w =>
    (List.range 8).map fun i => (w >>> UInt64.ofNat (56 - 8 * i)).toUInt8

/-! ## The four algorithms (§6.4–6.7) -/

/-- The four hash algorithms built on the SHA-512 computation. -/
inductive Alg | sha384 | sha512 | sha512_224 | sha512_256
  deriving DecidableEq, Repr

/-- The initial hash value of each algorithm (§6.4 with §5.3.5, §6.5 with
    §5.3.4, §6.6 with §5.3.6.1, §6.7 with §5.3.6.2). -/
def Alg.iv : Alg → Vars
  | .sha384 => iv384
  | .sha512 => iv512
  | .sha512_224 => iv512_224
  | .sha512_256 => iv512_256

/-- The digest length in bytes: 384, 512, 224 and 256 bits (§6.4–6.7). -/
def Alg.size : Alg → Nat
  | .sha384 => 48
  | .sha512 => 64
  | .sha512_224 => 28
  | .sha512_256 => 32

/-- The message digest of `m` under algorithm `a`: the final hash value from
    `a`'s initial value, truncated to its left-most `a.size` bytes (§6.4–6.7). -/
def hash (a : Alg) (m : List UInt8) : List UInt8 :=
  (varsBytes (hashWords a.iv m)).take a.size

/-- SHA-384 (§6.5). -/
def sha384 (m : List UInt8) : List UInt8 := hash .sha384 m
/-- SHA-512 (§6.4). -/
def sha512 (m : List UInt8) : List UInt8 := hash .sha512 m
/-- SHA-512/224 (§6.6). -/
def sha512_224 (m : List UInt8) : List UInt8 := hash .sha512_224 m
/-- SHA-512/256 (§6.7). -/
def sha512_256 (m : List UInt8) : List UInt8 := hash .sha512_256 m

/-! ## Checks against the standard -/

/-- The 896-bit two-block message of the standard's examples. -/
def twoBlockMsg : List UInt8 :=
  "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu".toUTF8.toList

#guard twoBlockMsg.length * 8 = 896
#guard K.length = 80

-- The padding of §5.1.2: whole blocks at every length up to 300 bytes, and
-- the boundary where the 0x80 byte and the length no longer fit one block.
#guard (List.range 301).all fun n => (pad (List.replicate n 0)).length % 128 == 0
#guard ((pad (List.replicate 111 0)).length, (pad (List.replicate 112 0)).length) == (128, 256)
-- §5.1.2's example: "abc" pads to one block ending in the bit length 24.
#guard pad "abc".toUTF8.toList ==
  [0x61, 0x62, 0x63, 0x80] ++ List.replicate 122 0 ++ [0x00, 0x18]

-- SHA-512, NIST example document SHA512.pdf: "abc", then the two-block message.
#guard sha512 "abc".toUTF8.toList =
  [0xdd, 0xaf, 0x35, 0xa1, 0x93, 0x61, 0x7a, 0xba, 0xcc, 0x41, 0x73, 0x49, 0xae, 0x20, 0x41, 0x31,
   0x12, 0xe6, 0xfa, 0x4e, 0x89, 0xa9, 0x7e, 0xa2, 0x0a, 0x9e, 0xee, 0xe6, 0x4b, 0x55, 0xd3, 0x9a,
   0x21, 0x92, 0x99, 0x2a, 0x27, 0x4f, 0xc1, 0xa8, 0x36, 0xba, 0x3c, 0x23, 0xa3, 0xfe, 0xeb, 0xbd,
   0x45, 0x4d, 0x44, 0x23, 0x64, 0x3c, 0xe8, 0x0e, 0x2a, 0x9a, 0xc9, 0x4f, 0xa5, 0x4c, 0xa4, 0x9f]
#guard sha512 twoBlockMsg =
  [0x8e, 0x95, 0x9b, 0x75, 0xda, 0xe3, 0x13, 0xda, 0x8c, 0xf4, 0xf7, 0x28, 0x14, 0xfc, 0x14, 0x3f,
   0x8f, 0x77, 0x79, 0xc6, 0xeb, 0x9f, 0x7f, 0xa1, 0x72, 0x99, 0xae, 0xad, 0xb6, 0x88, 0x90, 0x18,
   0x50, 0x1d, 0x28, 0x9e, 0x49, 0x00, 0xf7, 0xe4, 0x33, 0x1b, 0x99, 0xde, 0xc4, 0xb5, 0x43, 0x3a,
   0xc7, 0xd3, 0x29, 0xee, 0xb6, 0xdd, 0x26, 0x54, 0x5e, 0x96, 0xe5, 0x5b, 0x87, 0x4b, 0xe9, 0x09]

-- SHA-384, NIST example document SHA384.pdf.
#guard sha384 "abc".toUTF8.toList =
  [0xcb, 0x00, 0x75, 0x3f, 0x45, 0xa3, 0x5e, 0x8b, 0xb5, 0xa0, 0x3d, 0x69, 0x9a, 0xc6, 0x50, 0x07,
   0x27, 0x2c, 0x32, 0xab, 0x0e, 0xde, 0xd1, 0x63, 0x1a, 0x8b, 0x60, 0x5a, 0x43, 0xff, 0x5b, 0xed,
   0x80, 0x86, 0x07, 0x2b, 0xa1, 0xe7, 0xcc, 0x23, 0x58, 0xba, 0xec, 0xa1, 0x34, 0xc8, 0x25, 0xa7]
#guard sha384 twoBlockMsg =
  [0x09, 0x33, 0x0c, 0x33, 0xf7, 0x11, 0x47, 0xe8, 0x3d, 0x19, 0x2f, 0xc7, 0x82, 0xcd, 0x1b, 0x47,
   0x53, 0x11, 0x1b, 0x17, 0x3b, 0x3b, 0x05, 0xd2, 0x2f, 0xa0, 0x80, 0x86, 0xe3, 0xb0, 0xf7, 0x12,
   0xfc, 0xc7, 0xc7, 0x1a, 0x55, 0x7e, 0x2d, 0xb9, 0x66, 0xc3, 0xe9, 0xfa, 0x91, 0x74, 0x60, 0x39]

-- SHA-512/224, NIST example document SHA512_224.pdf.
#guard sha512_224 "abc".toUTF8.toList =
  [0x46, 0x34, 0x27, 0x0f, 0x70, 0x7b, 0x6a, 0x54, 0xda, 0xae, 0x75, 0x30, 0x46, 0x08, 0x42, 0xe2,
   0x0e, 0x37, 0xed, 0x26, 0x5c, 0xee, 0xe9, 0xa4, 0x3e, 0x89, 0x24, 0xaa]
#guard sha512_224 twoBlockMsg =
  [0x23, 0xfe, 0xc5, 0xbb, 0x94, 0xd6, 0x0b, 0x23, 0x30, 0x81, 0x92, 0x64, 0x0b, 0x0c, 0x45, 0x33,
   0x35, 0xd6, 0x64, 0x73, 0x4f, 0xe4, 0x0e, 0x72, 0x68, 0x67, 0x4a, 0xf9]

-- SHA-512/256, NIST example document SHA512_256.pdf.
#guard sha512_256 "abc".toUTF8.toList =
  [0x53, 0x04, 0x8e, 0x26, 0x81, 0x94, 0x1e, 0xf9, 0x9b, 0x2e, 0x29, 0xb7, 0x6b, 0x4c, 0x7d, 0xab,
   0xe4, 0xc2, 0xd0, 0xc6, 0x34, 0xfc, 0x6d, 0x46, 0xe0, 0xe2, 0xf1, 0x31, 0x07, 0xe7, 0xaf, 0x23]
#guard sha512_256 twoBlockMsg =
  [0x39, 0x28, 0xe1, 0x84, 0xfb, 0x86, 0x90, 0xf8, 0x40, 0xda, 0x39, 0x88, 0x12, 0x1d, 0x31, 0xbe,
   0x65, 0xcb, 0x9d, 0x3e, 0xf8, 0x3e, 0xe6, 0x14, 0x6f, 0xea, 0xc8, 0x61, 0xe1, 0x9b, 0x56, 0x3a]

-- §5.3.6's SHA-512/t IV generation function: SHA-512's initial value with
-- every word XORed with a5a5a5a5a5a5a5a5, then the SHA-512 hash computation
-- of the ASCII string "SHA-512/t" from it, gives §5.3.6.1's and §5.3.6.2's
-- initial values.
#guard
  let x : UInt64 := 0xa5a5a5a5a5a5a5a5
  let H : Vars := ⟨iv512.a ^^^ x, iv512.b ^^^ x, iv512.c ^^^ x, iv512.d ^^^ x,
                   iv512.e ^^^ x, iv512.f ^^^ x, iv512.g ^^^ x, iv512.h ^^^ x⟩
  hashWords H "SHA-512/224".toUTF8.toList == iv512_224 &&
  hashWords H "SHA-512/256".toUTF8.toList == iv512_256

end Go.Spec.SHA512
