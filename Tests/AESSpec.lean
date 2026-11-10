-- Tests/AESSpec.lean: the FIPS 197 reference against go1.24.7's known answers.
--
-- Every `block`, `internal` and `roundKeys` vector of Tests/AESKAT.lean is
-- checked against the reference of Spec/AES.lean; the key-length and
-- block-size vectors are about the Go API and are counted and skipped.

import Tests.AESKAT
import GoFips140Lean.Spec.AES

namespace Go.Tests.AESSpec

open Go.Spec.AES
open Go.Tests.AESKAT (AesKind AesVector keyBytes vectors vectors00 vectors01 vectors02 vectors03
  vectors04 vectors05 vectors06 vectors07 vectors08 vectors09 vectors10 vectors11 vectors12
  vectors13 vectors14 vectors15 vectors16 vectors17)
open Go.Phase2.AES (unhex)

/-- A word as a big-endian 32-bit number. -/
def pack (w : Word) : Nat :=
  w.b0.toNat * 2 ^ 24 + w.b1.toNat * 2 ^ 16 + w.b2.toNat * 2 ^ 8 + w.b3.toNat

/-- Is the vector one the reference can answer? -/
def compared (v : AesVector) : Bool :=
  match v.kind with
  | .block | .internal | .roundKeys => true
  | _ => false

/-- Does the reference give what the vector asserts? A `block` vector:
    encryption, decryption and the Equivalent Inverse Cipher; an `internal`
    vector: encryption; a `roundKeys` vector: `enc` is `KeyExpansion` packed
    and `dec` is the round-key sets of `KeyExpansionEIC` in reverse order. -/
def specCheck (v : AesVector) : Bool :=
  let key := keyBytes v
  key.length == v.keyLen &&
  match v.kind with
  | .block =>
      encrypt key (unhex v.pt) == unhex v.ct &&
      decrypt key (unhex v.ct) == unhex v.pt &&
      decryptEIC key (unhex v.ct) == unhex v.pt
  | .internal => encrypt key (unhex v.pt) == unhex v.ct
  | .roundKeys =>
      let nr := nrOf key
      let n := 4 * (nr + 1)
      let dw := keyExpansionEIC (nkOf key) nr key
      v.num == nr &&
      (keyExpansion (nkOf key) nr key).map pack == v.enc &&
      v.dec.length == n &&
      (List.range (nr + 1)).all fun j =>
        ((dw.drop (4 * (nr - j))).take 4).map pack == (v.dec.drop (4 * j)).take 4
  | _ => true

/-- The positions in `vs` of the vectors that fail `specCheck`. -/
def specFailures (vs : List AesVector) : List Nat :=
  ((List.range vs.length).zip vs).filterMap fun (i, v) => if specCheck v then none else some i

#guard specFailures vectors00 = []
#guard specFailures vectors01 = []
#guard specFailures vectors02 = []
#guard specFailures vectors03 = []
#guard specFailures vectors04 = []
#guard specFailures vectors05 = []
#guard specFailures vectors06 = []
#guard specFailures vectors07 = []
#guard specFailures vectors08 = []
#guard specFailures vectors09 = []
#guard specFailures vectors10 = []
#guard specFailures vectors11 = []
#guard specFailures vectors12 = []
#guard specFailures vectors13 = []
#guard specFailures vectors14 = []
#guard specFailures vectors15 = []
#guard specFailures vectors16 = []
#guard specFailures vectors17 = []

-- 1078 of the 1089 vectors are compared: 1059 block, 4 internal, 15 roundKeys.
#guard (vectors.filter compared).length = 1078
#guard (vectors.filter (fun v => !compared v)).length = 11
#guard (vectors.filter (·.kind == .block)).length = 1059
#guard (vectors.filter (·.kind == .internal)).length = 4
#guard (vectors.filter (·.kind == .roundKeys)).length = 15

end Go.Tests.AESSpec
