-- Tests/AESSchedule.lean: the key schedules of go1.24.7's known answers are
-- FIPS 197's, as GoFips140Lean/Gate/AesSchedule.lean states them.

import Tests.AESKAT
import GoFips140Lean.Gate.AesSchedule

namespace Go.Tests.AESSchedule

open Go.Phase2.AES Go.Tests.AESKAT Go.Gate.AesTables Go.Gate.AesWords Go.Gate.AesExpand

/-- The fifteen expanded-key vectors. -/
def schedVectors : List AesVector := vectors.filter (·.kind == .roundKeys)

private def dead60 : List UInt32 := List.replicate 60 0xdeadbeef

/-- Both sides of `expandEncRef_spec` and `expandDecRef_spec` against the
    vector's `enc` and `dec`: the FIPS 197 schedules (`KeyExpansion`, and the
    round keys of `KeyExpansionEIC` last set first), packed, are go1.24.7's
    words; the Go-shaped references give the same words and keep the rest of
    the array. -/
def schedOK (v : AesVector) : Bool :=
  let key := keyBytes v
  let nk := v.keyLen / 4
  let n := 4 * (nk + 7)
  let w := Spec.AES.keyExpansion nk (nk + 6) key
  let fipsEnc := w.map packW
  let fipsDec := (revKeys (nk + 6) (Spec.AES.dwOf (nk + 6) w)).map packW
  v.num == nk + 6 && w.length == n &&
  fipsEnc.map (·.toNat) == v.enc && fipsDec.map (·.toNat) == v.dec &&
  expandEncRef nk key dead60 == fipsEnc ++ dead60.drop n &&
  expandDecRef nk (fipsEnc ++ List.replicate (60 - n) 7) dead60 == fipsDec ++ dead60.drop n &&
  (revKeys (nk + 6) (Spec.AES.keyExpansionEIC nk (nk + 6) key)).map packW == fipsDec

#guard schedVectors.length = 15
#guard (schedVectors.map (·.keyLen)).all fun l => l == 16 || l == 24 || l == 32
#guard schedVectors.all schedOK

end Go.Tests.AESSchedule
