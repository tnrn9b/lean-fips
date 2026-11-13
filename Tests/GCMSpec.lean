-- Tests/GCMSpec.lean: the SP 800-38D reference against go1.24.7's known answers
-- and NIST's CAVP selection.
--
-- Every `spec`, `len`, `long`, `nonce`, `tag` and `inplace` vector of
-- Tests/GCMKAT.lean is `gcmEncrypt`'s output and `gcmDecrypt` returns its
-- plaintext; every `fail` vector is `gcmDecrypt = none`; `inc32`, `j0`,
-- `ghash` and `ctr` vectors are checked against the reference's `inc32`,
-- `j0`, `ghash` and `gctr`. The `newErr`, `field`, `xor` and `size` vectors
-- are about the Go API and are counted and skipped. Every CAVP `enc` row is
-- `gcmEncrypt`'s output and every `fail` row is `gcmDecrypt = none`. The
-- `spec` vectors are also compared field by field with the transcription of
-- the GCM specification's test cases in Spec/GCM.lean.

import Tests.GCMKAT
import Tests.GCMCavp128
import Tests.GCMCavp192
import Tests.GCMCavp256
import GoFips140Lean.Spec.GCM

namespace Go.Tests.GCMSpec

open Go.Spec.GCM
open Go.Tests.GCMKAT (GcmKind GcmVector vectors)

/-- Does the reference give what the known answer asserts? -/
def katOk (v : GcmVector) : Bool :=
  let key := hexBytes v.key
  let t := v.tagSize.toNat * 8
  match v.kind with
  | .spec | .len | .long | .nonce | .tag | .inplace =>
      gcmEncrypt key (hexBytes v.nonce) (hexBytes v.pt) (hexBytes v.aad) t ==
        (hexBytes v.ct, hexBytes v.tag) &&
      gcmDecrypt key (hexBytes v.nonce) (hexBytes v.ct) (hexBytes v.aad) (hexBytes v.tag) t ==
        some (hexBytes v.pt)
  | .fail =>
      let sealed := hexBytes v.sealed
      let n := sealed.length - v.tagSize.toNat
      gcmDecrypt key (hexBytes v.nonce) (sealed.take n) (hexBytes v.aad) (sealed.drop n) t == none
  | .inc32 => ofBlock (inc32 (toBlock (hexBytes v.counter))) == hexBytes v.out
  | .ctr =>
      let pt := hexBytes v.pt
      gctr (ciphOf key) (toBlock (hexBytes v.counter)) pt == hexBytes v.ct &&
      ofBlock (Nat.repeat inc32 ((pt.length + 15) / 16) (toBlock (hexBytes v.counter))) ==
        hexBytes v.out
  | .j0 =>
      ciphOf key (List.replicate 16 0) == hexBytes v.h &&
      ofBlock (j0 (toBlock (hexBytes v.h)) (hexBytes v.nonce)) == hexBytes v.out
  | .ghash =>
      ofBlock (ghash (toBlock (hexBytes v.h)) (v.inputs.flatMap fun s => zpad (hexBytes s))) ==
        hexBytes v.out
  | .newErr | .field | .xor | .size => true

/-- Is the vector one the reference answers (the others are counted)? -/
def compared (v : GcmVector) : Bool :=
  match v.kind with
  | .newErr | .field | .xor | .size => false
  | _ => true

#guard vectors.length = 178
#guard (vectors.filter compared).length = 178 - 7 - 7 - 8 - 2
#guard (vectors.filter fun v => v.kind == .fail).length = 22
#guard Go.Tests.GCMKAT.vectors00.all katOk
#guard Go.Tests.GCMKAT.vectors01.all katOk
#guard Go.Tests.GCMKAT.vectors02.all katOk
#guard Go.Tests.GCMKAT.vectors03.all katOk
#guard Go.Tests.GCMKAT.vectors04.all katOk
#guard Go.Tests.GCMKAT.vectors05.all katOk

/-- The `spec` vectors are the transcribed test cases of the GCM specification,
    field by field. -/
def specMatches (v : GcmVector) : Bool :=
  (specCases.filter fun c => v.label == s!"gcm-spec-tc{c.id}").any fun c =>
    c.key == v.key && c.iv == v.nonce && c.pt == v.pt && c.aad == v.aad &&
    c.ct == v.ct && c.tag == v.tag && v.tagSize == 16 && v.nonceSize == (c.iv.length / 2 : Nat)

#guard (vectors.filter fun v => v.kind == .spec).length = 5
#guard (vectors.filter fun v => v.kind == .spec).all specMatches

/-! ## NIST CAVP -/

/-- An `enc` row: sealing and opening; a `fail` row: opening fails. -/
def cavpOk (enc : Bool) (key iv pt aad ct tag : String) : Bool :=
  let t := tag.length / 2 * 8
  if enc then
    gcmEncrypt (hexBytes key) (hexBytes iv) (hexBytes pt) (hexBytes aad) t ==
      (hexBytes ct, hexBytes tag) &&
    gcmDecrypt (hexBytes key) (hexBytes iv) (hexBytes ct) (hexBytes aad) (hexBytes tag) t ==
      some (hexBytes pt)
  else
    gcmDecrypt (hexBytes key) (hexBytes iv) (hexBytes ct) (hexBytes aad) (hexBytes tag) t == none

open Go.Tests.GCMCavp128 in
def ok128 (v : CavpVector) : Bool := cavpOk (v.kind == .enc) v.key v.iv v.pt v.aad v.ct v.tag
open Go.Tests.GCMCavp192 in
def ok192 (v : CavpVector) : Bool := cavpOk (v.kind == .enc) v.key v.iv v.pt v.aad v.ct v.tag
open Go.Tests.GCMCavp256 in
def ok256 (v : CavpVector) : Bool := cavpOk (v.kind == .enc) v.key v.iv v.pt v.aad v.ct v.tag

#guard Go.Tests.GCMCavp128.vectors.length = 300
#guard Go.Tests.GCMCavp192.vectors.length = 300
#guard Go.Tests.GCMCavp256.vectors.length = 300

#guard Go.Tests.GCMCavp128.vectors00.all ok128
#guard Go.Tests.GCMCavp128.vectors01.all ok128
#guard Go.Tests.GCMCavp128.vectors02.all ok128
#guard Go.Tests.GCMCavp128.vectors03.all ok128
#guard Go.Tests.GCMCavp128.vectors04.all ok128
#guard Go.Tests.GCMCavp128.vectors05.all ok128
#guard Go.Tests.GCMCavp128.vectors06.all ok128
#guard Go.Tests.GCMCavp128.vectors07.all ok128
#guard Go.Tests.GCMCavp128.vectors08.all ok128
#guard Go.Tests.GCMCavp128.vectors09.all ok128

#guard Go.Tests.GCMCavp192.vectors00.all ok192
#guard Go.Tests.GCMCavp192.vectors01.all ok192
#guard Go.Tests.GCMCavp192.vectors02.all ok192
#guard Go.Tests.GCMCavp192.vectors03.all ok192
#guard Go.Tests.GCMCavp192.vectors04.all ok192
#guard Go.Tests.GCMCavp192.vectors05.all ok192
#guard Go.Tests.GCMCavp192.vectors06.all ok192
#guard Go.Tests.GCMCavp192.vectors07.all ok192
#guard Go.Tests.GCMCavp192.vectors08.all ok192
#guard Go.Tests.GCMCavp192.vectors09.all ok192

#guard Go.Tests.GCMCavp256.vectors00.all ok256
#guard Go.Tests.GCMCavp256.vectors01.all ok256
#guard Go.Tests.GCMCavp256.vectors02.all ok256
#guard Go.Tests.GCMCavp256.vectors03.all ok256
#guard Go.Tests.GCMCavp256.vectors04.all ok256
#guard Go.Tests.GCMCavp256.vectors05.all ok256
#guard Go.Tests.GCMCavp256.vectors06.all ok256
#guard Go.Tests.GCMCavp256.vectors07.all ok256
#guard Go.Tests.GCMCavp256.vectors08.all ok256
#guard Go.Tests.GCMCavp256.vectors09.all ok256

end Go.Tests.GCMSpec
