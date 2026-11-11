/-
  Tests/SHA512Spec.lean — the FIPS 180-4 reference against go1.24.7's known
  answers.

  Spec/SHA512.lean is written from the standard alone and checked there
  against the standard's own examples. Here it is checked a second way,
  against the 1476 vectors of Tests/SHA512KAT.lean (1428 and the 48 of
  `resetVectors`, whose `reset` empties the message), computed by
  crypto/internal/fips140/sha512 at go1.24.7. Nothing here runs the
  evaluator: `check` replays each vector's operations on the reference, the
  message being the bytes of every `write` so far, and each `sum` compares
  the reference digest of those bytes, as lower-case hex, with the vector's
  next sum. A `Sum` does not change the digest, so a `write` after a `sum`
  continues the same message and a `reset` starts a new one. Each `#guard` checks one 64-vector block of
  the table, every vector in it.
-/
import Tests.SHA512KAT
import GoFips140Lean.Spec.SHA512

namespace Go.Tests.SHA512Spec

open Go.Tests.SHA512KAT (KatVector Op Variant pattern vectors vectors00 vectors01
  vectors02 vectors03 vectors04 vectors05 vectors06 vectors07 vectors08 vectors09
  vectors10 vectors11 vectors12 vectors13 vectors14 vectors15 vectors16 vectors17
  vectors18 vectors19 vectors20 vectors21 vectors22 resetVectors)

/-- The reference algorithm of each generator variant. -/
def alg : Variant → Go.Spec.SHA512.Alg
  | .sha384 => .sha384
  | .sha512 => .sha512
  | .sha512_224 => .sha512_224
  | .sha512_256 => .sha512_256

/-- The lower-case hex of one byte, two digits. -/
def hexByte (b : UInt8) : String :=
  let d (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'
  String.ofList [d (b.toNat / 16), d (b.toNat % 16)]

/-- The lower-case hex of some bytes. -/
def hex (bs : List UInt8) : String := String.join (bs.map hexByte)

/-- The bytes an op adds to the message (none for `sum`). -/
def opBytes : Op → List UInt8
  | .write lo hi => (pattern.drop lo).take (hi - lo)
  | .writeAbc => "abc".toUTF8.toList
  | .sum => []
  | .reset => []

/-- Replay `ops` on the message `msg`, returning the hex of the reference
    digest at every `sum`, in order. -/
def replay (a : Go.Spec.SHA512.Alg) : List UInt8 → List Op → List String
  | _, [] => []
  | msg, .sum :: ops => hex (Go.Spec.SHA512.hash a msg) :: replay a msg ops
  | _, .reset :: ops => replay a [] ops
  | msg, op :: ops => replay a (msg ++ opBytes op) ops

/-- Does the reference give every sum of the vector? -/
def check (v : KatVector) : Bool :=
  replay (alg v.variant) [] v.ops == v.sums

/-- The positions in `vs` of the vectors that fail `check`. -/
def failures (vs : List KatVector) : List Nat :=
  ((List.range vs.length).zip vs).filterMap fun (i, v) => if check v then none else some i

#guard hexByte 0x0f = "0f" && hexByte 0xa0 = "a0"
#guard vectors.length = 1428

-- Every vector, block by block.
#guard failures vectors00 = []
#guard failures vectors01 = []
#guard failures vectors02 = []
#guard failures vectors03 = []
#guard failures vectors04 = []
#guard failures vectors05 = []
#guard failures vectors06 = []
#guard failures vectors07 = []
#guard failures vectors08 = []
#guard failures vectors09 = []
#guard failures vectors10 = []
#guard failures vectors11 = []
#guard failures vectors12 = []
#guard failures vectors13 = []
#guard failures vectors14 = []
#guard failures vectors15 = []
#guard failures vectors16 = []
#guard failures vectors17 = []
#guard failures vectors18 = []
#guard failures vectors19 = []
#guard failures vectors20 = []
#guard failures vectors21 = []
#guard failures vectors22 = []
#guard failures resetVectors = []

end Go.Tests.SHA512Spec
