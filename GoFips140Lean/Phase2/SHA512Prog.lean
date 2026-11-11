/-
  Phase2/SHA512Prog.lean — the SHA-384/512 hashing path of
  crypto/internal/fips140/sha512 at go1.24.7, as one program, and a harness
  that runs it the way Go code holding a `*Digest` calls it.

  `sha512Prog` is the program table: the twelve functions of the hashing
  path, translated from the pinned source by tools/normalize-go.py into
  GoFips140Lean/Phase1/Sha512Src.lean (the constructors `New`, `New384`,
  `New512_224` and `New512_256`, and `Reset`, `Size` and `BlockSize`, whole;
  `Write`, `Sum`, `checkSum`, `block` and `blockGeneric`, link functions
  that call into other packages), under their unqualified names, keyed as
  `Go.Program` keys them (`Digest.Write`); then the three functions they
  call outside the package, under their qualified names: `bits.RotateLeft64`
  and `byteorder.BEPutUint64`, translated from the pinned math/bits and
  internal/byteorder source, and `fips140.RecordApproved`, DECLARED a no-op
  (GoFips140Lean/Phase2/Indicator.lean). Nothing here is translated or
  written from Go except these tables and the harness.

  The package variable `_K`, the 80 round constants, is a package table
  (`Go.Pkg.tables`): `sha512Globals` is its initialiser, read from the
  pinned source with the rest of the package's declarations, and the
  harness's starting state `startState` allocates it as `Go.runProgWith`
  does (`Go.allocGlobals`).

  The harness runs the program from that canonical state, threading the
  state from one call to the next, as Go code does that holds a digest:

  * `shaNew v` calls the constructor of the variant `v`, which returns a
    heap pointer to a fresh `Digest`;
  * `shaWrite d msg st` puts the message bytes in a heap cell of their own
    and calls `d.Write(msg)` on a slice of all of it;
  * `shaSum d st` calls `d.Sum(in)` with `in` an empty heap slice (the
    evaluator has no nil slice; `Sum(in)` appends onto `in`, so an empty
    `in` gives the bytes `Sum(nil)` gives) and reads back the bytes of the
    slice it returns;
  * `shaReset d st` calls `d.Reset()`;
  * `shaRun v ops` runs a fresh digest of `v` through a list of writes,
    sums and resets and returns every sum, in order.

  Each call runs with `shaFuel` units of call depth and the default loop
  fuel (2^32 per loop). Tests/SHA512KAT.lean checks `shaRun` against
  go1.24.7's known answers (tools/gen-sha512-kat.sh).
-/
import GoFips140Lean.Go.Program
import GoFips140Lean.Phase1.Sha512Src
import GoFips140Lean.Phase2.Indicator

namespace Go.Phase2.SHA512

open Go Go.Phase1.Sha512.Src

/-! ## The program -/

/-- The twelve functions of the hashing path, keyed as `Go.Program` keys
    them, unqualified (the package has no `link_name`, so its functions call
    one another by these names). -/
def sha512Fns : Program :=
  [ ("New", newFn)
  , ("New512_224", new512_224Fn)
  , ("New512_256", new512_256Fn)
  , ("New384", new384Fn)
  , ("Digest.Reset", digestResetFn)
  , ("Digest.Size", digestSizeFn)
  , ("Digest.BlockSize", digestBlockSizeFn)
  , ("Digest.Write", digestWriteFn)
  , ("Digest.Sum", digestSumFn)
  , ("Digest.checkSum", digestCheckSumFn)
  , ("blockGeneric", blockGenericFn)
  , ("block", blockFn) ]

/-- The package `bits`: `RotateLeft64`, translated from the pinned source. -/
def bitsPkg : GoPackage :=
  { name := "bits", funcs := [("RotateLeft64", Go.Phase1.Bits.bitsRotateLeft64Fn)] }

/-- The package `byteorder` with `BEPutUint64`, translated from the pinned
    source. -/
def bePkg : GoPackage :=
  { name := "byteorder", funcs := [("BEPutUint64", Go.Phase1.Byteorder.byteorderBEPutUint64Fn)] }

/-- The hashing path with the three functions it calls outside the package,
    under their qualified names. -/
def sha512Prog : Program :=
  sha512Fns ++ linkFuncs [bitsPkg, bePkg, Go.Phase2.Indicator.fips140Pkg]

/-- The package variables: `_K`, the round constants, a package table whose
    initialiser `allocGlobals` stores as the array. -/
def sha512Globals : List (String × GoExpr) := sha512LinkGlobals

-- The program has the twelve functions and the three called outside the
-- package, each once.
#guard sha512Prog.map Prod.fst ==
  [ "New", "New512_224", "New512_256", "New384", "Digest.Reset", "Digest.Size",
    "Digest.BlockSize", "Digest.Write", "Digest.Sum", "Digest.checkSum", "blockGeneric",
    "block", "bits.RotateLeft64", "byteorder.BEPutUint64", "fips140.RecordApproved" ]
-- One package variable, `_K`, of 80 constants.
#guard sha512Globals.map Prod.fst == ["_K"]
#guard (match sha512Globals with
  | [(_, .sliceLit .uint64 es)] => es.length == 80
  | _ => false)
-- The whole functions' package has none: the link section's holds `_K`.
#guard sha512Pkg.inits.isEmpty

/-! ## The harness -/

/-- The four variants, by their constructors. -/
inductive Variant where
  | sha384 | sha512 | sha512_224 | sha512_256
  deriving DecidableEq, Repr

/-- The constructor a variant's digest comes from. -/
def Variant.ctor : Variant → String
  | .sha384 => "New384"
  | .sha512 => "New"
  | .sha512_224 => "New512_224"
  | .sha512_256 => "New512_256"

/-- The call depth the hashing path needs, plus one spare level. The deepest
    chain is six calls long, counting the harness's: `Sum` → `checkSum` →
    `Write` → `block` → `blockGeneric` → `bits.RotateLeft64`. The checks
    at the end of this file measure it. -/
def shaFuel : Nat := 7

/-- A byte array, as a heap cell holds it. -/
def byteCell (b : List UInt8) : GoValue := .arr (b.map .u8)

/-- The canonical starting state: an empty frame, the package variables
    allocated in an empty heap (`allocGlobals`, as `runProgWith` does), and
    nothing else. `none` if they do not load. -/
def startState : Option State :=
  (allocGlobals { env := [], store := { arrays := fun _ => #[] }, heap := [] }
    sha512Globals).toOption

/-- The bytes a heap slice names in the state `st`. -/
def sliceBytes? (st : State) : GoValue → Option (List UInt8)
  | .hslice c path off len _ =>
      (readRange st c path off len).bind fun vs => vs.mapM fun
        | .u8 w => some w
        | _ => none
  | _ => none

/-- `New384()` (or the variant's constructor) from the canonical state: the
    pointer it returns and the state after it. -/
def shaNew (v : Variant) : Option (GoValue × State) := do
  let st ← startState
  match runProg sha512Prog shaFuel v.ctor [] st with
  | .ok (some d, st') => some (d, st')
  | _ => none

/-- `d.Write(msg)`, `msg` a slice of all of a fresh heap cell holding the
    bytes: the state after it. `none` unless the call returns normally with
    `nn = len(msg)` and a nil error. -/
def shaWrite (d : GoValue) (msg : List UInt8) (st : State) : Option State :=
  let c := st.heap.length
  let st1 := { st with heap := st.heap ++ [byteCell msg] }
  match runProg sha512Prog shaFuel "Digest.Write" [d, .hslice c [] 0 msg.length msg.length] st1 with
  | .ok (some (.strct [("%r0", .i64 n), ("%r1", .err none)]), st') =>
      if n == Int64.ofNat msg.length then some st' else none
  | _ => none

/-- `d.Sum(in)`, `in` an empty slice of a fresh empty heap cell: the bytes of
    the slice it returns and the state after it. -/
def shaSum (d : GoValue) (st : State) : Option (List UInt8 × State) :=
  let c := st.heap.length
  let st1 := { st with heap := st.heap ++ [.arr []] }
  match runProg sha512Prog shaFuel "Digest.Sum" [d, .hslice c [] 0 0 0] st1 with
  | .ok (some r, st') => (sliceBytes? st' r).map (·, st')
  | _ => none

/-- `d.Reset()`: the state after it. `none` unless the call returns normally
    with no result. -/
def shaReset (d : GoValue) (st : State) : Option State :=
  match runProg sha512Prog shaFuel "Digest.Reset" [d] st with
  | .ok (none, st') => some st'
  | _ => none

/-- What a harness run does to the digest: write these bytes, sum, or reset. -/
inductive Step where
  | write (msg : List UInt8)
  | sum
  | reset

/-- Run the steps on the digest `d` from the state `st`: every sum, in
    order. -/
def runSteps (d : GoValue) : State → List Step → Option (List (List UInt8))
  | _, [] => some []
  | st, .write m :: ss => do runSteps d (← shaWrite d m st) ss
  | st, .reset :: ss => do runSteps d (← shaReset d st) ss
  | st, .sum :: ss => do
      let (h, st') ← shaSum d st
      return h :: (← runSteps d st' ss)

/-- A fresh digest of the variant `v` run through the steps: every sum, in
    order; `none` unless every call returns normally. -/
def shaRun (v : Variant) (ss : List Step) : Option (List (List UInt8)) := do
  let (d, st) ← shaNew v
  runSteps d st ss

/-- The lower-case hex of some bytes, as Go's `hex.EncodeToString` writes
    them. -/
def hexOf (b : List UInt8) : String :=
  let dig (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'
  String.ofList (b.flatMap fun x => [dig (x.toNat / 16), dig (x.toNat % 16)])

/-- `shaRun` with each sum as hex. -/
def shaRunHex (v : Variant) (ss : List Step) : Option (List String) :=
  (shaRun v ss).map (·.map hexOf)

/-! ## Checks -/

/-- "abc". -/
def abc : List UInt8 := [0x61, 0x62, 0x63]

-- The canonical state loads `_K`, the array of its 80 constants, in cell 0.
#guard (match startState with
  | some st => st.globals == [("_K", 0)] && (match st.heap with
      | [.arr es] => es.length == 80 && es.head? == some (.u64 0x428a2f98d728ae22)
      | _ => false)
  | none => false)
-- `Size` and `BlockSize` of each variant.
#guard (do let (d, st) ← shaNew .sha384
           match runProg sha512Prog shaFuel "Digest.Size" [d] st with
           | .ok (some v, _) => some v
           | _ => none) == some (.i64 48)
#guard (do let (d, st) ← shaNew .sha512_224
           match runProg sha512Prog shaFuel "Digest.BlockSize" [d] st with
           | .ok (some v, _) => some v
           | _ => none) == some (.i64 128)
-- FIPS 180-4's "abc" examples.
#guard shaRunHex .sha512 [.write abc, .sum] == some
  ["ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"]
#guard shaRunHex .sha384 [.write abc, .sum] == some
  ["cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7"]
-- `Reset` gives what a fresh digest gives, after a write or after a `Sum`.
#guard shaRunHex .sha512 [.write abc, .reset, .write abc, .sum] == shaRunHex .sha512 [.write abc, .sum]
#guard shaRunHex .sha384 [.write abc, .sum, .reset, .sum] ==
  (do let a ← shaRunHex .sha384 [.write abc, .sum]
      let e ← shaRunHex .sha384 [.sum]
      pure (a ++ e))
-- Six levels of call depth are needed and are enough; five are not.
#guard (do let (d, st) ← shaNew .sha512
           let st ← shaWrite d abc st
           match runProg sha512Prog 6 "Digest.Sum" [d, .hslice st.heap.length [] 0 0 0]
               { st with heap := st.heap ++ [.arr []] } with
           | .ok (some _, _) => some true
           | _ => none) == some true
#guard (do let (d, st) ← shaNew .sha512
           let st ← shaWrite d abc st
           match runProg sha512Prog 5 "Digest.Sum" [d, .hslice st.heap.length [] 0 0 0]
               { st with heap := st.heap ++ [.arr []] } with
           | .error .outOfFuel => some true
           | _ => none) == some true

end Go.Phase2.SHA512
