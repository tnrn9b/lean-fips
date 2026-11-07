/-
  Phase2/AESProg.lean — the AES block cipher path of crypto/internal/fips140/aes
  at go1.24.7 (purego), as one program, and a harness that runs it the way Go
  code holding a `*Block` calls it.

  `aesProg` is the program table: the fifteen functions of the path (`New`,
  `newOutlined`, `newBlock`, `newBlockExpanded`, `expandKeyGeneric`, `subw`,
  `rotw`, `blockExpanded.roundKeysSize`, `encryptBlock`, `decryptBlock`,
  `encryptBlockGeneric`, `decryptBlockGeneric`, `checkGenericIsExpected`,
  `EncryptBlockInternal` and `Block.BlockSize`), translated from the pinned
  source by tools/normalize-go.py into GoFips140Lean/Phase1/AesSrc.lean, then
  the two functions they call outside the package, `byteorder.BEUint32` and
  `byteorder.BEPutUint32`, from GoFips140Lean/Phase1/ByteorderSrc.lean.
  Nothing here is translated or written from Go except these tables and the
  harness.

  The package variables are eleven tables, `powx`, `sbox0`, `sbox1`, `te0` to
  `te3` and `td0` to `td3` (`aesGlobals`); the harness's starting state
  `startState` allocates them as `Go.runProgWith` does (`Go.allocGlobals`),
  into heap cells 0 to 10 in declaration order.

  The harness threads the state from one call to the next, as Go code does:

  * `aesNew key` puts the key bytes in a heap cell of their own, calls
    `New(key)` on a slice of all of it and reads the two results: a pointer to
    the block, or the key-length error;
  * `aesEncrypt`, `aesDecrypt` and `aesEncryptInternal` put the source bytes
    and a zeroed 16-byte destination in fresh heap cells, call the function
    on slices of all of each and read the destination back;
  * `aesRoundKeys` reads the `enc` and `dec` arrays of the block's cell.

  Each call runs with `aesFuel` units of call depth and the default loop fuel.
-/
import GoFips140Lean.Go.Program
import GoFips140Lean.Phase1.AesSrc
import GoFips140Lean.Phase1.ByteorderSrc

namespace Go.Phase2.AES

open Go Go.Phase1.Aes.Src

/-! ## The program -/

/-- The fifteen functions of the block cipher path, keyed as `Go.Program` keys
    them, unqualified. -/
def aesFns : Program :=
  [ ("New", newFn)
  , ("newOutlined", newOutlinedFn)
  , ("newBlock", newBlockFn)
  , ("newBlockExpanded", newBlockExpandedFn)
  , ("expandKeyGeneric", expandKeyGenericFn)
  , ("subw", subwFn)
  , ("rotw", rotwFn)
  , ("blockExpanded.roundKeysSize", blockExpandedRoundKeysSizeFn)
  , ("encryptBlock", encryptBlockFn)
  , ("decryptBlock", decryptBlockFn)
  , ("encryptBlockGeneric", encryptBlockGenericFn)
  , ("decryptBlockGeneric", decryptBlockGenericFn)
  , ("checkGenericIsExpected", checkGenericIsExpectedFn)
  , ("EncryptBlockInternal", encryptBlockInternalFn)
  , ("Block.BlockSize", blockBlockSizeFn) ]

/-- The package `byteorder` with `BEUint32` and `BEPutUint32`, translated from
    the pinned source. -/
def bePkg : GoPackage :=
  { name := "byteorder"
  , funcs := [ ("BEUint32", Go.Phase1.Byteorder.byteorderBEUint32Fn)
             , ("BEPutUint32", Go.Phase1.Byteorder.byteorderBEPutUint32Fn) ] }

/-- The block cipher path with the two functions it calls outside the package,
    under their qualified names. -/
def aesProg : Program :=
  aesFns ++ linkFuncs [bePkg]

/-- The package variables: the eleven tables. -/
def aesGlobals : List (String × GoExpr) := aesLinkGlobals

#guard aesProg.map Prod.fst ==
  [ "New", "newOutlined", "newBlock", "newBlockExpanded", "expandKeyGeneric", "subw", "rotw",
    "blockExpanded.roundKeysSize", "encryptBlock", "decryptBlock", "encryptBlockGeneric",
    "decryptBlockGeneric", "checkGenericIsExpected", "EncryptBlockInternal", "Block.BlockSize",
    "byteorder.BEUint32", "byteorder.BEPutUint32" ]
#guard aesGlobals.map Prod.fst ==
  ["powx", "sbox0", "sbox1", "te0", "te1", "te2", "te3", "td0", "td1", "td2", "td3"]

/-! ## The harness -/

/-- The call depth the path needs is six: the harness calls `New` (the
    top-level call takes one unit of fuel, as `runProg` says), and the
    deepest chain of calls from there is `New` → `newOutlined` → `newBlock` →
    `newBlockExpanded` → `expandKeyGeneric` → `subw`, six functions in all.
    `aesFuel` is that depth plus one spare level. -/
def aesFuel : Nat := 7

#guard aesFuel = 7

/-- A byte array, as a heap cell holds it. -/
def byteCell (b : List UInt8) : GoValue := .arr (b.map .u8)

/-- The canonical starting state: an empty frame and the package variables
    allocated in an empty heap (`allocGlobals`, as `runProgWith` does). -/
def startState : Option State :=
  (allocGlobals { env := [], store := { arrays := fun _ => #[] }, heap := [] }
    aesGlobals).toOption

/-- The bytes of a heap slice, in the state `st`. -/
def sliceBytes? (st : State) : GoValue → Option (List UInt8)
  | .hslice c path off len _ =>
      (readRange st c path off len).bind fun vs => vs.mapM fun
        | .u8 w => some w
        | _ => none
  | _ => none

/-- What `New` returns: a pointer to the block, or the key-length error with
    the length. -/
inductive NewResult where
  | block (p : GoValue)
  | keySize (n : Int64)
  deriving Repr

/-- The length a key-length error carries, if the result is one. -/
def NewResult.keySizeOf : NewResult → Option Int64
  | .keySize n => some n
  | _ => none

/-- `New(key)` from the canonical state, `key` a slice of all of a fresh heap
    cell holding the bytes: what it returns and the state after it. -/
def aesNew (key : List UInt8) : Option (NewResult × State) := do
  let st ← startState
  let c := st.heap.length
  let st1 := { st with heap := st.heap ++ [byteCell key] }
  match runProg aesProg aesFuel "New" [.hslice c [] 0 key.length key.length] st1 with
  | .ok (some (.strct [("%r0", .nilPtr), ("%r1", .errVal "KeySizeError" (.i64 n))]), st') =>
      some (.keySize n, st')
  | .ok (some (.strct [("%r0", p@(.hptr _ _)), ("%r1", .err none)]), st') =>
      some (.block p, st')
  | _ => none

/-- Run the 16-byte block function `f` of the block `b` on `src` with a zeroed
    destination, both in fresh heap cells: the 16 bytes of the destination
    afterwards. -/
def aesCrypt (f : String) (b : GoValue) (src : List UInt8) (st : State) :
    Option (List UInt8) :=
  let cd := st.heap.length
  let cs := cd + 1
  let st1 := { st with heap := st.heap ++ [byteCell (List.replicate 16 0), byteCell src] }
  match runProg aesProg aesFuel f
      [b, .hslice cd [] 0 16 16, .hslice cs [] 0 src.length src.length] st1 with
  | .ok (_, st') => sliceBytes? st' (.hslice cd [] 0 16 16)
  | _ => none

/-- `encryptBlock(b, dst, src)`: the ciphertext of the 16 bytes `src`. -/
def aesEncrypt (b : GoValue) (src : List UInt8) (st : State) : Option (List UInt8) :=
  aesCrypt "encryptBlock" b src st

/-- `decryptBlock(b, dst, src)`: the plaintext of the 16 bytes `src`. -/
def aesDecrypt (b : GoValue) (src : List UInt8) (st : State) : Option (List UInt8) :=
  aesCrypt "decryptBlock" b src st

/-- `EncryptBlockInternal(b, dst, src)`. -/
def aesEncryptInternal (b : GoValue) (src : List UInt8) (st : State) : Option (List UInt8) :=
  aesCrypt "EncryptBlockInternal" b src st

/-- `b.BlockSize()`, from the state `st`. -/
def aesBlockSize : Option Int64 := do
  let (r, st) ← aesNew (List.replicate 16 0)
  match r with
  | .block b =>
      match runProg aesProg aesFuel "Block.BlockSize" [b] st with
      | .ok (some (.i64 n), _) => some n
      | _ => none
  | _ => none

/-- The `enc` and `dec` round-key arrays of the block `b`, read from its heap
    cell. -/
def aesRoundKeys (b : GoValue) (st : State) : Option (List UInt32 × List UInt32) :=
  match b with
  | .hptr c path => do
      let rd (f : String) : Option (List UInt32) := do
        match ← readLoc st (.heap c (path ++ [.fld "block", .fld "blockExpanded", .fld f])) with
        | .arr es => es.mapM fun | .u32 w => some w | _ => none
        | _ => none
      return (← rd "enc", ← rd "dec")
  | _ => none

/-- The lower-case hex of some bytes. -/
def hexOf (b : List UInt8) : String :=
  let dig (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'
  String.ofList (b.flatMap fun x => [dig (x.toNat / 16), dig (x.toNat % 16)])

/-! ## Checks -/

/-- The bytes `00 01 02 … (n-1)`. -/
def seqBytes (n : Nat) : List UInt8 := (List.range n).map fun (i : Nat) => i.toUInt8

/-- The bytes of a hex string. -/
def unhex (s : String) : List UInt8 :=
  let v (c : Char) : Nat :=
    if c.toNat ≥ 97 then c.toNat - 87 else c.toNat - 48
  let rec go : List Char → List UInt8
    | a :: b :: r => (16 * v a + v b).toUInt8 :: go r
    | _ => []
  go s.toList

/-- FIPS 197 Appendix C's plaintext. -/
def pt : List UInt8 := unhex "00112233445566778899aabbccddeeff"

/-- `New(key)` then `encryptBlock` of `pt`, then `decryptBlock` of the result:
    the ciphertext and what it decrypts to. -/
def roundTrip (key : List UInt8) : Option (List UInt8 × List UInt8) := do
  let (r, st) ← aesNew key
  match r with
  | .block b =>
      let ct ← aesEncrypt b pt st
      return (ct, ← aesDecrypt b ct st)
  | _ => none

-- The canonical state holds the eleven tables in cells 0 to 10, `powx` first
-- (`State.globals` lists them most recent first).
#guard (match startState with
  | some st => st.globals ==
      [("td3", 10), ("td2", 9), ("td1", 8), ("td0", 7), ("te3", 6), ("te2", 5),
       ("te1", 4), ("te0", 3), ("sbox1", 2), ("sbox0", 1), ("powx", 0)] && st.heap.length == 11
  | none => false)
#guard (match startState with
  | some st => (match st.heap[0]?, st.heap[3]? with
      | some (GoValue.arr ps), some (GoValue.arr ts) =>
          ps.head? == some (.u8 0x01) && ts.head? == some (.u32 0xc66363a5)
      | _, _ => false)
  | none => false)
-- FIPS 197 Appendix C.1, C.2 and C.3: the ciphertext, and its decryption.
#guard roundTrip (seqBytes 16) ==
  some (unhex "69c4e0d86a7b0430d8cdb78070b4c55a", pt)
#guard roundTrip (seqBytes 24) ==
  some (unhex "dda97ca4864cdfe06eaf70a0ec0d7191", pt)
#guard roundTrip (seqBytes 32) ==
  some (unhex "8ea2b7ca516745bfeafc49904b496089", pt)
#guard (roundTrip (seqBytes 16)).map (hexOf ·.1) == some "69c4e0d86a7b0430d8cdb78070b4c55a"
-- `EncryptBlockInternal` agrees with `encryptBlock`, for each key size.
#guard [16, 24, 32].all fun n => (do
  let (r, st) ← aesNew (seqBytes n)
  match r with
  | .block b => return (← aesEncryptInternal b pt st) == (← aesEncrypt b pt st)
  | _ => none) == some true
-- The first round key is the key itself; the decryption schedule starts with
-- the last encryption round key.
#guard (do
  let (r, st) ← aesNew (seqBytes 16)
  match r with
  | .block b =>
      let (e, d) ← aesRoundKeys b st
      return (e.take 4 == [0x00010203, 0x04050607, 0x08090a0b, 0x0c0d0e0f],
              d.take 4 == (e.drop 40).take 4)
  | _ => none) == some (true, true)
-- Every other key length gives the nil pointer and `KeySizeError(len)`.
#guard [0, 1, 8, 15, 17, 23, 25, 31, 33, 48].all fun n =>
  (aesNew (List.replicate n 0)).map (·.1.keySizeOf) == some (some (Int64.ofNat n))
#guard (aesNew (List.replicate 15 0)).map (·.1.keySizeOf) == some (some 15)
-- `BlockSize` is 16.
#guard aesBlockSize == some 16
-- Six levels of call depth are needed and are enough for `New`; five are not.
#guard (do
  let st ← startState
  let c := st.heap.length
  let st1 := { st with heap := st.heap ++ [byteCell (seqBytes 16)] }
  match runProg aesProg 6 "New" [.hslice c [] 0 16 16] st1 with
  | .ok (some _, _) => some true
  | _ => none) == some true
#guard (do
  let st ← startState
  let c := st.heap.length
  let st1 := { st with heap := st.heap ++ [byteCell (seqBytes 16)] }
  match runProg aesProg 5 "New" [.hslice c [] 0 16 16] st1 with
  | .error .outOfFuel => some true
  | _ => none) == some true

end Go.Phase2.AES
