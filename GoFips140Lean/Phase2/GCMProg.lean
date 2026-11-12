/-
  Phase2/GCMProg.lean — the GCM core of crypto/internal/fips140/aes/gcm at
  go1.24.7 (purego), as one program with the AES block cipher, and a harness
  that runs it the way Go code holding a `*GCM` calls it.

  `gcmProg` is the program table: the seventeen functions of `aesProg`, then
  the 21 functions of the GCM core (translated from the pinned source by
  tools/normalize-go.py into GoFips140Lean/Phase1/AesGcmSrc.lean), then the
  functions they call outside the two packages: `subtle.XORBytes` (declared,
  GoFips140Lean/Phase2/XorBytes.lean), `subtle.ConstantTimeCompare`,
  `subtle.ConstantTimeByteEq`, `byteorder.BEUint64` and
  `byteorder.BEPutUint64`. Nothing here is translated or written from Go
  except the harness and the checks.

  The package variables are the eleven AES tables (heap cells 0 to 10) and
  the two of the GCM package, `errOpen` (cell 11) and `ghashReductionTable`
  (cell 12). `startState` allocates them as `Go.runProgWith` does.

  The harness threads the state from one call to the next, as Go code does.
  `gcmSeal` and `gcmOpen` build the heap slices of a call and make the checks
  of `sealAfterIndicator` and `Open` that the translated functions leave out
  (the nonce length, and `alias.InexactOverlap` / `alias.AnyOverlap` on the
  output buffer), in `gcmSealSlices` and `gcmOpenSlices`, which take heap
  slices so that an overlapping pair can be given by hand. Each call runs
  with `gcmFuel` units of call depth and the default loop fuel.

  NOT MODELLED: Go's `Seal` and `Open` panic when the plaintext is longer than
  (2^32 - 2) * 16 bytes (and `Open` when the ciphertext is longer than that
  plus the tag). The harness does not check this limit: it is about 6.9e10
  bytes, and the evaluator holds a byte array as a list of values, so no
  input it can build comes anywhere near it. Nor does `Open` clear `out` on
  failure, as Go's does; see `gcmOpenSlices`.
-/
import GoFips140Lean.Go.Program
import GoFips140Lean.Phase1.AesGcmSrc
import GoFips140Lean.Phase1.ByteorderSrc
import GoFips140Lean.Phase2.AESProg
import GoFips140Lean.Phase2.XorBytes

namespace Go.Phase2.GCM

open Go Go.Phase1.AesGcm.Src
open Go.Phase2.AES (byteCell sliceBytes? hexOf unhex seqBytes)

/-! ## The program -/

/-- The 21 functions of the GCM core, keyed as `Go.Program` keys them,
    unqualified (the renames of the translation are in the keys). -/
def gcmFns : Program :=
  [ ("gcmNew", gcmNewFn)
  , ("newGCM", newGCMFn)
  , ("GCM.NonceSize", gCMNonceSizeFn)
  , ("GCM.Overhead", gCMOverheadFn)
  , ("gcmSeal", sealFn)
  , ("gcmOpen", gcmOpenFn)
  , ("sealGeneric", sealGenericFn)
  , ("openGeneric", openGenericFn)
  , ("deriveCounterGeneric", deriveCounterGenericFn)
  , ("gcmCounterCryptGeneric", gcmCounterCryptGenericFn)
  , ("gcmInc32", gcmInc32Fn)
  , ("gcmAuthGeneric", gcmAuthGenericFn)
  , ("gcmCheckGenericIsExpected", checkGenericIsExpectedFn)
  , ("initGCM", initGCMFn)
  , ("ghash", ghashFn)
  , ("reverseBits", reverseBitsFn)
  , ("ghashAdd", ghashAddFn)
  , ("ghashDouble", ghashDoubleFn)
  , ("ghashMul", ghashMulFn)
  , ("updateBlocks", updateBlocksFn)
  , ("ghashUpdate", ghashUpdateFn) ]

/-- The package `byteorder` with `BEUint64` and `BEPutUint64`, translated from
    the pinned source. -/
def be64Pkg : GoPackage :=
  { name := "byteorder"
  , funcs := [ ("BEUint64", Go.Phase1.Byteorder.byteorderBEUint64Fn)
             , ("BEPutUint64", Go.Phase1.Byteorder.byteorderBEPutUint64Fn) ] }

/-- The functions the core calls outside its package, under their qualified
    names. -/
def gcmDeps : Program := linkFuncs [Go.Phase2.XorBytes.subtleXorPkg, be64Pkg]

/-- The block cipher, the GCM core and the functions they call elsewhere. -/
def gcmProg : Program := Go.Phase2.AES.aesProg ++ gcmFns ++ gcmDeps

/-- The package variables: the eleven AES tables, then `errOpen` and
    `ghashReductionTable`. -/
def gcmGlobals : List (String × GoExpr) := Go.Phase2.AES.aesGlobals ++ aesGcmLinkGlobals

/-- The call depth the harness gives each call: `gcmSeal`'s deepest chain is
    seven functions, with one spare level. -/
def gcmFuel : Nat := 8

/-- The canonical starting state: an empty frame and the package variables
    allocated in an empty heap (`allocGlobals`, as `runProgWith` does). -/
def startState : Option State :=
  (allocGlobals { env := [], store := { arrays := fun _ => #[] }, heap := [] }
    gcmGlobals).toOption

/-! ## The harness -/

/-- The heap slice of all of cell `c`, which holds `n` bytes. -/
def fullSlice (c n : Nat) : GoValue := .hslice c [] 0 n n

/-- What `gcmNew` returns: a pointer to the `GCM`, the constructor's error
    message, or the block cipher's key-length error with the length. -/
inductive NewResult where
  | gcm (g : GoValue)
  | err (msg : String)
  | keySize (n : Int64)
  deriving Repr

/-- The message, if the result is an error of the constructor. -/
def NewResult.errOf : NewResult → Option String
  | .err m => some m
  | _ => none

/-- The length a key-length error carries, if the result is one. -/
def NewResult.keySizeOf : NewResult → Option Int64
  | .keySize n => some n
  | _ => none

/-- aes's `New(key)` and then `gcmNew(block, nonceSize, tagSize)`, both run by
    `runProg gcmProg` from `startState`, `key` a slice of all of a fresh heap
    cell: what the pair returns and the state after it. -/
def gcmNew (key : List UInt8) (nonceSize tagSize : Int64) : Option (NewResult × State) := do
  let st ← startState
  let c := st.heap.length
  let st1 := { st with heap := st.heap ++ [byteCell key] }
  match runProg gcmProg gcmFuel "New" [fullSlice c key.length] st1 with
  | .ok (some (.strct [("%r0", .nilPtr), ("%r1", .errVal "KeySizeError" (.i64 n))]), st') =>
      some (.keySize n, st')
  | .ok (some (.strct [("%r0", p@(.hptr _ _)), ("%r1", .err none)]), st') =>
      match runProg gcmProg gcmFuel "gcmNew" [p, .i64 nonceSize, .i64 tagSize] st' with
      | .ok (some (.strct [("%r0", g@(.hptr _ _)), ("%r1", .err none)]), st'') =>
          some (.gcm g, st'')
      | .ok (some (.strct [("%r0", .nilPtr), ("%r1", .err (some m))]), st'') =>
          some (.err m, st'')
      | _ => none
  | _ => none

/-- A method of the `GCM` `g` returning an `int`. -/
def gcmIntMethod (f : String) (g : GoValue) (st : State) : Option Int64 :=
  match runProg gcmProg gcmFuel f [g] st with
  | .ok (some (.i64 n), _) => some n
  | _ => none

/-- `g.NonceSize()`. -/
def gcmNonceSize (g : GoValue) (st : State) : Option Int64 := gcmIntMethod "GCM.NonceSize" g st

/-- `g.Overhead()`. -/
def gcmOverhead (g : GoValue) (st : State) : Option Int64 := gcmIntMethod "GCM.Overhead" g st

/-- Do two heap slices share an element: both non-empty, one cell and path,
    and their index ranges meet (`alias.AnyOverlap` on the heap-slice model). -/
def anyOverlap : GoValue → GoValue → Bool
  | .hslice c p o l _, .hslice c' p' o' l' _ =>
      l != 0 && l' != 0 && c == c' && p == p' && o < o' + l' && o' < o + l
  | _, _ => false

/-- `alias.InexactOverlap`: `anyOverlap`, and the slices do not start at the
    same element. -/
def inexactOverlap : GoValue → GoValue → Bool
  | a@(.hslice _ _ o _ _), b@(.hslice _ _ o' _ _) => anyOverlap a b && o != o'
  | _, _ => false

/-- Where the output of a call lives. -/
inductive Layout where
  | separate
  | inPlace
  deriving Repr, DecidableEq

/-- The state and the slices of a `gcmSeal` call on `pt`: `out` of
    `pt.length + tagSize` bytes, in a fresh cell of zeros (`separate`) or the
    cell holding `pt` followed by `tagSize` zeros (`inPlace`). The nonce and
    additional data are fresh cells. Returns the state, `out`, `nonce`, `pt`
    and `aad`. -/
def sealSetup (g : GoValue) (nonce pt aad : List UInt8) (lay : Layout) (st : State) :
    Option (State × GoValue × GoValue × GoValue × GoValue) := do
  let t := (← gcmOverhead g st).toInt.toNat
  let n := pt.length
  let c := st.heap.length
  match lay with
  | .separate =>
      let st1 := { st with heap := st.heap ++
        [byteCell (List.replicate (n + t) 0), byteCell nonce, byteCell pt, byteCell aad] }
      return (st1, fullSlice c (n + t), fullSlice (c + 1) nonce.length,
              fullSlice (c + 2) n, fullSlice (c + 3) aad.length)
  | .inPlace =>
      let st1 := { st with heap := st.heap ++
        [byteCell (pt ++ List.replicate t 0), byteCell nonce, byteCell aad] }
      return (st1, fullSlice c (n + t), fullSlice (c + 1) nonce.length,
              .hslice c [] 0 n (n + t), fullSlice (c + 2) aad.length)

/-- Is the heap slice `nonce` exactly `NonceSize` bytes long, `NonceSize` read
    through the translated method? -/
def nonceLenOk (g nonce : GoValue) (st : State) : Bool :=
  match gcmNonceSize g st, nonce with
  | some ns, .hslice _ _ _ l _ => l == ns.toInt.toNat
  | _, _ => false

/-- `gcmSeal(out, g, nonce, pt, aad)` on heap slices, after the checks of
    `sealAfterIndicator`: `none` when the nonce is not `NonceSize` bytes, when
    `out` and `pt` overlap inexactly or when `out` and `aad` overlap at all
    (Go panics). The bytes of `out` afterwards. -/
def gcmSealSlices (g out nonce pt aad : GoValue) (st : State) : Option (List UInt8) :=
  if !nonceLenOk g nonce st || inexactOverlap out pt || anyOverlap out aad then none
  else match runProg gcmProg gcmFuel "gcmSeal" [out, g, nonce, pt, aad] st with
    | .ok (_, st') => sliceBytes? st' out
    | _ => none

/-- `Seal` of `pt` under the nonce `nonce` with the additional data `aad`:
    `none` if the nonce is not `NonceSize` bytes (Go panics) or an overlap
    check fails; otherwise the bytes of `out`, the ciphertext and the tag. -/
def gcmSeal (g : GoValue) (nonce pt aad : List UInt8) (lay : Layout) (st : State) :
    Option (List UInt8) := do
  if nonce.length ≠ (← gcmNonceSize g st).toInt.toNat then none
  else
    let (st1, out, nonceS, ptS, aadS) ← sealSetup g nonce pt aad lay st
    gcmSealSlices g out nonceS ptS aadS st1

/-- What `Open` returns: the plaintext, or the error message with the bytes
    of `out` as the call left them. -/
inductive OpenResult where
  | plaintext (p : List UInt8)
  | failed (msg : String) (out : List UInt8)
  deriving Repr, DecidableEq

/-- `gcmOpen(out, g, nonce, ct, aad)` on heap slices, after the checks of
    `Open` (the nonce length and the overlaps; see `gcmSealSlices`).
    `plaintext` for a nil error, `failed msg out` for an error, with `out` as
    the translated call left it. Go's `Open` clears `out` on failure; the
    harness does not, so `out` here is what `gcmOpen` itself wrote. -/
def gcmOpenSlices (g out nonce ct aad : GoValue) (st : State) : Option OpenResult :=
  if !nonceLenOk g nonce st || inexactOverlap out ct || anyOverlap out aad then none
  else match runProg gcmProg gcmFuel "gcmOpen" [out, g, nonce, ct, aad] st with
    | .ok (some (.err none), st') => (sliceBytes? st' out).map .plaintext
    | .ok (some (.err (some m)), st') => (sliceBytes? st' out).map (.failed m)
    | _ => none

/-- `Open` of `ct` under the nonce `nonce` with the additional data `aad`:
    `none` if the nonce is not `NonceSize` bytes or an overlap check fails;
    the authentication error without a call when `ct` is shorter than the tag;
    otherwise `out` of `ct.length - tagSize` bytes, fresh or the head of the
    cell holding `ct`, and the call's result. On failure Go's `Open` would
    clear `out`; the harness does not (see `gcmOpenSlices`). -/
def gcmOpen (g : GoValue) (nonce ct aad : List UInt8) (lay : Layout) (st : State) :
    Option OpenResult := do
  if nonce.length ≠ (← gcmNonceSize g st).toInt.toNat then none
  else
    let t := (← gcmOverhead g st).toInt.toNat
    if ct.length < t then
      return .failed "cipher: message authentication failed" []
    else
      let n := ct.length - t
      let c := st.heap.length
      match lay with
      | .separate =>
          let st1 := { st with heap := st.heap ++
            [byteCell (List.replicate n 0), byteCell nonce, byteCell ct, byteCell aad] }
          gcmOpenSlices g (fullSlice c n) (fullSlice (c + 1) nonce.length)
            (fullSlice (c + 2) ct.length) (fullSlice (c + 3) aad.length) st1
      | .inPlace =>
          let st1 := { st with heap := st.heap ++ [byteCell ct, byteCell nonce, byteCell aad] }
          gcmOpenSlices g (.hslice c [] 0 n ct.length) (fullSlice (c + 1) nonce.length)
            (fullSlice c ct.length) (fullSlice (c + 2) aad.length) st1

/-- The bytes of the array at heap cell `c`, in the state `st`. -/
def cellBytes? (st : State) (c n : Nat) : Option (List UInt8) :=
  sliceBytes? st (fullSlice c n)

/-- `gcmInc32(&blk)` on a fresh 16-byte cell: the block after. -/
def inc32Run (blk : List UInt8) : Option (List UInt8) := do
  let st ← startState
  let c := st.heap.length
  let st1 := { st with heap := st.heap ++ [byteCell blk] }
  match runProg gcmProg gcmFuel "gcmInc32" [.hptr c []] st1 with
  | .ok (_, st') => cellBytes? st' c blk.length
  | _ => none

/-- `gcmCounterCryptGeneric(&g.cipher, out, src, &ctr)` on fresh cells (`out`
    zeroed): the output and the counter after. -/
def ctrRun (g : GoValue) (ctr src : List UInt8) (st : State) :
    Option (List UInt8 × List UInt8) := do
  let .hptr gc gp := g | none
  let c := st.heap.length
  let st1 := { st with heap := st.heap ++
    [byteCell (List.replicate src.length 0), byteCell src, byteCell ctr] }
  match runProg gcmProg gcmFuel "gcmCounterCryptGeneric"
      [.hptr gc (gp ++ [.fld "cipher"]), fullSlice c src.length, fullSlice (c + 1) src.length,
       .hptr (c + 2) []] st1 with
  | .ok (_, st') => return (← cellBytes? st' c src.length, ← cellBytes? st' (c + 2) ctr.length)
  | _ => none

/-- `deriveCounterGeneric(&h, &counter, nonce)` on fresh cells (`counter`
    zeroed): J0, the counter after. -/
def j0Run (h nonce : List UInt8) : Option (List UInt8) := do
  let st ← startState
  let c := st.heap.length
  let st1 := { st with heap := st.heap ++
    [byteCell h, byteCell (List.replicate 16 0), byteCell nonce] }
  match runProg gcmProg gcmFuel "deriveCounterGeneric"
      [.hptr c [], .hptr (c + 1) [], fullSlice (c + 2) nonce.length] st1 with
  | .ok (_, st') => cellBytes? st' (c + 1) 16
  | _ => none

/-- `ghash(&out, &h, inputs...)`, the inputs as a slice over a cell of slice
    headers: `out` afterwards. -/
def ghashRun (h : List UInt8) (inputs : List (List UInt8)) : Option (List UInt8) := do
  let st ← startState
  let c := st.heap.length
  let k := inputs.length
  let cells := inputs.map byteCell
  let hdrs := GoValue.arr ((List.range k).zip inputs |>.map fun (i, b) =>
    fullSlice (c + 2 + i) b.length)
  let st1 := { st with heap := st.heap ++
    [byteCell (List.replicate 16 0), byteCell h] ++ cells ++ [hdrs] }
  match runProg gcmProg gcmFuel "ghash"
      [.hptr c [], .hptr (c + 1) [], fullSlice (c + 2 + k) k] st1 with
  | .ok (_, st') => cellBytes? st' c 16
  | _ => none

/-- `reverseBits(i)`. -/
def reverseBitsRun (i : Int64) : Option Int64 := do
  let st ← startState
  match runProg gcmProg gcmFuel "reverseBits" [.i64 i] st with
  | .ok (some (.i64 r), _) => some r
  | _ => none

/-- A `gcmFieldElement`, as a heap cell holds it: `(low, high)`. -/
def feCell : UInt64 × UInt64 → GoValue
  | (l, h) => .strct [("low", .u64 l), ("high", .u64 h)]

/-- The pair a function returning a `gcmFieldElement` returns. -/
def feOf : GoValue → Option (UInt64 × UInt64)
  | .strct [("low", .u64 l), ("high", .u64 h)] => some (l, h)
  | .strct [("%r0", .strct [("low", .u64 l), ("high", .u64 h)])] => some (l, h)
  | _ => none

/-- `ghashDouble(&x)`. -/
def doubleRun (x : UInt64 × UInt64) : Option (UInt64 × UInt64) := do
  let st ← startState
  let c := st.heap.length
  let st1 := { st with heap := st.heap ++ [feCell x] }
  match runProg gcmProg gcmFuel "ghashDouble" [.hptr c []] st1 with
  | .ok (some v, _) => feOf v
  | _ => none

/-- `ghashAdd(&x, &y)`. -/
def addRun (x y : UInt64 × UInt64) : Option (UInt64 × UInt64) := do
  let st ← startState
  let c := st.heap.length
  let st1 := { st with heap := st.heap ++ [feCell x, feCell y] }
  match runProg gcmProg gcmFuel "ghashAdd" [.hptr c [], .hptr (c + 1) []] st1 with
  | .ok (some v, _) => feOf v
  | _ => none

/-- `EncryptBlockInternal(&g.cipher, buf[:], buf[:])` on a zeroed fresh 16-byte
    cell, the call `sealGeneric` makes first: the block afterwards. -/
def hRun (g : GoValue) (st : State) : Option (List UInt8) := do
  let .hptr gc gp := g | none
  let c := st.heap.length
  let st1 := { st with heap := st.heap ++ [byteCell (List.replicate 16 0)] }
  match runProg gcmProg gcmFuel "EncryptBlockInternal"
      [.hptr gc (gp ++ [.fld "cipher"]), fullSlice c 16, fullSlice c 16] st1 with
  | .ok (_, st') => cellBytes? st' c 16
  | _ => none

/-! ## Checks -/

/-- Test case 4's key. -/
def keyK : List UInt8 := unhex "feffe9928665731c6d6a8f9467308308"
/-- Test case 4's nonce. -/
def ivK : List UInt8 := unhex "cafebabefacedbaddecaf888"
/-- Test case 4's plaintext. -/
def ptP : List UInt8 := unhex "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39"
/-- Test case 4's additional data. -/
def aadA : List UInt8 := unhex "feedfacedeadbeeffeedfacedeadbeefabaddad2"
/-- Test case 6's nonce. -/
def iv60 : List UInt8 := unhex "9313225df88406e555909c5aff5269aa6a7a9538534f7da1e4c303d2a318a728c3c0c95156809539fcf0e2429a6b525416aedbf5a0de6a57a637b39b"

/-- `New(key)`, `gcmNew(…, nonceSize, 16)`, then `Seal` of `pt`, as hex. -/
def sealHex (key nonce pt aad : List UInt8) (nonceSize : Int64) (lay : Layout) :
    Option String := do
  let (r, st) ← gcmNew key nonceSize 16
  match r with
  | .gcm g => return hexOf (← gcmSeal g nonce pt aad lay st)
  | _ => none

/-- The last 16 bytes as hex. -/
def tailHex (s : String) : String := String.ofList (s.toList.drop (s.length - 32))

#guard gcmProg.map Prod.fst ==
  Go.Phase2.AES.aesProg.map Prod.fst ++
  [ "gcmNew", "newGCM", "GCM.NonceSize", "GCM.Overhead", "gcmSeal", "gcmOpen", "sealGeneric",
    "openGeneric", "deriveCounterGeneric", "gcmCounterCryptGeneric", "gcmInc32", "gcmAuthGeneric",
    "gcmCheckGenericIsExpected", "initGCM", "ghash", "reverseBits", "ghashAdd", "ghashDouble",
    "ghashMul", "updateBlocks", "ghashUpdate", "subtle.XORBytes", "subtle.ConstantTimeCompare",
    "subtle.ConstantTimeByteEq", "byteorder.BEUint64", "byteorder.BEPutUint64" ]
#guard gcmProg.length == 43
#guard (gcmProg.map Prod.fst).eraseDups == gcmProg.map Prod.fst
#guard gcmGlobals.map Prod.fst ==
  ["powx", "sbox0", "sbox1", "te0", "te1", "te2", "te3", "td0", "td1", "td2", "td3",
   "errOpen", "ghashReductionTable"]
#guard (match startState with
  | some st => st.heap.length == 13 && st.globals.lookup "errOpen" == some 11 &&
      st.globals.lookup "ghashReductionTable" == some 12 && st.globals.lookup "powx" == some 0 &&
      st.globals.lookup "td3" == some 10 &&
      st.heap[11]? == some (GoValue.err (some "cipher: message authentication failed")) &&
      (match st.heap[12]? with
        | some (GoValue.arr (a :: b :: _)) => a == GoValue.u16 0x0000 && b == GoValue.u16 0x1c20
        | _ => false)
  | none => false)

-- NIST's GCM spec, test cases 1 and 2 (zero key, zero nonce).
#guard sealHex (List.replicate 16 0) (List.replicate 12 0) [] [] 12 .separate ==
  some "58e2fccefa7e3061367f1d57a4e7455a"
#guard sealHex (List.replicate 16 0) (List.replicate 12 0) (List.replicate 16 0) [] 12 .separate ==
  some "0388dace60b6a392f328c2b971b2fe78ab6e47d42cec13bdf53a67b21257bddf"
-- Test case 4, separate and in place.
#guard sealHex keyK ivK ptP aadA 12 .separate ==
  some "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e0915bc94fbc3221a5db94fae95ae7121a47"
#guard sealHex keyK ivK ptP aadA 12 .inPlace ==
  some "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e0915bc94fbc3221a5db94fae95ae7121a47"
-- Test case 4 opened, separate and in place.
#guard (do
  let (r, st) ← gcmNew keyK 12 16
  match r with
  | .gcm g =>
      let ct := unhex "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e0915bc94fbc3221a5db94fae95ae7121a47"
      return ((← gcmOpen g ivK ct aadA .separate st) == OpenResult.plaintext ptP,
              (← gcmOpen g ivK ct aadA .inPlace st) == OpenResult.plaintext ptP)
  | _ => none) == some (true, true)
-- Test case 6 (a 60-byte nonce) and test case 16 (a 256-bit key).
#guard (sealHex keyK iv60 ptP aadA 60 .separate).map tailHex ==
  some "619cc5aefffe0bfa462af43c1699d050"
#guard (sealHex (keyK ++ keyK) ivK ptP aadA 12 .separate).map tailHex ==
  some "76fc6ece0f4e1768cddf8853bb2d551b"
-- A changed last tag digit fails, with the output buffer left zeroed.
#guard (do
  let (r, st) ← gcmNew keyK 12 16
  match r with
  | .gcm g =>
      let ct := unhex "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e0915bc94fbc3221a5db94fae95ae7121a46"
      gcmOpen g ivK ct aadA .separate st
  | _ => none) ==
  some (OpenResult.failed "cipher: message authentication failed" (List.replicate 60 0))
-- A ciphertext shorter than the tag fails without a call.
#guard (do
  let (r, st) ← gcmNew keyK 12 16
  match r with
  | .gcm g => gcmOpen g ivK (List.replicate 15 0) [] .separate st
  | _ => none) ==
  some (OpenResult.failed "cipher: message authentication failed" [])

-- The constructor's refusals.
#guard (gcmNew keyK 12 11).map (·.1.errOf) == some (some "cipher: incorrect tag size given to GCM")
#guard (gcmNew keyK 12 17).map (·.1.errOf) == some (some "cipher: incorrect tag size given to GCM")
#guard (gcmNew keyK 0 16).map (·.1.errOf) == some (some "cipher: the nonce can't have zero length")
#guard (gcmNew keyK 0 11).map (·.1.errOf) == some (some "cipher: incorrect tag size given to GCM")
#guard (gcmNew (List.replicate 15 0) 12 16).map (·.1.keySizeOf) == some (some 15)

-- `NonceSize` and `Overhead`.
#guard (do
  let (r, st) ← gcmNew keyK 12 16
  match r with
  | .gcm g => return (← gcmNonceSize g st, ← gcmOverhead g st)
  | _ => none) == some (12, 16)

-- `hRun` is the block cipher on 16 zero bytes, for the three key sizes.
#guard [16, 24, 32].all fun n => (do
  let (r, st) ← gcmNew (seqBytes n) 12 16
  let (r2, st2) ← Go.Phase2.AES.aesNew (seqBytes n)
  match r, r2 with
  | .gcm g, .block b =>
      return (← hRun g st) == (← Go.Phase2.AES.aesEncryptInternal b (List.replicate 16 0) st2)
  | _, _ => none) == some true

-- `gcmInc32` wraps at 2^32 without a carry.
#guard inc32Run (unhex "000102030405060708090a0bffffffff") ==
  some (unhex "000102030405060708090a0b00000000")
#guard inc32Run (unhex "000102030405060708090a0b00000001") ==
  some (unhex "000102030405060708090a0b00000002")

-- The overlap tests.
#guard !inexactOverlap (.hslice 0 [] 0 4 4) (.hslice 0 [] 0 4 4)
#guard !inexactOverlap (.hslice 0 [] 0 4 4) (.hslice 1 [] 0 4 4)
#guard inexactOverlap (.hslice 0 [] 0 4 8) (.hslice 0 [] 1 4 7)
#guard anyOverlap (.hslice 0 [] 0 4 8) (.hslice 0 [] 3 4 5)
#guard !anyOverlap (.hslice 0 [] 0 4 8) (.hslice 0 [] 4 4 4)
-- `gcmSealSlices` refuses an inexact pair and accepts the exact one.
#guard (do
  let (r, st) ← gcmNew keyK 12 16
  match r with
  | .gcm g =>
      let c := st.heap.length
      let st1 := { st with heap := st.heap ++ [byteCell (List.replicate 40 0), byteCell ivK,
                                               byteCell aadA] }
      let out := GoValue.hslice c [] 0 32 40
      let nonce := GoValue.hslice (c + 1) [] 0 12 12
      let aad := GoValue.hslice (c + 2) [] 0 20 20
      return ((gcmSealSlices g out nonce (.hslice c [] 0 16 40) aad st1).isSome,
              (gcmSealSlices g out nonce (.hslice c [] 1 16 39) aad st1).isSome)
  | _ => none) == some (true, false)

-- Call depth: seven levels run `gcmSeal` on a one-byte plaintext, six stop.
#guard (do
  let (r, st) ← gcmNew keyK 12 16
  match r with
  | .gcm g =>
      let (st1, out, nonce, pt, aad) ← sealSetup g ivK [0x61] aadA .separate st
      match runProg gcmProg 7 "gcmSeal" [out, g, nonce, pt, aad] st1 with
      | .ok _ => some true
      | _ => none
  | _ => none) == some true
#guard (do
  let (r, st) ← gcmNew keyK 12 16
  match r with
  | .gcm g =>
      let (st1, out, nonce, pt, aad) ← sealSetup g ivK [0x61] aadA .separate st
      match runProg gcmProg 6 "gcmSeal" [out, g, nonce, pt, aad] st1 with
      | .error .outOfFuel => some true
      | _ => none
  | _ => none) == some true

-- The helpers: bit reversal of four-bit indices, doubling and adding in the field.
#guard reverseBitsRun 1 == some 8
#guard reverseBitsRun 2 == some 4
#guard doubleRun (0, 0x8000000000000000) == some (0, 0x4000000000000000)
#guard addRun (1, 2) (4, 8) == some (5, 10)
-- With a 12-byte nonce, J0 is the nonce followed by 00000001.
#guard j0Run (List.replicate 16 0) ivK == some (ivK ++ [0, 0, 0, 1])

-- Test case 2's GHASH(H, {}, C) (McGrew and Viega, also computed from SP 800-38D's
-- definitions): H = E(0, 0), the inputs the ciphertext block and the length block.
#guard ghashRun (unhex "66e94bd4ef8a2c3b884cfa59ca342b2e")
    [unhex "0388dace60b6a392f328c2b971b2fe78", unhex "00000000000000000000000000000080"] ==
  some (unhex "f38cbb1ad69223dcc3457ae5b6b0f885")
-- Test case 2's counter-mode step: the counter 2 over sixteen zero bytes gives
-- the ciphertext, and leaves the counter at 3.
#guard (do
  let (r, st) ← gcmNew (List.replicate 16 0) 12 16
  match r with
  | .gcm g => ctrRun g (List.replicate 11 0 ++ [0, 0, 0, 0, 2]) (List.replicate 16 0) st
  | _ => none) ==
  some (unhex "0388dace60b6a392f328c2b971b2fe78", unhex "00000000000000000000000000000003")
-- Test case 6's Y0 = GHASH(H, {}, IV) for its 60-byte nonce.
#guard j0Run (unhex "b83b533708bf535d0aa6e52980d53b78") iv60 ==
  some (unhex "3bab75780a31c059f83d2a44752f9864")
-- A nonce slice of 11 bytes is refused by both slice-level calls.
#guard (do
  let (r, st) ← gcmNew keyK 12 16
  match r with
  | .gcm g =>
      let c := st.heap.length
      let st1 := { st with heap := st.heap ++ [byteCell (List.replicate 32 0), byteCell ivK,
                                               byteCell aadA, byteCell (List.replicate 16 0)] }
      let out := fullSlice c 0
      let aad := fullSlice (c + 2) 20
      let ct := fullSlice (c + 3) 16
      return (((gcmSealSlices g (fullSlice c 32) (fullSlice (c + 1) 12) (fullSlice (c + 3) 16)
                  aad st1).isSome,
                gcmSealSlices g (fullSlice c 32) (fullSlice (c + 1) 11) (fullSlice (c + 3) 16)
                  aad st1),
              ((gcmOpenSlices g out (fullSlice (c + 1) 12) ct aad st1).isSome,
                gcmOpenSlices g out (fullSlice (c + 1) 11) ct aad st1))
  | _ => none) == some ((true, none), (true, none))

/-! ## The read-only list against the linked program -/

-- Every name the GCM package lists as read-only is linked in `gcmProg` to a
-- read-only body (`prog.lookup`, the body a call runs).
#guard Lower.readOnlyLinked Go.Phase1.AesGcm.Src.aesGcmLinkPkg gcmProg

/-- The read-only list of the GCM package (`byteorder.BEUint64`,
    `reverseBits`) names functions that `gcmProg` links to read-only bodies. -/
theorem gcm_readOnlyLinked :
    Lower.readOnlyLinked Go.Phase1.AesGcm.Src.aesGcmLinkPkg gcmProg = true := by
  decide +kernel

end Go.Phase2.GCM
