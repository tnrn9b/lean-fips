/-
  Phase2/XorBytes.lean — `subtle.XORBytes` as a function a program links.

  Go's `XORBytes` (reference/go1.24.7/xor.go) is

      func XORBytes(dst, x, y []byte) int {
          n := min(len(x), len(y))
          if n == 0 { return 0 }
          if n > len(dst) { panic("subtle.XORBytes: dst too short") }
          // arch-specific
          if alias.InexactOverlap(dst[:n], x[:n]) || alias.InexactOverlap(dst[:n], y[:n]) {
              panic("subtle.XORBytes: invalid overlap")
          }
          xorBytes(&dst[0], &x[0], &y[0], n)
          return n
      }

  The overlap test goes through `unsafe.Pointer` and `xorBytes` is, under
  `purego`, a loop over `[]uintptr` made with `unsafe.Slice`; neither is in the
  fragment. This module therefore DECLARES the function: `xorBytesFn` is Go's
  `XORBytes` without the overlap panic and with `xorBytes` written as the byte
  loop its doc comment states, parsed and lowered like any other function.

  PRECONDITION (the doc comment's): "dst and x or y may overlap exactly or not
  at all, otherwise XORBytes may panic." The stand-in agrees with Go on every
  call that meets it, and on a call that does not it does what the byte loop
  does and does not panic. No call in the gcm package can reach it so. The
  three call sites are in reference/go1.24.7/aes/gcm/gcm_generic.go.
  `gcmCounterCryptGeneric` (lines 76, 84) calls it with (out, src, mask[:]):
  `mask` is a fresh local, and `out`, `src` are either the same local slice
  (`tagMask[:]` twice, exact overlap) or the caller's slices, which the harness
  has checked for inexact overlap (as gcm.go lines 80 and 111 do).
  `gcmAuthGeneric` (line 104) is called only on local arrays (`tag[:]` or
  `expectedTag[:]`, `S`, `tagMask`), so it sees no overlap. The theorems about
  the program carry the no-inexact-overlap condition as a hypothesis.

  The reference it is checked against is `Go.Fips140.Subtle.Derived.XORBytes.result`
  (Fips140/SubtleDerived.lean), and the guards below compare the two on go1.24.7's
  own results: the eight `xor` vectors of the generator (tools/gen-gcm-kat.sh),
  six without aliasing and two with `dst` the same slice as `x` or as `y`.

  The declared marker is on `xorBytesFn`; it was on `XORBytes.result`.
  `DECLARED_COUNT` in tools/check-axioms.sh stays 2 and no theorem statement
  names `xorBytesFn`.
-/
import GoFips140Lean.Go.Grammar
import GoFips140Lean.Go.Lower
import GoFips140Lean.Go.Program
import GoFips140Lean.Fips140.SubtleSrc
import GoFips140Lean.Fips140.SubtleDerived

namespace Go.Phase2.XorBytes

open Go

/-! ## The declared function -/

/-- `XORBytes`' head in reference/go1.24.7/xor.go, parsed. -/
def xorBytesSig : Surface.SSig := fromExternal go_sig "func XORBytes(dst, x, y []byte) int"

/-- The body of the declared `XORBytes`, statements separated by `;`: the
    `min` of the two lengths, the empty case, the `dst too short` panic and
    the byte loop. -/
def xorBytesSrc : String :=
  "n := min(len(x), len(y));\nif n == 0 {\n    return 0\n};\nif n > len(dst) {\n    panic(\"subtle.XORBytes: dst too short\")\n};\nfor i := 0; i < n; i++ {\n    dst[i] = x[i] ^ y[i]\n};\nreturn n"

/-- `xorBytesSrc`, parsed into the surface tree. -/
def xorBytesSurface : List Surface.SStmt :=
  fromExternal go "n := min(len(x), len(y));\nif n == 0 {\n    return 0\n};\nif n > len(dst) {\n    panic(\"subtle.XORBytes: dst too short\")\n};\nfor i := 0; i < n; i++ {\n    dst[i] = x[i] ^ y[i]\n};\nreturn n"

-- `xorBytesSrc` is the text `xorBytesSurface` parses (a literal is needed there).
#guard xorBytesSrc == "n := min(len(x), len(y));\nif n == 0 {\n    return 0\n};\nif n > len(dst) {\n    panic(\"subtle.XORBytes: dst too short\")\n};\nfor i := 0; i < n; i++ {\n    dst[i] = x[i] ^ y[i]\n};\nreturn n"

#guard (sigTable [] [xorBytesSig]).isOk

/-- The signature table of the declared function: its own signature. -/
def xorSigTable : SigTable := sigTabled [] [xorBytesSig] (by decide)

#guard (lowerProgFn ({} : Pkg) [] xorSigTable xorBytesSig xorBytesSurface).isOk

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- `subtle.XORBytes`: Go's `XORBytes` under its documented precondition (exact
    overlap or none), translated whole by `Go.loweredProgFn` against an empty
    package. The overlap panic and the arch-specific core are not translated;
    the core is the byte loop of the doc comment.

    -- GOFIPS: declared, not derived. Go's XORBytes under its documented precondition (exact overlap or none); the overlap panic and the arch-specific core are not translated. -/
def xorBytesFn : GoFunc :=
  loweredProgFn ({} : Pkg) [] xorSigTable xorBytesSig xorBytesSurface (by decide +kernel)

#guard (extTable [] [Go.Fips140.Subtle.Src.compareSig, xorBytesSig]).isOk

/-- The package `subtle` as a caller sees it: `ConstantTimeCompare` and
    `XORBytes`. -/
def subtleXorImports : PkgTable :=
  [("subtle", extTabled [] [Go.Fips140.Subtle.Src.compareSig, xorBytesSig] (by decide))]

/-- The package `subtle` for linking: `XORBytes` (declared) and the two
    derived constant-time functions. -/
def subtleXorPkg : GoPackage :=
  { name := "subtle"
  , funcs := [ ("XORBytes", xorBytesFn)
             , ("ConstantTimeCompare", Go.Fips140.Subtle.Src.compareFn)
             , ("ConstantTimeByteEq", Go.Fips140.Subtle.Src.byteEqFn) ] }

/-- `XORBytes` alone, under its own name, for the checks below. -/
def xorProg : Program := [("XORBytes", xorBytesFn)]

/-- The bytes a heap slice names in the state `st`. -/
def xorSliceBytes (st : State) : GoValue → Option (List UInt8)
  | .hslice c path off len _ =>
      (readRange st c path off len).bind fun vs => vs.mapM fun
        | .u8 w => some w
        | _ => none
  | _ => none

/-- A byte array, as a heap cell holds it. -/
def xorCell (b : List UInt8) : GoValue := .arr (b.map .u8)

/-- The heap slice of all of cell `c`, which holds `len` bytes. -/
def xorSlice (c len : Nat) : GoValue := .hslice c [] 0 len len

/-- The state and the arguments of a call: three fresh heap cells for `dst`, `x`
    and `y`, or two (`x`, `y`) with `dst` the same slice as `x` (`some true`)
    or as `y` (`some false`), in which case `dst` is not used. -/
def xorSetup (dst x y : List UInt8) (alias : Option Bool) : State × List GoValue :=
  let st : State := { env := [], store := { arrays := fun _ => #[] }, heap := [] }
  match alias with
  | none =>
      ({ st with heap := [xorCell dst, xorCell x, xorCell y] },
        [xorSlice 0 dst.length, xorSlice 1 x.length, xorSlice 2 y.length])
  | some true =>
      ({ st with heap := [xorCell x, xorCell y] },
        [xorSlice 0 x.length, xorSlice 0 x.length, xorSlice 1 y.length])
  | some false =>
      ({ st with heap := [xorCell x, xorCell y] },
        [xorSlice 1 y.length, xorSlice 0 x.length, xorSlice 1 y.length])

/-- `subtle.XORBytes(dst, x, y)` on `xorProg`: the count it returns and the
    bytes of `dst` afterwards. `none` if the call panics or does not return an
    `int`. -/
def runXor (dst x y : List UInt8) (alias : Option Bool) : Option (Int64 × List UInt8) :=
  match xorSetup dst x y alias with
  | (st, args) =>
      match runProg xorProg 2 "XORBytes" args st, args.head? with
      | .ok (some (.i64 n), st'), some d => (xorSliceBytes st' d).map (n, ·)
      | _, _ => none

/-! ## The harness -/

/-- The value of a hex digit. -/
def hexDigit (c : Char) : Nat := if c.toNat ≥ 97 then c.toNat - 87 else c.toNat - 48

/-- The bytes of a lowercase hex string. -/
def hexBytes (s : String) : List UInt8 :=
  go s.toList
where
  go : List Char → List UInt8
    | a :: b :: r => UInt8.ofNat (hexDigit a * 16 + hexDigit b) :: go r
    | _ => []

/-- The `xor` vectors of go1.24.7 (tools/gen-gcm-kat.sh): `dst` is `dstLen`
    bytes of 0xa5 before the call, or the same slice as `x` (`overlap` = "x") or
    `y` (`overlap` = "y"); the call returns `n` and leaves `dst` = `out`. -/
structure XorVec where
  label : String
  x : String
  y : String
  dstLen : Nat
  overlap : String
  n : Nat
  out : String

def xorVecs : List XorVec := [
  { label := "xor-0", x := "", y := "3d5c7b", dstLen := 3, overlap := "", n := 0, out := "a5a5a5" }
, { label := "xor-1", x := "3d", y := "73", dstLen := 1, overlap := "", n := 1, out := "4e" }
, { label := "xor-16", x := "3d5c7b9ab9d8f71635547392b1d0ef0e", y := "7392b1d0ef0e2d4c6b8aa9c8e7062544", dstLen := 16, overlap := "", n := 16, out := "4ececa4a56d6da5a5ededa5a56d6ca4a" }
, { label := "xor-33", x := "3d5c7b9ab9d8f71635547392b1d0ef0e2d4c6b8aa9c8e70625446382a1c0dffe1d", y := "7392b1d0ef0e2d4c6b8aa9c8e70625446382a1c0dffe1d3c5b7a99b8d7f6153453", dstLen := 33, overlap := "", n := 33, out := "4ececa4a56d6da5a5ededa5a56d6ca4a4ececa4a7636fa3a7e3efa3a7636caca4e" }
, { label := "xor-unequal", x := "3d5c7b9ab9d8f71635547392b1d0ef0e2d4c6b8a", y := "7392b1d0ef0e2d4c6b8aa9c8e70625446382a1c0dffe1d3c5b7a99b8d7f6153453", dstLen := 20, overlap := "", n := 20, out := "4ececa4a56d6da5a5ededa5a56d6ca4a4ececa4a" }
, { label := "xor-dst-longer", x := "3d5c7b9ab9d8f71635547392b1d0ef0e", y := "7392b1d0ef0e2d4c6b8aa9c8e7062544", dstLen := 40, overlap := "", n := 16, out := "4ececa4a56d6da5a5ededa5a56d6ca4aa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5" }
, { label := "xor-dst-is-x", x := "3d5c7b9ab9d8f71635547392b1d0ef0e2d4c6b8aa9c8e70625446382a1c0dffe1d", y := "7392b1d0ef0e2d4c6b8aa9c8e70625446382a1c0dffe1d3c5b7a99b8d7f6153453", dstLen := 33, overlap := "x", n := 33, out := "4ececa4a56d6da5a5ededa5a56d6ca4a4ececa4a7636fa3a7e3efa3a7636caca4e" }
, { label := "xor-dst-is-y", x := "3d5c7b9ab9d8f71635547392b1d0ef0e2d4c6b8aa9c8e70625446382a1c0dffe1d", y := "7392b1d0ef0e2d4c6b8aa9c8e70625446382a1c0dffe1d3c5b7a99b8d7f6153453", dstLen := 33, overlap := "y", n := 33, out := "4ececa4a56d6da5a5ededa5a56d6ca4a4ececa4a7636fa3a7e3efa3a7636caca4e" }
]

/-- A vector's `dst` and aliasing, as `runXor` takes them. -/
def XorVec.dstAlias (v : XorVec) : List UInt8 × Option Bool :=
  match v.overlap with
  | "x" => ([], some true)
  | "y" => ([], some false)
  | _ => (List.replicate v.dstLen 0xa5, none)

/-- go1.24.7's count and bytes, from `runXor`. -/
def XorVec.runOk (v : XorVec) : Bool :=
  runXor v.dstAlias.1 (hexBytes v.x) (hexBytes v.y) v.dstAlias.2
    == some (Int64.ofNat v.n, hexBytes v.out)

/-- The bytes of `dst` before the call, as `XORBytes.result` takes them: the
    bytes of `x` or of `y` for an exact overlap (`dst` is that slice), 0xa5
    otherwise. -/
def XorVec.dstBytes (v : XorVec) : List UInt8 :=
  match v.overlap with
  | "x" => hexBytes v.x
  | "y" => hexBytes v.y
  | _ => List.replicate v.dstLen 0xa5

/-- `XORBytes.result` on the same arrays gives go1.24.7's bytes, the two
    exact-overlap vectors included. -/
def XorVec.resultOk (v : XorVec) : Bool :=
  (Go.Fips140.Subtle.Derived.XORBytes.result v.dstBytes.toArray (hexBytes v.x).toArray
      (hexBytes v.y).toArray (min (hexBytes v.x).length (hexBytes v.y).length)).toList
    == hexBytes v.out

#guard xorVecs.length == 8
#guard xorVecs.all (·.runOk)
#guard (xorVecs.filter (·.overlap != "")).length == 2
#guard xorVecs.all (·.resultOk)
#guard xorVecs.all fun v => v.n == min (hexBytes v.x).length (hexBytes v.y).length

#guard runXor [] [] [2] none = some (0, [])
-- Go panics on `XORBytes(nil, []byte{1}, []byte{2})` (n = 1 > len(dst)): so does this.
#guard runXor [] [1] [2] none = none
#guard runXor [0, 0] [1, 2] [3, 6] none = some (2, [2, 4])

-- A `dst` shorter than `n` stops with the panic Go gives, read from `runProg`
-- (`runXor` gives `none` for a panic).
#guard (match xorSetup [0, 0] [1, 2, 3] [4, 5, 6, 7] none with
  | (st, args) =>
      match runProg xorProg 2 "XORBytes" args st with
      | .error (.msg s) => s == "subtle.XORBytes: dst too short"
      | _ => false)
#guard runXor [0, 0] [1, 2, 3] [4, 5, 6, 7] none = none

end Go.Phase2.XorBytes
