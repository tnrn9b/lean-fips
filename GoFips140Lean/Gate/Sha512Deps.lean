import GoFips140Lean.Go.KernelRfl
import GoFips140Lean.Phase1.BitsSrc
import GoFips140Lean.Phase1.ByteorderSrc
import GoFips140Lean.Phase1.SliceHarness
import GoFips140Lean.Phase2.Indicator

/-! # The calls SHA-512 makes outside its package

crypto/internal/fips140/sha512 at go1.24.7 calls three functions of other
packages:

* `bits.RotateLeft64(x, k)`, as a value, in `blockGeneric`
  (`bits.RotateLeft64(v1, -19)`), from the pinned math/bits/bits.go;
* `byteorder.BEPutUint64(b, v)`, as a statement, in `checkSum`, from the
  pinned internal/byteorder/byteorder.go (sha512.go imports the forwarding
  package crypto/internal/fips140deps/byteorder, whose `BEPutUint64` only
  calls this one; see reference/go1.24.7/README.md);
* `fips140.RecordApproved()`, in `Sum`, DECLARED a no-op on the functional
  state (GoFips140Lean/Phase2/Indicator.lean).

The first two are translated from source, each a link function of its
package (tools/manifest.toml: `bitsRotateLeft64Fn` in
GoFips140Lean/Phase1/BitsSrc.lean, `byteorderBEPutUint64Fn` in
GoFips140Lean/Phase1/ByteorderSrc.lean), and run by the evaluator when a
linked program calls them by their qualified names. No built-in is added to
the evaluator for either: a call runs the lowered Go body itself. This
module gives

* the packages and programs that link them (`bitsPkg`, `bitsProg`,
  `bePkg`, `beProg`) and harnesses that run one call (`rotateLeft64`,
  `bePutUint64`, `bePutUint64Panics`), which Tests/Sha512DepsKAT.lean
  checks against go1.24.7 (tools/gen-sha512-deps-kat.sh);
* `rotateLeft64_source`: for every `x` and `k`, the lowered source returns
  `rotateLeft64Go x k`, Go's formula written over `UInt64` with the
  evaluator's shift rule (a count of 64 or more gives 0);
* `bePutUint64_source`: for every `v` and every contents of an eight-byte
  array `a`, the lowered source called on `a[0:8]` returns normally and
  leaves `a` holding the eight bytes of `v`, most significant first; and
  `bePutUint64_window`: for every `v` and every contents of a ten-byte
  array `a`, called on the nine-byte window `a[1:10]` it writes those bytes
  into `a[1..9)` and leaves `a[0]` and `a[9]` as they were. The array
  lengths, offsets and slice lengths are fixed (the kernel checks each
  statement by evaluation); the word and every byte are arbitrary;
* a miniature caller package `mini`, translated by `Go.lowerProgFn` from Go
  text that calls `bits.RotateLeft64` as a value with negative constant
  counts, `byteorder.BEPutUint64` with that call as an argument, and
  `fips140.RecordApproved()`, with the translations pinned
  (`sigma1_lower_eq`, `put_lower_eq`), the refusals around them guarded, and
  the linked program `miniProg` run against Go's answers.
-/

namespace Go.Gate.Sha512Deps

open Go Go.Phase1.Bits Go.Phase1.Byteorder Go.Phase1.Slices Go.Phase2.Indicator Go.Surface

/-! The translations below are checked by the kernel (`decide +kernel`), as
in Tests/Lower.lean; these instances decide the equalities. -/

local instance : DecidableEq GoFunc := fun a b =>
  match a, b with
  | ⟨p, s⟩, ⟨p', s'⟩ =>
    if h : p = p' ∧ s = s' then isTrue (by obtain ⟨rfl, rfl⟩ := h; rfl)
    else isFalse (by intro e; injection e with e1 e2; exact h ⟨e1, e2⟩)

local instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun a b =>
    match a, b with
    | .ok x, .ok y =>
        if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; injection e with e1; exact h e1)
    | .error x, .error y =>
        if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; injection e with e1; exact h e1)
    | .ok _, .error _ => isFalse (by intro e; cases e)
    | .error _, .ok _ => isFalse (by intro e; cases e)

/-! ## The packages, linked -/

/-- The package `bits`: `RotateLeft64`, translated from the pinned source. -/
def bitsPkg : GoPackage := { name := "bits", funcs := [("RotateLeft64", bitsRotateLeft64Fn)] }

/-- The package `byteorder` with `BEPutUint64`, translated from the pinned
    source. -/
def bePkg : GoPackage := { name := "byteorder", funcs := [("BEPutUint64", byteorderBEPutUint64Fn)] }

/-- `bits` linked on its own. -/
def bitsProg : Program := linkFuncs [bitsPkg]

/-- `byteorder.BEPutUint64` linked on its own. -/
def beProg : Program := linkFuncs [bePkg]

-- Each lowered body: RotateLeft64's three source statements less the
-- folded `const n = 64`; BEPutUint64's nine.
#guard bitsRotateLeft64Fn.params == [("x", .uint64), ("k", .int)]
#guard bitsRotateLeft64Fn.body.length == 2
#guard byteorderBEPutUint64Fn.params == [("b", .slice .byte), ("v", .uint64)]
#guard byteorderBEPutUint64Fn.body.length == 9

/-! ## `bits.RotateLeft64`

    func RotateLeft64(x uint64, k int) uint64 {
        const n = 64
        s := uint(k) & (n - 1)
        return x<<s | x>>(n-s)
    }

lowers to `s := uint64(k) & 63; return x<<s | x>>(64-s)`, the constant
folded and each untyped constant typed by its sibling operand. -/

#guard bitsRotateLeft64Fn.body ==
  [ .define "s" (.bin .and (.conv .uint64 (.var "k")) (.lit 63))
  , .ret (.bin .or (.bin .shl (.var "x") (.var "s"))
                   (.bin .shr (.var "x") (.bin .sub (.lit 64) (.var "s")))) ]

/-- `bits.RotateLeft64(x, k)` run in `prog` (`bitsProg`) from an empty
    state: the word it returns, or `none` unless it returns one normally. -/
def rotateLeft64 (prog : Program) (x : UInt64) (k : Int64) : Option UInt64 :=
  match runSlices prog 1 "bits.RotateLeft64" [] [.val (.u64 x), .val (.i64 k)] with
  | some (some (.u64 r), []) => some r
  | _ => none

/-- Go's `RotateLeft64` formula over `UInt64`, step for step: `s` is
    `uint(k) & 63`, and each shift by a count of 64 or more gives 0, as Go's
    does (`shlVal`, `shrVal`). When `s = 0`, the right shift is by 64 and
    gives 0, so the result is `x`. -/
def rotateLeft64Go (x : UInt64) (k : Int64) : UInt64 :=
  let s := int_to_u64 k &&& UInt64.ofNat 63
  let r := UInt64.ofNat 64 - s
  (if s.toNat ≥ 64 then 0 else x <<< UInt64.ofNat s.toNat) |||
    (if r.toNat ≥ 64 then 0 else x >>> UInt64.ofNat r.toNat)

#guard rotateLeft64 bitsProg 0x0123456789abcdef (-19) = some (rotateLeft64Go 0x0123456789abcdef (-19))
#guard rotateLeft64 bitsProg 0x0123456789abcdef 0 = some 0x0123456789abcdef
#guard rotateLeft64Go 0x0123456789abcdef 0 = 0x0123456789abcdef
#guard rotateLeft64 bitsProg 0x8000000000000001 65 = some (rotateLeft64Go 0x8000000000000001 65)
#guard rotateLeft64 bitsProg 0xffffffffffffffff (-9223372036854775808)
  = some (rotateLeft64Go 0xffffffffffffffff (-9223372036854775808))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl rotateLeft64_source : ∀ (x : UInt64) (k : Int64),
    rotateLeft64 bitsProg x k = some (rotateLeft64Go x k)

/-! ## `byteorder.BEPutUint64`

    func BEPutUint64(b []byte, v uint64) {
        _ = b[7] // early bounds check to guarantee safety of writes below
        b[0] = byte(v >> 56)
        …
        b[7] = byte(v)
    }
-/

/-- `byteorder.BEPutUint64(a[off:off+len], v)` on the array `a`, run in
    `prog` (`beProg`): its bytes after the call, or `none` unless the call
    returns normally. -/
def bePutUint64 (prog : Program) (a : List UInt8) (off len : Nat) (v : UInt64) :
    Option (List UInt8) :=
  match runSlices prog 1 "byteorder.BEPutUint64" [a] [.sl 0 off len, .val (.u64 v)] with
  | some (none, [a']) => some a'
  | _ => none

/-- `byteorder.BEPutUint64(a[off:off+len], v)` panics: it stops abnormally,
    and the same call on an eight-byte window at `off` of `a` padded with
    eight zero bytes returns normally (the control of `slicesPanic`). -/
def bePutUint64Panics (prog : Program) (a : List UInt8) (off len : Nat) (v : UInt64) : Bool :=
  slicesPanic prog 1 "byteorder.BEPutUint64" [a] [.sl 0 off len, .val (.u64 v)]
    [a ++ List.replicate 8 0] [.sl 0 off 8, .val (.u64 v)]

/-- The eight bytes of `v`, most significant first, as Go's `byte(v >> s)`
    gives each. -/
def beBytes (v : UInt64) : List UInt8 :=
  [ u64_to_u8 (v >>> 56), u64_to_u8 (v >>> 48), u64_to_u8 (v >>> 40), u64_to_u8 (v >>> 32)
  , u64_to_u8 (v >>> 24), u64_to_u8 (v >>> 16), u64_to_u8 (v >>> 8), u64_to_u8 v ]

#guard bePutUint64 beProg [0, 0, 0, 0, 0, 0, 0, 0] 0 8 0x0102030405060708 = some [1, 2, 3, 4, 5, 6, 7, 8]
#guard bePutUint64 beProg [0, 0, 0, 0, 0, 0, 0, 0] 0 8 0x0102030405060708 = some (beBytes 0x0102030405060708)
#guard bePutUint64Panics beProg [0, 0, 0, 0] 0 4 1
#guard bePutUint64Panics beProg [0, 0, 0, 0, 0, 0, 0, 0] 0 8 1 = false

-- Arrays whose contents differ from the result in every byte: every write
-- happens, and nothing outside the window is written.
#guard bePutUint64 beProg [170, 170, 170, 170, 170, 170, 170, 170] 0 8 0x0102030405060708
  = some (beBytes 0x0102030405060708)
#guard bePutUint64 beProg [170, 171, 172, 173, 174, 175, 176, 177, 178, 179] 1 9 0x0102030405060708
  = some (170 :: (beBytes 0x0102030405060708 ++ [179]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl bePutUint64_source : ∀ (v : UInt64) (a0 a1 a2 a3 a4 a5 a6 a7 : UInt8),
    bePutUint64 beProg [a0, a1, a2, a3, a4, a5, a6, a7] 0 8 v = some (beBytes v)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl bePutUint64_window : ∀ (v : UInt64) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : UInt8),
    bePutUint64 beProg [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] 1 9 v
      = some (a0 :: (beBytes v ++ [a9]))

/-! ## A caller: `bits.RotateLeft64` as a value, negative constant counts

The package `mini` imports `bits` (its link function `RotateLeft64`),
`byteorder` (`BEPutUint64`) and `fips140` (`RecordApproved`, declared). Its
two functions are written as the hashing path calls the three: `miniSigma1`
is `blockGeneric`'s σ₁ line, and `miniPut` stores a rotated word as
`checkSum` stores its state words, then records the approved service as
`Sum` does. Their text is the generator's (tools/kat/zz_sha512_deps_kat_gen_test.go),
which Tests/Sha512DepsKAT.lean checks against `miniSigma1Src` and
`miniPutSrc`.

A negative constant argument (`-19`) is typed by its parameter: `int`, so
it is `neg (conv int (lit 19))`, which the evaluator computes as Go's `-19`
(`typedArg` in Go/Lower.lean). The call is lifted into a temporary like
any call into another package. -/

def sigSigma1 : SSig := fromExternal go_sig "func miniSigma1(v1 uint64) uint64"
def sigPut : SSig := fromExternal go_sig "func miniPut(b []byte, v uint64)"

/-- The callers' text, as Go prints it. -/
def miniSigma1Src : String :=
  "t1 := bits.RotateLeft64(v1, -19) ^ bits.RotateLeft64(v1, -61) ^ (v1 >> 6);\nreturn t1"
def miniPutSrc : String :=
  "byteorder.BEPutUint64(b, bits.RotateLeft64(v, 8));\nfips140.RecordApproved()"

/-- The same text, parsed. -/
def sigma1Body : List SStmt :=
  fromExternal go "t1 := bits.RotateLeft64(v1, -19) ^ bits.RotateLeft64(v1, -61) ^ (v1 >> 6);\nreturn t1"
def putBody : List SStmt :=
  fromExternal go "byteorder.BEPutUint64(b, bits.RotateLeft64(v, 8));\nfips140.RecordApproved()"

#guard (extTable mathBitsLinkTypeTable [bitsRotateLeft64Sig]).isOk
#guard (extTable internalByteorderLinkTypeTable [byteorderBEPutUint64Sig]).isOk
#guard (sigTable [] [sigSigma1, sigPut]).isOk
#guard (pkgOf [] [sigSigma1, sigPut] []).isOk

/-- The packages `mini` calls into. -/
def miniImports : PkgTable :=
  [ ("bits", extTabled mathBitsLinkTypeTable [bitsRotateLeft64Sig] (by decide))
  , ("byteorder", extTabled internalByteorderLinkTypeTable [byteorderBEPutUint64Sig] (by decide)) ]
  ++ fips140Imports

-- How `mini` sees them.
#guard miniImports = [ ("bits", [("RotateLeft64", ([.uint64, .int], [.uint64]))])
                     , ("byteorder", [("BEPutUint64", ([.slice .byte, .uint64], []))])
                     , ("fips140", [("RecordApproved", ([], []))]) ]

/-- `mini`: its result types, imports and name. -/
def miniPkg : Pkg :=
  (pkgOfd [] [sigSigma1, sigPut] [] (by decide)).withImports miniImports |>.withName "mini"

/-- `mini`'s signature table. -/
def miniSt : SigTable := sigTabled [] [sigSigma1, sigPut] (by decide)

/-- `lowerProgFn` in `mini`. -/
def lp (sig : SSig) (body : List SStmt) : Except Refusal GoFunc :=
  Go.lowerProgFn miniPkg [] miniSt sig body

/-- `lp sig body` refuses with exactly this construct and detail. -/
def lpRefusal (sig : SSig) (body : List SStmt) : Option (String × String) :=
  match lp sig body with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

/-- What `sigma1_lower_eq` pins: each call lifted, left to right, into a
    temporary, its count the `int` constant `-19` or `-61`. -/
def sigma1Fn : GoFunc :=
  { params := [("v1", .uint64)],
    body := [ .callTo (some (.var "%t0")) "bits.RotateLeft64"
                [.var "v1", .neg (.conv .int (.lit 19))]
            , .callTo (some (.var "%t1")) "bits.RotateLeft64"
                [.var "v1", .neg (.conv .int (.lit 61))]
            , .define "t1" (.bin .xor (.bin .xor (.var "%t0") (.var "%t1"))
                                      (.bin .shr (.var "v1") (.lit 6)))
            , .ret (.var "t1") ] }

#guard decide (lp sigSigma1 sigma1Body = .ok sigma1Fn)
theorem sigma1_lower_eq : lp sigSigma1 sigma1Body = .ok sigma1Fn := by
  decide +kernel

/-- What `put_lower_eq` pins: the rotation lifted out of the argument list,
    its count the `int` constant 8, then the two calls as statements. -/
def putFn : GoFunc :=
  { params := [("b", .slice .byte), ("v", .uint64)],
    body := [ .callTo (some (.var "%t0")) "bits.RotateLeft64" [.var "v", .conv .int (.lit 8)]
            , .call "byteorder.BEPutUint64" [.var "b", .var "%t0"]
            , .call "fips140.RecordApproved" [] ] }

#guard decide (lp sigPut putBody = .ok putFn)
theorem put_lower_eq : lp sigPut putBody = .ok putFn := by
  decide +kernel

/-! ### Refusals and the forms beside them

Go types an untyped constant argument by its parameter and refuses one out
of range at compile time; so does the translation. A negative constant for
an unsigned parameter is refused; so is one below the least `int`. The least
`int` itself, `-(1<<63)`, which Go accepts, is refused too, since it is not
the negation of an `int` constant (`typedArg`); the greatest negation,
`-(1<<63 - 1)`, is translated. `-0` is representable at every type and is
translated. -/

#guard lpRefusal sigPut (fromExternal go "byteorder.BEPutUint64(b, -1)")
  = some ("exprStmt", "the constant -1 is out of range for its type (an unsigned type)")
#guard lpRefusal sigSigma1 (fromExternal go "return bits.RotateLeft64(v1, -(1<<64))")
  = some ("exprStmt", "the constant -18446744073709551616 is out of range for its type (or is the type's least value, which is not lowered)")
#guard lpRefusal sigSigma1 (fromExternal go "return bits.RotateLeft64(v1, -(1<<63))")
  = some ("exprStmt", "the constant -9223372036854775808 is out of range for its type (or is the type's least value, which is not lowered)")
#guard lpRefusal sigSigma1 (fromExternal go "return bits.RotateLeft64(v1, 1<<63)")
  = some ("exprStmt", "the constant 9223372036854775808 is out of range for its type")
#guard (match lp sigSigma1 (fromExternal go "return bits.RotateLeft64(v1, -(1<<63 - 1))") with
  | .ok f => f.body.head? == some (.callTo (some (.var "%t0")) "bits.RotateLeft64"
               [.var "v1", .neg (.conv .int (.lit 9223372036854775807))])
  | .error _ => false)
#guard (match lp sigPut (fromExternal go "byteorder.BEPutUint64(b, -0)") with
  | .ok f => f.body == [.call "byteorder.BEPutUint64" [.var "b", .neg (.conv .uint64 (.lit 0))]]
  | .error _ => false)

/-! ### Negated constant arguments at every integer width

A package `w` with one function of each of the eight integer parameter types
(`widths`), called from `callW` with negated constants. At each signed width
the greatest negation `-(2^(w-1) - 1)` is translated, and the least value
`-2^(w-1)` and anything below it are refused; at each unsigned width `-0` is
translated and `-1` refused. -/

def sigW : SSig :=
  fromExternal go_sig "func widths(a int8, b int32, c uint32, d byte, e uint8, f int64, g int, h uint64)"
def sigCallW : SSig := fromExternal go_sig "func callW()"

#guard (sigTable [] [sigW, sigCallW]).isOk
#guard (pkgOf [] [sigW, sigCallW] []).isOk

/-- `callW`'s body translated in the package `w`. -/
def lw (body : List SStmt) : Except Refusal GoFunc :=
  Go.lowerProgFn ((pkgOfd [] [sigW, sigCallW] [] (by decide)).withName "w") []
    (sigTabled [] [sigW, sigCallW] (by decide)) sigCallW body

/-- `lw body`'s refusal detail, or `none` when it translates. -/
def lwRefusal (body : List SStmt) : Option String :=
  match lw body with
  | .error r => some r.detail
  | .ok _ => none

-- Every boundary accepted: each argument `neg (conv T (lit n))`.
#guard (match lw (fromExternal go "widths(-127, -2147483647, -0, -0, -0, -9223372036854775807, -9223372036854775807, -0)") with
  | .ok f => f.body == [.call "w.widths"
      [ .neg (.conv .int8 (.lit 127)), .neg (.conv .int32 (.lit 2147483647))
      , .neg (.conv .uint32 (.lit 0)), .neg (.conv .byte (.lit 0)), .neg (.conv .uint8 (.lit 0))
      , .neg (.conv .int64 (.lit 9223372036854775807)), .neg (.conv .int (.lit 9223372036854775807))
      , .neg (.conv .uint64 (.lit 0)) ]]
  | .error _ => false)
-- What the evaluator gives the accepted forms: Go's values.
#guard evalExpr (heapState []) (.neg (.conv .int8 (.lit 127))) == some (.i8 (-127))
#guard evalExpr (heapState []) (.neg (.conv .int32 (.lit 2147483647))) == some (.i32 (-2147483647))
#guard evalExpr (heapState []) (.neg (.conv .uint32 (.lit 0))) == some (.u32 0)
#guard evalExpr (heapState []) (.neg (.conv .byte (.lit 0))) == some (.u8 0)
#guard evalExpr (heapState []) (.neg (.conv .int (.lit 9223372036854775807)))
  == some (.i64 (-9223372036854775807))
-- int8: the least value and below refused.
#guard lwRefusal (fromExternal go "widths(-128, 0, 0, 0, 0, 0, 0, 0)")
  = some "the constant -128 is out of range for its type (or is the type's least value, which is not lowered)"
#guard lwRefusal (fromExternal go "widths(-129, 0, 0, 0, 0, 0, 0, 0)")
  = some "the constant -129 is out of range for its type (or is the type's least value, which is not lowered)"
-- int32.
#guard lwRefusal (fromExternal go "widths(0, -2147483648, 0, 0, 0, 0, 0, 0)")
  = some "the constant -2147483648 is out of range for its type (or is the type's least value, which is not lowered)"
#guard lwRefusal (fromExternal go "widths(0, -2147483649, 0, 0, 0, 0, 0, 0)")
  = some "the constant -2147483649 is out of range for its type (or is the type's least value, which is not lowered)"
-- uint32, byte, uint8 and uint64: any negative constant refused.
#guard lwRefusal (fromExternal go "widths(0, 0, -1, 0, 0, 0, 0, 0)")
  = some "the constant -1 is out of range for its type (an unsigned type)"
#guard lwRefusal (fromExternal go "widths(0, 0, 0, -1, 0, 0, 0, 0)")
  = some "the constant -1 is out of range for its type (an unsigned type)"
#guard lwRefusal (fromExternal go "widths(0, 0, 0, 0, -255, 0, 0, 0)")
  = some "the constant -255 is out of range for its type (an unsigned type)"
#guard lwRefusal (fromExternal go "widths(0, 0, 0, 0, 0, 0, 0, -1)")
  = some "the constant -1 is out of range for its type (an unsigned type)"
-- int64 and int: the least value and below refused.
#guard lwRefusal (fromExternal go "widths(0, 0, 0, 0, 0, -9223372036854775808, 0, 0)")
  = some "the constant -9223372036854775808 is out of range for its type (or is the type's least value, which is not lowered)"
#guard lwRefusal (fromExternal go "widths(0, 0, 0, 0, 0, -9223372036854775809, 0, 0)")
  = some "the constant -9223372036854775809 is out of range for its type (or is the type's least value, which is not lowered)"
#guard lwRefusal (fromExternal go "widths(0, 0, 0, 0, 0, 0, -9223372036854775808, 0)")
  = some "the constant -9223372036854775808 is out of range for its type (or is the type's least value, which is not lowered)"
#guard lwRefusal (fromExternal go "widths(0, 0, 0, 0, 0, 0, -9223372036854775809, 0)")
  = some "the constant -9223372036854775809 is out of range for its type (or is the type's least value, which is not lowered)"

-- `x, y = bits.F(…)` stays the tuple assignment in a package that imports
-- `bits`; `bits.F` that the package table does not hold, used as a value,
-- is refused by name.
#guard (match lp sigSigma1 (fromExternal go "x, y := bits.Add64(v1, 1, 0);\nreturn x + y") with
  | .ok f => f.body.any fun s => match s with | .tuple _ .add64 _ => true | _ => false
  | .error _ => false)
#guard lpRefusal sigSigma1 (fromExternal go "return bits.Add64(v1, 1, 0)")
  = some ("call", "bits.Add64, which the package table does not hold")

-- In a package that does not import `bits`, `bits.F` as a value is refused
-- as before.
#guard (match Go.lowerProgFn ((pkgOfd [] [sigSigma1, sigPut] [] (by decide)).withName "mini") []
      miniSt sigSigma1 sigma1Body with
  | .error r => (r.construct, r.detail)
      == ("call", "bits.RotateLeft64 in expression position (want `x, y = bits.RotateLeft64(…)`)")
  | .ok _ => false)

/-! ### Linked and run -/

/-- The program: `mini`, `bits`, `byteorder` and `fips140`. -/
def miniProg : Program :=
  linkFuncs [ { name := "mini", funcs := [("miniSigma1", sigma1Fn), ("miniPut", putFn)] }
            , bitsPkg, bePkg, fips140Pkg ]

/-- `mini.miniSigma1(v)` run in `prog` (`miniProg`). -/
def miniSigma1Run (prog : Program) (v : UInt64) : Option UInt64 :=
  match runSlices prog 2 "mini.miniSigma1" [] [.val (.u64 v)] with
  | some (some (.u64 r), []) => some r
  | _ => none

/-- `mini.miniPut(a[off:off+len], v)` on the array `a`, run in `prog`
    (`miniProg`): its bytes after the call. -/
def miniPutRun (prog : Program) (a : List UInt8) (off len : Nat) (v : UInt64) :
    Option (List UInt8) :=
  match runSlices prog 2 "mini.miniPut" [a] [.sl 0 off len, .val (.u64 v)] with
  | some (none, [a']) => some a'
  | _ => none

#guard miniSigma1Run miniProg 0x0123456789abcdef
  = some (rotateLeft64Go 0x0123456789abcdef (-19) ^^^ rotateLeft64Go 0x0123456789abcdef (-61)
          ^^^ ((0x0123456789abcdef : UInt64) >>> 6))
#guard miniPutRun miniProg [0, 0, 0, 0, 0, 0, 0, 0] 0 8 0x0102030405060708
  = some [2, 3, 4, 5, 6, 7, 8, 1]
-- One unit of call fuel is not enough for a call that calls again: no result.
#guard (runSlices miniProg 1 "mini.miniSigma1" [] [.val (.u64 1)]).isNone

end Go.Gate.Sha512Deps
