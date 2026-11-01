/-
  Phase1/NistecFiatProg.lean — the fiat functions of each curve as a program.

  One `Go.Program` per curve, assembled from the whole-function translations
  `<prefix>Fn` in GoFips140Lean/Phase1/NistecFiatSrc.lean: every function of
  the curve's `<curve>_fiat64.go` and the five Element methods `Add`, `Sub`,
  `Mul`, `Square` and `Select` of `<curve>.go`. Methods are keyed
  `"P256Element.Add"`, functions by their Go name, as `Go.Program` keys them.
  Nothing here is translated or written by hand except the table itself.

  `runElement` runs one Element method the way Go code in the package calls
  it: the receiver and the operands are `Element` variables in the caller's
  frame, each a struct with the one field `x`, and the method gets pointers
  to them. Tests/FiatKAT.lean checks it against values computed by the Go
  code itself.
-/
import GoFips140Lean.Go.Program
import GoFips140Lean.Phase1.NistecFiatSrc

namespace Go.Phase1.NistecFiat

open Go Go.Phase1.NistecFiat.Src

/-- P-224: the five Element methods of p224.go and every function of
    p224_fiat64.go. -/
def p224Prog : Program :=
  [ ("P224Element.Add", p224ElementAddFn)
  , ("P224Element.Sub", p224ElementSubFn)
  , ("P224Element.Mul", p224ElementMulFn)
  , ("P224Element.Square", p224ElementSquareFn)
  , ("P224Element.Select", p224ElementSelectFn)
  , ("p224CmovznzU64", p224CmovznzU64Fn)
  , ("p224Mul", p224MulFn)
  , ("p224Square", p224SquareFn)
  , ("p224Add", p224AddFn)
  , ("p224Sub", p224SubFn)
  , ("p224SetOne", p224SetOneFn)
  , ("p224FromMontgomery", p224FromMontgomeryFn)
  , ("p224ToMontgomery", p224ToMontgomeryFn)
  , ("p224Selectznz", p224SelectznzFn)
  , ("p224ToBytes", p224ToBytesFn)
  , ("p224FromBytes", p224FromBytesFn) ]

/-- P-256: the five Element methods of p256.go and every function of
    p256_fiat64.go. -/
def p256Prog : Program :=
  [ ("P256Element.Add", p256ElementAddFn)
  , ("P256Element.Sub", p256ElementSubFn)
  , ("P256Element.Mul", p256ElementMulFn)
  , ("P256Element.Square", p256ElementSquareFn)
  , ("P256Element.Select", p256ElementSelectFn)
  , ("p256CmovznzU64", p256CmovznzU64Fn)
  , ("p256Mul", p256MulFn)
  , ("p256Square", p256SquareFn)
  , ("p256Add", p256AddFn)
  , ("p256Sub", p256SubFn)
  , ("p256SetOne", p256SetOneFn)
  , ("p256FromMontgomery", p256FromMontgomeryFn)
  , ("p256ToMontgomery", p256ToMontgomeryFn)
  , ("p256Selectznz", p256SelectznzFn)
  , ("p256ToBytes", p256ToBytesFn)
  , ("p256FromBytes", p256FromBytesFn) ]

/-- P-384: the five Element methods of p384.go and every function of
    p384_fiat64.go. -/
def p384Prog : Program :=
  [ ("P384Element.Add", p384ElementAddFn)
  , ("P384Element.Sub", p384ElementSubFn)
  , ("P384Element.Mul", p384ElementMulFn)
  , ("P384Element.Square", p384ElementSquareFn)
  , ("P384Element.Select", p384ElementSelectFn)
  , ("p384CmovznzU64", p384CmovznzU64Fn)
  , ("p384Mul", p384MulFn)
  , ("p384Square", p384SquareFn)
  , ("p384Add", p384AddFn)
  , ("p384Sub", p384SubFn)
  , ("p384SetOne", p384SetOneFn)
  , ("p384FromMontgomery", p384FromMontgomeryFn)
  , ("p384ToMontgomery", p384ToMontgomeryFn)
  , ("p384Selectznz", p384SelectznzFn)
  , ("p384ToBytes", p384ToBytesFn)
  , ("p384FromBytes", p384FromBytesFn) ]

/-- P-521: the five Element methods of p521.go and every function of
    p521_fiat64.go. -/
def p521Prog : Program :=
  [ ("P521Element.Add", p521ElementAddFn)
  , ("P521Element.Sub", p521ElementSubFn)
  , ("P521Element.Mul", p521ElementMulFn)
  , ("P521Element.Square", p521ElementSquareFn)
  , ("P521Element.Select", p521ElementSelectFn)
  , ("p521CmovznzU64", p521CmovznzU64Fn)
  , ("p521Mul", p521MulFn)
  , ("p521Square", p521SquareFn)
  , ("p521Add", p521AddFn)
  , ("p521Sub", p521SubFn)
  , ("p521SetOne", p521SetOneFn)
  , ("p521FromMontgomery", p521FromMontgomeryFn)
  , ("p521ToMontgomery", p521ToMontgomeryFn)
  , ("p521Selectznz", p521SelectznzFn)
  , ("p521ToBytes", p521ToBytesFn)
  , ("p521FromBytes", p521FromBytesFn) ]

-- Each table names 16 distinct functions: none is shadowed by an earlier
-- entry of the same name.
#guard [p224Prog, p256Prog, p384Prog, p521Prog].all fun prog =>
  prog.length == 16 && allDistinct (prog.map Prod.fst)

/-! ## The linked programs

  The link functions of each curve (the section "Linked functions" of
  GoFips140Lean/Phase1/NistecFiatSrc.lean): `One`, `Set`, `Equal`, `Bytes`
  and `bytes` of the Element type and `<curve>InvertEndianness`, translated
  by `Go.lowerProgFn` with the fiat names unqualified. Each linked program is
  the curve's table above, these six, and the package `subtle`, whose
  functions linking qualifies (`subtle.ConstantTimeCompare`), as `Equal`
  calls them. The tables above are unchanged. -/

open Go.Fips140.Subtle.Src in
/-- The package `subtle` as the fiat code links it: `ConstantTimeCompare` and
    its callee `ConstantTimeByteEq`, translated from source by
    `Go.lowerProgFn` under the package name `subtle`. -/
def fiatSubtlePkg : GoPackage :=
  { name := "subtle",
    funcs := [("ConstantTimeCompare", compareFn), ("ConstantTimeByteEq", byteEqFn)] }

/-- P-224's linked program. -/
def p224LinkProg : Program :=
  p224Prog ++
  [ ("P224Element.One", p224ElementOneFn)
  , ("P224Element.Equal", p224ElementEqualFn)
  , ("P224Element.Set", p224ElementSetFn)
  , ("P224Element.Bytes", p224ElementBytesFn)
  , ("P224Element.bytes", p224ElementBytes2Fn)
  , ("p224InvertEndianness", p224InvertEndiannessFn) ] ++
  linkFuncs [fiatSubtlePkg]

/-- P-256's linked program. -/
def p256LinkProg : Program :=
  p256Prog ++
  [ ("P256Element.One", p256ElementOneFn)
  , ("P256Element.Equal", p256ElementEqualFn)
  , ("P256Element.Set", p256ElementSetFn)
  , ("P256Element.Bytes", p256ElementBytesFn)
  , ("P256Element.bytes", p256ElementBytes2Fn)
  , ("p256InvertEndianness", p256InvertEndiannessFn) ] ++
  linkFuncs [fiatSubtlePkg]

/-- P-384's linked program. -/
def p384LinkProg : Program :=
  p384Prog ++
  [ ("P384Element.One", p384ElementOneFn)
  , ("P384Element.Equal", p384ElementEqualFn)
  , ("P384Element.Set", p384ElementSetFn)
  , ("P384Element.Bytes", p384ElementBytesFn)
  , ("P384Element.bytes", p384ElementBytes2Fn)
  , ("p384InvertEndianness", p384InvertEndiannessFn) ] ++
  linkFuncs [fiatSubtlePkg]

/-- P-521's linked program. -/
def p521LinkProg : Program :=
  p521Prog ++
  [ ("P521Element.One", p521ElementOneFn)
  , ("P521Element.Equal", p521ElementEqualFn)
  , ("P521Element.Set", p521ElementSetFn)
  , ("P521Element.Bytes", p521ElementBytesFn)
  , ("P521Element.bytes", p521ElementBytes2Fn)
  , ("p521InvertEndianness", p521InvertEndiannessFn) ] ++
  linkFuncs [fiatSubtlePkg]

-- Every key of each linked program is distinct, so `Program.lookup` finds the
-- one function of that name.
#guard [p224LinkProg, p256LinkProg, p384LinkProg, p521LinkProg].all fun prog =>
  prog.length == 24 && allDistinct (prog.map Prod.fst)

-- No fiat type name is the name of a linked package. A method call `x.m(…)`
-- is keyed by the receiver's type name, `T.m`, and a call into a package by
-- `p.F`; were a type named `subtle`, a method of it could resolve to a
-- function of the package `subtle`.
#guard Go.Phase1.NistecFiat.Src.nistecFiatTypeTable.all fun (n, _) => n != fiatSubtlePkg.name

/-- The call depth an Element method needs, plus one spare level: the method
    itself, the fiat function it calls, and `<curve>CmovznzU64`, which that
    function calls. -/
def fiatFuel : Nat := 4

/-- The name of the caller's variable holding operand `i`. At most four
    operands are used (`Select`'s receiver and two arguments being the most). -/
def operandVar : Nat → String
  | 0 => "v0"
  | 1 => "v1"
  | 2 => "v2"
  | _ => "v3"

/-- An Element holding the limbs `v`: Go's `P256Element{x}`, a struct whose one
    field `x` is the `[n]uint64` array. -/
def elementValue {n : Nat} (v : Vector UInt64 n) : GoValue :=
  .strct [("x", .arr (v.toList.map .u64))]

/-- The limbs of an Element value of `n` limbs, or `none` if the value is not
    one. -/
def limbsOf? (n : Nat) : GoValue → Option (Vector UInt64 n)
  | .strct [("x", .arr es)] => do
      let ws ← es.mapM fun
        | .u64 w => some w
        | _ => none
      if h : ws.length = n then some ⟨ws.toArray, by simp [h]⟩ else none
  | _ => none

/-- The caller's frame: operand `i` in the variable `operandVar (start + i)`. -/
def harnessEnv {n : Nat} : Nat → List (Vector UInt64 n) → List (String × GoValue)
  | _, [] => []
  | i, v :: vs => (operandVar i, elementValue v) :: harnessEnv (i + 1) vs

/-- Run the Element method `method` of `prog` on the operands `vals`, held in
    the caller's frame (frame 0) as Element variables. `refs` gives, for the
    receiver and then each pointer argument in turn, the index in `vals` of
    the operand it points to; so `e.Mul(e, e)` is `vals = [e]`, `refs = [0, 0,
    0]`. `extra` follows the pointer arguments (`Select`'s `cond`, an
    `.i64`).

    The result is the receiver's limbs after the call. It is `none` unless the
    call returns normally, with fuel `fiatFuel`, and returns the receiver
    pointer itself, as each of the five methods does (`return e`). -/
def runElementAt {n : Nat} (prog : Program) (method : String) (vals : List (Vector UInt64 n))
    (refs : List Nat) (extra : List GoValue := []) : Option (Vector UInt64 n) :=
  match refs with
  | [] => none
  | r :: _ =>
    if vals.length > 4 then none
    else
      let st : State := { env := harnessEnv 0 vals, store := { arrays := fun _ => #[] } }
      let args := refs.map (fun i => GoValue.ptr ⟨0, operandVar i, []⟩) ++ extra
      match runProg prog fiatFuel method args st with
      | .ok (some (.ptr ⟨0, x, []⟩), st') =>
          if x = operandVar r then (st'.env.lookup x).bind (limbsOf? n) else none
      | _ => none

/-- `recv.method(args…, extra…)` with distinct operands: `recv` and each of
    `args` in its own variable. The receiver's limbs after the call; see
    `runElementAt`. -/
def runElement {n : Nat} (prog : Program) (method : String) (recv : Vector UInt64 n)
    (args : List (Vector UInt64 n)) (extra : List GoValue := []) : Option (Vector UInt64 n) :=
  runElementAt prog method (recv :: args) (List.range (args.length + 1)) extra

/-! ## Plain fiat functions

  A fiat function such as `p256FromMontgomery(out1, arg1)` or
  `p256ToBytes(out1 *[32]uint8, arg1 *[4]uint64)` takes pointers to arrays:
  the output first, then the inputs. `runFiat` holds each in its own array
  variable of the caller's frame and passes pointers to them, in order. -/

/-- A `[n]uint64` array value (a field element's limbs, either domain). -/
def limbsArg (v : List UInt64) : GoValue := .arr (v.map .u64)

/-- A `[n]uint8` array value (a field element's bytes). -/
def bytesArg (v : List UInt8) : GoValue := .arr (v.map .u8)

/-- The name of the caller's variable holding pointer argument `i`: the
    output is `i = 0`. -/
def fiatVar : Nat → String
  | 0 => "o"
  | 1 => "a1"
  | 2 => "a2"
  | _ => "a3"

/-- The caller's frame, from position `i` on: the `k`-th value in
    `fiatVar (i + k)`. -/
def fiatEnv : Nat → List GoValue → List (String × GoValue)
  | _, [] => []
  | i, v :: vs => (fiatVar i, v) :: fiatEnv (i + 1) vs

/-- Run `f(&o, &a1, …)` from `prog` with fuel `fiatFuel`, the output `out`
    and the inputs `args` held in the caller's frame (frame 0). The value of
    the output variable after the call, or `none` unless the call returns
    normally. -/
def runFiat (prog : Program) (f : String) (out : GoValue) (args : List GoValue) :
    Option GoValue :=
  if args.length > 3 then none
  else
    let vals := out :: args
    let st : State := { env := fiatEnv 0 vals, store := { arrays := fun _ => #[] } }
    let ptrs := (List.range vals.length).map fun i => GoValue.ptr ⟨0, fiatVar i, []⟩
    match runProg prog fiatFuel f ptrs st with
    | .ok (_, st') => st'.env.lookup "o"
    | .error _ => none

/-- The elements of a `[n]uint64` array value. -/
def u64s? : GoValue → Option (List UInt64)
  | .arr es => es.mapM fun
      | .u64 w => some w
      | _ => none
  | _ => none

/-- The elements of a `[n]uint8` array value. -/
def u8s? : GoValue → Option (List UInt8)
  | .arr es => es.mapM fun
      | .u8 w => some w
      | _ => none
  | _ => none

/-- `runFiat` for a function whose output is limbs. -/
def runFiatLimbs (prog : Program) (f : String) (out : GoValue) (args : List GoValue) :
    Option (List UInt64) :=
  (runFiat prog f out args).bind u64s?

/-- `runFiat` for a function whose output is bytes. -/
def runFiatBytes (prog : Program) (f : String) (out : GoValue) (args : List GoValue) :
    Option (List UInt8) :=
  (runFiat prog f out args).bind u8s?

end Go.Phase1.NistecFiat
