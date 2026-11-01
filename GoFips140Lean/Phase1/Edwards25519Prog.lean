/-
  Phase1/Edwards25519Prog.lean — the edwards25519 field and scalar as programs.

  Two `Go.Program`s, assembled from the whole-function translations
  `<prefix>Fn`:

  * `edFieldProg`, from GoFips140Lean/Phase1/Edwards25519FieldSrc.lean: the
    whole functions of package `edwards25519/field`, with its package
    variables `edFieldGlobals` (`feZero` and `feOne`);
  * `edScalarProg`, from GoFips140Lean/Phase1/Edwards25519Src.lean: the
    `Scalar` methods, `NewScalar` and the fiat functions of `scalar_fiat.go`
    that they reach. The package has no variables these use, so
    `edScalarGlobals` is empty.

  Methods are keyed `"Element.Add"` and `"Scalar.Add"`, functions by their Go
  name, as `Go.Program` keys them. Nothing here is translated or written by
  hand except the tables, the harness, and `negateTwiceFn`, a two-call caller
  written by hand (not translated) for the package-variable test.

  The harness, `runIn`, runs one function of a program the way Go code in
  the package calls it: the operands are variables of the caller's frame
  (frame 0), and each argument is either a pointer to one of them or a plain
  value. The package variables are allocated first, by `Go.runProgWith`.
  `runField` and `runScalar` are the method forms: the receiver and the
  operands are `Element` (or `Scalar`) variables, the method gets pointers to
  them, and the receiver is read back after the call. Tests/Ed25519KAT.lean
  checks them against values computed by the Go code itself.
-/
import GoFips140Lean.Go.Program
import GoFips140Lean.Phase1.Edwards25519FieldSrc
import GoFips140Lean.Phase1.Edwards25519Src

namespace Go.Phase1.Edwards25519

open Go

/-! ## The programs -/

open Go.Phase1.Edwards25519Field.Src in
/-- The whole functions of `edwards25519/field`: every in-scope function of
    fe.go, fe_amd64_noasm.go, fe_arm64_noasm.go and fe_generic.go, and
    `Pow22523`. -/
def edFieldProg : Program :=
  [ ("Element.Zero", elementZeroFn)
  , ("Element.One", elementOneFn)
  , ("Element.reduce", elementReduceFn)
  , ("Element.Add", elementAddFn)
  , ("Element.Subtract", elementSubtractFn)
  , ("Element.Negate", elementNegateFn)
  , ("Element.Invert", elementInvertFn)
  , ("Element.Set", elementSetFn)
  , ("mask64Bits", mask64BitsFn)
  , ("Element.Select", elementSelectFn)
  , ("Element.Swap", elementSwapFn)
  , ("Element.Multiply", elementMultiplyFn)
  , ("Element.Square", elementSquareFn)
  , ("Element.Mult32", elementMult32Fn)
  , ("mul51", mul51Fn)
  , ("Element.Pow22523", elementPow22523Fn)
  , ("feMul", feMulFn)
  , ("feSquare", feSquareFn)
  , ("Element.carryPropagate", elementCarryPropagateFn)
  , ("mul64", mul64Fn)
  , ("addMul64", addMul64Fn)
  , ("shiftRightBy51", shiftRightBy51Fn)
  , ("feMulGeneric", feMulGenericFn)
  , ("feSquareGeneric", feSquareGenericFn)
  , ("Element.carryPropagateGeneric", elementCarryPropagateGenericFn) ]

open Go.Phase1.Edwards25519Field.Src in
/-- The package variables of `edwards25519/field` that the whole functions
    use, `feZero` and `feOne`, with their initialisers. -/
def edFieldGlobals : List (String × GoExpr) := edwards25519FieldGlobals

/-! ## The linked field program

  The link functions of `edwards25519/field` (the section "Linked
  functions" of GoFips140Lean/Phase1/Edwards25519FieldSrc.lean): `Equal`,
  `IsNegative`, `Absolute` and `SqrtRatio`, with the encoders `Bytes` and
  `bytes`, translated by `Go.lowerProgFn` with the field's names unqualified.
  The linked program is `edFieldProg`, these six, and the packages
  `byteorder` and `subtle`, whose functions linking qualifies, as `bytes` and
  `Equal` call them. `edFieldProg` and `edFieldGlobals` are unchanged. -/

open Go.Phase1.Byteorder in
/-- The package `byteorder` as the field links it: `LEPutUint64` of
    internal/byteorder, which the forwarding package
    crypto/internal/fips140deps/byteorder that fe.go imports calls. -/
def edByteorderPkg : GoPackage :=
  { name := "byteorder", funcs := [("LEPutUint64", byteorderLEPutUint64Fn)] }

open Go.Fips140.Subtle.Src in
/-- The package `subtle`: `ConstantTimeCompare` and its callee
    `ConstantTimeByteEq`. -/
def edSubtlePkg : GoPackage :=
  { name := "subtle",
    funcs := [("ConstantTimeCompare", compareFn), ("ConstantTimeByteEq", byteEqFn)] }

open Go.Phase1.Edwards25519Field.Src in
/-- The linked field program. -/
def edFieldLinkProg : Program :=
  edFieldProg ++
  [ ("Element.Bytes", elementBytesFn)
  , ("Element.bytes", elementBytes2Fn)
  , ("Element.Equal", elementEqualFn)
  , ("Element.IsNegative", elementIsNegativeFn)
  , ("Element.Absolute", elementAbsoluteFn)
  , ("Element.SqrtRatio", elementSqrtRatioFn) ] ++
  linkFuncs [edByteorderPkg, edSubtlePkg]

open Go.Phase1.Edwards25519Field.Src in
/-- The linked field program's package variables: the field's, those its
    link functions use as well (`sqrtM1`), unqualified; `byteorder` and
    `subtle` have none. -/
def edFieldLinkGlobals : List (String × GoExpr) :=
  edwards25519FieldLinkGlobals ++ linkGlobals [edByteorderPkg, edSubtlePkg]

-- Every key of the linked program is distinct, so `Program.lookup` finds the
-- one function of that name, and so is every package variable.
#guard edFieldLinkProg.length == 34 && allDistinct (edFieldLinkProg.map Prod.fst)
#guard allDistinct (edFieldLinkGlobals.map Prod.fst)

-- No field type name is the name of a linked package. A method call `x.m(…)`
-- is keyed by the receiver's type name, `T.m`, and a call into a package by
-- `p.F`; were a type named `subtle` or `byteorder`, a method of it could
-- resolve to a function of that package.
#guard Go.Phase1.Edwards25519Field.Src.edwards25519FieldTypeTable.all fun (n, _) =>
  n != edByteorderPkg.name && n != edSubtlePkg.name

open Go.Phase1.Edwards25519.Src in
/-- The whole functions of `edwards25519` for the scalar: `NewScalar`, the
    `Scalar` methods of scalar.go in scope, and the fiat functions of
    scalar_fiat.go. -/
def edScalarProg : Program :=
  [ ("NewScalar", newScalarFn)
  , ("Scalar.MultiplyAdd", scalarMultiplyAddFn)
  , ("Scalar.Add", scalarAddFn)
  , ("Scalar.Subtract", scalarSubtractFn)
  , ("Scalar.Negate", scalarNegateFn)
  , ("Scalar.Multiply", scalarMultiplyFn)
  , ("Scalar.Set", scalarSetFn)
  , ("Scalar.Equal", scalarEqualFn)
  , ("fiatScalarCmovznzU64", fiatScalarCmovznzU64Fn)
  , ("fiatScalarMul", fiatScalarMulFn)
  , ("fiatScalarAdd", fiatScalarAddFn)
  , ("fiatScalarSub", fiatScalarSubFn)
  , ("fiatScalarOpp", fiatScalarOppFn)
  , ("fiatScalarNonzero", fiatScalarNonzeroFn)
  , ("fiatScalarFromMontgomery", fiatScalarFromMontgomeryFn)
  , ("fiatScalarToMontgomery", fiatScalarToMontgomeryFn)
  , ("fiatScalarToBytes", fiatScalarToBytesFn)
  , ("fiatScalarFromBytes", fiatScalarFromBytesFn) ]

open Go.Phase1.Edwards25519.Src in
/-- The package variables the scalar functions use: none. -/
def edScalarGlobals : List (String × GoExpr) := edwards25519Globals

-- Each table names distinct functions, so no entry is shadowed by an earlier
-- one of the same name, and the scalar functions use no package variable.
#guard edFieldProg.length == 25 && allDistinct (edFieldProg.map Prod.fst)
#guard edScalarProg.length == 18 && allDistinct (edScalarProg.map Prod.fst)
#guard edFieldGlobals.map Prod.fst == ["feZero", "feOne"]
#guard edScalarGlobals.isEmpty

/-! ## Fuel

  Fuel bounds the call depth (see `Go.callWith`). The deepest chain of calls
  in either program is six calls long, counting the call the harness makes:

    `Invert` or `Pow22523` → `Square` → `feSquare` → `feSquareGeneric` →
    `carryPropagate` → `carryPropagateGeneric`

  and the same through `Multiply` → `feMul` → `feMulGeneric`. Every other
  chain is shorter: `Negate` → `Subtract` → `carryPropagate` →
  `carryPropagateGeneric` is four, and `MultiplyAdd` → `Add` →
  `fiatScalarAdd` → `fiatScalarCmovznzU64` is four. The checks after the
  harness below measure it: six is enough for `Invert` and `Pow22523` and
  five runs out, and four is enough for `MultiplyAdd` and three runs out.
  `edFuel` is the deepest, six, plus one spare level. -/

/-- The call depth the deepest function needs, six, plus one spare level. -/
def edFuel : Nat := 7

/-! ## The harness -/

/-- An argument of the harness's call: a pointer to operand `i` (a variable
    of the caller's frame), or a plain value. -/
inductive Arg where
  | ref (i : Nat)
  | val (v : GoValue)

/-- The name of the caller's variable holding operand `i`. -/
def opVar (i : Nat) : String := "v" ++ toString i

/-- The caller's frame: operand `i` in the variable `opVar i`. -/
def opEnv (vals : List GoValue) : List (String × GoValue) :=
  (List.range vals.length).zip vals |>.map fun (i, v) => (opVar i, v)

/-- The argument value an `Arg` passes. -/
def Arg.value : Arg → GoValue
  | .ref i => .ptr ⟨0, opVar i, []⟩
  | .val v => v

/-- What a call left behind: the value it returned, if any, each operand's
    value after it, and the heap. -/
structure Outcome where
  ret : Option GoValue
  vars : List GoValue
  heap : List GoValue

/-- Run function `f` of `prog`, with the package variables `globals`, on the
    arguments `args`, from a caller's frame (frame 0) that holds the operands
    `vals`. `none` unless the call returns normally within `fuel`. -/
def runIn (globals : List (String × GoExpr)) (prog : Program) (f : String)
    (vals : List GoValue) (args : List Arg) (fuel : Nat := edFuel) : Option Outcome :=
  let st : State := { env := opEnv vals, store := { arrays := fun _ => #[] } }
  match runProgWith globals prog fuel f (args.map Arg.value) st with
  | .ok (r, st') =>
      (List.range vals.length).mapM (fun i => st'.env.lookup (opVar i)) |>.map
        fun vs => { ret := r, vars := vs, heap := st'.heap }
  | .error _ => none

/-- The reason a run stopped abnormally, or `none` if it returned. -/
def runPanic (globals : List (String × GoExpr)) (prog : Program) (f : String)
    (vals : List GoValue) (args : List Arg) (fuel : Nat := edFuel) : Option GoPanic :=
  let st : State := { env := opEnv vals, store := { arrays := fun _ => #[] } }
  match runProgWith globals prog fuel f (args.map Arg.value) st with
  | .ok _ => none
  | .error p => some p

/-- A `[n]uint64` array value. -/
def u64Arr (v : List UInt64) : GoValue := .arr (v.map .u64)

/-- The elements of a `[n]uint64` array value. -/
def u64s? : GoValue → Option (List UInt64)
  | .arr es => es.mapM fun
      | .u64 w => some w
      | _ => none
  | _ => none

/-- A `[n]uint8` array value. -/
def u8Arr (v : List UInt8) : GoValue := .arr (v.map .u8)

/-- The elements of a `[n]uint8` array value. -/
def u8s? : GoValue → Option (List UInt8)
  | .arr es => es.mapM fun
      | .u8 w => some w
      | _ => none
  | _ => none

/-! ### Field elements -/

/-- An `Element` with limbs `l`: Go's `Element{l0, l1, l2, l3, l4}`. -/
def elementValue (l : Vector UInt64 5) : GoValue :=
  .strct [("l0", .u64 l[0]), ("l1", .u64 l[1]), ("l2", .u64 l[2]), ("l3", .u64 l[3]),
          ("l4", .u64 l[4])]

/-- The limbs of an `Element` value, or `none` if the value is not one. -/
def elementLimbs? : GoValue → Option (Vector UInt64 5)
  | .strct [("l0", .u64 a), ("l1", .u64 b), ("l2", .u64 c), ("l3", .u64 d), ("l4", .u64 e)] =>
      some #v[a, b, c, d, e]
  | _ => none

/-- Run `edFieldProg`'s `f` on operands that are all `Element`s. The value
    returned, and every operand's limbs after the call. -/
def runFieldAll (f : String) (vals : List (Vector UInt64 5)) (args : List Arg)
    (fuel : Nat := edFuel) : Option (Option GoValue × List (Vector UInt64 5)) := do
  let o ← runIn edFieldGlobals edFieldProg f (vals.map elementValue) args fuel
  let ls ← o.vars.mapM elementLimbs?
  pure (o.ret, ls)

/-- Run the `Element` method `method` on the operands `vals`. `refs` gives,
    for the receiver and then each pointer argument in turn, the index in
    `vals` of the operand it points to; so `v.Multiply(v, v)` is `vals = [v]`,
    `refs = [0, 0, 0]`. `extra` follows the pointer arguments (`Select`'s
    `cond`, an `.i64`, or `Mult32`'s `y`, a `.u32`).

    The receiver's limbs after the call. `none` unless the call returns
    normally and returns the receiver pointer itself, as each method does
    (`return v`, or `return v.Subtract(…)`, which returns `v` in turn). -/
def runFieldAt (method : String) (vals : List (Vector UInt64 5)) (refs : List Nat)
    (extra : List GoValue := []) (fuel : Nat := edFuel) : Option (Vector UInt64 5) :=
  match refs with
  | [] => none
  | r :: _ =>
    match runFieldAll method vals (refs.map .ref ++ extra.map .val) fuel with
    | some (some (.ptr ⟨0, x, []⟩), ls) => if x = opVar r then ls[r]? else none
    | _ => none

/-- `recv.method(args…, extra…)` with distinct operands: `recv` and each of
    `args` in its own variable. The receiver's limbs after the call; see
    `runFieldAt`. -/
def runField (method : String) (recv : Vector UInt64 5) (args : List (Vector UInt64 5))
    (extra : List GoValue := []) : Option (Vector UInt64 5) :=
  runFieldAt method (recv :: args) (List.range (args.length + 1)) extra

/-- Run `edFieldProg`'s `f`, which returns nothing, on pointers to the
    `Element` operands `vals`, in order (`feMul(v, x, y)`, `u.Swap(v, cond)`).
    Every operand's limbs after the call. -/
def runFieldVoid (f : String) (vals : List (Vector UInt64 5)) (extra : List GoValue := []) :
    Option (List (Vector UInt64 5)) :=
  match runFieldAll f vals ((List.range vals.length).map .ref ++ extra.map .val) with
  | some (none, ls) => some ls
  | _ => none

/-- Run `edFieldProg`'s `f` on plain values (`mask64Bits`, `mul64`). The value
    it returns. -/
def runFieldFn (f : String) (args : List GoValue) : Option GoValue :=
  (runIn edFieldGlobals edFieldProg f [] (args.map .val)).bind Outcome.ret

/-- Go's `Element` type. -/
def elementT : GoType :=
  .strct [("l0", .uint64), ("l1", .uint64), ("l2", .uint64), ("l3", .uint64), ("l4", .uint64)]

/-- A caller, written here and not translated from Go, that makes two calls
    in one run: `r1.Negate(a); r2.Negate(a)`. `Negate` reads the package
    variable `feZero`, so this shows that the first call leaves it as the
    second needs it. -/
def negateTwiceFn : GoFunc :=
  { params := [("r1", .ptr elementT), ("r2", .ptr elementT), ("a", .ptr elementT)]
  , body := [ .callTo none "Element.Negate" [.var "r1", .var "a"]
            , .callTo none "Element.Negate" [.var "r2", .var "a"] ] }

/-- `r1.Negate(a); r2.Negate(a)` in one run of `edFieldProg`: the limbs of
    `r1` and `r2` after it, and the values of the package variables `feZero`
    and `feOne` (heap cells 0 and 1, which `runProgWith` allocates in that
    order). -/
def runNegateTwice (r1 r2 a : Vector UInt64 5) :
    Option (Vector UInt64 5 × Vector UInt64 5 × Vector UInt64 5 × Vector UInt64 5) :=
  match runIn edFieldGlobals (("negateTwice", negateTwiceFn) :: edFieldProg) "negateTwice"
      [elementValue r1, elementValue r2, elementValue a] [.ref 0, .ref 1, .ref 2] with
  | some { ret := none, vars := [x1, x2, _], heap := z :: o :: _ } => do
      pure (← elementLimbs? x1, ← elementLimbs? x2, ← elementLimbs? z, ← elementLimbs? o)
  | _ => none

/-- A `uint128` value, `uint128{lo, hi}`. -/
def u128 (lo hi : UInt64) : GoValue := .strct [("lo", .u64 lo), ("hi", .u64 hi)]

/-! ### Scalars -/

/-- A `Scalar` holding the Montgomery limbs `l`: Go's `Scalar{s}`, a struct
    whose one field `s` is the `[4]uint64` array. -/
def scalarValue (l : Vector UInt64 4) : GoValue := .strct [("s", u64Arr l.toList)]

/-- The limbs of a `Scalar` value, or `none` if the value is not one. -/
def scalarLimbs? : GoValue → Option (Vector UInt64 4)
  | .strct [("s", .arr [.u64 a, .u64 b, .u64 c, .u64 d])] => some #v[a, b, c, d]
  | _ => none

/-- Run `edScalarProg`'s `f` on operands that are all `Scalar`s. The value
    returned, and every operand's limbs after the call. -/
def runScalarAll (f : String) (vals : List (Vector UInt64 4)) (args : List Arg)
    (fuel : Nat := edFuel) : Option (Option GoValue × List (Vector UInt64 4)) := do
  let o ← runIn edScalarGlobals edScalarProg f (vals.map scalarValue) args fuel
  let ls ← o.vars.mapM scalarLimbs?
  pure (o.ret, ls)

/-- `runFieldAt` for the `Scalar` methods: the receiver's limbs after the
    call, which must return the receiver pointer. -/
def runScalarAt (method : String) (vals : List (Vector UInt64 4)) (refs : List Nat)
    (fuel : Nat := edFuel) : Option (Vector UInt64 4) :=
  match refs with
  | [] => none
  | r :: _ =>
    match runScalarAll method vals (refs.map .ref) fuel with
    | some (some (.ptr ⟨0, x, []⟩), ls) => if x = opVar r then ls[r]? else none
    | _ => none

/-- `recv.method(args…)` with distinct operands. The receiver's limbs after
    the call; see `runScalarAt`. -/
def runScalar (method : String) (recv : Vector UInt64 4) (args : List (Vector UInt64 4)) :
    Option (Vector UInt64 4) :=
  runScalarAt method (recv :: args) (List.range (args.length + 1))

/-- `s.Equal(t)`, whose result is a Go `int`: the `.i64` it returns. -/
def runScalarEqual (s t : Vector UInt64 4) : Option GoValue :=
  (runScalarAll "Scalar.Equal" [s, t] [.ref 0, .ref 1]).bind Prod.fst

/-- `NewScalar()`: the value of the heap cell the pointer it returns names. -/
def runNewScalar : Option GoValue :=
  match runIn edScalarGlobals edScalarProg "NewScalar" [] [] with
  | some { ret := some (.hptr c []), heap := h, .. } => h[c]?
  | _ => none

/-- Run the fiat function `f(&o, a…)` of `edScalarProg`: the output `out` is
    held in the caller's frame, and each of `args` is either a pointer to a
    further operand there (`.inl v`, the operand's value) or a plain value
    (`.inr v`). The output's value after the call. -/
def runFiat (f : String) (out : GoValue) (args : List (GoValue ⊕ GoValue)) : Option GoValue :=
  let ptrVals := args.filterMap fun | .inl v => some v | .inr _ => none
  let rec mkArgs : Nat → List (GoValue ⊕ GoValue) → List Arg
    | _, [] => []
    | i, .inl _ :: as => .ref i :: mkArgs (i + 1) as
    | i, .inr v :: as => .val v :: mkArgs i as
  match runIn edScalarGlobals edScalarProg f (out :: ptrVals) (.ref 0 :: mkArgs 1 args) with
  | some o => o.vars.head?
  | none => none

/-- `runFiat` for a function whose output is limbs. -/
def runFiatLimbs (f : String) (out : List UInt64) (args : List (GoValue ⊕ GoValue)) :
    Option (List UInt64) :=
  (runFiat f (u64Arr out) args).bind u64s?

/-- `runFiat` for a function whose output is bytes. -/
def runFiatBytes (f : String) (out : List UInt8) (args : List (GoValue ⊕ GoValue)) :
    Option (List UInt8) :=
  (runFiat f (u8Arr out) args).bind u8s?

/-! ## The depth of calls, measured

  With the fuel exactly six, `Invert` and `Pow22523` return; with five they
  run out (see "Fuel" above). `MultiplyAdd`, the deepest scalar method,
  returns with four and runs out with three. The operands are arbitrary. -/

/-- The operands of the depth checks: an `Element` receiver and argument. -/
def depthOps : List GoValue := [elementValue #v[0, 0, 0, 0, 0], elementValue #v[1, 2, 3, 4, 5]]

#guard runPanic edFieldGlobals edFieldProg "Element.Invert" depthOps [.ref 0, .ref 1] 6 = none
#guard runPanic edFieldGlobals edFieldProg "Element.Invert" depthOps [.ref 0, .ref 1] 5
  = some .outOfFuel
#guard runPanic edFieldGlobals edFieldProg "Element.Pow22523" depthOps [.ref 0, .ref 1] 6 = none
#guard runPanic edFieldGlobals edFieldProg "Element.Pow22523" depthOps [.ref 0, .ref 1] 5
  = some .outOfFuel
#guard runPanic edScalarGlobals edScalarProg "Scalar.MultiplyAdd"
  [scalarValue #v[0, 0, 0, 0], scalarValue #v[1, 2, 3, 4]] [.ref 0, .ref 1, .ref 1, .ref 1] 4 = none
#guard runPanic edScalarGlobals edScalarProg "Scalar.MultiplyAdd"
  [scalarValue #v[0, 0, 0, 0], scalarValue #v[1, 2, 3, 4]] [.ref 0, .ref 1, .ref 1, .ref 1] 3
  = some .outOfFuel

end Go.Phase1.Edwards25519
