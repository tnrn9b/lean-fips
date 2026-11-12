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

  Beside them, the linked field program `edFieldLinkProg` and, at the end,
  the linked point program `edPointProg`: the point functions of
  edwards25519.go with the linked field program, their package variables
  `edPointGlobals` (`d2` evaluated here from its translated initialiser), and
  the harness `runPoint`, whose operands are on the heap.

  Methods are keyed `"Element.Add"` and `"Scalar.Add"`, functions by their Go
  name, as `Go.Program` keys them. Nothing here is translated or written by
  hand except the tables, the harnesses, `negateTwiceFn`, a two-call caller
  written by hand (not translated) for the package-variable test, and
  `d2InitSig`, the head of the function whose body is `d2`'s initialiser.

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
import GoFips140Lean.Phase1.PointVars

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

/-! ## The points

  The point functions of edwards25519.go and their helper `checkInitialized`,
  the link functions of GoFips140Lean/Phase1/Edwards25519Src.lean (the
  section "Linked functions"), translated with the field's names
  unqualified, as one linked set with the field. The program is these 26
  functions, the linked field program `edFieldLinkProg` (the field's whole
  and link functions, `byteorder` and `subtle`), and the six table
  functions of tables.go, link functions of the same set (`edTableFns`).
  The table functions come last, so every function the others call is
  found where it was before they joined. -/

open Go.Phase1.Edwards25519.Src in
/-- The 26 point functions, keyed as `Go.Program` keys them. -/
def edPointFns : Program :=
  [ ("projP2.Zero", projP2ZeroFn)
  , ("NewIdentityPoint", newIdentityPointFn)
  , ("NewGeneratorPoint", newGeneratorPointFn)
  , ("projCached.Zero", projCachedZeroFn)
  , ("affineCached.Zero", affineCachedZeroFn)
  , ("Point.Set", pointSetFn)
  , ("projP2.FromP1xP1", projP2FromP1xP1Fn)
  , ("projP2.FromP3", projP2FromP3Fn)
  , ("Point.fromP1xP1", pointFromP1xP1Fn)
  , ("Point.fromP2", pointFromP2Fn)
  , ("projCached.FromP3", projCachedFromP3Fn)
  , ("affineCached.FromP3", affineCachedFromP3Fn)
  , ("Point.Add", pointAddFn)
  , ("Point.Subtract", pointSubtractFn)
  , ("projP1xP1.Add", projP1xP1AddFn)
  , ("projP1xP1.Sub", projP1xP1SubFn)
  , ("projP1xP1.AddAffine", projP1xP1AddAffineFn)
  , ("projP1xP1.SubAffine", projP1xP1SubAffineFn)
  , ("projP1xP1.Double", projP1xP1DoubleFn)
  , ("Point.Negate", pointNegateFn)
  , ("Point.Equal", pointEqualFn)
  , ("projCached.Select", projCachedSelectFn)
  , ("affineCached.Select", affineCachedSelectFn)
  , ("projCached.CondNeg", projCachedCondNegFn)
  , ("affineCached.CondNeg", affineCachedCondNegFn)
  , ("checkInitialized", checkInitializedFn) ]

open Go.Phase1.Edwards25519.Src in
/-- The six table functions of tables.go, keyed by their receiver types:
    `FromP3` of the four lookup tables and `SelectInto` of the two NAF
    tables. -/
def edTableFns : Program :=
  [ ("projLookupTable.FromP3", projLookupTableFromP3Fn)
  , ("affineLookupTable.FromP3", affineLookupTableFromP3Fn)
  , ("nafLookupTable5.FromP3", nafLookupTable5FromP3Fn)
  , ("nafLookupTable8.FromP3", nafLookupTable8FromP3Fn)
  , ("nafLookupTable5.SelectInto", nafLookupTable5SelectIntoFn)
  , ("nafLookupTable8.SelectInto", nafLookupTable8SelectIntoFn) ]

/-- The linked point program: the point functions, the linked field
    program, and the table functions. -/
def edPointProg : Program := edPointFns ++ edFieldLinkProg ++ edTableFns

-- Each point and table function is under the key lowering gives its
-- signature (`Go.Lower.sigKey`), in the order of the link section's
-- signature list, whose first 26 entries are the point functions' and next
-- 6 the table functions'; so a call `v.X.Multiply(…)`,
-- `v.points[0].FromP3(q)` or `checkInitialized(…)` that lowering keyed finds
-- the function it means.
open Go.Phase1.Edwards25519.Src in
#guard ((edwards25519LinkSigs.take 26).mapM Go.Lower.sigKey).toOption == some (edPointFns.map Prod.fst)
open Go.Phase1.Edwards25519.Src in
#guard (((edwards25519LinkSigs.drop 26).take 6).mapM Go.Lower.sigKey).toOption ==
  some (edTableFns.map Prod.fst)

-- Every key of the linked program is distinct, so `Program.lookup` finds the
-- one function of that name.
#guard edPointProg.length == 66 && allDistinct (edPointProg.map Prod.fst)

-- The link section's type table holds the four table types, each a struct
-- with one array field `points` of `projCached` or `affineCached` elements.
#guard ["projLookupTable", "affineLookupTable", "nafLookupTable5", "nafLookupTable8"].all
  fun n => (Go.Phase1.Edwards25519.Src.edwards25519LinkTypeTable.lookup n).isSome

-- No type of the linked set (the field's, the point and the table types) is
-- named like a linked package, so a method key `T.m` cannot resolve to a
-- function of `byteorder` or `subtle`.
#guard Go.Phase1.Edwards25519.Src.edwards25519LinkTypeTable.all fun (n, _) =>
  n != edByteorderPkg.name && n != edSubtlePkg.name

/-! ### The package variables

  `identity`, `generator` and `d` take the limbs Go's initialisers leave
  (GoFips140Lean/Phase1/PointVars.lean, generated from Go; checked by
  Tests/PointVars.lean). `d2` is evaluated here from its initialiser
  `new(Element).Add(d, d)`, translated from the pinned file. Each is a heap
  cell holding a struct, as `Go.runProgWith` allocates a package variable
  declared `var x = &T{…}`, and the link functions read it through the
  pointer the link section types it as (`edwards25519LinkVarTypes`). -/

/-- `Element{l0, …, l4}` as an expression, each limb a `uint64` constant: the
    form `Go.pkgOf` gives the initialiser `&Element{…}` (checked below on the
    field's `feOne`). -/
def elementLit (l : Vector UInt64 5) : GoExpr :=
  .strctLit [("l0", .conv .uint64 (.lit l[0].toNat)), ("l1", .conv .uint64 (.lit l[1].toNat)),
             ("l2", .conv .uint64 (.lit l[2].toNat)), ("l3", .conv .uint64 (.lit l[3].toNat)),
             ("l4", .conv .uint64 (.lit l[4].toNat))]

#guard edFieldGlobals.lookup "feOne" == some (elementLit #v[1, 0, 0, 0, 0])

/-- `Point{x, y, z, t}` as an expression, from the coordinates' limbs in
    that order; the empty struct literal unless there are four. -/
def pointLit : List (Vector UInt64 5) → GoExpr
  | [x, y, z, t] => .strctLit [("x", elementLit x), ("y", elementLit y), ("z", elementLit z),
                               ("t", elementLit t)]
  | _ => .strctLit []

open Go.Phase1.Edwards25519.PointVars in
/-- The package variables that come before `d2`, from Go's limbs. -/
def edPointVarsPre : List (String × GoExpr) :=
  [ ("identity", pointLit identityLimbs), ("generator", pointLit generatorLimbs)
  , ("d", elementLit dLimbs) ]

/-- The signature of a function, written here and not translated, whose
    body is `d2`'s initialiser as the statement `return e`
    (`edwards25519LinkD2InitSurface`): it returns `d2`'s type, `*Element`. -/
def d2InitSig : Go.Surface.SSig := fromExternal go_sig "func initD2() *Element"

-- Its one result is `d2`'s type in the link section, and it has no parameter.
#guard d2InitSig.params.isEmpty && d2InitSig.namedResults.isEmpty &&
  d2InitSig.results.map some ==
    [Go.Phase1.Edwards25519.Src.edwards25519LinkVarTypes.lookup "d2"]

set_option maxRecDepth 100000 in
open Go.Phase1.Edwards25519.Src in
#guard (Go.lowerProgFn edwards25519LinkPkg edwards25519LinkTypeTable edwards25519LinkSigTable
  d2InitSig edwards25519LinkD2InitSurface).isOk
set_option maxRecDepth 100000 in
open Go.Phase1.Edwards25519.Src in
/-- `return new(Element).Add(d, d)`, translated by `Go.lowerProgFn` in the
    link section's package, where `d` is the package variable. -/
def d2InitFn : GoFunc :=
  Go.loweredProgFn edwards25519LinkPkg edwards25519LinkTypeTable edwards25519LinkSigTable
    d2InitSig edwards25519LinkD2InitSurface (by decide +kernel)

/-- The call depth the point and table functions need, measured below:
    eight (seven for the point functions, eight for a table's `FromP3`),
    plus one spare level. -/
def edPointFuel : Nat := 9

/-- `d2`'s value as Go's package initialisation computes it: `initD2` run in
    the linked program, after the field's package variables and those before
    `d2`; the value of the cell the pointer it returns names. -/
def d2Value? : Option GoValue :=
  match runProgWith (edFieldLinkGlobals ++ edPointVarsPre) (("initD2", d2InitFn) :: edPointProg)
      edPointFuel "initD2" [] { env := [], store := { arrays := fun _ => #[] } } with
  | .ok (some (.hptr c []), st) => st.heap[c]?
  | _ => none

/-- `d2`'s limbs, from `d2Value?` (all zero if it did not evaluate, which the
    `#guard` below rules out). -/
def d2Limbs : Vector UInt64 5 := (d2Value?.bind elementLimbs?).getD #v[0, 0, 0, 0, 0]

#guard (d2Value?.bind elementLimbs?).isSome

/-- The linked point program's package variables: the linked field
    program's, then `identity`, `generator`, `d` and `d2`, in declaration
    order. -/
def edPointGlobals : List (String × GoExpr) :=
  edFieldLinkGlobals ++ edPointVarsPre ++ [("d2", elementLit d2Limbs)]

-- The point variables are those the link section types, in its order, each
-- `*Point` or `*Element` as its value is a `Point` or an `Element`; every
-- package variable of the program has one name.
#guard (edPointVarsPre.map Prod.fst ++ ["d2"]) ==
  Go.Phase1.Edwards25519.Src.edwards25519LinkVarTypes.map Prod.fst
#guard Go.Phase1.Edwards25519.Src.edwards25519LinkVarTypes.map Prod.snd ==
  [.ptr (.named none "Point"), .ptr (.named none "Point"), .ptr (.named none "Element"),
   .ptr (.named none "Element")]
#guard allDistinct (edPointGlobals.map Prod.fst)

/-! ### The harness

  `runPointIn` runs one function of a program the way Go code holding the
  operands on the heap calls it: operand `i` is heap cell `i`, allocated
  before the package variables (which `Go.runProgWith` appends after them),
  and each argument is a pointer `.hptr i []` to an operand or a plain value.
  The operands are on the heap, not in the caller's frame as `runIn` keeps
  them, because a pointer passed on to `checkInitialized` goes into a slice
  literal, which holds heap pointers only (Go's escape analysis moves such
  an operand to the heap too). -/

/-- The argument value an `Arg` passes when the operands are on the heap. -/
def Arg.heapValue : Arg → GoValue
  | .ref i => .hptr i []
  | .val v => v

/-- The state a point run starts from: the operands as heap cells 0, 1, …. -/
def heapOps (vals : List GoValue) : State :=
  { env := [], store := { arrays := fun _ => #[] }, heap := vals }

/-- Run `f` of `prog`, with the package variables `globals`, on the
    arguments `args`, the operands `vals` on the heap. The value returned,
    each operand's value after the call, and the heap. `none` unless the call
    returns normally within `fuel`. -/
def runPointIn (globals : List (String × GoExpr)) (prog : Program) (f : String)
    (vals : List GoValue) (args : List Arg) (fuel : Nat := edPointFuel) : Option Outcome :=
  match runProgWith globals prog fuel f (args.map Arg.heapValue) (heapOps vals) with
  | .ok (r, st') => some { ret := r, vars := st'.heap.take vals.length, heap := st'.heap }
  | .error _ => none

/-- The reason a point run stopped abnormally, or `none` if it returned. -/
def runPointPanicIn (globals : List (String × GoExpr)) (prog : Program) (f : String)
    (vals : List GoValue) (args : List Arg) (fuel : Nat := edPointFuel) : Option GoPanic :=
  match runProgWith globals prog fuel f (args.map Arg.heapValue) (heapOps vals) with
  | .ok _ => none
  | .error p => some p

/-- `runPointIn` on the linked point program. -/
def runPointAll (f : String) (vals : List GoValue) (args : List Arg)
    (fuel : Nat := edPointFuel) : Option Outcome :=
  runPointIn edPointGlobals edPointProg f vals args fuel

/-- `runPointPanicIn` on the linked point program. -/
def runPointPanic (f : String) (vals : List GoValue) (args : List Arg)
    (fuel : Nat := edPointFuel) : Option GoPanic :=
  runPointPanicIn edPointGlobals edPointProg f vals args fuel

/-- Run the method `method` of the linked point program on the operands
    `vals`. `refs` gives, for the receiver and then each pointer argument in
    turn, the index in `vals` of the operand it points to; `extra` follows
    the pointer arguments (`Select`'s and `CondNeg`'s `cond`, an `.i64`).
    The receiver's value after the call. `none` unless the call returns
    normally and returns the receiver pointer itself, as each method but
    `Equal` does. -/
def runPointAt (method : String) (vals : List GoValue) (refs : List Nat)
    (extra : List GoValue := []) (fuel : Nat := edPointFuel) : Option GoValue :=
  match refs with
  | [] => none
  | r :: _ =>
    match runPointAll method vals (refs.map .ref ++ extra.map .val) fuel with
    | some { ret := some (.hptr c []), vars := vs, .. } => if c = r then vs[r]? else none
    | _ => none

/-- `recv.method(args…, extra…)` with distinct operands, `recv` and each of
    `args` in its own heap cell, in the style of `runField`. The receiver's
    value after the call; see `runPointAt`. -/
def runPoint (method : String) (recv : GoValue) (args : List GoValue)
    (extra : List GoValue := []) : Option GoValue :=
  runPointAt method (recv :: args) (List.range (args.length + 1)) extra

/-- A struct of `Element` fields named `names`, from their limbs in order. -/
def elementsValue (names : List String) (ls : List (Vector UInt64 5)) : GoValue :=
  .strct (names.zip (ls.map elementValue))

/-- The limbs of the `Element` fields of a struct value, in order, provided
    its fields are named `names`. -/
def elementsLimbs? (names : List String) : GoValue → Option (List (Vector UInt64 5))
  | .strct fs => if fs.map Prod.fst = names then fs.mapM (elementLimbs? ·.2) else none
  | _ => none

/-- A `Point` with coordinates x, y, z, t. -/
def pointValue (ls : List (Vector UInt64 5)) : GoValue := elementsValue ["x", "y", "z", "t"] ls

/-- The coordinates of a `Point` value. -/
def pointLimbs? : GoValue → Option (List (Vector UInt64 5)) := elementsLimbs? ["x", "y", "z", "t"]

/-! ### The field functions on heap operands

  For the checks of the package variables: `Element` methods of the linked
  program run with `runPointIn`, so they read the same package variables and
  heap layout as the point functions. -/

/-- `recv.method(args…)` on `Element` operands, distinct, on the heap: the
    receiver's limbs after the call, which returns the receiver. -/
def runElement (method : String) (recv : Vector UInt64 5) (args : List (Vector UInt64 5)) :
    Option (Vector UInt64 5) :=
  (runPointAt method ((recv :: args).map elementValue) (List.range (args.length + 1))).bind
    elementLimbs?

/-- `v.Bytes()`: the 32 bytes of the slice it returns, provided `v` is left
    unchanged. -/
def elementBytes (v : Vector UInt64 5) : Option (List UInt8) :=
  match runPointAll "Element.Bytes" [elementValue v] [.ref 0] with
  | some { ret := some (.hslice c path off len _), vars := [w], heap := h } =>
      if w = elementValue v then
        (readRange (heapOps h) c path off len).bind fun vs => vs.mapM fun
          | .u8 b => some b
          | _ => none
      else none
  | _ => none

/-- `v.IsNegative()`: the `int` it returns, `v` left unchanged. -/
def elementIsNegative (v : Vector UInt64 5) : Option GoValue :=
  match runPointAll "Element.IsNegative" [elementValue v] [.ref 0] with
  | some { ret := r, vars := [w], .. } => if w = elementValue v then r else none
  | _ => none

/-! ### The depth of calls, measured

  `Point.Add` calls `projP1xP1.Add`, which calls `Multiply`, five levels deep
  (`Multiply` → `feMul` → `feMulGeneric` → `carryPropagate` →
  `carryPropagateGeneric`): seven with the harness's call. `affineCached.FromP3`
  calls `Invert`, six deep: seven too. With the fuel seven both return; with
  six they run out. -/

/-- The generator's limbs, as operands of the depth checks. -/
def depthPoint : GoValue := pointValue Go.Phase1.Edwards25519.PointVars.generatorLimbs

#guard runPointPanic "Point.Add" [depthPoint, depthPoint, depthPoint] [.ref 0, .ref 1, .ref 2] 7
  = none
#guard runPointPanic "Point.Add" [depthPoint, depthPoint, depthPoint] [.ref 0, .ref 1, .ref 2] 6
  = some .outOfFuel
#guard runPointPanic "affineCached.FromP3"
  [elementsValue ["YplusX", "YminusX", "T2d"] [#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0]], depthPoint] [.ref 0, .ref 1] 7 = none
#guard runPointPanic "affineCached.FromP3"
  [elementsValue ["YplusX", "YminusX", "T2d"] [#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0]], depthPoint] [.ref 0, .ref 1] 6 = some .outOfFuel

/-! ### The tables

  A table is a struct whose one field `points` is an array of `projCached`
  or `affineCached` values; its methods take the receiver as a pointer and
  return nothing. `runPointVoid` runs such a method with the operands on
  the heap, as `runPoint` runs one that returns its receiver.

  A table's `FromP3` is one call deeper than the point function it calls:
  `nafLookupTable5.FromP3` calls `Point.Add`, and `affineLookupTable.FromP3`
  calls `affineCached.FromP3`, which inverts. With the fuel eight both
  return; with seven they run out. -/

/-- Run the method `method`, which returns nothing, of the linked point
    program on the operands `vals`, `refs` and `extra` as for `runPointAt`.
    Every operand's value after the call. -/
def runPointVoid (method : String) (vals : List GoValue) (refs : List Nat)
    (extra : List GoValue := []) (fuel : Nat := edPointFuel) : Option (List GoValue) :=
  match runPointAll method vals (refs.map .ref ++ extra.map .val) fuel with
  | some { ret := none, vars := vs, .. } => some vs
  | _ => none

/-- A table value: the struct whose field `points` holds `es`. -/
def tableValue (es : List GoValue) : GoValue := .strct [("points", .arr es)]

/-- A `projCached` whose four coordinates are `Element{k, 0, 0, 0, 0}`. -/
def cachedK (k : UInt64) : GoValue :=
  elementsValue ["YplusX", "YminusX", "Z", "T2d"] (List.replicate 4 #v[k, 0, 0, 0, 0])

/-- An `affineCached` whose three coordinates are `Element{k, 0, 0, 0, 0}`. -/
def affineK (k : UInt64) : GoValue :=
  elementsValue ["YplusX", "YminusX", "T2d"] (List.replicate 3 #v[k, 0, 0, 0, 0])

/-- A `nafLookupTable5` whose element `j` is `cachedK j`. -/
def naf5K : GoValue := tableValue ((List.range 8).map (cachedK ·.toUInt64))

/-- `naf5K` and a `projCached` destination. -/
def naf5Ops : List GoValue := [naf5K, cachedK 99]

-- `v.SelectInto(dest, x)` copies element `x/2` into `dest` and leaves the
-- table alone: x = 3 and x = 15 read elements 1 and 7, and x = -1 reads
-- element 0, as `-1/2` is 0 in Go. x = -3 (`-3/2` is -1) and x = 16 panic
-- in Go; GoFips140Lean/Phase1/PointHarness.lean checks those with its panic
-- rule (`tableStop`), which needs a control call that returns.
#guard runPointVoid "nafLookupTable5.SelectInto" naf5Ops [0, 1] [.i8 3] =
  some [naf5K, cachedK 1]
#guard runPointVoid "nafLookupTable5.SelectInto" naf5Ops [0, 1] [.i8 15] =
  some [naf5K, cachedK 7]
#guard runPointVoid "nafLookupTable5.SelectInto" naf5Ops [0, 1] [.i8 (-1)] =
  some [naf5K, cachedK 0]
-- The 8-bit table has 64 elements: x = 127 reads element 63.
#guard runPointVoid "nafLookupTable8.SelectInto"
  [tableValue ((List.range 64).map (affineK ·.toUInt64)), affineK 99] [0, 1] [.i8 127] =
  some [tableValue ((List.range 64).map (affineK ·.toUInt64)), affineK 63]

/-- A zero `projLookupTable` and `nafLookupTable5`, and a zero
    `affineLookupTable`, as receivers of `FromP3`. -/
def projTable0 : GoValue := tableValue (List.replicate 8 (cachedK 0))
def affineTable0 : GoValue := tableValue (List.replicate 8 (affineK 0))

-- `FromP3` on the generator writes the table and leaves `q` alone; element 0
-- is `projCached.FromP3` of the generator.
#guard (match runPointVoid "nafLookupTable5.FromP3" [projTable0, depthPoint] [0, 1],
    runPoint "projCached.FromP3" (cachedK 0) [depthPoint] with
  | some [.strct [("points", .arr (e0 :: _ :: _))], q], some c => e0 == c && q == depthPoint
  | _, _ => false)

#guard runPointPanic "nafLookupTable5.FromP3" [projTable0, depthPoint] [.ref 0, .ref 1] 8 = none
#guard runPointPanic "nafLookupTable5.FromP3" [projTable0, depthPoint] [.ref 0, .ref 1] 7
  = some .outOfFuel
#guard runPointPanic "affineLookupTable.FromP3" [affineTable0, depthPoint] [.ref 0, .ref 1] 8
  = none
#guard runPointPanic "affineLookupTable.FromP3" [affineTable0, depthPoint] [.ref 0, .ref 1] 7
  = some .outOfFuel

end Go.Phase1.Edwards25519
