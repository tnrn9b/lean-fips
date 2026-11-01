/-
  Tests/Linked.lean — the linked programs run.

  The link functions translated from the pinned source (the sections
  "Linked functions" of the generated modules), run in the programs that
  link them: the fiat P-256 table with `subtle` (`p256LinkProg`), and the
  edwards25519 field with `byteorder` and `subtle` (`edFieldLinkProg`). The
  values are small ones whose answers follow from the definitions: the
  P-256 `One` in the Montgomery domain encodes as the big-endian 1, two equal
  elements are `Equal`, and so on. Known answers computed by Go itself are
  separate.
-/
import GoFips140Lean

open Go Go.Phase1.NistecFiat

namespace Tests.Linked

/-- The caller's frame: operand `i` in the variable `operandVar i`. -/
def fiatSt (vals : List GoValue) : State :=
  { env := vals.zipIdx.map (fun (v, i) => (operandVar i, v)), store := { arrays := fun _ => #[] } }

/-- A pointer to operand `i`. -/
def op (i : Nat) : GoValue := .ptr ⟨0, operandVar i, []⟩

/-- P-256's 1, in the Montgomery domain (`p256SetOne`'s limbs). -/
def p256One : GoValue :=
  elementValue (n := 4) #v[1, 0xffffffff00000000, 0xffffffffffffffff, 0xfffffffe]

/-- P-256's 0. -/
def p256Zero : GoValue := elementValue (n := 4) #v[0, 0, 0, 0]

/-- Run `f` of the linked P-256 program. -/
def runP256 (f : String) (vals args : List GoValue) : Except GoPanic (Option GoValue × State) :=
  runProg p256LinkProg 6 f args (fiatSt vals)

/-- The receiver's value after a run. -/
def var0 : Except GoPanic (Option GoValue × State) → Option GoValue
  | .ok (_, st) => st.env.lookup (operandVar 0)
  | .error _ => none

/-- The value a run returned. -/
def resOf : Except GoPanic (Option GoValue × State) → Option GoValue
  | .ok (v, _) => v
  | .error _ => none

/-- The elements of the heap slice a run returned. -/
def sliceVals : Except GoPanic (Option GoValue × State) → Option (List GoValue)
  | .ok (some (.hslice c path off len _), st) => readRange st c path off len
  | _ => none

-- `One` sets the receiver to 1 and returns it; `Set` copies.
#guard var0 (runP256 "P256Element.One" [p256Zero] [op 0]) == some p256One
#guard var0 (runP256 "P256Element.Set" [p256Zero, p256One] [op 0, op 1]) == some p256One
-- `Equal`, through `Bytes`, `bytes` and `subtle.ConstantTimeCompare`.
#guard resOf (runP256 "P256Element.Equal" [p256One, p256One] [op 0, op 1]) == some (.i64 1)
#guard resOf (runP256 "P256Element.Equal" [p256One, p256Zero] [op 0, op 1]) == some (.i64 0)
-- `Bytes` of 1: 31 zero bytes and then 1, big-endian.
#guard sliceVals (runP256 "P256Element.Bytes" [p256One] [op 0])
  == some (List.replicate 31 (GoValue.u8 0) ++ [.u8 1])

/-! ## The edwards25519 field -/

open Go.Phase1.Edwards25519

/-- Run `f` of the linked field program on Element operands. -/
def runEd (f : String) (vals : List (Vector UInt64 5)) (args : List Arg) : Option Outcome :=
  runIn edFieldLinkGlobals edFieldLinkProg f (vals.map Go.Phase1.Edwards25519.elementValue) args 12

-- `Equal`, through `Bytes`, `bytes`, `byteorder.LEPutUint64` and
-- `subtle.ConstantTimeCompare`.
#guard ((runEd "Element.Equal" [#v[1, 2, 3, 4, 5], #v[1, 2, 3, 4, 5]] [.ref 0, .ref 1]).bind
  Outcome.ret) == some (.i64 1)
#guard ((runEd "Element.Equal" [#v[1, 2, 3, 4, 5], #v[1, 2, 3, 4, 6]] [.ref 0, .ref 1]).bind
  Outcome.ret) == some (.i64 0)
-- `Bytes` of the element 0x0102: little-endian.
#guard ((runEd "Element.Bytes" [#v[0x0102, 0, 0, 0, 0]] [.ref 0]).bind fun o =>
  match o.ret with
  | some (.hslice c path off len _) => readRange { env := [], store := { arrays := fun _ => #[] }, heap := o.heap } c path off len
  | _ => none) == some ([.u8 2, .u8 1] ++ List.replicate 30 (GoValue.u8 0))
-- `IsNegative`, `Absolute` and `SqrtRatio`, against values the Go code gives
-- (crypto/internal/fips140/edwards25519/field at go1.24.13, whose field
-- files are the pinned go1.24.7 bytes, run with `-tags purego`):
-- IsNegative(1) = 1, IsNegative(2) = 0; Absolute(1) is -1, the limbs
-- below; SqrtRatio(4, 1) is the limbs of 2 that Go's `Absolute` leaves
-- (2^255 - 17, not reduced), and was square.
#guard ((runEd "Element.IsNegative" [#v[1, 0, 0, 0, 0]] [.ref 0]).bind Outcome.ret)
  == some (.i64 1)
#guard ((runEd "Element.IsNegative" [#v[2, 0, 0, 0, 0]] [.ref 0]).bind Outcome.ret)
  == some (.i64 0)
#guard ((runEd "Element.Absolute" [#v[9, 9, 9, 9, 9], #v[1, 0, 0, 0, 0]] [.ref 0, .ref 1]).map
  (·.vars.head?)) == some (some (Go.Phase1.Edwards25519.elementValue
    #v[2251799813685228, 2251799813685247, 2251799813685247, 2251799813685247, 2251799813685247]))
#guard ((runEd "Element.SqrtRatio" [#v[0, 0, 0, 0, 0], #v[4, 0, 0, 0, 0], #v[1, 0, 0, 0, 0]]
    [.ref 0, .ref 1, .ref 2]).map fun o =>
    (o.vars.head?, match o.ret with
      | some (.strct [_, ("%r1", w)]) => some w
      | _ => none))
  == some (some (Go.Phase1.Edwards25519.elementValue
    #v[2251799813685231, 2251799813685247, 2251799813685247, 2251799813685247, 2251799813685247]),
    some (.i64 1))

/-! ## A named result cannot be a package variable

`func (v *Element) F(u *Element) (sqrtM1 *Element, n int) { return sqrtM1, 1 }`
returns nil and 1 in Go. (The form with no parameters and one named result,
`F() (sqrtM1 *Element)`, is refused by the signature grammar, so this one is
used.) The field's link package has a variable `sqrtM1`; the result's name
shadows it, which the translation refuses rather than read the variable. -/

open Go.Phase1.Edwards25519Field.Src in
#guard (match Go.lowerProgFn edwards25519FieldLinkPkg edwards25519FieldLinkTypeTable
    edwards25519FieldLinkSigTable
    (fromExternal go_sig "func (v *Element) F(u *Element) (sqrtM1 *Element, n int)")
    (fromExternal go "return sqrtM1, 1") with
  | .error r => (r.construct, r.detail)
      == ("results", "a name, sqrtM1, that shadows a package-level constant or variable")
  | .ok _ => false)

end Tests.Linked
