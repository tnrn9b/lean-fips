import GoFips140Lean.Go.Sexp
import GoFips140Lean.Phase1.Edwards25519Src

/-! # The edwards25519 point functions, parsed

The front end for the point functions of
`reference/go1.24.7/edwards25519/edwards25519.go`: the variadic head of
`checkInitialized`, its guard with the edwards25519 panic message, and the
normalizer's rewrites of the point file (`REWRITE_FILES` in
tools/normalize-go.py): `field.Element` written `Element` (`field-qual`),
`var a, b T` written one declaration per name (`var-split`), and Point's
zero-size field `_ incomparable` dropped from the type declarations
(`drop-incomparable`). Each `#guard` gives the exact surface tree, read from
the generated module where the normalizer emits the text. Lowering these
trees is tested in Tests/Lower.lean ("The edwards25519 points"); the last
section here checks the evaluator on the forms they lower to. -/

open Go.Surface
open Go.Phase1.Edwards25519.Src

namespace Tests.Point

/-- `*T` for a defined type `T`. -/
private def ptrN (n : String) : SType := .ptr (.named none n)

/-- The zero `Element` literal, `(Element{})`. -/
private def zeroEl : SExpr := .composite (some (.named none "Element")) []

/-! ## The variadic head

  `x ...T` is the last group, held as `[]T` and marked `variadic`. -/

-- checkInitialized's head, as the normalizer emits and the grammar parses it.
#guard checkInitializedSigSrc = "func checkInitialized(points ...*Point)"
#guard checkInitializedSig =
  { recv := none, name := "checkInitialized",
    params := [{ names := ["points"], ty := .slice (ptrN "Point") }],
    results := [], variadic := true }

-- Printed for the oracle with the last group's type as `(variadic T)`.
#guard checkInitializedSig.toSexp =
  "(sig nil \"checkInitialized\" (((\"points\") (variadic (ptr (named nil \"Point\"))))) ())"

-- `...T` after other groups, a bare name joining the plain group before it,
-- and a result.
#guard (fromExternal go_sig "func f(a, b int, c ...uint64) int" : SSig) =
  { recv := none, name := "f",
    params := [{ names := ["a", "b"], ty := .basic "int" },
               { names := ["c"], ty := .slice (.basic "uint64") }],
    results := [.basic "int"], variadic := true }

-- No bare name may join the variadic group: Go's type checker refuses
-- `b, c ...uint64` ("can only use ... with final parameter in list"), though
-- go/parser reads it, and so does the grammar (`ParamRight`); go-oracle
-- refuses such a head too. RE-PINNED for unnamed result lists (the AES
-- block cipher path), which replaced the class `JoinOk` by a `ParamRight`
-- indexed by the left item's kind. Before: "failed to synthesize JoinOk true
-- VarParam". Still refused: no `ParamRight` instance lets a bare name join
-- the variadic parameter.
set_option pp.mvars false in
/-- error: Type mismatch when filling in blank 'ps': Type mismatch when filling in blank 'b': failed to synthesize
  ParamRight (varParam (SExpr.ident "c") (SExpr.ident "uint64")) ParamKind.bare ?_

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go_sig "func f(a int, b, c ...uint64) int" : SSig)

-- A method with a variadic parameter, and `... T` with a space.
#guard (fromExternal go_sig "func (v *Point) f(ps ... *Point) *Point" : SSig) =
  { recv := some ("v", ptrN "Point"), name := "f",
    params := [{ names := ["ps"], ty := .slice (ptrN "Point") }],
    results := [ptrN "Point"], variadic := true }

-- A head with no variadic parameter is unmarked, whatever its last type.
#guard (fromExternal go_sig "func f(ps []*Point)" : SSig).variadic = false
#guard pointAddSig =
  { recv := some ("v", ptrN "Point"), name := "Add",
    params := [{ names := ["p", "q"], ty := ptrN "Point" }],
    results := [ptrN "Point"] }

/-! ## checkInitialized's body

  The blank range key, `&&`, the empty literal `Element{}` (after
  `field-qual`) and the guard with the edwards25519 message all parse; the
  fragment differs from the source text only by the rewrite. -/

#guard checkInitializedFragment =
  "for _, p := range points {\n    if p.x == (Element{}) && p.y == (Element{}) {\n" ++
  "        panic(\"edwards25519: use of uninitialized Point\")\n    }\n}"
#guard checkInitializedSurface =
  [.forRange "_" (some "p") (.ident "points")
    [.ifPanic (.binop "&&" (.binop "==" (.sel (.ident "p") "x") zeroEl)
                            (.binop "==" (.sel (.ident "p") "y") zeroEl))
              "edwards25519: use of uninitialized Point"]]

-- The subtle message still parses to its own tree.
#guard (fromExternal go "if a != b {\n    panic(\"subtle: slices have different lengths\")\n}"
    : List SStmt) =
  [.ifPanic (.binop "!=" (.ident "a") (.ident "b")) "subtle: slices have different lengths"]

-- The message is a string literal (DSLean's string leaf), so any message
-- without a backslash parses, and no word of a message is a keyword: `use`,
-- `of` and `uninitialized`, and the subtle message's `slices` and
-- `different`, are ordinary identifiers. (`have` stays unusable: it is a
-- keyword of Lean's own term grammar, whose tokens every category shares.)
#guard (fromExternal go "if a { panic(\"NAF digits must fit in int8\") }" : List SStmt) =
  [.ifPanic (.ident "a") "NAF digits must fit in int8"]
#guard (fromExternal go "use := of;\nuninitialized = slices + different" : List SStmt) =
  [.define ["use"] [.ident "of"],
   .assign [.ident "uninitialized"] [.binop "+" (.ident "slices") (.ident "different")]]

/-! ## `var-split` and `field-qual` in the bodies -/

-- projP1xP1.Add's six names become six declarations of `Element`.
#guard projP1xP1AddSurface.take 6 =
  ["YplusX", "YminusX", "PP", "MM", "TT2d", "ZZ2"].map (SStmt.varDecl · (.named none "Element"))
#guard projP1xP1AddSurface.length = 18

-- Point.Equal: the call, then four declarations.
#guard (pointEqualSurface.drop 1).take 4 =
  ["t1", "t2", "t3", "t4"].map (SStmt.varDecl · (.named none "Element"))

-- `new(field.Element)` is `new(Element)`.
#guard projCachedCondNegFragment =
  "v.YplusX.Swap(&v.YminusX, cond);\nv.T2d.Select(new(Element).Negate(&v.T2d), &v.T2d, cond);\n" ++
  "return v"

-- A function the rewrites leave alone has no fragment of its own: its
-- surface tree is the parse of its normalized text.
#guard pointSetSurface = fromExternal go "*v = *u;\nreturn v"

/-! ## The point types

  The point file's type declarations as the normalizer writes them
  (`extract_type_decls`, pinned by its selftest
  `selftest_point_types`), parsed: no `_ incomparable` field, no
  `incomparable` declaration, and `Element` unqualified. -/

set_option maxRecDepth 100000 in
def pointTypes : List STypeDecl :=
  fromExternal go_typedecl "type projP1xP1 struct { X Element; Y Element; Z Element; T Element }; type projP2 struct { X Element; Y Element; Z Element }; type Point struct { x Element; y Element; z Element; t Element }; type projCached struct { YplusX Element; YminusX Element; Z Element; T2d Element }; type affineCached struct { YplusX Element; YminusX Element; T2d Element }"

#guard pointTypes.length = 5
-- They are the first of the declarations the link section is built from
-- (the table file's four follow; Tests/Table.lean).
#guard decide (pointTypes = Go.Phase1.Edwards25519.Src.edwards25519LinkOwnTypes.take 5)
#guard pointTypes[2]? =
  some (.defn "Point" (.strct (["x", "y", "z", "t"].map (·, .named none "Element"))))

/-! ## The evaluator on the forms the point functions reach

  Hand-built evaluated trees: `==` on structs, field by field, and refused
  on a value that is not comparable; `&&` on two bools; the whole-struct
  copy `*v = *u`; and the slice literal that a call of a variadic function
  passes. -/

open Go

/-- The empty state. -/
def st0 : State := { env := [], store := { arrays := fun _ => #[] } }

/-- `uint64(n)`. -/
def u64 (n : Nat) : GoExpr := .conv .uint64 (.lit n)

/-- `Element`'s field names. -/
def limbNames : List String := ["l0", "l1", "l2", "l3", "l4"]

/-- `Element` and `Point`, resolved. -/
def eltT : GoType := .strct (limbNames.map (·, .uint64))
def pointT : GoType := .strct (["x", "y", "z", "t"].map (·, eltT))

/-- An `Element` value with limbs `ls`, and its struct literal. -/
def elt (ls : List Nat) : GoValue := .strct ((limbNames.zip ls).map fun (f, n) => (f, .u64 (UInt64.ofNat n)))
def eltLit (ls : List Nat) : GoExpr := .strctLit ((limbNames.zip ls).map fun (f, n) => (f, u64 n))

/-- A `Point` value with coordinates `x`, `y`, `z`, `t`. -/
def pointV (x y z t : List Nat) : GoValue :=
  .strct [("x", elt x), ("y", elt y), ("z", elt z), ("t", elt t)]

/-- The variable `x` after `evalStmts`, or `none` if it stopped abnormally. -/
def varOf (r : Except GoPanic (State × Option GoValue)) (x : String) : Option GoValue :=
  match r with
  | .ok (st, _) => st.env.lookup x
  | .error _ => none

/-- Heap cell `c` after `evalStmts`, or `none` if it stopped abnormally. -/
def cellOf (r : Except GoPanic (State × Option GoValue)) (c : Nat) : Option GoValue :=
  match r with
  | .ok (st, _) => nth? st.heap c
  | .error _ => none

/-- Did `evalStmts` stop with a refusal? -/
def refused (r : Except GoPanic (State × Option GoValue)) : Bool :=
  r matches .error .typeError

/-! ### Struct equality -/

-- Equal, and one limb different.
#guard binVal .eq (elt [1, 2, 3, 4, 5]) (elt [1, 2, 3, 4, 5]) = some (.bool true)
#guard binVal .eq (elt [1, 2, 3, 4, 5]) (elt [1, 2, 3, 4, 6]) = some (.bool false)
#guard binVal .ne (elt [1, 2, 3, 4, 5]) (elt [1, 2, 3, 4, 6]) = some (.bool true)
-- Nested, Point-shaped: equal, and one limb of the last coordinate different.
#guard binVal .eq (pointV [1] [2] [3] [4]) (pointV [1] [2] [3] [4]) = some (.bool true)
#guard binVal .eq (pointV [1, 0, 0, 0, 0] [2, 0, 0, 0, 0] [3, 0, 0, 0, 0] [4, 0, 0, 0, 0])
    (pointV [1, 0, 0, 0, 0] [2, 0, 0, 0, 0] [3, 0, 0, 0, 0] [4, 0, 0, 0, 7]) = some (.bool false)
-- Against the zero value, as `p.x == (Element{})` compares.
#guard evalExpr { st0 with env := [("p", elt [0, 0, 0, 0, 0])] }
    (.bin .eq (.var "p") (eltLit [0, 0, 0, 0, 0])) = some (.bool true)
#guard evalExpr { st0 with env := [("p", elt [0, 1, 0, 0, 0])] }
    (.bin .eq (.var "p") (eltLit [0, 0, 0, 0, 0])) = some (.bool false)
-- No order on structs; different field names are different types.
#guard binVal .lt (elt [1, 2, 3, 4, 5]) (elt [1, 2, 3, 4, 5]) = none
#guard binVal .eq (.strct [("a", .u64 1)]) (.strct [("b", .u64 1)]) = none
-- Pointers name the same location or they do not.
#guard binVal .eq (.hptr 0 []) (.hptr 0 []) = some (.bool true)
#guard binVal .eq (.hptr 0 [.fld "x"]) (.hptr 0 [.fld "y"]) = some (.bool false)
#guard binVal .ne (.ptr ⟨0, "x", []⟩) (.hptr 0 []) = some (.bool true)

/-! ### `==` on a value that is not comparable stops -/

-- A heap slice, alone or inside a struct, and an error inside an array.
#guard binVal .eq (.hslice 0 [] 0 1 1) (.hslice 0 [] 0 1 1) = none
#guard binVal .eq (.strct [("s", .hslice 0 [] 0 1 1)]) (.strct [("s", .hslice 0 [] 0 1 1)]) = none
#guard binVal .eq (.arr [.err none]) (.arr [.err none]) = none
-- In a statement, the comparison of two slices stops evaluation.
#guard refused (evalStmts st0
  [ .varDeclHeap "a" (.array 2 .uint64), .define "s" (.slice (.var "a") (.lit 0) (.lit 2))
  , .define "b" (.bin .eq (.var "s") (.var "s")) ])

/-! ### `&&` -/

#guard [(true, true, true), (true, false, false), (false, true, false), (false, false, false)].all
  fun (a, b, r) => binVal .and (.bool a) (.bool b) == some (.bool r)
-- Both operands are evaluated: a right operand that does not evaluate stops
-- the expression even where Go would not reach it.
#guard evalExpr st0 (.bin .and (.bin .eq (u64 0) (u64 1)) (.var "unbound")) = none
#guard evalExpr st0 (.bin .and (.bin .eq (u64 1) (u64 1)) (.bin .eq (u64 2) (u64 2)))
  = some (.bool true)

/-! ### `*v = *u` copies the value

  After `*v = *u`, a write to `u.x.l0` leaves `v.x.l0` as it was: the two
  cells share nothing. `*v = *v` leaves `v` as it was. -/

def copyBody : List GoStmt :=
  [ .define "u" (.newObj pointT), .define "v" (.newObj pointT)
  , .store (.fld (.fld (.deref (.var "u")) "x") "l0") (u64 7)
  , .store (.deref (.var "v")) (.load (.deref (.var "u")))
  , .store (.fld (.fld (.deref (.var "u")) "x") "l0") (u64 9)
  , .define "vx" (.load (.fld (.fld (.deref (.var "v")) "x") "l0"))
  , .define "ux" (.load (.fld (.fld (.deref (.var "u")) "x") "l0")) ]

#guard varOf (evalStmts st0 copyBody) "vx" = some (.u64 7)
#guard varOf (evalStmts st0 copyBody) "ux" = some (.u64 9)
#guard cellOf (evalStmts st0
    [ .define "v" (.newObj pointT), .store (.fld (.fld (.deref (.var "v")) "x") "l0") (u64 7)
    , .store (.deref (.var "v")) (.load (.deref (.var "v"))) ]) 0
  = some (pointV [7, 0, 0, 0, 0] [0, 0, 0, 0, 0] [0, 0, 0, 0, 0] [0, 0, 0, 0, 0])

/-! ### The slice literal

  `sliceLit t es` appends a cell holding the elements and is a slice of
  all of it. Two heap pointers give a slice of length 2 whose range reads
  both; a second evaluation is a second cell; a frame pointer as an
  element, and an empty literal, stop. -/

def litBody : List GoStmt :=
  [ .define "p" (.newObj eltT), .define "q" (.newObj eltT)
  , .store (.fld (.deref (.var "p")) "l0") (u64 2)
  , .store (.fld (.deref (.var "q")) "l0") (u64 4)
  , .define "s" (.sliceLit (.ptr eltT) [.var "p", .var "q"])
  , .define "n" (.len (.var "s"))
  , .define "acc" (u64 0)
  , .forRange "i" (some "e") (.var "s")
      [.assign "acc" (.bin .add (.var "acc") (.load (.fld (.deref (.var "e")) "l0")))] ]

#guard varOf (evalStmts st0 litBody) "s" = some (.hslice 2 [] 0 2 2)
#guard varOf (evalStmts st0 litBody) "n" = some (.i64 2)
#guard varOf (evalStmts st0 litBody) "acc" = some (.u64 6)
#guard cellOf (evalStmts st0 litBody) 2 = some (.arr [.hptr 0 [], .hptr 1 []])
#guard (match evalStmts st0 (litBody ++ [.define "s2" (.sliceLit (.ptr eltT) [.var "p", .var "q"])]) with
  | .ok (st, _) => st.heap.length == 4 && st.env.lookup "s2" == some (.hslice 3 [] 0 2 2)
  | .error _ => false)
#guard refused (evalStmts st0 [.varDecl "x" eltT, .define "s" (.sliceLit (.ptr eltT) [.addr (.var "x")])])
#guard refused (evalStmts st0 [.define "s" (.sliceLit (.ptr eltT) [])])
-- Only as a whole right-hand side: inside an expression it stops.
#guard refused (evalStmts st0 (litBody.take 2 ++ [.define "n" (.len (.sliceLit (.ptr eltT) [.var "p"]))]))
-- Elements of different kinds stop.
#guard refused (evalStmts st0 (litBody.take 2 ++ [.define "s" (.sliceLit (.ptr eltT) [.var "p", u64 1])]))

end Tests.Point
