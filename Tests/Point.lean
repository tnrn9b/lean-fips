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
trees is not tested here. -/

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
-- go/parser reads it, and so does the grammar (`JoinOk`); go-oracle refuses
-- such a head too.
set_option pp.mvars false in
/-- error: Type mismatch when filling in blank 'ps': Type mismatch when filling in blank 'b': failed to synthesize
  JoinOk true VarParam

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
#guard pointTypes[2]? =
  some (.defn "Point" (.strct (["x", "y", "z", "t"].map (·, .named none "Element"))))

end Tests.Point
