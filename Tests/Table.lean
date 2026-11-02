import GoFips140Lean.Go.Sexp
import GoFips140Lean.Phase1.Edwards25519Src

/-! # The edwards25519 lookup tables, parsed

The front end for the table functions of
`reference/go1.24.7/edwards25519/tables.go` in the Phase 1 set
(`projLookupTable.FromP3`, `affineLookupTable.FromP3`, and `FromP3` and
`SelectInto` of `nafLookupTable5` and `nafLookupTable8`): their heads, one
with an `int8` parameter; the four table types, each a struct with one
array field of point elements; and the forms their bodies use, a method call
on an element of an array field and a whole-struct copy through a pointer
with an `int8` index. `int8` is held as `SType.basic "int8"`, as `go-oracle
asts` prints it; nothing here lowers it. Each `#guard` gives the exact
surface tree, read from the generated module where the normalizer emits the
text. -/

open Go.Surface
open Go.Phase1.Edwards25519.Src

namespace Tests.Table

/-- `*T` for a defined type `T`. -/
private def ptrN (n : String) : SType := .ptr (.named none n)

/-- `v.points`. -/
private def points : SExpr := .sel (.ident "v") "points"

/-! ## The heads

  The six heads, as the normalizer emits them (the table file is in
  `SIG_FILES`) and the grammar parses them. `x int8` is a parameter of basic
  type `int8`. -/

#guard nafLookupTable5SelectIntoSigSrc =
  "func (v *nafLookupTable5) SelectInto(dest *projCached, x int8)"
#guard nafLookupTable5SelectIntoSig =
  { recv := some ("v", ptrN "nafLookupTable5"), name := "SelectInto",
    params := [{ names := ["dest"], ty := ptrN "projCached" },
               { names := ["x"], ty := .basic "int8" }],
    results := [] }
#guard nafLookupTable8SelectIntoSig =
  { recv := some ("v", ptrN "nafLookupTable8"), name := "SelectInto",
    params := [{ names := ["dest"], ty := ptrN "affineCached" },
               { names := ["x"], ty := .basic "int8" }],
    results := [] }

-- Printed for the oracle as go-oracle prints Go's `int8`.
#guard nafLookupTable5SelectIntoSig.toSexp =
  "(sig (\"v\" (ptr (named nil \"nafLookupTable5\"))) \"SelectInto\" " ++
  "(((\"dest\") (ptr (named nil \"projCached\"))) ((\"x\") (basic \"int8\"))) ())"

-- Each FromP3 takes `q *Point` and returns nothing.
#guard [projLookupTableFromP3Sig, affineLookupTableFromP3Sig, nafLookupTable5FromP3Sig,
        nafLookupTable8FromP3Sig].map (fun s => (s.recv, s.name, s.params, s.results)) =
  ["projLookupTable", "affineLookupTable", "nafLookupTable5", "nafLookupTable8"].map fun t =>
    (some ("v", ptrN t), "FromP3", [{ names := ["q"], ty := ptrN "Point" }], [])

/-! ## The table types

  The four declarations of the table file, parsed: each a struct whose one
  field `points` is an array of `projCached` or `affineCached`. The table
  file's functions are link functions, so its declarations are among the
  link files' own (`edwards25519LinkOwnTypes`), after the five of the point
  file, and from there in the one list `edwards25519LinkTypes` that gives
  both the link section's type table and its package's declarations. -/

/-- The four table types, as the table file declares them. -/
def tableTypes : List STypeDecl :=
  [ .defn "projLookupTable" (.strct [("points", .array 8 (.named none "projCached"))])
  , .defn "affineLookupTable" (.strct [("points", .array 8 (.named none "affineCached"))])
  , .defn "nafLookupTable5" (.strct [("points", .array 8 (.named none "projCached"))])
  , .defn "nafLookupTable8" (.strct [("points", .array 64 (.named none "affineCached"))]) ]

#guard edwards25519LinkOwnTypes.length = 9
#guard edwards25519LinkOwnTypes.drop 5 = tableTypes
-- They end the link section's declarations, and each of the four names
-- is declared there once.
#guard edwards25519LinkTypes.drop (edwards25519LinkTypes.length - 4) = tableTypes
#guard ["projLookupTable", "affineLookupTable", "nafLookupTable5", "nafLookupTable8"].all
  fun t => (edwards25519LinkTypes.filter fun
    | .defn n _ | .alias n _ => n == t).length == 1

/-! ## `int8` in a body

  A parameter, a conversion (a call of the type's name, as go/parser reads
  it), a negated literal in a conversion, a declaration, an arithmetic shift,
  and a conversion of a parenthesised expression to `uint8`. -/

#guard (fromExternal go "var y int8" : List SStmt) = [.varDecl "y" (.basic "int8")]
#guard (fromExternal go "y := int8(5)" : List SStmt) =
  [.define ["y"] [.call (.ident "int8") [.lit 5]]]
#guard (fromExternal go "y := int8(-128)" : List SStmt) =
  [.define ["y"] [.call (.ident "int8") [.unop "-" (.lit 128)]]]
#guard (fromExternal go "xmask := x >> 7;\nxabs := uint8((x + xmask) ^ xmask)" : List SStmt) =
  [ .define ["xmask"] [.binop ">>" (.ident "x") (.lit 7)]
  , .define ["xabs"] [.call (.ident "uint8")
      [.binop "^" (.binop "+" (.ident "x") (.ident "xmask")) (.ident "xmask")]] ]

/-! ## The bodies

  `SelectInto`: `*dest = v.points[x/2]`, a whole-struct copy through a
  pointer with an `int8` index. `FromP3`: a method call on an element of the
  array field, the receiver element `v.points[i+1]`, whose argument is a
  chain of calls reading `&v.points[i]`. -/

#guard nafLookupTable5SelectIntoSurface =
  [.assign [.deref (.ident "dest")] [.index points (.binop "/" (.ident "x") (.lit 2))]]
#guard nafLookupTable8SelectIntoSurface = nafLookupTable5SelectIntoSurface

/-- The loop body of `projLookupTable.FromP3` with the inner method `inner`
    and its first argument `q`. -/
private def chain (inner : String) (q : SExpr) : SStmt :=
  .exprStmt (.call (.sel (.index points (.binop "+" (.ident "i") (.lit 1))) "FromP3")
    [.call (.sel (.ident "tmpP3") "fromP1xP1")
      [.call (.sel (.ident "tmpP1xP1") inner) [q, .addrOf (.index points (.ident "i"))]]])

/-- `v.points[0].FromP3(q)`. -/
private def first : SStmt := .exprStmt (.call (.sel (.index points (.lit 0)) "FromP3") [.ident "q"])

/-- `n := T{}`. -/
private def zeroOf (n t : String) : SStmt := .define [n] [.composite (some (.named none t)) []]

#guard projLookupTableFromP3Surface =
  [ first, zeroOf "tmpP3" "Point", zeroOf "tmpP1xP1" "projP1xP1"
  , .forCount "i" (.lit 7) [chain "Add" (.ident "q")] ]
#guard affineLookupTableFromP3Surface =
  [ first, zeroOf "tmpP3" "Point", zeroOf "tmpP1xP1" "projP1xP1"
  , .forCount "i" (.lit 7) [chain "AddAffine" (.ident "q")] ]

/-- `q2 := Point{}; q2.Add(q, q)`. -/
private def q2 : List SStmt :=
  [zeroOf "q2" "Point", .exprStmt (.call (.sel (.ident "q2") "Add") [.ident "q", .ident "q"])]

#guard nafLookupTable5FromP3Surface =
  [first] ++ q2 ++ [ zeroOf "tmpP3" "Point", zeroOf "tmpP1xP1" "projP1xP1"
  , .forCount "i" (.lit 7) [chain "Add" (.addrOf (.ident "q2"))] ]
#guard nafLookupTable8FromP3Surface =
  [first] ++ q2 ++ [ zeroOf "tmpP3" "Point", zeroOf "tmpP1xP1" "projP1xP1"
  , .forCount "i" (.lit 63) [chain "AddAffine" (.addrOf (.ident "q2"))] ]

end Tests.Table
