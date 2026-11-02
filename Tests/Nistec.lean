import GoFips140Lean.Go.Sexp
import GoFips140Lean.Phase1.NistecSrc

/-! # The nistec point functions, parsed

The front end for the point functions of `reference/go1.24.7/nistec/p224.go`,
`p256.go`, `p384.go` and `p521.go` and their helpers `p256Square`,
`p384SqrtCandidate`, `p521SqrtCandidate` and the four `pNNNB`: their heads,
the point types (P-256's coordinates are values, the other three curves'
are pointers), and the forms their bodies use. The normalizer writes the
qualifier `fiat` away (`field-qual`), splits `t0, t1 := new(E), new(E)`
(`define-split`), writes `var t0 = new(E)` as `t0 := new(E)`
(`var-define`) and replaces each `pNNNB` body by `return _pNNNB` (`b-var`).
Each `#guard` gives the exact surface tree, read from the generated module
where the normalizer emits the text. Nothing here lowers. -/

open Go.Surface
open Go.Phase1.Nistec.Src

namespace Tests.Nistec

/-- `T`, a defined type of the package. -/
private def nT (n : String) : SType := .named none n

/-- `*T`. -/
private def ptrN (n : String) : SType := .ptr (nT n)

/-- `new(T)`, as go/parser reads it: a call of `new` on the type's name. -/
private def newOf (t : String) : SExpr := .call (.ident "new") [.ident t]

/-- `x.f`. -/
private def selOf (x f : String) : SExpr := .sel (.ident x) f

/-! ## The point types

  The package's type declarations, `fiat.` written away. `P384Point` holds
  three pointer fields, `x, y, z *fiat.P384Element`, one field per name;
  `P256Point` holds its coordinates as values. -/

#guard nistecTypes.length = 11
#guard nistecTypes.filterMap (fun | .defn n _ => some n | .alias _ _ => none) =
  ["P224Point", "p224Table", "P256Point", "p256AffinePoint", "p256OrdElement", "p256Table",
   "p256AffineTable", "P384Point", "p384Table", "P521Point", "p521Table"]
#guard nistecTypes.contains
  (.defn "P384Point" (.strct [("x", ptrN "P384Element"), ("y", ptrN "P384Element"),
                              ("z", ptrN "P384Element")]))
#guard nistecTypes.contains
  (.defn "P256Point" (.strct [("x", nT "P256Element"), ("y", nT "P256Element"),
                              ("z", nT "P256Element")]))
#guard nistecTypes.contains
  (.defn "p256AffinePoint" (.strct [("x", nT "P256Element"), ("y", nT "P256Element")]))
#guard nistecTypes.contains (.defn "p384Table" (.array 15 (ptrN "P384Point")))
#guard nistecPackage = "nistec"

/-! ## The heads

  `p256Sqrt` has a named `bool` result; `p256Square` takes the loop bound
  `n int`, and is written `nistecP256Square` (its manifest `rename`: fiat
  has a `p256Square` of its own, which the P-256 program links beside it);
  `p256B` returns a field element pointer. The heads of `boothW5`
  and `boothW6`, with two unnamed results, are not emitted
  (`SIG_DEFERRED` in tools/normalize-go.py). -/

#guard p256SqrtSigSrc = "func p256Sqrt(e, x *P256Element) (isSquare bool)"
#guard p256SqrtSig =
  { recv := none, name := "p256Sqrt",
    params := [{ names := ["e", "x"], ty := ptrN "P256Element" }],
    results := [], namedResults := [{ names := ["isSquare"], ty := .basic "bool" }] }
#guard nistecP256SquareSigSrc = "func nistecP256Square(e, x *P256Element, n int)"
#guard nistecP256SquareSig =
  { recv := none, name := "nistecP256Square",
    params := [{ names := ["e", "x"], ty := ptrN "P256Element" },
               { names := ["n"], ty := .basic "int" }],
    results := [] }
#guard [p224BSig, p256BSig, p384BSig, p521BSig].map (fun s => (s.name, s.params, s.results)) =
  ["224", "256", "384", "521"].map fun c =>
    (s!"p{c}B", [], [ptrN s!"P{c}Element"])
#guard p384PointAddSig =
  { recv := some ("q", ptrN "P384Point"), name := "Add",
    params := [{ names := ["p1", "p2"], ty := ptrN "P384Point" }],
    results := [ptrN "P384Point"] }
#guard p256PointAddAffineSig.params =
  [{ names := ["p1"], ty := ptrN "P256Point" }, { names := ["p2"], ty := ptrN "p256AffinePoint" },
   { names := ["infinity"], ty := .basic "int" }]
-- Printed for the oracle as go-oracle prints the head of the pinned file
-- with the qualifier written away.
#guard p256SqrtSig.toSexp =
  "(sig nil \"p256Sqrt\" (((\"e\" \"x\") (ptr (named nil \"P256Element\")))) () " ++
  "(((\"isSquare\") (basic \"bool\"))))"

/-! ## Keyed struct literals

  `NewP384Point` returns a literal whose three fields are calls, each `new`
  a fresh cell and `y`'s with a method called on it; `Projective` copies two
  fields of its receiver into a literal that leaves `z` out. -/

#guard newP384PointSurface =
  [.ret [.addrOf (.composite (some (nT "P384Point"))
    [ (some (.ident "x"), newOf "P384Element")
    , (some (.ident "y"), .call (.sel (newOf "P384Element") "One") [])
    , (some (.ident "z"), newOf "P384Element") ])]]
#guard p256AffinePointProjectiveSurface =
  [ .define ["pp"] [.addrOf (.composite (some (nT "P256Point"))
      [(some (.ident "x"), selOf "p" "x"), (some (.ident "y"), selOf "p" "y")])]
  , .exprStmt (.call (.sel (selOf "pp" "z") "One") [])
  , .ret [.ident "pp"] ]

/-! ## Definitions of several names, and `var x = e`

  `t0, t1 := new(E), new(E)` parses as one definition of two names; the
  normalizer writes it as two definitions (`define-split`), and
  `p384SqrtCandidate`'s `var t0 = new(E)` as `t0 := new(E)`
  (`var-define`). -/

#guard (fromExternal go "t0, t1 := new(P256Element), new(P256Element)" : List SStmt) =
  [.define ["t0", "t1"] [newOf "P256Element", newOf "P256Element"]]
#guard p256SqrtSurface.take 3 =
  [ .define ["t0"] [newOf "P256Element"], .define ["t1"] [newOf "P256Element"]
  , .exprStmt (.call (.ident "nistecP256Square") [.ident "t0", .ident "x", .lit 1]) ]
-- Each of its eight calls is renamed, and no other call.
#guard (p256SqrtSurface.filter fun
    | .exprStmt (.call (.ident "nistecP256Square") _) => true
    | _ => false).length = 8
#guard (p256SqrtSurface.filter fun
    | .exprStmt (.call (.ident "p256Square") _) => true
    | _ => false).length = 0
#guard p384SqrtCandidateSurface.take 3 =
  ["t0", "t1", "t2"].map fun t => .define [t] [newOf "P384Element"]

/-! ## The curve constant b, and the bodies that read it

  Each `pNNNB` body is `return _pNNNB`; `p256Polynomial` returns a method's
  result whose argument is `p256B()`. -/

#guard [p224BSurface, p256BSurface, p384BSurface, p521BSurface] =
  ["224", "256", "384", "521"].map fun c => [.ret [.ident s!"_p{c}B"]]
#guard p256PolynomialSurface.getLast? =
  some (.ret [.call (selOf "y2" "Add") [.ident "y2", .call (.ident "p256B") []]])

/-! ## A loop whose bound is a parameter

  `p256Square` squares `n - 1` more times after the first. -/

#guard nistecP256SquareSurface =
  [ .exprStmt (.call (selOf "e" "Square") [.ident "x"])
  , .forFrom "i" 1 (.ident "n") [.exprStmt (.call (selOf "e" "Square") [.ident "e"])] ]

/-! ## Named results returned on both paths

  `p256Sqrt` ends `if t1.Equal(x) != 1 { return false }; e.Set(t0); return
  true`. -/

#guard p256SqrtSurface.drop (p256SqrtSurface.length - 3) =
  [ .ifReturn (.binop "!=" (.call (selOf "t1" "Equal") [.ident "x"]) (.lit 1)) [.ident "false"]
  , .exprStmt (.call (selOf "e" "Set") [.ident "t0"])
  , .ret [.ident "true"] ]

end Tests.Nistec
