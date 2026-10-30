import GoFips140Lean.Go.Lower
import GoFips140Lean.Go.Sexp
import GoFips140Lean.Fips140.SubtleSrc

/-! # The translation from the surface tree (Phase 1, Task 1)

`Go.lower` maps the Go-shaped tree the grammar parses into back onto the
evaluated forms. On today's fragment it must reproduce, constructor for
constructor, the tree the grammar produced before it was retargeted; the
exact-AST guards in `Tests/Derived.lean` pin that tree and stay unedited.

`Except` has no `BEq`, so each check matches on the result. -/

open Go Go.Surface Go.Fips140.Subtle.Src

/-- `lower s` succeeds with exactly `t`. -/
def lowersTo (s : List SStmt) (t : List GoStmt) : Bool :=
  match Go.lower s with
  | .ok t' => t' == t
  | .error _ => false

/-- `lower s` refuses, naming `construct`. -/
def refusedAs (s : List SStmt) (construct : String) : Bool :=
  match Go.lower s with
  | .ok _ => false
  | .error r => r.construct == construct

/-! ## The six `subtle` bodies translate to their derived trees -/

#guard lowersTo compareSurface compareAst
#guard lowersTo selectSurface selectAst
#guard lowersTo byteEqSurface byteEqAst
#guard lowersTo eqSurface eqAst
#guard lowersTo copySurface copyAst
#guard lowersTo lessOrEqSurface lessOrEqAst

/-! ## Refusals name the surface constructor -/

#guard (Go.lower [SStmt.exprStmt (.call (.ident "f") [])]).isOk == false
#guard refusedAs [SStmt.exprStmt (.call (.ident "f") [])] "exprStmt"
-- A call of anything but `len`, `min` or one of the seven conversions.
#guard refusedAs [SStmt.ret [.call (.ident "f") [.lit 1]]] "call"
-- `len` with the wrong arity is not `len`.
#guard refusedAs [SStmt.ret [.call (.ident "len") []]] "call"
-- An operator outside today's fragment.
#guard refusedAs [SStmt.ret [.binop "&&" (.ident "a") (.ident "b")]] "binop"
#guard refusedAs [SStmt.ret [.unop "!" (.ident "a")]] "unop"
#guard refusedAs [SStmt.ret [.sel (.ident "c") "f"]] "sel"
#guard refusedAs [SStmt.ret [.composite none []]] "composite"
#guard refusedAs [SStmt.ret [.addrOf (.ident "a")]] "addrOf"
#guard refusedAs [SStmt.ret [.typeExpr (.basic "int")]] "typeExpr"
-- `_` is a target only, never a value.
#guard refusedAs [SStmt.ret [.ident "_"]] "ident"
-- Several results, several names, several targets: not in today's tree.
#guard refusedAs [SStmt.ret [.lit 1, .lit 2]] "ret"
#guard refusedAs [SStmt.define ["a", "b"] [.lit 1, .lit 2]] "define"
#guard refusedAs [SStmt.assign [.ident "a", .ident "b"] [.lit 1, .lit 2]] "assign"
-- An assignment target that is neither a name nor an index.
#guard refusedAs [SStmt.assign [.binop "+" (.ident "a") (.ident "b")] [.ident "c"]] "assign"
#guard refusedAs [SStmt.compound "|=" (.index (.ident "a") (.lit 0)) (.ident "c")] "compound"
#guard refusedAs [SStmt.incDec (.ident "i") true] "incDec"
#guard refusedAs [SStmt.varDecl "x" (.named none "T")] "varDecl"
-- A refusal inside a loop body refuses the whole body.
#guard refusedAs [SStmt.forCount "i" (.ident "n") [.exprStmt (.ident "x")]] "exprStmt"

/-! ## Out-of-fragment parses are refused on the derivation path

Texts the grammar parses but the evaluated tree cannot express. The partial
builders used to turn each into `Go.rejectStmt`, refused only when executed;
`lower` refuses the whole body, wherever the statement sits. -/

#guard refusedAs (fromExternal go "a + b = c") "assign"
#guard refusedAs (fromExternal go "len(x) = c") "assign"
#guard refusedAs (fromExternal go "a + b := c") "define"
#guard refusedAs (fromExternal go "a + b |= c") "compound"
-- A near-miss loop header: the builder's refusal, `Surface.rejectStmt`.
#guard refusedAs (fromExternal go "for i := 0; i <= n; i++ { v |= q }") "define"
-- Dead code after a `return`, and a zero-trip loop body: still refused.
#guard refusedAs (fromExternal go "return int(7); a + b = c") "assign"
#guard refusedAs (fromExternal go "for i := 0; i < len(e); i++ { a + b = c }") "assign"

/-! ## The forms today's grammar produces, one each -/

#guard lowersTo [SStmt.ret []] [GoStmt.retVoid]
#guard lowersTo [SStmt.varDecl "v" (.basic "uint64")] [GoStmt.varDecl "v" .uint64]
#guard lowersTo [SStmt.assign [.ident "a"] [.ident "b"]] [GoStmt.assign "a" (.var "b")]
#guard lowersTo [SStmt.assign [.index (.ident "s") (.ident "i")] [.lit 0]]
  [GoStmt.assignIdx (.var "s") (.var "i") (.lit 0)]
#guard lowersTo [SStmt.compound "&^=" (.ident "a") (.ident "b")]
  [GoStmt.compound .andNot "a" (.var "b")]
#guard lowersTo [SStmt.ret [.call (.ident "min") [.ident "a", .ident "b"]]]
  [GoStmt.ret (.min2 (.var "a") (.var "b"))]
#guard lowersTo [SStmt.ret [.unop "-" (.ident "a")]] [GoStmt.ret (.neg (.var "a"))]

/-! ## Helpers for the grammar tests

The grammar tests (`GrammarExpr`, `GrammarStmt`, `Rejection`, `Aliasing`)
predate the surface tree and pin the EVALUATED tree each text parses to. They
now read a parse through these two helpers, so every expectation they state is
unchanged.

* `lx` lowers an expression parse. Every expression today's grammar parses
  lowers; a refusal would show up as the identifier `<refused: construct>`,
  which no expectation names, so it cannot pass by accident.
* `ls` lowers a statement-list parse statement by statement, recursing into
  loop bodies, and puts `Go.rejectStmt` where `lower` refuses a statement.
  That reproduces what the grammar's partial builders used to produce for an
  out-of-fragment statement, so the guards that pin those refusals, and the
  `containsReject` guards on positions the evaluator never reaches, still say
  what they said. It is a TEST helper only: the derivation uses `Go.lowered`,
  which refuses the whole body instead. -/

namespace GoTest

/-- An expression parse, lowered. See the section header. -/
def lx (e : SExpr) : GoExpr :=
  match Go.Lower.expr e with
  | .ok g => g
  | .error r => .var s!"<refused: {r.construct}>"

mutual

/-- One statement of a parse, lowered; `[Go.rejectStmt]` where refused. -/
def lsStmt : SStmt → List GoStmt
  | .forCount i bound body =>
      match Go.Lower.expr bound with
      | .ok b => [.forCount i b (ls body)]
      | .error _ => [Go.rejectStmt]
  | s =>
      match Go.Lower.stmt s with
      | .ok g => [g]
      | .error _ => [Go.rejectStmt]

/-- A statement-list parse, lowered statement by statement. -/
def ls : List SStmt → List GoStmt
  | [] => []
  | s :: ss => lsStmt s ++ ls ss

end

end GoTest

-- The helpers agree with `lower` wherever `lower` succeeds.
#guard GoTest.ls compareSurface == compareAst
#guard GoTest.ls copySurface == copyAst
-- And mark a refused statement, in a loop body too.
#guard GoTest.ls [SStmt.exprStmt (.ident "x")] == [Go.rejectStmt]
#guard GoTest.ls [SStmt.forCount "i" (.ident "n") [Go.Surface.rejectStmt]]
  == [GoStmt.forCount "i" (.var "n") [Go.rejectStmt]]

/-! ## The surface printer agrees with `go-oracle asts`

The string is the line `go-oracle asts` prints for `ConstantTimeByteEq`. -/

#guard Go.Surface.stmtsToSexp byteEqSurface =
  "((ret ((call (ident \"int\") ((binop \">>\" (binop \"-\" (call (ident \"uint32\") ((binop \"^\" (ident \"x\") (ident \"y\")))) (lit 1)) (lit 31)))))))"
