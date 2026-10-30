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

/-- `Go.Lower.expr e` refuses, naming `construct`. For the expression forms
    the grammar parses and `lower` refuses (calls other than `len`, `min` and
    the seven conversions, selectors, `!`, `&`, `/`, `%`, `&&`, `||`). -/
def exprRefusedAs (e : SExpr) (construct : String) : Bool :=
  match Go.Lower.expr e with
  | .ok _ => false
  | .error r => r.construct == construct

/-- `Go.Lower.expr e` succeeds with exactly `g`. -/
def exprLowersTo (e : SExpr) (g : GoExpr) : Bool :=
  match Go.Lower.expr e with
  | .ok g' => g' == g
  | .error _ => false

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
-- `_` is representable only as an assignment or define target (spec Amendment 15),
-- and the evaluated tree can express neither: it has no discard, and `_ := e`
-- declares no new variable. So `lower` refuses `_` in every position, each
-- with its reason; a `var` name and a loop counter are not targets at all.
#guard refusedAs [SStmt.assign [.ident "_"] [.ident "x"]] "assign"
#guard refusedAs [SStmt.define ["_"] [.ident "x"]] "define"
#guard refusedAs [SStmt.varDecl "_" (.basic "uint64")] "varDecl"
#guard refusedAs [SStmt.forCount "_" (.ident "n") [SStmt.ret []]] "forCount"

/-! ## The forms Task 4 parses and the evaluated tree does not have

Each parses (`Tests/GrammarExpr.lean` pins the trees) and `lower` refuses it
by name. -/

#guard exprRefusedAs (fromExternal go "f()") "call"
#guard exprRefusedAs (fromExternal go "bits.Mul64(x, y)") "call"
#guard exprRefusedAs (fromExternal go "p256Uint1(x)") "call"
-- A conversion of a refused operand is refused for the operand.
#guard exprRefusedAs (fromExternal go "uint64(p256Uint1(x))") "call"
#guard exprRefusedAs (fromExternal go "uint32(x, y)") "call"
#guard exprRefusedAs (fromExternal go "min(a)") "call"
#guard exprRefusedAs (fromExternal go "c.f") "sel"
#guard exprRefusedAs (fromExternal go "a.b.c") "sel"
#guard exprRefusedAs (fromExternal go "!p") "unop"
#guard exprRefusedAs (fromExternal go "&x") "addrOf"
#guard exprRefusedAs (fromExternal go "a / b") "binop"
#guard exprRefusedAs (fromExternal go "a % b") "binop"
#guard exprRefusedAs (fromExternal go "a && b") "binop"
#guard exprRefusedAs (fromExternal go "a || b") "binop"
-- The calls `lower` does recognise, by identifier and arity (spec Amendment 2).
#guard exprLowersTo (fromExternal go "len(s)") (.len (.var "s"))
#guard exprLowersTo (fromExternal go "min(a, b)") (.min2 (.var "a") (.var "b"))
#guard exprLowersTo (fromExternal go "uint32(x)") (.conv .uint32 (.var "x"))

/-! ## Out-of-fragment parses are refused on the derivation path

Texts the grammar parses but the evaluated tree cannot express. The partial
builders used to turn each into `Go.rejectStmt`, refused only when executed;
`lower` refuses the whole body, wherever the statement sits. -/

#guard refusedAs (fromExternal go "a + b = c") "assign"
#guard refusedAs (fromExternal go "len(x) = c") "assign"
-- RE-PINNED in the Task 5 review: `lower` reports `Surface.rejectStmt` as
-- `"rejectStmt"`, no longer as `"define"`.
#guard refusedAs (fromExternal go "a + b := c") "rejectStmt"
#guard refusedAs (fromExternal go "a + b |= c") "compound"
-- A near-miss loop header: the builder's refusal, `Surface.rejectStmt`.
#guard refusedAs (fromExternal go "for i := 0; i <= n; i++ { v |= q }") "rejectStmt"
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

* `lx` lowers an expression parse, and FAILS TO ELABORATE when `lower`
  refuses it: its second argument is the proof that the translation
  succeeds, discharged `by decide` at each use, as `Go.lowered` is. So a
  guard that reads a parse through `lx` can never pass on a `lower` refusal,
  in particular an `evalExpr (lx …) = none` guard always tests the evaluator,
  as it says. (Until Phase 1, Task 4, a refusal became the identifier
  `<refused: construct>`, which an `= none` guard could not tell from the
  evaluator's own refusal.) Since Task 4 the grammar parses calls,
  selectors and operators that `lower` refuses; read those with
  `exprRefusedAs` instead.
* `ls` lowers a statement-list parse statement by statement, recursing into
  loop bodies, and puts `Go.rejectStmt` where `lower` refuses a statement.
  That reproduces what the grammar's partial builders used to produce for an
  out-of-fragment statement, so the guards that pin those refusals, and the
  `containsReject` guards on positions the evaluator never reaches, still say
  what they said. It is a TEST helper only: the derivation uses `Go.lowered`,
  which refuses the whole body instead. -/

namespace GoTest

/-- An expression parse, lowered; a refusal fails at elaboration. See the
    section header. -/
def lx (e : SExpr) (h : (Go.Lower.expr e).isOk = true := by decide) : GoExpr :=
  match hl : Go.Lower.expr e with
  | .ok g => g
  | .error _ => absurd h (by rw [hl]; simp [Except.isOk, Except.toBool])

mutual

/-- One statement of a parse, lowered; `[Go.rejectStmt]` where refused. -/
def lsStmt : SStmt → List GoStmt
  | .forCount i bound body =>
      match i == "_", Go.Lower.expr bound with
      | false, .ok b => [.forCount i b (ls body)]
      | _, _ => [Go.rejectStmt]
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
-- And refuse `_` as a loop counter, as `lower` does.
#guard GoTest.ls [SStmt.forCount "_" (.ident "n") [SStmt.ret []]] == [Go.rejectStmt]

-- `lx` is loud: an expression `lower` refuses does not elaborate through it,
-- so no guard written with `lx` can pass on a refusal.
/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: Tactic `decide` proved that the proposition
  (Lower.expr ((SExpr.ident "f").call [])).isOk = true
is false
-/
#guard_msgs(error) in
#check GoTest.lx (fromExternal go "f()")

/-! ## The surface printer agrees with `go-oracle asts`

The string is the line `go-oracle asts` prints for `ConstantTimeByteEq`. -/

#guard Go.Surface.stmtsToSexp byteEqSurface =
  "((ret ((call (ident \"int\") ((binop \">>\" (binop \"-\" (call (ident \"uint32\") ((binop \"^\" (ident \"x\") (ident \"y\")))) (lit 1)) (lit 31)))))))"
