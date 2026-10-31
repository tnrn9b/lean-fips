import GoFips140Lean.Go.Lower
import GoFips140Lean.Go.Sexp
import GoFips140Lean.Fips140.SubtleSrc
import GoFips140Lean.Phase1.BitsSrc

/-! # The translation from the surface tree (Phase 1)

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

/-! ## The forms the grammar parses and the evaluated tree does not have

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
-- RE-PINNED when the refusals were reclassified: `lower` reports `Surface.rejectStmt` as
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
  as it says. (Until Phase 1, a refusal became the identifier
  `<refused: construct>`, which an `= none` guard could not tell from the
  evaluator's own refusal.) Since Phase 1 the grammar parses calls,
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
#guard_msgs(error, drop info) in
#check GoTest.lx (fromExternal go "f()")

/-! ## The surface printer agrees with `go-oracle asts`

The string is the line `go-oracle asts` prints for `ConstantTimeByteEq`. -/

#guard Go.Surface.stmtsToSexp byteEqSurface =
  "((ret ((call (ident \"int\") ((binop \">>\" (binop \"-\" (call (ident \"uint32\") ((binop \"^\" (ident \"x\") (ident \"y\")))) (lit 1)) (lit 31)))))))"

/-! ## Whole functions over a package type table

`Go.lowerFn` translates a signature and a body together, so it knows each
name's type: the parameters' from the signature and each `var x T`'s from the
declaration, resolved against the package's type table (`Go.typeTable`). It
uses the types to choose the evaluated form of an index, an address and a
conversion, and to refuse what the evaluator would refuse.

A miniature package: a named integer type, a named array, an alias of the
same array, and a struct holding the named array, declared before it, as
`P256Element` is in fiat. -/

namespace Tests.Lower

open Go Go.Surface

/-- The miniature package's type declarations. -/
def decls : List STypeDecl :=
  [ .defn "S" (.strct [("x", .named none "A")])
  , .defn "U1" (.basic "uint64")
  , .defn "A" (.array 4 (.basic "uint64"))
  , .alias "B" (.array 4 (.basic "uint64")) ]

/-- Its type table: every name resolved to the type it denotes. -/
def tt : TypeTable :=
  [ ("S", .strct [("x", .array 4 .uint64)])
  , ("U1", .uint64)
  , ("A", .array 4 .uint64)
  , ("B", .array 4 .uint64) ]

-- A defined type and an alias resolve alike, and a struct field may name a
-- type declared after the struct.
theorem typeTable_lower_eq : Go.typeTable decls = .ok tt := by rfl

/-- `func f(out1, arg1 *A, c U1)`. -/
def sigF : SSig :=
  { recv := none, name := "f"
    params := [{ names := ["out1", "arg1"], ty := .ptr (.named none "A") },
               { names := ["c"], ty := .named none "U1" }]
    results := [] }

/-- `sigF`'s parameters, resolved. -/
def paramsF : List (String × GoType) :=
  [("out1", .ptr (.array 4 .uint64)), ("arg1", .ptr (.array 4 .uint64)), ("c", .uint64)]

/-- `func (e *S) M(t *S, c int) *S`. -/
def sigM : SSig :=
  { recv := some ("e", .ptr (.named none "S")), name := "M"
    params := [{ names := ["t"], ty := .ptr (.named none "S") },
               { names := ["c"], ty := .basic "int" }]
    results := [.ptr (.named none "S")] }

/-- `sigM`'s parameters, resolved, the receiver first. -/
def paramsM : List (String × GoType) :=
  [("e", .ptr (.strct [("x", .array 4 .uint64)])),
   ("t", .ptr (.strct [("x", .array 4 .uint64)])), ("c", .int)]

-- A named integer conversion `U1(e)` is a conversion to the underlying type.
theorem conv_lower_eq :
    Go.lowerFn tt [] sigF [.define ["y"] [.call (.ident "U1") [.ident "c"]]]
      = .ok { params := paramsF, body := [.define "y" (.conv .uint64 (.var "c"))] } := by
  rfl

-- `x[i]` on `x : *[n]T` loads the element through the pointer, and
-- `x[i] = e` stores through it.
theorem ptrIndex_lower_eq :
    Go.lowerFn tt [] sigF
        [ .define ["y"] [.index (.ident "arg1") (.lit 1)]
        , .assign [.index (.ident "out1") (.lit 0)] [.ident "y"] ]
      = .ok { params := paramsF,
              body := [ .define "y" (.load (.idx (.deref (.var "arg1")) (.lit 1)))
                      , .store (.idx (.deref (.var "out1")) (.lit 0)) (.var "y") ] } := by
  rfl

-- `*p = e` stores through the pointer.
theorem deref_lower_eq :
    Go.lowerFn tt [] { sigF with params := [{ names := ["p"], ty := .ptr (.basic "uint64") },
                                           { names := ["y"], ty := .basic "uint64" }] }
        [.assign [.deref (.ident "p")] [.ident "y"]]
      = .ok { params := [("p", .ptr .uint64), ("y", .uint64)],
              body := [.store (.deref (.var "p")) (.var "y")] } := by
  rfl

-- A bare untyped constant takes the type of where it goes: the element type
-- of a store through a pointer, the pointee of `*p`, a parameter's type for
-- a call argument (from the signature table), and `int` for `x := 5`.
theorem literal_lower_eq :
    Go.lowerFn tt [("g", [.ptr .uint64, .uint64])]
        { sigF with params := sigF.params ++ [{ names := ["p"], ty := .ptr (.basic "uint64") }] }
        [ .assign [.index (.ident "out1") (.lit 1)] [.lit 0xffffffff00000000]
        , .assign [.deref (.ident "p")] [.lit 1]
        , .exprStmt (.call (.ident "g") [.ident "p", .lit 2])
        , .define ["k"] [.lit 5] ]
      = .ok { params := paramsF ++ [("p", .ptr .uint64)],
              body := [ .store (.idx (.deref (.var "out1")) (.lit 1))
                          (.conv .uint64 (.lit 0xffffffff00000000))
                      , .store (.deref (.var "p")) (.conv .uint64 (.lit 1))
                      , .call "g" [.var "p", .conv .uint64 (.lit 2)]
                      , .define "k" (.conv .int (.lit 5)) ] } := by
  rfl

-- `&e.x` on `e : *S` is the address of the field through the pointer, and
-- `&x` of a local is the local's address.
theorem addrField_lower_eq :
    Go.lowerFn tt [] sigM
        [ .varDecl "z" (.basic "uint64")
        , .exprStmt (.call (.ident "g") [.addrOf (.sel (.ident "e") "x"), .addrOf (.ident "z")])
        , .ret [.ident "e"] ]
      = .ok { params := paramsM,
              body := [ .varDecl "z" .uint64
                      , .call "g" [.addr (.fld (.deref (.var "e")) "x"), .addr (.var "z")]
                      , .ret (.var "e") ] } := by
  rfl

-- A pointer conversion `(*B)(&e.x)` between types with one underlying type
-- is erased: `B` and `A` are both `[4]uint64`.
theorem ptrConv_lower_eq :
    Go.lowerFn tt [] sigM
        [ .exprStmt (.call (.ident "g")
            [.call (.deref (.ident "B")) [.addrOf (.sel (.ident "t") "x")]])
        , .ret [.ident "e"] ]
      = .ok { params := paramsM,
              body := [ .call "g" [.addr (.fld (.deref (.var "t")) "x")]
                      , .ret (.var "e") ] } := by
  rfl

-- `x, y = bits.F(…)` is a tuple assignment, and `_` on the left is `none`.
theorem tuple_lower_eq :
    Go.lowerFn tt [] sigF
        [ .varDecl "h" (.basic "uint64")
        , .varDecl "l" (.basic "uint64")
        , .assign [.ident "h", .ident "l"]
            [.call (.sel (.ident "bits") "Mul64") [.ident "c", .index (.ident "arg1") (.lit 3)]]
        , .assign [.ident "_", .ident "l"]
            [.call (.sel (.ident "bits") "Add64") [.ident "h", .ident "l", .lit 0]] ]
      = .ok { params := paramsF,
              body := [ .varDecl "h" .uint64
                      , .varDecl "l" .uint64
                      , .tuple [some (.var "h"), some (.var "l")] .mul64
                          [.var "c", .load (.idx (.deref (.var "arg1")) (.lit 3))]
                      , .tuple [none, some (.var "l")] .add64 [.var "h", .var "l", .lit 0] ] } := by
  rfl

-- `f(args)` as a statement is a call of `f`.
theorem call_lower_eq :
    Go.lowerFn tt [] sigF [.exprStmt (.call (.ident "g") [.ident "out1", .ident "c"])]
      = .ok { params := paramsF, body := [.call "g" [.var "out1", .var "c"]] } := by
  rfl

-- `r.M(args)` on `r : *S` is a call of `"S.M"`, with the receiver first.
theorem method_lower_eq :
    Go.lowerFn tt [("S.M", paramsM.map Prod.snd)] sigM
        [.exprStmt (.call (.sel (.ident "t") "M") [.ident "e", .ident "c"]), .ret [.ident "e"]]
      = .ok { params := paramsM,
              body := [.call "S.M" [.var "t", .var "e", .var "c"], .ret (.var "e")] } := by
  rfl

/-- `lowerFn tt sig body` refuses with exactly this construct and detail. -/
def fnRefusal (sig : SSig) (body : List SStmt) : Option (String × String) :=
  match Go.lowerFn tt [] sig body with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

/-! ### Refusals, one per reason -/

-- A user call in expression position: its result is not lowered.
#guard fnRefusal sigF [.define ["y"] [.call (.ident "g") [.ident "c"]]]
  = some ("call", "call of g in expression position (a call's result is not lowered; want it as a statement)")
-- A named constant (`p256ElementLen`), or any other package-level name.
#guard fnRefusal sigF [.define ["y"] [.ident "K"]]
  = some ("ident", "K is not a parameter or a local (a package-level name, such as a named constant, is not lowered)")
-- A loop.
#guard fnRefusal sigF [.forCount "i" (.lit 4) [.ret []]]
  = some ("forCount", "a loop (lowerFn does not translate loops)")
-- A type outside the table: in the signature, and in a declaration.
#guard fnRefusal { sigF with params := [{ names := ["p"], ty := .ptr (.named (some "nistec") "P") }] } []
  = some ("named", "type nistec.P (from another package, not in the type table)")
#guard fnRefusal sigF [.varDecl "t" (.named none "T")]
  = some ("named", "type T (not in the package's type table)")
-- A pointer conversion between different underlying types.
#guard fnRefusal sigF [.exprStmt (.call (.ident "g") [.call (.deref (.ident "A")) [.addrOf (.ident "c")]])]
  = some ("call", "pointer conversion to *A from a pointer to a different underlying type")
-- `bits.F` in expression position: its two results need a tuple assignment.
#guard fnRefusal sigF [.define ["y"] [.call (.sel (.ident "bits") "Mul64") [.ident "c", .ident "c"]]]
  = some ("call", "bits.Mul64 in expression position (want `x, y = bits.Mul64(…)`)")
-- An index of a name that is not a pointer to an array, an array or a slice.
#guard fnRefusal sigF [.define ["y"] [.index (.ident "c") (.lit 0)]]
  = some ("index", "index of c (want a pointer to an array, an array or a slice)")
-- A pointer held in a variable, which the evaluator refuses.
#guard fnRefusal sigF [.define ["p"] [.addrOf (.ident "c")]]
  = some ("define", "a pointer as the value (no pointer is held in a variable)")
-- A local's address returned: it would outlive the call.
#guard fnRefusal sigM [.varDecl "z" (.basic "uint64"), .ret [.addrOf (.ident "z")]]
  = some ("ret", "the address of a local (it would outlive the call)")
-- An addressed name declared twice, which the evaluator refuses.
#guard fnRefusal sigF
    [ .varDecl "z" (.basic "uint64"), .exprStmt (.call (.ident "g") [.addrOf (.ident "z")])
    , .varDecl "z" (.basic "uint64") ]
  = some ("func", "a name whose address is taken is declared more than once, or two parameters share a name")
-- Several results.
#guard fnRefusal { sigF with results := [.basic "uint64", .basic "uint64"] } []
  = some ("results", "at most one result")
-- A local that redeclares a parameter (Go refuses it in the function's own
-- block), and one that shadows a type or `bits` (Go allows it; refused so a
-- conversion and a `bits` call are recognised without a scope scan).
#guard fnRefusal sigF [.define ["c"] [.lit 1]]
  = some ("define", "a local, c, that redeclares a parameter")
#guard fnRefusal sigF [.varDecl "U1" (.basic "uint64")]
  = some ("varDecl", "a name, U1, that shadows a type or the bits package")
#guard fnRefusal { sigF with params := [{ names := ["bits"], ty := .basic "int" }] } []
  = some ("param", "a name, bits, that shadows a type or the bits package")
-- An untyped constant argument to a function whose signature is not known,
-- and one assigned to a `:=` local, whose type is not inferred.
#guard fnRefusal sigF [.exprStmt (.call (.ident "g") [.lit 1])]
  = some ("exprStmt", "an untyped constant argument to g, whose signature is not in the signature table")
#guard fnRefusal sigF [.define ["y"] [.ident "c"], .assign [.ident "y"] [.lit 1]]
  = some ("assign", "an untyped constant where the type wanted is not known")

-- A `var` whose zero value would be nil: a pointer (and a slice).
#guard fnRefusal sigF [.varDecl "p" (.ptr (.named none "A"))]
  = some ("varDecl", "a type whose zero value is nil (a pointer or a slice)")
#guard fnRefusal sigF [.varDecl "s" (.slice (.basic "byte"))]
  = some ("varDecl", "a type whose zero value is nil (a pointer or a slice)")
-- An assignment, or a compound assignment, to a name of pointer type.
#guard fnRefusal sigF [.assign [.ident "out1"] [.ident "c"]]
  = some ("assign", "assignment to the pointer out1")
#guard fnRefusal sigF [.compound "+=" (.ident "out1") (.ident "c")]
  = some ("compound", "compound assignment to the pointer out1")
-- A pointer-typed name as the value of `:=`.
#guard fnRefusal sigF [.define ["y"] [.ident "arg1"]]
  = some ("define", "a pointer as the value (no pointer is held in a variable)")
-- The `(*[4]uint64)(e)` spelling of a pointer conversion, between different
-- underlying types.
#guard fnRefusal sigF
    [.exprStmt (.call (.ident "g")
      [.call (.typeExpr (.ptr (.array 4 (.basic "uint64")))) [.addrOf (.ident "c")]])]
  = some ("call", "pointer conversion from a pointer to a different underlying type")
-- `bits.F` with the wrong number of arguments, and an F outside the three.
#guard fnRefusal sigF
    [.assign [.ident "a", .ident "b"] [.call (.sel (.ident "bits") "Mul64") [.ident "c"]]]
  = some ("assign", "bits.Mul64 with 1 arguments (want 2)")
#guard fnRefusal sigF
    [.assign [.ident "a", .ident "b"] [.call (.sel (.ident "bits") "Div64") [.ident "c"]]]
  = some ("assign", "bits.Div64 (want Mul64, Add64 or Sub64)")
-- A `var` declaration with several names or initial values.
#guard fnRefusal sigF [.varSpec ["a", "b"] (.basic "uint64") []]
  = some ("varSpec", "a var declaration other than `var x T` (several names, or initial values)")
-- A selector and a dereference as values.
#guard fnRefusal sigM [.define ["y"] [.sel (.ident "e") "x"]]
  = some ("sel", "selector .x as a value (only `&e.x` is lowered)")
#guard fnRefusal sigF [.define ["y"] [.deref (.ident "out1")]]
  = some ("deref", "dereference as a value (only a store through *p is lowered)")
-- A constant out of range for the type it is given.
#guard fnRefusal sigF [.assign [.index (.ident "out1") (.lit 0)] [.lit 18446744073709551616]]
  = some ("assign", "the constant 18446744073709551616 is out of range for its type")
#guard fnRefusal sigF [.define ["y"] [.lit 9223372036854775808]]
  = some ("define", "the constant 9223372036854775808 is out of range for its type")

/-- `lowerFn tt st sig body` refuses with exactly this construct and detail. -/
def fnRefusalWith (st : SigTable) (sig : SSig) (body : List SStmt) : Option (String × String) :=
  match Go.lowerFn tt st sig body with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

-- A method call on `*S` needs the method's signature, with a pointer receiver.
#guard fnRefusalWith [("S.M", [.strct [("x", .array 4 .uint64)], .int])] sigM
    [.exprStmt (.call (.sel (.ident "t") "M") [.ident "c"])]
  = some ("exprStmt", "method S.M, whose receiver is not a pointer")
#guard fnRefusal sigM [.exprStmt (.call (.sel (.ident "t") "M") [.ident "c"])]
  = some ("exprStmt", "method S.M, whose signature is not in the signature table")

/-- `typeTable ds` refuses with exactly this construct and detail. -/
def ttRefusal (ds : List STypeDecl) : Option (String × String) :=
  match Go.typeTable ds with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

-- A type name declared twice, and a cyclic declaration (cut off by the bound).
#guard ttRefusal [.defn "T" (.basic "int"), .alias "T" (.basic "int")]
  = some ("defn", "type T declared more than once")
#guard ttRefusal [.defn "T" (.array 2 (.named none "T"))]
  = some ("named", "type declarations nested deeper than the bound (a cycle?)")

/-! ### More forms, one theorem each -/

/-- `func l(s []byte, c U1) uint64`. -/
def sigL : SSig :=
  { recv := none, name := "l"
    params := [{ names := ["s"], ty := .slice (.basic "byte") },
               { names := ["c"], ty := .named none "U1" }]
    results := [.basic "uint64"] }

/-- `sigL`'s parameters, resolved. -/
def paramsL : List (String × GoType) := [("s", .slice .byte), ("c", .uint64)]

-- A local array is indexed in place, `idx (var a) i`, read and written.
theorem localArray_lower_eq :
    Go.lowerFn tt [] sigL
        [ .varDecl "a" (.named none "A")
        , .assign [.index (.ident "a") (.lit 1)] [.ident "c"]
        , .ret [.index (.ident "a") (.lit 0)] ]
      = .ok { params := paramsL,
              body := [ .varDecl "a" (.array 4 .uint64)
                      , .store (.idx (.var "a") (.lit 1)) (.var "c")
                      , .ret (.load (.idx (.var "a") (.lit 0))) ] } := by
  rfl

-- A slice keeps the slice forms, `index` and `assignIdx`, and a constant
-- stored into it takes the element type.
theorem slice_lower_eq :
    Go.lowerFn tt [] sigL
        [ .define ["y"] [.index (.ident "s") (.lit 0)]
        , .assign [.index (.ident "s") (.lit 1)] [.ident "y"]
        , .assign [.index (.ident "s") (.lit 2)] [.lit 7] ]
      = .ok { params := paramsL,
              body := [ .define "y" (.index (.var "s") (.lit 0))
                      , .assignIdx (.var "s") (.lit 1) (.var "y")
                      , .assignIdx (.var "s") (.lit 2) (.conv .byte (.lit 7)) ] } := by
  rfl

-- `&v.f` of a local struct is the field's address in place.
theorem localStruct_lower_eq :
    Go.lowerFn tt [] sigL
        [ .varDecl "v" (.named none "S")
        , .exprStmt (.call (.ident "g") [.addrOf (.sel (.ident "v") "x")]) ]
      = .ok { params := paramsL,
              body := [ .varDecl "v" (.strct [("x", .array 4 .uint64)])
                      , .call "g" [.addr (.fld (.var "v") "x")] ] } := by
  rfl

-- The `(*[4]uint64)(e)` spelling of a pointer conversion is erased too.
theorem ptrConvType_lower_eq :
    Go.lowerFn tt [] sigM
        [ .exprStmt (.call (.ident "g")
            [.call (.typeExpr (.ptr (.array 4 (.basic "uint64"))))
              [.addrOf (.sel (.ident "t") "x")]])
        , .ret [.ident "e"] ]
      = .ok { params := paramsM,
              body := [ .call "g" [.addr (.fld (.deref (.var "t")) "x")]
                      , .ret (.var "e") ] } := by
  rfl

-- A returned constant takes the result type.
theorem retConst_lower_eq :
    Go.lowerFn tt [] sigL [.ret [.lit 7]]
      = .ok { params := paramsL, body := [.ret (.conv .uint64 (.lit 7))] } := by
  rfl

-- A compound assignment to a local.
theorem compound_lower_eq :
    Go.lowerFn tt [] sigL
        [.varDecl "z" (.basic "uint64"), .compound "+=" (.ident "z") (.ident "c")]
      = .ok { params := paramsL,
              body := [.varDecl "z" .uint64, .compound .add "z" (.var "c")] } := by
  rfl

-- The signature table keys a method as `Program` does, the receiver first.
theorem sigTable_lower_eq : Go.sigTable tt [sigF, sigM]
    = .ok [("f", paramsF.map Prod.snd), ("S.M", paramsM.map Prod.snd)] := by
  rfl

/-! ### Named results and local constants

`func g(x, y uint64) (hi, lo uint64)`, the shape of `bits.Mul64`'s head. -/

/-- `func g(x, y uint64) (hi, lo uint64)`. -/
def sigG : SSig :=
  { recv := none, name := "g"
    params := [{ names := ["x", "y"], ty := .basic "uint64" }]
    results := []
    namedResults := [{ names := ["hi", "lo"], ty := .basic "uint64" }] }

/-- `sigG`'s parameters, resolved. -/
def paramsG : List (String × GoType) := [("x", .uint64), ("y", .uint64)]

#guard Go.resultNames sigG = ["hi", "lo"]
#guard Go.resultNames sigF = []

-- Each named result is a local declared at the start of the body, in order,
-- so it starts at its zero value; a bare `return` is a plain return.
theorem namedResults_lower_eq :
    Go.lowerFn tt [] sigG
        [.assign [.ident "lo"] [.binop "*" (.ident "x") (.ident "y")], .ret []]
      = .ok { params := paramsG,
              body := [ .varDecl "hi" .uint64, .varDecl "lo" .uint64
                      , .assign "lo" (.bin .mul (.var "x") (.var "y")), .retVoid ] } := by
  rfl

-- A local constant is folded to an untyped literal, which replaces each use:
-- beside a `uint64` operand it is typed by the operand, and assigned to a
-- `uint64` result it is converted. A constant may use an earlier one.
theorem constFold_lower_eq :
    Go.lowerFn tt [] sigG
        [ .constDecl "mask32" (.binop "-" (.binop "<<" (.lit 1) (.lit 32)) (.lit 1))
        , .constDecl "top" (.binop ">>" (.ident "mask32") (.lit 31))
        , .define ["x0"] [.binop "&" (.ident "x") (.ident "mask32")]
        , .assign [.ident "hi"] [.ident "top"]
        , .ret [] ]
      = .ok { params := paramsG,
              body := [ .varDecl "hi" .uint64, .varDecl "lo" .uint64
                      , .define "x0" (.bin .and (.var "x") (.lit 4294967295))
                      , .assign "hi" (.conv .uint64 (.lit 1))
                      , .retVoid ] } := by
  rfl

/-- A local constant's folded value, or `none` when the fold refuses. -/
def folded (e : SExpr) : Option Int :=
  match Go.Lower.foldConst "k" [] e with
  | .ok k => some k
  | .error _ => none

-- `const mask32 = 1<<32 - 1`, as the grammar parses it, folds to 2^32 - 1:
-- `<<` binds tighter than `-`.
#guard (match (fromExternal go "const mask32 = 1<<32 - 1" : List SStmt) with
  | [.constDecl "mask32" e] => folded e == some 4294967295
  | _ => false)
-- Untyped arithmetic is over the integers: a negative intermediate is fine.
#guard folded (.binop "+" (.binop "-" (.lit 1) (.lit 2)) (.lit 3)) == some 2
#guard folded (.binop "&^" (.lit 0xff) (.lit 0x0f)) == some 0xf0
-- go/types' limits: a shift count above 1074, and a value of more than 512
-- bits. A bitwise operator on a negative operand, and a unary operator, are
-- refused rather than encoded.
#guard folded (.binop "<<" (.lit 1) (.lit 511)) == some (2 ^ 511)
#guard folded (.binop "<<" (.lit 1) (.lit 512)) == none
#guard folded (.lit (2 ^ 512)) == none
#guard folded (.binop ">>" (.lit 1) (.lit 1075)) == none
#guard folded (.binop "&" (.binop "-" (.lit 1) (.lit 2)) (.lit 1)) == none
#guard folded (.unop "-" (.lit 1)) == none
#guard folded (.binop "/" (.lit 4) (.lit 2)) == none
-- Several names or values parse to the builders' refusal.
#guard Go.Surface.stmtsToSexp (fromExternal go "const a, b = 1, 2" : List SStmt)
  = Go.Surface.stmtsToSexp [Go.Surface.rejectStmt]
-- A constant, then a statement: the constant takes one assignment only.
#guard Go.Surface.stmtsToSexp (fromExternal go "const k = 1; y := k" : List SStmt)
  = "((const \"k\" (lit 1)) (define (\"y\") ((ident \"k\"))))"

-- Refusals: a non-constant operand, a negative constant, and a return with
-- values in a function with named results.
#guard fnRefusal sigG [.constDecl "k" (.ident "x"), .ret []]
  = some ("constDecl", "x in the value of the constant k (want literals and earlier local constants)")
#guard fnRefusal sigG [.constDecl "k" (.binop "-" (.lit 1) (.lit 2)), .ret []]
  = some ("constDecl", "the constant k is negative (-1)")
#guard fnRefusal sigG [.ret [.ident "x", .ident "y"]]
  = some ("ret", "a return with values in a function with named results (want a bare return)")
-- A constant is not assignable, and is declared once.
#guard fnRefusal sigG [.constDecl "k" (.lit 1), .assign [.ident "k"] [.ident "x"]]
  = some ("assign", "k is not a parameter or a local")
#guard fnRefusal sigG [.constDecl "k" (.lit 1), .constDecl "k" (.lit 2)]
  = some ("constDecl", "a name, k, already declared as a constant")
-- Two named results with one name.
#guard fnRefusal { sigG with namedResults := [{ names := ["r", "r"], ty := .basic "uint64" }] } []
  = some ("results", "two named results share a name")

/-- Run a translated function on `args` and read the variables `rs` from its
    frame when the body ends. -/
def runResults (f : GoFunc) (args : List GoValue) (rs : List String) : Option (List GoValue) :=
  match bindParams (f.params.map Prod.fst) args with
  | none => none
  | some env =>
      match evalStmts { env := env, store := { arrays := fun _ => #[] } } f.body with
      | .ok (st', none) => rs.mapM fun r => st'.env.lookup r
      | _ => none

-- A body that assigns only one of two named results: the other reads 0, its
-- zero value, after the bare `return`.
#guard (match Go.lowerFn tt [] sigG
          [.assign [.ident "lo"] [.binop "*" (.ident "x") (.ident "y")], .ret []] with
  | .ok f => runResults f [.u64 3, .u64 5] ["hi", "lo"] == some [.u64 0, .u64 15]
  | .error _ => false)

/-! ### `math/bits` translated whole

`Add64`, `Sub64` and `Mul64`, derived from the pinned source, on values where
their results are known: Go's carry-in 3 and borrow-in 3, and the largest
product. -/

open Go.Phase1.Bits in
#guard runResults bitsAdd64Fn [.u64 0xffffffffffffffff, .u64 0xffffffffffffffff, .u64 3]
    (Go.resultNames bitsAdd64Sig) == some [.u64 1, .u64 1]
open Go.Phase1.Bits in
#guard runResults bitsSub64Fn [.u64 0x8000000000000000, .u64 0x7fffffffffffffff, .u64 3]
    (Go.resultNames bitsSub64Sig) == some [.u64 0xfffffffffffffffe, .u64 0]
open Go.Phase1.Bits in
#guard runResults bitsMul64Fn [.u64 0xffffffffffffffff, .u64 0xffffffffffffffff]
    (Go.resultNames bitsMul64Sig) == some [.u64 0xfffffffffffffffe, .u64 1]
open Go.Phase1.Bits in
#guard runResults bitsMul64Fn [.u64 0x123456789abcdef0, .u64 0xfedcba9876543210]
    (Go.resultNames bitsMul64Sig)
  == some [.u64 ((0x123456789abcdef0 * 0xfedcba9876543210) / 2 ^ 64).toUInt64,
           .u64 ((0x123456789abcdef0 * 0xfedcba9876543210) % 2 ^ 64).toUInt64]

end Tests.Lower
