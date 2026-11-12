import GoFips140Lean.Go.Lower
import GoFips140Lean.Go.Sexp
import GoFips140Lean.Fips140.SubtleSrc
import GoFips140Lean.Phase1.BitsSrc
import GoFips140Lean.Phase1.ByteorderSrc
import GoFips140Lean.Phase1.Edwards25519FieldSrc
import GoFips140Lean.Phase1.NistecSrc
import GoFips140Lean.Phase1.NistecFiatSrc
import Tests.Point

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
    the eight conversions, selectors, `!`, `&`, `/`, `%`, `&&`, `||`). -/
def exprRefusedAs (e : SExpr) (construct : String) : Bool :=
  match Go.Lower.expr e with
  | .ok _ => false
  | .error r => r.construct == construct

/-- `Go.Lower.expr e` succeeds with exactly `g`. -/
def exprLowersTo (e : SExpr) (g : GoExpr) : Bool :=
  match Go.Lower.expr e with
  | .ok g' => g' == g
  | .error _ => false

/-! ## The `subtle` bodies translate to their derived trees

  Five of the six: `ConstantTimeCompare` calls `ConstantTimeByteEq`, which
  `lower` refuses (it translates no call); it is translated whole by
  `lowerProgFn` (`compareFn`, pinned by `compareFn_eq`). -/

#guard (match Go.lower compareSurface with
  | .error r => r.construct == "call"
  | .ok _ => false)
#guard lowersTo selectSurface selectAst
#guard lowersTo byteEqSurface byteEqAst
#guard lowersTo eqSurface eqAst
#guard lowersTo copySurface copyAst
#guard lowersTo lessOrEqSurface lessOrEqAst

/-! ## Refusals name the surface constructor -/

#guard (Go.lower [SStmt.exprStmt (.call (.ident "f") [])]).isOk == false
#guard refusedAs [SStmt.exprStmt (.call (.ident "f") [])] "exprStmt"
-- A call of anything but `len`, `min` or one of the eight conversions.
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
-- A near-miss loop header. RE-PINNED for the AES block cipher path. Before:
-- the builder's refusal, `Surface.rejectStmt`. Now the general three-clause
-- loop, `SStmt.forThree`, which `lower` refuses by name (`lowerProgFn`
-- translates it with Go's meaning; "Embedded fields, unnamed results,
-- three-clause loops …" below). A header `forThree` does not hold is still
-- the builder's refusal.
#guard refusedAs (fromExternal go "for i := 0; i <= n; i++ { v |= q }") "forThree"
#guard refusedAs (fromExternal go "for i := 0; i <= n; i = i + 2 { v |= q }") "rejectStmt"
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

/-! Some translations below are checked by the kernel (`decide +kernel`):
elaborating them with `rfl` makes the elaborator's own reduction run out of
heartbeats, which the kernel's does not. These instances decide the
equalities. -/

local instance : DecidableEq GoFunc := fun a b =>
  match a, b with
  | ⟨p, s⟩, ⟨p', s'⟩ =>
    if h : p = p' ∧ s = s' then isTrue (by obtain ⟨rfl, rfl⟩ := h; rfl)
    else isFalse (by intro e; injection e with e1 e2; exact h ⟨e1, e2⟩)

local instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun a b =>
    match a, b with
    | .ok x, .ok y =>
        if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; injection e with e1; exact h e1)
    | .error x, .error y =>
        if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; injection e with e1; exact h e1)
    | .ok _, .error _ => isFalse (by intro e; cases e)
    | .error _, .ok _ => isFalse (by intro e; cases e)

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

#guard decide (Go.lowerFn tt [("g", [.ptr .uint64, .uint64])]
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
                      , .define "k" (.conv .int (.lit 5)) ] })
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
  decide +kernel

-- `&e.x` on `e : *S` is the address of the field through the pointer, and
-- `&x` of a local is the local's address.
theorem addrField_lower_eq :
    Go.lowerFn tt [("g", [.ptr (.array 4 .uint64), .ptr .uint64])] sigM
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
    Go.lowerFn tt [("g", [.ptr (.array 4 .uint64)])] sigM
        [ .exprStmt (.call (.ident "g")
            [.call (.deref (.ident "B")) [.addrOf (.sel (.ident "t") "x")]])
        , .ret [.ident "e"] ]
      = .ok { params := paramsM,
              body := [ .call "g" [.addr (.fld (.deref (.var "t")) "x")]
                      , .ret (.var "e") ] } := by
  rfl

#guard decide (Go.lowerFn tt [] sigF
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
                      , .tuple [none, some (.var "l")] .add64 [.var "h", .var "l", .lit 0] ] })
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
  decide +kernel

-- `f(args)` as a statement is a call of `f`.
theorem call_lower_eq :
    Go.lowerFn tt [("g", [.ptr (.array 4 .uint64), .uint64])] sigF [.exprStmt (.call (.ident "g") [.ident "out1", .ident "c"])]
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

/-- `fnRefusal` with the signature table `st`, for a body that calls a
    function `g` whose signature lowering must have (a call whose signature
    is unknown is refused unless no argument could be an `error`). -/
def fnRefusalIn (st : SigTable) (sig : SSig) (body : List SStmt) : Option (String × String) :=
  match Go.lowerFn tt st sig body with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

/-! ### Refusals, one per reason -/

-- A user call in expression position: `lowerFn` knows no package and lifts
-- nothing (see `lowerProgFn` below).
#guard fnRefusal sigF [.define ["y"] [.call (.ident "g") [.ident "c"]]]
  = some ("call", "call of g in expression position (a call's result is not lowered; want it as a statement)")
-- A named constant (`p256ElementLen`), or any other package-level name.
#guard fnRefusal sigF [.define ["y"] [.ident "K"]]
  = some ("ident", "K is not a parameter or a local (a package-level name, such as a named constant, is not lowered)")
-- A loop whose body makes a call and takes the address of the variable its
-- bound reads: the call could move the bound through it. Without the
-- address the call cannot reach the bound's variable, and the loop lowers.
#guard fnRefusalIn [("g", [.ptr .uint64])] sigF [.forCount "i" (.ident "c") [.exprStmt (.call (.ident "g") [.addrOf (.ident "c")])]]
  = some ("forCount", "a loop body that makes a call or writes through a pointer and takes the address of a variable its bound reads")
#guard fnRefusalIn [("g", [.ptr (.array 4 .uint64)])] sigF [.forCount "i" (.ident "c") [.exprStmt (.call (.ident "g") [.ident "out1"])]]
  = none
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
#guard fnRefusalIn [("g", [.ptr .uint64])] sigF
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
-- A `var` declaration with several names and initial values.
#guard fnRefusal sigF [.varSpec ["a", "b"] (.basic "uint64") [.lit 1, .lit 2]]
  = some ("varSpec", "several names with initial values (want one `var x T = e` for each name)")
-- A selector of a name that is not a struct, and a dereference of a name
-- that is not a pointer.
#guard fnRefusal sigF [.define ["y"] [.sel (.ident "c") "x"]]
  = some ("sel", "selector .x as a value (want c a struct or a pointer to one)")
#guard fnRefusal sigF [.define ["y"] [.deref (.ident "c")]]
  = some ("deref", "dereference of c, which is not a pointer")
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
    Go.lowerFn tt [("g", [.ptr (.array 4 .uint64)])] sigL
        [ .varDecl "v" (.named none "S")
        , .exprStmt (.call (.ident "g") [.addrOf (.sel (.ident "v") "x")]) ]
      = .ok { params := paramsL,
              body := [ .varDecl "v" (.strct [("x", .array 4 .uint64)])
                      , .call "g" [.addr (.fld (.var "v") "x")] ] } := by
  rfl

-- The `(*[4]uint64)(e)` spelling of a pointer conversion is erased too.
theorem ptrConvType_lower_eq :
    Go.lowerFn tt [("g", [.ptr (.array 4 .uint64)])] sigM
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

#guard decide (Go.lowerFn tt [] sigG
        [.assign [.ident "lo"] [.binop "*" (.ident "x") (.ident "y")], .ret []]
      = .ok { params := paramsG,
              body := [ .varDecl "hi" .uint64, .varDecl "lo" .uint64
                      , .assign "lo" (.bin .mul (.var "x") (.var "y")), .retVoid ] })
-- Each named result is a local declared at the start of the body, in order,
-- so it starts at its zero value; a bare `return` is a plain return.
theorem namedResults_lower_eq :
    Go.lowerFn tt [] sigG
        [.assign [.ident "lo"] [.binop "*" (.ident "x") (.ident "y")], .ret []]
      = .ok { params := paramsG,
              body := [ .varDecl "hi" .uint64, .varDecl "lo" .uint64
                      , .assign "lo" (.bin .mul (.var "x") (.var "y")), .retVoid ] } := by
  decide +kernel

#guard decide (Go.lowerFn tt [] sigG
        [ .constDecl "mask32" (.binop "-" (.binop "<<" (.lit 1) (.lit 32)) (.lit 1))
        , .constDecl "top" (.binop ">>" (.ident "mask32") (.lit 31))
        , .define ["x0"] [.binop "&" (.ident "x") (.ident "mask32")]
        , .assign [.ident "hi"] [.ident "top"]
        , .ret [] ]
      = .ok { params := paramsG,
              body := [ .varDecl "hi" .uint64, .varDecl "lo" .uint64
                      , .define "x0" (.bin .and (.var "x") (.lit 4294967295))
                      , .assign "hi" (.conv .uint64 (.lit 1))
                      , .retVoid ] })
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
  decide +kernel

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

/-! ## Calls that return values, allocation, package names and loops

`Go.lowerProgFn` translates a function of a program. Given the package's
`Pkg` (`Go.pkgOf`: its functions' result types, its constants and its
variables), it lifts each call whose value is used, each `new(T)`, `&T{…}`
and package variable into a fresh temporary `%tN`, left to right and
innermost first; it returns several results as one struct, which a caller's
`a, b := f(…)` reads back; and it translates loops whose bodies make calls
when the bound is a constant and the counter's address is never taken.

A miniature field package: `type E struct { l0, l1 uint64 }`, a two-limb
`type W struct { lo, hi uint64 }` and a counter `type C struct { n uint64 }`,
with a typed constant and two package variables. -/

namespace Prog

/-- `*E`, as written. -/
def pE : SType := .ptr (.named none "E")
/-- `uint64`, as written. -/
def u64S : SType := .basic "uint64"
/-- `E`, resolved. -/
def eT : GoType := .strct [("l0", .uint64), ("l1", .uint64)]
/-- `C`, resolved. -/
def cT : GoType := .strct [("n", .uint64)]

/-- The package's type table. -/
def ttE : TypeTable :=
  [ ("E", eT), ("W", .strct [("lo", .uint64), ("hi", .uint64)]), ("C", cT) ]

/-- A method on `*E`, its receiver `v`. -/
def mth (n : String) (ps : List SParam) (rs : List SType) : SSig :=
  { recv := some ("v", pE), name := n, params := ps, results := rs }

/-- A plain function. -/
def fn (n : String) (ps : List SParam) (rs : List SType) (nrs : List SParam := []) : SSig :=
  { recv := none, name := n, params := ps, results := rs, namedResults := nrs }

def sigSub : SSig := mth "Sub" [{ names := ["a", "b"], ty := pE }] [pE]
def sigNeg : SSig := mth "Neg" [{ names := ["a"], ty := pE }] [pE]
def sigSel : SSig :=
  mth "Sel" [{ names := ["a", "b"], ty := pE }, { names := ["c"], ty := .basic "int" }] [pE]
def sigIsN : SSig := mth "IsN" [] [.basic "int"]
def sigAbs : SSig := mth "Abs" [{ names := ["u"], ty := pE }] [pE]
def sigSq : SSig := mth "Sq" [{ names := ["x"], ty := pE }] [pE]
def sigPow : SSig := mth "Pow" [{ names := ["x"], ty := pE }] [pE]
def sigSelf : SSig := mth "Self" [] [pE]
def sigMulW : SSig := fn "mulW" [{ names := ["a", "b"], ty := u64S }] [.named none "W"]
def sigSplit : SSig :=
  fn "split" [{ names := ["a"], ty := u64S }] [] [{ names := ["lo", "hi"], ty := u64S }]
def sigPair : SSig := fn "pair" [{ names := ["a"], ty := u64S }] [u64S, u64S]
def sigUse : SSig := fn "use" [{ names := ["c"], ty := u64S }] [u64S]
def sigCf : SSig := fn "cf" [] [u64S]
def sigCg : SSig := fn "cg" [] [u64S]
def sigMain : SSig := fn "main" [] [u64S]
def sigVoid : SSig := fn "void" [] []

/-- The package's signatures. -/
def sigsE : List SSig :=
  [sigSub, sigNeg, sigSel, sigIsN, sigAbs, sigSq, sigPow, sigSelf, sigMulW, sigSplit, sigPair,
   sigUse, sigCf, sigCg, sigMain, sigVoid]

set_option maxRecDepth 100000 in
#guard (Go.sigTable ttE sigsE).isOk
/-- Its signature table. -/
def stE : SigTable := sigTabled ttE sigsE (by decide)

/-- Its constants and variables, as the grammar parses them. The grammar
    has no rule for `var x = e` (see Go/Grammar.lean), so a variable
    `var zero = &E{0, 0}` is given as `zero := &E{0, 0}`. -/
def declsE : List SStmt :=
  fromExternal go "const mask uint64 = (1 << 51) - 1; zero := &E{0, 0}; cnt := &C{0}"

-- The grammar reads `const x T = e`, which `lower` refuses by name (only
-- `lowerFn` and `pkgOf` know the names and types it needs).
#guard declsE = [ .typedConst "mask" u64S (.binop "-" (.binop "<<" (.lit 1) (.lit 51)) (.lit 1))
                , .define ["zero"] [.addrOf (.composite (some (.named none "E"))
                    [(none, .lit 0), (none, .lit 0)])]
                , .define ["cnt"] [.addrOf (.composite (some (.named none "C")) [(none, .lit 0)])] ]
#guard refusedAs (declsE.take 1) "typedConst"
#guard refusedAs [.varInit "zero" (.lit 0)] "varInit"
-- And a loop counting from a constant other than 0, as its own form.
#guard Go.Surface.stmtsToSexp (fromExternal go "for i := 1; i < 5; i++ { x = y }" : List SStmt)
  = "((forfrom \"i\" 1 (lit 5) ((assign ((ident \"x\")) ((ident \"y\"))))))"
#guard refusedAs (fromExternal go "for i := 1; i < 5; i++ { x = y }") "forFrom"

set_option maxRecDepth 100000 in
#guard (Go.pkgOf ttE sigsE declsE).isOk
/-- The package. -/
def pkE : Pkg := pkgOfd ttE sigsE declsE (by decide)

/-- `uint64(n)`. -/
def u64 (n : Nat) : GoExpr := .conv .uint64 (.lit n)

-- A typed constant is folded and keeps its type; a package variable
-- `var x = &T{…}` is a pointer to a cell that starts as `T{…}`; and each
-- function's result types are recorded, a named group giving one per name.
theorem pkgOf_lower_eq : Go.pkgOf ttE sigsE declsE = .ok
    { results := [ ("E.Sub", [pE]), ("E.Neg", [pE]), ("E.Sel", [pE]), ("E.IsN", [.basic "int"])
                 , ("E.Abs", [pE]), ("E.Sq", [pE]), ("E.Pow", [pE]), ("E.Self", [pE])
                 , ("mulW", [.named none "W"]), ("split", [u64S, u64S]), ("pair", [u64S, u64S])
                 , ("use", [u64S]), ("cf", [u64S]), ("cg", [u64S]), ("main", [u64S]), ("void", []) ]
      globals := [("cnt", .ptr (.named none "C")), ("zero", pE)]
      consts := [("mask", 2251799813685247, some .uint64)]
      inits := [("zero", .strctLit [("l0", u64 0), ("l1", u64 0)]),
                ("cnt", .strctLit [("n", u64 0)])] } := by
  rfl


-- A variable built directly as `SStmt.varInit` is the same package variable.
#guard (match Go.pkgOf ttE sigsE (declsE.map fun d => match d with
          | .define [x] [e] => .varInit x e
          | d => d) with
  | .ok p => p.inits == pkE.inits && p.globals == pkE.globals
  | .error _ => false)

/-- `lowerProgFn` in the miniature package. -/
def lp (sig : SSig) (body : List SStmt) : Except Refusal GoFunc :=
  Go.lowerProgFn pkE ttE stE sig body

/-- `*E`, resolved. -/
def peT : GoType := .ptr eT

-- `return v.Sub(zero, a)`: the call is lifted into `%t0`, which is
-- returned; the package variable `zero`, a whole argument, is `global`.
/-- What `liftedCall_lower_eq` pins. -/
def liftedCallFn : GoFunc :=
  { params := [("v", peT), ("a", peT)],
    body := [ .callTo (some (.var "%t0")) "E.Sub" [.var "v", .global "zero", .var "a"]
            , .ret (.var "%t0") ] }

#guard decide (lp sigNeg (fromExternal go "return v.Sub(zero, a)") = .ok liftedCallFn)
theorem liftedCall_lower_eq :
    lp sigNeg (fromExternal go "return v.Sub(zero, a)") = .ok liftedCallFn := by
  decide +kernel

-- Calls run in Go's lexical order, innermost first: `new(E).Neg(u)`, then
-- `u.IsN()`, then `v.Sel(…)`. `new(E)`, a whole receiver, is `newObj`.
/-- What `liftOrder_lower_eq` pins. -/
def liftOrderFn : GoFunc :=
  { params := [("v", peT), ("u", peT)],
    body := [ .callTo (some (.var "%t0")) "E.Neg" [.newObj eT, .var "u"]
            , .callTo (some (.var "%t1")) "E.IsN" [.var "u"]
            , .callTo (some (.var "%t2")) "E.Sel"
                [.var "v", .var "%t0", .var "u", .var "%t1"]
            , .ret (.var "%t2") ] }

#guard decide (lp sigAbs (fromExternal go "return v.Sel(new(E).Neg(u), u, u.IsN())") = .ok liftOrderFn)
theorem liftOrder_lower_eq :
    lp sigAbs (fromExternal go "return v.Sel(new(E).Neg(u), u, u.IsN())") = .ok liftOrderFn := by
  decide +kernel

-- `t := new(E)` is `newObj`, and `t` is then a `*E` whose methods are
-- called with `t` as the receiver.
/-- What `new_lower_eq` pins. -/
def newFn : GoFunc :=
  { params := [("v", peT), ("x", peT)],
    body := [ .define "t" (.newObj eT)
            , .callTo (some (.var "%t0")) "E.Sq" [.var "t", .var "x"]
            , .ret (.var "%t0") ] }

#guard decide (lp sigSq (fromExternal go "t := new(E); return t.Sq(x)") = .ok newFn)
theorem new_lower_eq :
    lp sigSq (fromExternal go "t := new(E); return t.Sq(x)") = .ok newFn := by
  decide +kernel

-- `&E{1, 2}` is a new cell with each field stored into it.
/-- What `addrLit_lower_eq` pins. -/
def addrLitFn : GoFunc :=
  { params := [("v", peT), ("x", peT)],
    body := [ .define "%t0" (.newObj eT)
            , .store (.fld (.deref (.var "%t0")) "l0") (u64 1)
            , .store (.fld (.deref (.var "%t0")) "l1") (u64 2)
            , .define "q" (.var "%t0")
            , .ret (.var "q") ] }

#guard decide (lp sigSq (fromExternal go "q := &E{1, 2}; return q") = .ok addrLitFn)
theorem addrLit_lower_eq :
    lp sigSq (fromExternal go "q := &E{1, 2}; return q") = .ok addrLitFn := by
  decide +kernel

-- A package constant is its typed value; a package variable read inside an
-- expression is lifted (`*zero`); `v.l0` and `a.l0` are fields through the
-- pointers.
/-- What `pkgNames_lower_eq` pins. -/
def pkgNamesFn : GoFunc :=
  { params := [("v", peT), ("a", peT)],
    body := [ .define "%t0" (.global "zero")
            , .store (.deref (.var "v")) (.load (.deref (.var "%t0")))
            , .store (.fld (.deref (.var "v")) "l0")
                (.bin .and (.load (.fld (.deref (.var "a")) "l0"))
                  (.conv .uint64 (.lit 2251799813685247)))
            , .ret (.var "v") ] }

#guard decide (lp sigNeg (fromExternal go "*v = *zero; v.l0 = a.l0 & mask; return v") = .ok pkgNamesFn)
theorem pkgNames_lower_eq :
    lp sigNeg (fromExternal go "*v = *zero; v.l0 = a.l0 & mask; return v") = .ok pkgNamesFn := by
  decide +kernel

-- Struct literals, positional and keyed, every field in order; a `:=` of a
-- struct literal gives the name the struct's type, so its fields can be
-- read.
/-- What `structLit_lower_eq` pins. -/
def structLitFn : GoFunc :=
  { params := [("a", .uint64), ("b", .uint64)],
    body := [ .define "w" (.strctLit [("lo", .var "a"), ("hi", .var "b")])
            , .ret (.strctLit [("lo", .load (.fld (.var "w") "hi")),
                               ("hi", .load (.fld (.var "w") "lo"))]) ] }

#guard decide (lp sigMulW (fromExternal go "w := W{a, b}; return W{lo: w.hi, hi: w.lo}") = .ok structLitFn)
theorem structLit_lower_eq :
    lp sigMulW (fromExternal go "w := W{a, b}; return W{lo: w.hi, hi: w.lo}") = .ok structLitFn := by
  decide +kernel

-- `var p, q E` is a `varDecl` each; `var k uint64 = 3` and `var j = k` are
-- `define`s, the first value given the declared type. The grammar has no
-- rule for `var j = k` (see Go/Grammar.lean), so it is built directly.
/-- What `varForms_lower_eq` pins. -/
def varFormsFn : GoFunc :=
  { params := [("v", peT), ("a", peT)],
    body := [ .varDecl "p" eT, .varDecl "q" eT
            , .define "k" (u64 3), .define "j" (.var "k")
            , .ret (.var "v") ] }

#guard decide (lp sigNeg (fromExternal go "var p, q E; var k uint64 = 3" ++ [.varInit "j" (.ident "k"), .ret [.ident "v"]]) = .ok varFormsFn)
theorem varForms_lower_eq :
    lp sigNeg (fromExternal go "var p, q E; var k uint64 = 3" ++ [.varInit "j" (.ident "k"), .ret [.ident "v"]]) = .ok varFormsFn := by
  decide +kernel

-- Several results are returned as one struct, `%r0`, `%r1`, …: a bare
-- `return` with named results returns them, and `return a, b` its values.
/-- What `namedResults_prog_lower_eq` pins. -/
def namedResults_progFn : GoFunc :=
  { params := [("a", .uint64)],
    body := [ .varDecl "lo" .uint64, .varDecl "hi" .uint64
            , .assign "lo" (.var "a")
            , .assign "hi" (.bin .shr (.var "a") (.lit 1))
            , .ret (.strctLit [("%r0", .var "lo"), ("%r1", .var "hi")]) ] }

#guard decide (lp sigSplit (fromExternal go "lo = a; hi = a >> 1; return") = .ok namedResults_progFn)
theorem namedResults_prog_lower_eq :
    lp sigSplit (fromExternal go "lo = a; hi = a >> 1; return") = .ok namedResults_progFn := by
  decide +kernel

/-- What `results_prog_lower_eq` pins. -/
def results_progFn : GoFunc :=
  { params := [("a", .uint64)],
    body := [ .ret (.strctLit [("%r0", .var "a"),
                               ("%r1", .bin .add (.var "a") (.lit 1))]) ] }

#guard decide (lp sigPair (fromExternal go "return a, a + 1") = .ok results_progFn)
theorem results_prog_lower_eq :
    lp sigPair (fromExternal go "return a, a + 1") = .ok results_progFn := by
  decide +kernel

-- `x, y := split(c)` reads the struct of results back by position into new
-- names; `x, y = pair(y)` into existing ones.
/-- What `multiAssign_lower_eq` pins. -/
def multiAssignFn : GoFunc :=
  { params := [("c", .uint64)],
    body := [ .callTo (some (.var "%t0")) "split" [.var "c"]
            , .define "x" (.load (.fld (.var "%t0") "%r0"))
            , .define "y" (.load (.fld (.var "%t0") "%r1"))
            , .callTo (some (.var "%t1")) "pair" [.var "y"]
            , .assign "x" (.load (.fld (.var "%t1") "%r0"))
            , .assign "y" (.load (.fld (.var "%t1") "%r1"))
            , .ret (.bin .add (.var "x") (.var "y")) ] }

#guard decide (lp sigUse (fromExternal go "x, y := split(c); x, y = pair(y); return x + y") = .ok multiAssignFn)
theorem multiAssign_lower_eq :
    lp sigUse (fromExternal go "x, y := split(c); x, y = pair(y); return x + y") = .ok multiAssignFn := by
  decide +kernel

-- Loops whose bodies make calls, with constant bounds. A method on a local
-- `t : E` takes `&t` as its receiver. `for i := 1; i < 5; i++`, whose body
-- does not read `i`, runs 4 times, as `for i := 0; i < 4; i++` does.
/-- What `loopCalls_lower_eq` pins. -/
def loopCallsFn : GoFunc :=
  { params := [("v", peT), ("x", peT)],
    body := [ .varDecl "t" eT
            , .call "E.Sq" [.addr (.var "t"), .var "x"]
            , .forCount "i" (.conv .int (.lit 4))
                [.call "E.Sq" [.addr (.var "t"), .addr (.var "t")]]
            , .forCount "i" (.conv .int (.lit 4))
                [.call "E.Sq" [.addr (.var "t"), .addr (.var "t")]]
            , .callTo (some (.var "%t0")) "E.Sq" [.var "v", .addr (.var "t")]
            , .ret (.var "%t0") ] }

#guard decide (lp sigPow (fromExternal go
        "var t E; t.Sq(x); for i := 0; i < 4; i++ { t.Sq(&t) }; for i := 1; i < 5; i++ { t.Sq(&t) }; return v.Sq(&t)") = .ok loopCallsFn)
theorem loopCalls_lower_eq :
    lp sigPow (fromExternal go
        "var t E; t.Sq(x); for i := 0; i < 4; i++ { t.Sq(&t) }; for i := 1; i < 5; i++ { t.Sq(&t) }; return v.Sq(&t)") = .ok loopCallsFn := by
  decide +kernel

-- `&E{1, 2}` beside a call: constant fields read nothing a call can change,
-- so building the cell ahead of `v.Sq(a)` is accepted.
/-- What `addrLitCall_lower_eq` pins. -/
def addrLitCallFn : GoFunc :=
  { params := [("v", peT), ("a", peT), ("b", peT)],
    body := [ .define "%t0" (.newObj eT)
            , .store (.fld (.deref (.var "%t0")) "l0") (u64 1)
            , .store (.fld (.deref (.var "%t0")) "l1") (u64 2)
            , .callTo (some (.var "%t1")) "E.Sq" [.var "v", .var "a"]
            , .callTo (some (.var "%t2")) "E.Sel"
                [.var "v", .var "%t0", .var "%t1", .conv .int (.lit 0)]
            , .ret (.var "%t2") ] }

#guard decide (lp sigSub (fromExternal go "return v.Sel(&E{1, 2}, v.Sq(a), 0)") = .ok addrLitCallFn)
theorem addrLitCall_lower_eq :
    lp sigSub (fromExternal go "return v.Sel(&E{1, 2}, v.Sq(a), 0)") = .ok addrLitCallFn := by
  decide +kernel

/-! ### Left-to-right order, observed

  `cf` and `cg` each multiply the counter `cnt.n` by ten and add their own
  digit, then return it. `cf()*100 + cg()` runs `cf` first (giving 1, then
  12): 112. Written the other way round, `cg()*100 + cf()` runs `cg` first
  (2, then 21): 221. -/

/-- The bodies of the counter program, as text. -/
def cfBody : List SStmt := fromExternal go "p := cnt; p.n = p.n*10 + 1; return p.n"
def cgBody : List SStmt := fromExternal go "p := cnt; p.n = p.n*10 + 2; return p.n"

/-- The counter program with the entry `main` given by `mainBody`, when
    every function lowers. -/
def counterProg (mainBody : List SStmt) : Option Program :=
  match lp sigCf cfBody, lp sigCg cgBody, lp sigMain mainBody with
  | .ok f, .ok g, .ok m => some [("cf", f), ("cg", g), ("main", m)]
  | _, _, _ => none

/-- Run `main` of the counter program from an empty state. -/
def runCounter (mainBody : List SStmt) : Option (Option GoValue) :=
  match counterProg mainBody with
  | some prog =>
      match runProgWith pkE.inits prog 5 "main" [] { env := [], store := { arrays := fun _ => #[] } } with
      | .ok (v, _) => some v
      | .error _ => none
  | none => none

#guard runCounter (fromExternal go "return cf()*100 + cg()") = some (some (.u64 112))
#guard runCounter (fromExternal go "return cg()*100 + cf()") = some (some (.u64 221))
-- And the lowered `main` lifts the two calls in that order.
#guard (match lp sigMain (fromExternal go "return cf()*100 + cg()") with
  | .ok f => f.body == [ .callTo (some (.var "%t0")) "cf" [], .callTo (some (.var "%t1")) "cg" []
                       , .ret (.bin .add (.bin .mul (.var "%t0") (.lit 100)) (.var "%t1")) ]
  | .error _ => false)

/-! ### A frame pointer a call returns is not stored

  `t.Self()` on a local `t : E` returns `&t`, a pointer into the caller's
  own frame. The lowered `q := t.Self()` binds it to a temporary and then
  copies it into `q`, a store the evaluator refuses. `new(E).Self()`
  returns a heap pointer, which may be stored. The refusal is the
  evaluator's, at run time, not a named refusal of the translation: which
  kind of pointer a callee returns is not known from its signature (spec
  Amendment 1). -/

def selfBody : List SStmt := fromExternal go "return v"

/-- Run `main` with `Self` from an empty state. -/
def runSelf (mainBody : List SStmt) : Option (Except GoPanic (Option GoValue)) :=
  match lp sigSelf selfBody, lp sigMain mainBody with
  | .ok s, .ok m =>
      some ((runProgWith pkE.inits [("E.Self", s), ("main", m)] 5 "main" []
        { env := [], store := { arrays := fun _ => #[] } }).map Prod.fst)
  | _, _ => none

#guard (runSelf (fromExternal go "var t E; q := t.Self(); return q.l0")
  matches some (.error .typeError))
#guard (runSelf (fromExternal go "q := new(E).Self(); return q.l0")
  matches some (.ok (some (.u64 0))))

/-! ### Refusals, one per reason -/

/-- `lp sig body` refuses with exactly this construct and detail. -/
def lpRefusal (sig : SSig) (body : List SStmt) : Option (String × String) :=
  match lp sig body with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

-- A loop whose body takes its counter's address: a call could change the
-- counter through it. The evaluator's own check refuses it too.
#guard (match Go.lowerProgFn pkE ttE (stE ++ [("g", [.ptr .int])]) sigNeg
    (fromExternal go "for i := 0; i < 4; i++ { g(&i) }; return v") with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none)
  = some ("forCount", "a loop body that takes the address of its counter")
#guard loopBoundSafe "i" (.conv .int (.lit 4)) [.call "g" [.addr (.var "i")]] = false
#guard loopBoundSafe "i" (.conv .int (.lit 4)) [.call "g" [.addr (.var "t")]] = true
-- A loop whose body makes a call, with a bound that is not a constant: the
-- call can change the bound's variable only through its address. (The
-- call has as many arguments as `use` has parameters: a call of a function
-- of the package with any other number is refused before the loop check.)
#guard lpRefusal { sigUse with params := [{ names := ["n"], ty := .basic "int" }] }
    (fromExternal go "for i := 0; i < n; i++ { use(&n) }; return 0")
  = some ("forCount", "a loop body that makes a call or writes through a pointer and takes the address of a variable its bound reads")
#guard lpRefusal { sigUse with params := [{ names := ["n"], ty := .basic "int" }] }
    (fromExternal go "for i := 0; i < n; i++ { void() }; return 0")
  = none
-- A loop from a constant other than 0 whose body reads the counter: refused
-- until the SHA-512 hashing path needed it (`for i := 16; i < 80; i++`),
-- with the detail "a loop from a constant other than 0 whose body uses its
-- counter"; now a fresh counter from 0, each iteration starting with
-- `i := t + 1` (`Lower.fromLoop`, pinned in Gate/Sha512Lower.lean).
#guard (match lp sigNeg (fromExternal go "for i := 1; i < 5; i++ { j := i }; return v") with
  | .ok f => f.body ==
      [ .forCount "%t0" (.conv .int (.lit 4))
          [ .define "i" (.bin .add (.var "%t0") (.conv .int (.lit 1)))
          , .define "j" (.var "i") ]
      , .ret (.var "v") ]
  | .error _ => false)
-- A struct literal with a field missing, out of order, or of a non-struct.
#guard lpRefusal sigNeg (fromExternal go "y := E{1}; return v")
  = some ("composite", "a struct literal without the field l1 (want every field, in declaration order)")
#guard lpRefusal sigNeg (fromExternal go "y := E{l1: 1, l0: 2}; return v")
  = some ("composite", "the field l1 where l0 is wanted (want every field, in declaration order)")
-- A call of a function with no result, or with several, used as a value.
#guard lpRefusal sigUse (fromExternal go "x := void(); return c")
  = some ("call", "a call of void, which returns no value, used as a value")
#guard lpRefusal sigUse (fromExternal go "return pair(c)")
  = some ("call", "a call of pair, which returns several values, in expression position (want `a, b := pair(…)`)")
-- Names that do not match the callee's results.
#guard lpRefusal sigUse (fromExternal go "x, y, z := pair(c); return c")
  = some ("define", "3 names or targets for the 2 results of pair")
-- A call in a guarded return's value runs only when the guard holds.
-- RE-PINNED when a guarded return's value needing a lift was lowered (for
-- AES-GCM's `if … { return errOpen }`). Before: refused, `some ("ifReturn",
-- "a call, new(T) or package variable in a guarded return's value (it would
-- be evaluated whether or not the guard holds)")`. Now the guard opens a
-- block holding the call and the return, so the call runs only when the
-- guard holds, as in Go.
#guard (match lp sigUse (fromExternal go "if c == 0 { return cf() }; return c") with
  | .ok f => f.body.head? == some (.ifElse (.bin .eq (.var "c") (.lit 0))
      [.callTo (some (.var "%t0")) "cf" [], .ret (.var "%t0")] [])
  | .error _ => false)
-- An operand read after a call that could change it: `a.l0` is read
-- through a pointer, after `v.Sq(a)`, and Go does not fix their order.
#guard lpRefusal sigNeg (fromExternal go "y := a.l0 + v.Sq(a).l0; return v")
  = some ("func", "an operand read next to a call in the same statement, which a call could change (Go leaves the order of the two unspecified)")
-- A field of `&E{…}` read through a pointer, beside a call in a later
-- argument. The cell is built where it stands, ahead of the lifted
-- `v.Sq(a)`, while gc reads `a.l0` after the call: with `Sq` setting
-- `a.l0 = 99`, Go passes 99 and building in place would pass 1. Refused.
#guard lpRefusal sigSub (fromExternal go "return v.Sel(&E{a.l0, 0}, v.Sq(a), 0)")
  = some ("func", "an operand read next to a call in the same statement, which a call could change (Go leaves the order of the two unspecified)")
-- Nested: two literals, the call inside the second.
#guard lpRefusal sigSub (fromExternal go "return v.Sel(&E{a.l0, 0}, &E{v.Sq(a).l1, 0}, 0)")
  = some ("func", "an operand read next to a call in the same statement, which a call could change (Go leaves the order of the two unspecified)")
-- The call inside the literal itself, a pointer read after it.
#guard lpRefusal sigSub (fromExternal go "return v.Sel(&E{v.Sq(a).l0, a.l1}, b, 0)")
  = some ("func", "an operand read next to a call in the same statement, which a call could change (Go leaves the order of the two unspecified)")
-- A plain struct literal as an argument beside a call.
#guard lpRefusal sigMulW (fromExternal go "return W{lo: mulW(a, b).lo, hi: a}")
  = none
#guard lpRefusal sigSub (fromExternal go "y := W{a.l0, b.l0}; z := mulW(y.lo, mulW(y.hi, 1).lo); return v")
  = none
#guard lpRefusal sigSub (fromExternal go "z := mulW(a.l0, v.Sq(a).l0); return v")
  = some ("func", "an operand read next to a call in the same statement, which a call could change (Go leaves the order of the two unspecified)")
-- A selector base and an index operand read beside a call.
#guard lpRefusal sigSub (fromExternal go "z := mulW(v.Sq(a).l0, b.l1); return v")
  = some ("func", "an operand read next to a call in the same statement, which a call could change (Go leaves the order of the two unspecified)")
-- A package variable read beside a call is stable: its pointer never
-- changes, and a load through it is still refused.
#guard lpRefusal sigSub (fromExternal go "return v.Sel(zero, v.Sq(a), 0)") = none
#guard lpRefusal sigSub (fromExternal go "return v.Sel(&E{zero.l0, 0}, v.Sq(a), 0)")
  = some ("func", "an operand read next to a call in the same statement, which a call could change (Go leaves the order of the two unspecified)")

/-- `pkgOf ttE sigsE ds` refuses with exactly this construct and detail. -/
def pkgRefusal (ds : List SStmt) : Option (String × String) :=
  match Go.pkgOf ttE sigsE ds with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

-- A package constant that is not a constant expression.
#guard pkgRefusal (fromExternal go "const k = x + 1")
  = some ("constDecl", "x in the value of the constant k (want literals and earlier local constants)")
-- A typed constant out of range for its type.
#guard pkgRefusal (fromExternal go "const k uint32 = 1 << 32")
  = some ("constDecl", "the constant k is out of range for its type")
-- A package variable other than `var x = &T{…}`, and a field missing.
#guard pkgRefusal (fromExternal go "k := 1")
  = some ("varInit", "the package variable k (want `var k = &T{…}` for a struct type T)")
#guard pkgRefusal (fromExternal go "zero := &E{0}")
  = some ("composite", "a struct literal without the field l1 (want every field, in declaration order)")

end Prog

/-! ## Slices, `range`, `break`, two-target assignment and calls between packages

`Go.lowerProgFn` on the forms of the fixed-slice fragment, in a miniature
edwards25519-shaped package `field` (`type Elt struct { l0, …, l4 uint64 }`)
that calls into two packages given to it as a `PkgTable`: `byteorder`, with
Go's `LEPutUint64`, and `subtle`, with Go's `ConstantTimeCompare` and
`ConstantTimeByteEq`. All three are lowered from their source text, each
under its package's name (`Pkg.withName`), and linked into one program
(`runPkgs`), so the checks below run the translations as well as pin them. -/

namespace Slices

/-- `Elt`, resolved. -/
def eltT : GoType :=
  .strct [("l0", .uint64), ("l1", .uint64), ("l2", .uint64), ("l3", .uint64), ("l4", .uint64)]

/-- `field`'s type table: `Elt`, and a counter `C` for the order test. -/
def ttF : TypeTable := [("Elt", eltT), ("C", .strct [("n", .uint64)])]

def sigBytesP : SSig := fromExternal go_sig "func (v *Elt) bytes(out *[32]byte) []byte"
def sigBytes : SSig := fromExternal go_sig "func (v *Elt) Bytes() []byte"
def sigEqual : SSig := fromExternal go_sig "func (v *Elt) Equal(u *Elt) int"
def sigInv : SSig := fromExternal go_sig "func inv(v []byte)"
def sigLow : SSig := fromExternal go_sig "func low(c uint64) byte"
def sigTake : SSig := fromExternal go_sig "func take(p *[]byte)"
def sigTakeB : SSig := fromExternal go_sig "func takeB(s []byte)"
def sigMix : SSig := fromExternal go_sig "func mix(a []byte, b []uint64) int"
def sigGive : SSig := fromExternal go_sig "func give(b []uint64) []byte"
def sigCf : SSig := fromExternal go_sig "func cf() int"
def sigCg : SSig := fromExternal go_sig "func cg() int"
def sigCh : SSig := fromExternal go_sig "func ch() uint64"
def sigCk : SSig := fromExternal go_sig "func ck() uint64"
def sigOrd : SSig := fromExternal go_sig "func ord() uint64"
def sigRun : SSig := fromExternal go_sig "func run() uint64"
def sigBts : SSig := fromExternal go_sig "func bts() []byte"
def sigEqT : SSig := fromExternal go_sig "func eqt() int"
def sigSdm : SSig := fromExternal go_sig "func sdm(a int) int"
def sigFirst : SSig := fromExternal go_sig "func first() int"
def sigShort : SSig := fromExternal go_sig "func short() int"
def sigCp : SSig := fromExternal go_sig "func cp() uint64"

/-- `field`'s signatures. -/
def sigsF : List SSig :=
  [sigBytesP, sigBytes, sigEqual, sigInv, sigLow, sigTake, sigTakeB, sigMix, sigGive, sigCf,
   sigCg, sigCh, sigCk, sigOrd, sigRun, sigBts, sigEqT, sigSdm, sigFirst, sigShort, sigCp]

set_option maxRecDepth 100000 in
#guard (Go.sigTable ttF sigsF).isOk
/-- `field`'s signature table. -/
def stF : SigTable := sigTabled ttF sigsF (by decide)

/-- `byteorder.LEPutUint64` and the two `subtle` functions, as the pinned
    sources declare them. -/
def sigLE : SSig := fromExternal go_sig "func LEPutUint64(b []byte, v uint64)"
def sigCTC : SSig := fromExternal go_sig "func ConstantTimeCompare(x, y []byte) int"
def sigCBE : SSig := fromExternal go_sig "func ConstantTimeByteEq(x, y uint8) int"

set_option maxRecDepth 100000 in
#guard (Go.extTable [] [sigLE]).isOk
set_option maxRecDepth 100000 in
#guard (Go.extTable [] [sigCTC, sigCBE]).isOk
/-- The packages `field` calls into. -/
def ptF : PkgTable :=
  [("byteorder", extTabled [] [sigLE] (by decide)),
   ("subtle", extTabled [] [sigCTC, sigCBE] (by decide))]

-- How `field` sees them: the parameter and result types of each function.
#guard ptF = [("byteorder", [("LEPutUint64", ([.slice .byte, .uint64], []))]),
              ("subtle", [("ConstantTimeCompare", ([.slice .byte, .slice .byte], [.int])),
                          ("ConstantTimeByteEq", ([.uint8, .uint8], [.int]))])]

set_option maxRecDepth 100000 in
#guard (Go.pkgOf ttF sigsF (fromExternal go "cnt := &C{0}")).isOk
/-- `field`, with its counter `cnt`, its imports and its name. -/
def pkF : Pkg :=
  (pkgOfd ttF sigsF (fromExternal go "cnt := &C{0}") (by decide)).withImports ptF |>.withName "field"

/-- `lowerProgFn` in `field`. -/
def lp (sig : SSig) (body : List SStmt) : Except Refusal GoFunc :=
  Go.lowerProgFn pkF ttF stF sig body

/-- `lp sig body` refuses with exactly this construct and detail. -/
def lpRefusal (sig : SSig) (body : List SStmt) : Option (String × String) :=
  match lp sig body with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

/-- `*Elt` and `*[32]byte`, resolved. -/
def pEltT : GoType := .ptr eltT
def pOutT : GoType := .ptr (.array 32 .byte)

/-! ### A local array that is sliced lives on the heap

`var buf [8]byte` with `buf[:]` passed to `byteorder.LEPutUint64`, a call
into another package resolved through the package table: `buf` is declared
with `varDeclHeap`, the slice is of its heap cell, and `buf[1]` reads the
element through the heap pointer. -/

def lowBody : List SStmt :=
  fromExternal go "var buf [8]byte;\nbyteorder.LEPutUint64(buf[:], c);\nreturn buf[1]"

/-- What `sliceLocal_lower_eq` pins. -/
def lowFn : GoFunc :=
  { params := [("c", .uint64)],
    body := [ .varDeclHeap "buf" (.array 8 .byte)
            , .call "byteorder.LEPutUint64"
                [.slice (.addr (.deref (.var "buf"))) (.lit 0) (.lit 8), .var "c"]
            , .ret (.load (.idx (.deref (.var "buf")) (.lit 1))) ] }

#guard decide (lp sigLow lowBody = .ok lowFn)
theorem sliceLocal_lower_eq : lp sigLow lowBody = .ok lowFn := by
  decide +kernel

/-! ### `Bytes`: an array whose address a call receives lives on the heap

`var out [32]byte; return v.bytes(&out)`: `&out` reaches `bytes`, which
slices it (`out[:]`), so `out` is declared on the heap and the call receives
the heap pointer. -/

def bytesHeapBody : List SStmt := fromExternal go "var out [32]byte;\nreturn v.bytes(&out)"

/-- What `heapBytes_lower_eq` pins. -/
def bytesHeapFn : GoFunc :=
  { params := [("v", pEltT)],
    body := [ .varDeclHeap "out" (.array 32 .byte)
            , .callTo (some (.var "%t0")) "field.Elt.bytes" [.var "v", .addr (.deref (.var "out"))]
            , .ret (.var "%t0") ] }

#guard decide (lp sigBytes bytesHeapBody = .ok bytesHeapFn)
theorem heapBytes_lower_eq : lp sigBytes bytesHeapBody = .ok bytesHeapFn := by
  decide +kernel

-- The candidates `heapArrays` gives on the body as lowered before the move:
-- the root of an address a call receives, and of an array that is sliced.
#guard heapArrays [.varDecl "out" (.array 32 .byte),
    .callTo (some (.var "%t0")) "Elt.bytes" [.var "v", .addr (.var "out")]] = ["out"]
#guard (heapArrays [.varDecl "buf" (.array 8 .byte),
    .call "f" [.slice (.addr (.var "buf")) (.lit 0) (.lit 8)]]).contains "buf"
-- A struct whose address a call receives is a candidate, but only arrays
-- declared by `var` are moved (`loopCalls_lower_eq` keeps `var t E`).
#guard heapArrays [.call "E.Sq" [.addr (.var "t"), .var "x"]] = ["t"]
#guard heapArrays [.define "y" (.load (.idx (.var "a") (.lit 0)))] = []

/-! ### `bytes`: a range over an array literal, a nested range with `break`,
and `/` and `%`

The body of edwards25519's `Element.bytes`, without its call of `reduce`.
The array literal is built in a temporary before the loop; the inner loop
ranges over a copy of `buf` (read through its heap pointer); `if off >=
len(out) { break }` is `brkIf`, `len(out)` the constant 32; `bitsOffset/8`
and `bitsOffset%8` are signed `int` division and remainder. -/

def bytesBody : List SStmt :=
  fromExternal go "t := *v;\nvar buf [8]byte;\nfor i, l := range [5]uint64{t.l0, t.l1, t.l2, t.l3, t.l4} {\n    bitsOffset := i * 51;\n    byteorder.LEPutUint64(buf[:], l<<uint(bitsOffset%8));\n    for i, bb := range buf {\n        off := bitsOffset/8 + i;\n        if off >= len(out) {\n            break\n        };\n        out[off] |= bb\n    }\n};\nreturn out[:]"

/-- `t.f` for a limb `f`. -/
def limb (f : String) : GoExpr := .load (.fld (.var "t") f)

/-- What `bytes_lower_eq` pins. -/
def bytesFn : GoFunc :=
  { params := [("v", pEltT), ("out", pOutT)],
    body := [ .define "t" (.load (.deref (.var "v")))
            , .varDeclHeap "buf" (.array 8 .byte)
            , .varDecl "%t0" (.array 5 .uint64)
            , .store (.idx (.var "%t0") (.lit 0)) (limb "l0")
            , .store (.idx (.var "%t0") (.lit 1)) (limb "l1")
            , .store (.idx (.var "%t0") (.lit 2)) (limb "l2")
            , .store (.idx (.var "%t0") (.lit 3)) (limb "l3")
            , .store (.idx (.var "%t0") (.lit 4)) (limb "l4")
            , .forRange "i" (some "l") (.var "%t0")
                [ .define "bitsOffset" (.bin .mul (.var "i") (.lit 51))
                , .call "byteorder.LEPutUint64"
                    [ .slice (.addr (.deref (.var "buf"))) (.lit 0) (.lit 8)
                    , .bin .shl (.var "l") (.conv .uint64 (.bin .mod (.var "bitsOffset") (.lit 8))) ]
                , .forRange "i" (some "bb") (.load (.deref (.var "buf")))
                    [ .define "off" (.bin .add (.bin .div (.var "bitsOffset") (.lit 8)) (.var "i"))
                    , .brkIf (.bin .ge (.var "off") (.conv .int (.lit 32)))
                    , .store (.idx (.deref (.var "out")) (.var "off"))
                        (.bin .or (.load (.idx (.deref (.var "out")) (.var "off"))) (.var "bb")) ] ]
            , .ret (.slice (.var "out") (.lit 0) (.lit 32)) ] }

#guard decide (lp sigBytesP bytesBody = .ok bytesFn)
theorem bytes_lower_eq : lp sigBytesP bytesBody = .ok bytesFn := by
  decide +kernel

/-! ### `InvertEndianness`: a swap in a loop bounded by `len(v)/2`

The body writes elements of `v` through the slice, which changes no
variable, so the bound `len(v)/2`, which reads only `v`'s header, passes the
loop-bound rule (`loopBoundSafe`). The swap is `store2`, which reads both
values and both targets before it writes either. -/

def invBody : List SStmt :=
  fromExternal go "for i := 0; i < len(v)/2; i++ {\n    v[i], v[len(v)-1-i] = v[len(v)-1-i], v[i]\n}"

/-- `len(v)-1-i`. -/
def mirror : GoExpr := .bin .sub (.bin .sub (.len (.var "v")) (.lit 1)) (.var "i")

/-- What `swap_lower_eq` pins. -/
def invFn : GoFunc :=
  { params := [("v", .slice .byte)],
    body := [ .forCount "i" (.bin .div (.len (.var "v")) (.lit 2))
                [ .store2 (.sliceIdx (.var "v") (.var "i")) (.sliceIdx (.var "v") mirror)
                    (.index (.var "v") mirror) (.index (.var "v") (.var "i")) ] ] }

#guard decide (lp sigInv invBody = .ok invFn)
theorem swap_lower_eq : lp sigInv invBody = .ok invFn := by
  decide +kernel

/-! ### `Equal`: `subtle.ConstantTimeCompare` through the package table

`subtle` names no local, so `subtle.ConstantTimeCompare(…)` is the function
of that name in the package table, called by its qualified name; `field`'s
own method `Bytes` is called as `field.Elt.Bytes`, the name linking gives
it. -/

def equalBody : List SStmt :=
  fromExternal go "eBytes := v.Bytes();\ntBytes := u.Bytes();\nreturn subtle.ConstantTimeCompare(eBytes, tBytes)"

/-- What `qualCall_lower_eq` pins. -/
def equalFn : GoFunc :=
  { params := [("v", pEltT), ("u", pEltT)],
    body := [ .callTo (some (.var "%t0")) "field.Elt.Bytes" [.var "v"]
            , .define "eBytes" (.var "%t0")
            , .callTo (some (.var "%t1")) "field.Elt.Bytes" [.var "u"]
            , .define "tBytes" (.var "%t1")
            , .callTo (some (.var "%t2")) "subtle.ConstantTimeCompare" [.var "eBytes", .var "tBytes"]
            , .ret (.var "%t2") ] }

#guard decide (lp sigEqual equalBody = .ok equalFn)
theorem qualCall_lower_eq : lp sigEqual equalBody = .ok equalFn := by
  decide +kernel

-- The edwards25519 spelling, `sa, sv := u.Bytes(), v.Bytes()`: both calls
-- run, in order, before either name is bound.
#guard (match lp sigEqual (fromExternal go "sa, sv := u.Bytes(), v.Bytes();\nreturn subtle.ConstantTimeCompare(sa, sv)") with
  | .ok f => f.body == [ .callTo (some (.var "%t0")) "field.Elt.Bytes" [.var "u"]
                       , .callTo (some (.var "%t1")) "field.Elt.Bytes" [.var "v"]
                       , .define "sa" (.var "%t0"), .define "sv" (.var "%t1")
                       , .callTo (some (.var "%t2")) "subtle.ConstantTimeCompare" [.var "sa", .var "sv"]
                       , .ret (.var "%t2") ]
  | .error _ => false)

/-! ### The three packages, linked and run -/

/-- A translation's function, or the empty function when it refuses (each
    used here is pinned above or checked below to translate). -/
def fnOf : Except Refusal GoFunc → GoFunc
  | .ok f => f
  | .error _ => { params := [], body := [] }

/-- `byteorder.LEPutUint64`, from the pinned source. -/
def leBody : List SStmt :=
  fromExternal go "_ = b[7];\nb[0] = byte(v);\nb[1] = byte(v >> 8);\nb[2] = byte(v >> 16);\nb[3] = byte(v >> 24);\nb[4] = byte(v >> 32);\nb[5] = byte(v >> 40);\nb[6] = byte(v >> 48);\nb[7] = byte(v >> 56)"
set_option maxRecDepth 100000 in
#guard (Go.sigTable [] [sigLE]).isOk
def leFn : Except Refusal GoFunc :=
  Go.lowerProgFn (({} : Pkg).withName "byteorder") [] (sigTabled [] [sigLE] (by decide)) sigLE leBody

-- `_ = b[7]` is evaluated into a temporary, so a short slice stops there,
-- and a slice element is the heap-slice place `sliceIdx`.
#guard (match leFn with
  | .ok f => f.body.take 2 == [ .define "%t0" (.index (.var "b") (.lit 7))
                              , .store (.sliceIdx (.var "b") (.lit 0)) (.conv .byte (.var "v")) ]
  | .error _ => false)

set_option maxRecDepth 100000 in
#guard (Go.pkgOf [] [sigCTC, sigCBE] []).isOk
/-- `subtle`'s package: its result types and its name. -/
def pkS : Pkg := (pkgOfd [] [sigCTC, sigCBE] [] (by decide)).withName "subtle"
set_option maxRecDepth 100000 in
#guard (Go.sigTable [] [sigCTC, sigCBE]).isOk
def stS : SigTable := sigTabled [] [sigCTC, sigCBE] (by decide)
def ctcFn : Except Refusal GoFunc :=
  Go.lowerProgFn pkS [] stS sigCTC (fromExternal go "if len(x) != len(y) {\n    return 0\n};\nvar v byte;\nfor i := 0; i < len(x); i++ {\n    v |= x[i] ^ y[i]\n};\nreturn ConstantTimeByteEq(v, 0)")
def cbeFn : Except Refusal GoFunc :=
  Go.lowerProgFn pkS [] stS sigCBE (fromExternal go "return int((uint32(x^y) - 1) >> 31)")

#guard leFn.isOk && ctcFn.isOk && cbeFn.isOk

/-- The counter functions: each multiplies `cnt.n` by ten and adds its digit. -/
def cfBody : List SStmt := fromExternal go "p := cnt; p.n = p.n*10 + 1; return 0"
def cgBody : List SStmt := fromExternal go "p := cnt; p.n = p.n*10 + 2; return 1"
def chBody : List SStmt := fromExternal go "p := cnt; p.n = p.n*10 + 3; return p.n"
def ckBody : List SStmt := fromExternal go "p := cnt; p.n = p.n*10 + 4; return p.n"

/-- `x := make([]T, k)`, built directly: the grammar does not parse a type
    as a call argument. -/
def mkMake (x t : String) (k : Nat) : SStmt :=
  .define [x] [.call (.ident "make") [.typeExpr (.slice (.basic t)), .lit k]]

/-- `a[f()], a[g()] = h(), k()`: Go evaluates the index operands on the left,
    then the values, left to right, and only then assigns. -/
def ordBody : List SStmt :=
  mkMake "a" "uint64" 2 ::
    fromExternal go "a[cf()], a[cg()] = ch(), ck(); return a[0]*10000 + a[1]"

/-- Five bytes reversed in place: `54321`. -/
def runBody : List SStmt :=
  mkMake "s" "byte" 5 ::
    fromExternal go "s[0] = 1; s[1] = 2; s[2] = 3; s[3] = 4; s[4] = 5; inv(s); return uint64(s[0])*10000 + uint64(s[1])*1000 + uint64(s[2])*100 + uint64(s[3])*10 + uint64(s[4])"

/-- `copy(s[1:], s)` on overlapping operands, as if through a temporary:
    `[1, 1, 2, 3]` and the count 3. -/
def cpBody : List SStmt :=
  mkMake "s" "byte" 4 ::
    fromExternal go "s[0] = 1; s[1] = 2; s[2] = 3; s[3] = 4; n := copy(s[1:], s); return uint64(n)*10000 + uint64(s[0])*1000 + uint64(s[1])*100 + uint64(s[2])*10 + uint64(s[3])"

/-- An element's bytes, through `Bytes`, `bytes` and `byteorder`. -/
def btsBody : List SStmt :=
  fromExternal go "a := &Elt{0x0102030405, 7, 0x123456789, 0, 0x7ffffffffffff}; return a.Bytes()"

/-- `Equal` of two elements with the same limbs, through `subtle`. -/
def eqtBody : List SStmt :=
  fromExternal go "a := &Elt{1, 2, 3, 4, 5}; b := &Elt{1, 2, 3, 4, 5}; c := &Elt{1, 2, 3, 4, 6}; return a.Equal(b)*10 + a.Equal(c)"

/-- Signed `/` and `%`, as Go gives them. -/
def sdmBody : List SStmt := fromExternal go "return a/8*100 + a%8"

/-- A range over a local array that breaks at the first element above 5. -/
def firstBody : List SStmt :=
  fromExternal go "var a [4]uint64; a[0] = 1; a[1] = 9; a[2] = 2; a[3] = 9; k := 0; for i, x := range a { if x > 5 { break }; k = i + 1 }; return k"

/-- `LEPutUint64` on a slice of four bytes: its bounds check stops it. -/
def shortBody : List SStmt :=
  mkMake "s" "byte" 4 :: fromExternal go "byteorder.LEPutUint64(s, 1); return 0"

/-- The program: `field`, `byteorder` and `subtle`. -/
def pkgsAll : List GoPackage :=
  [ { name := "field",
      funcs := [ ("Elt.bytes", fnOf (lp sigBytesP bytesBody)), ("Elt.Bytes", fnOf (lp sigBytes bytesHeapBody))
               , ("Elt.Equal", fnOf (lp sigEqual equalBody)), ("inv", fnOf (lp sigInv invBody))
               , ("cf", fnOf (lp sigCf cfBody)), ("cg", fnOf (lp sigCg cgBody))
               , ("ch", fnOf (lp sigCh chBody)), ("ck", fnOf (lp sigCk ckBody))
               , ("ord", fnOf (lp sigOrd ordBody)), ("run", fnOf (lp sigRun runBody))
               , ("bts", fnOf (lp sigBts btsBody)), ("eqt", fnOf (lp sigEqT eqtBody))
               , ("sdm", fnOf (lp sigSdm sdmBody)), ("first", fnOf (lp sigFirst firstBody))
               , ("short", fnOf (lp sigShort shortBody)), ("cp", fnOf (lp sigCp cpBody)) ],
      globals := pkF.inits }
  , { name := "byteorder", funcs := [("LEPutUint64", fnOf leFn)] }
  , { name := "subtle", funcs := [("ConstantTimeCompare", fnOf ctcFn), ("ConstantTimeByteEq", fnOf cbeFn)] } ]

#guard [ lp sigOrd ordBody, lp sigRun runBody, lp sigBts btsBody, lp sigEqT eqtBody
       , lp sigSdm sdmBody, lp sigFirst firstBody, lp sigShort shortBody, lp sigCp cpBody
       , lp sigCf cfBody, lp sigCg cgBody, lp sigCh chBody, lp sigCk ckBody ].all (·.isOk)

/-- Run a function of the program from an empty state. -/
def runF (f : String) (args : List GoValue) : Except GoPanic (Option GoValue × State) :=
  runPkgs pkgsAll 10 f args { env := [], store := { arrays := fun _ => #[] } }

/-- The value a run returned, if it returned. -/
def resOf : Except GoPanic (Option GoValue × State) → Option GoValue
  | .ok (v, _) => v
  | .error _ => none

/-- The elements of the heap slice a run returned. -/
def sliceVals : Except GoPanic (Option GoValue × State) → Option (List GoValue)
  | .ok (some (.hslice c path off len _), st) => readRange st c path off len
  | _ => none

-- The calls run in the order f, g, h, k: `h` sees 12 and gives 123, `k`
-- gives 1234, and they land in `a[0]` and `a[1]`, the indices `f` and `g`
-- gave.
#guard resOf (runF "field.ord" []) == some (.u64 1231234)
-- And the lowered body lifts them in that order, ahead of the one `store2`.
#guard (match lp sigOrd ordBody with
  | .ok f => (f.body.drop 1).take 5
      == [ .callTo (some (.var "%t0")) "field.cf" [], .callTo (some (.var "%t1")) "field.cg" []
         , .callTo (some (.var "%t2")) "field.ch" [], .callTo (some (.var "%t3")) "field.ck" []
         , .store2 (.sliceIdx (.var "a") (.var "%t0")) (.sliceIdx (.var "a") (.var "%t1"))
             (.var "%t2") (.var "%t3") ]
  | .error _ => false)
-- `InvertEndianness` reverses in place.
#guard resOf (runF "field.run" []) == some (.u64 54321)
-- `n := copy(s[1:], s)` copies three bytes as if through a temporary.
#guard resOf (runF "field.cp" []) == some (.u64 31123)
-- `Bytes` gives the little-endian bytes of the 255-bit value of the limbs.
#guard sliceVals (runF "field.bts" [])
  == some ((List.range 32).map fun j =>
      GoValue.u8 (UInt8.ofNat (((0x0102030405 + 7 * 2 ^ 51 + 0x123456789 * 2 ^ 102
        + 0x7ffffffffffff * 2 ^ 204) / 2 ^ (8 * j)) % 256)))
-- `Equal` is 1 for equal limbs and 0 otherwise, through `subtle`.
#guard resOf (runF "field.eqt" []) == some (.i64 10)
-- Go's `-13/8 = -1` and `-13%8 = -5`.
#guard resOf (runF "field.sdm" [.i64 (-13)]) == some (.i64 (-105))
#guard resOf (runF "field.sdm" [.i64 13]) == some (.i64 105)
-- The range stops at the first element above 5, at index 1.
#guard resOf (runF "field.first" []) == some (.i64 1)
-- A slice too short for `LEPutUint64` stops evaluation.
#guard (runF "field.short" []) matches .error _

/-! ### Refusals, one per reason -/

-- `break` outside a loop, and `if c { break }` outside one.
#guard lpRefusal sigInv (fromExternal go "break") = some ("brk", "break outside a loop")
#guard lpRefusal sigInv (fromExternal go "if len(v) > 1 { break }")
  = some ("ifThen", "`if c { break }` outside a loop")
-- A labelled `break`, and `continue`.
#guard lpRefusal sigInv (fromExternal go "for i := range v { break L }")
  = some ("brk", "the labelled break L")
#guard lpRefusal sigInv (fromExternal go "for i := range v { continue }")
  = some ("cont", "continue (only break leaves a loop early)")
-- An `if` block holding `break` beside another statement, and any other
-- `if` block. RE-PINNED with the general `if`. Before: both refused,
-- "an `if` block that holds `break` beside other statements" and "an `if`
-- block other than `if c { break }`". Now both are `ifElse` with no `else`,
-- the `break` leaving the enclosing loop as in Go (the general `if`, the
-- condition loop, … below).
#guard (match lp sigInv [.forRange "i" none (.ident "v")
    [.ifThen (.binop "<" (.ident "i") (.lit 1)) [.assign [.ident "i"] [.lit 0], .brk none]]] with
  | .ok f => f.body == [.forRange "i" none (.var "v")
      [.ifElse (.bin .lt (.var "i") (.lit 1)) [.assign "i" (.conv .int (.lit 0)), .brk] []]]
  | .error _ => false)
#guard (match lp sigInv [.ifThen (.binop "<" (.lit 0) (.lit 1)) [.ret []]] with
  | .ok f => f.body == [.ifElse (.bin .lt (.lit 0) (.lit 1)) [.retVoid] []]
  | .error _ => false)
-- A loop bound whose name the body assigns (here by re-slicing it).
#guard lpRefusal sigInv (fromExternal go "for i := 0; i < len(v)/2; i++ {\n    v = v[1:]\n}")
  = some ("forCount", "a loop body that assigns its counter or a variable its bound reads")
-- A loop bound whose name the body passes by address to a call, which could
-- change `v`'s header through it.
#guard lpRefusal sigInv (fromExternal go "for i := 0; i < len(v)/2; i++ {\n    take(&v)\n}")
  = some ("forCount", "a loop body that makes a call or writes through a pointer and takes the address of a variable its bound reads")
-- A call that receives `v` itself gets a copy of the header: accepted.
#guard lpRefusal sigInv (fromExternal go "for i := 0; i < len(v)/2; i++ {\n    takeB(v)\n}") = none
-- `make` with a length that is not a constant, and any other `make`.
#guard lpRefusal sigLow [.define ["n"] [.lit 4],
    .define ["s"] [.call (.ident "make") [.typeExpr (.slice (.basic "byte")), .ident "n"]], .ret [.lit 0]]
  = some ("call", "make with a length that is not a constant")
#guard lpRefusal sigLow [.define ["s"] [.call (.ident "make") [.typeExpr (.slice (.basic "byte"))]],
    .ret [.lit 0]]
  = some ("call", "make other than make([]T, k)")
-- `append`. RE-PINNED with `append`. Before: refused, "append (a slice
-- that grows is not modelled)". Now `appendTo`, the constant given the
-- element type; `append` used as a value is still refused.
#guard (match lp sigInv (fromExternal go "v = append(v, 1)") with
  | .ok f => f.body == [.appendTo (.var "v") (.var "v") [.conv .byte (.lit 1)]]
  | .error _ => false)
-- RE-PINNED with the statement forms of `append`. Before: "append (a slice
-- that grows is not modelled)"; the detail now names the forms translated.
#guard lpRefusal sigInv (fromExternal go "takeB(append(v, 1))")
  = some ("call", "append used as a value (want `x = append(…)`, `x := append(…)` or `return append(…)`)")
#guard lpRefusal sigInv (fromExternal go "append(v, 1);\nreturn 0")
  = some ("exprStmt", "append used as a value (want `x = append(…)`, `x := append(…)` or `return append(…)`)")
-- `errors.New` with an argument that is not a constant string, and with one.
#guard lpRefusal sigLow (fromExternal go "e := errors.New(c); return 0")
  = some ("call", "errors.New with an argument that is not a constant string")
#guard (match lp sigLow [.define ["e"] [.call (.sel (.ident "errors") "New") [.str "boom"]],
    .ifReturn (.binop "!=" (.ident "e") (.ident "nil")) [.lit 1], .ret [.lit 0]] with
  | .ok f => f.body == [ .define "e" (.errNew "boom")
                       , .ifReturn (.bin .ne (.var "e") .errNil) (.conv .byte (.lit 1))
                       , .ret (.conv .byte (.lit 0)) ]
  | .error _ => false)
-- A division by the constant zero, which Go refuses at compile time.
#guard lpRefusal sigSdm (fromExternal go "return a / 0 + 1 / 0")
  = some ("binop", "division by the constant zero (Go refuses it at compile time)")
-- A range key `_` is a fresh temporary, which the body cannot name; a
-- range over a pointer is refused.
#guard (match lp sigInv (fromExternal go "for _, x := range v { x = 1 }") with
  | .ok f => f.body == [.forRange "%t0" (some "x") (.var "v") [.assign "x" (.conv .byte (.lit 1))]]
  | .error _ => false)
#guard lpRefusal sigTake [.forRange "i" none (.ident "p") []]
  = some ("forRange", "range over a pointer (want an array or a slice)")

/-! ### Element types are kept

Lowering never puts a `[]uint64` where a `[]byte` is meant: not by an
assignment, a two-target assignment, a call argument, a `copy` or a return.
The evaluator does not tell heap slices of different element types apart
(`sameKind`), so this is checked here. -/

#guard lpRefusal sigMix (fromExternal go "a = b; return 0")
  = some ("assign", "a slice of one element type where a slice of another is wanted")
#guard lpRefusal sigMix (fromExternal go "a = b[1:]; return 0")
  = some ("assign", "a slice of one element type where a slice of another is wanted")
#guard lpRefusal sigMix (fromExternal go "a, b = b, a; return 0")
  = some ("assign", "a slice of one element type where a slice of another is wanted")
#guard lpRefusal sigMix (fromExternal go "takeB(b); return 0")
  = some ("exprStmt", "a slice of one element type where a slice of another is wanted")
#guard lpRefusal sigMix (fromExternal go "return subtle.ConstantTimeCompare(a, b)")
  = some ("call", "a slice of one element type where a slice of another is wanted")
#guard lpRefusal sigMix (fromExternal go "copy(a, b); return 0")
  = some ("exprStmt", "copy between slices of different element types")
#guard lpRefusal sigGive (fromExternal go "return b")
  = some ("ret", "a slice of one element type where a slice of another is wanted")
-- The same statements with matching element types are accepted.
#guard lpRefusal sigMix (fromExternal go "a = a[1:]; takeB(a); copy(a, a); return subtle.ConstantTimeCompare(a, a)") = none

/-! ### The order check after a single call (`afterCallReads`)

An element read of the result of a statement's only call is ordered after
the call in Go too, so it is accepted; a second call, or a read of anything a
call could change, is still refused. -/

/-- The refusal of an operand read next to a call. -/
def orderRefusal : Option (String × String) :=
  some ("func", "an operand read next to a call in the same statement, which a call " ++
    "could change (Go leaves the order of the two unspecified)")

-- Accepted: one call, an element of its result read after it.
#guard lpRefusal sigEqual (fromExternal go "return int(v.Bytes()[0] & 1)") = none
-- Refused: a second call follows, so the first result's element read and
-- the second call are unordered in Go.
#guard lpRefusal sigEqual (fromExternal go "return int(v.Bytes()[0]) + int(u.Bytes()[0])")
  = orderRefusal
-- Refused: a slice element the call could write, beside the call...
#guard lpRefusal sigMix (fromExternal go "return int(a[0] + bts()[0])") = orderRefusal
-- ... and as the index of the call's result, which is still checked.
#guard lpRefusal sigMix (fromExternal go "return int(bts()[a[0]])") = orderRefusal

/-! ### Named results of pointer type

In a program a named result of pointer or slice type is not declared (its
zero value is nil). Every named result is checked as a local's name is, so it
cannot shadow a package variable, and a body that names an undeclared one, a
bare `return` included, is refused. -/

def sigShadow : SSig := fromExternal go_sig "func (v *Elt) F(u *Elt) (cnt *C, n int)"
def sigRes : SSig := fromExternal go_sig "func (v *Elt) G(u *Elt) (r *Elt, n int)"

-- A result named like the package variable `cnt` is refused, whether or not
-- the body reads it.
#guard lpRefusal sigShadow (fromExternal go "return cnt, 1")
  = some ("results", "a name, cnt, that shadows a package-level constant or variable")
#guard lpRefusal sigShadow (fromExternal go "return u, 1")
  = some ("results", "a name, cnt, that shadows a package-level constant or variable")
-- An undeclared pointer result that a bare return returns is refused by the
-- named-result check, after a loop as well as alone.
#guard lpRefusal sigRes (fromExternal go "for i := 0; i < 2; i++ {\n    n = n + i\n};\nreturn")
  = some ("results",
  "a named result of pointer or slice type that the body names, or that a bare return returns (its zero value nil is not modelled)")
#guard lpRefusal sigRes (fromExternal go "n = 1; return") = some ("results",
  "a named result of pointer or slice type that the body names, or that a bare return returns (its zero value nil is not modelled)")
-- Read by its name, it is refused earlier, as a name that is neither a
-- parameter nor a local: an undeclared result is not in scope.
#guard lpRefusal sigRes (fromExternal go "n = 1; return r, n")
  = some ("ident", "r is not a parameter or a local (a package-level name, such as a named constant, is not lowered)")
-- Returning values explicitly, without naming it, is accepted.
#guard lpRefusal sigRes (fromExternal go "return v, 1") = none

end Slices

/-! ## The edwards25519 points

`Go.lowerProgFn` on the point functions of edwards25519.go, from their real
source bodies (`<prefix>Surface` in GoFips140Lean/Phase1/Edwards25519Src.lean),
in a set with the field's `Element` methods, all unqualified:

* one type table for `Element`, `uint128` and the five point types, which
  the package is also given as written (`Pkg.withTypes`), so that `v.X` is
  known to be an `Element` and `v.X.Multiply(…)` calls `Element.Multiply`;
* struct locals whose address is taken on the heap (`Pkg.withHeapStructs`);
* the signatures of the 12 field callees and of the 26 point functions,
  `checkInitialized`'s marked variadic, so `pkgOf` lists it in
  `Pkg.variadic` and a call of it passes a slice literal;
* `identity`, `generator` and `d2` as package variables, stood in for by
  struct literals (their values come with the generated module).

Every one of the 25 functions and `checkInitialized` lowers; five are
pinned exactly (three as theorems, `Point.Equal` and `checkInitialized` by
`#guard`), and the heap and the slice literal are checked in the shapes the
point functions use. -/

namespace Points

open Go.Phase1.Edwards25519.Src Go.Phase1.Edwards25519Field.Src

/-- The field's type declarations and the point types, as written. -/
def tys : List STypeDecl := edwards25519FieldTypes ++ Tests.Point.pointTypes

set_option maxRecDepth 100000 in
#guard (Go.typeTable tys).isOk
set_option maxRecDepth 100000 in
/-- Their type table. -/
def tt : TypeTable := typeTabled tys (by decide)

/-- The field callees the point functions make. -/
def fieldSigs : List SSig :=
  [ elementZeroSig, elementOneSig, elementAddSig, elementSubtractSig, elementNegateSig
  , elementInvertSig, elementSetSig, elementSelectSig, elementSwapSig, elementMultiplySig
  , elementSquareSig, elementEqualSig ]

/-- The point functions, the 25 and `checkInitialized`, with their bodies. -/
def pointFns : List (SSig × List SStmt) :=
  [ (projP2ZeroSig, projP2ZeroSurface), (newIdentityPointSig, newIdentityPointSurface)
  , (newGeneratorPointSig, newGeneratorPointSurface), (projCachedZeroSig, projCachedZeroSurface)
  , (affineCachedZeroSig, affineCachedZeroSurface), (pointSetSig, pointSetSurface)
  , (projP2FromP1xP1Sig, projP2FromP1xP1Surface), (projP2FromP3Sig, projP2FromP3Surface)
  , (pointFromP1xP1Sig, pointFromP1xP1Surface), (pointFromP2Sig, pointFromP2Surface)
  , (projCachedFromP3Sig, projCachedFromP3Surface), (affineCachedFromP3Sig, affineCachedFromP3Surface)
  , (pointAddSig, pointAddSurface), (pointSubtractSig, pointSubtractSurface)
  , (projP1xP1AddSig, projP1xP1AddSurface), (projP1xP1SubSig, projP1xP1SubSurface)
  , (projP1xP1AddAffineSig, projP1xP1AddAffineSurface)
  , (projP1xP1SubAffineSig, projP1xP1SubAffineSurface)
  , (projP1xP1DoubleSig, projP1xP1DoubleSurface), (pointNegateSig, pointNegateSurface)
  , (pointEqualSig, pointEqualSurface), (projCachedSelectSig, projCachedSelectSurface)
  , (affineCachedSelectSig, affineCachedSelectSurface)
  , (projCachedCondNegSig, projCachedCondNegSurface)
  , (affineCachedCondNegSig, affineCachedCondNegSurface)
  , (checkInitializedSig, checkInitializedSurface) ]

/-- Every signature of the set. -/
def sigs : List SSig := fieldSigs ++ pointFns.map Prod.fst

set_option maxRecDepth 100000 in
#guard (Go.sigTable tt sigs).isOk
set_option maxRecDepth 100000 in
/-- Its signature table. -/
def st : SigTable := sigTabled tt sigs (by decide)

/-- The package variables, stood in for: a struct literal for each. -/
def decls : List SStmt :=
  fromExternal go "identity := &Point{Element{0, 0, 0, 0, 0}, Element{1, 0, 0, 0, 0}, Element{1, 0, 0, 0, 0}, Element{0, 0, 0, 0, 0}}; generator := &Point{Element{0, 0, 0, 0, 0}, Element{1, 0, 0, 0, 0}, Element{1, 0, 0, 0, 0}, Element{0, 0, 0, 0, 0}}; d2 := &Element{0, 0, 0, 0, 0}"

set_option maxRecDepth 100000 in
#guard (Go.pkgOf tt sigs decls).isOk
set_option maxRecDepth 100000 in
/-- The package: its types as written, and struct locals on the heap. -/
def pk : Pkg := ((pkgOfd tt sigs decls (by decide)).withTypes tys).withHeapStructs

-- `checkInitialized` is the one variadic function.
#guard pk.variadic = ["checkInitialized"]

/-- `lowerProgFn` in the point package. -/
def lp (sig : SSig) (body : List SStmt) : Except Refusal GoFunc :=
  Go.lowerProgFn pk tt st sig body

/-- `lp sig body` refuses with exactly this construct and detail. -/
def lpRefusal (sig : SSig) (body : List SStmt) : Option (String × String) :=
  match lp sig body with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

-- All 26 lower.
#guard pointFns.all fun (sig, body) => (lp sig body).isOk

/-- `Element`, the point types, resolved. -/
def eltT : GoType :=
  .strct [("l0", .uint64), ("l1", .uint64), ("l2", .uint64), ("l3", .uint64), ("l4", .uint64)]
def pointT : GoType := .strct [("x", eltT), ("y", eltT), ("z", eltT), ("t", eltT)]
def projP2T : GoType := .strct [("X", eltT), ("Y", eltT), ("Z", eltT)]
def projP1xP1T : GoType := .strct [("X", eltT), ("Y", eltT), ("Z", eltT), ("T", eltT)]
def affineCachedT : GoType := .strct [("YplusX", eltT), ("YminusX", eltT), ("T2d", eltT)]

/-- `&v.f`, for a pointer `v`. -/
def fa (v f : String) : GoExpr := .addr (.fld (.deref (.var v)) f)

/-- `&x`, for a local `x` moved to the heap: the heap pointer itself. -/
def ha (x : String) : GoExpr := .addr (.deref (.var x))

/-! ### `projP2.FromP3`: a method called on a field

`v.X.Set(&p.x)` calls `Element.Set` with `&v.X` as the receiver, the key
taken from `X`'s declared type. -/

/-- What `projP2FromP3_lower_eq` pins. -/
def projP2FromP3Fn : GoFunc :=
  { params := [("v", .ptr projP2T), ("p", .ptr pointT)],
    body := [ .call "Element.Set" [fa "v" "X", fa "p" "x"]
            , .call "Element.Set" [fa "v" "Y", fa "p" "y"]
            , .call "Element.Set" [fa "v" "Z", fa "p" "z"]
            , .ret (.var "v") ] }

#guard decide (lp projP2FromP3Sig projP2FromP3Surface = .ok projP2FromP3Fn)
theorem projP2FromP3_lower_eq : lp projP2FromP3Sig projP2FromP3Surface = .ok projP2FromP3Fn := by
  decide +kernel

/-! ### `projP1xP1.Double`: struct locals on the heap

`var XX, YY, ZZ2, XplusYsq Element` (one declaration each, as the
normalizer writes them) are declared with `varDeclHeap`: each has a method
called on it, so each method receives the heap pointer `&*XX`, as do the
calls `&XX` is passed to, `ZZ2.Add(&ZZ2, &ZZ2)` included. -/

/-- What `projP1xP1Double_lower_eq` pins. -/
def projP1xP1DoubleFn : GoFunc :=
  { params := [("v", .ptr projP1xP1T), ("p", .ptr projP2T)],
    body := [ .varDeclHeap "XX" eltT, .varDeclHeap "YY" eltT, .varDeclHeap "ZZ2" eltT
            , .varDeclHeap "XplusYsq" eltT
            , .call "Element.Square" [ha "XX", fa "p" "X"]
            , .call "Element.Square" [ha "YY", fa "p" "Y"]
            , .call "Element.Square" [ha "ZZ2", fa "p" "Z"]
            , .call "Element.Add" [ha "ZZ2", ha "ZZ2", ha "ZZ2"]
            , .call "Element.Add" [ha "XplusYsq", fa "p" "X", fa "p" "Y"]
            , .call "Element.Square" [ha "XplusYsq", ha "XplusYsq"]
            , .call "Element.Add" [fa "v" "Y", ha "YY", ha "XX"]
            , .call "Element.Subtract" [fa "v" "Z", ha "YY", ha "XX"]
            , .call "Element.Subtract" [fa "v" "X", ha "XplusYsq", fa "v" "Y"]
            , .call "Element.Subtract" [fa "v" "T", ha "ZZ2", fa "v" "Z"]
            , .ret (.var "v") ] }

#guard decide (lp projP1xP1DoubleSig projP1xP1DoubleSurface = .ok projP1xP1DoubleFn)
theorem projP1xP1Double_lower_eq :
    lp projP1xP1DoubleSig projP1xP1DoubleSurface = .ok projP1xP1DoubleFn := by
  decide +kernel

/-! ### `affineCached.FromP3`: `invZ` on the heap, a package variable

`var invZ Element` is declared with `varDeclHeap`, and `d2`, a whole
argument, is `global "d2"`, which only `callTo` evaluates. The receiver
`&v.YplusX` is also the first argument of its `Multiply`. -/

/-- What `affineCachedFromP3_lower_eq` pins. -/
def affineCachedFromP3Fn : GoFunc :=
  { params := [("v", .ptr affineCachedT), ("p", .ptr pointT)],
    body := [ .call "Element.Add" [fa "v" "YplusX", fa "p" "y", fa "p" "x"]
            , .call "Element.Subtract" [fa "v" "YminusX", fa "p" "y", fa "p" "x"]
            , .callTo none "Element.Multiply" [fa "v" "T2d", fa "p" "t", .global "d2"]
            , .varDeclHeap "invZ" eltT
            , .call "Element.Invert" [ha "invZ", fa "p" "z"]
            , .call "Element.Multiply" [fa "v" "YplusX", fa "v" "YplusX", ha "invZ"]
            , .call "Element.Multiply" [fa "v" "YminusX", fa "v" "YminusX", ha "invZ"]
            , .call "Element.Multiply" [fa "v" "T2d", fa "v" "T2d", ha "invZ"]
            , .ret (.var "v") ] }

#guard decide (lp affineCachedFromP3Sig affineCachedFromP3Surface = .ok affineCachedFromP3Fn)
theorem affineCachedFromP3_lower_eq :
    lp affineCachedFromP3Sig affineCachedFromP3Surface = .ok affineCachedFromP3Fn := by
  decide +kernel

/-! ### `tmp := Point{}` with a method called on it

`tmp := Point{}` is `var tmp Point`, and `tmp` is moved to the heap like a
`var` local, so `tmp.fromP1xP1(p)` receives the heap pointer. -/

/-- What `tmpPoint_lower_eq` pins. -/
def tmpPointFn : GoFunc :=
  { params := [("v", .ptr pointT), ("p", .ptr projP1xP1T)],
    body := [ .varDeclHeap "tmp" pointT
            , .call "Point.fromP1xP1" [ha "tmp", .var "p"]
            , .ret (.var "v") ] }

#guard decide (lp pointFromP1xP1Sig (fromExternal go "tmp := Point{}; tmp.fromP1xP1(p); return v")
  = .ok tmpPointFn)
theorem tmpPoint_lower_eq :
    lp pointFromP1xP1Sig (fromExternal go "tmp := Point{}; tmp.fromP1xP1(p); return v")
      = .ok tmpPointFn := by
  decide +kernel

/-! ### `Point.Equal` and `checkInitialized`

`checkInitialized(v, u)` passes the slice literal `[v, u]`; `t1`…`t4`
(whose addresses `Multiply` and `Equal` receive) are on the heap; `Point.Equal`
returns `&` of the two ints `Element.Equal` returns (`GoBinOp.and`, which is
`&` on integers); in `checkInitialized`, `&&` on two bools (`GoBinOp.and`
again) and `==` on `Element` values are evaluated as they stand, and the
blank range key is a temporary. -/

/-- `Element{}`, written out. -/
def zeroElt : GoExpr :=
  .strctLit [("l0", .conv .uint64 (.lit 0)), ("l1", .conv .uint64 (.lit 0)),
             ("l2", .conv .uint64 (.lit 0)), ("l3", .conv .uint64 (.lit 0)),
             ("l4", .conv .uint64 (.lit 0))]

#guard decide (lp pointEqualSig pointEqualSurface = .ok
  { params := [("v", .ptr pointT), ("u", .ptr pointT)],
    body := [ .callTo none "checkInitialized" [.sliceLit (.ptr pointT) [.var "v", .var "u"]]
            , .varDeclHeap "t1" eltT, .varDeclHeap "t2" eltT, .varDeclHeap "t3" eltT
            , .varDeclHeap "t4" eltT
            , .call "Element.Multiply" [ha "t1", fa "v" "x", fa "u" "z"]
            , .call "Element.Multiply" [ha "t2", fa "u" "x", fa "v" "z"]
            , .call "Element.Multiply" [ha "t3", fa "v" "y", fa "u" "z"]
            , .call "Element.Multiply" [ha "t4", fa "u" "y", fa "v" "z"]
            , .callTo (some (.var "%t0")) "Element.Equal" [ha "t1", ha "t2"]
            , .callTo (some (.var "%t1")) "Element.Equal" [ha "t3", ha "t4"]
            , .ret (.bin .and (.var "%t0") (.var "%t1")) ] })

#guard decide (lp checkInitializedSig checkInitializedSurface = .ok
  { params := [("points", .slice (.ptr pointT))],
    body := [ .forRange "%t0" (some "p") (.var "points")
                [ .ifPanic (.bin .and (.bin .eq (.load (.fld (.deref (.var "p")) "x")) zeroElt)
                                      (.bin .eq (.load (.fld (.deref (.var "p")) "y")) zeroElt))
                    "edwards25519: use of uninitialized Point" ] ] })

-- `Point.Negate`'s one argument is a slice literal of one element.
#guard (match lp pointNegateSig pointNegateSurface with
  | .ok f => f.body.head? == some (.callTo none "checkInitialized" [.sliceLit (.ptr pointT) [.var "p"]])
  | .error _ => false)

/-! ### The generated translations

The link section of GoFips140Lean/Phase1/Edwards25519Src.lean translates the
same bodies against its own tables: the field's and the point types from one
list, the signatures from one list (the 26 and the 12 field methods the
bodies call), and the package variables typed from their declarations rather
than stood in for. Its results are the ones pinned above. -/

#guard decide (Go.Phase1.Edwards25519.Src.projP2FromP3Fn = projP2FromP3Fn)
#guard decide (Go.Phase1.Edwards25519.Src.projP1xP1DoubleFn = projP1xP1DoubleFn)
#guard decide (Go.Phase1.Edwards25519.Src.affineCachedFromP3Fn = affineCachedFromP3Fn)
#guard decide (some Go.Phase1.Edwards25519.Src.pointEqualFn = (lp pointEqualSig pointEqualSurface).toOption)
#guard decide (some Go.Phase1.Edwards25519.Src.checkInitializedFn
  = (lp checkInitializedSig checkInitializedSurface).toOption)

/-! ### Places through declared types

A field of a field, an element of an array field, and their addresses,
in a package with a struct holding an array of `Element`s. -/

/-- The point types and `type Pair struct { a Point; es [2]Element }`. -/
def tysN : List STypeDecl :=
  tys ++ [.defn "Pair" (.strct [("a", .named none "Point"), ("es", .array 2 (.named none "Element"))])]

set_option maxRecDepth 100000 in
#guard (Go.typeTable tysN).isOk
set_option maxRecDepth 100000 in
def ttN : TypeTable := typeTabled tysN (by decide)

def sigPairF : SSig := fromExternal go_sig "func (w *Pair) F(i int) uint64"

set_option maxRecDepth 100000 in
#guard (Go.sigTable ttN [sigPairF]).isOk
def lpN (body : List SStmt) : Except Refusal GoFunc :=
  Go.lowerProgFn (pk.withTypes tysN) ttN (st ++ sigTabled ttN [sigPairF] (by decide)) sigPairF body

-- `w.a.x.l0` is read through the pointer and two fields; `&w.a.y` and
-- `&w.es[i]` are the matching addresses; `w.es[i].Set(…)` calls
-- `Element.Set` with `&w.es[i]` as the receiver.
#guard (match lpN (fromExternal go "w.es[i].Set(&w.a.y); return w.a.x.l0") with
  | .ok f => f.body ==
      [ .call "Element.Set" [.addr (.idx (.fld (.deref (.var "w")) "es") (.var "i")),
                             .addr (.fld (.fld (.deref (.var "w")) "a") "y")]
      , .ret (.load (.fld (.fld (.fld (.deref (.var "w")) "a") "x") "l0")) ]
  | .error _ => false)
-- A field the struct does not have, and an index of a struct.
#guard (match lpN (fromExternal go "return w.a.q.l0") with
  | .error r => r.detail == "the selector .q, which is not a field of its operand's struct"
  | .ok _ => false)
#guard (match lpN (fromExternal go "w.a[i].Set(&w.a.y); return 0") with
  | .error r => r.detail == "an index of an operand that is not an array, a pointer to one or a slice"
  | .ok _ => false)

/-! ### `checkInitialized`'s arguments, observed

A counter package: `f` and `g` each multiply `cnt.n` by ten and add their
digit (1 and 2), then return `cnt`; the variadic `see` adds the digit 3 for
each pointer it is given. `see(f(), g())` calls `f`, then `g`, then `see`
with both: 1, 12, 123, 1233. Written the other way round it gives 2133.
`see(f()); see(g())` gives 1323, and each call's slice literal is a new
cell: two cells beside `cnt`'s. -/

namespace Order

def cT : GoType := .strct [("n", .uint64)]
def ttC : TypeTable := [("C", cT)]
def sigF : SSig := fromExternal go_sig "func f() *C"
def sigG : SSig := fromExternal go_sig "func g() *C"
def sigSee : SSig := fromExternal go_sig "func see(ps ...*C)"
def sigMain : SSig := fromExternal go_sig "func main() uint64"
def sigsC : List SSig := [sigF, sigG, sigSee, sigMain]
set_option maxRecDepth 100000 in
#guard (Go.sigTable ttC sigsC).isOk
def stC : SigTable := sigTabled ttC sigsC (by decide)
set_option maxRecDepth 100000 in
#guard (Go.pkgOf ttC sigsC (fromExternal go "cnt := &C{0}")).isOk
def pkC : Pkg := pkgOfd ttC sigsC (fromExternal go "cnt := &C{0}") (by decide)

def lpC (sig : SSig) (body : List SStmt) : Except Refusal GoFunc :=
  Go.lowerProgFn pkC ttC stC sig body

def fBody : List SStmt := fromExternal go "p := cnt; p.n = p.n*10 + 1; return p"
def gBody : List SStmt := fromExternal go "p := cnt; p.n = p.n*10 + 2; return p"
def seeBody : List SStmt := fromExternal go "for _, p := range ps {\n    p.n = p.n*10 + 3\n}"

/-- Run `main` with the body `mainBody`: what it returns and the number of
    heap cells after it, when every function lowers and the run returns. -/
def runMain (mainBody : List SStmt) : Option (Option GoValue × Nat) :=
  match lpC sigF fBody, lpC sigG gBody, lpC sigSee seeBody, lpC sigMain mainBody with
  | .ok f, .ok g, .ok s, .ok m =>
      match runProgWith pkC.inits [("f", f), ("g", g), ("see", s), ("main", m)] 5 "main" []
          { env := [], store := { arrays := fun _ => #[] } } with
      | .ok (v, st) => some (v, st.heap.length)
      | .error _ => none
  | _, _, _, _ => none

#guard runMain (fromExternal go "see(f(), g()); return cnt.n") = some (some (.u64 1233), 2)
#guard runMain (fromExternal go "see(g(), f()); return cnt.n") = some (some (.u64 2133), 2)
#guard runMain (fromExternal go "see(f()); see(g()); return cnt.n") = some (some (.u64 1323), 3)
-- The lowered `main`: the two calls lifted in order, then one slice literal.
#guard decide (lpC sigMain (fromExternal go "see(f(), g()); return cnt.n") = .ok
  { params := [],
    body := [ .callTo (some (.var "%t0")) "f" [], .callTo (some (.var "%t1")) "g" []
            , .callTo none "see" [.sliceLit (.ptr cT) [.var "%t0", .var "%t1"]]
            , .define "%t2" (.global "cnt")
            , .ret (.load (.fld (.deref (.var "%t2")) "n")) ] })

end Order

end Points

/-! ## The edwards25519 lookup tables

`Go.lowerProgFn` on the six table functions of tables.go, from their real
source bodies, in the linked point set, whose type declarations hold the
four table types and whose signatures the six table heads (`int8`
resolves, so the `SelectInto` heads are in the signature table). All six
lower, each to the function the generated module translates. Two are pinned
exactly as theorems: `nafLookupTable5.SelectInto`, whose `*dest =
v.points[x/2]` is a whole-struct copy through a pointer with an `int8`
index, and `projLookupTable.FromP3`, whose loop body is the nested chain
`v.points[i+1].FromP3(tmpP3.fromP1xP1(tmpP1xP1.Add(q, &v.points[i])))`. -/

namespace Tables

open Go.Phase1.Edwards25519.Src

/-- The linked set's types, the four table types among them, as written. -/
def tys : List STypeDecl := edwards25519LinkTypes

set_option maxRecDepth 100000 in
#guard (Go.typeTable tys).isOk
set_option maxRecDepth 100000 in
/-- Their type table. -/
def tt : TypeTable := typeTabled tys (by decide)

/-- The six table functions, with their bodies. -/
def tableFns : List (SSig × List SStmt) :=
  [ (projLookupTableFromP3Sig, projLookupTableFromP3Surface)
  , (affineLookupTableFromP3Sig, affineLookupTableFromP3Surface)
  , (nafLookupTable5FromP3Sig, nafLookupTable5FromP3Surface)
  , (nafLookupTable8FromP3Sig, nafLookupTable8FromP3Surface)
  , (nafLookupTable5SelectIntoSig, nafLookupTable5SelectIntoSurface)
  , (nafLookupTable8SelectIntoSig, nafLookupTable8SelectIntoSurface) ]

/-- The linked set's signatures, the six among them. -/
def sigs : List SSig := edwards25519LinkSigs

#guard tableFns.all fun (sig, _) => sigs.contains sig

set_option maxRecDepth 100000 in
#guard (Go.sigTable tt sigs).isOk
set_option maxRecDepth 100000 in
/-- Their signature table: `x int8` resolves. -/
def st : SigTable := sigTabled tt sigs (by decide)

set_option maxRecDepth 100000 in
#guard (Go.pkgOf tt sigs []).isOk
set_option maxRecDepth 100000 in
/-- The package: types as written, struct locals on the heap, and the point
    set's package variables. -/
def pk : Pkg :=
  { ((pkgOfd tt sigs [] (by decide)).withTypes tys).withHeapStructs with
    globals := edwards25519LinkVarTypes }

/-- `lowerProgFn` in the table package. -/
def lp (sig : SSig) (body : List SStmt) : Except Refusal GoFunc :=
  Go.lowerProgFn pk tt st sig body

-- `x int8` is `GoType.int8`.
#guard (st.lookup "nafLookupTable5.SelectInto").map (·.getLast?) = some (some .int8)
-- All six lower, each to the function the generated module translates
-- (`<prefix>Fn`, in the linked point program).
#guard tableFns.all fun (sig, body) => (lp sig body).isOk
#guard decide (lp projLookupTableFromP3Sig projLookupTableFromP3Surface =
  .ok projLookupTableFromP3Fn)
#guard decide (lp affineLookupTableFromP3Sig affineLookupTableFromP3Surface =
  .ok affineLookupTableFromP3Fn)
#guard decide (lp nafLookupTable5FromP3Sig nafLookupTable5FromP3Surface =
  .ok nafLookupTable5FromP3Fn)
#guard decide (lp nafLookupTable8FromP3Sig nafLookupTable8FromP3Surface =
  .ok nafLookupTable8FromP3Fn)
#guard decide (lp nafLookupTable5SelectIntoSig nafLookupTable5SelectIntoSurface =
  .ok nafLookupTable5SelectIntoFn)
#guard decide (lp nafLookupTable8SelectIntoSig nafLookupTable8SelectIntoSurface =
  .ok nafLookupTable8SelectIntoFn)

/-- `projCached` and the tables' types, resolved. -/
def projCachedT : GoType :=
  .strct [("YplusX", Points.eltT), ("YminusX", Points.eltT), ("Z", Points.eltT),
          ("T2d", Points.eltT)]
def projTableT : GoType := .strct [("points", .array 8 projCachedT)]

/-- `v.points[i]`, for the receiver `v`. -/
def pts (i : GoExpr) : GoPlace := .idx (.fld (.deref (.var "v")) "points") i

/-! ### `nafLookupTable5.SelectInto`: an `int8` index

`*dest = v.points[x/2]` stores the element through `dest`: a load of the
element of the array field through the receiver, indexed by `x/2` at
`int8` (`Tests/Int8.lean` checks that a negative index stops evaluation). -/

/-- What `nafLookupTable5SelectInto_lower_eq` pins. -/
def selectInto5Fn : GoFunc :=
  { params := [("v", .ptr projTableT), ("dest", .ptr projCachedT), ("x", .int8)],
    body := [.store (.deref (.var "dest")) (.load (pts (.bin .div (.var "x") (.lit 2))))] }

#guard decide (lp nafLookupTable5SelectIntoSig nafLookupTable5SelectIntoSurface = .ok selectInto5Fn)
theorem nafLookupTable5SelectInto_lower_eq :
    lp nafLookupTable5SelectIntoSig nafLookupTable5SelectIntoSurface = .ok selectInto5Fn := by
  decide +kernel

-- `nafLookupTable8.SelectInto` is the same body over 64 `affineCached`s.
#guard (match lp nafLookupTable8SelectIntoSig nafLookupTable8SelectIntoSurface with
  | .ok f => f.body == [.store (.deref (.var "dest")) (.load (pts (.bin .div (.var "x") (.lit 2))))]
  | .error _ => false)

/-! ### `projLookupTable.FromP3`: the nested chain

`tmpP3 := Point{}` and `tmpP1xP1 := projP1xP1{}` have methods called on
them, so both are declared on the heap and each call receives the heap
pointer. In the loop, the calls are lifted innermost first: `Add` reads
`&v.points[i]`, `fromP1xP1` takes its result, and only then does `FromP3`
write through its receiver `&v.points[i+1]`. Go leaves the order of the
receiver's evaluation and the inner calls open; it does not matter here,
because the receiver's address reads only `v` and `i`, which no call can
change (`i`'s address is never taken and `v` is a parameter), and the
receiver is an address, so no call can change it either. -/

/-- What `projLookupTableFromP3_lower_eq` pins. -/
def projFromP3Fn : GoFunc :=
  { params := [("v", .ptr projTableT), ("q", .ptr Points.pointT)],
    body := [ .call "projCached.FromP3" [.addr (pts (.lit 0)), .var "q"]
            , .varDeclHeap "tmpP3" Points.pointT
            , .varDeclHeap "tmpP1xP1" Points.projP1xP1T
            , .forCount "i" (.conv .int (.lit 7))
                [ .callTo (some (.var "%t0")) "projP1xP1.Add"
                    [Points.ha "tmpP1xP1", .var "q", .addr (pts (.var "i"))]
                , .callTo (some (.var "%t1")) "Point.fromP1xP1" [Points.ha "tmpP3", .var "%t0"]
                , .call "projCached.FromP3"
                    [.addr (pts (.bin .add (.var "i") (.lit 1))), .var "%t1"] ] ] }

#guard decide (lp projLookupTableFromP3Sig projLookupTableFromP3Surface = .ok projFromP3Fn)
theorem projLookupTableFromP3_lower_eq :
    lp projLookupTableFromP3Sig projLookupTableFromP3Surface = .ok projFromP3Fn := by
  decide +kernel

/-! ### Struct temporaries on the heap

In every `FromP3`, `tmpP3`, `tmpP1xP1` and (in the two NAF tables) `q2`
are declared with `varDeclHeap`, and no frame pointer to any of them is
passed: each is passed as `&*x`, the heap pointer. -/

/-- The statements of a body, loop bodies included. -/
def flat : List GoStmt → List GoStmt
  | [] => []
  | .forCount i b body :: ss => .forCount i b body :: (flat body ++ flat ss)
  | s :: ss => s :: flat ss

/-- Is `&x` for a frame local `x` among a call's arguments? -/
def passesFrame (x : String) : GoStmt → Bool
  | .call _ args | .callTo _ _ args => args.contains (.addr (.var x))
  | _ => false

/-- The body declares each of `xs` on the heap and passes none as a frame
    pointer. -/
def onHeap (xs : List String) (r : Except Refusal GoFunc) : Bool :=
  match r with
  | .ok f =>
      xs.all fun x =>
        (flat f.body).any (fun s => match s with
          | .varDeclHeap y _ => y == x
          | _ => false)
        && !(flat f.body).any (passesFrame x)
        && !(flat f.body).any (fun s => match s with
          | .varDecl y _ => y == x
          | _ => false)
  | .error _ => false

#guard onHeap ["tmpP3", "tmpP1xP1"] (lp projLookupTableFromP3Sig projLookupTableFromP3Surface)
#guard onHeap ["tmpP3", "tmpP1xP1"] (lp affineLookupTableFromP3Sig affineLookupTableFromP3Surface)
#guard onHeap ["q2", "tmpP3", "tmpP1xP1"] (lp nafLookupTable5FromP3Sig nafLookupTable5FromP3Surface)
#guard onHeap ["q2", "tmpP3", "tmpP1xP1"] (lp nafLookupTable8FromP3Sig nafLookupTable8FromP3Surface)
-- `q2.Add(q, q)` receives `&*q2`, and the loop's `Add` takes `&q2` as `&*q2`.
#guard (match lp nafLookupTable5FromP3Sig nafLookupTable5FromP3Surface with
  | .ok f => (flat f.body).contains (.call "Point.Add" [Points.ha "q2", .var "q", .var "q"])
      && (flat f.body).contains (.callTo (some (.var "%t0")) "projP1xP1.Add"
            [Points.ha "tmpP1xP1", Points.ha "q2", .addr (pts (.var "i"))])
  | .error _ => false)

/-! ### The chain's order, observed

A miniature of the chain: `C` holds one `uint64`, `T` holds `[3]C`.
`c.Set(p)` writes `p.n*10 + 1` into `c`, and `c.Id()` returns `c`.
`t.Fill()` runs `t.points[i+1].Set(t.points[i].Id())` for `i` = 0, 1, the
chain's shape: element `i` is read through the inner call's result, and
element `i+1` written by the outer call. From `points[0].n = 1` that gives
11 and then 111; had the write landed in element `i`, or before the read,
the numbers would differ.

Then the refusals of the ordering rule: a call among the arguments that
could change the receiver's index (`&i` passed) or its base pointer (`&t`
passed), or a receiver that is read from a cell (a `*C` element of an
array field) beside a call. In each, Go's freedom to evaluate the receiver
before or after the inner call could change the result, so lowering
refuses. -/

namespace Chain

/-- `C`, `T`, and `U`, whose array field holds pointers. -/
def tysC : List STypeDecl :=
  [ .defn "C" (.strct [("n", .basic "uint64")])
  , .defn "T" (.strct [("points", .array 3 (.named none "C"))])
  , .defn "U" (.strct [("ps", .array 2 (.ptr (.named none "C")))]) ]

set_option maxRecDepth 100000 in
#guard (Go.typeTable tysC).isOk
def ttC : TypeTable := typeTabled tysC (by decide)

def sigSet : SSig := fromExternal go_sig "func (c *C) Set(p *C)"
def sigId : SSig := fromExternal go_sig "func (c *C) Id() *C"
def sigFill : SSig := fromExternal go_sig "func (t *T) Fill()"
def sigAt : SSig := fromExternal go_sig "func (t *T) pick(p *int) *C"
def sigAtT : SSig := fromExternal go_sig "func (t *T) pickT(p **T) *C"
def sigBad : SSig := fromExternal go_sig "func (t *T) Bad()"
def sigReset : SSig := fromExternal go_sig "func (u *U) reset() *C"
def sigBadU : SSig := fromExternal go_sig "func (u *U) BadU()"
def sigMain : SSig := fromExternal go_sig "func main() uint64"
def sigPut : SSig := fromExternal go_sig "func (c *C) Put(n uint64)"
def sigClobber : SSig := fromExternal go_sig "func (t *T) clobber() uint64"
def sigClob : SSig := fromExternal go_sig "func (t *T) Clob()"
def sigMain2 : SSig := fromExternal go_sig "func main2() uint64"
def sigUse : SSig := fromExternal go_sig "func use(a C, b uint64) uint64"
def sigBump : SSig := fromExternal go_sig "func (t *T) bump(p *int) uint64"
def sigBumpT : SSig := fromExternal go_sig "func (t *T) bumpT(p **T) uint64"
def sigVal : SSig := fromExternal go_sig "func (t *T) Val() uint64"
def sigsC : List SSig :=
  [sigSet, sigId, sigFill, sigAt, sigAtT, sigBad, sigReset, sigBadU, sigMain,
   sigPut, sigClobber, sigClob, sigMain2, sigUse, sigBump, sigBumpT, sigVal]

set_option maxRecDepth 100000 in
#guard (Go.sigTable ttC sigsC).isOk
def stC : SigTable := sigTabled ttC sigsC (by decide)
set_option maxRecDepth 100000 in
#guard (Go.pkgOf ttC sigsC []).isOk
def pkC : Pkg := (pkgOfd ttC sigsC [] (by decide)).withTypes tysC

def lpC (sig : SSig) (body : List SStmt) : Except Refusal GoFunc :=
  Go.lowerProgFn pkC ttC stC sig body

def setBody : List SStmt := fromExternal go "c.n = p.n*10 + 1"
def idBody : List SStmt := fromExternal go "return c"
def fillBody : List SStmt :=
  fromExternal go "for i := 0; i < 2; i++ {\n    t.points[i+1].Set(t.points[i].Id())\n}"
def mainBody : List SStmt :=
  fromExternal go "t := new(T); var z C; t.points[0].Set(&z); t.Fill(); return t.points[2].n*1000 + t.points[1].n"

/-- Run `main`, when every function lowers and the run returns. -/
def runMain : Option (Option GoValue) :=
  match lpC sigSet setBody, lpC sigId idBody, lpC sigFill fillBody, lpC sigMain mainBody with
  | .ok s, .ok i, .ok f, .ok m =>
      match runProgWith pkC.inits [("C.Set", s), ("C.Id", i), ("T.Fill", f), ("main", m)] 5
          "main" [] { env := [], store := { arrays := fun _ => #[] } } with
      | .ok (v, _) => some v
      | .error _ => none
  | _, _, _, _ => none

-- 1, then 11, then 111: element `i` read, element `i+1` written.
#guard runMain = some (some (.u64 111011))
-- The lowered loop body: the inner call on `&t.points[i]` first, then the
-- outer call writing through `&t.points[i+1]`.
#guard (match lpC sigFill fillBody with
  | .ok f => f.body ==
      [ .forCount "i" (.conv .int (.lit 2))
          [ .callTo (some (.var "%t0")) "C.Id"
              [.addr (.idx (.fld (.deref (.var "t")) "points") (.var "i"))]
          , .call "C.Set"
              [.addr (.idx (.fld (.deref (.var "t")) "points") (.bin .add (.var "i") (.lit 1))),
               .var "%t0"] ] ]
  | .error _ => false)

/-- The refusal of the ordering rule. -/
def orderRefusal : Option (String × String) :=
  some ("func", "an operand read next to a call in the same statement, which a call " ++
    "could change (Go leaves the order of the two unspecified)")

def refusal (sig : SSig) (body : List SStmt) : Option (String × String) :=
  match lpC sig body with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

-- The inner call may change the index: refused.
#guard refusal sigBad (fromExternal go "var i int; t.points[i].Set(t.pick(&i))") = orderRefusal
-- The inner call may change the base pointer: refused.
#guard refusal sigBad (fromExternal go "t.points[0].Set(t.pickT(&t))") = orderRefusal
-- The receiver is read from a cell the inner call may write: refused.
#guard refusal sigBadU (fromExternal go "u.ps[0].Set(u.reset())") = orderRefusal
-- With nothing an inner call could change, the same shapes are accepted.
#guard refusal sigBad (fromExternal go "var i int; t.points[i].Set(t.points[i+1].Id())") = none

/-! An inner call that writes the receiver's element itself is accepted: the
receiver `&t.points[0]` is an address, which reads `t` and the index and
never the element, so the order Go leaves open cannot change it. Then `Put`
runs after `clobber` in every order, and the element ends as `Put` leaves
it: `clobber` writes 1 (`Put(0)`), and `Put(7)` writes 71 over it. -/

def putBody : List SStmt := fromExternal go "c.n = n*10 + 1"
def clobberBody : List SStmt := fromExternal go "t.points[0].Put(0); return 7"
def clobBody : List SStmt := fromExternal go "t.points[0].Put(t.clobber())"
def main2Body : List SStmt := fromExternal go "t := new(T); t.Clob(); return t.points[0].n"

#guard refusal sigClob clobBody = none

/-- Run `main2`, when every function lowers and the run returns. -/
def runMain2 : Option (Option GoValue) :=
  match lpC sigPut putBody, lpC sigClobber clobberBody, lpC sigClob clobBody,
      lpC sigMain2 main2Body with
  | .ok p, .ok c, .ok k, .ok m =>
      match runProgWith pkC.inits [("C.Put", p), ("T.clobber", c), ("T.Clob", k), ("main2", m)] 5
          "main2" [] { env := [], store := { arrays := fun _ => #[] } } with
      | .ok (v, _) => some v
      | .error _ => none
  | _, _, _, _ => none

#guard runMain2 = some (some (.u64 71))

/-! A value read of an element of an array field, `t.points[i]` (the form
`SelectInto` copies), next to a call in the same statement is refused when
the call may change the index or the base pointer. It is refused too when
the call can change neither: the read loads through a pointer, which the
ordering rule never takes as unchangeable (an over-refusal; no target has
the form). -/

#guard refusal sigVal (fromExternal go "var i int; return use(t.points[i], t.bump(&i))") =
  orderRefusal
#guard refusal sigVal (fromExternal go "return use(t.points[0], t.bumpT(&t))") = orderRefusal
#guard refusal sigVal (fromExternal go "var j int; return use(t.points[0], t.bump(&j))") =
  orderRefusal
-- Apart from a call, the same read is accepted.
#guard refusal sigVal (fromExternal go "var i int; a := t.points[i]; return use(a, t.bump(&i))") =
  none

end Chain

end Tables

/-! ## The nistec points

`Go.lowerProgFn` on three nistec point functions, from their real source
bodies (`<prefix>Surface` in GoFips140Lean/Phase1/NistecSrc.lean), in a set
with the fiat field's types and the `Element` methods they call, all
unqualified, as the curve programs link them:

* `NewP384Point`, whose point holds its coordinates as pointers: its
  literal `&P384Point{x: new(E), y: new(E).One(), z: new(E)}` makes three
  fresh cells, the calls lifted left to right, and is built whole, since a
  struct with a pointer in it has no zero value for `new` to start from (see
  `lift`);
* `P384Point.Set`, which passes each pointer field as the pointer:
  `p.x.Set(q.x)` calls `P384Element.Set` on the two loaded pointers;
* `p256AffinePoint.Projective`, whose keyed literal `&P256Point{x: p.x,
  y: p.y}` leaves `z` out: the new cell starts at the zero point, and only
  `x` and `y` are stored, each a copy of `p`'s. -/

namespace Nistec

open Go.Phase1.Nistec.Src Go.Phase1.NistecFiat.Src

/-- The point types named. -/
def pointTypes (ns : List String) : List STypeDecl :=
  nistecTypes.filter fun | .defn n _ => ns.contains n | .alias _ _ => false

/-- `P384Element` and `P256Element`, resolved. -/
def e384 : GoType := .strct [("x", .array 6 .uint64)]
def e256 : GoType := .strct [("x", .array 4 .uint64)]

/-- `P384Point`, `P256Point` and `p256AffinePoint`, resolved. -/
def p384T : GoType := .strct [("x", .ptr e384), ("y", .ptr e384), ("z", .ptr e384)]
def p256T : GoType := .strct [("x", e256), ("y", e256), ("z", e256)]
def a256T : GoType := .strct [("x", e256), ("y", e256)]

/-- `(*v).f`, as a place. -/
def vf (v f : String) : GoPlace := .fld (.deref (.var v)) f

def tys384 : List STypeDecl := nistecFiatTypes ++ pointTypes ["P384Point"]
set_option maxRecDepth 100000 in
#guard (Go.typeTable tys384).isOk
set_option maxRecDepth 100000 in
def tt384 : TypeTable := typeTabled tys384 (by decide)
def sigs384 : List SSig :=
  [newP384PointSig, p384PointSetSig, p384ElementOneSig, p384ElementSetSig]
set_option maxRecDepth 100000 in
#guard (Go.sigTable tt384 sigs384).isOk
set_option maxRecDepth 100000 in
def st384 : SigTable := sigTabled tt384 sigs384 (by decide)
set_option maxRecDepth 100000 in
#guard (Go.pkgOf tt384 sigs384 []).isOk
set_option maxRecDepth 100000 in
def pk384 : Pkg := ((pkgOfd tt384 sigs384 [] (by decide)).withTypes tys384).withHeapStructs

def tys256 : List STypeDecl := nistecFiatTypes ++ pointTypes ["P256Point", "p256AffinePoint"]
set_option maxRecDepth 100000 in
#guard (Go.typeTable tys256).isOk
set_option maxRecDepth 100000 in
def tt256 : TypeTable := typeTabled tys256 (by decide)
def sigs256 : List SSig := [p256AffinePointProjectiveSig, p256ElementOneSig]
set_option maxRecDepth 100000 in
#guard (Go.sigTable tt256 sigs256).isOk
set_option maxRecDepth 100000 in
def st256 : SigTable := sigTabled tt256 sigs256 (by decide)
set_option maxRecDepth 100000 in
#guard (Go.pkgOf tt256 sigs256 []).isOk
set_option maxRecDepth 100000 in
def pk256 : Pkg := ((pkgOfd tt256 sigs256 [] (by decide)).withTypes tys256).withHeapStructs

/-- What `newP384Point_lower_eq` pins: three fresh cells, `y`'s through
    `One`, left to right, then the point built whole in a fresh cell, and its
    address returned. -/
def newP384PointFn : GoFunc :=
  { params := [],
    body := [ .define "%t0" (.newObj e384)
            , .callTo (some (.var "%t1")) "P384Element.One" [.newObj e384]
            , .define "%t2" (.newObj e384)
            , .define "%t3" (.sliceLit p384T
                [.strctLit [("x", .var "%t0"), ("y", .var "%t1"), ("z", .var "%t2")]])
            , .define "%t4" (.addr (.sliceIdx (.var "%t3") (.lit 0)))
            , .ret (.var "%t4") ] }

#guard decide (Go.lowerProgFn pk384 tt384 st384 newP384PointSig newP384PointSurface
  = .ok newP384PointFn)
theorem newP384Point_lower_eq :
    Go.lowerProgFn pk384 tt384 st384 newP384PointSig newP384PointSurface = .ok newP384PointFn := by
  decide +kernel

/-- What `p384PointSet_lower_eq` pins: each pointer field passed as the
    pointer it holds. -/
def p384PointSetFn : GoFunc :=
  { params := [("p", .ptr p384T), ("q", .ptr p384T)],
    body := [ .call "P384Element.Set" [.load (vf "p" "x"), .load (vf "q" "x")]
            , .call "P384Element.Set" [.load (vf "p" "y"), .load (vf "q" "y")]
            , .call "P384Element.Set" [.load (vf "p" "z"), .load (vf "q" "z")]
            , .ret (.var "p") ] }

#guard decide (Go.lowerProgFn pk384 tt384 st384 p384PointSetSig p384PointSetSurface
  = .ok p384PointSetFn)
theorem p384PointSet_lower_eq :
    Go.lowerProgFn pk384 tt384 st384 p384PointSetSig p384PointSetSurface = .ok p384PointSetFn := by
  decide +kernel

/-- What `p256AffinePointProjective_lower_eq` pins: a zero point, `x` and
    `y` stored as copies of `p`'s, `z` left at zero for `One`. -/
def p256AffinePointProjectiveFn : GoFunc :=
  { params := [("p", .ptr a256T)],
    body := [ .define "%t0" (.newObj p256T)
            , .store (vf "%t0" "x") (.load (vf "p" "x"))
            , .store (vf "%t0" "y") (.load (vf "p" "y"))
            , .define "pp" (.var "%t0")
            , .call "P256Element.One" [.addr (vf "pp" "z")]
            , .ret (.var "pp") ] }

#guard decide (Go.lowerProgFn pk256 tt256 st256 p256AffinePointProjectiveSig
  p256AffinePointProjectiveSurface = .ok p256AffinePointProjectiveFn)
theorem p256AffinePointProjective_lower_eq :
    Go.lowerProgFn pk256 tt256 st256 p256AffinePointProjectiveSig
      p256AffinePointProjectiveSurface = .ok p256AffinePointProjectiveFn := by
  decide +kernel

end Nistec

/-! ## The general `if`, `switch`, the condition loop, n-way assignment and `append`

`Go.lowerProgFn` on the forms the grammar gained for SHA-384/512's hashing
path, in a miniature package `sh` shaped like crypto/internal/fips140/sha512
(a digest with a buffer; `Reset` by a `switch` on the size, whose `default`
panics; `Write` through the buffer, with named results and bare `return`s;
`blk` consuming whole blocks in a condition loop, with n-way `:=` and `=`;
`check` padding with an `if`/`else if`/`else`; `Sum` appending a copy's
checksum with a spread `append`). It computes no hash. Each function is the
Go text of the same function in tools/goprobe-lowering/main.go, and every
expected value below is that program's output on go1.24.7, quoted beside it.
The package is lowered, linked (`runPkgs`) and run, so the checks run the
translations as well as pin them.

`Sum` declares its checksum with `var hash [4]byte; hash = d0.check()`.
The pinned `sha512.Digest.Sum` writes `hash := d0.checkSum()`, an array
bound by `:=` and then sliced; when this package was written lowering moved
only a `var`-declared array to the heap. It now moves that one too
(`Lower.splitHeapDefs`, pinned in Gate/Sha512Lower.lean); the spelling here
is kept as it was. -/

namespace Sh

/-- `sh`'s one type, `D`, as declared. -/
def declsSh : List STypeDecl :=
  [fromExternal go_typedecl "type D struct { h [4]uint64; x [8]byte; nx int; len uint64; size int }"]
#guard (typeTable declsSh).isOk
def ttSh : TypeTable := typeTabled declsSh (by decide)

def sigReset : SSig := fromExternal go_sig "func (d *D) Reset()"
def sigNew : SSig := fromExternal go_sig "func New(size int) *D"
def sigBlk : SSig := fromExternal go_sig "func (d *D) blk(p []byte)"
def sigWrite : SSig := fromExternal go_sig "func (d *D) Write(p []byte) (nn int, err error)"
def sigCheck : SSig := fromExternal go_sig "func (d *D) check() [4]byte"
def sigSum : SSig := fromExternal go_sig "func (d *D) Sum(in []byte) []byte"
def sigR1 : SSig := fromExternal go_sig "func r1() []byte"
def sigR2a : SSig := fromExternal go_sig "func r2a() []byte"
def sigR2b : SSig := fromExternal go_sig "func r2b() []byte"
def sigR2len : SSig := fromExternal go_sig "func r2len() uint64"
def sigR3 : SSig := fromExternal go_sig "func r3() uint64"
def sigGrow : SSig := fromExternal go_sig "func grow() []byte"
def sigSw : SSig := fromExternal go_sig "func sw() uint64"
def sigWr0 : SSig := fromExternal go_sig "func wr0() int"
def sigMix : SSig := fromExternal go_sig "func mix(a []byte, b []uint64) int"
def sigMixw : SSig := fromExternal go_sig "func mixw(d *D, a []byte, b []uint64) int"

/-- `sh`'s signatures. -/
def sigsSh : List SSig :=
  [sigReset, sigNew, sigBlk, sigWrite, sigCheck, sigSum, sigR1, sigR2a, sigR2b, sigR2len, sigR3,
   sigGrow, sigSw, sigWr0, sigMix, sigMixw]
#guard (sigTable ttSh sigsSh).isOk
def stSh : SigTable := sigTabled ttSh sigsSh (by decide)
#guard (pkgOf ttSh sigsSh []).isOk
/-- `sh`, its fields followed by name (`withTypes`). -/
def pkSh : Pkg := ((pkgOfd ttSh sigsSh [] (by decide)).withTypes declsSh).withName "sh"

/-- `lowerProgFn` in `sh`. -/
def lp (sig : SSig) (body : List SStmt) : Except Refusal GoFunc := Go.lowerProgFn pkSh ttSh stSh sig body

/-- `lp sig body` refuses with exactly this construct and detail. -/
def lpRefusal (sig : SSig) (body : List SStmt) : Option (String × String) :=
  match lp sig body with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

/-- `x := make([]T, k)`, built directly: the grammar does not parse a type
    as a call argument. -/
def mkMake (x t : String) (k : Nat) : SStmt :=
  .define [x] [.call (.ident "make") [.typeExpr (.slice (.basic t)), .lit k]]

def resetBody : List SStmt := fromExternal go "switch d.size {
case 1:
    d.h[0] = 10;
    d.h[1] = 11;
    d.h[2] = 12;
    d.h[3] = 13;
case 2, 3:
    d.h[0] = 20;
    d.h[1] = 21;
    d.h[2] = 22;
    d.h[3] = 23;
default:
    panic(\"unknown size\")
};
d.nx = 0;
d.len = 0"
def newBody : List SStmt := fromExternal go "d := &D{size: size};\nd.Reset();\nreturn d"
def blkBody : List SStmt := fromExternal go "h0, h1, h2, h3 := d.h[0], d.h[1], d.h[2], d.h[3];
for len(p) >= 8 {
    a, b, c, e := h0, h1, h2, h3;
    for i := 0; i < 8; i++ {
        t := a*3 + uint64(p[i]);
        a = b;
        b = c;
        c = e;
        e = t
    };
    h0 += a;
    h1 += b;
    h2 += c;
    h3 += e;
    p = p[8:]
};
d.h[0], d.h[1], d.h[2], d.h[3] = h0, h1, h2, h3"
def writeBody : List SStmt := fromExternal go "nn = len(p);
if nn == 0 {
    return
};
d.len += uint64(nn);
if d.nx > 0 {
    n := copy(d.x[d.nx:], p);
    d.nx += n;
    if d.nx == 8 {
        d.blk(d.x[:]);
        d.nx = 0
    };
    p = p[n:]
};
if len(p) >= 8 {
    n := len(p) &^ 7;
    d.blk(p[:n]);
    p = p[n:]
};
if len(p) > 0 {
    d.nx = copy(d.x[:], p)
};
return"
def checkBody : List SStmt := fromExternal go "var t uint64;
if d.len%8 < 4 {
    t = 4 - d.len%8
} else if d.len%8 == 4 {
    t = 8
} else {
    t = 12 - d.len%8
};
var pad [16]byte;
pad[0] = 0x80;
d.Write(pad[:t]);
var out [4]byte;
out[0] = byte(d.h[0]);
out[1] = byte(d.h[1]);
out[2] = byte(d.h[2]);
out[3] = byte(d.h[3]);
return out"
def sumBody : List SStmt := fromExternal go "d0 := new(D);
*d0 = *d;
var hash [4]byte;
hash = d0.check();
return append(in, hash[:d.size]...)"
def r1Body : List SStmt :=
  fromExternal go "d := New(1)" ++ [mkMake "p" "byte" 13] ++
  fromExternal go "for i := 0; i < 13; i++ {
    p[i] = byte(i * 7)
};
d.Write(p[:3]);
d.Write(p[3:])" ++ [mkMake "out" "byte" 0] ++ fromExternal go "return d.Sum(out)"
/-- The digest of size 3, sixteen bytes `1 … 16` written to it. -/
def fill16 : List SStmt :=
  fromExternal go "d := New(3)" ++ [mkMake "p" "byte" 16] ++
  fromExternal go "for i := 0; i < 16; i++ {
    p[i] = byte(i + 1)
};
d.Write(p)"
def r2aBody : List SStmt := fill16 ++ [mkMake "out" "byte" 0] ++ fromExternal go "return d.Sum(out)"
def r2bBody : List SStmt :=
  fill16 ++ [mkMake "o1" "byte" 0] ++ (fromExternal go "d.Sum(o1)" : List SStmt) ++
    [mkMake "o2" "byte" 0] ++ fromExternal go "return d.Sum(o2)"
def r2lenBody : List SStmt :=
  fill16 ++ [mkMake "out" "byte" 0] ++ fromExternal go "d.Sum(out);\nreturn d.len*100 + uint64(d.nx)"
def r3Body : List SStmt := fromExternal go "New(9);\nreturn 1"
def growBody : List SStmt :=
  [mkMake "s" "byte" 4] ++ fromExternal go "x := s[:];
if len(x) > 0 {
    x := append(x[:1], 7, 8);
    x[0] = 9
};
return append(x, 5)"
def swBody : List SStmt := fromExternal go "a, b, c := uint64(1), uint64(2), uint64(3);
a, b, c = b, c, a;
return a*100 + b*10 + c"
def wr0Body : List SStmt :=
  fromExternal go "d := New(1)" ++ [mkMake "p" "byte" 0] ++ fromExternal go "nn, err := d.Write(p);
if err != nil {
    return 100
};
return nn"

/-- Each function of `sh`: its key, signature and body. -/
def fnsSh : List (String × SSig × List SStmt) :=
  [("D.Reset", sigReset, resetBody), ("New", sigNew, newBody), ("D.blk", sigBlk, blkBody),
   ("D.Write", sigWrite, writeBody), ("D.check", sigCheck, checkBody), ("D.Sum", sigSum, sumBody),
   ("r1", sigR1, r1Body), ("r2a", sigR2a, r2aBody), ("r2b", sigR2b, r2bBody),
   ("r2len", sigR2len, r2lenBody), ("r3", sigR3, r3Body), ("grow", sigGrow, growBody),
   ("sw", sigSw, swBody), ("wr0", sigWr0, wr0Body)]

-- Every function translates.
#guard fnsSh.all fun (_, s, b) => (lp s b).isOk

/-- `d.h[i]`, through the pointer `d`. -/
def hAt (i : Nat) : GoPlace := .idx (.fld (.deref (.var "d")) "h") (.lit i)
/-- `d.f` as a value. -/
def dF (f : String) : GoExpr := .load (.fld (.deref (.var "d")) f)
/-- The four stores of `Reset`'s case clause `k`. -/
def resetStores (k : Nat) : List GoStmt :=
  (List.range 4).map fun i => .store (hAt i) (.conv .uint64 (.lit (k + i)))

-- `switch d.size { case 1: …; case 2, 3: …; default: panic(…) }` is an
-- `ifElse` chain: the cases compared in order, the list `2, 3` one
-- comparison each with the clause body repeated, the default last, its
-- panic `ifPanic` on `true`.
#guard (match lp sigReset resetBody with
  | .ok f => f.body ==
      [ .ifElse (.bin .eq (dF "size") (.lit 1)) (resetStores 10)
          [ .ifElse (.bin .eq (dF "size") (.lit 2)) (resetStores 20)
              [ .ifElse (.bin .eq (dF "size") (.lit 3)) (resetStores 20)
                  [.ifPanic (.boolLit true) "unknown size"] ] ]
      , .store (.fld (.deref (.var "d")) "nx") (.conv .int (.lit 0))
      , .store (.fld (.deref (.var "d")) "len") (.conv .uint64 (.lit 0)) ]
  | .error _ => false)

-- `x := append(x[:1], 7, 8)` in an inner block appends into a fresh
-- temporary and then declares `x` from it, shadowing the outer `x` rather
-- than writing it; `return append(x, 5)` appends into another temporary.
#guard (match lp sigGrow growBody with
  | .ok f => f.body ==
      [ .define "s" (.makeSlice .byte 4)
      , .define "x" (.slice (.var "s") (.lit 0) (.len (.var "s")))
      , .ifElse (.bin .gt (.len (.var "x")) (.lit 0))
          [ .appendTo (.var "%t0") (.slice (.var "x") (.lit 0) (.lit 1))
              [.conv .byte (.lit 7), .conv .byte (.lit 8)]
          , .define "x" (.var "%t0")
          , .store (.sliceIdx (.var "x") (.lit 0)) (.conv .byte (.lit 9)) ]
          []
      , .appendTo (.var "%t1") (.var "x") [.conv .byte (.lit 5)]
      , .ret (.var "%t1") ]
  | .error _ => false)

-- `a, b, c = b, c, a` is one `storeN`, every value read before any write.
#guard (match lp sigSw swBody with
  | .ok f => (f.body.drop 3).take 1 ==
      [.storeN [.var "a", .var "b", .var "c"] [.var "b", .var "c", .var "a"]]
  | .error _ => false)

-- `blk`: the condition loop keeps its condition whole, and the eight-way
-- (here four-way) store into `d.h[i]` is one `storeN`.
#guard (match lp sigBlk blkBody with
  | .ok f =>
      (match f.body.drop 4 with
        | .forCond c _ :: _ => c == .bin .ge (.len (.var "p")) (.lit 8)
        | _ => false) &&
      f.body.getLast? == some (.storeN [hAt 0, hAt 1, hAt 2, hAt 3]
        [.var "h0", .var "h1", .var "h2", .var "h3"])
  | .error _ => false)

-- `Write`: a bare `return` inside an `if` returns the named results; `d.nx =
-- copy(d.x[:], p)` writes the count to the field; `d.x[d.nx:]` slices the
-- buffer through the pointer.
#guard (match lp sigWrite writeBody with
  | .ok f =>
      f.body.take 4 ==
        [ .varDecl "nn" .int, .varDecl "err" .error, .assign "nn" (.len (.var "p"))
        , .ifElse (.bin .eq (.var "nn") (.lit 0))
            [.ret (.strctLit [("%r0", .var "nn"), ("%r1", .var "err")])] [] ] &&
      (f.body.drop 7).take 1 ==
        [ .ifElse (.bin .gt (.len (.var "p")) (.lit 0))
            [.copyTo (some (.fld (.deref (.var "d")) "nx"))
              (.slice (.addr (.fld (.deref (.var "d")) "x")) (.lit 0) (.lit 8)) (.var "p")] [] ]
  | .error _ => false)

/-! ### `sh`, linked and run -/

/-- A translation's function, or the empty function when it refuses (each
    is checked above to translate). -/
def fnOf : Except Refusal GoFunc → GoFunc
  | .ok f => f
  | .error _ => { params := [], body := [] }

/-- The program: `sh`. -/
def pkgsSh : List GoPackage :=
  [{ name := "sh", funcs := fnsSh.map fun (n, s, b) => (n, fnOf (lp s b)) }]

/-- Run a function of `sh` from an empty state. -/
def runF (f : String) : Except GoPanic (Option GoValue × State) :=
  runPkgs pkgsSh 40 f [] { env := [], store := { arrays := fun _ => #[] } }

/-- The value a run returned, if it returned. -/
def resOf : Except GoPanic (Option GoValue × State) → Option GoValue
  | .ok (v, _) => v
  | .error _ => none

/-- The elements of the heap slice a run returned. -/
def sliceVals : Except GoPanic (Option GoValue × State) → Option (List GoValue)
  | .ok (some (.hslice c path off len _), st) => readRange st c path off len
  | _ => none

-- probe: `r1 [252]` (size 1, thirteen bytes in two writes, through the
-- buffer; `Sum` appends one byte onto an empty slice).
#guard sliceVals (runF "sh.r1") == some [.u8 252]
-- probe: `r2a [72 216 104]` (size 3, two whole blocks in one write).
#guard sliceVals (runF "sh.r2a") == some [.u8 72, .u8 216, .u8 104]
-- probe: `r2b [72 216 104]`: `Sum` twice on one digest gives the same.
#guard sliceVals (runF "sh.r2b") == some [.u8 72, .u8 216, .u8 104]
-- probe: `r2len 1600`: `Sum` leaves the digest as it was (len 16, nx 0).
#guard resOf (runF "sh.r2len") == some (.u64 1600)
-- probe: `r3 panic: unknown size`: the `default` clause's panic.
#guard (match runF "sh.r3" with
  | .error (.msg m) => m == "unknown size"
  | _ => false)
-- probe: `grow [9 7 8 0 5] 5`: the inner `x :=` shadows, writes through the
-- shared array, and the outer `x` grows by one.
#guard sliceVals (runF "sh.grow") == some [.u8 9, .u8 7, .u8 8, .u8 0, .u8 5]
-- probe: `sw 231`.
#guard resOf (runF "sh.sw") == some (.u64 231)
-- probe: `wr0 0`: an empty write returns at once, `nn` 0 and `err` nil.
#guard resOf (runF "sh.wr0") == some (.i64 0)

/-! ### Refusals, one per reason -/

-- A condition loop whose condition would need a call lifted: Go evaluates
-- it before every iteration, so it is never lifted.
#guard lpRefusal sigBlk (fromExternal go "for r3() > 0 {\n    p = p[1:]\n}")
  = some ("forCond", "a call, new(T) or package variable in a loop condition (Go evaluates it before every iteration)")
-- A case expression that would need a call lifted.
#guard lpRefusal sigReset (fromExternal go "switch d.size {\ncase int(r3()):\n    d.nx = 1\n}")
  = some ("switch", "a call, new(T) or package variable in a case expression (Go evaluates it only when no earlier case matched)")
-- A switch with only a `default`, and one with two (built directly: the
-- grammar parses them, and Go's type checker refuses the second).
#guard lpRefusal sigReset (fromExternal go "switch d.size {\ndefault:\n    d.nx = 1\n}")
  = some ("switch", "a switch with no case clause")
#guard lpRefusal sigReset [.switch (.ident "x") [.caseOf [.lit 1] [], .dflt [], .dflt []]]
  = some ("switch", "two default clauses")
-- `break` in a case clause leaves the switch in Go, not the loop around it,
-- so it is refused there, inside a loop too.
#guard lpRefusal sigBlk (fromExternal go "for len(p) > 0 {\n    switch len(p) {\n    case 1:\n        break\n    };\n    p = p[1:]\n}")
  = some ("brk", "break outside a loop")
-- `fallthrough` is an identifier standing as a statement.
#guard lpRefusal sigReset (fromExternal go "switch d.size {\ncase 1:\n    d.nx = 1;\n    fallthrough;\ncase 2:\n    d.nx = 2\n}")
  = some ("rejectStmt", "a statement the grammar's builders refused: a `for` header that is not the counted loop, an expression statement that is not a call, a `:=` name that is not an identifier, a `var` type that is not a basic type name, or a `const` that is not `const x = e`")
-- A clause head outside a switch (built directly; the grammar makes one
-- from a stray `case`).
#guard lpRefusal sigReset [.caseOf [.lit 1] []] = some ("caseOf", "a `case` clause outside a `switch`")
#guard lpRefusal sigReset (fromExternal go "case 1:\nd.nx = 1")
  = some ("caseOf", "a `case` clause outside a `switch`")
-- A bare `return` where a named result is redeclared (Go: "result
-- parameter nn not in scope at return").
#guard lpRefusal sigWrite (fromExternal go "if len(p) > 0 {\n    nn := 1;\n    return\n};\nreturn")
  = some ("ret", "a bare return where a named result is redeclared (Go refuses it: the result is not in scope)")
-- `append` outside a program, and onto `make(…)` (which the evaluator would
-- refuse for a listed element over an empty array): `make` is no value
-- inside an expression, its type argument refused first.
#guard (match Go.lowerFn ttSh stSh sigGrow growBody with
  | .error r => r.construct == "define" && r.detail == "append outside a program (only a heap slice grows)"
  | .ok _ => false)
#guard lpRefusal sigGrow [.define ["x"] [.call (.ident "append")
    [.call (.ident "make") [.typeExpr (.slice (.basic "byte")), .lit 0], .lit 1]], .ret [.ident "x"]]
  = some ("typeExpr", "type in expression position")
-- Spreading a slice of another element type, and a spread call of anything
-- but `append`.
#guard lpRefusal sigMix (fromExternal go "a = append(a, b...);\nreturn 0")
  = some ("assign", "a slice of one element type where a slice of another is wanted")
#guard lpRefusal sigMix (fromExternal go "a = mix2(a, b...);\nreturn 0")
  = some ("callSpread", "a call with a spread argument (want `x = append(s, xs...)`, `x := append(s, xs...)` or `return append(s, xs...)`)")
-- The blank identifier as a target of an n-way assignment.
#guard lpRefusal sigSw (fromExternal go "a, b, c := uint64(1), uint64(2), uint64(3);\na, _, c = b, c, a;\nreturn a")
  = some ("assign", "_ is not a parameter or a local")
-- `l = copy(…)` into a target that is not an `int`.
#guard lpRefusal sigMix (fromExternal go "var u uint64;\nu = copy(a, a);\nreturn 0")
  = some ("assign", "copy's count assigned to a target that is not an int")
-- `l = copy(…)` into a target whose type lowering does not know (`k := 0`
-- declares no type), and into a field of type `int`, which is accepted.
#guard lpRefusal sigMixw (fromExternal go "k := 0;\nk = copy(a, a);\nreturn k")
  = some ("assign", "copy's count assigned to a target whose type lowering does not know")
#guard (match lp sigMixw (fromExternal go "d.nx = copy(a, a);\nreturn 0") with
  | .ok f => f.body.take 1 == [.copyTo (some (.fld (.deref (.var "d")) "nx")) (.var "a") (.var "a")]
  | .error _ => false)

/-! ### Fields and elements: targets and slices -/

/-- `d.x[lo:8]`, the buffer sliced through the pointer. -/
def dxFrom (lo : Nat) : GoExpr := .slice (.addr (.fld (.deref (.var "d")) "x")) (.lit lo) (.lit 8)

-- A field and an element as assignment targets: stores to the place.
#guard (match lp sigMixw (fromExternal go "d.nx = 3;\nd.h[1] = 7;\nreturn 0") with
  | .ok f => f.body.take 2 ==
      [ .store (.fld (.deref (.var "d")) "nx") (.conv .int (.lit 3))
      , .store (hAt 1) (.conv .uint64 (.lit 7)) ]
  | .error _ => false)
-- A field that `D` does not have.
#guard lpRefusal sigMixw (fromExternal go "d.zz = 1;\nreturn 0")
  = some ("assign", "d.zz, which is not a field")
-- A sliced field carries its element type: `d.x[:]` is a `[]byte`. It goes
-- where a `[]byte` is wanted, and is refused where a `[]uint64` is, as a
-- value, as a spread argument of `append` and as an operand of `copy`.
#guard (match lp sigMixw (fromExternal go "a = d.x[:];\nreturn 0") with
  | .ok f => f.body.take 1 == [.assign "a" (dxFrom 0)]
  | .error _ => false)
#guard (match lp sigMixw (fromExternal go "a = append(a, d.x[2:]...);\nreturn 0") with
  | .ok f => f.body.take 1 == [.appendSpread (.var "a") (.var "a") (dxFrom 2)]
  | .error _ => false)
#guard lpRefusal sigMixw (fromExternal go "b = d.x[:];\nreturn 0")
  = some ("assign", "a slice of one element type where a slice of another is wanted")
#guard lpRefusal sigMixw (fromExternal go "b = append(b, d.x[:]...);\nreturn 0")
  = some ("assign", "a slice of one element type where a slice of another is wanted")
#guard lpRefusal sigMixw (fromExternal go "copy(d.x[:], b);\nreturn 0")
  = some ("exprStmt", "copy between slices of different element types")
-- A slice of an array inside a local (only a whole local array is moved
-- to the heap), and a slice of a field that is no array or slice.
#guard lpRefusal sigMixw (fromExternal go "var e D;\na = e.x[:];\nreturn 0")
  = some ("sliceExpr", "a slice of an array inside a local (only a whole local array is moved to the heap)")
#guard lpRefusal sigMixw (fromExternal go "a = d.h[1][0:];\nreturn 0")
  = some ("sliceExpr", "a sliced field or element that is not a slice, an array or a pointer to an array")

end Sh

/-! ## Embedded fields, unnamed results, three-clause loops and returned multi-result calls

`Go.lowerProgFn` on the forms the grammar and lowering gained for
crypto/internal/fips140/aes at go1.24.7, in a miniature package `emb`
shaped like it: `Outer` embeds `mid`, which embeds `inner`, whose round
count and round keys are reached through promoted fields (`&c.inner`,
`c.rounds`, `o.enc[k]`); `fill` has the key expansion's first two loop
shapes, `for i = 0; i < 2; i++` assigning an outer `i` and `for ; i <
c.size(); i++` continuing from it, with a call in the condition whose value
the body changes; `sched` steps by 4 around a counted loop; `count1` is a
counted loop whose bound is a call the body changes; `rounds4` is a counted
loop bounded by a field whose body ends in a four-way assignment of bare
variables; `newO` returns a call with two results. It computes no cipher.
Each function is the Go text of the same function in
tools/goprobe-lowering/main.go (after `wr0`), and every expected value below
is that program's output on go1.24.7, quoted beside it. The package is
lowered, linked and run. -/

namespace Emb

/-- `emb`'s types, as declared: two levels of embedding. -/
def declsEmb : List STypeDecl :=
  fromExternal go_typedecl "type inner struct { rounds int; enc [8]uint32 }; type mid struct { inner }; type Outer struct { mid }"
#guard (typeTable declsEmb).isOk
def ttEmb : TypeTable := typeTabled declsEmb (by decide)

def sigSize : SSig := fromExternal go_sig "func (b *inner) size() int"
def sigFill : SSig := fromExternal go_sig "func fill(c *inner, n int) int"
def sigSched : SSig := fromExternal go_sig "func sched(c *inner) uint32"
def sigRounds4 : SSig := fromExternal go_sig "func rounds4(c *inner) uint32"
def sigBuild : SSig := fromExternal go_sig "func build(c *Outer, n int) (*Outer, error)"
def sigNewO : SSig := fromExternal go_sig "func newO(n int) (*Outer, error)"
def sigFillI : SSig := fromExternal go_sig "func fillI() int"
def sigRun1 : SSig := fromExternal go_sig "func run1() int"
def sigCount1 : SSig := fromExternal go_sig "func count1() int"
def sigR4 : SSig := fromExternal go_sig "func r4() uint32"
def sigEncAt : SSig := fromExternal go_sig "func encAt(k int) uint32"
def sigTk : SSig := fromExternal go_sig "func tk(p *int) int"
def sigOne : SSig := fromExternal go_sig "func one() (int, uint64)"
def sigBrk1 : SSig := fromExternal go_sig "func brk1() int"
def sigBrk2 : SSig := fromExternal go_sig "func brk2() int"
def sigDec1 : SSig := fromExternal go_sig "func dec1() int"
def sigLe1 : SSig := fromExternal go_sig "func le1() int"
def sigOther1 : SSig := fromExternal go_sig "func other1() int"
def sigStep : SSig := fromExternal go_sig "func step(i int) int"
def sigPostCall1 : SSig := fromExternal go_sig "func postCall1() int"

/-- `emb`'s signatures (`tk` and `one` only for the refusals). -/
def sigsEmb : List SSig :=
  [sigSize, sigFill, sigSched, sigRounds4, sigBuild, sigNewO, sigFillI, sigRun1, sigCount1, sigR4,
   sigEncAt, sigTk, sigOne, sigBrk1, sigBrk2, sigDec1, sigLe1, sigOther1, sigStep, sigPostCall1]
#guard (sigTable ttEmb sigsEmb).isOk
def stEmb : SigTable := sigTabled ttEmb sigsEmb (by decide)
#guard (pkgOf ttEmb sigsEmb []).isOk
/-- `emb`, its fields followed by name (`withTypes`). -/
def pkEmb : Pkg := ((pkgOfd ttEmb sigsEmb [] (by decide)).withTypes declsEmb).withName "emb"

/-- `lowerProgFn` in `emb`. -/
def lp (sig : SSig) (body : List SStmt) : Except Refusal GoFunc :=
  Go.lowerProgFn pkEmb ttEmb stEmb sig body

/-- `lp sig body` refuses with exactly this construct and detail. -/
def lpRefusal (sig : SSig) (body : List SStmt) : Option (String × String) :=
  match lp sig body with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

def sizeBody : List SStmt := fromExternal go "return (b.rounds + 1) * 2"
def fillBody : List SStmt := fromExternal go "c.rounds = n;
var i int;
v := uint32(7);
for i = 0; i < 2; i++ {
    c.enc[i] = v;
    v += 1
};
for ; i < c.size(); i++ {
    c.enc[i] = c.enc[i-1]*3 + c.enc[i-2];
    if i == 4 {
        c.rounds = 1
    }
};
return i"
def schedBody : List SStmt := fromExternal go "n := 8;
var s uint32;
for i := 0; i < n; i += 4 {
    for j := 0; j < 4; j++ {
        s = s*5 + c.enc[i+j]
    }
};
return s"
def rounds4Body : List SStmt := fromExternal go "s0, s1, s2, s3 := uint32(1), uint32(2), uint32(3), uint32(4);
var t0, t1, t2, t3 uint32;
for r := 0; r < c.rounds-1; r++ {
    t0 = s1 ^ c.enc[r];
    t1 = s2 + s0;
    t2 = s3 * 3;
    t3 = s0 + 1;
    s0, s1, s2, s3 = t0, t1, t2, t3
};
return s0 ^ s1 ^ s2 ^ s3"
def buildBody : List SStmt := fromExternal go "fill(&c.inner, n);
c.rounds = c.rounds + 4;
return c, nil"
def newOBody : List SStmt := fromExternal go "return build(&Outer{}, n)"
def fillIBody : List SStmt := fromExternal go "c := new(inner);
return fill(c, 3)"
def run1Body : List SStmt := fromExternal go "o, err := newO(3);
if err != nil {
    return 1000
};
s := int(sched(&o.inner));
return o.rounds*10000000 + s"
def count1Body : List SStmt := fromExternal go "c := new(inner);
c.rounds = 3;
k := 0;
for i := 0; i < c.size(); i++ {
    k += i;
    if i == 2 {
        c.rounds = 0
    }
};
return k"
def r4Body : List SStmt := fromExternal go "o, _ := newO(3);
return rounds4(&o.inner)"
def encAtBody : List SStmt := fromExternal go "o, _ := newO(3);
return o.enc[k]"
def brk1Body : List SStmt := fromExternal go "k := 0;
for i := 0; i < 10; i += 1 {
    if i == 3 {
        break
    };
    k += i
};
return k"
def brk2Body : List SStmt := fromExternal go "c := new(inner);
c.rounds = 9;
k := 0;
for i := 0; i < c.size(); i += 2 {
    if i == 6 {
        break
    };
    k = k*10 + i
};
return k"
def dec1Body : List SStmt := fromExternal go "k := 0;
for i := 5; i > 0; i-- {
    k = k*10 + i
};
return k"
def le1Body : List SStmt := fromExternal go "k := 0;
for i := 0; i <= 4; i++ {
    k += i
};
return k"
def other1Body : List SStmt := fromExternal go "k := 0;
j := 0;
for i := 0; j < 10; i++ {
    j += i;
    k = i
};
return k*100 + j"
def stepBody : List SStmt := fromExternal go "return i + 1"
def postCall1Body : List SStmt := fromExternal go "k := 0;
for i := 0; i < 20; i += step(i) {
    k += i
};
return k"

/-- Each function of `emb`: its key, signature and body. -/
def fnsEmb : List (String × SSig × List SStmt) :=
  [("inner.size", sigSize, sizeBody), ("fill", sigFill, fillBody), ("sched", sigSched, schedBody),
   ("rounds4", sigRounds4, rounds4Body), ("build", sigBuild, buildBody), ("newO", sigNewO, newOBody),
   ("fillI", sigFillI, fillIBody), ("run1", sigRun1, run1Body), ("count1", sigCount1, count1Body),
   ("r4", sigR4, r4Body), ("encAt", sigEncAt, encAtBody), ("brk1", sigBrk1, brk1Body),
   ("brk2", sigBrk2, brk2Body), ("dec1", sigDec1, dec1Body), ("le1", sigLe1, le1Body),
   ("other1", sigOther1, other1Body), ("step", sigStep, stepBody),
   ("postCall1", sigPostCall1, postCall1Body)]

-- Every function translates.
#guard fnsEmb.all fun (_, s, b) => (lp s b).isOk

/-- `c.f`, through the pointer `c`. -/
def cF (f : String) : GoPlace := .fld (.deref (.var "c")) f
/-- `c.enc[e]`. -/
def encAt' (e : GoExpr) : GoPlace := .idx (cF "enc") e
/-- `int(k)`. -/
def intLit (k : Nat) : GoExpr := .conv .int (.lit k)

-- `fill`: each three-clause loop is a block holding its init and a
-- condition loop whose body ends in the post statement (`i++` is
-- `i += 1`). The first assigns the outer `i`, declared before it, so the
-- second continues from its final value; the second has no init, and its
-- condition's call is lifted to the top of the loop body, evaluated before
-- every iteration, with `if c {} else { break }` after it.
#guard (match lp sigFill fillBody with
  | .ok f => f.body.drop 3 ==
      [ .ifElse (.boolLit true)
          [ .assign "i" (intLit 0)
          , .forCond (.bin .lt (.var "i") (.lit 2))
              [ .store (encAt' (.var "i")) (.var "v")
              , .compound .add "v" (.lit 1)
              , .compound .add "i" (.lit 1) ] ]
          []
      , .ifElse (.boolLit true)
          [ .forCond (.boolLit true)
              [ .callTo (some (.var "%t0")) "emb.inner.size" [.var "c"]
              , .ifElse (.bin .lt (.var "i") (.var "%t0")) [] [.brk]
              , .store (encAt' (.var "i"))
                  (.bin .add (.bin .mul (.load (encAt' (.bin .sub (.var "i") (.lit 1)))) (.lit 3))
                    (.load (encAt' (.bin .sub (.var "i") (.lit 2)))))
              , .ifElse (.bin .eq (.var "i") (.lit 4)) [.store (cF "rounds") (intLit 1)] []
              , .compound .add "i" (.lit 1) ] ]
          []
      , .ret (.var "i") ]
  | .error _ => false)

-- `sched`: the step of 4 is the post statement `i += 4`; the counted loop
-- inside keeps its tree.
#guard (match lp sigSched schedBody with
  | .ok f => f.body.drop 2 ==
      [ .ifElse (.boolLit true)
          [ .define "i" (intLit 0)
          , .forCond (.bin .lt (.var "i") (.var "n"))
              [ .forCount "j" (intLit 4)
                  [.assign "s" (.bin .add (.bin .mul (.var "s") (.lit 5))
                    (.load (encAt' (.bin .add (.var "i") (.var "j")))))]
              , .compound .add "i" (.lit 4) ] ]
          []
      , .ret (.var "s") ]
  | .error _ => false)

-- `count1`: a counted loop whose bound is a call is the three-clause loop,
-- not `forCount` (which would evaluate the bound once).
#guard (match lp sigCount1 count1Body with
  | .ok f => (f.body.drop 3).take 1 ==
      [ .ifElse (.boolLit true)
          [ .define "i" (intLit 0)
          , .forCond (.boolLit true)
              [ .callTo (some (.var "%t0")) "emb.inner.size" [.var "c"]
              , .ifElse (.bin .lt (.var "i") (.var "%t0")) [] [.brk]
              , .compound .add "k" (.var "i")
              , .ifElse (.bin .eq (.var "i") (.lit 2)) [.store (cF "rounds") (intLit 0)] []
              , .compound .add "i" (.lit 1) ] ]
          [] ]
  | .error _ => false)

-- `rounds4`: the loop bounded by `c.rounds - 1`, a load through a pointer,
-- is `forCount`: its body's four-way assignment of bare variables rebinds
-- names and writes no location (`GoStmt.writesStore`), so the bound check
-- accepts it.
#guard (match lp sigRounds4 rounds4Body with
  | .ok f =>
      (match f.body.dropWhile (fun s => match s with | .forCount _ _ _ => false | _ => true) with
        | .forCount "r" b body :: _ =>
            b == .bin .sub (.load (cF "rounds")) (.lit 1) &&
            body.getLast? == some (.storeN [.var "s0", .var "s1", .var "s2", .var "s3"]
              [.var "t0", .var "t1", .var "t2", .var "t3"])
        | _ => false)
  | .error _ => false)

-- `build`: `&c.inner` and `c.rounds` are promoted from two levels down,
-- the places spelled out through each embedded field.
#guard (match lp sigBuild buildBody with
  | .ok f => f.body ==
      [ .call "emb.fill" [.addr (.fld (cF "mid") "inner"), .var "n"]
      , .store (.fld (.fld (cF "mid") "inner") "rounds")
          (.bin .add (.load (.fld (.fld (cF "mid") "inner") "rounds")) (.lit 4))
      , .ret (.strctLit [("%r0", .var "c"), ("%r1", .errNil)]) ]
  | .error _ => false)

-- `newO`: `return build(…)`, a call with two results, through a temporary
-- holding the struct of its results, returned whole.
#guard (match lp sigNewO newOBody with
  | .ok f => f.body.drop 1 ==
      [ .callTo (some (.var "%t1")) "emb.build" [.var "%t0", .var "n"]
      , .ret (.var "%t1") ]
  | .error _ => false)

/-! ### `emb`, linked and run -/

/-- A translation's function, or the empty function when it refuses (each
    is checked above to translate). -/
def fnOf : Except Refusal GoFunc → GoFunc
  | .ok f => f
  | .error _ => { params := [], body := [] }

/-- The program: `emb`. -/
def pkgsEmb : List GoPackage :=
  [{ name := "emb", funcs := fnsEmb.map fun (n, s, b) => (n, fnOf (lp s b)) }]

/-- Run a function of `emb` from an empty state. -/
def runF (f : String) (args : List GoValue := []) : Except GoPanic (Option GoValue × State) :=
  runPkgs pkgsEmb 40 f args { env := [], store := { arrays := fun _ => #[] } }

/-- The value a run returned, if it returned. -/
def resOf : Except GoPanic (Option GoValue × State) → Option GoValue
  | .ok (v, _) => v
  | .error _ => none

-- probe: `emb fillI 5`: the second loop continued from the first's `i`
-- (2) and stopped when the call's value fell to 4 (at `i` = 5), where a
-- condition evaluated once would have run to 8.
#guard resOf (runF "emb.fillI") == some (.i64 5)
-- probe: `emb run1 50873625`: `o.rounds` (promoted, 1 + 4) and `sched`
-- over the round keys `fill` wrote through `&c.inner`.
#guard resOf (runF "emb.run1") == some (.i64 50873625)
-- probe: `emb count1 3`: the bound call re-evaluated each iteration.
#guard resOf (runF "emb.count1") == some (.i64 3)
-- probe: `emb r4 127`.
#guard resOf (runF "emb.r4") == some (.u32 127)
-- probe: `emb enc 7 8 31 101 334 0 0 0`: `o.enc[k]`, promoted, through
-- `newO`'s returned results.
#guard (List.range 8).map (fun k => resOf (runF "emb.encAt" [.i64 (Int64.ofNat k)]))
  == [7, 8, 31, 101, 334, 0, 0, 0].map (fun v => some (.u32 (UInt32.ofNat v)))
-- probe: `emb brk 3 24`: a `break` leaves the loop before the post
-- statement, with a plain condition and with a call in it.
#guard resOf (runF "emb.brk1") == some (.i64 3)
#guard resOf (runF "emb.brk2") == some (.i64 24)
-- probe: `emb loops 54321 10 410 26`: `i--`, `<=`, a condition on another
-- variable, and a post statement holding a call (lifted into the post
-- statement, run after every iteration).
#guard resOf (runF "emb.dec1") == some (.i64 54321)
#guard resOf (runF "emb.le1") == some (.i64 10)
#guard resOf (runF "emb.other1") == some (.i64 410)
#guard resOf (runF "emb.postCall1") == some (.i64 26)

-- The trees: `break` stays in the body, before the post statement; a post
-- statement's call is lifted into it, after the body.
#guard (match lp sigBrk1 brk1Body with
  | .ok f => (f.body.drop 1).take 1 ==
      [ .ifElse (.boolLit true)
          [ .define "i" (intLit 0)
          , .forCond (.bin .lt (.var "i") (.lit 10))
              [ .brkIf (.bin .eq (.var "i") (.lit 3))
              , .compound .add "k" (.var "i")
              , .compound .add "i" (.lit 1) ] ]
          [] ]
  | .error _ => false)
#guard (match lp sigPostCall1 postCall1Body with
  | .ok f => (f.body.drop 1).take 1 ==
      [ .ifElse (.boolLit true)
          [ .define "i" (intLit 0)
          , .forCond (.bin .lt (.var "i") (.lit 20))
              [ .compound .add "k" (.var "i")
              , .callTo (some (.var "%t0")) "emb.step" [.var "i"]
              , .compound .add "i" (.var "%t0") ] ]
          [] ]
  | .error _ => false)

/-! ### Refusals, one per reason -/

-- `continue` in a three-clause loop: refused, so the post statement can
-- never be skipped where Go would run it.
#guard lpRefusal sigFill (fromExternal go "for i := 0; i < n; i += 1 {\n    continue\n};\nreturn 0")
  = some ("cont", "continue (only break leaves a loop early)")
-- A body that declares a name its post statement reads.
#guard lpRefusal sigFill (fromExternal go "k := 1;\nfor i := 0; i < n; i += k {\n    k := 2;\n    k = k + 1\n};\nreturn k")
  = some ("forThree", "a loop body that declares a name its post statement reads (Go runs the post statement in the loop's scope)")
-- The address of a variable the init declares (each iteration has its own
-- copy in Go).
#guard lpRefusal sigFill (fromExternal go "for i := 0; i < n; i += 1 {\n    tk(&i)\n};\nreturn 0")
  = some ("forThree", "a loop that takes the address of a variable its init declares (each iteration has its own copy in Go)")
-- A promoted field: a selector that no depth has keeps its refusal.
#guard lpRefusal sigBuild (fromExternal go "c.zz = 1;\nreturn c, nil")
  = some ("assign", "c.zz, which is not a field")
#guard lpRefusal sigBuild (fromExternal go "x := c.zz;\nreturn c, nil")
  = some ("sel", "c.zz, which is not a field")
-- A returned call whose result types are not the function's.
#guard lpRefusal sigNewO (fromExternal go "return one()")
  = some ("ret", "a returned call of one, whose result types are not the function's")
-- A counted loop bounded by a field whose body writes a location (here a
-- four-way assignment with an element among its targets) stays refused.
#guard lpRefusal sigRounds4 (fromExternal go "var t0, t1 uint32;\nfor r := 0; r < c.rounds-1; r++ {\n    c.enc[0], t0, t1 = t1, t0, 1\n};\nreturn t0")
  = some ("forCount", "a loop whose body may write memory its bound reads")
-- `Go.lowerFn` translates the three-clause loop too, and refuses a call in
-- its condition (it lifts nothing).
#guard (Go.lowerFn ttEmb stEmb sigSched (fromExternal go "var s uint32;\nfor i := 0; i < 8; i += 4 {\n    s = s + 1\n};\nreturn s")).isOk
#guard (match Go.lowerFn ttEmb stEmb sigFill
    (fromExternal go "k := 0;\nfor i := 0; i < tk(&k); i += 1 {\n    k = k + 1\n};\nreturn k") with
  | .error r => r.construct == "call"
  | .ok _ => false)

end Emb

/-! ## A nil pointer result and an error of a declared integer type

`nerr`'s `f` and `g` are the functions of tools/goprobe-nil/main.go, and
every expected value of a run is that program's output on go1.24.7, quoted
beside it. `f` has the shape of aes's `newOutlined`: a nil `*T` and `E(n)`,
`type E int`, on a bad argument.

Before these were modelled, `return nil, E(n)` was accepted as the struct
`{%r0 := errNil, %r1 := int(n)}`: `nil` where a `*T` is wanted became the nil
`error`, and the conversion to `E` where an `error` is wanted a plain `int`.
Neither is Go's value. Each result slot is now checked against its result
type: `nil` is the nil pointer only as a returned result of pointer type,
`E(n)` is an `error` only as a returned result of type `error`, and `nil`,
an integer-valued conversion or a name lowering does not know to be an error
anywhere else a type is given is refused. -/

namespace NilErr

/-- `nerr`'s types. -/
def declsN : List STypeDecl :=
  fromExternal go_typedecl "type T struct { x int }; type E int; type F int; type S struct { err error; n int }; type ES []int; type S2 struct { es []error }"
#guard (typeTable declsN).isOk
def ttN : TypeTable := typeTabled declsN (by decide)

def sigF : SSig := fromExternal go_sig "func f(n int) (*T, error)"
def sigG : SSig := fromExternal go_sig "func g(n int) int"
def sigH : SSig := fromExternal go_sig "func h(n int) (int, error)"
def sigU : SSig := fromExternal go_sig "func u(n int) int"
def sigE1 : SSig := fromExternal go_sig "func e1(n int) error"
def sigP1 : SSig := fromExternal go_sig "func p1() *T"
def sigIsNil : SSig := fromExternal go_sig "func isNil(n int) bool"
def sigNotNil : SSig := fromExternal go_sig "func notNil(n int) bool"
def sigCmp : SSig := fromExternal go_sig "func cmp(a error, b error) bool"
def sigK : SSig := fromExternal go_sig "func k(n int) bool"
def sigL : SSig := fromExternal go_sig "func l(n int) bool"
def sigGE : SSig := fromExternal go_sig "func gE(n int) (E, int)"
def sigGF : SSig := fromExternal go_sig "func gF(n int) (F, int)"
def sigVV : SSig := fromExternal go_sig "func vv(es ...error) bool"
def sigAp : SSig := fromExternal go_sig "func ap(s []error, n int) bool"
def sigL2 : SSig := fromExternal go_sig "func l2(xs []E, ys []F) bool"
def sigL3 : SSig := fromExternal go_sig "func l3(es ES) bool"
def sigL4 : SSig := fromExternal go_sig "func l4(n int, b []byte) bool"
def sigL5 : SSig := fromExternal go_sig "func l5(p *int) bool"

/-- `nerr`'s signatures (`h`, `u`, `e1`, `p1`, `cmp`, `k` and `l` for the
    trees and the refusals). -/
def sigsN : List SSig :=
  [sigF, sigG, sigH, sigU, sigE1, sigP1, sigIsNil, sigNotNil, sigCmp, sigK, sigL, sigGE, sigGF, sigVV, sigAp,
   sigL2, sigL3, sigL4, sigL5]
#guard (sigTable ttN sigsN).isOk
def stN : SigTable := sigTabled ttN sigsN (by decide)
#guard (pkgOf ttN sigsN []).isOk
def pkN : Pkg := ((pkgOfd ttN sigsN [] (by decide)).withTypes declsN).withName "nerr"

/-- `lowerProgFn` in `nerr`. -/
def lp (sig : SSig) (body : List SStmt) : Except Refusal GoFunc :=
  Go.lowerProgFn pkN ttN stN sig body

/-- `lp sig body` refuses with exactly this construct and detail. -/
def lpRefusal (sig : SSig) (body : List SStmt) : Option (String × String) :=
  match lp sig body with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

/-- `lp sig body` translates to exactly this body. -/
def lpBody (sig : SSig) (body : List SStmt) : Option (List GoStmt) :=
  match lp sig body with
  | .ok f => some f.body
  | .error _ => none

def fBody : List SStmt := fromExternal go "if n != 1 {
    return nil, E(n)
};
return new(T), nil"
def gBody : List SStmt := fromExternal go "p, err := f(n);
if err != nil {
    return p.x
};
return 0"
def isNilBody : List SStmt := fromExternal go "p, _ := f(n);
return p == nil"
def notNilBody : List SStmt := fromExternal go "p, _ := f(n);
return nil != p"

/-! ### The trees -/

-- `f`: the nil `*T` is `nilPtr`, and `E(n)` is `errOf "E" (int(n))`.
#guard lpBody sigF fBody ==
  some [ .ifReturn (.bin .ne (.var "n") (.lit 1))
           (.strctLit [("%r0", .nilPtr), ("%r1", .errOf "E" (.conv .int (.var "n")))])
       , .define "%t0" (.newObj (.strct [("x", .int)]))
       , .ret (.strctLit [("%r0", .var "%t0"), ("%r1", .errNil)]) ]
-- `g`: the results read back, compared with `nil`, and the field read
-- through the pointer.
#guard lpBody sigG gBody ==
  some [ .callTo (some (.var "%t0")) "nerr.f" [.var "n"]
       , .define "p" (.load (.fld (.var "%t0") "%r0"))
       , .define "err" (.load (.fld (.var "%t0") "%r1"))
       , .ifReturn (.bin .ne (.var "err") .errNil) (.load (.fld (.deref (.var "p")) "x"))
       , .ret (.conv .int (.lit 0)) ]
-- One result of each kind, under `lowerProgFn` and `lowerFn`.
#guard lpBody sigE1 (fromExternal go "return E(n)") == some [.ret (.errOf "E" (.conv .int (.var "n")))]
#guard lpBody sigP1 (fromExternal go "return nil") == some [.ret .nilPtr]
#guard (match Go.lowerFn ttN stN sigE1 (fromExternal go "return E(n)") with
  | .ok f => f.body == [.ret (.errOf "E" (.conv .int (.var "n")))]
  | .error _ => false)
#guard (match Go.lowerFn ttN stN sigP1 (fromExternal go "return nil") with
  | .ok f => f.body == [.ret .nilPtr]
  | .error _ => false)
-- `E(n)` as the error of an `(int, error)` result, and a constant one.
#guard lpBody sigH (fromExternal go "return 0, E(n)") ==
  some [.ret (.strctLit [("%r0", .conv .int (.lit 0)), ("%r1", .errOf "E" (.conv .int (.var "n")))])]
#guard lpBody sigH (fromExternal go "return 0, E(3)") ==
  some [.ret (.strctLit [("%r0", .conv .int (.lit 0)), ("%r1", .errOf "E" (.conv .int (.lit 3)))])]
-- Both nils of `(*T, error)`.
#guard lpBody sigF (fromExternal go "return nil, nil") ==
  some [.ret (.strctLit [("%r0", .nilPtr), ("%r1", .errNil)])]
-- A name known to be an `error` is still returned as one.
#guard (lp sigH (fromExternal go "_, err := h(n);\nreturn 0, err")).isOk
#guard (lp sigH (fromExternal go "var e error;\nreturn 0, e")).isOk
#guard (lp sigH (fromExternal go "return 0, e1(n)")).isOk

/-! ### Refusals: `nil` and integer values where Go has neither -/

/-- The refusal for `nil` where a type other than `error` is given. -/
def nilElsewhere : String :=
  "nil or an error where a value of a type other than error is wanted (a nil pointer is lowered only as a returned result)"
/-- The refusal for a value whose form is not an error's where an error is
    wanted. -/
def notAnError : String :=
  "a value that is not an error (a conversion, an operator, a bool, an address or an allocation) where an error is wanted"

-- `nil` as an `int` result.
#guard lpRefusal sigH (fromExternal go "return nil, nil") = some ("ret", nilElsewhere)
-- An `int` as an `error` result: a conversion to a basic type, and a local
-- whose type (`E`, over `int`) lowering knows is not `error`.
#guard lpRefusal sigH (fromExternal go "return 0, int(n)") = some ("ret", notAnError)
#guard lpRefusal sigH (fromExternal go "x := E(n);\nreturn 0, x")
  = some ("ret", "a value that lowering does not know to be an error where an error is wanted")
#guard lpRefusal sigF (fromExternal go "x := 3;\nreturn nil, x")
  = some ("ret", "a value that lowering does not know to be an error where an error is wanted")
-- `nil` assigned to an `int`, and passed as one.
#guard lpRefusal sigG (fromExternal go "var x int;\nx = nil;\nreturn x") = some ("assign", nilElsewhere)
#guard lpRefusal sigG (fromExternal go "x := u(nil);\nreturn x") = some ("exprStmt", nilElsewhere)
-- `E(n)` and an integer conversion as an `error` anywhere but a returned
-- result.
#guard lpRefusal sigG (fromExternal go "var e error = E(n);\nreturn 0") = some ("varSpec", notAnError)
#guard lpRefusal sigG (fromExternal go "var e error;\ne = E(n);\nreturn 0") = some ("assign", notAnError)
#guard lpRefusal sigG (fromExternal go "var e error;\ne = uint32(n);\nreturn 0") = some ("assign", notAnError)

/-! ### Refusals: a typed error into an `error` anywhere but a returned result

A value whose type lowering knows to be a declared non-error type or an
integer type (or does not know at all) is refused wherever it is given the
type `error`: a call argument, a typed `var`, an assignment, a struct field.
Carried as the bare integer, two errors of different dynamic types and one
value would compare equal; tools/goprobe-nil prints `cmp(E(5), F(5)) false`. -/

/-- The refusal for a value not known to be an error where one is wanted. -/
def notKnownError : String :=
  "a value that lowering does not know to be an error where an error is wanted"

-- Two typed errors through locals into `error` variables, compared.
#guard lpRefusal sigK (fromExternal go "x := E(n);\ny := F(n);\nvar e1 error = x;\nvar e2 error = y;\nreturn e1 == e2")
  = some ("varSpec", notKnownError)
-- The same through call arguments only.
#guard lpRefusal sigL (fromExternal go "return cmp(E(n), F(n))") = some ("call", notKnownError)
-- A typed error through a local into an `error`, then returned.
#guard lpRefusal sigH (fromExternal go "x := E(n);\nvar e error = x;\nreturn 0, e") = some ("varSpec", notKnownError)
-- A local of type `E` as an `error` argument, assigned, and as a field.
#guard lpRefusal sigL (fromExternal go "x := E(n);\nreturn cmp(x, nil)") = some ("call", notKnownError)
#guard lpRefusal sigL (fromExternal go "var e error;\nx := E(n);\ne = x;\nreturn true") = some ("assign", notKnownError)
#guard lpRefusal sigL (fromExternal go "x := E(n);\ns := S{err: x, n: 1};\nreturn true") = some ("composite", notKnownError)
#guard lpRefusal sigL (fromExternal go "x := E(n);\ns := S{x, 1};\nreturn true") = some ("composite", notKnownError)
#guard lpRefusal sigL (fromExternal go "s := S{err: E(n), n: 1};\nreturn true") = some ("composite", notAnError)
-- An error known to be one still passes, and so does `nil`.
#guard (lp sigCmp (fromExternal go "return a == b")).isOk
#guard (lp sigL (fromExternal go "e := e1(n);\nreturn cmp(e, nil)")).isOk
#guard (lp sigL (fromExternal go "s := S{err: nil, n: 1};\nreturn true")).isOk

/-! ### Refusals: the other routes into an `error`

Tuple assignment and `:=` redeclaration from a call with several results,
a variadic call's trailing arguments, `append` elements and the elements of
an array literal ranged over each give a value the type `error`, and each
is checked as an assignment is. -/

-- Tuple `=` into `error` variables and into an `error` field, and `:=`
-- redeclaring an `error` variable of the block, from results of type `E`.
#guard lpRefusal sigL (fromExternal go "var e, f error;\nvar k int;\ne, k = gE(n);\nf, k = gF(n);\nreturn e == f")
  = some ("assign", notKnownError)
#guard lpRefusal sigL (fromExternal go "var s S;\nvar k int;\ns.err, k = gE(n);\nreturn true")
  = some ("assign", notKnownError)
#guard lpRefusal sigL (fromExternal go "var e error;\ne, k := gE(n);\nreturn k == 0")
  = some ("define", notKnownError)
-- Variadic `...error` trailing arguments of types `E` and `F`; `nil` passes.
#guard lpRefusal sigL (fromExternal go "x := E(n);\ny := F(n);\nreturn vv(x, y)") = some ("call", notKnownError)
#guard (lp sigL (fromExternal go "return vv(nil, nil)")).isOk
-- An element of type `E` appended to a `[]error`; `nil` passes.
#guard lpRefusal sigAp (fromExternal go "x := E(n);\ns = append(s, x);\nreturn true") = some ("assign", notKnownError)
#guard (lp sigAp (fromExternal go "s = append(s, nil);\nreturn true")).isOk
-- The elements of a `[2]error` literal ranged over.
#guard lpRefusal sigL (fromExternal go "x := E(n);\ny := F(n);\nr := false;\nfor _, e := range [2]error{x, y} {\n    r = cmp(e, e)\n};\nreturn r")
  = some ("forRange", notKnownError)
-- `nil == nil` and `nil != nil` (not Go).
#guard lpRefusal sigL (fromExternal go "return nil == nil")
  = some ("binop", "nil == nil (Go refuses it: the operator is not defined on untyped nil)")
#guard lpRefusal sigL (fromExternal go "return nil != nil")
  = some ("binop", "nil != nil (Go refuses it: the operator is not defined on untyped nil)")

/-! ### A call whose signature lowering does not have

With the signature table missing the callee, its parameters' types are
unknown and any of them may be an `error`, so the call is refused, whatever
its arguments. No argument's translation tells it apart from a typed error:
a pointer conversion `(*E)(p)` lowers to the bare `p`, a declared `E(x)` to
the same conversion as `int(x)`, and a local's type may be rebuilt from the
resolved type, which reads `E` as `int`. (A method whose signature is
missing was already refused, by `methodKey`.) Every shipped harness builds
the signature table from the same list as the package's results table, so
no library tree is affected. -/

/-- `nerr`'s signature table without `cmp`, `g` and `u`. -/
def sigsPart : List SSig := [sigL, sigIsNil, sigL2, sigL3, sigL4, sigL5]
#guard (sigTable ttN sigsPart).isOk
def stPart : SigTable := sigTabled ttN sigsPart (by decide)

/-- `lowerProgFn` in `nerr` with the partial signature table. -/
def lpPart (sig : SSig) (body : List SStmt) : Except Refusal GoFunc :=
  Go.lowerProgFn pkN ttN stPart sig body

/-- The refusal of a call whose signature is missing. -/
def unknownCall (k : String) : String :=
  s!"a call of {k}, whose signature is not in the signature table"

-- Two typed errors passed to `cmp`, whose signature is missing: refused.
-- (Accepted, `cmp(E(5), F(5))` would compare the integers and give `true`;
-- go1.24.7 gives `false`.)
#guard (match lpPart sigL (fromExternal go "x := E(n);\ny := F(n);\nreturn cmp(x, y)") with
  | .error r => (r.construct, r.detail) == ("call", unknownCall "cmp")
  | .ok _ => false)
-- An `int` parameter passed to `g`, whose signature is missing: refused
-- too. (This call was accepted while arguments of a written predeclared
-- type were cleared; the rule now refuses the call by its callee alone.)
#guard (match lpPart sigL (fromExternal go "k := g(n);\nreturn k == 0") with
  | .error r => (r.construct, r.detail) == ("call", unknownCall "g")
  | .ok _ => false)
-- A call with no arguments at all is refused too: the callee is unknown.
#guard (match lpPart sigL (fromExternal go "k := g();\nreturn k == 0") with
  | .error r => (r.construct, r.detail) == ("call", unknownCall "g")
  | .ok _ => false)
-- As a statement.
#guard (match lpPart sigL (fromExternal go "u(n);\nreturn true") with
  | .error r => (r.construct, r.detail) == ("exprStmt", unknownCall "u")
  | .ok _ => false)
-- With the signature, the same calls are accepted.
#guard (lp sigL (fromExternal go "k := g(n);\nreturn k == 0")).isOk
#guard (lp sigL (fromExternal go "u(n);\nreturn true")).isOk

-- Two pointer conversions of one `*int` parameter passed to `cmp`. `*E` and
-- `*F` implement `error`, and `(*E)(p)` lowers to the bare `p`. Without
-- `cmp`'s signature the call is refused by its callee; with it, `errOk`
-- refuses `p` where an `error` is wanted. (Accepted, the two pointers would
-- compare equal and give `true`; tools/goprobe-nil prints `l5(&x) false`.)
def l5Body : List SStmt := fromExternal go "return cmp((*E)(p), (*F)(p))"
#guard (match lpPart sigL5 l5Body with
  | .error r => (r.construct, r.detail) == ("call", unknownCall "cmp")
  | .ok _ => false)
#guard lpRefusal sigL5 l5Body = some ("call", notKnownError)
-- The same two conversions appended to a slice held in a field: lowering
-- does not know a field's element type, so the append is refused (it was
-- cleared while a parameter of a written predeclared type was). The
-- probe's `l7(&x)` is `false`; carried as bare pointers the elements would
-- compare equal.
#guard lpRefusal sigL5 (fromExternal go "s := new(S2);\ns.es = append(s.es, (*E)(p), (*F)(p));\nreturn true")
  = some ("assign", "append to a slice whose element type lowering does not know")
-- The spread form onto such a slice is refused too: the source cannot be
-- checked against an element type lowering does not have. With the
-- element type known (`s []error`), a `[]error` source is accepted.
#guard lpRefusal sigL5 (fromExternal go "s := new(S2);\nt := new(S2);\ns.es = append(s.es, t.es...);\nreturn true")
  = some ("assign", "append(s, xs...) to a slice whose element type lowering does not know")
#guard (lp sigAp (fromExternal go "t := new(S2);\ns = append(s, t.es...);\nreturn true")).isOk
-- An append to a slice whose element type lowering knows is still checked
-- element by element (`s = append(s, x)` above).

-- Values of `E` and `F` ranged over, from array literals or from `[]E` and
-- `[]F` parameters, passed to `cmp`: refused with the full table by
-- `errOk`, and without `cmp`'s signature by the callee. (Accepted,
-- `cmp(e, f)` would compare the integers and give `true`; go1.24.7 gives
-- `false`.)
#guard lpRefusal sigL (fromExternal go "r := false;\nfor _, e := range [1]E{E(n)} {\n    for _, f := range [1]F{F(n)} {\n        r = cmp(e, f)\n    }\n};\nreturn r") = some ("call", notKnownError)
#guard (match lpPart sigL (fromExternal go "r := false;\nfor _, e := range [1]E{E(n)} {\n    for _, f := range [1]F{F(n)} {\n        r = cmp(e, f)\n    }\n};\nreturn r") with
  | .error r => (r.construct, r.detail) == ("call", unknownCall "cmp")
  | .ok _ => false)
#guard (match lpPart sigL2 (fromExternal go "for _, e := range xs {\n    for _, f := range ys {\n        return cmp(e, f)\n    }\n};\nreturn false") with
  | .error r => (r.construct, r.detail) == ("call", unknownCall "cmp")
  | .ok _ => false)
-- A slice of a parameter of a declared slice type (`ES`, which may have an
-- `Error` method).
#guard (match lpPart sigL3 (fromExternal go "return cmp(es[:], es[:])") with
  | .error r => (r.construct, r.detail) == ("call", unknownCall "cmp")
  | .ok _ => false)
-- A local of a predeclared type, and a parameter of one: both calls are
-- refused by their callee. (The second was accepted while a parameter of a
-- written predeclared type was cleared.)
#guard (match lpPart sigL4 (fromExternal go "k := n;\nj := g(k);\nreturn j == 0") with
  | .error r => (r.construct, r.detail) == ("call", unknownCall "g")
  | .ok _ => false)
#guard (match lpPart sigL4 (fromExternal go "j := u(n);\nk := len(b[1:]);\nreturn j == k") with
  | .error r => (r.construct, r.detail) == ("call", unknownCall "u")
  | .ok _ => false)
#guard (lp sigL4 (fromExternal go "j := u(n);\nk := len(b[1:]);\nreturn j == k")).isOk

/-! ### A type declared under a predeclared name

Go lets a package declare `type int8 int`, and then reads `int8` as that
declaration throughout the package; lowering reads a basic type name as the
predeclared type without consulting the table, so such a declaration is
refused by name when the type table is built, for every type name of Go's
universe block. (Accepted, `func w(a int8) int8 { return a + 100 }` would
give `w(100)` as the 8-bit `-56`; tools/goprobe-predeclared prints
`w(100) 200`.) -/

/-- The refusal of a type declared under the predeclared name `n`. -/
def redeclared (c n : String) : Option (String × String) :=
  some (c, s!"type {n}, which redeclares a predeclared type name (lowering reads the name as the predeclared type)")

/-- `typeTable` on declarations, as construct and detail. -/
def declRefusal (ds : List STypeDecl) : Option (String × String) :=
  match typeTable ds with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

/-- `declRefusal` on one declaration. -/
def declRefusal1 (d : STypeDecl) : Option (String × String) := declRefusal [d]

#guard declRefusal1 (fromExternal go_typedecl "type int8 int") = redeclared "defn" "int8"
#guard declRefusal (fromExternal go_typedecl "type T struct { x int }; type int8 int") = redeclared "defn" "int8"
#guard declRefusal1 (fromExternal go_typedecl "type bool int") = redeclared "defn" "bool"
#guard declRefusal1 (fromExternal go_typedecl "type byte int") = redeclared "defn" "byte"
#guard declRefusal1 (fromExternal go_typedecl "type rune int") = redeclared "defn" "rune"
#guard declRefusal1 (fromExternal go_typedecl "type string int") = redeclared "defn" "string"
#guard declRefusal1 (fromExternal go_typedecl "type error int") = redeclared "defn" "error"
#guard declRefusal1 (fromExternal go_typedecl "type int int") = redeclared "defn" "int"
#guard declRefusal1 (fromExternal go_typedecl "type int16 int") = redeclared "defn" "int16"
#guard declRefusal1 (fromExternal go_typedecl "type int32 int") = redeclared "defn" "int32"
#guard declRefusal1 (fromExternal go_typedecl "type int64 int") = redeclared "defn" "int64"
#guard declRefusal1 (fromExternal go_typedecl "type uint int") = redeclared "defn" "uint"
#guard declRefusal1 (fromExternal go_typedecl "type uint8 int") = redeclared "defn" "uint8"
#guard declRefusal1 (fromExternal go_typedecl "type uint16 int") = redeclared "defn" "uint16"
#guard declRefusal1 (fromExternal go_typedecl "type uint32 int") = redeclared "defn" "uint32"
#guard declRefusal1 (fromExternal go_typedecl "type uint64 int") = redeclared "defn" "uint64"
#guard declRefusal1 (fromExternal go_typedecl "type uintptr int") = redeclared "defn" "uintptr"
#guard declRefusal1 (fromExternal go_typedecl "type float32 int") = redeclared "defn" "float32"
#guard declRefusal1 (fromExternal go_typedecl "type float64 int") = redeclared "defn" "float64"
#guard declRefusal1 (fromExternal go_typedecl "type complex64 int") = redeclared "defn" "complex64"
#guard declRefusal1 (fromExternal go_typedecl "type complex128 int") = redeclared "defn" "complex128"
#guard declRefusal1 (fromExternal go_typedecl "type any int") = redeclared "defn" "any"
#guard declRefusal1 (fromExternal go_typedecl "type comparable int") = redeclared "defn" "comparable"
-- An alias under a predeclared name is refused the same way.
#guard declRefusal1 (fromExternal go_typedecl "type byte = uint8") = redeclared "alias" "byte"
-- A declared type over a predeclared one, and a name that merely contains
-- one, are fine.
#guard declRefusal (fromExternal go_typedecl "type E int; type B int8; type uint8x [4]uint8") = none

/-! ### A function, constant or variable declared under a predeclared name

Go lets a package declare `func min(a, b int) int`, `func uint8(x int) int`,
`const len = 7` or `var make = 9`, and then reads the name as the
declaration throughout the package; lowering reads a call of `min` as the
builtin and `uint8(n)` as the conversion, and `len` and `make` as the
builtins, without consulting the package. So every package-level
declaration named like a predeclared identifier (the type names, `true`,
`false`, `iota`, `nil`, and the builtin functions) is refused by name
where the tables are built: `sigTable`, `pkgOf` and `extTable` for a
function, `pkgOf` for a constant or a variable, `typeTable` for a type.
(Accepted, `m(5, 3)` below would run as `min2 5 3 = 3`; tools/goprobe-
predeclared prints `m(5, 3) 2`, `k(300) 301` and `lm() 16`.) A method may
carry such a name: it shadows nothing. -/

/-- The refusal of a declaration of kind `k` under the predeclared name `n`. -/
def redeclaredIdent (c k n : String) : Option (String × String) :=
  some (c, s!"{k} {n}, which redeclares a predeclared identifier (lowering reads the name as the predeclared one)")

/-- `sigTable ttN sigs`, as construct and detail. -/
def sigRefusal (sigs : List SSig) : Option (String × String) :=
  match sigTable ttN sigs with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

/-- `pkgOf ttN sigs ds`, as construct and detail. -/
def pkgRefusal (sigs : List SSig) (ds : List SStmt) : Option (String × String) :=
  match pkgOf ttN sigs ds with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

/-- `extTable ttN sigs`, as construct and detail. -/
def extRefusal (sigs : List SSig) : Option (String × String) :=
  match extTable ttN sigs with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

def sigMin : SSig := fromExternal go_sig "func min(a int, b int) int"
def sigM : SSig := fromExternal go_sig "func m(a int, b int) int"
def sigUint8 : SSig := fromExternal go_sig "func uint8(x int) int"
def sigLenM : SSig := fromExternal go_sig "func (t T) len() int"

-- `func min` and `func uint8`, in each table of a package's functions.
#guard sigRefusal [sigMin, sigM] = redeclaredIdent "func" "func" "min"
#guard pkgRefusal [sigMin, sigM] [] = redeclaredIdent "func" "func" "min"
#guard extRefusal [sigMin, sigM] = redeclaredIdent "func" "func" "min"
#guard sigRefusal [sigM, sigUint8] = redeclaredIdent "func" "func" "uint8"
#guard pkgRefusal [sigM, sigUint8] [] = redeclaredIdent "func" "func" "uint8"
#guard extRefusal [sigUint8] = redeclaredIdent "func" "func" "uint8"
-- Each other kind of predeclared identifier as a function name.
#guard sigRefusal [fromExternal go_sig "func true() int"] = redeclaredIdent "func" "func" "true"
#guard sigRefusal [fromExternal go_sig "func nil() int"] = redeclaredIdent "func" "func" "nil"
#guard sigRefusal [fromExternal go_sig "func iota() int"] = redeclaredIdent "func" "func" "iota"
#guard sigRefusal [fromExternal go_sig "func error() int"] = redeclaredIdent "func" "func" "error"
#guard sigRefusal [fromExternal go_sig "func recover() int"] = redeclaredIdent "func" "func" "recover"
-- Without the offending signature, `m` is fine; a method named `len` is
-- fine too.
#guard sigRefusal [sigM, sigLenM] = none
#guard pkgRefusal [sigM, sigLenM] [] = none
-- A package constant, untyped and typed, and a package variable.
#guard pkgRefusal [] [.constDecl "len" (.lit 7)] = redeclaredIdent "constDecl" "const" "len"
#guard pkgRefusal [] [.constDecl "iota" (.lit 7)] = redeclaredIdent "constDecl" "const" "iota"
#guard pkgRefusal [] [.typedConst "max" (.basic "int") (.lit 7)] = redeclaredIdent "constDecl" "const" "max"
#guard pkgRefusal [] [.varInit "make" (.lit 9)] = redeclaredIdent "varInit" "var" "make"
#guard pkgRefusal [] [.varInit "nil" (.lit 9)] = redeclaredIdent "varInit" "var" "nil"
#guard pkgRefusal [] [.define ["copy"] [.lit 9]] = redeclaredIdent "varInit" "var" "copy"
-- The same declarations under other names are judged as before (a plain
-- constant is accepted; an integer package variable is refused as such).
#guard pkgRefusal [] [.constDecl "seven" (.lit 7)] = none
#guard pkgRefusal [] [.varInit "nine" (.lit 9)]
  = some ("varInit", "the package variable nine (want `var nine = &T{…}` for a struct type T)")
-- A type declared under a predeclared identifier that is not a type name.
#guard declRefusal1 (fromExternal go_typedecl "type len int") = redeclaredIdent "defn" "type" "len"
#guard declRefusal1 (fromExternal go_typedecl "type cap = int") = redeclaredIdent "alias" "type" "cap"
#guard declRefusal1 (fromExternal go_typedecl "type nil int") = redeclaredIdent "defn" "type" "nil"

/-! ### `p == nil` for a pointer, and `nil` against an integer -/

-- `p == nil` and `nil != p`, `p` a `*T`: a comparison against the nil
-- pointer.
#guard (lpBody sigIsNil isNilBody).map List.getLast? == some (some (.ret (.bin .eq (.var "p") .nilPtr)))
#guard (lpBody sigNotNil notNilBody).map List.getLast? == some (some (.ret (.bin .ne .nilPtr (.var "p"))))
-- `nil` against an `int` (not Go) is refused when lowering, not left to
-- the evaluator.
#guard lpRefusal sigIsNil (fromExternal go "return n == nil")
  = some ("binop", "== between nil and a value of an integer type or bool (Go refuses it)")
#guard lpRefusal sigIsNil (fromExternal go "return nil != n+1")
  = some ("binop", "!= between nil and a value of an integer type or bool (Go refuses it)")

/-! ### `nerr`, linked and run -/

/-- A translation's function, or the empty function when it refuses (each
    is checked above to translate). -/
def fnOf : Except Refusal GoFunc → GoFunc
  | .ok f => f
  | .error _ => { params := [], body := [] }

/-- The program: `nerr`'s `f` and `g`. -/
def pkgsN : List GoPackage :=
  [{ name := "nerr", funcs := [("f", fnOf (lp sigF fBody)), ("g", fnOf (lp sigG gBody)),
      ("isNil", fnOf (lp sigIsNil isNilBody)), ("notNil", fnOf (lp sigNotNil notNilBody))] }]

/-- Run a function of `nerr` from an empty state. -/
def runF (f : String) (args : List GoValue := []) : Except GoPanic (Option GoValue × State) :=
  runPkgs pkgsN 40 f args { env := [], store := { arrays := fun _ => #[] } }

/-- The value a run returned, if it returned. -/
def resOf : Except GoPanic (Option GoValue × State) → Option GoValue
  | .ok (v, _) => v
  | .error _ => none

/-- How a run stopped, if it stopped. -/
def panOf : Except GoPanic (Option GoValue × State) → Option GoPanic
  | .ok _ => none
  | .error p => some p

-- probe: `f(5): p == nil true; err == nil false; err.(E) ok true;
-- err.(E) == E(5) true; value 5`.
#guard resOf (runF "nerr.f" [.i64 5]) == some (.strct [("%r0", .nilPtr), ("%r1", .errVal "E" (.i64 5))])
-- probe: `f(0)` and `f(16)`: nil, and `E(0)`, `E(16)`.
#guard resOf (runF "nerr.f" [.i64 0]) == some (.strct [("%r0", .nilPtr), ("%r1", .errVal "E" (.i64 0))])
#guard resOf (runF "nerr.f" [.i64 16]) == some (.strct [("%r0", .nilPtr), ("%r1", .errVal "E" (.i64 16))])
-- probe: `f(1): p == nil false; err == nil true`: a heap pointer (a fresh
-- cell) and the nil error.
#guard resOf (runF "nerr.f" [.i64 1]) == some (.strct [("%r0", .hptr 0 []), ("%r1", .err none)])
-- probe: `deref panics true` for 5, 0 and 16: `g` reads `p.x` through the
-- nil pointer, and the run stops.
#guard panOf (runF "nerr.g" [.i64 5]) == some .typeError
#guard panOf (runF "nerr.g" [.i64 0]) == some .typeError
#guard panOf (runF "nerr.g" [.i64 16]) == some .typeError
-- probe: `deref panics false` for 1: `err != nil` is false and `g` returns 0.
#guard resOf (runF "nerr.g" [.i64 1]) == some (.i64 0)
-- probe: `isNil(5) true; notNil(5) false`, `isNil(1) false; notNil(1) true`.
#guard resOf (runF "nerr.isNil" [.i64 5]) == some (.bool true)
#guard resOf (runF "nerr.notNil" [.i64 5]) == some (.bool false)
#guard resOf (runF "nerr.isNil" [.i64 1]) == some (.bool false)
#guard resOf (runF "nerr.notNil" [.i64 1]) == some (.bool true)

end NilErr

/-! ### `||` on two bools, lowered and run

`func f(a, b int) bool { return a < 12 || a > 16 }`, the shape of newGCM's
tag-size check, lowered by `lowerProgFn` and run. `tools/goprobe-control`'s
orRange printed, on go1.24.7 darwin/arm64, `orRange 11 true`, `orRange 12
false`, `orRange 16 false` and `orRange 17 true`. -/

namespace OrRange

def sigOr : SSig := fromExternal go_sig "func f(a, b int) bool"
def orBody : List SStmt := fromExternal go "return a < 12 || a > 16"

/-- The translation. -/
def orFn : Except Refusal GoFunc := Go.lowerProgFn ({} : Pkg) [] [] sigOr orBody

/-- Run `f(a, 0)` from an empty state: the value it returns. -/
def runOr (a : Int64) : Option GoValue :=
  match orFn with
  | .error _ => none
  | .ok f =>
      match runProg [("f", f)] 4 "f" [.i64 a, .i64 0] { env := [], store := { arrays := fun _ => #[] } } with
      | .ok (v, _) => v
      | .error _ => none

-- `||` lowers to `.or` on the two comparisons.
#guard (match orFn with
  | .ok f => f.body == [.ret (.bin .or (.bin .lt (.var "a") (.lit 12)) (.bin .gt (.var "a") (.lit 16)))]
  | .error _ => false)
-- probe: `orRange 11 true`, `orRange 12 false`, `orRange 16 false`,
-- `orRange 17 true`.
#guard runOr 11 == some (.bool true)
#guard runOr 12 == some (.bool false)
#guard runOr 16 == some (.bool false)
#guard runOr 17 == some (.bool true)

end OrRange

/-! ## A package table of uint16, an error variable, guarded returns, a call in a target's index, element types and make

`gcmmini` is the third miniature of tools/goprobe-lowering/main.go, under
the same names, and every expected value of a run is that program's output
on go1.24.7 darwin/arm64, quoted beside it:

    gcmmini wide 0 2026619832316723200 16212958658533785600
    gcmmini chk bad <nil> true
    gcmmini pair -1 true range
    gcmmini pair 3 false <nil>
    gcmmini pair 10 true range
    gcmmini order 12 12
    gcmmini orderOp 34 4
    gcmmini elems 102 102
    gcmmini mk 60
    gcmmini upd 8863650332417591051 1374181813275465619

Each function has the shape of a line of crypto/internal/fips140/aes/gcm:
`wide` reads the `[]uint16` package table `tab` and widens it, as ghashMul
reads ghashReductionTable; `chk` returns the error variable `errBad` under a
guard, as openGeneric returns errOpen; `pair` returns `errors.New(…)` under a
`||` guard, as newGCM does; `order` writes `a[f(c, 1)] = g(&a[f(c, 2)])`, as
ghash fills its product table, `f` recording each call in `c.calls`, so the
order of the calls is visible (Go evaluates the target's index first: 12);
`orderOp` the same for `op=`; `elemSum` and `elemSumS` read `t := a[i]` and
then `t.lo`, as ghashMul reads `t := productTable[word&0xf]`; `mk` is
`make([]byte, 16)`, as gcmAuthGeneric's `lenBlock`. -/

namespace Gcm

/-- `gcmmini`'s types. -/
def declsG : List STypeDecl :=
  fromExternal go_typedecl "type T struct { n int }; type C struct { calls int }; type E struct { lo uint64; hi uint64 }"
#guard (typeTable declsG).isOk
def ttG : TypeTable := typeTabled declsG (by decide)

def sigWide : SSig := fromExternal go_sig "func wide(i int) uint64"
def sigChk : SSig := fromExternal go_sig "func chk(n int) error"
def sigPair : SSig := fromExternal go_sig "func pair(n int) (*T, error)"
def sigF : SSig := fromExternal go_sig "func f(c *C, i int) int"
def sigG : SSig := fromExternal go_sig "func g(p *uint64) uint64"
def sigOrder : SSig := fromExternal go_sig "func order() (int, uint64)"
def sigOrderOp : SSig := fromExternal go_sig "func orderOp() (int, uint64)"
def sigElemSum : SSig := fromExternal go_sig "func elemSum(a *[4]E) uint64"
def sigElemSumS : SSig := fromExternal go_sig "func elemSumS(a []E) uint64"
def sigElems : SSig := fromExternal go_sig "func elems() (uint64, uint64)"
def sigMk : SSig := fromExternal go_sig "func mk() int"
def sigElemSumA : SSig := fromExternal go_sig "func elemSumA(a [4]E) uint64"
def sigRo : SSig := fromExternal go_sig "func ro(b []byte) uint64"
def sigUpd : SSig := fromExternal go_sig "func upd(y *E, b []byte)"
def sigUpdRun : SSig := fromExternal go_sig "func updRun() (uint64, uint64)"
def sigWr : SSig := fromExternal go_sig "func wr(y *E) uint64"
def sigBad : SSig := fromExternal go_sig "func bad(y *E)"

/-- `gcmmini`'s signatures (`elemSumA` for a tree only; `updRun` is the
    driver of `upd`, and `wr` and `bad` are not in the Go program). -/
def sigsG : List SSig :=
  [sigWide, sigChk, sigPair, sigF, sigG, sigOrder, sigOrderOp, sigElemSum, sigElemSumS, sigElems,
   sigMk, sigElemSumA, sigRo, sigUpd, sigUpdRun, sigWr, sigBad]
#guard (sigTable ttG sigsG).isOk
def stG : SigTable := sigTabled ttG sigsG (by decide)

/-- The package variables, as the grammar reads `var tab = []uint16{…}`
    and `var errBad = errors.New("bad")` written with `:=`. -/
def varsG : List SStmt :=
  fromExternal go "tab := []uint16{0x0000, 0x1c20, 0xe100};\nerrBad := errors.New(\"bad\")"
#guard varsG ==
  [ .define ["tab"] [.composite (some (.slice (.basic "uint16")))
      [(none, .lit 0), (none, .lit 0x1c20), (none, .lit 0xe100)]]
  , .define ["errBad"] [.call (.sel (.ident "errors") "New") [.str "bad"]] ]
#guard (pkgOf ttG sigsG varsG).isOk
/-- `gcmmini`, its fields followed by name (`withTypes`). -/
def pkG : Pkg := ((pkgOfd ttG sigsG varsG (by decide)).withTypes declsG).withName "gcmmini"

-- `tab` is a package table of three `uint16`s, its cell the array of the
-- three typed constants; `errBad` a package variable of type `error`, its
-- cell `errors.New("bad")`.
#guard pkG.tables == [("tab", 3, .uint16)]
#guard pkG.globals == [("errBad", .named none "error")]
#guard pkG.inits ==
  [ ("tab", .sliceLit .uint16 [.conv .uint16 (.lit 0), .conv .uint16 (.lit 0x1c20),
      .conv .uint16 (.lit 0xe100)])
  , ("errBad", .errNew "bad") ]

/-- `lowerProgFn` in `gcmmini`. -/
def lp (sig : SSig) (body : List SStmt) : Except Refusal GoFunc :=
  Go.lowerProgFn pkG ttG stG sig body

/-- `lp sig body` refuses with exactly this construct and detail. -/
def lpRefusal (sig : SSig) (body : List SStmt) : Option (String × String) :=
  match lp sig body with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

/-- `lp sig body` translates to exactly this body. -/
def lpBody (sig : SSig) (body : List SStmt) : Option (List GoStmt) :=
  match lp sig body with
  | .ok f => some f.body
  | .error _ => none

def wideBody : List SStmt := fromExternal go "return uint64(tab[i]) << 48"
def chkBody : List SStmt := fromExternal go "if n != 1 {
    return errBad
};
return nil"
def pairBody : List SStmt := fromExternal go "if n < 0 || n > 9 {
    return nil, errors.New(\"range\")
};
return &T{}, nil"
def fBody : List SStmt := fromExternal go "c.calls = c.calls*10 + i;
return i"
def gBody : List SStmt := fromExternal go "return *p + 5"
def orderBody : List SStmt := fromExternal go "c := new(C);
var a [4]uint64;
a[2] = 7;
a[f(c, 1)] = g(&a[f(c, 2)]);
return c.calls, a[1]"
def orderOpBody : List SStmt := fromExternal go "c := new(C);
var a [4]uint64;
a[f(c, 3)] += uint64(f(c, 4));
return c.calls, a[3]"
def elemSumBody : List SStmt := fromExternal go "var s uint64;
for i := 0; i < 4; i++ {
    t := a[i];
    s += t.lo ^ t.hi
};
return s"
def elemsBody : List SStmt := fromExternal go "var a [4]E;
for i := 0; i < 4; i++ {
    a[i] = E{uint64(i), uint64(i * 16)}
};
return elemSum(&a), elemSumS(a[:])"
def mkBody : List SStmt := fromExternal go "b := make([]byte, 16);
for i := 0; i < 16; i++ {
    b[i] = byte(i * 3)
};
return int(b[5]) + int(b[15])"

/-- Each function of `gcmmini`: its key, signature and body. -/
def fnsG : List (String × SSig × List SStmt) :=
  [("wide", sigWide, wideBody), ("chk", sigChk, chkBody), ("pair", sigPair, pairBody),
   ("f", sigF, fBody), ("g", sigG, gBody), ("order", sigOrder, orderBody),
   ("orderOp", sigOrderOp, orderOpBody), ("elemSum", sigElemSum, elemSumBody),
   ("elemSumS", sigElemSumS, elemSumBody), ("elems", sigElems, elemsBody), ("mk", sigMk, mkBody)]

-- Every function translates.
#guard fnsG.all fun (_, s, b) => (lp s b).isOk

/-! ### The trees -/

/-- `C`, resolved. -/
def cT : GoType := .strct [("calls", .int)]
/-- `E`, resolved. -/
def eT : GoType := .strct [("lo", .uint64), ("hi", .uint64)]
/-- `a[e]` for the local array `a`, on the heap. -/
def aH (e : GoExpr) : GoPlace := .idx (.deref (.var "a")) e
/-- `c.calls`, through the pointer `c`. -/
def calls : GoExpr := .load (.fld (.deref (.var "c")) "calls")

-- `wide`: the table's cell into a temporary, the element read through it,
-- then widened and shifted.
#guard lpBody sigWide wideBody ==
  some [ .define "%t0" (.global "gcmmini.tab")
       , .define "%t1" (.load (.idx (.deref (.var "%t0")) (.var "i")))
       , .ret (.bin .shl (.conv .uint64 (.var "%t1")) (.lit 48)) ]
-- `chk`: the guarded return of the error variable is a block holding the
-- read, so the cell is read only when the guard holds; the error is read
-- out of the cell (`global` is its address).
#guard lpBody sigChk chkBody ==
  some [ .ifElse (.bin .ne (.var "n") (.lit 1))
           [ .define "%t0" (.global "gcmmini.errBad")
           , .define "%t1" (.load (.deref (.var "%t0")))
           , .ret (.var "%t1") ]
           []
       , .ret .errNil ]
-- `pair`: `errors.New("range")` needs no lift, so the guard is still
-- `ifReturn`, its condition `||`.
#guard lpBody sigPair pairBody ==
  some [ .ifReturn (.bin .or (.bin .lt (.var "n") (.lit 0)) (.bin .gt (.var "n") (.lit 9)))
           (.strctLit [("%r0", .nilPtr), ("%r1", .errNew "range")])
       , .define "%t0" (.newObj (.strct [("n", .int)]))
       , .ret (.strctLit [("%r0", .var "%t0"), ("%r1", .errNil)]) ]
-- `order`: the target's index call `%t0` first, then the value's calls,
-- then the store; `a` is on the heap (its element's address is passed).
#guard lpBody sigOrder orderBody ==
  some [ .define "c" (.newObj cT)
       , .varDeclHeap "a" (.array 4 .uint64)
       , .store (aH (.lit 2)) (.conv .uint64 (.lit 7))
       , .callTo (some (.var "%t0")) "gcmmini.f" [.var "c", .conv .int (.lit 1)]
       , .callTo (some (.var "%t1")) "gcmmini.f" [.var "c", .conv .int (.lit 2)]
       , .callTo (some (.var "%t2")) "gcmmini.g" [.addr (aH (.var "%t1"))]
       , .store (aH (.var "%t0")) (.var "%t2")
       , .ret (.strctLit [("%r0", calls), ("%r1", .load (aH (.lit 1)))]) ]
-- `orderOp`: the same for `op=`; `a` stays in the frame.
#guard lpBody sigOrderOp orderOpBody ==
  some [ .define "c" (.newObj cT)
       , .varDecl "a" (.array 4 .uint64)
       , .callTo (some (.var "%t0")) "gcmmini.f" [.var "c", .conv .int (.lit 3)]
       , .callTo (some (.var "%t1")) "gcmmini.f" [.var "c", .conv .int (.lit 4)]
       , .store (.idx (.var "a") (.var "%t0"))
           (.bin .add (.load (.idx (.var "a") (.var "%t0"))) (.conv .uint64 (.var "%t1")))
       , .ret (.strctLit [("%r0", calls), ("%r1", .load (.idx (.var "a") (.lit 3)))]) ]
/-- `elemSum`'s tree, with the element read `t := a[i]` given. -/
def elemSumOf (read : GoExpr) : List GoStmt :=
  [ .varDecl "s" .uint64
  , .forCount "i" (.conv .int (.lit 4))
      [ .define "t" read
      , .compound .add "s"
          (.bin .xor (.load (.fld (.var "t") "lo")) (.load (.fld (.var "t") "hi"))) ]
  , .ret (.var "s") ]
-- `t := a[i]` gives `t` the type `E` through a pointer to an array, a
-- slice and an array, so `t.lo` and `t.hi` are its fields.
#guard lpBody sigElemSum elemSumBody ==
  some (elemSumOf (.load (.idx (.deref (.var "a")) (.var "i"))))
#guard lpBody sigElemSumS elemSumBody == some (elemSumOf (.index (.var "a") (.var "i")))
#guard lpBody sigElemSumA elemSumBody == some (elemSumOf (.load (.idx (.var "a") (.var "i"))))
-- `elems`: `a` on the heap, passed as `&*a` and sliced.
#guard lpBody sigElems elemsBody ==
  some [ .varDeclHeap "a" (.array 4 eT)
       , .forCount "i" (.conv .int (.lit 4))
           [ .store (aH (.var "i"))
               (.strctLit [("lo", .conv .uint64 (.var "i")),
                           ("hi", .conv .uint64 (.bin .mul (.var "i") (.lit 16)))]) ]
       , .callTo (some (.var "%t0")) "gcmmini.elemSum" [.addr (.deref (.var "a"))]
       , .callTo (some (.var "%t1")) "gcmmini.elemSumS"
           [.slice (.addr (.deref (.var "a"))) (.lit 0) (.lit 4)]
       , .ret (.strctLit [("%r0", .var "%t0"), ("%r1", .var "%t1")]) ]
-- `mk`: `make([]byte, 16)` is `makeSlice`.
#guard lpBody sigMk mkBody ==
  some [ .define "b" (.makeSlice .byte 16)
       , .forCount "i" (.conv .int (.lit 16))
           [ .store (.sliceIdx (.var "b") (.var "i"))
               (.conv .byte (.bin .mul (.var "i") (.lit 3))) ]
       , .ret (.bin .add (.conv .int (.index (.var "b") (.lit 5)))
           (.conv .int (.index (.var "b") (.lit 15)))) ]
-- An error variable defined from, and read by name.
#guard lpBody sigChk (fromExternal go "x := errBad;\nreturn x") ==
  some [ .define "%t0" (.global "gcmmini.errBad")
       , .define "%t1" (.load (.deref (.var "%t0")))
       , .define "x" (.var "%t1")
       , .ret (.var "x") ]

/-! ### `gcmmini`, linked and run -/

/-- A translation's function, or the empty function when it refuses (each
    is checked above to translate). -/
def fnOf : Except Refusal GoFunc → GoFunc
  | .ok f => f
  | .error _ => { params := [], body := [] }

/-- The program: `gcmmini`, with its two package variables. -/
def pkgsG : List GoPackage :=
  [{ name := "gcmmini", funcs := fnsG.map (fun (n, s, b) => (n, fnOf (lp s b))),
     globals := pkG.inits }]

/-- Run a function of `gcmmini` from an empty state. -/
def runF (f : String) (args : List GoValue := []) : Except GoPanic (Option GoValue × State) :=
  runPkgs pkgsG 40 f args { env := [], store := { arrays := fun _ => #[] } }

/-- The value a run returned, if it returned. -/
def resOf : Except GoPanic (Option GoValue × State) → Option GoValue
  | .ok (v, _) => v
  | .error _ => none

-- probe: `gcmmini wide 0 2026619832316723200 16212958658533785600`: each
-- `uint16` of the table, zero-extended and shifted into the top 16 bits.
#guard resOf (runF "gcmmini.wide" [.i64 0]) == some (.u64 0)
#guard resOf (runF "gcmmini.wide" [.i64 1]) == some (.u64 2026619832316723200)
#guard resOf (runF "gcmmini.wide" [.i64 2]) == some (.u64 16212958658533785600)
-- An index past the table, or a negative one, stops the run (`typeError`,
-- the evaluator's stop) where Go panics.
#guard (match runF "gcmmini.wide" [.i64 3] with
  | .error .typeError => true
  | _ => false)
#guard (match runF "gcmmini.wide" [.i64 (-1)] with
  | .error .typeError => true
  | _ => false)
-- probe: `gcmmini chk bad <nil> true`: the guard that holds returns the
-- package variable's error, the one that does not falls through to `nil`.
#guard resOf (runF "gcmmini.chk" [.i64 0]) == some (.err (some "bad"))
#guard resOf (runF "gcmmini.chk" [.i64 1]) == some (.err none)
#guard resOf (runF "gcmmini.chk" [.i64 2]) == some (.err (some "bad"))
-- probe: `gcmmini pair -1 true range`, `pair 3 false <nil>`, `pair 10 true
-- range`: `||` holds on either side, and the guarded return gives a nil
-- `*T` with `errors.New("range")`.
#guard resOf (runF "gcmmini.pair" [.i64 (-1)])
  == some (.strct [("%r0", .nilPtr), ("%r1", .err (some "range"))])
#guard resOf (runF "gcmmini.pair" [.i64 3])
  == some (.strct [("%r0", .hptr 2 []), ("%r1", .err none)])
#guard resOf (runF "gcmmini.pair" [.i64 10])
  == some (.strct [("%r0", .nilPtr), ("%r1", .err (some "range"))])
-- probe: `gcmmini order 12 12`: `f(c, 1)` (the target's index) ran before
-- `f(c, 2)` (inside the value), and `a[1]` holds `a[2] + 5`.
#guard resOf (runF "gcmmini.order") == some (.strct [("%r0", .i64 12), ("%r1", .u64 12)])
-- probe: `gcmmini orderOp 34 4`: the same for `a[f(c, 3)] += uint64(f(c, 4))`.
#guard resOf (runF "gcmmini.orderOp") == some (.strct [("%r0", .i64 34), ("%r1", .u64 4)])
-- probe: `gcmmini elems 102 102`: `t.lo ^ t.hi` through a pointer to an
-- array of `E` and through a slice of them.
#guard resOf (runF "gcmmini.elems") == some (.strct [("%r0", .u64 102), ("%r1", .u64 102)])
-- probe: `gcmmini mk 60`.
#guard resOf (runF "gcmmini.mk") == some (.i64 60)

/-! ### A field read next to a call of a read-only function

`upd` writes `y.lo ^= ro(b)`, as ghashUpdate writes `y.low ^=
byteorder.BEUint64(blocks)`: the field `y.lo` is read through a pointer next
to the call `ro(b)`, and Go leaves the order of the read and the call
unspecified. `ro` writes nothing (its lowered body is `Analysis.readOnly`),
so both orders give one result: with `ro` listed in `Pkg.readOnly` the
statement is lowered, and without it the order check refuses it with its
old text. `bad` writes `y.lo ^= wr(y)`, whose callee writes `y.lo`; Go's
result for it is unspecified, so it is not in the Go program. It is refused
either way: with `wr` listed, because lowering finds `wr`'s body not
read-only (construct `readOnly`), and unlisted by the order check.
`updRun` is the Lean text of the lines of the Go program's `main` that
build `y` and `b` and call `upd`; go1.24.7 darwin/arm64 prints:

    gcmmini upd 8863650332417591051 1374181813275465619 -/

def roBody : List SStmt := fromExternal go "_ = b[7];
return uint64(b[0]) | uint64(b[7])<<56"
def updBody : List SStmt := fromExternal go "y.lo ^= ro(b);
y.hi ^= ro(b[8:])"
def updRunBody : List SStmt := fromExternal go "y := &E{0x0102030405060708, 0x1112131415161718};
b := make([]byte, 16);
for i := 0; i < 16; i++ {
    b[i] = byte(i*17 + 3)
};
upd(y, b);
return y.lo, y.hi"
def wrBody : List SStmt := fromExternal go "y.lo = 7;
return 1"
def badBody : List SStmt := fromExternal go "y.lo ^= wr(y)"

#guard (lp sigRo roBody).isOk
#guard (lp sigWr wrBody).isOk
#guard (lp sigUpdRun updRunBody).isOk
/-- `ro`, lowered. -/
def roFn : GoFunc := fnOf (lp sigRo roBody)
/-- `wr`, lowered. -/
def wrFn : GoFunc := fnOf (lp sigWr wrBody)

/-- `gcmmini` with `ro` listed as read-only, by the name its callers use. -/
def pkR : Pkg := pkG.withReadOnly [("gcmmini.ro", roFn)]
/-- `gcmmini` with `wr` listed as read-only. -/
def pkW : Pkg := pkG.withReadOnly [("gcmmini.wr", wrFn)]

/-- `lowerProgFn` in the package `pk`, as construct and detail when it refuses. -/
def lpInRefusal (pk : Pkg) (sig : SSig) (body : List SStmt) : Option (String × String) :=
  match Go.lowerProgFn pk ttG stG sig body with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

/-- `lowerProgFn` in the package `pk`, its body when it translates. -/
def lpInBody (pk : Pkg) (sig : SSig) (body : List SStmt) : Option (List GoStmt) :=
  match Go.lowerProgFn pk ttG stG sig body with
  | .ok f => some f.body
  | .error _ => none

-- The analysis: `ro`'s body reads only; so does byteorder's `BEUint32`;
-- `BEPutUint64` stores through its slice, and `wr` through its pointer.
#guard Analysis.readOnly roFn
#guard Analysis.readOnly Go.Phase1.Byteorder.byteorderBEUint32Fn
#guard !Analysis.readOnly Go.Phase1.Byteorder.byteorderBEPutUint64Fn
#guard !Analysis.readOnly wrFn
-- `readOnly` is empty in every package that does not set it.
#guard pkG.readOnly.isEmpty
#guard pkR.readOnly.map Prod.fst == ["gcmmini.ro"]

-- `upd` with `ro` listed: each call into a temporary, then the field read
-- and written through the pointer.
#guard lpInBody pkR sigUpd updBody ==
  some [ .callTo (some (.var "%t0")) "gcmmini.ro" [.var "b"]
       , .store (.fld (.deref (.var "y")) "lo")
           (.bin .xor (.load (.fld (.deref (.var "y")) "lo")) (.var "%t0"))
       , .callTo (some (.var "%t1")) "gcmmini.ro" [.slice (.var "b") (.lit 8) (.len (.var "b"))]
       , .store (.fld (.deref (.var "y")) "hi")
           (.bin .xor (.load (.fld (.deref (.var "y")) "hi")) (.var "%t1")) ]
-- `upd` with nothing listed: refused, the order check's text unchanged.
#guard lpRefusal sigUpd updBody
  == some ("func", "an operand read next to a call in the same statement, which a call could change (Go leaves the order of the two unspecified)")
-- `bad` with `wr` listed: `wr`'s body stores through its pointer, so the
-- package is refused, naming it.
#guard lpInRefusal pkW sigBad badBody
  == some ("readOnly", "gcmmini.wr, listed as read-only, whose lowered body writes through a pointer, a slice element or a heap place, copies, appends, calls, or declares a heap local")
-- `bad` with nothing listed, and with only `ro` listed: the order check.
#guard lpRefusal sigBad badBody
  == some ("func", "an operand read next to a call in the same statement, which a call could change (Go leaves the order of the two unspecified)")
#guard lpInRefusal pkR sigBad badBody
  == some ("func", "an operand read next to a call in the same statement, which a call could change (Go leaves the order of the two unspecified)")
-- The two other places reads next to a call are collected: a three-clause
-- loop's condition (`y.lo` read next to `ro(b)`, each iteration), and a
-- guarded return whose value lifts a call (`ro(b) + y.lo` inside the
-- block). Each is lowered with `ro` listed, refused with the old text with
-- nothing listed, and refused when the call is of `f`, which is not listed.
def loopRoBody : List SStmt := fromExternal go "for i := 0; uint64(i) < ro(b)&3 + y.lo&1; i++ {
    y.hi += 1
}"
def loopFBody : List SStmt := fromExternal go "c := new(C);
for i := 0; i < f(c, 1) + int(y.lo&1); i++ {
    y.hi += 1
}"
def sigGr : SSig := fromExternal go_sig "func gr(y *E, b []byte) uint64"
def grRoBody : List SStmt := fromExternal go "if y.hi == 0 {
    return ro(b) + y.lo
};
return 0"
def grFBody : List SStmt := fromExternal go "c := new(C);
if y.hi == 0 {
    return uint64(f(c, 1)) + y.lo
};
return 0"
#guard (lpInBody pkR sigUpd loopRoBody).isSome
#guard lpRefusal sigUpd loopRoBody
  == some ("func", "an operand read next to a call in the same statement, which a call could change (Go leaves the order of the two unspecified)")
#guard lpInRefusal pkR sigUpd loopFBody
  == some ("func", "an operand read next to a call in the same statement, which a call could change (Go leaves the order of the two unspecified)")
#guard (lpInBody pkR sigGr grRoBody).isSome
#guard lpRefusal sigGr grRoBody
  == some ("func", "an operand read next to a call in the same statement, which a call could change (Go leaves the order of the two unspecified)")
#guard lpInRefusal pkR sigGr grFBody
  == some ("func", "an operand read next to a call in the same statement, which a call could change (Go leaves the order of the two unspecified)")
-- Listing `ro` changes no other translation of `gcmmini`.
#guard fnsG.all fun (_, s, b) => lpInBody pkR s b == lpBody s b

/-- `gcmmini` with `ro`, `upd` (lowered with `ro` listed) and `updRun`. -/
def pkgsR : List GoPackage :=
  [{ name := "gcmmini",
     funcs := fnsG.map (fun (n, s, b) => (n, fnOf (lp s b))) ++
       [("ro", roFn), ("upd", fnOf (Go.lowerProgFn pkR ttG stG sigUpd updBody)),
        ("updRun", fnOf (lp sigUpdRun updRunBody))],
     globals := pkG.inits }]

-- probe: `gcmmini upd 8863650332417591051 1374181813275465619`.
#guard resOf (runPkgs pkgsR 40 "gcmmini.updRun" [] { env := [], store := { arrays := fun _ => #[] } })
  == some (.strct [("%r0", .u64 8863650332417591051), ("%r1", .u64 1374181813275465619)])

-- The linked program runs a read-only body under each listed name
-- (`readOnlyLinked`, against the bodies `invoke` looks up): `ro` in the
-- program above. Linking `wr` under `ro`'s name, linking nothing under it,
-- or listing `wr`, fails. The third and the fourth fail because a listed name
-- is not linked (`ro` is not under `upd`'s name; `wr` is not in `pkgsR`), not
-- because of a body; the fifth links `wr` and fails on its body.
#guard Lower.readOnlyLinked pkR (linkFuncs pkgsR)
#guard !Lower.readOnlyLinked pkR (linkFuncs [{ name := "gcmmini", funcs := [("ro", wrFn)] }])
#guard !Lower.readOnlyLinked pkR (linkFuncs [{ name := "gcmmini", funcs := [("upd", roFn)] }])
#guard !Lower.readOnlyLinked pkW (linkFuncs pkgsR)
-- `wr` linked under its own name and listed: its body writes, so the list fails.
#guard !Lower.readOnlyLinked pkW (linkFuncs [{ name := "gcmmini", funcs := [("wr", wrFn)] }])

end Gcm

/-! ## A packed variadic call in the shape of gcm's `ghash`

`ghash(out, H *[16]byte, inputs ...[]byte)` is called with two and with
three trailing slices (`deriveCounterGeneric`, `gcmAuthGeneric`) and ranges
over `inputs`. `acc(k uint64, inputs ...[]byte) uint64` does the same: each
call passes its trailing slices as one fresh slice literal, and `range
inputs` visits them in order. go1.24.7 (darwin/arm64) prints, for the same
functions in a `main` package:

    ghvar 149981 144131774 -/

namespace GhVar

def sigAcc : SSig := fromExternal go_sig "func acc(k uint64, inputs ...[]byte) uint64"
def sigTwo : SSig := fromExternal go_sig "func two() uint64"
def sigThree : SSig := fromExternal go_sig "func three() uint64"
def sigsV : List SSig := [sigAcc, sigTwo, sigThree]
#guard (sigTable [] sigsV).isOk
def stV : SigTable := sigTabled [] sigsV (by decide)
#guard (pkgOf [] sigsV []).isOk
def pkV : Pkg := pkgOfd [] sigsV [] (by decide)

-- `acc` is the package's one variadic function.
#guard pkV.variadic == ["acc"]

def accBody : List SStmt := fromExternal go
  "y := k;\nfor _, input := range inputs {\n    for i := 0; i < len(input); i++ {\n        y = y*31 + uint64(input[i])\n    }\n};\nreturn y"
def twoBody : List SStmt := fromExternal go
  "a := make([]byte, 2);\na[0] = 1;\na[1] = 2;\nb := make([]byte, 1);\nb[0] = 3;\nreturn acc(5, a, b)"
def threeBody : List SStmt := fromExternal go
  "a := make([]byte, 2);\na[0] = 1;\na[1] = 2;\nb := make([]byte, 1);\nb[0] = 3;\nreturn acc(5, a, b, a)"

def lpV (sig : SSig) (body : List SStmt) : Except Refusal GoFunc :=
  Go.lowerProgFn pkV [] stV sig body

/-- The call of `acc` in a lowered body: its trailing arguments as one
    slice literal of `[]byte`s, with this many elements. -/
def packedLen : List GoStmt → Option Nat
  | [] => none
  | .callTo _ "acc" [_, .sliceLit (.slice _) es] :: _ => some es.length
  | _ :: ss => packedLen ss

#guard (match lpV sigTwo twoBody with | .ok f => packedLen f.body | .error _ => none) == some 2
#guard (match lpV sigThree threeBody with | .ok f => packedLen f.body | .error _ => none) == some 3

/-- Run `f` with the three functions linked. -/
def runV (f : String) : Option GoValue :=
  match lpV sigAcc accBody, lpV sigTwo twoBody, lpV sigThree threeBody with
  | .ok a, .ok t, .ok h =>
      match runProgWith [] [("acc", a), ("two", t), ("three", h)] 4 f []
          { env := [], store := { arrays := fun _ => #[] } } with
      | .ok (v, _) => v
      | .error _ => none
  | _, _, _ => none

-- go1.24.7: `two()` is 149981 and `three()` is 144131774.
#guard runV "two" == some (.u64 149981)
#guard runV "three" == some (.u64 144131774)

end GhVar

end Tests.Lower
