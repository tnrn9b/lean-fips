/-
  Go/StmtBuilders.lean — the functions the statement rules in `Go/Grammar.lean`
  target, instead of targeting `GoStmt` constructors directly.

  Split out of `Grammar.lean` in a later cleanup so the grammar file holds
  the rule table and this one holds the logic the rules call. Nothing here
  knows about DSLean; it is ordinary Lean over `Go/Surface.lean` and
  `Go/Syntax.lean`, which is why it can be unit-tested directly.

  Two jobs, and both exist to keep out-of-fragment Go from being silently
  mistranslated:

  * The `Surface.mk*` builders bridge an `SExpr` slot to a surface statement
    whose name slot is a `String` (`define`, `varDecl`), refusing rather than
    fabricating a name. Their refusal is `Surface.rejectStmt`, which
    `Go.lower` refuses, so it can never reach the evaluator.
  * `rejectStmt` and `containsReject` are the evaluated tree's sentinel and
    its finder, kept for the tests that pin how the evaluator treats a
    refused statement.

  **What moved in Phase 1.** The grammar now parses into the surface tree, so
  the builders produce `Surface.SStmt`. `assign` and `compound` take `SExpr`
  targets in the surface tree, so `mkAssign` and `mkCompound` are total and
  the check that the target is a name (or, for `=`, an `x[i]`) is made by
  `lower`, which refuses anything else at translation time. That is louder
  than before: a non-name target used to become a `rejectStmt` that the
  evaluator refused only WHEN EXECUTED.

  **What the first Phase 1 builders added.** The expression builders the call, comma and selector
  rules target (`Surface.ToArgs`, `Surface.argsAppend`, `Surface.selName`),
  and `Surface.NotSelector`, which the `:=` and `var` rules demand of their
  name so that a selector there fails to parse. `mkVarDecl` now takes the
  type as a parsed identifier, because the type names stopped being atoms
  (spec Amendment 2).

  **What the statement builders added.** The blank identifier (`Blank`) and the target lists
  that hold it (`Targets`); builders that take one item or a list for `=`,
  `:=`, `return` and the guarded `return` ("Statement builders over lists");
  call statements (`ToStmts`, `seq`); a statement post clause for
  `mkForCount`; and `bool` and the remaining predeclared integer types for
  `var`.
-/
import GoFips140Lean.Go.Syntax
import GoFips140Lean.Go.Surface

namespace Go

/-! # Statement builders: why the targets are functions, not constructors

  The history below was measured against the evaluated tree, before the
  grammar was retargeted; the same constraint holds for the surface tree,
  where `SStmt.define` and `varDecl` hold `String` names while
  `identCast := Go.Surface.SExpr.ident` makes a parsed identifier an `SExpr`.

  **The problem.** `GoStmt.assign`, `define`, `compound` and `varDecl` each
  hold a `String`, not a `GoExpr`. But `identCast := GoExpr.var` makes a
  parsed identifier elaborate to `GoExpr.var "x"`, so a rule written
  `x "=" e <==> Go.GoStmt.assign x e` hands a `GoExpr` to a `String` slot and
  fails with

      Type mismatch when filling in blank 'x': expected to unify with ?m.1,
      got GoExpr.var "y".

  Three routes were measured. Two are unusable and the third is what this file
  uses.

  1. **The antiquot form**, `($nm) "=" e <==> Go.GoStmt.assign nm e`. Rejected
     at DECLARATION: "Variables don't match. Got [e] on lefthand side and
     [nm, e] on righthand side", because an antiquot contributes a BINDER name
     and `checkVars` compares variable names. Nothing in the DSL can bridge
     that.

  2. **A patch to DSLean** making a blank whose expected type is `String`
     receive the identifier's name rather than `identCast` applied to it. This
     was written, built and measured to work — including that a non-identifier
     reaching such a slot still failed to unify, so it was not unsound. It was
     then **REVERTED**, because route 3 does the same job inside the DSL and a
     fifth permanent change to a CC BY 4.0 file that nothing needs is cost
     without benefit. Recorded in NOTES.md in case a later change needs it.

  3. **A partial builder in the rule's target** — what is below. The rule's
     slot stays a `GoExpr`, and the builder pattern-matches: a `.var x`
     becomes the statement, and ANYTHING ELSE becomes `rejectStmt`, which
     `evalStmts` refuses WHEN EXECUTED.

     "When executed" is the honest claim and not a hedge: a `rejectStmt` in a
     position control never reaches — a zero-iteration loop body, dead code
     after a `return` — is not refused at all. `containsReject`, at the foot
     of this file, is what closes that gap, and it must be asserted rather
     than assumed.

  **Why partial and not total.** A total `GoExpr → String` extractor was tried
  first and is UNSOUND. With `nameOf (.var x) = x` and `nameOf _ = ""`, the
  out-of-fragment `a + b = c` parses to `assign "" (var "c")` and `s[0] = c`
  to the same — measured. That is out-of-fragment Go silently mistranslated,
  the one outcome this project's spec forbids. Returning `List GoStmt` instead
  of `String` is what makes the bad case expressible as a refusal.

  As it happens the parser rejects most of these before the builder is
  reached (`a + b = c` fails to unify, `s[0] = c` has its own `assignIdx`
  rule), but the builders do not RELY on that: the refusal is in the AST, so
  it holds however the parser's precedences move. `Tests/Rejection.lean`
  checks both layers. -/

/-- A statement the evaluator refuses WHENEVER IT EXECUTES ONE. The target for
    any shape the grammar can parse but the fragment does not model.

    `var x []byte` is the shape: Go's zero slice is `nil`, which the fragment
    does not have, so `evalStmts` returns `GoPanic.typeError` for it in every
    state it is evaluated in. `Tests/SemanticsStmt.lean` pins that
    and `Tests/Rejection.lean` re-pins it in three states, so nothing here
    rests on a fact proved only elsewhere.

    **It is not refused where control never goes.** A `rejectStmt` in a
    zero-iteration loop body or after a `return` is simply never evaluated,
    and the program yields a clean answer. Use `containsReject` to see those;
    the note above it has the four measured positions. -/
def rejectStmt : GoStmt := .varDecl "" (.slice .byte)

namespace Surface

/-- The surface builders' refusal: a `define` with no names, which no Go text
    spells and which `Go.lower` refuses (`construct = "rejectStmt"`; until
    an earlier version it was reported as `"define"`). The
    surface-tree counterpart of `Go.rejectStmt`, except that it is refused at
    translation time wherever it sits, reachable or not. -/
def rejectStmt : SStmt := .define [] []

/-! ## A selector is never a name

  `x := e` and `var x T` introduce a NAME, so their left slot must be an
  identifier. A selector there (`c.f := e`, which Go's parser refuses with
  "non-name on left side of :=") must not parse, because a dotted name used
  as a variable is exactly the Phase 0 defect: `c.f` used to arrive as the one
  identifier `"c.f"`.

  The rules for `:=` and `var` therefore demand `NotSelector x` of their left
  operand. It has an instance for every surface constructor except `sel`, so
  a selector fails to elaborate ("failed to synthesize NotSelector …"), which
  is a parse failure as `fromExternal` reports it. Every OTHER non-name keeps
  the behaviour it had: it reaches the builder, which yields `rejectStmt`,
  and `lower` refuses that. (`a + b := c` is pinned that way in
  `Tests/Rejection.lean`.) DSLean resolves the instance after the blanks are
  filled (`synthTCMVarsIn`), as it does for any instance a target leaves open,
  and the instance is found by the head constructor alone, so the rule costs
  nothing on an ordinary name. -/

/-- Every surface expression but a selector. See the note above. A `Type`,
    not a `Prop`, so that its instances are definitions: an instance of a
    `Prop` class is a theorem, and `tools/check-axioms.sh` would count each
    one against the gate's fixed theorem list.

    Since Phase 1, the operand's type is implicit, so that the
    multi-name `:=` can demand it of a name list too; the list instances are
    with `mkDefine`, below. A selector INSIDE a list is not caught here (the
    list is matched by its type), so it reaches `mkDefine`, which gives
    `rejectStmt`. -/
class NotSelector {α : Type} (x : α) : Type where

instance (n : Nat) : NotSelector (SExpr.lit n) := ⟨⟩
instance (x : String) : NotSelector (SExpr.ident x) := ⟨⟩
instance (f : SExpr) (args : List SExpr) : NotSelector (SExpr.call f args) := ⟨⟩
instance (s i : SExpr) : NotSelector (SExpr.index s i) := ⟨⟩
instance (op : String) (e : SExpr) : NotSelector (SExpr.unop op e) := ⟨⟩
instance (op : String) (l r : SExpr) : NotSelector (SExpr.binop op l r) := ⟨⟩
instance (t : Option SType) (es : List (Option SExpr × SExpr)) :
    NotSelector (SExpr.composite t es) := ⟨⟩
instance (e : SExpr) : NotSelector (SExpr.addrOf e) := ⟨⟩
instance (t : SType) : NotSelector (SExpr.typeExpr t) := ⟨⟩
/-- For completeness: every constructor but `sel` has an instance. The
    grammar never produces `SExpr.deref` as a term here, though: the `*` rule
    targets `star e`, which instance resolution does not unfold, so
    `NotSelector (star (ident p))` finds no instance and `*p := e` is still
    refused, as go/parser refuses it ("non-name on left side of :=").
    `Tests/Rejection.lean` pins that. -/
instance (e : SExpr) : NotSelector (SExpr.deref e) := ⟨⟩
instance (s : SExpr) (lo hi : Option SExpr) : NotSelector (SExpr.sliceExpr s lo hi) := ⟨⟩
instance (e : SExpr) : NotSelector (SExpr.rangeOf e) := ⟨⟩
instance (s : String) : NotSelector (SExpr.str s) := ⟨⟩
instance (f : SExpr) (args : List SExpr) : NotSelector (SExpr.callSpread f args) := ⟨⟩

/-! ## Slice expressions, `range`, `break` and `continue`

  The targets of the rules for `s[lo:hi]` (each bound optional), `range e`,
  `break` and `continue` (each with an optional label) and `if c { break }`.
  A label must be an identifier (`IdentName`, below). `mkForRange` reads the
  header `k, v := range e` that the `:=` rule built, and gives `rejectStmt`
  for any other header (`for cond { … }`, `for k, v = range e { … }`), which
  `lower` refuses. -/

/-- `s[lo:hi]`, `s[:hi]`, `s[lo:]` and `s[:]`. -/
def mkSlice (s : SExpr) (lo hi : Option SExpr) : SExpr := .sliceExpr s lo hi

/-- `range e`, read as an operand. See `SExpr.rangeOf`. -/
def mkRange (e : SExpr) : SExpr := .rangeOf e

/-- `x op= e`, with `op` Go's spelling (`"|="`). Total: `lower` accepts only a
    name as the target. -/
def mkCompound (op : String) (x e : SExpr) : List SStmt := [.compound op x e]

/-! ## Parentheses leave a marker (Phase 1)

  The parenthesis rule targets `paren e`, which is `e`: every value is
  unchanged, and every runtime match (`lower`, the builders' `match`es, the
  printer) sees through it. What it changes is instance resolution, which
  matches terms up to reducible transparency and so does NOT unfold a plain
  `def`: a class indexed by the term sees `paren e`, not `e`. `TypeOf`
  (below) has no instance for it, so `(T){}` fails, as go/parser refuses it
  ("cannot parenthesize type in composite literal"). The classes that
  existed before the marker (`NotSelector`, `SelName` and the call
  statement's `CoeDep`) each get an instance that looks through it, so
  everything they accepted or refused before, they accept or refuse now. -/

/-- What the parenthesis rule accepts: an expression, passed through, and
    since Phase 1 a `TypeE`, which becomes the type in expression
    position `SExpr.typeExpr`. go/parser reads `(*[4]uint64)(&x)`, a
    conversion, as a call whose function is a parenthesized type; that is the
    one place Go writes a type with no expression reading as an operand. -/
class ParenArg (α : Type) where
  wrap : α → SExpr

instance : ParenArg SExpr := ⟨id⟩

/-- The parenthesis rule's target: `e`, marked. See the note above. For an
    expression it is `e` itself; a `TypeE` becomes `SExpr.typeExpr`. -/
def paren {α : Type} [h : ParenArg α] (e : α) : SExpr := h.wrap e

instance (e : SExpr) [NotSelector e] : NotSelector (paren e) := ⟨⟩

/-! ## Types (Phase 1)

  A type is parsed as go/parser parses one: a name (`T`, or `pkg.T`, which
  reaches here as a selector) is an ordinary expression, and `[N]T` and
  `[]T` have rules of their own, whose result is a `TypeE`, a type with no
  expression reading. So such a type can stand where Go allows one (a `var`
  type, a composite literal's type, an element type) and nowhere else. `*e`
  is both a dereference and a pointer type since Phase 1; see "`*e`"
  below.

  A name is `SType.basic` if it is `bool` or one of the thirteen predeclared
  integer type names (`byte` and `rune` kept as written, as `Go/Syntax.lean`
  keeps `byte` apart from `uint8`), and `SType.named` otherwise, which is how
  `go-oracle asts` prints it. go/parser cannot tell a predeclared name from a
  defined one either; `Go.lower` accepts the eight of today's `GoType` and
  refuses every other type by name. -/

/-- A type with no expression reading: `[N]T`, `[]T`, or a pointer to one. -/
structure TypeE where
  t : SType

/-- `bool` and the thirteen predeclared integer type names: the names a type
    prints as `SType.basic`. -/
def basicTypeNames : List String :=
  [ "bool", "byte", "rune", "uint8", "uint16", "uint32", "uint64", "uint", "uintptr",
    "int8", "int16", "int32", "int64", "int" ]

/-- The type a name denotes, as `go-oracle asts` prints it. -/
def identType (x : String) : SType :=
  if basicTypeNames.contains x then .basic x else .named none x

/-- **What can be a type.** `TypeOf t false` holds when `t` is a type in
    Go's syntax: an identifier, `pkg.T` (a selector of an identifier), or a
    `TypeE`. `toSType` is that type.

    **Keywords.** A Go keyword is never a type, though Lean's tokenizer reads
    most of them as identifiers (only `if`, `for`, `var` and `return` are
    atoms of this grammar). The `keyword` index, an out-parameter, is `true`
    for a keyword and `false` otherwise, and every builder demands
    `TypeOf t false`. Lean solves an out-parameter goal with the parameter
    replaced by a metavariable, takes the FIRST solution, and only then
    compares: so for `ident "select"` the keyword instance, which has the
    default priority, is found before the low-priority instance for every
    identifier, gives `true`, and the goal `… false` fails. For any other
    identifier no keyword instance matches (string literals compare as
    literals) and the low-priority one gives `false`. The builders' goals are
    top-level goals, never subgoals of another instance, which is where the
    first-solution rule holds. `Tests/Rejection.lean` checks every keyword.

    **Parentheses.** No instance matches `paren e`, so `(T){}` fails. -/
class TypeOf {α : Type} (t : α) (keyword : outParam Bool) where
  toSType : SType

instance (priority := low) (x : String) : TypeOf (SExpr.ident x) false := ⟨identType x⟩
instance (priority := low) (p f : String) : TypeOf (SExpr.sel (SExpr.ident p) f) false :=
  ⟨.named (some p) f⟩
instance (t : TypeE) : TypeOf t false := ⟨t.t⟩

/-- One `TypeOf … true` instance per keyword, for the keyword itself and for
    the keyword as the package of `pkg.T`. -/
local macro "go_keyword_types " kws:str* : command => do
  let mut cmds : Array (Lean.TSyntax `command) := #[]
  for kw in kws do
    let n1 := Lean.mkIdent (.mkSimple s!"instTypeOfKeyword_{kw.getString}")
    let n2 := Lean.mkIdent (.mkSimple s!"instTypeOfKeywordPkg_{kw.getString}")
    cmds := cmds.push (← `(instance $n1:ident : TypeOf (SExpr.ident $kw) true := ⟨.named none $kw⟩))
    cmds := cmds.push
      (← `(instance $n2:ident (f : String) : TypeOf (SExpr.sel (SExpr.ident $kw) f) true :=
            ⟨.named (some $kw) f⟩))
  return ⟨Lean.mkNullNode cmds⟩

-- The go1.24 keywords (the spec's "Keywords" section), all 25.
go_keyword_types "break" "case" "chan" "const" "continue" "default" "defer" "else"
  "fallthrough" "for" "func" "go" "goto" "if" "import" "interface" "map" "package"
  "range" "return" "select" "struct" "switch" "type" "var"

/-- An array length: a literal. `SType.array` holds a `Nat`, so a named
    constant (`[n]T`) has no instance and fails to elaborate; `go-oracle asts`
    refuses any length but an integer literal too. -/
class ArrayLen (n : SExpr) where
  len : Nat

instance (k : Nat) : ArrayLen (SExpr.lit k) := ⟨k⟩

/-- `[N]T`. -/
def arrayOf (n : SExpr) [h : ArrayLen n] {α : Type} (t : α) [ht : TypeOf t false] : TypeE :=
  ⟨.array h.len ht.toSType⟩

/-- `[]T`. -/
def sliceOf {α : Type} (t : α) [ht : TypeOf t false] : TypeE := ⟨.slice ht.toSType⟩

/-- `*T`. Since Phase 1 the grammar's `*` rule targets `star`
    (below), which reads both a dereference and a pointer type; `ptrTo` is
    kept for the tests that build a pointer type directly. -/
def ptrTo {α : Type} (t : α) [ht : TypeOf t false] : TypeE := ⟨.ptr ht.toSType⟩

instance : ParenArg TypeE := ⟨fun t => .typeExpr t.t⟩

/-! ## `*e`: a dereference or a pointer type (Phase 1)

  go/parser reads `*e` as one node, a `StarExpr`, whether it is a
  dereference (`*v = *u`, `return *d`) or a pointer type (`var p *T`,
  `[]*T`, `Curve[*nistec.P224Point]`): only the context tells them apart.
  The grammar does the same, with one rule whose target, `star`, keeps the
  operand's own reading:

  * an expression operand gives an expression, `SExpr.deref e`. Where a type
    is wanted, `TypeOf` reads `star e` as the pointer type when `e` is a type
    (`T`, `pkg.T`, or another such `*T`), so `var p *T` and `[]*T{…}` keep
    the trees they had;
  * a `TypeE` operand (`*[4]uint64`) gives a `TypeE`, the pointer type, which
    has no expression reading. In parentheses it becomes `SExpr.typeExpr`
    (`ParenArg`), so `(*[4]uint64)(&x)` is a call of a type, as in go/parser.

  Until Phase 1 the rule was `"*" t <==> ptrTo t`, a type only, at
  `typeLevel`, and `*p` where an expression was wanted failed to elaborate.
  The operand is now at `unaryLevel`, as for the other unary operators, so
  `*NewCMAC(b)` is `*(NewCMAC(b))` and `*v.x` is `*(v.x)`, as Go reads them;
  inside a header-forbidden slot (an element type before `{`) the operand
  still stops before the `{`. -/

/-- What `*` makes of its operand: a dereference of an expression, a pointer
    to a `TypeE`. -/
class StarOf (α : Type) (β : outParam Type) where
  star : α → β

instance : StarOf SExpr SExpr := ⟨SExpr.deref⟩
instance : StarOf TypeE TypeE := ⟨fun t => ⟨.ptr t.t⟩⟩

/-- The `*` rule's target. See the note above. -/
def star {α β : Type} [h : StarOf α β] (e : α) : β := h.star e

/-- `*T` where a type is wanted: the pointer to the type `e` denotes. The
    keyword index is passed through, not fixed to `false`, so that the
    keyword instances still win for `*select` (see `TypeOf`): a subgoal with
    a fixed `false` would backtrack to the low-priority identifier instance. -/
instance {k : Bool} (e : SExpr) [h : TypeOf e k] : TypeOf (star e : SExpr) k :=
  ⟨.ptr h.toSType⟩

/-- A generic type instantiated with one type argument, `T[A]`, as go/parser
    reads `Curve[*nistec.P224Point]{…}`: an index expression whose operand and
    subscript are both types. Keyword indices pass through, as above. -/
instance {k₁ k₂ : Bool} (x i : SExpr) [hx : TypeOf x k₁] [hi : TypeOf i k₂] :
    TypeOf (SExpr.index x i) (k₁ || k₂) :=
  ⟨.generic hx.toSType hi.toSType⟩

/-! ## `var` with several names (Phase 1)

  `var a, b, c T` cannot be read by giving the `var` rule a list slot: a name
  slot loose enough to take the comma list also takes `x[4]` in
  `var x [4]uint64`, and a second rule beside `"var" x t` would match
  `var x T` too (an ambiguous parse). So the names after the first are read
  by a LEADING comma rule in the type slot, `"," y t`, which builds a
  `VarRest`: `var a, b, c T` is `var a (, b (, c T))`. Go has no expression
  that starts with a comma, so the rule can apply nowhere else; a `VarRest`
  has no `TypeOf` instance, so it is accepted by a `var` declaration's type
  slot (`VarTail`) and nowhere else. -/

/-- The names after the first in `var a, b, c T`, and the type. -/
structure VarRest where
  names : List SExpr
  t : SType

/-- What a `var` declaration's type slot holds: a type (`TypeOf`, with the
    keyword index passed through, so that a keyword is still refused), or
    the rest of a multi-name declaration (`VarRest`). `names` are the names
    after the first. -/
class VarTail {α : Type} (t : α) (keyword : outParam Bool) where
  names : List SExpr
  toSType : SType

instance (priority := low) {k : Bool} {α : Type} (t : α) [h : TypeOf t k] : VarTail t k :=
  ⟨[], h.toSType⟩
instance (r : VarRest) : VarTail r false := ⟨r.names, r.t⟩

/-- The leading comma rule's target. See the note above. -/
def varRest (y : SExpr) {β : Type} (t : β) [h : VarTail t false] : VarRest :=
  ⟨y :: h.names, h.toSType⟩

/-- The name an identifier spells; `none` for any other expression. -/
def identName? : SExpr → Option String
  | .ident x => some x
  | _ => none

/-- `var x T`, when `x` really is an identifier and `T` a type (`TypeOf`).
    The type is parsed as an expression or a `TypeE`: since spec Amendment 2 the
    type names are ordinary identifiers, not atoms, so that `uint32(e)` can be
    an ordinary call. A selector name does not reach here (`NotSelector`),
    nor does `_` (a `Blank`, not an `SExpr`), nor a type that is not one (a
    keyword, a call, a parenthesized name: `TypeOf`). Any other name shape
    gives `rejectStmt`. Until Phase 1 only the fourteen basic names
    were admitted and any other type gave `rejectStmt`.

    Since Phase 1 the type slot may also hold the rest of a
    multi-name declaration (`VarTail`): `var a, b T` gives `varSpec`, and a
    later name that is not an identifier gives `rejectStmt`. -/
def mkVarDecl (x : SExpr) {β : Type} (t : β) [NotSelector x] [h : VarTail t false] :
    List SStmt :=
  match x, h.names.mapM identName? with
  | .ident x, some [] => [.varDecl x h.toSType]
  | .ident x, some ys => [.varSpec (x :: ys) h.toSType []]
  | _, _ => [rejectStmt]


/-! # Expression builders (Phase 1)

  **Argument lists.** DSLean has one category per language, so a call's
  arguments cannot be a category of their own. The comma rule `a "," b`
  builds the list instead, and the call rule takes either one expression or
  such a list in its delimited argument slot. `CallArgs` is what lets one
  slot take both: the comma rule and the call rule leave the operand types
  open, and DSLean resolves the instance once the blanks are filled. A
  statement list, or anything else that is neither an expression nor an
  argument list, has no instance and fails to elaborate.

  Since Phase 1 the same comma also builds target lists holding `_`
  (`Blank`, `Targets`), and which list it builds is decided by type
  (`ArgsJoin`); see the table under "Statement builders over lists".

  The parenthesis rule passes an `SExpr` through and nothing else, so a
  parenthesised list (`f((a, b))`, which go/parser refuses) cannot flatten
  into an argument list. -/

/-- **The blank identifier `_`** (spec Amendment 15), as the grammar's `"_"` rule
    produces it: its own type, not an `SExpr`, so that it is accepted where a
    rule asks for a target and nowhere else. No expression rule, no `ValueArgs`
    slot and no `var` name takes a `Blank`, so `_` as a value, an argument, a
    result or a `var` name fails to elaborate. In a target list it becomes
    `ident "_"`, which `go-oracle asts` prints the same way. -/
structure Blank where

/-- The `"_"` rule's target. -/
def blank : Blank := {}

/-- A comma-separated list holding at least one `_`, as the comma rule builds
    it (Phase 1). `named` records whether the list also holds a
    non-blank item, so that a define needing a new name can tell `a, _` from
    `_, _` by type. Each `_` is held as `ident "_"`. There is no `ValueArgs`
    or `CallArgs` instance, so such a list is a target list and nothing
    else. -/
structure Targets (named : Bool) where
  ts : List SExpr

/-- The items of a list the comma rule builds as an argument or target list:
    one expression, `_`, an argument list, or a list holding `_`, each `_`
    held as `ident "_"`. Also what the target of `=` accepts (`mkAssign`).
    Until Phase 1 this was `ToArgs`'s field; it moved out when
    composite elements joined the comma rule, because a keyed element has
    items the comma takes but no targets `=` may take. -/
class ArgItems (α : Type) where
  items : α → List SExpr

instance : ArgItems SExpr := ⟨fun e => [e]⟩
instance : ArgItems (List SExpr) := ⟨id⟩
instance : ArgItems Blank := ⟨fun _ => [.ident "_"]⟩
instance (n : Bool) : ArgItems (Targets n) := ⟨Targets.ts⟩

/-- An item or a list of the comma rule: one expression, `_`, an argument
    list, a list holding `_`, and since Phase 1 a composite literal's
    keyed element, an elided inner literal, or a list of elements. What the
    comma rule accepts as an operand; what it builds is decided by
    `ArgsJoin`. A statement list, a `TrailingArgs`, or anything else has no
    instance and fails to elaborate. -/
class ToArgs (α : Type) : Type where

instance : ToArgs SExpr := ⟨⟩
instance : ToArgs (List SExpr) := ⟨⟩
instance : ToArgs Blank := ⟨⟩
instance (n : Bool) : ToArgs (Targets n) := ⟨⟩

/-- What the comma rule builds from its operand types: an argument list
    (`List SExpr`) when neither side holds `_` or an element form, a target
    list (`Targets`) when either side holds `_`, with `named` true once any
    non-blank item is present, and a list of composite elements (`Elems`,
    below) when either side holds a keyed element or an elided literal. The
    right operand is always one item, because the comma associates to the
    left and the parenthesis rule passes only an `SExpr` through. A pair
    with no instance (`_` beside a keyed element) fails to elaborate. -/
class ArgsJoin (α β : Type) (γ : outParam Type) where
  join : α → β → γ

/-- `xs ++ ys`, written with the recursor, for the comma joins below. The
    comma associates to the left, so a list of `n` items is `n - 1` nested
    appends, and reducing it costs a number of append steps quadratic in
    `n`. With `List.append`, a structurally recursive definition, each step
    goes through its course-of-values recursion (`List.brecOn`); with the
    recursor directly each step is one `List.rec` iota step. Measured: ten
    left-nested lists of 256 items reduced by `decide +kernel`, 9.7 s and
    3.19 GB with `List.append`, 2.9 s and 1.14 GB with this. It is what
    lets the kernel read AES's eleven package tables (2,576 elements)
    within budget. The compiler cannot compile the recursor, so the
    definition is `noncomputable`, and `appendK_eq_append` (`@[csimp]`)
    makes compiled code call `List.append` in its place: proved equal, so
    nothing is trusted. -/
noncomputable def appendK.{u} {α : Type u} (xs ys : List α) : List α :=
  List.rec ys (fun h _ r => h :: r) xs

/-- `appendK` is `List.append`; the compiler uses `List.append` for it. -/
@[csimp] theorem appendK_eq_append : @appendK = @List.append := by
  funext α xs ys
  induction xs with
  | nil => rfl
  | cons h t ih => simp only [appendK] at *; rw [ih]; rfl

/-- The argument- and target-list joins: the items of `a`, then those of `b`. -/
def joinItems {α β : Type} [ArgItems α] [ArgItems β] (a : α) (b : β) : List SExpr :=
  appendK (ArgItems.items a) (ArgItems.items b)

instance : ArgsJoin SExpr SExpr (List SExpr) := ⟨joinItems⟩
instance : ArgsJoin (List SExpr) SExpr (List SExpr) := ⟨joinItems⟩
instance : ArgsJoin SExpr Blank (Targets true) := ⟨fun a b => ⟨joinItems a b⟩⟩
instance : ArgsJoin (List SExpr) Blank (Targets true) := ⟨fun a b => ⟨joinItems a b⟩⟩
instance : ArgsJoin Blank SExpr (Targets true) := ⟨fun a b => ⟨joinItems a b⟩⟩
instance : ArgsJoin Blank Blank (Targets false) := ⟨fun a b => ⟨joinItems a b⟩⟩
instance (n : Bool) : ArgsJoin (Targets n) SExpr (Targets true) := ⟨fun a b => ⟨joinItems a b⟩⟩
instance (n : Bool) : ArgsJoin (Targets n) Blank (Targets n) := ⟨fun a b => ⟨joinItems a b⟩⟩

/-- The comma rule's target: the items of `a`, then those of `b`, as an
    argument list, a target list or a list of elements (`ArgsJoin`).
    `ToArgs` is demanded of each operand before the join, so an operand the
    comma cannot take at all is reported as a missing `ToArgs` instance. -/
def argsAppend {α β γ : Type} [ToArgs α] [ToArgs β] [h : ArgsJoin α β γ] (a : α) (b : β) : γ :=
  h.join a b

/-- Values: one expression or an argument list, never a list holding `_`.
    What a `return`, a guarded `return`, the right-hand side of `=` and `:=`,
    and a trailing-comma argument list accept. -/
class ValueArgs (α : Type) where
  values : α → List SExpr

instance : ValueArgs SExpr := ⟨fun e => [e]⟩
instance : ValueArgs (List SExpr) := ⟨id⟩

/-- `var x T = e` (Phase 1), and `var a, b T = e1, e2`: the names are
    checked as for `mkVarDecl`, and the values are one expression or a list
    (`ValueArgs`). -/
def mkVarInit (x : SExpr) {β : Type} (t : β) {γ : Type} (e : γ) [NotSelector x]
    [h : VarTail t false] [hv : ValueArgs γ] : List SStmt :=
  match x, h.names.mapM identName? with
  | .ident x, some ys => [.varSpec (x :: ys) h.toSType (hv.values e)]
  | _, _ => [rejectStmt]

/-- `const x = e`, from the statement after `const`, which the assignment
    rule parsed (see the `const` rule in `Go/Grammar.lean`): one name and one
    value give `constDecl`; anything else (several names or values, a
    target that is not a name, another statement) gives `rejectStmt`. -/
def mkConst (s : List SStmt) : List SStmt :=
  match s with
  | [.assign [.ident x] [e]] => [.constDecl x e]
  | _ => [rejectStmt]

/-- `const x T = e`: the name is checked as for `mkVarDecl`, the type is a
    type (`TypeOf`), and the value is one expression. Any other name shape
    gives `rejectStmt`. -/
def mkTypedConst (x : SExpr) {β : Type} (t : β) (e : SExpr) [NotSelector x]
    [h : TypeOf t false] : List SStmt :=
  match x with
  | .ident x => [.typedConst x h.toSType e]
  | _ => [rejectStmt]

/-- An argument list closed by a trailing comma, `f(a, b,)`, as gofmt writes a
    call whose `)` sits on its own line. Its own type, with no `ToArgs`
    instance, so that nothing but the call rule accepts it: neither comma rule
    takes it as an operand, which keeps `f(a,,)` and `f(a,, b)` (both refused
    by go/parser) from parsing. -/
structure TrailingArgs where
  args : List SExpr

/-- What the trailing-comma rule builds: an argument list closed by a
    trailing comma (`TrailingArgs`) from values, and since Phase 1 a
    list of composite elements closed by one (`TrailingElems`, below) from
    an element form. A list holding `_` has no instance, so `f(a, _,)` fails
    as `f(a, _)` does. -/
class TrailJoin (α : Type) (γ : outParam Type) where
  trail : α → γ

instance : TrailJoin SExpr TrailingArgs := ⟨fun e => ⟨[e]⟩⟩
instance : TrailJoin (List SExpr) TrailingArgs := ⟨fun es => ⟨es⟩⟩

/-- The trailing-comma rule's target. `ToArgs` first, as for `argsAppend`,
    then `TrailJoin`. -/
def argsTrailing {α γ : Type} [ToArgs α] [h : TrailJoin α γ] (a : α) : γ :=
  h.trail a

/-- What the call rule's argument slot takes: one expression, an argument
    list, or an argument list closed by a trailing comma. -/
class CallArgs (α : Type) where
  callArgs : α → List SExpr

instance : CallArgs SExpr := ⟨fun e => [e]⟩
instance : CallArgs (List SExpr) := ⟨id⟩
instance : CallArgs TrailingArgs := ⟨TrailingArgs.args⟩

/-! # Composite literals (Phase 1)

  `T{…}`, `pkg.T{…}`, `[N]T{…}` and `[]T{…}`, with any number of elements,
  each positional (`e`) or keyed (`k: e`), an inner literal's type elided
  (`{…}`), and an optional trailing comma. The elements are built by the same
  comma rule as an argument list, because DSLean has one category per
  language and no repetition: the keyed-element rule `k ":" v` yields a
  `KeyedElem`, the elided-literal rule `"{" es "}"` an `Elided`, and the
  comma joins any mix of them, and of expressions, into `Elems` (`ArgsJoin`);
  two expressions still join into a `List SExpr`, which a literal accepts
  too. None of these is an `SExpr`, so a keyed element or an elided literal
  is accepted inside a literal's braces (`ElemItems`) and nowhere else: not
  as an argument, a value, an operand or an `=` target. -/

/-- A keyed element `k: v`. The key may be any expression, as in an array or
    map literal (`[4]uint64{0: x}`), or an elided literal (a map key). -/
structure KeyedElem where
  key : SExpr
  val : SExpr

/-- An inner literal whose type is elided, `{…}`. Accepted only as an
    element (or key) of an outer literal. -/
structure Elided where
  elems : List (Option SExpr × SExpr)

/-- A comma-separated list of composite elements holding at least one keyed
    element or elided literal. -/
structure Elems where
  elems : List (Option SExpr × SExpr)

/-- A list of composite elements closed by a trailing comma. Like
    `TrailingArgs`, it has no `ToArgs` instance, so `T{a: 1,,}` fails. -/
structure TrailingElems where
  elems : List (Option SExpr × SExpr)

/-- An element's value, or a key: an expression, or an elided literal, which
    becomes `composite none …`. -/
class ElemValue (α : Type) where
  value : α → SExpr

instance : ElemValue SExpr := ⟨id⟩
instance : ElemValue Elided := ⟨fun e => .composite none e.elems⟩

/-- The keyed-element rule's target. -/
def keyed {α β : Type} [ElemValue α] [ElemValue β] (k : α) (v : β) : KeyedElem :=
  ⟨ElemValue.value k, ElemValue.value v⟩

/-- What a literal's braces take: one element or a comma-separated list, with
    or without a trailing comma. `_`, or a list holding it, has no instance. -/
class ElemItems (α : Type) where
  elems : α → List (Option SExpr × SExpr)

instance : ElemItems SExpr := ⟨fun e => [(none, e)]⟩
instance : ElemItems (List SExpr) := ⟨fun es => es.map ((none, ·))⟩
instance : ElemItems KeyedElem := ⟨fun k => [(some k.key, k.val)]⟩
instance : ElemItems Elided := ⟨fun e => [(none, .composite none e.elems)]⟩
instance : ElemItems Elems := ⟨Elems.elems⟩
instance : ElemItems TrailingArgs := ⟨fun t => t.args.map ((none, ·))⟩
instance : ElemItems TrailingElems := ⟨TrailingElems.elems⟩

instance : ToArgs KeyedElem := ⟨⟩
instance : ToArgs Elided := ⟨⟩
instance : ToArgs Elems := ⟨⟩

/-- The element joins: the elements of `a`, then those of `b`. -/
def joinElems {α β : Type} [ElemItems α] [ElemItems β] (a : α) (b : β) : Elems :=
  ⟨appendK (ElemItems.elems a) (ElemItems.elems b)⟩

instance : ArgsJoin SExpr KeyedElem Elems := ⟨joinElems⟩
instance : ArgsJoin SExpr Elided Elems := ⟨joinElems⟩
instance : ArgsJoin (List SExpr) KeyedElem Elems := ⟨joinElems⟩
instance : ArgsJoin (List SExpr) Elided Elems := ⟨joinElems⟩
instance : ArgsJoin KeyedElem SExpr Elems := ⟨joinElems⟩
instance : ArgsJoin KeyedElem KeyedElem Elems := ⟨joinElems⟩
instance : ArgsJoin KeyedElem Elided Elems := ⟨joinElems⟩
instance : ArgsJoin Elided SExpr Elems := ⟨joinElems⟩
instance : ArgsJoin Elided KeyedElem Elems := ⟨joinElems⟩
instance : ArgsJoin Elided Elided Elems := ⟨joinElems⟩
instance : ArgsJoin Elems SExpr Elems := ⟨joinElems⟩
instance : ArgsJoin Elems KeyedElem Elems := ⟨joinElems⟩
instance : ArgsJoin Elems Elided Elems := ⟨joinElems⟩

instance : TrailJoin KeyedElem TrailingElems := ⟨fun x => ⟨ElemItems.elems x⟩⟩
instance : TrailJoin Elided TrailingElems := ⟨fun x => ⟨ElemItems.elems x⟩⟩
instance : TrailJoin Elems TrailingElems := ⟨fun x => ⟨ElemItems.elems x⟩⟩

/-- `{}`, an elided literal with no element. -/
def elided0 : Elided := ⟨[]⟩

/-- `{e1, …}`, an elided literal. -/
def elided {α : Type} [ElemItems α] (es : α) : Elided := ⟨ElemItems.elems es⟩

/-- `T{e1, …}` or `pkg.T{e1, …}`: the trailing literal rule's target. The
    type is a name (`TypeOf`, so neither a keyword nor a parenthesized
    expression); a `TypeE` is not an `SExpr` and never reaches here. `*T{}`
    is `*(T{})`, as Go reads it, since Phase 1 (the `*` rule's
    operand takes the literal), and never the literal `(*T){}`. -/
def mkComposite (t : SExpr) [h : TypeOf t false] {α : Type} [ElemItems α] (es : α) : SExpr :=
  .composite (some h.toSType) (ElemItems.elems es)

/-- `T{}` or `pkg.T{}`. -/
def mkComposite0 (t : SExpr) [h : TypeOf t false] : SExpr := .composite (some h.toSType) []

/-- `[N]T{e1, …}` or `[]T{e1, …}`: the leading literal rules' target. -/
def mkTypedComposite (ty : TypeE) {α : Type} [ElemItems α] (es : α) : SExpr :=
  .composite (some ty.t) (ElemItems.elems es)

/-- `[N]T{}` or `[]T{}`. -/
def mkTypedComposite0 (ty : TypeE) : SExpr := .composite (some ty.t) []

/-- **Selector names.** The selector rule `e "." f` parses its field as an
    expression, because DSLean has no identifier slot that yields a string.
    `SelName f` exists only when `f` is an identifier, so a field that is not
    one (`x . 1`, `x . (a + b)`) fails to elaborate rather than being read as
    a selector.

    **One limitation.** `SelName` looks through the parenthesis marker
    (`paren`, since Phase 1), so `x . (T)`,
    a type assertion written with a space after the dot, reaches here as the
    identifier `T` and is read as the selector `x.T`. Written as Go writes it,
    `x.(T)`, it fails to parse, because Lean's tokenizer reads `.(` as one
    token that no rule names; gofmt never puts a space there; and
    `go-oracle asts` refuses a type assertion, so a body containing one fails
    `tools/oracle-check.sh asts` whichever spelling it uses.
    `Tests/Rejection.lean` pins both spellings. -/
class SelName (f : SExpr) where
  name : String

instance (x : String) : SelName (.ident x) := ⟨x⟩
/-- Through the parenthesis marker (Phase 1), so that `x . (T)` is
    read as it was before the marker existed. -/
instance (f : SExpr) [h : SelName f] : SelName (paren f) := ⟨h.name⟩

/-- The selector rule's field name. See `SelName`. -/
def selName (f : SExpr) [h : SelName f] : String := h.name

/-! # Statement builders over lists (Phase 1)

  Multi-value assignment and define, multi-result `return` and the guarded
  `return` need NO rule of their own: the comma rule already builds the
  lists, and the single-value rules (`x "=" e`, `x ":=" e`, `"return" e`,
  `"if" c "{" "return" e "}"`) already accept a comma node in each operand
  slot (see `Precedence.argLevel` in `Go/Grammar.lean`). Each rule's target
  is a builder here that takes either one item or a list, by type class,
  exactly as the call rule does through `CallArgs`. So one rule per
  statement shape covers every arity.

  What each slot takes:

  | slot | class | one item | list | `_` | list with `_` |
  |---|---|---|---|---|---|
  | `=` target | `ArgItems` | yes | yes | yes | yes |
  | `:=` names | `DefineNames` | yes | yes | no | only with a name |
  | values, results | `ValueArgs` | yes | yes | no | no |

  A slot without an instance fails to elaborate, which `fromExternal`
  reports as a failed parse. -/

/-- `x = e`, for any number of targets and values. Total: `lower` accepts only
    one name or `x[i]` and one value. A selector target (`c.f = e`) is
    ordinary Go and parses; `lower` refuses it, as it refuses `_ = e`
    (the evaluated tree has no discard). -/
def mkAssign {α β : Type} [ArgItems α] [ValueArgs β] (x : α) (e : β) : List SStmt :=
  [.assign (ArgItems.items x) (ValueArgs.values e)]

/-- What `:=` may introduce: one expression, an argument list, or a list
    holding `_` and at least one other item (`Targets true`). Neither `_`
    alone (`Blank`) nor a list of blanks only (`Targets false`) has an
    instance, so `_ := e` and `_, _ := f()`, which declare nothing (Go: "no
    new variables on left side of :="), fail to elaborate. `names` gives the
    names when every item is an identifier (`_` among them) and `none`
    otherwise. -/
class DefineNames (α : Type) where
  names : α → Option (List String)

/-- The names of a list of identifiers, or `none` if any item is not one. -/
def identNames : List SExpr → Option (List String)
  | [] => some []
  | .ident x :: rest => (identNames rest).map (x :: ·)
  | _ :: _ => none

instance : DefineNames SExpr := ⟨fun e => identNames [e]⟩
instance : DefineNames (List SExpr) := ⟨identNames⟩
instance : DefineNames (Targets true) := ⟨fun t => identNames t.ts⟩

instance (l : List SExpr) : NotSelector l := ⟨⟩
instance (t : Targets true) : NotSelector t := ⟨⟩

/-- `x := e`, for any number of names and values, when every name really is
    an identifier. A selector as the one name does not reach here
    (`NotSelector`), nor do `_` alone or blanks only (`DefineNames`); any
    other non-name, including a selector inside a list (`a, c.f := e`), gives
    `rejectStmt`. `DefineNames` comes first so that `_ := e` is reported as
    a missing `DefineNames`. -/
def mkDefine {α β : Type} [h : DefineNames α] [ValueArgs β] (x : α) (e : β) [NotSelector x] :
    List SStmt :=
  match h.names x with
  | some ns => [.define ns (ValueArgs.values e)]
  | none => [rejectStmt]

/-- `return e1, e2, …`, any number of results (the bare `return` has its own
    rule). `lower` accepts at most one. -/
def mkRet {α : Type} [ValueArgs α] (e : α) : List SStmt := [.ret (ValueArgs.values e)]

/-- `if c { return e1, e2, … }`, at least one result. `lower` accepts
    exactly one. -/
def mkIfReturn {α : Type} (c : SExpr) [ValueArgs α] (e : α) : List SStmt :=
  [.ifReturn c (ValueArgs.values e)]

/-- A string literal of the `go` category: the target of its `stringCast`,
    DSLean's string-literal leaf. Its own type, not an `SExpr`, so a string
    stands only where a slot accepts a `PanicMsg`: the panic guard's, and a
    call's argument slot when the string is the call's one argument
    (`errors.New("…")`, `CallArgs` below). As an operand, a value, or one
    argument among several anywhere else it fails to elaborate. A literal
    with a backslash escape is refused by the leaf itself. -/
structure PanicMsg where
  msg : String

/-- A string literal as a call's one argument, `errors.New("…")`: the
    argument list `[str m]`, as go/parser reads it. Any callee parses so, as
    in go/parser; `Go.lowerProgFn` translates `errors.New` of a constant
    string (`errNew`) and refuses a string anywhere else. -/
instance : CallArgs PanicMsg := ⟨fun m => [.str m.msg]⟩

/-- The element type of `make([]T, …)` as the grammar's `make` rule reads
    it, an expression: a name, `pkg.T`, or a pointer to one, each as
    `TypeOf` reads it (`identType`); `none` for anything else. -/
def makeElem? : SExpr → Option SType
  | .ident x => some (identType x)
  | .sel (.ident p) f => some (.named (some p) f)
  | .deref e => (makeElem? e).map .ptr
  | _ => none

/-- `make([]T, k)`, the grammar's `make` rule, from what follows `[]`: the
    element type `T` and the length `k`, read by the comma rule as one
    argument list (see the rule). It is the call go/parser reads,
    `call (ident "make") [typeExpr (slice T), k]`. With an element that is
    not a type (`makeElem?`), no length or a capacity, it is the call of
    `make` on the items as read, which `Go.lowerProgFn` refuses ("make
    other than make([]T, k)"); it translates `make([]T, k)` for a constant
    `k` only. -/
def mkMake {α : Type} [h : ValueArgs α] (a : α) : SExpr :=
  match h.values a with
  | [t, k] =>
      match makeElem? t with
      | some s => .call (.ident "make") [.typeExpr (.slice s), k]
      | none => .call (.ident "make") [t, k]
  | as => .call (.ident "make") as

/-- `if c { panic("msg") }`: the message is the string literal's value. -/
def mkIfPanic (c : SExpr) (m : PanicMsg) : List SStmt := [.ifPanic c m.msg]

/-! ## Call statements

  A call is an expression, and the statement rules produce statement lists,
  so a call standing as a statement needs a bridge. There is no rule for it:
  a rule `f "(" args ")"` yielding a statement would duplicate the call rule's
  syntax, and Lean would give an ambiguous (`choice`) parse. Instead the
  places a statement list is taken accept an expression too:

  * between `;` separators, through `ToStmts`, demanded of each operand of
    the sequencing rule (`Go.Surface.seq`), and in a loop body
    (`mkForCount`). A call becomes `exprStmt`; any other expression becomes
    `rejectStmt`, which `lower` refuses wherever it sits (Go's parser
    accepts any expression as a statement and its type checker refuses all
    but calls and receives: "x + 1 (value of type int) is not used");
  * as a whole input, through the `CoeDep` instance below, which Lean applies
    when `fromExternal`'s result is used at type `List SStmt`. It exists for
    a call only, so any other expression standing alone fails to elaborate.

  **Why `ToStmts` is indexed by the TYPE, not the value.** A class indexed by
  the value (`StmtsOf a`, like `NotSelector`) was tried first, so that a
  non-call would fail to elaborate everywhere. On the sequencing rule's left
  operand that value is the whole statement list so far, and each instance
  term repeats it: the 1,600-statement body of `Tests/GrammarScale.lean`
  then timed out in the compiler ("(deterministic) timeout at `«LCNF
  simp»`"), and with a field-less class it still took 4.8 s in "compilation
  (LCNF base)", where without the left operand's instance it stays below
  the profiler's 100 ms reporting threshold (measured with
  `set_option profiler true`). Indexed by the type, the instance terms are
  constants. -/

/-- What a statement position makes of its operand: a statement list as it
    is; an expression as `[exprStmt e]` if it is a call and `[rejectStmt]`
    otherwise. See the note above. -/
class ToStmts (α : Type) where
  toStmts : α → List SStmt

/-- An expression standing as a statement: a call, or `rejectStmt`. -/
def exprStmts : SExpr → List SStmt
  | .call f args => [.exprStmt (.call f args)]
  | .callSpread f args => [.exprStmt (.callSpread f args)]
  | _ => [rejectStmt]

instance : ToStmts (List SStmt) := ⟨id⟩
instance : ToStmts SExpr := ⟨exprStmts⟩

/-- A call used where a statement list is expected, as a whole input. -/
instance (f : SExpr) (args : List SExpr) : CoeDep SExpr (.call f args) (List SStmt) :=
  ⟨[.exprStmt (.call f args)]⟩

/-- A spread call, `f(a, xs...)`, used as a whole input, as a call is. -/
instance (f : SExpr) (args : List SExpr) : CoeDep SExpr (.callSpread f args) (List SStmt) :=
  ⟨[.exprStmt (.callSpread f args)]⟩

/-- Through the parenthesis marker (Phase 1): `(f())` alone is the
    call statement it was before the marker existed. -/
instance (e : SExpr) [h : CoeDep SExpr e (List SStmt)] : CoeDep SExpr (paren e) (List SStmt) :=
  ⟨h.coe⟩

/-- The sequencing rule's target: the statements of `a`, then those of `b`.
    For two statement lists this is the append the rule targeted until
    Phase 1. -/
def seq {α β : Type} [ToStmts α] [ToStmts β] (a : α) (b : β) : List SStmt :=
  ToStmts.toStmts a ++ ToStmts.toStmts b

/-- `for header { body }` for a `range` header: `k := range e` or
    `k, v := range e`, with `v` possibly `_` (see "Slice expressions, `range`,
    `break` and `continue`" above). Any other header, an expression
    (`for cond { … }`) among them, gives `rejectStmt`. -/
def mkForRange {α β : Type} [ha : ToStmts α] (h : α) (body : β) [hb : ToStmts β] :
    List SStmt :=
  match ha.toStmts h with
  | [.define [k] [.rangeOf e]] => [.forRange k none e (hb.toStmts body)]
  | [.define [k, v] [.rangeOf e]] => [.forRange k (some v) e (hb.toStmts body)]
  | _ => [rejectStmt]

/-! ## The general `if`, the condition loop, `switch` and `panic`

  **`if`.** One rule reads `if c { body }` for every body, and `mkIf` gives
  the tree each body had before the general `if`: a single `return` with
  results is `ifReturn`, a single `panic("msg")` is `ifPanic`, and anything
  else, `if c { break }` among it, is `ifThen`. Until the general `if` the
  grammar had a rule per body (`return e`, `panic(m)`, `break`); those rules
  and a general one cannot coexist, since on `if c { return e }` both would
  succeed over the same text and Lean would give an ambiguous (`choice`)
  parse. So the three rules were replaced by the one, and the trees they
  produced are produced here, unchanged. `if c { return }`, which had no
  rule, is now `ifThen c [ret []]`.

  **`else`.** `if c { t } else { e }` is `ifElse c t e`. `if c { t } else s`
  takes a statement `s` that must be one `if` statement (an `else if`),
  whatever tree `mkIf` gave it; any other statement after `else` gives
  `rejectStmt`, as Go's parser accepts only a block or an `if` there.

  **The condition loop.** The `for h { body }` rule's header is a statement
  list for a range loop, which `mkForRange` reads, or an expression, which is
  the condition of `for c { body }` (`SStmt.forCond`). `ForHead` tells the
  two apart by type: until the condition loop, an expression header went
  through `ToStmts` and gave `rejectStmt`.

  **`switch`.** The case clauses are statements of their own: `case es: s`
  gives the head `caseOf es []` followed by `s`, and the clause's further
  statements follow it in the switch body, separated by `;`, as Go's
  semicolon rule writes them. So the body the grammar parses is a flat list
  of heads and statements; `mkSwitch` gathers each clause's statements under
  its head (`splitClauses`), giving the clauses go/parser gives, and a body
  with a statement before its first head gives `rejectStmt`. A head outside
  a switch body is refused by `lower`. -/

/-- `if c { body }`: see the note above. -/
def mkIf {β : Type} (c : SExpr) (body : β) [hb : ToStmts β] : List SStmt :=
  match hb.toStmts body with
  | [.ret (e :: es)] => [.ifReturn c (e :: es)]
  | [.panic m] => [.ifPanic c m]
  | b => [.ifThen c b]

/-- `if c { t } else { e }`. -/
def mkIfElse {β γ : Type} (c : SExpr) (t : β) [ht : ToStmts β] (e : γ) [he : ToStmts γ] :
    List SStmt :=
  [.ifElse c (ht.toStmts t) (he.toStmts e)]

/-- `if c { t } else s` for an `if` statement `s` (an `else if`); any other
    statement after `else` gives `rejectStmt`. -/
def mkElseIf {β : Type} (c : SExpr) (t : β) [ht : ToStmts β] (s : List SStmt) : List SStmt :=
  match s with
  | [.ifThen c' b] => [.ifElse c (ht.toStmts t) [.ifThen c' b]]
  | [.ifElse c' b e] => [.ifElse c (ht.toStmts t) [.ifElse c' b e]]
  | [.ifReturn c' es] => [.ifElse c (ht.toStmts t) [.ifReturn c' es]]
  | [.ifPanic c' m] => [.ifElse c (ht.toStmts t) [.ifPanic c' m]]
  | _ => [rejectStmt]

/-- `panic("msg")` as a statement. -/
def mkPanic (m : PanicMsg) : List SStmt := [.panic m.msg]

/-- What a `for h { body }` header is: a statement list, read by
    `mkForRange`, or an expression, the condition of a condition loop. -/
class ForHead (α : Type) where
  loop : α → List SStmt → List SStmt

instance : ForHead (List SStmt) := ⟨fun h body => mkForRange h body⟩
instance : ForHead SExpr := ⟨fun c body => [.forCond c body]⟩

/-- `for h { body }`: a range loop or a condition loop (`ForHead`). -/
def mkFor {α β : Type} [ha : ForHead α] (h : α) (body : β) [hb : ToStmts β] : List SStmt :=
  ha.loop h (hb.toStmts body)

/-- A flat switch body taken apart: the statements before the first clause
    head, and the clauses, each head (`caseOf es []` or `dflt []`, as the
    case rules build it) given the statements up to the next head. -/
def splitClauses : List SStmt → List SStmt × List SStmt
  | [] => ([], [])
  | s :: rest =>
      let (pre, cls) := splitClauses rest
      match s with
      | .caseOf es [] => ([], .caseOf es pre :: cls)
      | .dflt [] => ([], .dflt pre :: cls)
      | s => (s :: pre, cls)

/-- `switch tag { body }`: the clauses of the flat body (`splitClauses`),
    or `rejectStmt` when a statement comes before the first clause head. -/
def mkSwitch {β : Type} (tag : SExpr) (body : β) [hb : ToStmts β] : List SStmt :=
  match splitClauses (hb.toStmts body) with
  | ([], cls) => [.switch tag cls]
  | _ => [rejectStmt]

/-- `case es: s`, the head followed by the clause's first statement. -/
def mkCase {α β : Type} [ValueArgs α] (es : α) (s : β) [hs : ToStmts β] : List SStmt :=
  .caseOf (ValueArgs.values es) [] :: hs.toStmts s

/-- `case es:` with no statement after it. -/
def mkCase0 {α : Type} [ValueArgs α] (es : α) : List SStmt := [.caseOf (ValueArgs.values es) []]

/-- `default: s`, the head followed by the clause's first statement. -/
def mkDefault {β : Type} (s : β) [hs : ToStmts β] : List SStmt := .dflt [] :: hs.toStmts s

/-! # Declaration builders: signatures, type declarations, the package clause

  The targets of the three declaration categories of `Go/Grammar.lean`
  (`go_sig`, `go_typedecl`, `go_package`). Each category has its own rules,
  so none of this is reachable from the `go` statement category. Types reuse
  the builders above (`TypeOf`, `arrayOf`, `sliceOf`, `star`), so a type in a
  signature or a type declaration has the tree it has in a `var` declaration.

  **`x T`.** A parameter, a receiver and a struct field are each a name
  followed by a type, read by a juxtaposition rule into a `NameType`. Both
  operands are checked by instance: the name must be an identifier
  (`IdentName`), the type must be a type (`TypeOf … false`, so a keyword is
  refused there as everywhere else).

  **Parameter grouping.** In `Add(t1, t2 *P256Element)` the names `t1` and
  `t2` share one type, and go/parser groups them as one field. The comma
  rule of `go_sig` associates to the RIGHT, so the list
  `a, b *T, cond int` is read `a , ((b *T) , (cond int))`, and the join
  (`paramJoin`) builds the groups from the right: a `NameType` on the left
  opens a new group, and a bare name on the left joins the group that starts
  its right-hand side. So the bare names before a typed name join that
  name's group, which is Go's rule.

  **Unnamed results.** A list of bare types, `(*Block, error)`, is a list of
  unnamed results (go/parser reads `(a, b)` as two fields with no names,
  `a` and `b` types). The comma builds it as an `UTypes`: a type on the
  right that is not a `x T` (an identifier, `pkg.T`, `*T` or a `TypeE`)
  starts one, and a bare name or another such type on its left joins it as
  a type. An `UTypes` is accepted as a result list (`ResultList`) and as
  nothing else: it has no `ParamList` instance, so a parameter list of bare
  types (`func f(a, b)`, `(int)`: parameters with no names) still fails to
  elaborate; the pinned files have none, and `go-oracle asts` refuses them
  too. A type followed by a named item, or a named item by a type (`(x int,
  error)`, which Go refuses), has no `ParamRight` instance. -/

/-- The name an identifier spells, where only a name may stand: a function,
    parameter, receiver, field, type or package name. Any other expression
    (a selector, a literal, a call) has no instance and fails to
    elaborate. -/
class IdentName (x : SExpr) where
  name : String

instance (x : String) : IdentName (.ident x) := ⟨x⟩

/-- The name an identifier spells. See `IdentName`. -/
def identName (x : SExpr) [h : IdentName x] : String := h.name

/-- `break L`: the label must be an identifier. -/
def mkBreakLabel (l : SExpr) [h : IdentName l] : List SStmt := [.brk (some h.name)]

/-- `continue L`: the label must be an identifier. -/
def mkContLabel (l : SExpr) [h : IdentName l] : List SStmt := [.cont (some h.name)]

/-- The type a type-position operand denotes. See `TypeOf`. -/
def typeOf {α : Type} (t : α) [h : TypeOf t false] : SType := h.toSType

/-- One name and its type, `x T`: a parameter, a receiver or a struct field.
    Its own type, not an `SExpr`, so that it is accepted by the slots of the
    declaration rules and nowhere else. -/
structure NameType where
  name : String
  ty : SType

/-- The juxtaposition rule's target, `x T`. -/
def nameType (x : SExpr) [h : IdentName x] {α : Type} (t : α) [ht : TypeOf t false] :
    NameType :=
  ⟨h.name, ht.toSType⟩

/-- An item on the LEFT of a parameter comma: a bare name, a name with its
    type, or a type that is not a bare name (an unnamed result). -/
inductive ParamItem where
  | name (n : String)
  | named (p : NameType)
  | ty (t : SType)

/-- Which kind of item a left operand of a parameter comma is (`ParamLeft`):
    a bare name, a `NameType`, or a type that is not a bare name. -/
inductive ParamKind where
  | bare
  | named
  | type

/-- What the left operand of a parameter comma may be: an identifier (a bare
    name, which joins the group to its right, or the first of a list of
    unnamed result types), a `NameType` (which opens a group of its own), or
    a type that is not an identifier, `pkg.T`, `*T` or a `TypeE` (an unnamed
    result type). Anything else has no instance. `kind` says which. -/
class ParamLeft {α : Type} (a : α) (kind : outParam ParamKind) where
  item : ParamItem

instance (x : String) : ParamLeft (SExpr.ident x) .bare := ⟨.name x⟩
instance (p : NameType) : ParamLeft p .named := ⟨.named p⟩
instance (p f : String) : ParamLeft (SExpr.sel (SExpr.ident p) f) .type :=
  ⟨.ty (.named (some p) f)⟩
instance (e : SExpr) [h : TypeOf (star e : SExpr) false] : ParamLeft (star e : SExpr) .type :=
  ⟨.ty h.toSType⟩
instance (t : TypeE) : ParamLeft t .type := ⟨.ty t.t⟩

/-- A variadic parameter, `x ...T`: the name and the element type `T`. It
    may stand only last in a parameter list, alone in its group: it has a
    `ParamRight` and a `ParamList` instance, no `ParamLeft` one, and no bare
    name may join it (`ParamRight`). -/
structure VarParam where
  name : String
  elem : SType

/-- The variadic parameter rule's target, `x ...T`. -/
def varParam (x : SExpr) [h : IdentName x] {α : Type} (t : α) [ht : TypeOf t false] :
    VarParam :=
  ⟨h.name, ht.toSType⟩

/-- The groups of a parameter list whose last group is variadic. Its own
    type, so that the variadic mark reaches the signature (`sigOf`). -/
structure VarParams where
  groups : List SParam

/-- A list of unnamed result types, `(*Block, error)`, as the comma builds
    it (see "Unnamed results" above). Never empty. -/
structure UTypes where
  tys : List SType

/-- A left item joined onto parameter groups: a bare name joins the first
    group, a `NameType` is a group of its own. The other cases cannot arise
    (`ParamRight` has no instance that reaches them) and return the empty
    list. -/
def joinGroups (gs : List SParam) : ParamItem → List SParam
  | .name x =>
      match gs with
      | g :: gs => ⟨x :: g.names, g.ty⟩ :: gs
      | [] => []
  | .named p => ⟨[p.name], p.ty⟩ :: gs
  | .ty _ => []

/-- A left item joined onto unnamed result types: a bare name or a type is
    one more type. A `NameType` cannot arise (`ParamRight` has no instance
    that reaches it) and gives the empty list. -/
def joinTypes (ts : List SType) : ParamItem → UTypes
  | .name x => ⟨identType x :: ts⟩
  | .ty t => ⟨t :: ts⟩
  | .named _ => ⟨[]⟩

/-- The left kinds that may join a list of unnamed result types: a bare name
    and a type. A class in `Type`, not `Prop`, so its instances are
    definitions and not theorems for the axiom gate to list. -/
class TypeKind (k : ParamKind) : Type where

instance : TypeKind .bare := ⟨⟩
instance : TypeKind .type := ⟨⟩

/-- What the right operand of a parameter comma may be, given the kind of
    the left one, and what the join builds (`γ`): parameter groups, groups
    ending in a variadic parameter (`VarParams`), or unnamed result types
    (`UTypes`).

    * A `NameType`, or the groups a comma to its right already built: any
      left name joins (a bare name the first group, a `NameType` as a group
      of its own), and no type. A variadic parameter at the end gives
      `VarParams`. A bare name may not join the variadic parameter itself:
      in Go only the final parameter may be variadic, and `a, b ...T` would
      make `a` variadic too (go/parser reads it; the type checker refuses
      it, "can only use ... with final parameter in list"), so
      `ParamRight (p : VarParam) .bare _` has no instance. A `VarParams` was
      built by a join, so its first group is the left item's and is plain
      (`a, b int, c ...T` is Go). A variadic parameter's group holds the
      slice type `[]T` (see `Surface.SSig.variadic`).
    * A type that is not a `x T` (an identifier, `pkg.T`, `*T`, a `TypeE`),
      or the unnamed result types a comma to its right already built: a bare
      name or a type joins as one more type (`TypeKind`), and no
      `NameType`. -/
class ParamRight {β : Type} (b : β) (kind : ParamKind) (γ : outParam Type) where
  join : ParamItem → γ

instance (p : NameType) : ParamRight p .bare (List SParam) := ⟨joinGroups [⟨[p.name], p.ty⟩]⟩
instance (p : NameType) : ParamRight p .named (List SParam) := ⟨joinGroups [⟨[p.name], p.ty⟩]⟩
instance (gs : List SParam) : ParamRight gs .bare (List SParam) := ⟨joinGroups gs⟩
instance (gs : List SParam) : ParamRight gs .named (List SParam) := ⟨joinGroups gs⟩
instance (p : VarParam) : ParamRight p .named VarParams :=
  ⟨fun i => ⟨joinGroups [⟨[p.name], .slice p.elem⟩] i⟩⟩
instance (v : VarParams) : ParamRight v .bare VarParams := ⟨fun i => ⟨joinGroups v.groups i⟩⟩
instance (v : VarParams) : ParamRight v .named VarParams := ⟨fun i => ⟨joinGroups v.groups i⟩⟩
instance {k : ParamKind} [TypeKind k] (x : String) : ParamRight (SExpr.ident x) k UTypes :=
  ⟨joinTypes [identType x]⟩
instance {k : ParamKind} [TypeKind k] (p f : String) :
    ParamRight (SExpr.sel (SExpr.ident p) f) k UTypes :=
  ⟨joinTypes [.named (some p) f]⟩
instance {k : ParamKind} [TypeKind k] (e : SExpr) [h : TypeOf (star e : SExpr) false] :
    ParamRight (star e : SExpr) k UTypes :=
  ⟨joinTypes [h.toSType]⟩
instance {k : ParamKind} [TypeKind k] (t : TypeE) : ParamRight t k UTypes := ⟨joinTypes [t.t]⟩
instance {k : ParamKind} [TypeKind k] (u : UTypes) : ParamRight u k UTypes := ⟨joinTypes u.tys⟩

/-- The parameter comma's target: the left item joined onto the right
    operand (`ParamRight`). -/
def paramJoin {α : Type} {k : ParamKind} (a : α) [ha : ParamLeft a k] {β γ : Type} (b : β)
    [hb : ParamRight b k γ] : γ :=
  hb.join ha.item

/-- What a signature's parameter list may be: one `x T`, or the groups the
    comma built, either of them possibly ending in a variadic parameter
    (`variadic` says which). A bare name or a list ending in one has no
    instance. -/
class ParamList (α : Type) where
  params : α → List SParam
  variadic : α → Bool

instance : ParamList NameType := ⟨fun p => [⟨[p.name], p.ty⟩], fun _ => false⟩
instance : ParamList (List SParam) := ⟨id, fun _ => false⟩
instance : ParamList VarParam := ⟨fun p => [⟨[p.name], .slice p.elem⟩], fun _ => true⟩
instance : ParamList VarParams := ⟨VarParams.groups, fun _ => true⟩

/-- A parameter list. See `ParamList`. -/
def paramList {α : Type} (ps : α) [h : ParamList α] : List SParam := h.params ps

/-- A head with a parameter list: the receiver, the name, the parameter
    groups, the unnamed results and the named results, with the variadic
    mark taken from the parameter list (`ParamList.variadic`). -/
def sigOf (recv : Option (String × SType)) (name : String) {α : Type} (ps : α)
    [h : ParamList α] (results : List SType) (named : List SParam) : SSig :=
  { recv := recv, name := name, params := h.params ps, results := results,
    namedResults := named, variadic := h.variadic ps }

/-- What a parenthesized result list may be: named results (one `x T`, or
    the groups the comma built), or unnamed result types (`UTypes`). A
    variadic parameter, a bare name alone and a mixed list have no
    instance. -/
class ResultList (α : Type) where
  results : α → List SType
  named : α → List SParam

instance : ResultList NameType := ⟨fun _ => [], fun p => [⟨[p.name], p.ty⟩]⟩
instance : ResultList (List SParam) := ⟨fun _ => [], id⟩
instance : ResultList UTypes := ⟨UTypes.tys, fun _ => []⟩

/-- A head with a parameter list and a parenthesized result list
    (`ResultList`): its unnamed results or its named results. -/
def sigWith (recv : Option (String × SType)) (name : String) {α : Type} (ps : α)
    [h : ParamList α] {ρ : Type} (rs : ρ) [hr : ResultList ρ] : SSig :=
  sigOf recv name ps (hr.results rs) (hr.named rs)

/-- A head with no parameters and a parenthesized result list. -/
def sigWith0 (recv : Option (String × SType)) (name : String) {ρ : Type} (rs : ρ)
    [hr : ResultList ρ] : SSig :=
  { recv := recv, name := name, params := [], results := hr.results rs,
    namedResults := hr.named rs, variadic := false }

/-- A receiver, `(e *P256Element)`: exactly one `x T`. -/
def recvOf (r : NameType) : Option (String × SType) := some (r.name, r.ty)

/-! ### Embedded fields

  `struct { block }` declares an embedded field: Go's specification names it
  by its type, so it is the field `block` of type `block`, and its fields and
  methods are promoted. In the grammar an embedded field is an operand that
  is not a `x T` juxtaposition: a bare identifier, which DSLean hands over as
  `SExpr.ident`. `embedField` reads it as the field `T T`, the tree the
  specification's reading gives, and `go-oracle asts` prints the same tree
  for it.

  Only an identifier is an embedded field here. Go also embeds `*T`,
  `pkg.T` and `*pkg.T`; the grammar parses them as `SExpr`s too (the `*`
  rule's `star`, the selector rule), so they reach the same instances, and
  `embedField` gives them a field whose type is the basic type name below,
  which no Go type has: `Go.typeTable` refuses it ("type … (want one of the
  eight basic types)"), so a struct holding one never translates.
  `go-oracle asts` refuses them as well.

  **Telling an embedded field from a named one.** The tree of `struct { T }`
  is the tree of `struct { T T }`, so `Go.lowerProgFn`, which promotes the
  fields of embedded fields (`Lower.promoted?`), takes a field whose name is
  its own named type's name for an embedded one. A pinned declaration with
  an explicitly named field `T T` would be read wrongly, so `go-oracle asts`
  refuses that spelling: every pinned declaration goes through it, and no
  pinned struct has such a field. -/

/-- The type `embedField` gives an embedded field that is not an
    identifier (see the note above). -/
def notEmbeddable : SType := .basic "(embedded field that is not a type name)"

/-- An embedded field, `T`: the field `T` of type `T` (see the note above). -/
def embedField : SExpr → NameType
  | .ident x => ⟨x, identType x⟩
  | _ => ⟨"", notEmbeddable⟩

/-- What the `;` of the type-declaration category joins: struct fields
    (`x T; y U`) into a field list, and declarations into a declaration
    list. Left-associative, so the right operand is always one item. A pair
    of different kinds has no instance. -/
class DeclJoin (α β : Type) (γ : outParam Type) where
  join : α → β → γ

instance : DeclJoin NameType NameType (List NameType) := ⟨fun a b => [a, b]⟩
instance : DeclJoin (List NameType) NameType (List NameType) := ⟨fun as b => as ++ [b]⟩
instance : DeclJoin SExpr NameType (List NameType) := ⟨fun a b => [embedField a, b]⟩
instance : DeclJoin NameType SExpr (List NameType) := ⟨fun a b => [a, embedField b]⟩
instance : DeclJoin SExpr SExpr (List NameType) := ⟨fun a b => [embedField a, embedField b]⟩
instance : DeclJoin (List NameType) SExpr (List NameType) := ⟨fun as b => as ++ [embedField b]⟩
instance : DeclJoin STypeDecl STypeDecl (List STypeDecl) := ⟨fun a b => [a, b]⟩
instance : DeclJoin (List STypeDecl) STypeDecl (List STypeDecl) := ⟨fun as b => as ++ [b]⟩

/-- The `;` rule's target in the type-declaration category. See
    `DeclJoin`. -/
def declJoin {α β γ : Type} [h : DeclJoin α β γ] (a : α) (b : β) : γ := h.join a b

/-- What a struct's braces may hold: one field, or a `;`-separated list. -/
class StructFields (α : Type) where
  fields : α → List NameType

instance : StructFields NameType := ⟨fun f => [f]⟩
instance : StructFields (List NameType) := ⟨id⟩
/-- One embedded field, `struct { T }` (`embedField`). -/
instance : StructFields SExpr := ⟨fun e => [embedField e]⟩

/-- `struct { … }`: a `TypeE`, so it stands where a type may and nowhere
    else. -/
def structOf {α : Type} (fs : α) [h : StructFields α] : TypeE :=
  ⟨.strct ((h.fields fs).map fun f => (f.name, f.ty))⟩

/-- `struct {}`. -/
def structEmpty : TypeE := ⟨.strct []⟩

/-- `type T U`, a type definition. -/
def typeDefn (n : SExpr) [h : IdentName n] {α : Type} (t : α) [ht : TypeOf t false] :
    STypeDecl :=
  .defn h.name ht.toSType

/-- `type T = U`, an alias. -/
def typeAlias (n : SExpr) [h : IdentName n] {α : Type} (t : α) [ht : TypeOf t false] :
    STypeDecl :=
  .alias h.name ht.toSType

end Surface

/-! # Validating the `for` header

  `GoStmt.forCount i bound body` models exactly Go's
  `for i := 0; i < bound; i++ { body }`. The grammar cannot enforce that the
  three occurrences of `i` agree, because DSLean rejects a repeated variable
  name on a rule's left-hand side: `"for" i ":=" z ";" i "<" b ";" i "++" …`
  fails at DECLARATION with "Variables don't match. Got
  [body, i, bound, i, zero, i] on lefthand side and [i, bound, body] on
  righthand side". (Measured; see NOTES.md.)

  So the rule parses the three clauses generically — the init as a statement
  list, the condition as an expression, the post variable as a name — and
  `Surface.mkForCount` checks them. Until the AES block cipher path,
  anything that was not the counted loop became `Surface.rejectStmt`, which
  `lower` refuses wherever it sits.

  **Why not an approximation.** `for i := 0; i <= n; i++` runs one more
  iteration than `forCount` models and `for i := 0; i < n; i--` does not
  terminate where `forCount` does. Reading either as `forCount` would be a
  silent disagreement with Go on an accepted program, which is the one
  outcome the fragment must never produce. So such a header is never the
  counted loop: since the AES block cipher path it is the general
  three-clause loop, `SStmt.forThree`, which `Go.lowerFn` and
  `Go.lowerProgFn` translate as a condition loop that tests the condition
  before every iteration and runs the post statement after the body, as Go
  does (`Lower.fstmt`), and which `Go.lower` refuses. A header whose clauses
  are outside what `forThree` holds (a post statement other than `x++`,
  `x--` or `x += e`, an init other than one `x := e` or `x = e`) is still
  `rejectStmt`. `Tests/Rejection.lean` pins every near-miss header. -/

/-- The general three-clause loop, `for init; cnd; post { body }`, when its
    clauses are ones `SStmt.forThree` holds: `init` empty, one `x := e` or
    one `x = e`, each with one name or target and one value; `post` one
    `x++`, `x--` or `x += e` on a name. Anything else is
    `Surface.rejectStmt`. -/
def Surface.mkForThree (init : List Surface.SStmt) (cnd : Surface.SExpr)
    (post body : List Surface.SStmt) : List Surface.SStmt :=
  let initOk := match init with
    | [] | [.define [_] [_]] | [.assign [.ident _] [_]] => true
    | _ => false
  let postOk := match post with
    | [.incDec (.ident _) _] | [.compound "+=" (.ident _) _] => true
    | _ => false
  if initOk && postOk then [.forThree init cnd post body] else [Surface.rejectStmt]

/-- `for init ; cond ; post { body }` as a `forCount`, if and only if it
    really is the counted loop: `init` is `i := 0`, `cond` is `i < bound` for
    that same `i`, and `post` is `i++` for that same `i`. Otherwise the
    general three-clause loop or `Surface.rejectStmt` (`mkForThree`).

    Since Phase 1, the post clause is a statement, parsed by the
    increment rule like any other `x++`, and checked here; until then the
    rule named `"++"` itself and took the post variable as an expression.
    The two cannot coexist: the post slot is delimited, so it would take
    `i++` whole as a statement and then fail at the `"++"` the old rule still
    wanted. So `i--` and `i += 2` in the post position now parse; they were
    refused here until the AES block cipher path, and since then make the
    general three-clause loop (`mkForThree`). The body is a
    statement list or an expression (`ToStmts`).

    The `.lit 0` test is on the UNTYPED literal, which is what `0` parses to —
    Go's `i := 0` gives `i` the type of `len(x)` (`int`) by inference, and
    `forCount` binds the counter as `GoValue.i64` for exactly that reason
    (the hand-off from the expression evaluator). A typed `i := int(0)` is therefore NOT this loop
    (it is the general three-clause loop); `constant_time.go` writes the untyped form. -/
def Surface.mkForCount {β : Type} (init : List Surface.SStmt) (cnd : Surface.SExpr)
    (post : List Surface.SStmt) (body : β) [hb : Surface.ToStmts β] :
    List Surface.SStmt :=
  match init, cnd, post with
  | [.define [i] [.lit 0]], .binop "<" (.ident j) bound, [.incDec (.ident k) true] =>
      if i == j && i == k then [.forCount i bound (hb.toStmts body)]
      else Surface.mkForThree init cnd post (hb.toStmts body)
  -- A constant start other than 0, `for i := 1; i < 5; i++`, is a loop of its
  -- own (`forFrom`), which `Go.lower` refuses and `Go.lowerFn` translates
  -- only when the body does not read the counter.
  | [.define [i] [.lit n]], .binop "<" (.ident j) bound, [.incDec (.ident k) true] =>
      if i == j && i == k then [.forFrom i n bound (hb.toStmts body)]
      else Surface.mkForThree init cnd post (hb.toStmts body)
  | _, _, _ => Surface.mkForThree init cnd post (hb.toStmts body)

/-- `for ; cond ; post { body }`, the three-clause loop with no init: never
    the counted loop, so `forThree` with an empty init, or `rejectStmt`
    (`Surface.mkForThree`). -/
def Surface.mkForNoInit {β : Type} (cnd : Surface.SExpr) (post : List Surface.SStmt) (body : β)
    [hb : Surface.ToStmts β] : List Surface.SStmt :=
  Surface.mkForThree [] cnd post (hb.toStmts body)

/-! # Finding the refusals the evaluator would never reach

  **The gap `rejectStmt` alone does not close.** `evalStmt` refuses
  `rejectStmt` only when it REACHES it (`Semantics.lean`, the `.varDecl`
  case via `zeroVal`). A refusal in a position control never visits is
  therefore not a refusal at all: the program runs to a clean answer with a
  mistranslated statement sitting in its AST.

  Four such positions were measured, each accepting:

  | text | result |
  |---|---|
  | `for i := 0; i < len(e); i++ { a + b = c }` with `e` empty | `.ok`, no value |
  | `return int(7); a + b = c` | `.ok`, `some (i64 7)` |
  | a `ConstantTimeCompare` shape with `a + b = c` after the length guard, called with mismatched lengths | `.ok`, `some (i64 0)` |
  | `for i := 0; i < len(e); i++ { for j := 0; j <= n; j++ { a = b } }` with `e` empty | `.ok`, no value |

  The third is the one that matters: a plausible answer, from a body the
  fragment does not model, with nothing to signal it. That is the
  silent-mistranslation outcome the spec exists to prevent, so the detection
  cannot be left to evaluation.

  `containsReject` is the remedy: a decidable predicate over the whole
  statement tree, asserted ALONGSIDE a parse rather than after running it.
  `Tests/Rejection.lean` pins all four positions with it.

  **What this is and is not.** It is a check a caller must choose to run — it
  does not change what `evalStmts` accepts. The derivation should assert
  `containsReject ast = false` next to each embedded body, because a body
  whose unreachable corner is out of fragment is not a faithful embedding even
  where the reachable part agrees with Go. -/

mutual

/-- Does this statement contain a `rejectStmt`, at any depth? Recurses into
    `forCount` bodies, which is where an unreachable refusal most easily
    hides. -/
def containsReject : GoStmt → Bool
  | .forCount _ _ body => containsRejectList body
  | .ifElse _ t e => containsRejectList t || containsRejectList e
  | .forCond _ body => containsRejectList body
  | s => s == rejectStmt

/-- `containsReject` over a statement list. -/
def containsRejectList : List GoStmt → Bool
  | [] => false
  | s :: rest => containsReject s || containsRejectList rest

end

end Go
