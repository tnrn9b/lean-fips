/-
  Go/StmtBuilders.lean — the functions the statement rules in `Go/Grammar.lean`
  target, instead of targeting `GoStmt` constructors directly.

  Split out of `Grammar.lean` in Task 8's fix round so the grammar file holds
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

  **What Task 4 added.** The expression builders the call, comma and selector
  rules target (`Surface.ToArgs`, `Surface.argsAppend`, `Surface.selName`),
  and `Surface.NotSelector`, which the `:=` and `var` rules demand of their
  name so that a selector there fails to parse. `mkVarDecl` now takes the
  type as a parsed identifier, because the type names stopped being atoms
  (Ruling P2).

  **What Task 5 added.** The blank identifier (`Blank`) and the target lists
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
     without benefit. Recorded in NOTES.md in case a later task needs it.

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
    state it is evaluated in. `Tests/SemanticsStmt.lean` pins that (Task 6)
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
    the Task 5 review it was reported as `"define"`). The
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

    Since Phase 1, Task 5, the operand's type is implicit, so that the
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

/-- `x op= e`, with `op` Go's spelling (`"|="`). Total: `lower` accepts only a
    name as the target. -/
def mkCompound (op : String) (x e : SExpr) : List SStmt := [.compound op x e]

/-- A predeclared basic type name `var x T` admits: `bool` and the thirteen
    predeclared integer type names (`byte` and `rune` are aliases of `uint8`
    and `int32`, kept distinct as written, as `Go/Syntax.lean` keeps `byte`
    and `uint8`). `string`, the floating-point and the complex types are not
    admitted, and give `rejectStmt` like any other type. Each is
    `SType.basic`, the representation `go-oracle asts` prints. `Go.lower`
    accepts the seven of today's `GoType` and refuses the others by name
    ("type bool (want one of the seven basic types)"). Array, pointer and
    named types are Task 6's; until then any other type gives
    `rejectStmt`. -/
def varBasicType? : String → Option SType
  | "byte" => some (.basic "byte")
  | "uint8" => some (.basic "uint8")
  | "uint16" => some (.basic "uint16")
  | "uint32" => some (.basic "uint32")
  | "uint64" => some (.basic "uint64")
  | "uint" => some (.basic "uint")
  | "uintptr" => some (.basic "uintptr")
  | "int8" => some (.basic "int8")
  | "int16" => some (.basic "int16")
  | "int32" => some (.basic "int32")
  | "int64" => some (.basic "int64")
  | "int" => some (.basic "int")
  | "rune" => some (.basic "rune")
  | "bool" => some (.basic "bool")
  | _ => none

/-- `var x T`, when `x` really is an identifier and `T` a basic type name
    (`varBasicType?`). The type is parsed as an expression: since Ruling P2
    the type names are ordinary identifiers, not atoms, so that `uint32(e)`
    can be an ordinary call. A selector name does not reach here
    (`NotSelector`), nor does `_` (a `Blank`, not an `SExpr`); any other
    shape gives `rejectStmt`. -/
def mkVarDecl (x t : SExpr) [NotSelector x] : List SStmt :=
  match x, t with
  | .ident x, .ident n =>
      match varBasicType? n with
      | some ty => [.varDecl x ty]
      | none => [rejectStmt]
  | _, _ => [rejectStmt]

/-! # Expression builders (Phase 1, Task 4)

  **Argument lists.** DSLean has one category per language, so a call's
  arguments cannot be a category of their own. The comma rule `a "," b`
  builds the list instead, and the call rule takes either one expression or
  such a list in its delimited argument slot. `CallArgs` is what lets one
  slot take both: the comma rule and the call rule leave the operand types
  open, and DSLean resolves the instance once the blanks are filled. A
  statement list, or anything else that is neither an expression nor an
  argument list, has no instance and fails to elaborate.

  Since Task 5 the same comma also builds target lists holding `_`
  (`Blank`, `Targets`), and which list it builds is decided by type
  (`ArgsJoin`); see the table under "Statement builders over lists".

  The parenthesis rule passes an `SExpr` through and nothing else, so a
  parenthesised list (`f((a, b))`, which go/parser refuses) cannot flatten
  into an argument list. -/

/-- **The blank identifier `_`** (Ruling P4), as the grammar's `"_"` rule
    produces it: its own type, not an `SExpr`, so that it is accepted where a
    rule asks for a target and nowhere else. No expression rule, no `ValueArgs`
    slot and no `var` name takes a `Blank`, so `_` as a value, an argument, a
    result or a `var` name fails to elaborate. In a target list it becomes
    `ident "_"`, which `go-oracle asts` prints the same way. -/
structure Blank where

/-- The `"_"` rule's target. -/
def blank : Blank := {}

/-- A comma-separated list holding at least one `_`, as the comma rule builds
    it (Phase 1, Task 5). `named` records whether the list also holds a
    non-blank item, so that a define needing a new name can tell `a, _` from
    `_, _` by type. Each `_` is held as `ident "_"`. There is no `ValueArgs`
    or `CallArgs` instance, so such a list is a target list and nothing
    else. -/
structure Targets (named : Bool) where
  ts : List SExpr

/-- An item or a list of the comma rule: one expression, `_`, an argument
    list, or a list holding `_`. What the comma rule accepts as an operand;
    what it builds is decided by `ArgsJoin`. A statement list, a
    `TrailingArgs`, or anything else has no instance and fails to
    elaborate. -/
class ToArgs (α : Type) where
  toArgs : α → List SExpr

instance : ToArgs SExpr := ⟨fun e => [e]⟩
instance : ToArgs (List SExpr) := ⟨id⟩
instance : ToArgs Blank := ⟨fun _ => [.ident "_"]⟩
instance (n : Bool) : ToArgs (Targets n) := ⟨Targets.ts⟩

/-- What the comma rule builds from its operand types: an argument list
    (`List SExpr`) when neither side holds `_`, otherwise `Targets`, with
    `named` true once any non-blank item is present. The right operand is
    always one item, because the comma associates to the left and the
    parenthesis rule passes only an `SExpr` through. -/
class ArgsJoin (α β : Type) (γ : outParam Type) where
  join : List SExpr → γ

instance : ArgsJoin SExpr SExpr (List SExpr) := ⟨id⟩
instance : ArgsJoin (List SExpr) SExpr (List SExpr) := ⟨id⟩
instance : ArgsJoin SExpr Blank (Targets true) := ⟨Targets.mk⟩
instance : ArgsJoin (List SExpr) Blank (Targets true) := ⟨Targets.mk⟩
instance : ArgsJoin Blank SExpr (Targets true) := ⟨Targets.mk⟩
instance : ArgsJoin Blank Blank (Targets false) := ⟨Targets.mk⟩
instance (n : Bool) : ArgsJoin (Targets n) SExpr (Targets true) := ⟨Targets.mk⟩
instance (n : Bool) : ArgsJoin (Targets n) Blank (Targets n) := ⟨Targets.mk⟩

/-- The comma rule's target: the items of `a`, then those of `b`, as an
    argument list or a target list (`ArgsJoin`). `ToArgs` is demanded of each
    operand before the join, so an operand the comma cannot take at all is
    reported as a missing `ToArgs` instance. -/
def argsAppend {α β γ : Type} [ToArgs α] [ToArgs β] [h : ArgsJoin α β γ] (a : α) (b : β) : γ :=
  h.join (ToArgs.toArgs a ++ ToArgs.toArgs b)

/-- Values: one expression or an argument list, never a list holding `_`.
    What a `return`, a guarded `return`, the right-hand side of `=` and `:=`,
    and a trailing-comma argument list accept. -/
class ValueArgs (α : Type) where
  values : α → List SExpr

instance : ValueArgs SExpr := ⟨fun e => [e]⟩
instance : ValueArgs (List SExpr) := ⟨id⟩

/-- An argument list closed by a trailing comma, `f(a, b,)`, as gofmt writes a
    call whose `)` sits on its own line. Its own type, with no `ToArgs`
    instance, so that nothing but the call rule accepts it: neither comma rule
    takes it as an operand, which keeps `f(a,,)` and `f(a,, b)` (both refused
    by go/parser) from parsing. -/
structure TrailingArgs where
  args : List SExpr

/-- The trailing-comma rule's target. `ToArgs` first, as for `argsAppend`,
    then `ValueArgs`, so that `f(a, _,)` fails as `f(a, _)` does. -/
def argsTrailing {α : Type} [ToArgs α] [ValueArgs α] (a : α) : TrailingArgs :=
  ⟨ValueArgs.values a⟩

/-- What the call rule's argument slot takes: one expression, an argument
    list, or an argument list closed by a trailing comma. -/
class CallArgs (α : Type) where
  callArgs : α → List SExpr

instance : CallArgs SExpr := ⟨fun e => [e]⟩
instance : CallArgs (List SExpr) := ⟨id⟩
instance : CallArgs TrailingArgs := ⟨TrailingArgs.args⟩

/-- **Selector names.** The selector rule `e "." f` parses its field as an
    expression, because DSLean has no identifier slot that yields a string.
    `SelName f` exists only when `f` is an identifier, so a field that is not
    one (`x . 1`, `x . (a + b)`) fails to elaborate rather than being read as
    a selector.

    **One limitation.** The parenthesis rule leaves no trace, so `x . (T)`,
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

/-- The selector rule's field name. See `SelName`. -/
def selName (f : SExpr) [h : SelName f] : String := h.name

/-! # Statement builders over lists (Phase 1, Task 5)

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
  | `=` target | `ToArgs` | yes | yes | yes | yes |
  | `:=` names | `DefineNames` | yes | yes | no | only with a name |
  | values, results | `ValueArgs` | yes | yes | no | no |

  A slot without an instance fails to elaborate, which `fromExternal`
  reports as a failed parse. -/

/-- `x = e`, for any number of targets and values. Total: `lower` accepts only
    one name or `x[i]` and one value. A selector target (`c.f = e`) is
    ordinary Go and parses; `lower` refuses it, as it refuses `_ = e`
    (the evaluated tree has no discard). -/
def mkAssign {α β : Type} [ToArgs α] [ValueArgs β] (x : α) (e : β) : List SStmt :=
  [.assign (ToArgs.toArgs x) (ValueArgs.values e)]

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
  | _ => [rejectStmt]

instance : ToStmts (List SStmt) := ⟨id⟩
instance : ToStmts SExpr := ⟨exprStmts⟩

/-- A call used where a statement list is expected, as a whole input. -/
instance (f : SExpr) (args : List SExpr) : CoeDep SExpr (.call f args) (List SStmt) :=
  ⟨[.exprStmt (.call f args)]⟩

/-- The sequencing rule's target: the statements of `a`, then those of `b`.
    For two statement lists this is the append the rule targeted until
    Task 5. -/
def seq {α β : Type} [ToStmts α] [ToStmts β] (a : α) (b : β) : List SStmt :=
  ToStmts.toStmts a ++ ToStmts.toStmts b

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
  `Surface.mkForCount` checks them. Anything that is not the counted loop
  becomes `Surface.rejectStmt`, which `lower` refuses wherever it sits.

  **Why a refusal rather than an approximation.** `for i := 0; i <= n; i++`
  runs one more iteration than `forCount` models and `for i := 0; i < n; i--`
  does not terminate where `forCount` does. Reading either as `forCount`
  would be a silent disagreement with Go on an accepted program, which is the
  one outcome the fragment must never produce. `Tests/Rejection.lean` pins
  every near-miss header. -/

/-- `for init ; cond ; post { body }` as a `forCount`, if and only if it
    really is the counted loop: `init` is `i := 0`, `cond` is `i < bound` for
    that same `i`, and `post` is `i++` for that same `i`. Otherwise
    `Surface.rejectStmt`.

    Since Phase 1, Task 5, the post clause is a statement, parsed by the
    increment rule like any other `x++`, and checked here; until then the
    rule named `"++"` itself and took the post variable as an expression.
    The two cannot coexist: the post slot is delimited, so it would take
    `i++` whole as a statement and then fail at the `"++"` the old rule still
    wanted. So `i--` and `i += 2` in the post position now parse and are
    refused here, where they were refused by the parser. The body is a
    statement list or an expression (`ToStmts`).

    The `.lit 0` test is on the UNTYPED literal, which is what `0` parses to —
    Go's `i := 0` gives `i` the type of `len(x)` (`int`) by inference, and
    `forCount` binds the counter as `GoValue.i64` for exactly that reason
    (Task 6's hand-off 1). A typed `i := int(0)` is therefore NOT this loop
    and is refused; `constant_time.go` writes the untyped form. -/
def Surface.mkForCount {β : Type} (init : List Surface.SStmt) (cnd : Surface.SExpr)
    (post : List Surface.SStmt) (body : β) [hb : Surface.ToStmts β] :
    List Surface.SStmt :=
  match init, cnd, post with
  | [.define [i] [.lit 0]], .binop "<" (.ident j) bound, [.incDec (.ident k) true] =>
      if i == j && i == k then [.forCount i bound (hb.toStmts body)] else [Surface.rejectStmt]
  | _, _, _ => [Surface.rejectStmt]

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
  does not change what `evalStmts` accepts. Task 9 should assert
  `containsReject ast = false` next to each embedded body, because a body
  whose unreachable corner is out of fragment is not a faithful embedding even
  where the reachable part agrees with Go. -/

mutual

/-- Does this statement contain a `rejectStmt`, at any depth? Recurses into
    `forCount` bodies, which is where an unreachable refusal most easily
    hides. -/
def containsReject : GoStmt → Bool
  | .forCount _ _ body => containsRejectList body
  | s => s == rejectStmt

/-- `containsReject` over a statement list. -/
def containsRejectList : List GoStmt → Bool
  | [] => false
  | s :: rest => containsReject s || containsRejectList rest

end

end Go
