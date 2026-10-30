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
    spells and which `Go.lower` refuses (`construct = "define"`). The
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
    one against the gate's fixed theorem list. -/
class NotSelector (x : SExpr) : Type where

instance (n : Nat) : NotSelector (.lit n) := ⟨⟩
instance (x : String) : NotSelector (.ident x) := ⟨⟩
instance (f : SExpr) (args : List SExpr) : NotSelector (.call f args) := ⟨⟩
instance (s i : SExpr) : NotSelector (.index s i) := ⟨⟩
instance (op : String) (e : SExpr) : NotSelector (.unop op e) := ⟨⟩
instance (op : String) (l r : SExpr) : NotSelector (.binop op l r) := ⟨⟩
instance (t : Option SType) (es : List (Option SExpr × SExpr)) :
    NotSelector (.composite t es) := ⟨⟩
instance (e : SExpr) : NotSelector (.addrOf e) := ⟨⟩
instance (t : SType) : NotSelector (.typeExpr t) := ⟨⟩

/-- `x = e`. Total: the surface `assign` takes `SExpr` targets, and `lower`
    accepts only a name or `x[i]` there. A selector target (`c.f = e`) is
    ordinary Go and parses; `lower` refuses it. -/
def mkAssign (x e : SExpr) : List SStmt := [.assign [x] [e]]

/-- `x := e`, when `x` really is an identifier. A selector does not reach
    here (`NotSelector`); any other non-name gives `rejectStmt`. -/
def mkDefine (x e : SExpr) [NotSelector x] : List SStmt :=
  match x with
  | .ident x => [.define [x] [e]]
  | _ => [rejectStmt]

/-- `x op= e`, with `op` Go's spelling (`"|="`). Total: `lower` accepts only a
    name as the target. -/
def mkCompound (op : String) (x e : SExpr) : List SStmt := [.compound op x e]

/-- One of the seven basic type names `var x T` admits today. Task 5 widens
    the `var` types; until then any other type gives `rejectStmt`. -/
def varBasicType? : String → Option SType
  | "byte" => some (.basic "byte")
  | "uint8" => some (.basic "uint8")
  | "uint32" => some (.basic "uint32")
  | "uint64" => some (.basic "uint64")
  | "int32" => some (.basic "int32")
  | "int64" => some (.basic "int64")
  | "int" => some (.basic "int")
  | _ => none

/-- `var x T`, when `x` really is an identifier and `T` one of the seven basic
    type names. The type is parsed as an expression: since Ruling P2 the type
    names are ordinary identifiers, not atoms, so that `uint32(e)` can be an
    ordinary call. A selector name does not reach here (`NotSelector`); any
    other shape gives `rejectStmt`. -/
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
  such a list in its delimited argument slot. `ToArgs` is what lets one slot
  take both: the comma rule and the call rule leave the operand types open,
  and DSLean resolves the instance once the blanks are filled. A statement
  list, or anything else that is neither an expression nor an argument list,
  has no instance and fails to elaborate.

  The parenthesis rule passes an `SExpr` through and nothing else, so a
  parenthesised list (`f((a, b))`, which go/parser refuses) cannot flatten
  into an argument list. -/

/-- One expression, or an argument list built by the comma rule. -/
class ToArgs (α : Type) where
  toArgs : α → List SExpr

instance : ToArgs SExpr := ⟨fun e => [e]⟩
instance : ToArgs (List SExpr) := ⟨id⟩

/-- The comma rule's target: the arguments of `a`, then those of `b`. -/
def argsAppend {α β : Type} [ToArgs α] [ToArgs β] (a : α) (b : β) : List SExpr :=
  ToArgs.toArgs a ++ ToArgs.toArgs b

/-- An argument list closed by a trailing comma, `f(a, b,)`, as gofmt writes a
    call whose `)` sits on its own line. Its own type, with no `ToArgs`
    instance, so that nothing but the call rule accepts it: neither comma rule
    takes it as an operand, which keeps `f(a,,)` and `f(a,, b)` (both refused
    by go/parser) from parsing. -/
structure TrailingArgs where
  args : List SExpr

/-- The trailing-comma rule's target. -/
def argsTrailing {α : Type} [ToArgs α] (a : α) : TrailingArgs := ⟨ToArgs.toArgs a⟩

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

/-- `for init ; cond ; post++ { body }` as a `forCount`, if and only if it
    really is the counted loop: `init` is `i := 0`, `cond` is `i < bound` for
    that same `i`, and `post` is that same `i`. Otherwise
    `Surface.rejectStmt`.

    The `.lit 0` test is on the UNTYPED literal, which is what `0` parses to —
    Go's `i := 0` gives `i` the type of `len(x)` (`int`) by inference, and
    `forCount` binds the counter as `GoValue.i64` for exactly that reason
    (Task 6's hand-off 1). A typed `i := int(0)` is therefore NOT this loop
    and is refused; `constant_time.go` writes the untyped form. -/
def Surface.mkForCount (init : List Surface.SStmt) (cnd : Surface.SExpr)
    (post : Surface.SExpr) (body : List Surface.SStmt) : List Surface.SStmt :=
  match init, cnd, post with
  | [.define [i] [.lit 0]], .binop "<" (.ident j) bound, .ident k =>
      if i == j && i == k then [.forCount i bound body] else [Surface.rejectStmt]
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
