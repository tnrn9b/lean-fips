/-
  Go/Grammar.lean — the DSLean rule table mapping Go concrete syntax to the
  surface tree in `Go/Surface.lean`.

  These rules are a PARSER and nothing else. They map concrete syntax to
  surface constructors; they give no meaning to anything. `Go.lower`
  (`Go/Lower.lean`) translates the surface tree onto the evaluated forms of
  `Go/Syntax.lean`, refusing what those forms cannot express, and
  `Go.evalExpr` (`Go/Semantics.lean`) is what assigns meaning. Both are
  deliberately partial, so a string can parse into a well-formed tree that
  `lower` refuses or that evaluates to `none`. Keeping the layers separate is
  what lets them refuse out-of-fragment code instead of the grammar guessing
  at it.

  **Retargeted in Phase 1.** The rules below produced `GoExpr`/`GoStmt`
  directly until the surface tree existed. Coverage is unchanged: every rule
  still matches the same text and `lower` maps its surface result back to the
  constructor it used to produce. Notes below that name `GoExpr`
  constructors describe what a parse lowers to. Conversions, `len` and `min`
  now produce calls of the identifier, `call (ident "uint32") [e]`, as
  go/parser reads them, and operators are carried as Go's spellings.

  The statement fragment extends this file. The sections below are
  ordered so that addition is additive: the precedence ladder is stated once,
  in `Precedence`, and the statement rules will sit in their own section after
  the expression rules rather than interleaved with them.
-/
import DSLean
import GoFips140Lean.Go.Syntax
import GoFips140Lean.Go.StmtBuilders

/-! ## Why this file declares `go` at the top level

  `external go where` is NOT inside `namespace Go`, and must not be moved into
  one. `initializeExternalCategory` elaborates `declare_syntax_cat go` in
  whatever namespace is open, so inside `namespace Go` the parser category
  becomes `Go.go`, while `declareExternal` and `parseExternal` are both handed
  `name.getId`, which is the bare `go`. The two never meet and every input
  fails to parse — including from inside the namespace itself. Measured: the
  same rule table that parses `x - 1` at the top level reports
  "Syntax error in input: unexpected trailing characters - 1" when wrapped in
  `namespace Go`.

  So the category name `go` is global, which is also what the grammar's later statement forms want:
  they write `fromExternal go "..."` without qualification. The AST
  constructors in the targets are written out as `Go.GoExpr.…` rather than
  relying on an `open`, so each rule names its target unambiguously. -/
namespace Go

/-! # Precedence

  **Go's binary precedence is not Lean's, and not C's.** The Go spec
  ("Operators", go1.24 spec) gives five binary levels, highest first:

  | level | operators        |
  |-------|------------------|
  | 5     | `*  /  %  <<  >>  &  &^` |
  | 4     | `+  -  |  ^`     |
  | 3     | `==  !=  <  <=  >  >=` |
  | 2     | `&&`             |
  | 1     | `\|\|`           |

  Two consequences are worth naming because they are where a C or Lean
  intuition gives the wrong tree:

  * `&` binds TIGHTER than `+`. In C, `&` is looser than every arithmetic
    operator, so `a + b & c` is `(a + b) & c` in C and `a + (b & c)` in Go.
  * `|` and `^` sit at the SAME level as `+` and `-`, not below them. So
    `a + b | c` is `(a + b) | c` — left-associatively, by the level rule, not
    because `+` outranks `|`.

  Unary `^` (bitwise NOT), `-`, `!` (logical NOT) and `&` (address-of) bind
  tighter than every binary operator. Calls `f(…)` (a conversion `T(e)`,
  `len(x)` and `min(a, b)` among them), indexing `x[i]` and selectors `x.f`
  are primaries and bind tightest of all.

  The ladder is encoded as `(precedence := k)` on each rule, NOT by
  declaration order — declaration order carries no precedence in DSLean. The
  `k` values below are spaced by two. Every Go level has rules since Phase 1,
  Phase 1: `&&`, `||`, `/` and `%` parse, as go/parser reads them, and
  `Go.lower` refuses them, since `GoBinOp` has none of them.

  Spacing by two is HEADROOM, NOT NECESSITY. Spacing by one was tried and the
  whole of `Tests/GrammarExpr.lean` passes at levels 0/1/2/3/4/5/6, so nothing
  here depends on the gap. The mechanism is why: a rule declared at `k` gets
  node precedence `60 + k` and requires `61 + k` of its right operand, so a
  looser operator at `j < k` can never satisfy it at ANY spacing.

  **The ladder moved up by two in Phase 1.** Until then `||` was named at rung
  0 and vacant, and `stmtLevel` shared rung 0 with it. An occupied `||` cannot
  sit there: a statement rule demands `61 + stmtLevel` = 61 of its right
  operand, so the loosest expression must have a node of at least 61, that
  is a rung of at least 1 (constraint 1 below). So `||` is at 2, and every
  level above it moved up by two; no rule's relative order changed. -/
namespace Precedence

/-- Go level 1, `||`. At 2, not 0: rung 0 is `stmtLevel`, and every
    expression must sit strictly above it (see the statement rungs below). -/
def orOrLevel : Nat := 2
/-- Go level 2, `&&`. -/
def andAndLevel : Nat := 4
/-- Go level 3, the comparisons. -/
def cmpLevel : Nat := 6
/-- Go level 4, `+ - | ^`. -/
def addLevel : Nat := 8
/-- Go level 5, `* / % << >> & &^`. -/
def mulLevel : Nat := 10
/-- Unary `^`, `-`, `!` and `&`: tighter than every binary operator. -/
def unaryLevel : Nat := 12
/-- Calls `f(…)`, indexing `x[i]` and selectors `x.f`: primaries, tightest. -/
def primaryLevel : Nat := 14
/-- The comma that separates call arguments: above the statements, below
    every expression; see "Calls and the argument comma" below. -/
def argLevel : Int := 1
/-- Type operands (Phase 1): the element type of `[N]T` and `[]T`,
    the `T` of `*T`, and both operands of `var x T`. Above `primaryLevel`, so
    such a slot takes a primary but no trailing rule: `[2]uint64{1, 2}` is a
    literal of type `[2]uint64`, not an array of type `uint64{1, 2}`, and in
    `var x [4]uint64` and `var p *T` the name is `x` and `p`, not the index
    `x[4]` or the product `p * T`. See "Types and composite literals" below. -/
def typeLevel : Int := 16

/-! ### The statement rungs

  **Statements sit at the BOTTOM of the ladder, not above it.** That is the
  opposite of the obvious guess and it took measuring to find, so the
  reasoning is written out.

  `ExternalEquivalenceOptions.precedence` is an `Int`, so a level may be
  negative. A rule declared at `k` gets node precedence `60 + k` and demands
  `61 + k` of its right operand and `60 + k` of its left; a DELIMITED slot —
  one with an atom on each side — instead takes a flat 60 (DSLean changes 1
  and 2; see NOTES.md). Three constraints follow, and `stmtLevel = 0`,
  `seqLevel = -1` is the only pair that meets all three.

  **1. `stmtLevel` must be at or below 0, so an operand slot takes a whole
  expression.** At `k` a statement rule demands `61 + k` of its right
  operand; the expression rules run from `orOrLevel = 2` (node 62) up to
  `primaryLevel = 14` (node 74), and the loosest of them is 62. (In Phase 1
  they ran from `cmpLevel = 4`, node 64, to 72; the measurement below is from
  then.) Measured with
  statements ABOVE the ladder at 14: the demand is 75, nothing supplies it,
  and `a = q ^ r` fails with "Type mismatch when filling in blank 'a' … got
  mkAssign (GoExpr.var "a") (GoExpr.var "q")" — the slot took the bare `a`,
  the `^ r` fell to the sequencing rule, and that tried to append a `GoExpr`
  to a `List GoStmt`. Every compound right-hand side in `constant_time.go`
  hits this.

  **2. `stmtLevel` must be at least 0, because the `for` init slot is
  delimited.** `"for" init ";" cnd ";" post "{" body "}"` has an atom on
  each side of `init`, so that slot takes the flat 60 and will not accept a
  node below it. Measured at `stmtLevel = -1` (when the rule still ended
  `post "++" "{"`): a statement rule's node is 59, the init slot refuses it,
  and the whole loop fails with "expected ';'". The two constraints together
  pin `stmtLevel = 0` exactly — there is no slack. Since Phase 1 the
  post clause is a statement too, in a slot just as delimited, so the
  constraint holds for both slots.

  **3. `seqLevel` must be strictly below 0.** Two reasons, both measured:
  below `stmtLevel`, or the sequencing rule's own operands demand what a
  statement rule cannot supply and a two-statement list fails; and below the
  delimited floor of 60, or the sequencing rule can fill the middle slot of
  `"var" x "byte"` — at `seqLevel = 0` that gives `var v byte` the reading
  "`var`, then the sequence `v byte`", which then wants the `byte`
  conversion's open paren and fails with "unexpected end of input; expected
  '('". At −1 the sequencing node is 59, below the floor, and both go away.
  (Since Phase 1 the `var` rule is `"var" x t`, whose `x` is not delimited and
  demands 61, so that particular case no longer arises; the floor still
  matters for every other delimited slot. The `for` body is the one slot
  that takes a sequence anyway, through the block-body slot below.)

  Sequencing being the loosest rule in the table is also what makes a
  statement list parse FLAT rather than right-nested.

  ### Loop bodies: the block-body slot (Phase 1)

  Constraint 3 puts the sequencing node at 59, BELOW the delimited floor of
  60, and the `for` rule's body slot is delimited (`"{" body "}"`). Until
  Phase 1 that slot therefore refused the sequencing node, for the
  same reason `"var" x "byte"`'s middle slot must, and **a loop body held
  exactly one statement**. No renumbering fixes that: constraint 3 needs
  sequencing below 60, the body needs it at or above 60. Measured then across
  (0,−1), (1,−1), (0,−2), (1,−2), (2,−1), which all give exactly that
  failure, and (0,0), (1,0), (2,0), (2,1), (4,0), which trade it for 31 or 45
  failures including the real bodies; `(rightAssociative := true)` on the
  sequencing rule changes nothing.

  **The change** is DSLean change 10 (`-- GOFIPS`, NOTES.md, "The block-body
  slot"). The `for` rule carries `(blockBody := true)`, and its body slot is
  parsed as

      atomic(body:0 lookahead("}")) <|> body:60

  The first alternative parses the body at precedence 0, which admits the
  sequencing node, and is kept only if the next token is the closing `}`.
  Otherwise `atomic` resets the position and the second alternative is the
  slot exactly as it was. The fallback is needed: with `body:0` alone the
  trailing-separator refusal `for … { v = q; }` changes its message from
  "expected '}'" to "expected go" (the sequencing rule takes the `;` and
  fails at `}` wanting a statement; measured again on the final rule set).
  A body is still `;`-separated (constraint 1 of `Tests/GrammarStmt.lean`),
  and the empty body `{ }` and a newline-separated body are still refused,
  with their old messages; `Tests/Rejection.lean` pins all three.

  **Why no previously accepted tree changes.** Re-derived against the final
  rule set (Phase 1, the expression and statement rules included).

  1. *Node precedences.* Every LEADING rule has node precedence 1024
     (DSLean's `declareExternalSyntax`), whatever its `(precedence := k)`,
     so a leading rule passes the precedence check at 0 and at 60 alike.
     Every TRAILING rule has node precedence `60 + k`. The trailing rules
     and their nodes: `||` 62; `&&` 64; the six comparisons 66;
     `+ - | ^` 68; `* / % << >> & &^` 70; `s "[" i "]"`, `x "." f`,
     `f "(" ")"`, `f "(" args ")"`, `t "{" "}"` and `t "{" es "}"` 74; the
     argument comma `a "," b` and the trailing comma `a ","` 61 (`argLevel`,
     Phase 1); the keyed element `k ":" v` 62; `x ":=" e`, `x "=" e`,
     `x "++"`, `x "~-~"`, `s "[" i "]" "=" e` and the nine compound
     assignments 60; and the sequencing rule `a ";" b`, 59. `typeLevel`
     (16) is used only by leading rules (`"[" n "]" t`, `"[" "]" t`,
     `"var" x t`, `"," y t`). **The sequencing rule is the only rule below
     the delimited floor of 60**, so lowering the slot's precedence from 60
     to 0 admits exactly one more candidate in the slot's trailing loop.
  2. *Its first token.* After its left operand the sequencing rule reads
     `;`, and no other trailing rule starts with `;` (the `for` rule's `;`s
     are inside a leading rule). So in the slot's trailing loop, `body:0`
     and `body:60` try the same successful candidates at every token except
     a `;`.
  3. *An accepted input.* If `body:60` parsed the slot and the rule then
     read its `}`, the loop stopped at that `}` and, at every step before,
     the current token was not `;` (at 60 a `;` stops the loop, and the rule
     would then have failed wanting `}`). So `body:0` makes the same steps,
     builds the same tree, stops at the same `}`, the lookahead succeeds,
     and the first alternative returns that tree. The forbidden-token
     wrapper the slot had (`withoutForbidden`, a bracket pair) is on both
     alternatives, since the block-body pass runs after
     `addForbiddenScopes`; `atomic`, `lookahead` and `<|>` add no node.
  4. *What is added.* An input the first alternative accepts and the old
     slot did not has at least one sequencing node at the slot's top level,
     ending right before `}`. Its items are the sequencing rule's operands
     (left 59, right 60): each is what a one-statement body accepted. So the
     new language is `;`-separated sequences of old bodies, before a `}`.
     Every other input reaches the old slot, from the same position, and
     parses or fails as before. When both alternatives fail at the slot's
     first token they fail with the same leading parsers on the same token,
     so the merged message is the old one (`{ }` still gives "expected go").

  **The `"{" x "}"` slots of the table.** Five category slots sit between
  the atoms `{` and `}`: the `for` body; the element list `es` of the
  trailing composite `t "{" es "}"`, of the leading `"[" n "]" t "{" es "}"`
  and `"[" "]" t "{" es "}"`, and of the elided `"{" es "}"`. (The
  `if` rules' `"{" "return" e "}"` slot has `return` before it, and
  `t "{" "}"` and its kin have no slot.) Only the `for` rule opts in.
  **The composite braces are deliberately excluded.** An element list is not
  a statement list. Measured with the change applied to all five slots: no
  accepted tree changed and no existing test failed, but every input
  measured with a `;` inside composite braces, namely `x = T{a; b}`,
  `x = T{a = 1; b = 2}`, `x = []T{a; b}`, `x = [2]T{a; b}`,
  `x = T{{a; b}}`, `x = T{{a = 1; b = 2}}`, `x = T{f(); g()}` and
  `{ a = b; c = d }` (the same list as NOTES.md, change 10), moved from
  the parse failure "expected '}'" to an
  elaboration failure ("failed to synthesize Go.Surface.ElemItems (List
  Go.Surface.SStmt)"). That widens what the composite braces parse, so the
  change is opt-in per rule and `Tests/Rejection.lean` pins the old
  messages. A future rule below 60, or a future `"{" x "}"` rule given
  `blockBody`, must re-check items 1 and 2. They were re-checked when the
  range loop's body took the option: the rules added with it (`range e`,
  the slice expressions, `break`, `continue`, `if c { break }`) are leading
  rules or trailing rules at `primaryLevel`, so the sequencing rule is still
  the only rule below 60 and no trailing rule starts with `;`.

  **`||` and `stmtLevel`.** Until Phase 1, `stmtLevel = 0` shared its rung
  with the vacant `||`. Phase 1 gave `||` rules, and with them its own rung,
  2: constraint 1 forbids any expression at rung 0. The three constraints
  were re-checked with the moved ladder; `lake test` passes unchanged.

  ### Calls and the argument comma

  DSLean has one category per language, so a call's arguments are built by a
  comma rule, `a "," b`, and the call rule `f "(" args ")"` takes one
  expression or such a list in its argument slot (`Go.Surface.ToArgs`). The
  comma sits at `argLevel = 1`, between the statements and `||`:

  * **At least 0.** The argument slot is delimited, so it takes the flat 60
    and refuses a node below it; the comma's node is `60 + argLevel`.
  * **At most `orOrLevel - 1` = 1.** The comma's right operand demands
    `61 + argLevel`, and must accept the loosest expression, `||` at node 62,
    so that `f(a, b || c)` parses.
  * **1, not 0. Measured.** At 0 the comma's left operand demands 60 and so
    accepts a statement: `return a, b` parses as `(return a), b` and fails
    only in elaboration, with "failed to synthesize ToArgs (List SStmt)". At
    1 the left operand demands 61, which no statement supplies, and the comma
    node (61) is what a statement's right operand accepts: `return a, b`
    reaches the `return` rule with the list `a, b` as its operand, which is
    the shape the multi-result `return` wants; today it fails there,
    "Type mismatch when filling in blank 'e'". `lake test` passes at both.

  A statement in an argument slot, `f(x = 1)`, reaches the call rule as a
  statement list, which has no `ToArgs` instance, and fails to elaborate
  (measured at both values).

  **The spike (c) failures, re-measured against these rules.** The calls
  spike needed two rungs for its two-target assignment (see
  docs/design/spikes/2026-10-29-calls.md). Both of its failures were
  re-run here with the spike's rules added temporarily (at `argLevel` 0 and
  again at 1, with the same outcome except where noted):

  * **The delimited-slot swallow** reproduces exactly. With
    `x "," y "=" e` at `stmtLevel`, `y` is delimited (flat 60), so it takes
    the whole statement `b = e` (node 60) and then wants a second `=`:
    `a, b = e` fails with "some (unexpected end of input; expected '=')".
    Calls are unaffected (`f(a, b)` and `x = f(a, b)` parse), because the
    generic comma, not this rule, reads an argument list.
  * **The argument-list failure** changes form. With the spike's
    `x "," s` (its target `[assign b e]` appended to `a`) at `stmtLevel`, the
    spike saw every call of two or more arguments fail with "expected '='".
    Against the generic comma the rule now SUCCEEDS inside an argument list,
    with `s` the plain expression `b`, consuming exactly what the comma
    consumes, so the parse is ambiguous: `f(a, b)`, `x = f(a, b)` and
    `a, b = e` all fail with "no elaborator found for external syntax of kind
    'choice'", and so does `f(a, b, c)` at `argLevel` 0 (at 1 it fails
    instead with a type mismatch on `s`).
  * **The spike's remedy still holds.** The same rule at −1 (node 59, below
    the argument slot's floor) with `seqLevel` at −2 (so the sequencing
    rule's right operand, 60, still accepts that node 59): `a, b = e`,
    `f(a, b)`, `f(a, b, c)`, `x = 1; a, b = f(c, d)` and `var v byte; v = 1`
    all parse to the intended trees. So the multi-value rules need a
    rung below the argument floor, as the spike found, and this note's three
    constraints re-checked with `seqLevel` at −2.

  **What was done instead.** It added no multi-value rule at all, so
  neither failure arises and no rung moved. The comma node (61) already
  satisfies the left operand of `x "=" e` and `x ":=" e` (60) and their
  right operand (61), so `a, b = c, d` reaches the single-value rules with a
  list on each side, and their builders take one item or a list by type
  class (see "Statement builders over lists" in `Go/StmtBuilders.lean`).
  `stmtLevel` stays 0, `seqLevel` stays −1, `argLevel` stays 1. -/

/-- Statements: 0, the lowest rung the delimited `for` init slot accepts and
    the highest at which an operand slot still takes a whole expression.
    Pinned exactly by those two constraints; see the note above. -/
def stmtLevel : Int := 0
/-- Statement sequencing: below `stmtLevel` and below the delimited-slot
    floor of 60. The loosest rule in the table. -/
def seqLevel : Int := -1

/-! ### The declaration categories' rungs

  `go_sig`, `go_typedecl` and `go_package` are categories of their own (see
  "The declaration categories" at the end of this file), so their rungs are
  independent of the ladder above; only `typeLevel` and `primaryLevel` are
  shared, for the type rules each category repeats. Each rung is forced by
  the slot it must fit.

  In `go_sig`:

  * `paramSepLevel = 0`: the parameter comma. The parameter list sits
    between `(` and `)`, a delimited slot, which takes the flat 60, so the
    comma's node must be at least 60, a rung of at least 0. Being
    right-associative, it demands 61 of its left operand and 60 of its right.
  * `paramLevel = 1`: the juxtaposition `x T`. Its node (61) must satisfy the
    comma's left operand (61), so the rung is at least 1.

  In `go_typedecl` both rungs sit BELOW the delimited floor of 60, and must:

  * `typeSepLevel = -2`, `fieldLevel = -1`: the `;` (node 58, operands 58
    and 59) and the juxtaposition `x T` of a struct field (node 59). The name
    slot of `type n "=" t` is delimited, so it takes the flat 60 and would
    take any node at or above it. Measured with the two at 0 and 1 (nodes 60
    and 61): that slot took `p256Uint1 uint64; type p256Int1 int64; …` whole,
    and a list of declarations failed with "unexpected end of input; expected
    '='". Below 60 the slot takes the name alone. The struct's braces, the
    one slot that must take a field list, carry `blockBody` (DSLean change
    10), whose first alternative parses the slot at 0, as the `for` body's
    does.
  * `typeDeclLevel = 2`: the `type` rules, and the result slot of the `func`
    rules in `go_sig`. Their undelimited slots demand `61 + 2 = 63`
    (`type n t`) or `60 + 2 = 62` (`type n "=" t` and `func … ")" r`,
    patterns interspersed with atoms), above every juxtaposition and
    separator of both categories: in `type p256Uint1 uint64` the name slot
    stops at `p256Uint1`, and in `type A = [4]uint64; type B …` the type stops
    before the `;`. -/

/-- The parameter comma of `go_sig`. -/
def paramSepLevel : Int := 0
/-- `x T` in `go_sig`: a parameter or the receiver. -/
def paramLevel : Int := 1
/-- The `;` of `go_typedecl`, between struct fields and between declarations. -/
def typeSepLevel : Int := -2
/-- `x T` in `go_typedecl`: a struct field. -/
def fieldLevel : Int := -1
/-- The `type` rules, and the `func` rules' result slot. -/
def typeDeclLevel : Int := 2

end Precedence

end Go

/-! # The `go` category

  `(numberSyntax := "go")` makes DSLean decode a numeral by Go's
  integer-literal rules (`0x_FF`, `0o17`, legacy-octal `017`, `0b1010`,
  `1_000`), refusing a spelling Go refuses (`08`); see NOTES.md, "DSLean
  changes Phase 1 needed", and `Tests/Numerals.lean`. Without it DSLean
  reads decimal digits only.

  `(lexicalSyntax := "go")` runs Go's lexical pre-scan over the input before
  Lean tokenizes it (DSLean change 8): Lean would otherwise read `--` as a
  line comment and a slash-minus pair as a block comment, silently dropping
  Go text. The scan refuses a slash-minus pair (the normalizer writes
  `a/ -b`) and rewrites Go's decrement `--` to the reserved atom spelling
  `~-~`, which a decrement rule must name; until one exists a `--` fails to
  parse. See NOTES.md and `Tests/Rejection.lean`.

  `numberCast := Go.Surface.SExpr.lit` sends a Go integer literal to
  `SExpr.lit`, and `identCast := Go.Surface.SExpr.ident` sends a Go
  identifier to `SExpr.ident` (they lower to `GoExpr.lit` and `GoExpr.var`,
  which is what the notes below call them). Both are
  needed and neither is optional:

  * Without `numberCast`, DSLean's numeral route returns a bare `Nat` and tries
    to find a `NatCast` to the ambient type. It was established earlier that a numeric
    leaf does not pick up a non-`Nat` `OfNat`/`NatCast` from context, so the
    numeral would not reach `GoExpr` at all.
  * Without `identCast`, DSLean resolves a parsed identifier as a LEAN
    identifier in the ambient local context. A Go variable name is data, not a
    reference into Lean's scope: `x` must become `GoExpr.var "x"` whatever (if
    anything) Lean has in scope under that name. `identCast` is a `-- GOFIPS`
    addition to DSLean for exactly this; see `NOTES.md`. Since Phase 1,
    Phase 1, `identCast` never receives a dotted name: Lean's tokenizer reads
    `c.f` as one identifier, and DSLean re-parses its parts through the
    selector rule below instead (also `-- GOFIPS`), so a dotted name only
    ever reaches the tree as `sel`.

  ## Negative literals, and the shapes that do NOT evaluate

  Go has no negative literal. The spec's `int_lit` is unsigned and `-5` is a
  unary expression, so these rules map `-e` to `GoExpr.neg e` and nothing else.
  That is the faithful structural map. It also means the grammar can emit
  trees that are well formed and that `evalExpr` nonetheless refuses, so the
  rule below is a CONSTRAINT ON THE GO TEXT the fragment accepts, not merely a
  note about awkward spellings.

  ### The cause, once

  `Go/Semantics.lean`'s `litLike` matches `.lit` and nothing else, so ONLY a
  node that is literally a `.lit` takes its type from a sibling operand. A
  `.neg (.lit n)` is not a `.lit`, so it never acquires a type from anywhere,
  and `evalExpr` returns `none`. This is deliberate — the fragment requires
  leaf-determined types with no inference (fail, do not
  default) — and `litLike` is not being widened.

  ### Bare negative constants: legal Go, and `none` here

  A bare `-1` as an operand is ordinary legal Go and parses fine, but does not
  evaluate, at ANY position where the constant would need a type from context:

  | text | parses to | evaluates to |
  |---|---|---|
  | `a & -1` | `bin .and (var a) (neg (lit 1))` | **`none`** |
  | `i1 + -1` | `bin .add (var i1) (neg (lit 1))` | **`none`** |
  | `min(i1, -1)` | `min2 (var i1) (neg (lit 1))` | **`none`** |
  | `s[-1]` | `index (var s) (neg (lit 1))` | **`none`** |
  | `i1 << -1` | `bin .shl (var i1) (neg (lit 1))` | **`none`** |

  (`s[-1]` and `i1 << -1` would be a run-time panic in Go anyway, which the
  fragment also models as `none`; the other three are the real limitation.)

  **The working spelling is to type the constant explicitly**, exactly as for
  the `-T(n)` case below: `a & -uint32(1)` evaluates to `some (.u32 5)`, and
  `i1 + -int64(1)` and `min(i1, -int64(1))` likewise. So a Go body that uses a
  bare negative constant is outside the fragment until either it is rewritten
  with the conversion or `litLike` is widened deliberately.

  ### `-T(n)` versus `T(-n)`

  With the constant typed, the position of the `-` still matters, because
  `evalExpr` refuses an out-of-range literal coercion BEFORE any negation
  applies:

  * `-T(n)` parses to `neg (conv T (lit n))`, which evaluates. **This is the
    spelling the fragment requires for a negative typed constant.**
  * `T(-n)` parses to `conv T (neg (lit n))`, which evaluates to `none` — the
    same `litLike` cause as above, one level in.
  * At a signed type's MINIMUM, `-T(n)` is `none` too, because `|min|` is one
    past the type's maximum and `coerceLit` rejects it before the negation.
    The minimum is still reachable, by a wider intermediate:
    `int32(-int64(2147483648))` for `int32`, and
    `-int64(9223372036854775807) - int64(1)` for `int64`.

  `Tests/GrammarExpr.lean` pins every row above by EVALUATING the parse, not
  merely by parsing it, including the refused and working spellings side by
  side. `constant_time.go` contains no bare negative literal and no negative
  typed constant — every `-` in it is binary (`^(v-1)&x`, `x32 - y32 - 1`) —
  so nothing in the current slice depends on any of this; it is pinned so a
  later slice that needs one finds the rule written down rather than a silent
  `none`.

  ## Conversion and builtin names are ordinary identifiers

  Until Phase 1, `len`, `min`, `byte`, `uint8`, `uint32`, `uint64`,
  `int32`, `int64` and `int` were declared as ATOMS, one rule per name, so
  none could be a Go variable name in text this grammar parsed. Spec
  Amendment 2 (conversions are calls) replaced those rules with the one generic call rule, and an atom is a
  keyword to Lean's scanner, so the names had to stop being atoms: `uint32(e)`
  is now a call of the identifier `uint32`, exactly as go/parser reads it, and
  `Go.lower` recognises `len`, `min` and the eight type names by identifier
  and arity. Go itself permits them as identifiers (they are predeclared, not
  keywords), and so does this grammar now. `lower`'s recognition is by name,
  not by scope: see `Tests/Rejection.lean`, "Predeclared names are ordinary
  identifiers", for what that means for a body that shadows one.

  ## `byte` and `uint8`

  Both map to the distinct `GoType.byte` and `GoType.uint8` constructors,
  because `Go/Syntax.lean` keeps them distinct in syntax as Go source text
  does. `evalExpr` treats them as one type. -/

open Go.Precedence

external go (numberCast := Go.Surface.SExpr.lit) (identCast := Go.Surface.SExpr.ident) (stringCast := Go.Surface.PanicMsg.mk) (numberSyntax := "go") (lexicalSyntax := "go") where
  -- Go level 1: `||`. Go level 2: `&&`. Both short-circuit in Go; the parse
  -- carries the operator and gives it no meaning, and `lower` refuses both,
  -- since `GoBinOp` has neither.
  a "||" b <==> Go.Surface.SExpr.binop "||" a b ; (precedence := orOrLevel)
  a "&&" b <==> Go.Surface.SExpr.binop "&&" a b ; (precedence := andAndLevel)

  -- Go level 3: comparisons. Non-associative in Go (`a < b < c` is a type
  -- error, not a parse error), so they are declared left-associative here and
  -- the type error is left to `evalExpr`, which refuses a comparison whose
  -- operand is a `bool`.
  a "==" b <==> Go.Surface.SExpr.binop "==" a b ; (precedence := cmpLevel)
  a "!=" b <==> Go.Surface.SExpr.binop "!=" a b ; (precedence := cmpLevel)
  a "<" b <==> Go.Surface.SExpr.binop "<" a b ; (precedence := cmpLevel)
  a "<=" b <==> Go.Surface.SExpr.binop "<=" a b ; (precedence := cmpLevel)
  a ">" b <==> Go.Surface.SExpr.binop ">" a b ; (precedence := cmpLevel)
  a ">=" b <==> Go.Surface.SExpr.binop ">=" a b ; (precedence := cmpLevel)

  -- Go level 4: `+ - | ^`. Note `|` and `^` are HERE, with `+`, not below it.
  a "+" b <==> Go.Surface.SExpr.binop "+" a b ; (precedence := addLevel)
  a "-" b <==> Go.Surface.SExpr.binop "-" a b ; (precedence := addLevel)
  a "|" b <==> Go.Surface.SExpr.binop "|" a b ; (precedence := addLevel)
  a "^" b <==> Go.Surface.SExpr.binop "^" a b ; (precedence := addLevel)

  -- Go level 5: `* / % << >> & &^`. Note `&` is HERE, tighter than `+`.
  a "*" b <==> Go.Surface.SExpr.binop "*" a b ; (precedence := mulLevel)
  a "/" b <==> Go.Surface.SExpr.binop "/" a b ; (precedence := mulLevel)
  a "%" b <==> Go.Surface.SExpr.binop "%" a b ; (precedence := mulLevel)
  a "<<" b <==> Go.Surface.SExpr.binop "<<" a b ; (precedence := mulLevel)
  a ">>" b <==> Go.Surface.SExpr.binop ">>" a b ; (precedence := mulLevel)
  a "&" b <==> Go.Surface.SExpr.binop "&" a b ; (precedence := mulLevel)
  a "&^" b <==> Go.Surface.SExpr.binop "&^" a b ; (precedence := mulLevel)

  -- Unary. Go spells bitwise NOT `^`, not `~`; the binary `^` above is xor.
  -- `!` is logical NOT and `&` address-of; each is told apart from a binary
  -- operator (`!=`, `&`, `&&`, `&^`) by position and by the scanner's
  -- longest match, as in Go.
  "^" e <==> Go.Surface.SExpr.unop "^" e ; (precedence := unaryLevel)
  "-" e <==> Go.Surface.SExpr.unop "-" e ; (precedence := unaryLevel)
  "!" e <==> Go.Surface.SExpr.unop "!" e ; (precedence := unaryLevel)
  "&" e <==> Go.Surface.SExpr.addrOf e ; (precedence := unaryLevel)

  -- Primaries.
  --
  -- The parenthesis rule passes an EXPRESSION through, and only that: the
  -- ascription is what stops `f((a, b))`, which go/parser refuses, from
  -- flattening into the argument list `f(a, b)`. See `Go.Surface.ToArgs`.
  -- Since Phase 1 it leaves a marker, `Go.Surface.paren`, equal to
  -- its operand in value, which a composite literal's type refuses: `(T){}`
  -- fails, as go/parser refuses it. See "Parentheses leave a marker" in
  -- `Go/StmtBuilders.lean`.
  "(" e ")" <==> Go.Surface.paren e
  -- The subscript is parsed with `:` forbidden (`bracketForbids`, a
  -- `-- GOFIPS` DSLean option), so the keyed-element rule below is never
  -- tried inside `x[…]`; a slice expression `x[1:2]` is read by the slice
  -- rules after it. Being a bracket-pair slot, it lifts a header's `{`
  -- restriction all the same, as Go does.
  s "[" i "]" <==> Go.Surface.SExpr.index s i ; (precedence := primaryLevel) (bracketForbids := ":")

  -- Slice expressions `s[lo:hi]`, either bound optional. Four rules, since a
  -- slot cannot be empty. Each bound is parsed with `:` forbidden, like the
  -- subscript above: DSLean's bracket-pair test steps over a `:` atom between
  -- the brackets as it steps over a `,` (`-- GOFIPS`, DSLean change 11, see
  -- NOTES.md), so `lo` and `hi` are bracket-pair slots and the keyed-element
  -- rule is never tried in them. Against the subscript rule, Lean's longest
  -- match decides: on `x[i]` these fail at `]`, wanting `:`, and on `x[a:b]`
  -- the subscript rule fails at `:`, wanting `]`. A three-index slice
  -- `s[a:b:c]` has no rule and fails to parse.
  s "[" lo ":" hi "]" <==> Go.Surface.mkSlice s (some lo) (some hi)
    ; (precedence := primaryLevel) (bracketForbids := ":")
  s "[" ":" hi "]" <==> Go.Surface.mkSlice s none (some hi)
    ; (precedence := primaryLevel) (bracketForbids := ":")
  s "[" lo ":" "]" <==> Go.Surface.mkSlice s (some lo) none
    ; (precedence := primaryLevel) (bracketForbids := ":")
  s "[" ":" "]" <==> Go.Surface.mkSlice s none none
    ; (precedence := primaryLevel) (bracketForbids := ":")

  -- `range e`, an operand only so that the `for` header `k, v := range e`
  -- is read by the `:=` rule (see the range loop below). At `argLevel`, so
  -- its operand takes any expression but a list. `lower` refuses it outside
  -- a `for` header.
  "range" e <==> Go.Surface.mkRange e ; (precedence := argLevel)

  -- Selectors. A selector on an identifier never reaches this rule as text:
  -- Lean's tokenizer reads `c.f` as one identifier, and DSLean re-parses its
  -- parts as `c . f`, which this rule then reads (`-- GOFIPS`, see NOTES.md).
  -- So `c.f`, `c . f` and `(c).f` are one tree, as in go/parser, and a dotted
  -- name never reaches `identCast`. The field must be an identifier
  -- (`Go.Surface.SelName`).
  x "." f <==> Go.Surface.SExpr.sel x (Go.Surface.selName f) ; (precedence := primaryLevel)

  -- Calls, of any arity, as go/parser reads them: the callee is any primary,
  -- and a conversion `uint32(e)`, `len(x)` and `min(a, b)` are calls of an
  -- identifier like any other (spec Amendment 2). `Go.lower` recognises those by
  -- name. One rule takes one argument or a comma-separated list
  -- (`Go.Surface.ToArgs`); the zero-argument call is its own rule, because
  -- the argument slot cannot be empty. A trailing comma, `f(a, b,)`, as
  -- gofmt writes a call whose `)` sits on its own line, is the postfix comma
  -- rule below; its result (`Go.Surface.TrailingArgs`) is accepted by the
  -- call rule alone (`Go.Surface.CallArgs`), so `f(a,,)` and `f(a,, b)` fail.
  -- A rule `f "(" args "," ")"` does NOT work: the infix comma commits on the
  -- `,` and then fails at `)` with "expected go" (measured).
  --
  -- A string literal as the call's one argument, `errors.New("…")`, is the
  -- argument list `[str m]` (`Go.Surface.CallArgs`; a literal with a
  -- backslash escape is refused by the string leaf, as in `panic`). It needs
  -- no rule of its own, which would read the same text as this one, an
  -- ambiguous (`choice`) parse; and `errors.New` reaches the grammar as one
  -- dotted identifier, which no atom could match. As go/parser does, the
  -- call parses whatever its callee; `Go.lowerProgFn` translates
  -- `errors.New(s)` and refuses a string anywhere else.
  f "(" ")" <==> Go.Surface.SExpr.call f [] ; (precedence := primaryLevel)
  f "(" args ")" <==> Go.Surface.SExpr.call f (Go.Surface.CallArgs.callArgs args) ; (precedence := primaryLevel)

  -- `make([]T, k)`, the call go/parser reads, `call (ident "make") [typeExpr
  -- (slice T), k]` (`Go.Surface.mkMake`). A rule of its own, with `[` `]`
  -- as atoms, and what follows them read as one argument list `T, k` by the
  -- comma rule (the element type an expression: a name, `pkg.T` or `*T`).
  -- Measured, the obvious routes fail to parse: a type operand `[]T`
  -- followed by a comma fails in any slot ("expected '{'": the composite
  -- literal rule `[]T{…}` reports its error there), through the call rule
  -- and through a `make` rule taking `[]T` whole alike; and a slot for `T`
  -- between `]` and a `,` atom, delimited, takes the comma node `T, k`
  -- whole ("expected ','"). `make` is an atom, so it is no identifier in
  -- text this grammar parses, nor a selector's name (`x.make` fails: its
  -- parts `x . make` do not parse); Go permits both, and no pinned body
  -- names anything `make`. `make(map[K]V)` and a `make` of a type not written
  -- `[]T` fail to parse; `make([]T)` and `make([]T, k, c)` parse and
  -- `Go.lowerProgFn` refuses them. It translates `make([]T, k)` for a
  -- constant `k`.
  "make" "(" "[" "]" a ")" <==> Go.Surface.mkMake a ; (precedence := primaryLevel)

  -- The argument comma: the loosest expression-side rule, at `argLevel`, so
  -- each argument may be any expression (`f(a || b, c)`); see the note in
  -- `Precedence`. Left-associative, so the list is built flat.
  a "," b <==> Go.Surface.argsAppend a b ; (precedence := argLevel)
  -- The trailing comma. Where both comma rules could apply, Lean's longest
  -- match keeps the one that succeeds: before `)` the infix rule fails and
  -- this one succeeds; before an argument the infix rule consumes more.
  a "," <==> Go.Surface.argsTrailing a ; (precedence := argLevel)

  -- The blank identifier `_` (spec Amendment 15). Lean's scanner reads `_` as a
  -- token, never as an identifier, so it needs a rule of its own. Its target
  -- is `Go.Surface.Blank`, not an expression: only a target slot accepts it
  -- (an `=` target list, or a `:=` name list holding another name), and
  -- every other slot fails to elaborate. See `Go.Surface.Targets`.
  "_" <==> Go.Surface.blank

  -- `in` as an identifier (Phase 1). `in` is not a Go keyword, and
  -- nistec's `boothW5(in uint64)` names a parameter `in`; but it is a keyword
  -- to Lean's tokenizer, which never hands it to `identCast`. So it needs a
  -- rule of its own, which makes it the identifier it is in Go. Any other
  -- Lean keyword used as a Go identifier fails to parse (loudly) until it
  -- gets the same rule; see NOTES.md.
  "in" <==> Go.Surface.SExpr.ident "in"

  -- ## Types and composite literals (Phase 1)
  --
  -- Types parse as go/parser parses them: a name `T` or `pkg.T` is an
  -- ordinary expression, and `[N]T` and `[]T` have rules whose result is a
  -- `Go.Surface.TypeE`, which is not an expression. Each type operand is at
  -- `typeLevel`, above `primaryLevel`, so it takes a primary and no trailing
  -- rule (see `Precedence.typeLevel`). Since Phase 1 the element
  -- type is also parsed with `{` forbidden (`header := true`; these rules
  -- have no `{` atom, so the option covers their one operand): the `*` rule's
  -- operand is now at `unaryLevel`, where a composite literal's trailing
  -- rule applies, and without the restriction `[]*T{a}` would also read as
  -- the slice type of `*(T{a})`, which spans the same text as the literal
  -- `[]*T{a}` and makes the parse ambiguous. An element type is never
  -- followed by its own `{` in Go, so the restriction refuses nothing.
  "[" n "]" t <==> Go.Surface.arrayOf n t ; (precedence := typeLevel) (header := true)
  "[" "]" t <==> Go.Surface.sliceOf t ; (precedence := typeLevel) (header := true)

  -- `*e`, a dereference or a pointer type (Phase 1). go/parser reads
  -- both as one node and lets the context decide; so does this rule, through
  -- `Go.Surface.star`: an expression operand gives the dereference
  -- `SExpr.deref`, which `TypeOf` reads as a pointer type where a type is
  -- wanted (`var p *T`, `[]*T{…}`), and a `TypeE` operand (`*[4]uint64`)
  -- gives a pointer `TypeE`. The operand is at `unaryLevel`, as for the
  -- other unary operators, so `*f(x)` is `*(f(x))` and `*v.x` is `*(v.x)`.
  -- Until Phase 1 this was `"*" t <==> ptrTo t` at `typeLevel`, a type only,
  -- and `*p` where an expression was wanted failed to elaborate. See
  -- "`*e`" in `Go/StmtBuilders.lean`.
  "*" e <==> Go.Surface.star e ; (precedence := unaryLevel)

  -- Composite literals. `T{…}` and `pkg.T{…}` are TRAILING rules at
  -- `primaryLevel`: the type is the left operand, parsed as a primary, and
  -- `Go.Surface.TypeOf` admits a name or `pkg.T`, never a keyword, a call or
  -- a parenthesized expression. `[N]T{…}` and `[]T{…}` are LEADING rules of
  -- their own: Lean's longest match prefers them to the type rules above
  -- followed by the trailing rule, and they carry `resetForbidden`, because
  -- Go accepts an array or slice literal unparenthesized in an `if` or `for`
  -- header (`for i, l := range [5]uint64{…} {` in edwards25519). Their own
  -- `header := true` keeps the element type from taking the `{` itself.
  --
  -- The braces hold one element or a comma-separated list, built by the
  -- argument comma above; an element is an expression, a keyed element
  -- `k: v`, or an elided inner literal `{…}`, and a trailing comma may close
  -- the list. The braces are a bracket pair, so their slot lifts a header's
  -- `{` restriction, as Go's braces do. See "Composite literals" in
  -- `Go/StmtBuilders.lean`.
  t "{" "}" <==> Go.Surface.mkComposite0 t ; (precedence := primaryLevel)
  t "{" es "}" <==> Go.Surface.mkComposite t es ; (precedence := primaryLevel)
  "[" n "]" t "{" "}" <==> Go.Surface.mkTypedComposite0 (Go.Surface.arrayOf n t)
    ; (header := true) (resetForbidden := true)
  "[" n "]" t "{" es "}" <==> Go.Surface.mkTypedComposite (Go.Surface.arrayOf n t) es
    ; (header := true) (resetForbidden := true)
  "[" "]" t "{" "}" <==> Go.Surface.mkTypedComposite0 (Go.Surface.sliceOf t)
    ; (header := true) (resetForbidden := true)
  "[" "]" t "{" es "}" <==> Go.Surface.mkTypedComposite (Go.Surface.sliceOf t) es
    ; (header := true) (resetForbidden := true)

  -- An elided inner literal, `{…}`. Its result (`Go.Surface.Elided`) is
  -- accepted only as an element or key of an outer literal.
  "{" "}" <==> Go.Surface.elided0
  "{" es "}" <==> Go.Surface.elided es

  -- A keyed element `k: v`. At `orOrLevel` and right-associative, so its
  -- node (62) satisfies the comma's right operand (62) and its value takes
  -- the loosest expression (`a: x || y`); the key demands 63. Its result
  -- (`Go.Surface.KeyedElem`) is accepted only inside a literal's braces.
  k ":" v <==> Go.Surface.keyed k v ; (precedence := orOrLevel) (rightAssociative := true)

  -- ## Statements
  --
  -- Every statement rule yields a SINGLETON `List Go.Surface.SStmt`, and the sequencing
  -- rule at the bottom appends. So a statement list is flat, and a rule needs
  -- no notion of "the rest of the block".
  --
  -- All of these sit at `stmtLevel`, below every expression level, so an
  -- operand position accepts a whole expression. Sequencing sits at
  -- `seqLevel`, one rung below, which is what makes the list flat rather than
  -- right-nested; see the note in `Precedence`.
  --
  -- The name slots of the surface `define` and `varDecl` are `String`, not
  -- `SExpr`, while `identCast` makes a parsed identifier a `SExpr.ident`.
  -- The rules therefore target the BUILDERS in `Go/StmtBuilders.lean` —
  -- `Go.Surface.mkDefine` and friends — which pattern-match the identifier
  -- out and send anything else to `Go.Surface.rejectStmt`, which `Go.lower`
  -- refuses. Since Phase 1, `mkDefine` and `mkVarDecl` also demand
  -- `Go.Surface.NotSelector` of the name, so a selector there (`c.f := e`,
  -- a dotted name used as a variable) fails to parse rather than reaching the
  -- builder. (`assign` and `compound` take `SExpr` targets, so their
  -- builders are total and `lower` checks the target.) Until Phase 1 these
  -- were the evaluated tree's partial builders, sending a non-name to
  -- `Go.rejectStmt`. See the note at the head of `Go/StmtBuilders.lean`
  -- ("Statement builders: why the targets are functions, not constructors")
  -- for the two routes that do not work and for why the
  -- builders return a statement list rather than `String`. No DSLean change was
  -- needed.

  -- `var x T`. One rule, with the type parsed as an expression (or a
  -- `TypeE`) and checked by `Go.Surface.mkVarDecl`; `Go.lower` admits the
  -- eight scalar types of `GoType` and refuses any other. Before the one generic call rule (spec Amendment 2) there was
  -- one rule per type, each naming the type as an ATOM; an atom is a keyword
  -- to Lean's scanner, so `uint32(e)` could not then be an ordinary call of
  -- the identifier `uint32`. `slice` is absent because Go's zero slice is
  -- `nil`, which the fragment does not have and `evalStmts` refuses.
  --
  -- Neither operand is delimited (an atom on one side only), so each demands
  -- `61 + k`. Until Phase 1 `k` was `stmtLevel` (61): the sequencing
  -- node (59) cannot fill `x`, which is constraint 3's `var v byte` case.
  -- Since Phase 1 `k` is `typeLevel` (77), which meets that too, and also
  -- keeps the name a primary: at 61, `var x [4]uint64` read `x[4]` as the
  -- name and `var p *T` read `p * T`. A leading rule's own node is 1024
  -- whatever `k` is, so where a statement may stand is unchanged. The type is
  -- any `Go.Surface.TypeOf`: a name, `pkg.T`, `[N]T`, `[]T` or `*T`.
  "var" x t <==> Go.Surface.mkVarDecl x t ; (precedence := typeLevel)

  -- `var a, b, c T` (Phase 1). The names after the first are read by
  -- this LEADING comma rule in the type slot above: `var a, b, c T` is
  -- `var a (, b (, c T))`, each step a `Go.Surface.VarRest`. Its operands
  -- are at `typeLevel`, like the `var` rule's, so a name is a primary. Go
  -- has no expression that starts with a comma, so the rule applies nowhere
  -- else, and a `VarRest` is accepted only by a `var` type slot
  -- (`Go.Surface.VarTail`). A name list in the `var` rule's own name slot
  -- would not work: a slot loose enough for the comma list also reads
  -- `var x [4]uint64` as the name `x[4]`, and a second `"var"` rule with a
  -- list slot matches `var x T` too, an ambiguous parse. See "`var` with
  -- several names" in `Go/StmtBuilders.lean`.
  "," y t <==> Go.Surface.varRest y t ; (precedence := typeLevel)

  -- `var x T = e` (Phase 1). A pattern that starts with an atom and
  -- holds another gives EVERY operand `60 + k`, so at `orOrLevel` the name,
  -- the type and the value each take an expression at node 62 or above:
  -- `x` stops at the type name, `T` at the `=` (the assignment rule's node is
  -- 60), and the value may be any expression but a list. At `typeLevel` the
  -- value would be a primary only. The price, pinned in Tests/Rejection.lean:
  -- the name and type are not typeLevel slots here, so
  -- `var x [4]uint64 = e` reads the name as `x[4]` and gives `rejectStmt`,
  -- and `var p *T = e` reads `p * T` and fails to parse; both are legal Go.
  -- `var x T` without a value is the rule above, which Lean's longest match
  -- leaves alone.
  "var" x t "=" e <==> Go.Surface.mkVarInit x t e ; (precedence := orOrLevel)

  -- `const x = e`, a local constant with one name, no type and one value,
  -- as `bits.Mul64` declares `const mask32 = 1<<32 - 1`. The operand is the
  -- statement `x = e`, parsed by the assignment rule below, and
  -- `Go.Surface.mkConst` reads the name and the value out of it. The obvious
  -- `"const" x "=" e` does not work: its name slot has an atom on each side,
  -- so it takes the delimited floor of 60, which the assignment node (60)
  -- satisfies, and the slot swallows `mask32 = 1<<32 - 1` whole (measured:
  -- "expected '='" at the end of the input). The operand here is not
  -- delimited, so it demands `61 + k`; at `stmtLevel` (k = 0) that is 61,
  -- which the assignment node does not meet, and `const mask32 = 1` read as
  -- the assignment `(const mask32) = 1` (measured). At `seqLevel` (k = -1)
  -- it demands 60, so it takes one assignment and never the sequencing node
  -- (59): `const k = 1; x := k` is the constant, then the `:=`. The rule's
  -- own node is 1024 whatever `k` is, as for every leading rule. A typed
  -- constant (`const k T = e`) is the rule below; any other statement,
  -- several names or several values give `rejectStmt`. `Go.lowerFn` folds
  -- the value.
  "const" s <==> Go.Surface.mkConst s ; (precedence := seqLevel)

  -- `var x = e` (one name, no type) has no rule, and fails to parse. Neither
  -- route works (both measured): a `"var" s` rule over the statement
  -- `x = e`, as for `const x = e` above, also reads `var p *T` as `var` of
  -- the expression `p * T`, the same text the `var x T` rule reads, an
  -- ambiguous parse ("no elaborator found for external syntax of kind
  -- 'choice'"); and in `"var" x "=" e` the name slot, between two atoms,
  -- takes the assignment node `x = e` whole and then misses its `=`. A
  -- package-level `var x = &T{…}` reaches `Go.pkgOf` as `x := &T{…}` or as
  -- `SStmt.varInit` built directly.

  -- `const x T = e`: a typed constant, as `var x T = e` is a typed variable,
  -- and at the same level for the same reasons (see that rule). The
  -- untyped `const x = e` is the rule above: on it this rule fails at the
  -- type slot, which cannot begin with `=`.
  "const" x t "=" e <==> Go.Surface.mkTypedConst x t e ; (precedence := orOrLevel)

  -- `x := e` and `x = e`. Distinct statements: `:=` declares (and shadows),
  -- `=` updates in place and is refused on an undeclared name.
  --
  -- Each side may be a comma-separated list (Phase 1):
  -- `a, b = c, d`, `x6, x5 = bits.Mul64(x4, y)`, `_, c := f(a)`. No rule of
  -- their own: the comma node (61) satisfies both operand slots (60 on the
  -- left, 61 on the right), so these two rules already receive the lists,
  -- and their builders take one item or a list by type class (see "Statement
  -- builders over lists" in `Go/StmtBuilders.lean`). The spike's
  -- `x "," y "=" e` needed a rung below the argument floor and `seqLevel` at
  -- -2 (see the note above `stmtLevel`); this route needs neither, and the
  -- ladder is unchanged.
  x ":=" e <==> Go.Surface.mkDefine x e ; (precedence := stmtLevel)
  x "=" e <==> Go.Surface.mkAssign x e ; (precedence := stmtLevel)

  -- `x++` and `x--` (Phase 1). Go's `--` reaches the parser as the
  -- reserved atom `~-~`: the Go lexical pre-scan rewrites it, because Lean
  -- would read `--` as a line comment (DSLean change 8, see NOTES.md). The
  -- operand is an expression (a name, `x[i]` or a selector, as go/parser
  -- reads it); `_++` fails, since `_` is not one. `lower` refuses both.
  --
  -- At `stmtLevel` like every statement: the `for` post clause is a
  -- statement slot (below), so `for …; i++ {` reaches this rule.
  x "++" <==> [Go.Surface.SStmt.incDec x true] ; (precedence := stmtLevel)
  x "~-~" <==> [Go.Surface.SStmt.incDec x false] ; (precedence := stmtLevel)

  -- `x[i] = e` writes through the slice into the backing array; it lowers to
  -- `GoStmt.assignIdx`. It keeps its own rule, producing the same surface
  -- tree `x "=" e` would for an index target, so the text it matches is
  -- unchanged.
  s "[" i "]" "=" e <==> Go.Surface.mkAssign (Go.Surface.SExpr.index s i) e
    ; (precedence := stmtLevel) (bracketForbids := ":")

  -- `x op= e`, one per compound operator Go actually spells. Go has no
  -- compound COMPARISON, so `GoBinOp`'s six comparisons get no rule — which
  -- is why `Tests/SemanticsStmt.lean`'s refusal of `.compound .lt` cannot
  -- arise from source text.
  x "|=" e <==> Go.Surface.mkCompound "|=" x e ; (precedence := stmtLevel)
  x "^=" e <==> Go.Surface.mkCompound "^=" x e ; (precedence := stmtLevel)
  x "&=" e <==> Go.Surface.mkCompound "&=" x e ; (precedence := stmtLevel)
  x "&^=" e <==> Go.Surface.mkCompound "&^=" x e ; (precedence := stmtLevel)
  x "+=" e <==> Go.Surface.mkCompound "+=" x e ; (precedence := stmtLevel)
  x "-=" e <==> Go.Surface.mkCompound "-=" x e ; (precedence := stmtLevel)
  x "*=" e <==> Go.Surface.mkCompound "*=" x e ; (precedence := stmtLevel)
  x "<<=" e <==> Go.Surface.mkCompound "<<=" x e ; (precedence := stmtLevel)
  x ">>=" e <==> Go.Surface.mkCompound ">>=" x e ; (precedence := stmtLevel)

  -- `return e1, e2, …` and a bare `return`. Declaration order is irrelevant
  -- here, as everywhere in this table — DSLean carries no precedence in it.
  -- The two rules are told apart by whether an expression follows the atom.
  -- The results are one expression or a comma-separated list
  -- (`Go.Surface.mkRet`, Phase 1).
  "return" e <==> Go.Surface.mkRet e ; (precedence := stmtLevel)
  "return" <==> [Go.Surface.SStmt.ret []] ; (precedence := stmtLevel)

  -- `if c { return e1, e2, … }` and `if c { panic("…") }`. These are GUARDS:
  -- control either leaves the function or falls through. There is no `else`
  -- arm and no general conditional, because `GoStmt` has neither — a plain
  -- `if` with an ordinary body is outside the fragment and must fail, which
  -- `Tests/Rejection.lean` pins. The results are one expression or a list
  -- (`Go.Surface.mkIfReturn`, Phase 1); the slot is delimited, so
  -- it takes the comma node (61) above its floor of 60.
  --
  -- **The header rule** (Phase 1). Both `if` rules and the `for`
  -- rule carry `header := true`, a `-- GOFIPS` DSLean option: every slot
  -- before the rule's first `{` atom is parsed with `{` forbidden (Lean's
  -- `withForbidden`, the mechanism behind `for x in arr do`), so no trailing
  -- rule that starts with `{` is tried there. Go's parser does the same: in
  -- `if x == T{} { return 1 }` it reads `if x == T` as the header and the
  -- first `{` as the block, and fails ("expected ';', found '{'"). Every slot
  -- inside a bracket pair, `(`…`)`, `[`…`]` or `{`…`}`, lifts the restriction,
  -- as Go's parentheses, brackets, argument lists and braces do, so
  -- `if x == (T{}) {` and `i < len([4]uint64{1, 2, 3, 4})` parse; a slot
  -- between any other two atoms does not lift it. Without the option the
  -- composite rule `t "{" es "}"` takes the `{` of EVERY `if c { … }`
  -- (`y { return 1 }` read as a literal of type `y`), which breaks the
  -- derived `constant_time.go` guards. See NOTES.md, "Forbidden-token
  -- scopes".
  --
  -- **The general `if`.** The two guard rules above, `"if" c "{" "return" e
  -- "}"` and `"if" c "{" "panic" "(" m ")" "}"`, and `if c { break }` below
  -- were replaced by ONE rule whose body is a statement list, with a
  -- block-body slot as the `for` rule's. They could not stay beside it: on
  -- `if c { return e }` both would succeed over the same text, an ambiguous
  -- (`choice`) parse. Its builder, `Go.Surface.mkIf`, gives each body the
  -- tree the old rule gave it (a single `return` with results is `ifReturn`,
  -- a single `panic("msg")` is `ifPanic`, `break` and every other body
  -- `ifThen`), so no previously accepted text has a new tree. An `else`
  -- block is `ifElse`; `else if` is the `else` rule whose last slot takes
  -- one `if` statement (`Go.Surface.mkElseIf`, which gives `rejectStmt` for
  -- any other statement there). That slot may not begin with `{`
  -- (`elseTail := true`, DSLean change 14, `-- GOFIPS`): without it the slot
  -- also reads a one-statement block `{ y = 2 }` as an elided composite
  -- literal, beside the block rule, an ambiguous (`choice`) parse
  -- (measured). `header` as before: the condition is parsed
  -- with `{` forbidden. An `if` with an init statement, `if x := f(); c {`,
  -- fails to parse: the condition slot is delimited and takes no sequencing
  -- node (59), so the rule stops at the `;` wanting `{`. An empty block
  -- `{ }` has no rule, as for the loops. `lower` refuses `ifThen` and
  -- `ifElse`; `lowerFn` translates them (`GoStmt.ifElse`).
  "if" c "{" body "}" <==> Go.Surface.mkIf c body
    ; (precedence := stmtLevel) (header := true) (blockBody := true)
  "if" c "{" t "}" "else" "{" e "}" <==> Go.Surface.mkIfElse c t e
    ; (precedence := stmtLevel) (header := true) (blockBody := true)
  "if" c "{" t "}" "else" s <==> Go.Surface.mkElseIf c t s
    ; (precedence := stmtLevel) (header := true) (blockBody := true) (elseTail := true)

  -- `panic("msg")` as a statement, which `mkIf` makes the guard `ifPanic`
  -- when it is an `if` body's one statement. The message is a string
  -- literal, read by DSLean's string-literal leaf (`stringCast`, DSLean
  -- change 12) as a `Go.Surface.PanicMsg`, which only this slot and a call's
  -- one argument (`errors.New("…")`, see the call rule) accept: a string
  -- anywhere else fails to elaborate, since `GoExpr` has no string. A
  -- literal with a backslash escape is refused (Lean's escapes and Go's
  -- differ). Until DSLean change 12 each admitted message was spelled out as
  -- atoms (`"(\"subtle:" "slices" …`), which made every word of it a keyword
  -- of this category; no word is reserved now. See NOTES.md. `panic` is an
  -- atom, so `panic(x)` is never a call.
  "panic" "(" m ")" <==> Go.Surface.mkPanic m ; (precedence := stmtLevel)

  -- `switch tag { case e1, e2: …; default: … }`. The clauses are statements
  -- of their own: `case es: s` is the clause head followed by its first
  -- statement, and the clause's later statements follow in the switch body,
  -- `;`-separated as Go's semicolon rule writes them, so the body parses as
  -- a flat list of heads and statements, and `Go.Surface.mkSwitch` gathers
  -- each clause's statements under its head (`mkCase`, `mkDefault`,
  -- `splitClauses`), giving go/parser's clauses. A clause with no statement is
  -- the rule without `s`. The case list is parsed with `:` forbidden
  -- (`caseHead := true`, DSLean change 13, `-- GOFIPS`), so the
  -- keyed-element rule is not tried there; a slice expression `x[a:b]` in a
  -- case list fails to parse for the same reason. The tag slot is delimited:
  -- `switch x := f(); x {`, an init statement, fails to parse at the `;`,
  -- and `switch x := f() {` fails to elaborate (the tag must be an
  -- expression). A switch with no tag has no rule. `fallthrough` has no rule:
  -- it is an identifier standing as a statement, `rejectStmt`. `header` and
  -- `blockBody` as on the `for` rule.
  "switch" x "{" body "}" <==> Go.Surface.mkSwitch x body
    ; (precedence := stmtLevel) (header := true) (blockBody := true)
  "case" es ":" s <==> Go.Surface.mkCase es s ; (precedence := stmtLevel) (caseHead := true)
  "case" es ":" <==> Go.Surface.mkCase0 es ; (precedence := stmtLevel) (caseHead := true)
  "default" ":" s <==> Go.Surface.mkDefault s ; (precedence := stmtLevel)
  "default" ":" <==> [Go.Surface.SStmt.dflt []] ; (precedence := stmtLevel)

  -- `f(a, xs...)`, a call whose last argument is spread
  -- (`Go.Surface.SExpr.callSpread`), for `append(s, xs...)`. The argument
  -- slot is not a bracket pair (`...` closes it, not `)`), so it does not
  -- lift a header's `{` restriction. The target is the constructor itself,
  -- as the call rule's is, so a spread call standing alone is a statement
  -- (`CoeDep`, `Go/StmtBuilders.lean`).
  f "(" args "..." ")" <==> Go.Surface.SExpr.callSpread f (Go.Surface.CallArgs.callArgs args)
    ; (precedence := primaryLevel)

  -- `for init ; cond ; post { body }`. The three clauses are parsed
  -- generically and checked by `Go.Surface.mkForCount`, because DSLean rejects a
  -- repeated variable name on a left-hand side and so the parser cannot
  -- require the three occurrences of the counter to agree. A header that is
  -- not the counted loop becomes `Go.Surface.rejectStmt`, which `Go.lower`
  -- refuses wherever it sits.
  --
  -- The post clause is a statement since Phase 1, parsed by the `x++`
  -- rule above. Until then this rule read `post "++"`, naming the atom; with
  -- an `x++` rule at `stmtLevel` that cannot work, because the delimited
  -- post slot takes `i++` whole and then finds no second `++`. So `i--` and
  -- `i += 2` there now reach `mkForCount`, which refuses them.
  -- See the note above `mkForCount` in `Go/StmtBuilders.lean`.
  --
  -- `header := true`, as on the `if` rules above: `init`, `cnd` and `post`
  -- are parsed with `{` forbidden, so `for i := 0; i < T{}; i++ {` fails as
  -- in Go, and the body slot, a bracket pair, lifts it.
  --
  -- `blockBody := true` (Phase 1; DSLean change 10, `-- GOFIPS`):
  -- the body slot is parsed as `atomic(body:0 lookahead("}")) <|> body:60`,
  -- so it takes a `;`-separated statement list (the sequencing node, 59, is
  -- below the delimited floor of 60) when the closing `}` follows, and
  -- otherwise is parsed exactly as before. This rule and the range loop
  -- below are the only rules in the `go` table with the option (the one
  -- other is `go_typedecl`'s `struct` rule, at the end of this file); the
  -- composite-literal braces above do
  -- not take it, because an element list is not a statement list. See the note above
  -- `Precedence.stmtLevel` for why no previously accepted tree changes.
  --
  -- Since the AES block cipher path, a header that is not the counted loop
  -- is the general three-clause loop (`SStmt.forThree`) when its clauses
  -- are ones it holds, and `rejectStmt` otherwise (`Go.Surface.mkForThree`).
  "for" init ";" cnd ";" post "{" body "}"
    <==> Go.Surface.mkForCount init cnd post body
    ; (precedence := stmtLevel) (header := true) (blockBody := true)

  -- `for ; cond ; post { body }`: the three-clause loop with no init, as
  -- `expandKeyGeneric`'s second loop continues from the first's counter. A
  -- slot cannot be empty, so it is a rule of its own; it is never the counted
  -- loop (`Go.Surface.mkForNoInit`). On any other header it fails at the
  -- `;` after `for`, where no other rule of the `go` table starts.
  -- `header` and `blockBody` as on the rule above.
  "for" ";" cnd ";" post "{" body "}"
    <==> Go.Surface.mkForNoInit cnd post body
    ; (precedence := stmtLevel) (header := true) (blockBody := true)

  -- `for k, v := range e { body }` and `for k := range e { body }`. The
  -- header is one slot, between `for` and `{`, which the `:=` rule fills
  -- with the statement `k, v := range e` (the `range` rule makes its value
  -- an operand); `Go.Surface.mkForRange` reads it, and gives `rejectStmt`
  -- for any other header, so `for cond { … }` now parses and is refused by
  -- `lower` rather than by the parser. The counted loop above and this rule
  -- never both succeed: on a counted header this slot stops at the first
  -- `;` (the sequencing node, 59, is below the slot's floor of 60) and the
  -- rule then fails wanting `{`, and on a range header the rule above fails
  -- wanting `;`. `header` and `blockBody` as on the rule above.
  --
  -- Since the condition loop, the rule's target is `Go.Surface.mkFor`: a
  -- header that is a statement list is read by `mkForRange` as before, and
  -- a header that is an expression is the condition of `for c { body }`
  -- (`SStmt.forCond`), which until then gave `rejectStmt`. `for { }` has no
  -- rule (the header slot cannot be empty).
  "for" h "{" body "}" <==> Go.Surface.mkFor h body
    ; (precedence := stmtLevel) (header := true) (blockBody := true)

  -- `break` and `continue`, each with an optional label, and the
  -- conditional `if c { break }`, the one `if` with a block body the grammar
  -- has (`SStmt.ifThen`). A label must be an identifier
  -- (`Go.Surface.IdentName`). `lower` translates `break` inside a loop and
  -- `if c { break }`, and refuses a label and `continue`. Without a label
  -- the second rule of each pair fails at the token after the keyword,
  -- where the first succeeds, and Lean's longest match keeps the success,
  -- as for the two `return` rules.
  "break" <==> [Go.Surface.SStmt.brk none] ; (precedence := stmtLevel)
  "break" l <==> Go.Surface.mkBreakLabel l ; (precedence := stmtLevel)
  "continue" <==> [Go.Surface.SStmt.cont none] ; (precedence := stmtLevel)
  "continue" l <==> Go.Surface.mkContLabel l ; (precedence := stmtLevel)
  -- `if c { break }` had a rule of its own here until the general `if`
  -- above, which gives it the same tree, `ifThen c [brk none]`.

  -- Sequencing: the LOOSEST rule in the table, which is what makes a
  -- statement list flat rather than right-nested.
  --
  -- **The separator is an explicit `;`, and it has to be.** Go's own grammar
  -- terminates every statement with a semicolon and lets the scanner insert
  -- it at a line break, so `a = b; c = d` is Go — but the gofmt'd stdlib file
  -- writes newlines and omits the semicolons. The obvious rule for that is
  -- bare juxtaposition, `a b <==> a ++ b`. It was written, and it is WRONG:
  -- it makes the EXPRESSION grammar ambiguous.
  --
  -- Measured: with the juxtaposition rule, `1 - 2 ^ 3` acquires a second
  -- reading — `1 - 2` as one item, then `^ 3` (unary bitwise NOT) as the
  -- next — and elaboration fails with "Internal assertion failed: no
  -- elaborator found for external syntax of kind 'choice'". 37 errors appear
  -- in `Tests/GrammarExpr.lean`, including the own guard. Every
  -- one is a case where a binary operator at the start of an item could
  -- instead be read as a unary one, so the ambiguity is structural and not a
  -- precedence accident: it survives every `stmtLevel`/`seqLevel` pair tried
  -- (0/−1, 0/−2, 1/−1, 2/−1, 0/−3, 0/−5, 0/−10, 13/−1 — all 37).
  --
  -- An ambiguous expression grammar is disqualifying. A newline atom is not
  -- available either (`invalid atom`). So the separator is `;`, which leaves
  -- the table untouched — checked, all of `Tests/GrammarExpr.lean`
  -- passes — at the price that the input text must carry semicolons the
  -- stdlib file does not. That is a REAL deviation and it is the normalizer's
  -- problem: see the note in `Tests/GrammarStmt.lean` and NOTES.md.
  --
  -- This is NOT a catch-all: both operands must themselves parse as statement
  -- lists, so it admits nothing a statement rule does not already admit.
  -- `Tests/Rejection.lean` depends on that. (Since Phase 1, an
  -- operand may also be an expression, for call statements; see below. A
  -- non-call expression there becomes `Go.Surface.rejectStmt`, which
  -- `Go.lower` refuses, so it still admits nothing `lower` accepts.)
  --
  -- **Depth.** The parse is a LEFT-nested chain of these nodes, one per `;`
  -- (the list it elaborates to is flat). The shape is unchanged in Phase 1:
  -- right nesting would be a chain just as deep, so neither bounds anything.
  -- What bounds elaboration depth is DSLean's `elabExternal`, which since
  -- Phase 1 elaborates a chain of same-kind nodes bottom-up in a loop when
  -- the rule's target has no binder, as this one has none (`-- GOFIPS`, see
  -- NOTES.md). So a body's statement count does not count against the depth
  -- cap of 1000. `Tests/GrammarScale.lean` pins 1,600.
  --
  -- **Call statements** (Phase 1). Each operand is a statement list
  -- or an expression standing as a statement (`Go.Surface.ToStmts`): a call
  -- becomes `exprStmt`, so `f(); g(); return a, b` is a list of three
  -- statements, and any other expression becomes `Go.Surface.rejectStmt`,
  -- which `Go.lower` refuses. Until Phase 1 the target was
  -- `(a ++ b : List Go.Surface.SStmt)`; for two statement lists
  -- `Go.Surface.seq` is that same append.
  a ";" b <==> Go.Surface.seq a b ; (precedence := seqLevel)

/-! # The declaration categories

  Three categories of their own, one per kind of declaration text the
  normalizer emits beside a function body: `go_sig` parses a function or
  method head (`func (e *P256Element) Add(t1, t2 *P256Element) *P256Element`)
  into a `Go.Surface.SSig`, `go_typedecl` parses `type` declarations into a
  `Go.Surface.STypeDecl` or, separated by `;`, a list of them, and
  `go_package` parses the package clause into the package name.

  **Why categories of their own, not rules of `go`.** A head, a `type`
  declaration and a package clause never occur inside a function body, so
  rules for them in `go` would only add readings to body text: `x T`, the
  juxtaposition every parameter needs, would make the statement grammar
  ambiguous exactly as the juxtaposition sequencing rule did (see the note on
  the sequencing rule above). In their own categories the rules meet only
  declaration text, and the `go` table is untouched. Each `external` is at
  the top level for the reason given for `go` at the head of this file.

  **No DSLean change was needed.** DSLean's parsers are scoped to the
  category's namespace, so the atoms `func`, `type`, `struct` and `package`
  are keywords only while these categories parse and do not reach the `go`
  category or ordinary Lean. Each category declares the same four clauses as
  `go`: identifiers are data (`identCast`), so a dotted name is re-parsed in
  the category through its own `.` rule (DSLean change 7); numerals follow
  Go's rules; and the input passes Go's lexical pre-scan.

  **Types** are the type rules of `go`, repeated per category with the same
  targets (`Go.Surface.arrayOf`, `sliceOf`, `star`, `SExpr.sel`), so a type
  here has the tree it has in a `var` declaration; `go_typedecl` adds
  `struct { … }`. They sit at `typeLevel`, so an element or pointee type
  takes a primary and nothing after it. -/

external go_sig (numberCast := Go.Surface.SExpr.lit) (identCast := Go.Surface.SExpr.ident) (numberSyntax := "go") (lexicalSyntax := "go") where
  -- Types, as in `go`.
  "[" n "]" t <==> Go.Surface.arrayOf n t ; (precedence := typeLevel)
  "[" "]" t <==> Go.Surface.sliceOf t ; (precedence := typeLevel)
  "*" e <==> Go.Surface.star e ; (precedence := typeLevel)
  x "." f <==> Go.Surface.SExpr.sel x (Go.Surface.selName f) ; (precedence := primaryLevel)

  -- `x T`: a parameter or the receiver (`Go.Surface.nameType`).
  x t <==> Go.Surface.nameType x t ; (precedence := paramLevel)

  -- `in` as a parameter name, as in `go`: `sha512.Digest.Sum(in []byte)`
  -- names its parameter `in`, a keyword to Lean's tokenizer, which never
  -- hands it to `identCast`.
  "in" <==> Go.Surface.SExpr.ident "in"

  -- `x ...T`: a variadic parameter, as `checkInitialized(points ...*Point)`
  -- declares (`Go.Surface.varParam`). It has no `ParamLeft` instance, so
  -- it stands only last in a list, and no bare name may join its group
  -- (`Go.Surface.JoinOk`: `a, b ...T` is refused, as Go's type checker
  -- refuses it), so it is the one final parameter Go requires; a head with one is
  -- marked `variadic` and holds the group's type as `[]T`
  -- (`Go.Surface.sigOf`, `Go.Surface.SSig.variadic`). `...*T` has a rule
  -- of its own: with the first rule alone, `points ...*Point` fails to
  -- parse while `points ... *Point` parses (measured), so the scanner does
  -- not split `...*` there; the second rule names it as one atom and reads
  -- the pointee as `*` does.
  x "..." t <==> Go.Surface.varParam x t ; (precedence := paramLevel)
  x "...*" t <==> Go.Surface.varParam x (Go.Surface.star t) ; (precedence := paramLevel)

  -- The parameter comma. RIGHT-associative, so that `a, b *T, cond int` is
  -- `a , ((b *T) , (cond int))` and a run of bare names joins the group of
  -- the typed name after it (`Go.Surface.paramJoin`). The list sits in the
  -- delimited `(`…`)` slot, which takes the comma's node (60).
  a "," b <==> Go.Surface.paramJoin a b ; (precedence := paramSepLevel) (rightAssociative := true)

  -- `func name(params) result` and `func (r T) name(params) result`, with
  -- the parameter list and the one unnamed result each optional: eight
  -- rules, since a slot cannot be empty. A parenthesized list of unnamed
  -- results, `(*Block, error)`, is read by the parenthesized result rules
  -- below.
  -- A rule with a parameter list builds the head with `Go.Surface.sigOf`,
  -- which takes the variadic mark from the list (`x ...T` last).
  "func" n "(" ")" <==> Go.Surface.SSig.mk none (Go.Surface.identName n) [] [] [] false
    ; (precedence := typeDeclLevel)
  "func" n "(" ps ")" <==> Go.Surface.sigOf none (Go.Surface.identName n) ps [] []
    ; (precedence := typeDeclLevel)
  "func" n "(" ")" r <==> Go.Surface.SSig.mk none (Go.Surface.identName n) [] [Go.Surface.typeOf r] [] false
    ; (precedence := typeDeclLevel)
  "func" n "(" ps ")" r <==>
    Go.Surface.sigOf none (Go.Surface.identName n) ps [Go.Surface.typeOf r] []
    ; (precedence := typeDeclLevel)
  "func" "(" rv ")" n "(" ")" <==>
    Go.Surface.SSig.mk (Go.Surface.recvOf rv) (Go.Surface.identName n) [] [] [] false
    ; (precedence := typeDeclLevel)
  "func" "(" rv ")" n "(" ps ")" <==>
    Go.Surface.sigOf (Go.Surface.recvOf rv) (Go.Surface.identName n) ps [] []
    ; (precedence := typeDeclLevel)
  "func" "(" rv ")" n "(" ")" r <==>
    Go.Surface.SSig.mk (Go.Surface.recvOf rv) (Go.Surface.identName n) [] [Go.Surface.typeOf r] [] false
    ; (precedence := typeDeclLevel)
  "func" "(" rv ")" n "(" ps ")" r <==>
    Go.Surface.sigOf (Go.Surface.recvOf rv) (Go.Surface.identName n) ps
      [Go.Surface.typeOf r] []
    ; (precedence := typeDeclLevel)

  -- A parenthesized result list: named results, `func Add64(x, y, carry
  -- uint64) (sum, carryOut uint64)`, a parameter list in parentheses,
  -- grouped by the same comma rule, which go in `namedResults`; or, since
  -- the AES block cipher path, a list of unnamed result types, `func New(key
  -- []byte) (*Block, error)`, which the comma builds as an `UTypes` and which
  -- go in `results` (`Go.Surface.ResultList`). Four rules, for a function and
  -- a method, each with and without a parameter list. A result slot cannot
  -- begin with `(` otherwise, since no type rule here opens with one, so
  -- these do not compete with the unnamed-result rules above. A single type
  -- in parentheses, `(int)`, has no `ResultList` instance and is refused, as
  -- is a list that mixes names and bare types.
  "func" n "(" ps ")" "(" rs ")" <==>
    Go.Surface.sigWith none (Go.Surface.identName n) ps rs
    ; (precedence := typeDeclLevel)
  "func" "(" rv ")" n "(" ps ")" "(" rs ")" <==>
    Go.Surface.sigWith (Go.Surface.recvOf rv) (Go.Surface.identName n) ps rs
    ; (precedence := typeDeclLevel)
  "func" n "(" ")" "(" rs ")" <==>
    Go.Surface.sigWith0 none (Go.Surface.identName n) rs
    ; (precedence := typeDeclLevel)
  "func" "(" rv ")" n "(" ")" "(" rs ")" <==>
    Go.Surface.sigWith0 (Go.Surface.recvOf rv) (Go.Surface.identName n) rs
    ; (precedence := typeDeclLevel)

external go_typedecl (numberCast := Go.Surface.SExpr.lit) (identCast := Go.Surface.SExpr.ident) (numberSyntax := "go") (lexicalSyntax := "go") where
  -- Types, as in `go`, and `struct { … }`, whose fields are `x T` items
  -- separated by `;`, as a struct written on one line separates them. An
  -- embedded field, `struct { block }`, is a bare identifier among them,
  -- which needs no rule: DSLean hands it over as `SExpr.ident`, and the
  -- field-list builders read it as the field `block block`
  -- (`Go.Surface.embedField`, since the AES block cipher path). A field list
  -- of several names (`a, b T`) and a tag have no rule; no pinned struct has
  -- one, and `go-oracle asts` refuses them.
  -- The braces carry `blockBody` (DSLean change 10): the field list's nodes
  -- sit below the delimited floor of 60 (see `Precedence.typeSepLevel`), and
  -- the option's first alternative parses the slot at 0 when `}` follows.
  "[" n "]" t <==> Go.Surface.arrayOf n t ; (precedence := typeLevel)
  "[" "]" t <==> Go.Surface.sliceOf t ; (precedence := typeLevel)
  "*" e <==> Go.Surface.star e ; (precedence := typeLevel)
  x "." f <==> Go.Surface.SExpr.sel x (Go.Surface.selName f) ; (precedence := primaryLevel)
  "struct" "{" "}" <==> Go.Surface.structEmpty ; (precedence := typeLevel)
  "struct" "{" fs "}" <==> Go.Surface.structOf fs ; (precedence := typeLevel) (blockBody := true)

  -- `x T`: a struct field.
  x t <==> Go.Surface.nameType x t ; (precedence := fieldLevel)

  -- `type T U` and `type T = U`: a definition and an alias, which are
  -- different declarations. Lean's longest match tells them apart: on
  -- `type T = U` the definition rule fails at `=`.
  "type" n t <==> Go.Surface.typeDefn n t ; (precedence := typeDeclLevel)
  "type" n "=" t <==> Go.Surface.typeAlias n t ; (precedence := typeDeclLevel)

  -- `;` between struct fields and between declarations, which the normalizer
  -- writes where Go's semicolon rule puts one (`Go.Surface.DeclJoin` keeps
  -- the two kinds of list apart). Left-associative, so a list is flat.
  a ";" b <==> Go.Surface.declJoin a b ; (precedence := typeSepLevel)

external go_package (identCast := Go.Surface.SExpr.ident) (lexicalSyntax := "go") where
  -- `package fiat`: the package name. The name must be an identifier
  -- (`Go.Surface.IdentName`).
  "package" x <==> Go.Surface.identName x
