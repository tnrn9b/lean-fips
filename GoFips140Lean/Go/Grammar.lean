/-
  Go/Grammar.lean — the DSLean rule table mapping Go concrete syntax to the
  AST in `Go/Syntax.lean`.

  These rules are a PARSER and nothing else. They map concrete syntax to
  constructors; they give no meaning to anything. `Go.evalExpr`
  (`Go/Semantics.lean`) is what assigns meaning, and it is deliberately
  partial, so a string can parse into a well-formed `GoExpr` that evaluates to
  `none`. Keeping the two separate is what lets the semantics refuse
  out-of-fragment code instead of the grammar guessing at it.

  Task 8 extends this file with the statement fragment. The sections below are
  ordered so that addition is additive: the precedence ladder is stated once,
  in `Precedence`, and the statement rules will sit in their own section after
  the expression rules rather than interleaved with them.
-/
import DSLean
import GoFips140Lean.Go.Syntax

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

  So the category name `go` is global, which is also what Tasks 8 and 9 want:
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

  Unary `^` (bitwise NOT) and unary `-` bind tighter than every binary
  operator. `x[i]`, `len(x)`, `min(a, b)` and the conversions `T(e)` are
  primaries and bind tightest of all.

  The ladder is encoded as `(precedence := k)` on each rule, NOT by
  declaration order — declaration order carries no precedence in DSLean. The
  `k` values below are spaced by two and leave the `&&` and `||` rungs vacant,
  because `GoBinOp` has no logical conjunction or disjunction and the fragment
  does not admit them.

  Spacing by two is HEADROOM, NOT NECESSITY. Spacing by one was tried and the
  whole of `Tests/GrammarExpr.lean` passes at levels 0/1/2/3/4/5/6, so nothing
  here depends on the gap. The mechanism is why: a rule declared at `k` gets
  node precedence `60 + k` and requires `61 + k` of its right operand, so a
  looser operator at `j < k` can never satisfy it at ANY spacing. The gap buys
  room to insert a level later — Go's `&&` and `||` rungs are already named and
  vacant — without renumbering the rules below them.

  Division and remainder (`/`, `%`) are Go level 5 but are absent from
  `GoBinOp` and so from this table; a Go body using them fails to parse, which
  is the intended behaviour (Task 8's rejection corpus is the general form of
  this). Were they added, they would take `mulLevel`. -/
namespace Precedence

/-- Go level 1, `||`. Vacant: not in the fragment. -/
def orOrLevel : Nat := 0
/-- Go level 2, `&&`. Vacant: not in the fragment. -/
def andAndLevel : Nat := 2
/-- Go level 3, the comparisons. -/
def cmpLevel : Nat := 4
/-- Go level 4, `+ - | ^`. -/
def addLevel : Nat := 6
/-- Go level 5, `* / % << >> & &^`. -/
def mulLevel : Nat := 8
/-- Unary `^` and `-`: tighter than every binary operator. -/
def unaryLevel : Nat := 10
/-- Indexing `x[i]`: a primary, tightest. -/
def primaryLevel : Nat := 12

/-! ### The statement rungs (Task 8)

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
  operand; the expression rules run from `cmpLevel = 4` (node 64) up to
  `primaryLevel = 12` (node 72), and the loosest of them is 64. Measured with
  statements ABOVE the ladder at 14: the demand is 75, nothing supplies it,
  and `a = q ^ r` fails with "Type mismatch when filling in blank 'a' … got
  mkAssign (GoExpr.var "a") (GoExpr.var "q")" — the slot took the bare `a`,
  the `^ r` fell to the sequencing rule, and that tried to append a `GoExpr`
  to a `List GoStmt`. Every compound right-hand side in `constant_time.go`
  hits this.

  **2. `stmtLevel` must be at least 0, because the `for` init slot is
  delimited.** `"for" init ";" cnd ";" post "++" "{" body "}"` has an atom on
  each side of `init`, so that slot takes the flat 60 and will not accept a
  node below it. Measured at `stmtLevel = -1`: a statement rule's node is 59,
  the init slot refuses it, and the whole loop fails with "expected ';'". The
  two constraints together pin `stmtLevel = 0` exactly — there is no slack.

  **3. `seqLevel` must be strictly below 0.** Two reasons, both measured:
  below `stmtLevel`, or the sequencing rule's own operands demand what a
  statement rule cannot supply and a two-statement list fails; and below the
  delimited floor of 60, or the sequencing rule can fill the middle slot of
  `"var" x "byte"` — at `seqLevel = 0` that gives `var v byte` the reading
  "`var`, then the sequence `v byte`", which then wants the `byte`
  conversion's open paren and fails with "unexpected end of input; expected
  '('". At −1 the sequencing node is 59, below the floor, and both go away.

  Sequencing being the loosest rule in the table is also what makes a
  statement list parse FLAT rather than right-nested.

  ### One known limitation, forced by constraints 2 and 3 together

  Constraint 3 puts the sequencing node at 59, BELOW the delimited floor of
  60. The `for` rule's body slot is delimited too (`"{" body "}"`), so it
  refuses the sequencing node for exactly the same reason `"var" x "byte"`'s
  middle slot must. The result is that **a loop body holds exactly one
  statement**: `for i := 0; i < n; i++ { a = b; c = d }` fails with "expected
  '}'", and the empty body `{ }` fails too (there is no empty-statement
  constructor for it to produce).

  Both are legal Go and both are outside what this grammar parses, so they are
  pinned as refusals in `Tests/Rejection.lean` rather than quietly left to be
  found.

  **Not reconcilable by renumbering.** Constraint 3 needs sequencing below 60
  (or `var v byte` mis-parses); the body slot needs it at or above 60 (or a
  two-statement body fails). Measured across (0,−1), (1,−1), (0,−2), (1,−2),
  (2,−1) — all give exactly this failure and nothing else — and (0,0), (1,0),
  (2,0), (2,1), (4,0), which trade it for 31 or 45 failures including the real
  bodies. `(rightAssociative := true)` on the sequencing rule changes nothing.

  A fix would need a third DSLean change: exempting a slot from the delimited
  floor, or giving the `for` body its own sequencing rule. Neither is needed
  here — **both bodies this slice must parse have single-statement loops**,
  and both parse, which `Tests/GrammarStmt.lean` pins against Task 6's
  hand-built fixtures. A later slice with a multi-statement loop body will
  have to take that change, and should find this note rather than the
  symptom.

  **Consequence worth noting.** `stmtLevel = 0` is the rung `Precedence`
  reserves for Go's `||`. The two cannot collide, because `GoBinOp` has no
  logical connectives and `Tests/Rejection.lean` pins `a || b` as refused. If
  a later slice adds `||`, it needs its own rung and these three constraints
  re-checked, not a renumbering. -/

/-- Statements: 0, the lowest rung the delimited `for` init slot accepts and
    the highest at which an operand slot still takes a whole expression.
    Pinned exactly by those two constraints; see the note above. -/
def stmtLevel : Int := 0
/-- Statement sequencing: below `stmtLevel` and below the delimited-slot
    floor of 60. The loosest rule in the table. -/
def seqLevel : Int := -1

end Precedence

/-! # Statement builders: why the targets are functions, not constructors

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
     `evalStmts` refuses in every state.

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

/-- A statement the evaluator refuses unconditionally. The target for any
    shape the grammar can parse but the fragment does not model.

    `var x []byte` is the shape: Go's zero slice is `nil`, which the fragment
    does not have, so `evalStmts` returns `GoPanic.typeError` for it in every
    state. `Tests/SemanticsStmt.lean` pins that (Task 6) and
    `Tests/Rejection.lean` re-pins it, so nothing here rests on a fact proved
    only elsewhere. -/
def rejectStmt : GoStmt := .varDecl "" (.slice .byte)

/-- `x = e`, when `x` really is an identifier. -/
def mkAssign : GoExpr → GoExpr → List GoStmt
  | .var x, e => [.assign x e]
  | _, _ => [rejectStmt]

/-- `x := e`, when `x` really is an identifier. -/
def mkDefine : GoExpr → GoExpr → List GoStmt
  | .var x, e => [.define x e]
  | _, _ => [rejectStmt]

/-- `x op= e`, when `x` really is an identifier. -/
def mkCompound (op : GoBinOp) : GoExpr → GoExpr → List GoStmt
  | .var x, e => [.compound op x e]
  | _, _ => [rejectStmt]

/-- `var x T`, when `x` really is an identifier. -/
def mkVarDecl (t : GoType) : GoExpr → List GoStmt
  | .var x => [.varDecl x t]
  | _ => [rejectStmt]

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
  `mkForCount` checks them. Anything that is not the counted loop becomes
  `rejectStmt`, which `evalStmts` refuses unconditionally.

  **Why a refusal rather than an approximation.** `for i := 0; i <= n; i++`
  runs one more iteration than `forCount` models and `for i := 0; i < n; i--`
  does not terminate where `forCount` does. Reading either as `forCount`
  would be a silent disagreement with Go on an accepted program, which is the
  one outcome the fragment must never produce. `Tests/Rejection.lean` pins
  every near-miss header. -/

/-- `for init ; cond ; post++ { body }` as a `forCount`, if and only if it
    really is the counted loop: `init` is `i := 0`, `cond` is `i < bound` for
    that same `i`, and `post` is that same `i`. Otherwise `rejectStmt`.

    The `.lit 0` test is on the UNTYPED literal, which is what `0` parses to —
    Go's `i := 0` gives `i` the type of `len(x)` (`int`) by inference, and
    `forCount` binds the counter as `GoValue.i64` for exactly that reason
    (Task 6's hand-off 1). A typed `i := int(0)` is therefore NOT this loop
    and is refused; `constant_time.go` writes the untyped form. -/
def mkForCount (init : List GoStmt) (cnd : GoExpr) (post : GoExpr)
    (body : List GoStmt) : List GoStmt :=
  match init, cnd, post with
  | [.define i (.lit 0)], .bin .lt (.var j) bound, .var k =>
      if i == j && i == k then [.forCount i bound body] else [rejectStmt]
  | _, _, _ => [rejectStmt]

end Go

/-! # The `go` category

  `numberCast := GoExpr.lit` sends a Go integer literal to `GoExpr.lit`, and
  `identCast := GoExpr.var` sends a Go identifier to `GoExpr.var`. Both are
  needed and neither is optional:

  * Without `numberCast`, DSLean's numeral route returns a bare `Nat` and tries
    to find a `NatCast` to the ambient type. Task 2 established that a numeric
    leaf does not pick up a non-`Nat` `OfNat`/`NatCast` from context, so the
    numeral would not reach `GoExpr` at all.
  * Without `identCast`, DSLean resolves a parsed identifier as a LEAN
    identifier in the ambient local context. A Go variable name is data, not a
    reference into Lean's scope: `x` must become `GoExpr.var "x"` whatever (if
    anything) Lean has in scope under that name. `identCast` is a `-- GOFIPS`
    addition to DSLean for exactly this; see `NOTES.md`.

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
  leaf-determined types with no inference (Review Focus 3: fail, do not
  default) — and `litLike` is not being widened for Task 7.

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
  with the conversion or `litLike` is widened under its own review.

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

  ## Conversion and builtin names are reserved in this grammar

  `len`, `min`, `byte`, `uint8`, `uint32`, `uint64`, `int32`, `int64` and
  `int` are declared as ATOMS below, so they cannot be used as Go variable
  names in text this grammar parses — `uint32` in an operand position is the
  head of a conversion rule, not a `GoExpr.var`. Go itself permits them as
  identifiers (they are predeclared, not keywords), so a body that shadows one
  is outside the fragment. `constant_time.go` shadows none of them. (These
  atoms are scoped to the `go` category and do NOT become Lean keywords:
  `Prelude.lean` defines `uint32`, `int` and `byte` as abbrevs and both
  continue to work.)

  ## `byte` and `uint8`

  Both are declared, and they map to the distinct `GoType.byte` and
  `GoType.uint8` constructors, because `Go/Syntax.lean` keeps them distinct in
  syntax as Go source text does. `evalExpr` treats them as one type. -/

open Go.Precedence

external go (numberCast := Go.GoExpr.lit) (identCast := Go.GoExpr.var) where
  -- Go level 3: comparisons. Non-associative in Go (`a < b < c` is a type
  -- error, not a parse error), so they are declared left-associative here and
  -- the type error is left to `evalExpr`, which refuses a comparison whose
  -- operand is a `bool`.
  a "==" b <==> Go.GoExpr.bin .eq a b ; (precedence := cmpLevel)
  a "!=" b <==> Go.GoExpr.bin .ne a b ; (precedence := cmpLevel)
  a "<" b  <==> Go.GoExpr.bin .lt a b ; (precedence := cmpLevel)
  a "<=" b <==> Go.GoExpr.bin .le a b ; (precedence := cmpLevel)
  a ">" b  <==> Go.GoExpr.bin .gt a b ; (precedence := cmpLevel)
  a ">=" b <==> Go.GoExpr.bin .ge a b ; (precedence := cmpLevel)

  -- Go level 4: `+ - | ^`. Note `|` and `^` are HERE, with `+`, not below it.
  a "+" b <==> Go.GoExpr.bin .add a b ; (precedence := addLevel)
  a "-" b <==> Go.GoExpr.bin .sub a b ; (precedence := addLevel)
  a "|" b <==> Go.GoExpr.bin .or a b  ; (precedence := addLevel)
  a "^" b <==> Go.GoExpr.bin .xor a b ; (precedence := addLevel)

  -- Go level 5: `* << >> & &^`. Note `&` is HERE, tighter than `+`.
  a "*" b  <==> Go.GoExpr.bin .mul a b    ; (precedence := mulLevel)
  a "<<" b <==> Go.GoExpr.bin .shl a b    ; (precedence := mulLevel)
  a ">>" b <==> Go.GoExpr.bin .shr a b    ; (precedence := mulLevel)
  a "&" b  <==> Go.GoExpr.bin .and a b    ; (precedence := mulLevel)
  a "&^" b <==> Go.GoExpr.bin .andNot a b ; (precedence := mulLevel)

  -- Unary. Go spells bitwise NOT `^`, not `~`; the binary `^` above is xor.
  "^" e <==> Go.GoExpr.bnot e ; (precedence := unaryLevel)
  "-" e <==> Go.GoExpr.neg e  ; (precedence := unaryLevel)

  -- Primaries.
  "(" e ")" <==> e
  s "[" i "]" <==> Go.GoExpr.index s i ; (precedence := primaryLevel)
  "len" "(" e ")" <==> Go.GoExpr.len e
  "min" "(" a "," b ")" <==> Go.GoExpr.min2 a b

  -- Conversions, one per integer type in `GoType`. `slice` is absent: Go has
  -- no conversion from an integer expression to a slice, and `evalExpr`
  -- refuses one, so there is nothing for a rule to denote.
  "byte" "(" e ")" <==> Go.GoExpr.conv .byte e
  "uint8" "(" e ")" <==> Go.GoExpr.conv .uint8 e
  "uint32" "(" e ")" <==> Go.GoExpr.conv .uint32 e
  "uint64" "(" e ")" <==> Go.GoExpr.conv .uint64 e
  "int32" "(" e ")" <==> Go.GoExpr.conv .int32 e
  "int64" "(" e ")" <==> Go.GoExpr.conv .int64 e
  "int" "(" e ")" <==> Go.GoExpr.conv .int e

  -- ## Statements (Task 8)
  --
  -- Every statement rule yields a SINGLETON `List GoStmt`, and the sequencing
  -- rule at the bottom appends. So a statement list is flat, and a rule needs
  -- no notion of "the rest of the block".
  --
  -- All of these sit at `stmtLevel`, above every expression level, so an
  -- operand position accepts a whole expression. Sequencing sits at
  -- `seqLevel`, one rung below, which is what makes the list flat rather than
  -- right-nested; see the note in `Precedence`.
  --
  -- The assignment-target slots (`x` in `assign`, `define`, `compound`, and
  -- the `varDecl` name) are `String`, not `GoExpr`, while `identCast` makes a
  -- parsed identifier a `GoExpr.var`. The rules therefore target the PARTIAL
  -- BUILDERS above — `Go.mkAssign` and friends — which pattern-match the
  -- identifier out and send anything else to `Go.rejectStmt`. See the note
  -- above `rejectStmt` for the two routes that do not work and for why the
  -- builders return `List GoStmt` rather than `String`. No DSLean change was
  -- needed.

  -- `var x T`. One rule per scalar type in `GoType`; `slice` is absent
  -- because Go's zero slice is `nil`, which the fragment does not have and
  -- `evalStmts` refuses.
  "var" x "byte" <==> Go.mkVarDecl .byte x     ; (precedence := stmtLevel)
  "var" x "uint8" <==> Go.mkVarDecl .uint8 x   ; (precedence := stmtLevel)
  "var" x "uint32" <==> Go.mkVarDecl .uint32 x ; (precedence := stmtLevel)
  "var" x "uint64" <==> Go.mkVarDecl .uint64 x ; (precedence := stmtLevel)
  "var" x "int32" <==> Go.mkVarDecl .int32 x   ; (precedence := stmtLevel)
  "var" x "int64" <==> Go.mkVarDecl .int64 x   ; (precedence := stmtLevel)
  "var" x "int" <==> Go.mkVarDecl .int x       ; (precedence := stmtLevel)

  -- `x := e` and `x = e`. Distinct statements: `:=` declares (and shadows),
  -- `=` updates in place and is refused on an undeclared name.
  x ":=" e <==> Go.mkDefine x e ; (precedence := stmtLevel)
  x "=" e <==> Go.mkAssign x e  ; (precedence := stmtLevel)

  -- `x[i] = e` writes through the slice into the backing array. Its target is
  -- a `GoExpr`, not a `String`, so an arbitrary expression is admissible here
  -- in a way it is not on the left of a plain `=`.
  s "[" i "]" "=" e <==> [Go.GoStmt.assignIdx s i e] ; (precedence := stmtLevel)

  -- `x op= e`, one per compound operator Go actually spells. Go has no
  -- compound COMPARISON, so `GoBinOp`'s six comparisons get no rule — which
  -- is why `Tests/SemanticsStmt.lean`'s refusal of `.compound .lt` cannot
  -- arise from source text.
  x "|=" e <==> Go.mkCompound .or x e      ; (precedence := stmtLevel)
  x "^=" e <==> Go.mkCompound .xor x e     ; (precedence := stmtLevel)
  x "&=" e <==> Go.mkCompound .and x e     ; (precedence := stmtLevel)
  x "&^=" e <==> Go.mkCompound .andNot x e ; (precedence := stmtLevel)
  x "+=" e <==> Go.mkCompound .add x e     ; (precedence := stmtLevel)
  x "-=" e <==> Go.mkCompound .sub x e     ; (precedence := stmtLevel)
  x "*=" e <==> Go.mkCompound .mul x e     ; (precedence := stmtLevel)
  x "<<=" e <==> Go.mkCompound .shl x e    ; (precedence := stmtLevel)
  x ">>=" e <==> Go.mkCompound .shr x e    ; (precedence := stmtLevel)

  -- `return e` and a bare `return`. The bare form must be declared AFTER the
  -- valued one is irrelevant (declaration order carries no precedence), but
  -- the two are told apart by whether an expression follows.
  "return" e <==> [Go.GoStmt.ret e] ; (precedence := stmtLevel)
  "return" <==> [Go.GoStmt.retVoid] ; (precedence := stmtLevel)

  -- `if c { return e }` and `if c { panic("…") }`. These are GUARDS: control
  -- either leaves the function or falls through. There is no `else` arm and
  -- no general conditional, because `GoStmt` has neither — a plain `if` with
  -- an ordinary body is outside the fragment and must fail, which
  -- `Tests/Rejection.lean` pins.
  "if" c "{" "return" e "}" <==> [Go.GoStmt.ifReturn c e] ; (precedence := stmtLevel)

  -- The panic message is matched as fixed ATOMS, not as a string literal:
  -- DSLean has no `str` leaf in an external category, and an atom may not
  -- BEGIN with `"` (measured: `invalid atom`), though it may contain one. So
  -- the one message `constant_time.go` panics with is spelled out, and any
  -- other message fails to parse. That is the honest reading — `GoExpr` has
  -- no string constructor, so the fragment genuinely admits this one panic
  -- and no other. See NOTES.md.
  "if" c "{" "panic" "(\"subtle:" "slices" "have" "different" "lengths\")" "}"
    <==> [Go.GoStmt.ifPanic c "subtle: slices have different lengths"]
    ; (precedence := stmtLevel)

  -- `for init ; cond ; post++ { body }`. The three clauses are parsed
  -- generically and checked by `Go.mkForCount`, because DSLean rejects a
  -- repeated variable name on a left-hand side and so the parser cannot
  -- require the three occurrences of the counter to agree. A header that is
  -- not the counted loop becomes `Go.rejectStmt`, which `evalStmts` refuses.
  -- See the note above `mkForCount`.
  "for" init ";" cnd ";" post "++" "{" body "}"
    <==> Go.mkForCount init cnd post body ; (precedence := stmtLevel)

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
  -- in `Tests/GrammarExpr.lean`, including Review Focus 1's own guard. Every
  -- one is a case where a binary operator at the start of an item could
  -- instead be read as a unary one, so the ambiguity is structural and not a
  -- precedence accident: it survives every `stmtLevel`/`seqLevel` pair tried
  -- (0/−1, 0/−2, 1/−1, 2/−1, 0/−3, 0/−5, 0/−10, 13/−1 — all 37).
  --
  -- An ambiguous expression grammar is disqualifying. A newline atom is not
  -- available either (`invalid atom`). So the separator is `;`, which leaves
  -- Task 7's table untouched — checked, all of `Tests/GrammarExpr.lean`
  -- passes — at the price that the input text must carry semicolons the
  -- stdlib file does not. That is a REAL deviation and it is Task 9's
  -- problem: see the note in `Tests/GrammarStmt.lean` and NOTES.md.
  --
  -- This is NOT a catch-all: both operands must themselves parse as statement
  -- lists, so it admits nothing a statement rule does not already admit.
  -- `Tests/Rejection.lean` depends on that.
  a ";" b <==> (a ++ b : List Go.GoStmt) ; (precedence := seqLevel)
