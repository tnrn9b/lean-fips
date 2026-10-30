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

  Task 8 extends this file with the statement fragment. The sections below are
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

end Go

/-! # The `go` category

  `(numberSyntax := "go")` makes DSLean decode a numeral by Go's
  integer-literal rules (`0x_FF`, `0o17`, legacy-octal `017`, `0b1010`,
  `1_000`), refusing a spelling Go refuses (`08`); see NOTES.md, "DSLean
  changes Phase 1 needed", and `Tests/Numerals.lean`. Without it DSLean
  reads decimal digits only.

  `numberCast := Go.Surface.SExpr.lit` sends a Go integer literal to
  `SExpr.lit`, and `identCast := Go.Surface.SExpr.ident` sends a Go
  identifier to `SExpr.ident` (they lower to `GoExpr.lit` and `GoExpr.var`,
  which is what the notes below call them). Both are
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

external go (numberCast := Go.Surface.SExpr.lit) (identCast := Go.Surface.SExpr.ident) (numberSyntax := "go") where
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

  -- Go level 5: `* << >> & &^`. Note `&` is HERE, tighter than `+`.
  a "*" b <==> Go.Surface.SExpr.binop "*" a b ; (precedence := mulLevel)
  a "<<" b <==> Go.Surface.SExpr.binop "<<" a b ; (precedence := mulLevel)
  a ">>" b <==> Go.Surface.SExpr.binop ">>" a b ; (precedence := mulLevel)
  a "&" b <==> Go.Surface.SExpr.binop "&" a b ; (precedence := mulLevel)
  a "&^" b <==> Go.Surface.SExpr.binop "&^" a b ; (precedence := mulLevel)

  -- Unary. Go spells bitwise NOT `^`, not `~`; the binary `^` above is xor.
  "^" e <==> Go.Surface.SExpr.unop "^" e ; (precedence := unaryLevel)
  "-" e <==> Go.Surface.SExpr.unop "-" e ; (precedence := unaryLevel)

  -- Primaries.
  "(" e ")" <==> e
  s "[" i "]" <==> Go.Surface.SExpr.index s i ; (precedence := primaryLevel)
  "len" "(" e ")" <==> Go.Surface.SExpr.call (Go.Surface.SExpr.ident "len") [e]
  "min" "(" a "," b ")" <==> Go.Surface.SExpr.call (Go.Surface.SExpr.ident "min") [a, b]

  -- Conversions, one per integer type in `GoType`. `slice` is absent: Go has
  -- no conversion from an integer expression to a slice, and `evalExpr`
  -- refuses one, so there is nothing for a rule to denote.
  "byte" "(" e ")" <==> Go.Surface.SExpr.call (Go.Surface.SExpr.ident "byte") [e]
  "uint8" "(" e ")" <==> Go.Surface.SExpr.call (Go.Surface.SExpr.ident "uint8") [e]
  "uint32" "(" e ")" <==> Go.Surface.SExpr.call (Go.Surface.SExpr.ident "uint32") [e]
  "uint64" "(" e ")" <==> Go.Surface.SExpr.call (Go.Surface.SExpr.ident "uint64") [e]
  "int32" "(" e ")" <==> Go.Surface.SExpr.call (Go.Surface.SExpr.ident "int32") [e]
  "int64" "(" e ")" <==> Go.Surface.SExpr.call (Go.Surface.SExpr.ident "int64") [e]
  "int" "(" e ")" <==> Go.Surface.SExpr.call (Go.Surface.SExpr.ident "int") [e]

  -- ## Statements (Task 8)
  --
  -- Every statement rule yields a SINGLETON `List Go.Surface.SStmt`, and the sequencing
  -- rule at the bottom appends. So a statement list is flat, and a rule needs
  -- no notion of "the rest of the block".
  --
  -- All of these sit at `stmtLevel`, above every expression level, so an
  -- operand position accepts a whole expression. Sequencing sits at
  -- `seqLevel`, one rung below, which is what makes the list flat rather than
  -- right-nested; see the note in `Precedence`.
  --
  -- The name slots of the surface `define` and `varDecl` are `String`, not
  -- `SExpr`, while `identCast` makes a parsed identifier a `SExpr.ident`.
  -- The rules therefore target the BUILDERS in `Go/StmtBuilders.lean` —
  -- `Go.Surface.mkDefine` and friends — which pattern-match the identifier
  -- out and send anything else to `Go.Surface.rejectStmt`, which `Go.lower`
  -- refuses. (`assign` and `compound` take `SExpr` targets, so their
  -- builders are total and `lower` checks the target.) Until Phase 1 these
  -- were the evaluated tree's partial builders, sending a non-name to
  -- `Go.rejectStmt`. See the note at the head of `Go/StmtBuilders.lean`
  -- ("Statement builders: why the targets are functions, not constructors")
  -- for the two routes that do not work and for why the
  -- builders return a statement list rather than `String`. No DSLean change was
  -- needed.

  -- `var x T`. One rule per scalar type in `GoType`; `slice` is absent
  -- because Go's zero slice is `nil`, which the fragment does not have and
  -- `evalStmts` refuses.
  "var" x "byte" <==> Go.Surface.mkVarDecl (.basic "byte") x ; (precedence := stmtLevel)
  "var" x "uint8" <==> Go.Surface.mkVarDecl (.basic "uint8") x ; (precedence := stmtLevel)
  "var" x "uint32" <==> Go.Surface.mkVarDecl (.basic "uint32") x ; (precedence := stmtLevel)
  "var" x "uint64" <==> Go.Surface.mkVarDecl (.basic "uint64") x ; (precedence := stmtLevel)
  "var" x "int32" <==> Go.Surface.mkVarDecl (.basic "int32") x ; (precedence := stmtLevel)
  "var" x "int64" <==> Go.Surface.mkVarDecl (.basic "int64") x ; (precedence := stmtLevel)
  "var" x "int" <==> Go.Surface.mkVarDecl (.basic "int") x ; (precedence := stmtLevel)

  -- `x := e` and `x = e`. Distinct statements: `:=` declares (and shadows),
  -- `=` updates in place and is refused on an undeclared name.
  x ":=" e <==> Go.Surface.mkDefine x e ; (precedence := stmtLevel)
  x "=" e <==> Go.Surface.mkAssign x e ; (precedence := stmtLevel)

  -- `x[i] = e` writes through the slice into the backing array; it lowers to
  -- `GoStmt.assignIdx`. It keeps its own rule, producing the same surface
  -- tree `x "=" e` would for an index target, so the text it matches is
  -- unchanged.
  s "[" i "]" "=" e <==> Go.Surface.mkAssign (Go.Surface.SExpr.index s i) e ; (precedence := stmtLevel)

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

  -- `return e` and a bare `return`. Declaration order is irrelevant here, as
  -- everywhere in this table — DSLean carries no precedence in it. The two
  -- rules are told apart by whether an expression follows the atom.
  "return" e <==> [Go.Surface.SStmt.ret [e]] ; (precedence := stmtLevel)
  "return" <==> [Go.Surface.SStmt.ret []] ; (precedence := stmtLevel)

  -- `if c { return e }` and `if c { panic("…") }`. These are GUARDS: control
  -- either leaves the function or falls through. There is no `else` arm and
  -- no general conditional, because `GoStmt` has neither — a plain `if` with
  -- an ordinary body is outside the fragment and must fail, which
  -- `Tests/Rejection.lean` pins.
  "if" c "{" "return" e "}" <==> [Go.Surface.SStmt.ifReturn c [e]] ; (precedence := stmtLevel)

  -- The panic message is matched as fixed ATOMS, not as a string literal:
  -- DSLean has no `str` leaf in an external category, and an atom may not
  -- BEGIN with `"` (measured: `invalid atom`), though it may contain one. So
  -- the one message `constant_time.go` panics with is spelled out, and any
  -- other message fails to parse. That is the honest reading — `GoExpr` has
  -- no string constructor, so the fragment genuinely admits this one panic
  -- and no other. See NOTES.md.
  "if" c "{" "panic" "(\"subtle:" "slices" "have" "different" "lengths\")" "}"
    <==> [Go.Surface.SStmt.ifPanic c "subtle: slices have different lengths"]
    ; (precedence := stmtLevel)

  -- `for init ; cond ; post++ { body }`. The three clauses are parsed
  -- generically and checked by `Go.Surface.mkForCount`, because DSLean rejects a
  -- repeated variable name on a left-hand side and so the parser cannot
  -- require the three occurrences of the counter to agree. A header that is
  -- not the counted loop becomes `Go.Surface.rejectStmt`, which `Go.lower`
  -- refuses wherever it sits.
  -- See the note above `mkForCount` in `Go/StmtBuilders.lean`.
  "for" init ";" cnd ";" post "++" "{" body "}"
    <==> Go.Surface.mkForCount init cnd post body ; (precedence := stmtLevel)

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
  --
  -- **Depth.** The parse is a LEFT-nested chain of these nodes, one per `;`
  -- (the list it elaborates to is flat). The shape is unchanged in Phase 1:
  -- right nesting would be a chain just as deep, so neither bounds anything.
  -- What bounds elaboration depth is DSLean's `elabExternal`, which since
  -- Phase 1 elaborates a chain of same-kind nodes bottom-up in a loop when
  -- the rule's target has no binder, as this one has none (`-- GOFIPS`, see
  -- NOTES.md). So a body's statement count does not count against the depth
  -- cap of 1000. `Tests/GrammarScale.lean` pins 1,600.
  a ";" b <==> (a ++ b : List Go.Surface.SStmt) ; (precedence := seqLevel)
