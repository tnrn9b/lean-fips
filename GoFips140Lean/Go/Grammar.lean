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

end Precedence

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
