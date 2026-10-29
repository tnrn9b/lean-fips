/-
  Go/StmtBuilders.lean — the functions the statement rules in `Go/Grammar.lean`
  target, instead of targeting `GoStmt` constructors directly.

  Split out of `Grammar.lean` in Task 8's fix round so the grammar file holds
  the rule table and this one holds the logic the rules call. Nothing here
  knows about DSLean; it is ordinary Lean over `Go/Syntax.lean`, which is why
  it can be unit-tested directly.

  Two jobs, and both exist to keep out-of-fragment Go from being silently
  mistranslated:

  * The `mk*` builders bridge a `GoExpr` slot to a `GoStmt` constructor that
    wants a `String`, refusing rather than fabricating a name.
  * `containsReject` lets a caller see a refusal that `evalStmt` would never
    reach, which is the gap the builders alone do not close.
-/
import GoFips140Lean.Go.Syntax

namespace Go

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
  `rejectStmt`, which `evalStmts` refuses when executed — and which
  `containsReject` finds whether executed or not.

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
