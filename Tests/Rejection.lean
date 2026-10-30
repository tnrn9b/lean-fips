import GoFips140Lean.Go.Grammar
import GoFips140Lean.Go.Semantics
import Tests.Lower

/-! # The rejection corpus (Task 8)

**Since Phase 1 the grammar parses into the surface tree** (`Go/Surface.lean`).
Every parse below is read through `GoTest.lx` or `GoTest.ls`
(`Tests/Lower.lean`), which lower it onto the evaluated tree, so the trees
pinned here are the ones pinned before. Where a note says a text parses to
`Go.rejectStmt`, it now parses to a surface statement that `Go.lower`
refuses, and `GoTest.ls` marks that statement `Go.rejectStmt`; the derivation
itself (`Go.lowered`) refuses the whole body instead.

Spec success criterion 2: **out-of-fragment Go is rejected, not silently
mistranslated.** This file is what makes that a property rather than an
intention.

## What makes it work, and what would break it

The corpus passes only because `Go/Grammar.lean` declares **no catch-all
rule**. Every rule names its shape; anything not named fails. Adding a rule
that matches arbitrary input — an `e <==> e` identity, an `"anything" x`
escape hatch — would make every check below pass vacuously while the property
it protects quietly disappeared. Do not add one.

The statement rules' targets are the builders `Go.Surface.mkAssign`,
`mkDefine`, `mkCompound` and `mkVarDecl`, which with `Go.lower` are the other
half of the same property: where the parser does admit a shape the fragment
cannot model, the builder or `lower` refuses it rather than fabricating a
plausible AST.
The alternative measured first — a total `GoExpr → String` extractor —
silently turned `a + b = c` into `assign "" (var "c")`.

## Three classes of refusal, kept apart

The file labels each, because they are not interchangeable:

1. **Rejected by the GRAMMAR.** No rule matches, so `fromExternal` throws at
   elaboration. These are the `#guard_msgs(error)` blocks.
2. **Rejected by a BUILDER.** The text parses, but a builder sees a shape it
   cannot model and yields `Go.rejectStmt`, which `evalStmts` refuses WHEN
   EXECUTED. Checked both by evaluating and, where control might not reach
   the statement at all, by `Go.containsReject` — see the section on
   unreachable refusals, which is where the weaker claim bites.
3. **Rejected by the SEMANTICS.** The text parses into a well-formed AST that
   `evalExpr` / `evalStmts` then refuses on its own rules. Also checked by
   evaluating.

Classes 2 and 3 are the dangerous ones, because the AST looks fine on
inspection. `a < b < c` is the mandated example of class 3: the expression
grammar PARSES it (Go rejects it outright as a type error), so the refusal has
to come from the evaluator, and it does.

## How the mechanism was verified to bite

`#guard_msgs(error)` compares the elaborator's actual message against the
docstring above it. It genuinely fails the build when a snippet unexpectedly
PARSES: measured by taking a snippet that does parse (`a = b`) and wrapping it
in a block expecting a parse error — `lake env lean` exits **1** with
"❌️ Docstring on `#guard_msgs` does not match generated message", showing the
expected line as `-` and nothing as `+`. So a future grammar change that
accidentally admits one of these breaks the build rather than passing
silently.

That is not a hypothetical here: the first draft of this file guessed the
messages, and the run that followed showed three snippets (`s.field`,
`a + b = c`, `len(x) = c`) producing NO error at all. All three are now in
their proper class below. The mechanism found them; it was not taken on trust.

The messages were then re-derived a second time, because the grammar's
sequencing rule changed mid-task from bare juxtaposition to an explicit `;`
(juxtaposition made the EXPRESSION grammar ambiguous and broke 37 guards in
`Tests/GrammarExpr.lean`; see the rule's own note in `Go/Grammar.lean`). Six
snippets' messages moved, and `goto done` moved from an elaborator refusal to
a parser one. Every message below is from a run against the grammar as it now
stands, not from the earlier shape.

The messages are therefore load-bearing text, not decoration. A note on their
shape: `parseExternal` reports an unconsumed tail as "unexpected trailing
characters <tail>" and a mid-input failure as "some (expected '<token>')" —
which one appears depends on how far the longest matching prefix reaches, so
they are not uniform and are not meant to be.

**If a toolchain bump makes many of these fail at once**, that is most likely
Lean rewording elaborator messages en masse, and the expected text does need
updating. Do NOT bulk-update first. Take a SAMPLE of the failures, confirm by
hand (`#check` the snippet and read the output) that each still fails to
parse and fails for the SAME reason, and only then update the text. Bulk
updating first would silently convert a real regression — a snippet the
grammar has started to accept — into a passing test, which is the one failure
this file exists to prevent. -/

open Go

def rStore : Store := { arrays := fun _ => #[] }
def rEnv : State :=
  { env := [("a", .i64 1), ("b", .i64 2), ("c", .i64 3)], store := rStore }
def rLoopState : State :=
  { env := [("n", .i64 3), ("m", .i64 2), ("v", .u8 0), ("q", .u8 1), ("w", .u8 0)]
  , store := rStore }

/-- Was this statement list refused when evaluated? Classes 2 and 3 are
    checked with this rather than by their parse. -/
def rRefused (ss : List GoStmt) : Bool :=
  match evalStmts rLoopState ss with
  | .error _ => true
  | .ok _ => false

/-! ## Class 1: the brief's five snippets

  Each is ordinary, idiomatic Go that this fragment does not model. None may
  be mistranslated into something that happens to parse. -/

/-! ### `go f()` — goroutines

  `GoStmt` has no concurrency constructor, and these theorems are about
  functional correctness only, so there is nothing for a rule to denote. -/

/-- error: Syntax error in input: unexpected trailing characters f() -/
#guard_msgs(error) in
#check (fromExternal go "go f()" : List Go.Surface.SStmt)

/-! ### `defer f()` — deferred calls

  Same: no constructor, and a deferred call changes WHEN the body's effects
  happen, which the statement semantics does not model. -/

/-- error: Syntax error in input: unexpected trailing characters f() -/
#guard_msgs(error) in
#check (fromExternal go "defer f()" : List Go.Surface.SStmt)

/-! ### `for i := range x { }` — the range loop

  `GoStmt.forCount` models exactly `for i := 0; i < bound; i++`. A range loop
  over a slice is a different iteration shape (and over a map an unordered
  one), so it is refused rather than approximated by a counted loop. The
  parser gets as far as wanting the counted loop's first `;`. -/

/-- error: Syntax error in input: some (expected ';') -/
#guard_msgs(error) in
#check (fromExternal go "for i := range x { }" : List Go.Surface.SStmt)

/-! ### `ch <- v` — channel send

  No channels in the fragment. `<-` is not `<` followed by `-`: it is not a
  token this grammar knows at all, so the longest match stops at `ch`. -/

/-- error: Syntax error in input: unexpected trailing characters <- v -/
#guard_msgs(error) in
#check (fromExternal go "ch <- v" : List Go.Surface.SStmt)

/-! ### `a, b := f()` — multiple assignment

  `GoStmt.define` binds ONE name, and Go's multi-value form also needs a call
  expression on the right, which `GoExpr` does not have. Refusing it matters
  more than it looks: a grammar that dropped the second name would silently
  model a different function. -/

/-- error: Syntax error in input: unexpected trailing characters , b := f() -/
#guard_msgs(error) in
#check (fromExternal go "a, b := f()" : List Go.Surface.SStmt)

/-! ## Class 3: `a < b < c`, the mandated case

  Go rejects `a < b < c` outright: `<` is non-associative in Go's grammar and
  `bool < c` is a type error. Task 7 found that this expression grammar
  PARSES it, as `.bin .lt (.bin .lt a b) c`, because the comparisons are
  declared left-associative at one level.

  So the refusal must come from the evaluator, and it does: `evalExpr` refuses
  a comparison whose operand is a `bool`. That is a genuine refusal (`none`),
  not a wrong answer — but it is worth being precise about what it does and
  does not establish. The AST is well formed and only turns into `none`
  downstream, which is exactly the failure mode `Tests/GrammarExpr.lean`'s
  negative-literal section exists to hunt. Pinned here as PARSE plus REFUSAL,
  so a later change that made `bool < c` evaluate would break this file. -/

-- It PARSES, left-associatively. This is the uncomfortable half.
#guard (GoTest.lx (fromExternal go "a < b < c"))
  = .bin .lt (.bin .lt (.var "a") (.var "b")) (.var "c")
-- And it is REFUSED: `bool < int` has no value.
#guard evalExpr rEnv (GoTest.lx (fromExternal go "a < b < c")) = none
-- The inner comparison alone is fine, so the refusal is about the chaining
-- and not about the operands being unusable.
#guard evalExpr rEnv (GoTest.lx (fromExternal go "a < b")) = some (GoValue.bool true)
-- Every chained comparison behaves the same way, not just `<`.
#guard evalExpr rEnv (GoTest.lx (fromExternal go "a == b == c")) = none
#guard evalExpr rEnv (GoTest.lx (fromExternal go "a <= b <= c")) = none
#guard evalExpr rEnv (GoTest.lx (fromExternal go "a > b > c")) = none
-- A bool reaching an ARITHMETIC operator is refused too — the same rule from
-- the other side: `(a < b) + 1` is not an int in Go either.
#guard evalExpr rEnv (GoTest.lx (fromExternal go "(a < b) + int(1)")) = none

/-! ## Class 2: a non-identifier on the left of an assignment

  **The case the partial builders exist for, and the one the parser does NOT
  catch.** `GoStmt.assign`, `define` and `compound` each hold a `String`, so
  the left-hand side must be an identifier. The parser admits `a + b = c` and
  `len(x) = c` — the first draft of this file expected parse errors for both
  and got none, which is how they were found — and `Go.mkAssign` then maps
  each to `Go.rejectStmt`.

  Had the builder been the total `GoExpr → String` extractor tried first,
  these two would have become `assign "" (var "c")`: out-of-fragment Go
  silently mistranslated, the one outcome this corpus exists to prevent.
  Measured, both spellings, before the builders were made partial.

  `x[i] = e` is NOT this case — it has its own `assignIdx` rule, whose target
  slot is legitimately a `GoExpr`. -/

-- They parse, to `rejectStmt`, NOT to a fabricated name.
#guard (GoTest.ls (fromExternal go "a + b = c")) = [Go.rejectStmt]
#guard (GoTest.ls (fromExternal go "len(x) = c")) = [Go.rejectStmt]
-- And `rejectStmt` is refused, so the parse cannot be used.
#guard rRefused (GoTest.ls (fromExternal go "a + b = c")) = true
#guard rRefused (GoTest.ls (fromExternal go "len(x) = c")) = true
-- Explicitly NOT the mistranslation the total extractor produced.
#guard (GoTest.ls (fromExternal go "a + b = c")) ≠ [.assign "" (.var "c")]
-- The same for `:=` and for a compound operator.
#guard (GoTest.ls (fromExternal go "a + b := c")) = [Go.rejectStmt]
#guard (GoTest.ls (fromExternal go "a + b |= c")) = [Go.rejectStmt]

-- `rejectStmt` really is refused in every state it is EXECUTED in, so the
-- checks above rest on something solid rather than on a coincidence of
-- `rLoopState`. (Where it is not executed it is not refused at all — the
-- section on unreachable refusals, below, is about exactly that.)
#guard (match evalStmts { env := [], store := rStore } [Go.rejectStmt] with
  | .error p => some p | .ok _ => none) = some GoPanic.typeError
#guard (match evalStmts rLoopState [Go.rejectStmt] with
  | .error p => some p | .ok _ => none) = some GoPanic.typeError
#guard (match evalStmts rEnv [Go.rejectStmt] with
  | .error p => some p | .ok _ => none) = some GoPanic.typeError

-- And the one that MUST still work, so the refusals above are not a blanket
-- ban on a compound assignment target.
#guard (GoTest.ls (fromExternal go "x[i] = c"))
  = [.assignIdx (.var "x") (.var "i") (.var "c")]
#guard (GoTest.ls (fromExternal go "a = c")) = [.assign "a" (.var "c")]

/-! ## The refusals the evaluator never reaches — and `containsReject`

  **The gap in class 2, and the sharpest finding of this task's review.**

  `evalStmt` refuses `rejectStmt` only when it REACHES it. A `rejectStmt` in a
  position control never visits is therefore not refused at all: the program
  runs to a clean answer with a mistranslated statement sitting in its AST.
  That is the silent-mistranslation outcome this whole file exists to prevent,
  arriving by the one route the builders do not block.

  Four positions, each measured ACCEPTING before `containsReject` existed.
  Every one is checked twice below: that it is indeed accepted when run (so
  the gap is real and not asserted), and that `containsReject` catches it
  anyway (so there is a remedy).

  **Task 9 must assert `containsReject ast = false` beside each embedded
  body.** A body whose unreachable corner is out of fragment is not a faithful
  embedding, even where the reachable part agrees with Go. -/

def rEmptyState : State :=
  { env := [("e", .sl ⟨0, 0, 0⟩), ("n", .i64 2), ("a", .u8 1), ("b", .u8 2)]
  , store := rStore }

/-- Did this statement list run to a clean `.ok`? The point of the four cases
    below is that this is `true` where it should not be. -/
def rAccepted (st : State) (ss : List GoStmt) : Bool :=
  match evalStmts st ss with
  | .ok _ => true
  | .error _ => false

/-! ### Position 1: a zero-iteration loop body

  `e` is empty, so the body never runs and its `rejectStmt` is never seen. -/

#guard (GoTest.ls (fromExternal go "for i := 0; i < len(e); i++ { a + b = c }"))
  = [.forCount "i" (.len (.var "e")) [Go.rejectStmt]]
-- Accepted when run: the gap, demonstrated rather than asserted.
#guard rAccepted rEmptyState (GoTest.ls (fromExternal go "for i := 0; i < len(e); i++ { a + b = c }"))
  = true
-- Caught anyway. This is the check that must accompany a parse.
#guard Go.containsRejectList (GoTest.ls (fromExternal go "for i := 0; i < len(e); i++ { a + b = c }"))
  = true

/-! ### Position 2: dead code after a `return` -/

#guard rAccepted rEmptyState (GoTest.ls (fromExternal go "return int(7); a + b = c")) = true
-- It even returns a plausible value.
#guard (match evalStmts rEmptyState (GoTest.ls (fromExternal go "return int(7); a + b = c")) with
  | .ok (_, v) => v | .error _ => none) = some (GoValue.i64 7)
#guard Go.containsRejectList (GoTest.ls (fromExternal go "return int(7); a + b = c")) = true

/-! ### Position 3: after a guard that fires — the one that matters

  A `ConstantTimeCompare`-shaped body with an out-of-fragment statement after
  the length guard. Called with mismatched lengths the guard fires, so the bad
  statement is never reached, and the function returns a perfectly plausible
  `0`. Nothing about the result says the body was not faithfully embedded.

  This is the case that makes `containsReject` necessary rather than tidy. -/

def rGuarded : List GoStmt :=
  GoTest.ls (fromExternal go "if len(x) != len(y) { return int(0) };
    a + b = c;
    return int(1)")

def rGuardStore : Store :=
  { arrays := fun i => if i = 0 then #[1, 2, 3, 4] else if i = 1 then #[1, 2, 3, 4] else #[] }

-- The mistranslated statement IS in the AST, in the middle.
#guard rGuarded = [ .ifReturn (.bin .ne (.len (.var "x")) (.len (.var "y")))
                      (.conv .int (.lit 0))
                  , Go.rejectStmt
                  , .ret (.conv .int (.lit 1)) ]
-- Mismatched lengths: the guard fires, and the answer is a clean `0`.
#guard (match runFn rGuarded ["x", "y"] [.sl ⟨0, 0, 2⟩, .sl ⟨1, 0, 4⟩] rGuardStore with
  | .ok (v, _) => v | .error _ => none) = some (GoValue.i64 0)
-- Equal lengths: control DOES reach it, and only then is it refused. So the
-- same body is faithful or not depending on the arguments — which is why a
-- run-time check is the wrong instrument.
#guard (match runFn rGuarded ["x", "y"] [.sl ⟨0, 0, 4⟩, .sl ⟨1, 0, 4⟩] rGuardStore with
  | .error p => some p | .ok _ => none) = some GoPanic.typeError
-- `containsReject` does not care which: it looks at the tree.
#guard Go.containsRejectList rGuarded = true

/-! ### Position 4: a bad INNER `for` header in a zero-iteration outer loop

  The inner header is `j <= n`, which is not `forCount`, so `mkForCount` gives
  `rejectStmt`. The outer loop never runs, so it is never evaluated. This is
  the case that requires `containsReject` to RECURSE into loop bodies. -/

#guard rAccepted rEmptyState
    (GoTest.ls (fromExternal go "for i := 0; i < len(e); i++ { for j := 0; j <= n; j++ { a = b } }"))
  = true
#guard Go.containsRejectList
    (GoTest.ls (fromExternal go "for i := 0; i < len(e); i++ { for j := 0; j <= n; j++ { a = b } }"))
  = true

/-! ### `containsReject` itself

  Pinned per shape, so a `GoStmt` constructor added without deciding its
  recursion shows up here rather than as a silent `false`. -/

#guard Go.containsReject Go.rejectStmt = true
#guard Go.containsRejectList [] = false
#guard Go.containsRejectList [.ret (.var "x")] = false
#guard Go.containsRejectList [.assign "x" (.var "y")] = false
#guard Go.containsRejectList [.define "x" (.var "y")] = false
#guard Go.containsRejectList [.compound .or "x" (.var "y")] = false
#guard Go.containsRejectList [.varDecl "x" .byte] = false
#guard Go.containsRejectList [.ifReturn (.var "c") (.var "e")] = false
#guard Go.containsRejectList [.ifPanic (.var "c") "m"] = false
#guard Go.containsRejectList [.assignIdx (.var "x") (.lit 0) (.var "v")] = false
#guard Go.containsRejectList [.retVoid] = false
#guard Go.containsRejectList [.forCount "i" (.var "n") []] = false
-- Found at the head, in the middle, and at the tail of a list.
#guard Go.containsRejectList [Go.rejectStmt, .retVoid] = true
#guard Go.containsRejectList [.retVoid, Go.rejectStmt, .retVoid] = true
#guard Go.containsRejectList [.retVoid, Go.rejectStmt] = true
-- Found at depth 1, 2 and 3 of nested loops.
#guard Go.containsRejectList [.forCount "i" (.var "n") [Go.rejectStmt]] = true
#guard Go.containsRejectList
  [.forCount "i" (.var "n") [.forCount "j" (.var "m") [Go.rejectStmt]]] = true
#guard Go.containsRejectList
  [.forCount "i" (.var "n") [.forCount "j" (.var "m")
    [.forCount "k" (.var "m") [Go.rejectStmt]]]] = true
-- The predicate is about this EXACT sentinel — `varDecl "" (slice byte)` —
-- and not about slice-typed declarations generally. Both near misses are
-- `false`: the type matches but the name does not, and vice versa.
--
-- That is the right call but it is narrow, and worth saying why. A broader
-- predicate ("any `varDecl` at a slice type") would also flag a genuine
-- `var s []byte` in real Go source, which the fragment refuses on its own
-- terms (Task 6) and which is NOT a mistranslation. Keeping the sentinel
-- exact keeps `containsReject` answering one question: did a BUILDER give
-- up here? The cost is that the sentinel must stay unique, which these two
-- guards are what protect.
#guard Go.containsRejectList [.varDecl "x" (.slice .byte)] = false  -- type, not name
#guard Go.containsRejectList [.varDecl "" .byte] = false            -- name, not type
#guard Go.containsRejectList [.varDecl "x" .int] = false
#guard Go.containsRejectList [.varDecl "" (.slice .byte)] = true    -- both: the sentinel

/-! ### The real bodies are clean

  The point of the predicate, applied to what this slice actually embeds.
  Both `ConstantTimeCompare` and `ConstantTimeCopy` parse with no `rejectStmt`
  anywhere — so the two headline parses in `Tests/GrammarStmt.lean` are not
  merely equal to Task 6's fixtures but free of unreachable refusals too. -/

#guard Go.containsRejectList (GoTest.ls (fromExternal go "if len(x) != len(y) {
        return int(0)
    };
    var v byte;
    for i := 0; i < len(x); i++ {
        v |= x[i] ^ y[i]
    };
    return int((uint32(v^0) - 1) >> 31)")) = false

#guard Go.containsRejectList (GoTest.ls (fromExternal go "if len(x) != len(y) {
        panic(\"subtle: slices have different lengths\")
    };
    xmask := byte(v - 1);
    ymask := byte(^(v - 1));
    for i := 0; i < len(x); i++ {
        x[i] = x[i]&xmask | y[i]&ymask
    }")) = false

/-! ## Class 2: `s.field`, a dotted name

  **Found by the mechanism, not predicted.** Lean's identifier parser accepts
  a dot, because Lean's own names are hierarchical. So `s.field` parses — as
  a SINGLE `GoExpr.var` whose name is the string `"s.field"`, not as a field
  selection.

  It is not mistranslated into a selector, but it is not refused either: a
  program that first binds the name (`define` takes any string) can read it
  back, so `c.f := uint32(3); return c.f` evaluates to 3 although Go rejects
  that program. This is a known gap, parked for Phase 1, and no pinned
  function uses a dotted name (the AST oracle would catch one). The test below
  only shows that an UNBOUND dotted name does not evaluate. Phase 1 must either
  refuse dotted names or map them to selectors, and a fragment that adds
  structs must not rely on this shape failing. -/

#guard (GoTest.lx (fromExternal go "s.field")) = .var "s.field"
-- Refused for want of a binding, in a state where plain `s` IS bound — so
-- the refusal is about the dotted name and not about the state.
#guard evalExpr { env := [("s", .i64 7)], store := rStore }
    (GoTest.lx (fromExternal go "s.field")) = none
#guard evalExpr { env := [("s", .i64 7)], store := rStore }
    (GoTest.lx (fromExternal go "s")) = some (GoValue.i64 7)
-- As a statement target it is a `.var`, so it builds an `assign` — which is
-- then refused, again for want of a binding. Stated because it is the one
-- place a dotted name reaches an AST slot that expects a real name.
#guard (GoTest.ls (fromExternal go "s.field = c")) = [.assign "s.field" (.var "c")]
#guard rRefused (GoTest.ls (fromExternal go "s.field = c")) = true

/-! ## Class 1: statement forms just outside the fragment

  The brief asks for one; there are several, and each is a shape a careless
  grammar would have swallowed. -/

/-! ### `switch` — no constructor at all -/

/-- error: Syntax error in input: unexpected trailing characters v { case 1: return int(0) } -/
#guard_msgs(error) in
#check (fromExternal go "switch v { case 1: return int(0) }" : List Go.Surface.SStmt)

/-! ### A plain `if` whose body is neither a return nor a panic

  The sharp one. `GoStmt` has `ifReturn` and `ifPanic` and NO general
  conditional, because the two forms in `constant_time.go` are a guarded
  return and a guarded panic. An `if` with an ordinary assignment in its body
  is ordinary Go and is NOT in this fragment, so it must fail — and a grammar
  that reached for the nearest constructor would have turned it into one of
  the two it has. The message names exactly that: the fragment wants `panic`
  or `return` there and nothing else. -/

/-- error: Syntax error in input: some (expected 'panic' or 'return') -/
#guard_msgs(error) in
#check (fromExternal go "if a < b { v = q }" : List Go.Surface.SStmt)

/-! ### `else` and `else if` — no alternative branch

  `ifReturn` is a guard: control either returns or falls through. There is no
  second arm, so an `else` cannot be represented. The guarded return itself
  parses, so the refusal is specifically about the `else` — which the trailing
  tail in the message shows. -/

/-- error: Syntax error in input: unexpected trailing characters else { return int(1) } -/
#guard_msgs(error) in
#check (fromExternal go "if a < b { return int(0) } else { return int(1) }" : List Go.Surface.SStmt)

/-! ### `if c { return }` — a VOID guarded return

  `GoStmt.ifReturn` is `(c e : GoExpr)`: it carries a returned value and has
  no void form. A void early return in a void function is legal Go and is
  outside this fragment. -/

/-- error: Syntax error in input: some (expected go) -/
#guard_msgs(error) in
#check (fromExternal go "if a < b { return }" : List Go.Surface.SStmt)

/-! ### The unbounded and condition-only loops

  `for { }` and `for c { }` are Go's infinite and while loops. `forCount` is
  the counted loop and nothing else. An approximation would be worse than a
  refusal: a while loop silently read as a counted loop would terminate where
  Go's does not. -/

/-- error: Syntax error in input: some (expected go) -/
#guard_msgs(error) in
#check (fromExternal go "for { v = q }" : List Go.Surface.SStmt)

/-- error: Syntax error in input: some (expected ';') -/
#guard_msgs(error) in
#check (fromExternal go "for a < b { v = q }" : List Go.Surface.SStmt)

/-! ### `break` and `continue` — no loop-control flow

  `Flow` distinguishes returning from falling through, and nothing else, so a
  mid-loop jump cannot be represented. Each parses as a bare identifier,
  which is not a statement. -/

/-- error: Syntax error in input: some (expected go) -/
#guard_msgs(error) in
#check (fromExternal go "break" : List Go.Surface.SStmt)

/-- error: Syntax error in input: some (expected go) -/
#guard_msgs(error) in
#check (fromExternal go "continue" : List Go.Surface.SStmt)

/-! ### `goto` and `select`

  `goto done` is two identifiers with nothing between them. Under the explicit
  `;` sequencing rule that is not a statement list, so the parse stops after
  `goto` and reports the tail.

  Worth recording: with the juxtaposition sequencing rule tried first, this
  snippet was refused by the ELABORATOR instead ("Type mismatch when filling
  in blank 'a' … got GoExpr.var \"goto\"") — the rule matched and then failed
  to append two `GoExpr`s as statement lists. Still a refusal, but a later and
  less legible one. The `;` rule moves it into the parser, which is where an
  out-of-fragment construct should die. -/

/-- error: Syntax error in input: unexpected trailing characters done -/
#guard_msgs(error) in
#check (fromExternal go "goto done" : List Go.Surface.SStmt)

/-- error: Syntax error in input: unexpected trailing characters { } -/
#guard_msgs(error) in
#check (fromExternal go "select { }" : List Go.Surface.SStmt)

/-! ## Class 1: expression shapes outside the fragment

  `GoExpr` has no call, no struct, no pointer and no slicing. -/

/-! ### A function call

  `GoExpr` has no call constructor, which is why `ConstantTimeCompare`'s
  `ConstantTimeByteEq(v, 0)` is inlined by hand rather than parsed. `len`,
  `min` and the conversions look like calls but are rules with fixed heads;
  an arbitrary call is not. -/

/-- error: Syntax error in input: unexpected trailing characters (v, 0) -/
#guard_msgs(error) in
#check (fromExternal go "ConstantTimeByteEq(v, 0)" : Go.Surface.SExpr)

/-- error: Syntax error in input: unexpected trailing characters () -/
#guard_msgs(error) in
#check (fromExternal go "f()" : Go.Surface.SExpr)

/-! ### Division and remainder

  `/` and `%` are Go level 5 but absent from `GoBinOp`, so there is no rule
  and no constructor. Named here because they are the most ordinary operators
  the fragment lacks, and a Go body using one must fail rather than be read as
  something else. -/

/-- error: Syntax error in input: unexpected trailing characters / b -/
#guard_msgs(error) in
#check (fromExternal go "a / b" : Go.Surface.SExpr)

/-- error: Syntax error in input: unexpected trailing characters % b -/
#guard_msgs(error) in
#check (fromExternal go "a % b" : Go.Surface.SExpr)

/-! ### Logical `&&` and `||`

  `GoBinOp` has no logical connectives — `Go.Precedence` names their rungs and
  leaves them vacant. Go's `&&` and `||` also short-circuit, which the
  fragment's strict `evalExpr` does not model, so admitting them would be
  wrong twice over. -/

/-- error: Syntax error in input: unexpected trailing characters && b -/
#guard_msgs(error) in
#check (fromExternal go "a && b" : Go.Surface.SExpr)

/-- error: Syntax error in input: unexpected trailing characters || b -/
#guard_msgs(error) in
#check (fromExternal go "a || b" : Go.Surface.SExpr)

/-! ### Unary `!`, `&` and `*`

  Go's logical NOT, address-of and dereference. None has a constructor. The
  fragment DOES have unary `^` (bitwise NOT) and unary `-`. -/

/-- error: Syntax error in input: some (expected go) -/
#guard_msgs(error) in
#check (fromExternal go "!b" : Go.Surface.SExpr)

/-- error: Syntax error in input: some (expected go) -/
#guard_msgs(error) in
#check (fromExternal go "&b" : Go.Surface.SExpr)

/-- error: Syntax error in input: some (expected go) -/
#guard_msgs(error) in
#check (fromExternal go "*b" : Go.Surface.SExpr)

/-! ### Slicing and a composite literal

  (Field selection is class 2 — see `s.field` above.) -/

/-- error: Syntax error in input: some (expected ']') -/
#guard_msgs(error) in
#check (fromExternal go "x[1:2]" : Go.Surface.SExpr)

/-- error: Syntax error in input: some (expected go) -/
#guard_msgs(error) in
#check (fromExternal go "[]byte{1, 2}" : Go.Surface.SExpr)

/-! ### A string literal in an expression position

  `GoExpr` has no string constructor. The only string in the fragment is the
  `ifPanic` message, matched as fixed atoms by its own rule, which is not an
  expression. -/

/-- error: Syntax error in input: some (expected go) -/
#guard_msgs(error) in
#check (fromExternal go "\"hello\"" : Go.Surface.SExpr)

/-! ## Class 1: reserved names cannot be Go variables

  `len`, `min`, `int`, `byte`, `uint8`, `uint32`, `uint64`, `int32` and
  `int64` are declared as ATOMS, so each is the head of a rule and none can be
  a variable name in text this grammar parses. Go permits them as identifiers
  (they are predeclared, not keywords), so a body that shadows one is outside
  the fragment — `constant_time.go` shadows none.

  A REAL limitation, not a refusal of bad Go, so it is pinned deliberately
  rather than left to be discovered. -/

/-- error: Syntax error in input: some (expected '(') -/
#guard_msgs(error) in
#check (fromExternal go "len = q" : List Go.Surface.SStmt)

/-- error: Syntax error in input: some (expected '(') -/
#guard_msgs(error) in
#check (fromExternal go "int := q" : List Go.Surface.SStmt)

/-- error: Syntax error in input: some (expected '(') -/
#guard_msgs(error) in
#check (fromExternal go "var uint32 byte" : List Go.Surface.SStmt)

-- A name that merely CONTAINS a reserved name is an ordinary variable.
#guard (GoTest.ls (fromExternal go "length = q")) = [.assign "length" (.var "q")]
#guard (GoTest.ls (fromExternal go "minimum := q")) = [.define "minimum" (.var "q")]

/-! ## Class 2: the loop header is validated, not approximated

  Only `for i := 0; i < bound; i++` is `forCount`. The parser accepts the
  three clauses generically and `Go.mkForCount` checks them, mapping anything
  else to `Go.rejectStmt`. So a near-miss header is REFUSED rather than
  silently read as the counted loop it is not.

  The parser cannot do this job: a repeated variable name on a rule's
  left-hand side is rejected by DSLean's `checkVars` ("Variables don't
  match"), so the three occurrences of `i` cannot be required to agree in the
  pattern. See NOTES.md.

  **Why it matters.** `for i := 0; i <= n; i++` runs one more iteration than
  `forCount` models. Reading it as `forCount` would be a silent disagreement
  with Go on an ACCEPTED program — the worst outcome available. -/

-- The real header is accepted and runs.
#guard rRefused (GoTest.ls (fromExternal go "for i := 0; i < n; i++ { v |= q }")) = false
#guard (GoTest.ls (fromExternal go "for i := 0; i < n; i++ { v |= q }"))
  = [.forCount "i" (.var "n") [.compound .or "v" (.var "q")]]

-- A non-zero initialiser: refused.
#guard (GoTest.ls (fromExternal go "for i := 1; i < n; i++ { v |= q }"))
  = [Go.rejectStmt]
#guard rRefused (GoTest.ls (fromExternal go "for i := 1; i < n; i++ { v |= q }")) = true
-- The condition tests a DIFFERENT variable than the init binds: refused.
#guard rRefused (GoTest.ls (fromExternal go "for i := 0; j < n; i++ { v |= q }")) = true
-- The post-statement increments a different variable: refused.
#guard rRefused (GoTest.ls (fromExternal go "for i := 0; i < n; j++ { v |= q }")) = true
-- The condition is not a `<` at all: refused. Each of these runs a different
-- number of iterations than `forCount` models.
#guard rRefused (GoTest.ls (fromExternal go "for i := 0; i <= n; i++ { v |= q }")) = true
#guard rRefused (GoTest.ls (fromExternal go "for i := 0; i != n; i++ { v |= q }")) = true
#guard rRefused (GoTest.ls (fromExternal go "for i := 0; i > n; i++ { v |= q }")) = true
-- The init is an assignment rather than a definition: refused.
#guard rRefused (GoTest.ls (fromExternal go "for i = 0; i < n; i++ { v |= q }")) = true
-- The condition's left operand is not a bare variable: refused.
#guard rRefused (GoTest.ls (fromExternal go "for i := 0; i + 1 < n; i++ { v |= q }")) = true
-- A TYPED initialiser is not this loop either: `i := int(0)` is `.conv`, not
-- `.lit 0`. `constant_time.go` writes the untyped form.
#guard rRefused (GoTest.ls (fromExternal go "for i := int(0); i < n; i++ { v |= q }")) = true

/-! ### `i--` and the other post-statements

  `for i := 0; i < n; i--` is legal Go and does not terminate where `forCount`
  does; `i += 2` likewise runs half the iterations. Both are refused, and by
  DIFFERENT routes — `--` has no post rule so the PARSER refuses, while the
  rule insists on the `++` atom for `+=` — so class 1 covers both. -/

/-- error: Syntax error in input: some (unexpected end of input; expected '++') -/
#guard_msgs(error) in
#check (fromExternal go "for i := 0; i < n; i-- { v = q }" : List Go.Surface.SStmt)

/-- error: Syntax error in input: some (expected '++') -/
#guard_msgs(error) in
#check (fromExternal go "for i := 0; i < n; i += 2 { v = q }" : List Go.Surface.SStmt)

/-! ## A loop body holds exactly one statement

  Not out-of-fragment Go but a LIMITATION of this grammar, and the honest
  place for it is here. `for i := 0; i < n; i++ { a; b }` and
  `for i := 0; i < n; i++ { }` are both ordinary Go and both fail to parse.

  The cause is a precedence conflict with no solution at any level pair: the
  sequencing rule must sit BELOW the delimited-slot floor of 60 or
  `var v byte` mis-parses, and the `for` rule's `"{" body "}"` slot is
  delimited too, so it will not accept a node below 60. The note above
  `Go.Precedence.stmtLevel` records the ten level pairs measured and what each
  trades.

  It costs this slice nothing: both bodies Task 9 needs have single-statement
  loops, and `Tests/GrammarStmt.lean` parses both against Task 6's hand-built
  fixtures. A later slice needing a multi-statement loop body will need a
  third DSLean change, and should find this note rather than the symptom. -/

/-- error: Syntax error in input: some (expected '}') -/
#guard_msgs(error) in
#check (fromExternal go "for i := 0; i < n; i++ { v |= q
    w = r }" : List Go.Surface.SStmt)

-- A `;` separator inside the braces does not rescue it either.
/-- error: Syntax error in input: some (expected '}') -/
#guard_msgs(error) in
#check (fromExternal go "for i := 0; i < n; i++ { v |= q; w = r }" : List Go.Surface.SStmt)

/-- error: Syntax error in input: some (expected go) -/
#guard_msgs(error) in
#check (fromExternal go "for i := 0; i < n; i++ { }" : List Go.Surface.SStmt)

/-! ## Go's automatic semicolon insertion is NOT what this grammar accepts

  Important enough to pin, because getting it wrong is the natural mistake.
  The sequencing rule takes `;` as a SEPARATOR between consecutive statements
  at the same nesting level. Go's ASI instead puts a semicolon at every
  statement END — including the last in a block — and all three of those
  positions are refused here.

  So a Task 9 normalizer written as "apply Go's own lexer rule" would fail on
  every block in the file. The rule it must apply is the separator one. The
  header of `Tests/GrammarStmt.lean` states it, with the evidence that both
  forms are legal Go and mean the same thing (`go build`, `go vet` and a
  differential test, all clean). -/

/-- error: Syntax error in input: some (unexpected end of input) -/
#guard_msgs(error) in
#check (fromExternal go "a = b; c = d;" : List Go.Surface.SStmt)

/-- error: Syntax error in input: some (expected '}') -/
#guard_msgs(error) in
#check (fromExternal go "for i := 0; i < n; i++ { v = q; }" : List Go.Surface.SStmt)

/-- error: Syntax error in input: some (expected '}') -/
#guard_msgs(error) in
#check (fromExternal go "if a < b { return int(0); }" : List Go.Surface.SStmt)

-- The separator form, which MUST keep working — otherwise the refusals above
-- would just mean the sequencing rule was broken.
#guard (GoTest.ls (fromExternal go "a = b; c = d"))
  = [.assign "a" (.var "b"), .assign "c" (.var "d")]

/-! ## Tabs

  Not an out-of-fragment Go construct but a hard limit on the INPUT, found
  while parsing `ConstantTimeCompare`: Lean's tokeniser refuses a tab inside
  the string literal it parses, so the tab-indented stdlib text cannot be
  handed to `fromExternal` as written. Pinned here because it bears directly
  on Task 9's "byte-identical to the stdlib file" criterion. See NOTES.md. -/

/-- error: Syntax error in input: some (tabs are not allowed; please configure your editor to expand them) -/
#guard_msgs(error) in
#check (fromExternal go "a\t+\tb" : Go.Surface.SExpr)

/-! ## The empty input

  Not a statement list; `GoStmt` has no empty-statement constructor and the
  sequencing rule needs a statement on each side. -/

/-- error: Syntax error in input: some (unexpected end of input) -/
#guard_msgs(error) in
#check (fromExternal go "" : List Go.Surface.SStmt)
