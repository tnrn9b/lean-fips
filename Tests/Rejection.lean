import GoFips140Lean.Go.Grammar
import GoFips140Lean.Go.Semantics
import Tests.Lower

/-! # The rejection corpus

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
sequencing rule changed midway from bare juxtaposition to an explicit `;`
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

/-! ## Class 1: the five specified snippets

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

/-! ### `for i := range x { … }` — the range loop

  `GoStmt.forCount` models exactly `for i := 0; i < bound; i++`. A range loop
  over a slice is a different iteration shape (and over a map an unordered
  one), so it is never approximated by a counted loop.

  RE-PINNED with fixed slices. Before: a parse failure, the parser wanting
  the counted loop's first `;`. Now: it parses to `SStmt.forRange`, which
  `lower` refuses by name; `lowerFn` translates it onto `GoStmt.forRange`,
  which models it exactly (Tests/Lower.lean). The empty body is still a
  parse failure, as for every loop. -/

#guard (fromExternal go "for i := range x { v = q }" : List Go.Surface.SStmt)
  = [.forRange "i" none (.ident "x") [.assign [.ident "v"] [.ident "q"]]]
#guard refusedAs (fromExternal go "for i := range x { v = q }") "forRange"

/-- error: Syntax error in input: some (expected go) -/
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
  model a different function.

  RE-PINNED in Phase 1, which adds calls and the argument comma.
  Before: a parse failure, "unexpected trailing characters , b := f()", since
  no rule read the comma. Now: the comma rule reads `a, b` as an argument
  list, the `:=` rule's name slot wants an expression, and the list fails to
  elaborate there. Still refused before any tree exists; Phase 1 adds the
  multi-name rules.

  RE-PINNED in Phase 1, which adds them. Before: the elaboration
  failure "Type mismatch when filling in blank 'x': … expected to unify with
  ?m.1, got Surface.argsAppend (Surface.SExpr.ident "a")
  (Surface.SExpr.ident "b")." Now: it parses, to a `define` of BOTH names,
  as go/parser reads it, and `lower` refuses it by name, since the evaluated
  `define` binds one. The refusal moved from the parser to `lower`; the
  second name is kept, not dropped. -/

#guard (fromExternal go "a, b := f()" : List Go.Surface.SStmt)
  = [.define ["a", "b"] [.call (.ident "f") []]]
#guard refusedAs (fromExternal go "a, b := f()") "define"

/-! ## Class 3: `a < b < c`, the mandated case

  Go rejects `a < b < c` outright: `<` is non-associative in Go's grammar and
  `bool < c` is a type error. Phase 1 found that this expression grammar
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

  **The gap in class 2, and the sharpest finding about the rejection corpus.**

  `evalStmt` refuses `rejectStmt` only when it REACHES it. A `rejectStmt` in a
  position control never visits is therefore not refused at all: the program
  runs to a clean answer with a mistranslated statement sitting in its AST.
  That is the silent-mistranslation outcome this whole file exists to prevent,
  arriving by the one route the builders do not block.

  Four positions, each measured ACCEPTING before `containsReject` existed.
  Every one is checked twice below: that it is indeed accepted when run (so
  the gap is real and not asserted), and that `containsReject` catches it
  anyway (so there is a remedy).

  **The derivation must assert `containsReject ast = false` beside each embedded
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
-- terms and which is NOT a mistranslation. Keeping the sentinel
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
  merely equal to the fixtures but free of unreachable refusals too. -/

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

/-! ## `s.field`, a dotted name: now a selector (was class 2)

  **Found by the mechanism, not predicted.** Lean's identifier parser accepts
  a dot, because Lean's own names are hierarchical. So until Phase 1,
  `s.field` parsed as a SINGLE `GoExpr.var` whose name was the string
  `"s.field"`, and a program that first bound the name could read it back:
  `c.f := uint32(3); return c.f` evaluated to 3 although Go rejects that
  program.

  RE-PINNED in Phase 1, which fixes the defect (the empty-slice case). Before:
  `s.field` lowered to `.var "s.field"`, which evaluated to `none` for want
  of a binding, and `s.field = c` to `[.assign "s.field" (.var "c")]`. Now:
  `s.field` is the selector `sel (ident "s") "field"`, as go/parser reads it,
  and `lower` refuses it (the evaluated tree has no selector), so neither
  reaches the evaluator; `s.field = c` is an assignment through a selector,
  refused by `lower`; and `c.f := …`, the program above, fails to parse (the
  section at the end of this file). -/

#guard (fromExternal go "s.field" : Go.Surface.SExpr) = .sel (.ident "s") "field"
#guard exprRefusedAs (fromExternal go "s.field") "sel"
#guard (fromExternal go "s.field = c" : List Go.Surface.SStmt)
  = [.assign [.sel (.ident "s") "field"] [.ident "c"]]
#guard (GoTest.ls (fromExternal go "s.field = c")) = [Go.rejectStmt]
#guard rRefused (GoTest.ls (fromExternal go "s.field = c")) = true
-- The Phase 0 program, which evaluated to 3, no longer parses.
/-- error: Type mismatch when filling in blank 'a': failed to synthesize
  Surface.NotSelector ((Surface.SExpr.ident "c").sel (Surface.selName (Surface.SExpr.ident "f")))

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "c.f := uint32(3); return c.f" : List Go.Surface.SStmt)

/-! ## Class 1: statement forms just outside the fragment

  One was asked for; there are several, and each is a shape a careless
  grammar would have swallowed. -/

/-! ### `switch`

  RE-PINNED with the general control flow. Before: a parse failure,
  "unexpected trailing characters v { case 1: return int(0) }", since there
  was no constructor at all. Now it parses to `SStmt.switch`, which `lower`
  refuses by name; `lowerProgFn` translates it into an `ifElse` chain
  (Tests/Lower.lean, "The general `if`, `switch`, …"). The near misses
  that stay refused are pinned below, under "Control flow that stays
  refused". -/

#guard (fromExternal go "switch v { case 1: return int(0) }" : List Go.Surface.SStmt)
  = [.switch (.ident "v") [.caseOf [.lit 1] [.ret [.call (.ident "int") [.lit 0]]]]]
#guard refusedAs (fromExternal go "switch v { case 1: return int(0) }") "switch"

/-! ### A plain `if` whose body is neither a return nor a panic

  The sharp one. An `if` becomes a guard only when its body is exactly one
  `return` with results (`ifReturn`) or one `panic("msg")` (`ifPanic`), the
  two forms in `constant_time.go`. Every other `if`, an ordinary assignment
  in its body included, is `SStmt.ifThen` (or `SStmt.ifElse` with an
  `else`), which `lower` refuses by name and `lowerFn` translates into the
  general conditional `GoStmt.ifElse`. What must never happen is a grammar
  or a lowering that reaches for the nearest guard and turns such a body
  into `ifReturn` or `ifPanic`. The history is in the RE-PINNED notes: this
  was a parse failure while the evaluated tree had no general conditional,
  whose message named `panic` and `return`, then `break` too once `if c {
  break }` became `ifThen` inside a loop. -/

-- RE-PINNED with the general control flow. Before: a parse failure,
-- "some (expected 'break', 'panic' or 'return')". Now the evaluated tree
-- has a general conditional (`GoStmt.ifElse`), the grammar has one `if`
-- rule for every body, and this parses to `SStmt.ifThen`, which `lower`
-- refuses by name and `lowerFn` translates. It is never turned into a guard:
-- only a body that IS one `return` with results or one `panic("msg")` gives
-- `ifReturn` or `ifPanic`.
#guard (fromExternal go "if a < b { v = q }" : List Go.Surface.SStmt)
  = [.ifThen (.binop "<" (.ident "a") (.ident "b")) [.assign [.ident "v"] [.ident "q"]]]
#guard refusedAs (fromExternal go "if a < b { v = q }") "ifThen"

/-! ### `else` and `else if`

  RE-PINNED with the general control flow. Before: a parse failure,
  "unexpected trailing characters else { return int(1) }", since `ifReturn`
  is a guard with no second arm. Now `else` is `SStmt.ifElse`, which `lower`
  refuses by name and `lowerFn` translates (`GoStmt.ifElse`). -/

#guard (fromExternal go "if a < b { return int(0) } else { return int(1) }" : List Go.Surface.SStmt)
  = [.ifElse (.binop "<" (.ident "a") (.ident "b")) [.ret [.call (.ident "int") [.lit 0]]]
      [.ret [.call (.ident "int") [.lit 1]]]]
#guard refusedAs (fromExternal go "if a < b { return int(0) } else { return int(1) }") "ifElse"

/-! ### `if c { return }` — a VOID guarded return

  `GoStmt.ifReturn` is `(c e : GoExpr)`: it carries a returned value and has
  no void form. RE-PINNED with the general control flow. Before: a parse
  failure, "some (expected go)". Now it is `ifThen c [ret []]`, never an
  `ifReturn`; `lower` refuses it and `lowerFn` translates it to `ifElse`
  with a `return` in its branch. -/

#guard (fromExternal go "if a < b { return }" : List Go.Surface.SStmt)
  = [.ifThen (.binop "<" (.ident "a") (.ident "b")) [.ret []]]
#guard refusedAs (fromExternal go "if a < b { return }") "ifThen"

/-! ### The unbounded and condition-only loops

  `for { }` and `for c { }` are Go's infinite and while loops. `forCount` is
  the counted loop and nothing else. An approximation would be worse than a
  refusal: a while loop silently read as a counted loop would terminate where
  Go's does not.

  RE-PINNED in Phase 1. Before: `for { v = q }` failed with
  "some (expected go)", the `for` rule finding no init clause at `{`. Now:
  it fails with "some (expected forbidden token)": the `for` rule is a
  header rule (`header := true`), its init slot is parsed with `{`
  forbidden, and the parser stops at that `{`. Still a parse failure; only
  the message moved.

  RE-PINNED for the three-clause loop with no init (the AES block cipher
  path), whose rule `"for" ";" cnd …` also starts with `for`. Before:
  "some (expected forbidden token)". Now the parser reports both rules'
  expectations at the `{`: "some (expected ';' or forbidden token)". Still a
  parse failure; only the message moved. -/

/-- error: Syntax error in input: some (expected ';' or forbidden token) -/
#guard_msgs(error) in
#check (fromExternal go "for { v = q }" : List Go.Surface.SStmt)

-- RE-PINNED with fixed slices. Before: a parse failure, "some (expected
-- ';')". Then the range loop's rule read the header as an expression and
-- gave the builders' refusal, `rejectStmt`. RE-PINNED with the condition
-- loop: the evaluated tree has `GoStmt.forCond`, run under loop fuel (out
-- of fuel, no result), and the header is its condition, `SStmt.forCond`,
-- which `lower` refuses by name and `lowerFn` translates. `for { }` stays a
-- parse failure, above.
#guard (fromExternal go "for a < b { v = q }" : List Go.Surface.SStmt)
  = [.forCond (.binop "<" (.ident "a") (.ident "b")) [.assign [.ident "v"] [.ident "q"]]]
#guard refusedAs (fromExternal go "for a < b { v = q }") "forCond"

/-! ### `break` and `continue`

  RE-PINNED with fixed slices. Before: each parsed as a bare identifier,
  which is not a statement. Now `Flow` has `broke`, and both parse
  (`SStmt.brk`, `SStmt.cont`, each with an optional label). `lower` refuses
  both by name; `lowerFn` translates an unlabelled `break` inside a loop,
  and refuses `continue` and any label (Tests/Lower.lean). -/

#guard (fromExternal go "break" : List Go.Surface.SStmt) = [.brk none]
#guard refusedAs (fromExternal go "break") "brk"
#guard (fromExternal go "continue" : List Go.Surface.SStmt) = [.cont none]
#guard refusedAs (fromExternal go "continue") "cont"
#guard (fromExternal go "break done" : List Go.Surface.SStmt) = [.brk (some "done")]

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

-- RE-PINNED in Phase 1. Before: "unexpected trailing characters
-- { }", since nothing could follow the identifier `select`. Now: the
-- composite-literal rule reads `select { }` as a literal whose type is
-- `select`, and `Go.Surface.TypeOf` refuses a keyword as a type, so it
-- fails at elaboration. (Spike (b) parsed it to a literal of type `select`
-- and refused it only as a statement; here no position accepts it, which
-- the keyword check below pins for all 25 keywords.)
/-- error: failed to synthesize
  Surface.TypeOf (Surface.SExpr.ident "select") false

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "select { }" : List Go.Surface.SStmt)

/-! ## Expression shapes outside the evaluated fragment

  `GoExpr` has no call, no struct, no pointer and no slicing. Since Phase 1,
  Phase 1, the grammar parses calls, selectors, `!`, `&`, `/`, `%`, `&&` and
  `||` into the surface tree as go/parser reads them, and `Go.lower` refuses
  each by name; that moved the shapes below from class 1 (no rule) to a
  refusal by `lower`, which the derivation applies to the whole body. -/

/-! ### A function call

  `GoExpr` has no call constructor, which is why `ConstantTimeCompare`'s
  `ConstantTimeByteEq(v, 0)` is inlined by hand rather than parsed.

  RE-PINNED in Phase 1. Before: both were parse failures, "unexpected
  trailing characters (v, 0)" and "unexpected trailing characters ()",
  because `len`, `min` and the conversions were rules with fixed heads and an
  arbitrary call was not. Now: both parse, to `call`, as go/parser reads
  them (the same change spike (c) measured), and `lower` refuses both, since
  it recognises only `len`, `min` and the eight conversions. -/

#guard (fromExternal go "ConstantTimeByteEq(v, 0)" : Go.Surface.SExpr)
  = .call (.ident "ConstantTimeByteEq") [.ident "v", .lit 0]
#guard exprRefusedAs (fromExternal go "ConstantTimeByteEq(v, 0)") "call"
#guard (fromExternal go "f()" : Go.Surface.SExpr) = .call (.ident "f") []
#guard exprRefusedAs (fromExternal go "f()") "call"
-- In statement position the whole body is refused, wherever the call sits.
#guard refusedAs (fromExternal go "return ConstantTimeByteEq(v, 0)") "call"

/-! ### Division and remainder

  `/` and `%` are Go level 5 but absent from `GoBinOp`, so there is no
  evaluated constructor. Named here because they are the most ordinary
  operators the fragment lacks, and a Go body using one must be refused
  rather than read as something else.

  RE-PINNED in Phase 1. Before: parse failures, "unexpected trailing
  characters / b" and "… % b", since there was no rule. Now: both parse, at
  Go level 5 (`Tests/GrammarExpr.lean`), and `lower` refuses both. -/

#guard (fromExternal go "a / b" : Go.Surface.SExpr) = .binop "/" (.ident "a") (.ident "b")
#guard exprRefusedAs (fromExternal go "a / b") "binop"
#guard (fromExternal go "a % b" : Go.Surface.SExpr) = .binop "%" (.ident "a") (.ident "b")
#guard exprRefusedAs (fromExternal go "a % b") "binop"

/-! ### Logical `&&` and `||`

  `GoBinOp` has no logical connectives. Go's `&&` and `||` also
  short-circuit, which the fragment's strict `evalExpr` does not model, so
  admitting them to the evaluated tree would be wrong twice over.

  RE-PINNED in Phase 1. Before: parse failures, "unexpected trailing
  characters && b" and "… || b", with their rungs vacant. Now: both parse at
  their own rungs, and `lower` refuses both. -/

#guard (fromExternal go "a && b" : Go.Surface.SExpr) = .binop "&&" (.ident "a") (.ident "b")
#guard exprRefusedAs (fromExternal go "a && b") "binop"
#guard (fromExternal go "a || b" : Go.Surface.SExpr) = .binop "||" (.ident "a") (.ident "b")
#guard exprRefusedAs (fromExternal go "a || b") "binop"

-- `lower` still refuses `&&`. The whole-function translations (`lowerFn`,
-- `lowerProgFn`) translate it, for edwards25519's `checkInitialized`, as
-- `.and` on two bools with both operands evaluated: since an expression
-- changes nothing, that agrees with Go whenever both operands evaluate, and
-- where Go would skip a right operand that does not evaluate, the evaluator
-- refuses instead of giving a value. A call is never lifted out of the
-- right operand (see "The edwards25519 points" at the end). `||` is
-- refused by `lower` too; `lowerFn` and `lowerProgFn` translate it, for
-- AES-GCM's tag-size check, as `.or` on two bools, both operands
-- evaluated, with the same rule for its right operand ("`uint16` and `||`"
-- near the end).

/-! ### Unary `!`, `&` and `*`

  Go's logical NOT, address-of and dereference. None has an evaluated
  constructor. The fragment DOES have unary `^` (bitwise NOT) and unary `-`.

  RE-PINNED in Phase 1 for `!` and `&`. Before: parse failures,
  "some (expected go)". Now: `!b` is `unop "!"` and `&b` is `addrOf`, and
  `lower` refuses both (spike (c) moved `&b` the same way). `*b` stayed a
  parse failure until Phase 1; see its re-pin below. -/

#guard (fromExternal go "!b" : Go.Surface.SExpr) = .unop "!" (.ident "b")
#guard exprRefusedAs (fromExternal go "!b") "unop"
#guard (fromExternal go "&b" : Go.Surface.SExpr) = .addrOf (.ident "b")
#guard exprRefusedAs (fromExternal go "&b") "addrOf"

-- RE-PINNED in Phase 1. Before: a parse failure, "some (expected
-- go)", since no rule began with `*`. Then: the pointer-type rule `"*" t`
-- read `*b` as the TYPE `*b` (a `Go.Surface.TypeE`), which is not an
-- `SExpr`, so it failed at elaboration ("Type mismatch / Surface.ptrTo
-- (Surface.SExpr.ident "b") / has type Surface.TypeE but is expected to have
-- type Surface.SExpr").
-- RE-PINNED in Phase 1. Now: `*b` is the dereference `deref b`, as
-- go/parser reads it (a `StarExpr` in expression position); the one `*` rule
-- targets `Go.Surface.star`, which keeps a pointer-type reading for type
-- positions. `lower` refuses it, since the evaluated tree has no pointers.
#guard (fromExternal go "*b" : Go.Surface.SExpr) = .deref (.ident "b")
#guard exprRefusedAs (fromExternal go "*b") "deref"

/-! ### Slicing and a composite literal

  (Field selection parses since Phase 1 — see `s.field` above.)

  RE-PINNED with fixed slices. Before: `x[1:2]` failed to parse ("some
  (expected ']')"). Now it parses to `SExpr.sliceExpr`, which `lower`
  refuses by name; `lowerFn` translates it. A three-index slice still fails
  to parse. -/

#guard (fromExternal go "x[1:2]" : Go.Surface.SExpr) = .sliceExpr (.ident "x") (some (.lit 1)) (some (.lit 2))
#guard exprRefusedAs (fromExternal go "x[1:2]") "sliceExpr"

/-- error: Syntax error in input: some (expected ']') -/
#guard_msgs(error) in
#check (fromExternal go "x[1:2:3]" : Go.Surface.SExpr)

-- RE-PINNED in Phase 1. Before: a parse failure, "some (expected
-- go)", since no rule began with `[`. Now: it parses to the slice literal
-- go/parser reads, and `lower` refuses it, as it refuses every composite.
#guard (fromExternal go "[]byte{1, 2}" : Go.Surface.SExpr)
  = .composite (some (.slice (.basic "byte"))) [(none, .lit 1), (none, .lit 2)]
#guard exprRefusedAs (fromExternal go "[]byte{1, 2}") "composite"

/-! ### A string literal in an expression position

  `GoExpr` has no string constructor. The only string in the fragment is the
  `ifPanic` message. DSLean's string-literal leaf (change 12) reads a
  literal as a `Go.Surface.PanicMsg`, which only the panic guard's slot
  accepts, so a string as an expression parses and then fails to
  elaborate. (Before that leaf, it failed to parse: `some (expected go)`.)
  A literal with a backslash escape is refused outright. -/

/-- error: Type mismatch
  { msg := "hello" }
has type
  Surface.PanicMsg
but is expected to have type
  Surface.SExpr -/
#guard_msgs(error) in
#check (fromExternal go "\"hello\"" : Go.Surface.SExpr)

-- RE-PINNED with the general `if`. Before: "Type mismatch when filling in
-- blank 'm': …", the panic guard's own slot. Now `panic(m)` is a statement
-- rule inside the `if` rule's body slot, so the same refusal is reported
-- one level in, through the blank 'body'.
/-- error: Type mismatch when filling in blank 'body': Type mismatch when filling in blank 'm': string literal "a\tb": a backslash escape is not accepted -/
#guard_msgs(error) in
#check (fromExternal go "if a { panic(\"a\\tb\") }" : List Go.Surface.SStmt)

/-! ## Predeclared names are ordinary identifiers (was class 1)

  Until Phase 1, `len`, `min`, `int`, `byte`, `uint8`, `uint32`,
  `uint64`, `int32` and `int64` were declared as ATOMS, each the head of a
  rule, so none could be a variable name in text this grammar parsed, though
  Go permits them as identifiers (they are predeclared, not keywords).

  RE-PINNED when spec Amendment 2 replaced those rules with the one generic
  call rule, which needs them to be identifiers: an atom is a keyword to
  Lean's scanner, so `uint32(e)` could not otherwise be a call of the
  identifier `uint32`. Before: each of the three texts below failed to parse
  with "some (expected '(')". Now: each parses, as go/parser reads it, to an
  ordinary statement on a variable of that name.

  One consequence, recorded rather than fixed: `lower` recognises a call of
  `len`, `min` or a type name BY NAME, so in a body that shadowed one (say
  `uint32 := f`) a later `uint32(x)` would lower to a conversion. Go's
  scoping would make it a call of the variable, which needs a function value
  the fragment does not have; any other value there is a Go type error. No
  pinned body shadows a predeclared name. -/

#guard (GoTest.ls (fromExternal go "len = q")) = [.assign "len" (.var "q")]
#guard (GoTest.ls (fromExternal go "int := q")) = [.define "int" (.var "q")]
#guard (GoTest.ls (fromExternal go "var uint32 byte")) = [.varDecl "uint32" .byte]

-- A name that merely CONTAINS a predeclared name is an ordinary variable.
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
  with Go on an ACCEPTED program — the worst outcome available.

  Since the AES block cipher path a near-miss header whose clauses
  `SStmt.forThree` holds parses as the general three-clause loop, never as
  `forCount`: `Go.lower` (and so `GoTest.ls` below) still refuses it, by
  the name `forThree`, and `Go.lowerProgFn` translates it as a condition
  loop with Go's meaning (`Tests/Lower.lean`, "Embedded fields, unnamed
  results, three-clause loops …"). Every guard below still holds. -/

-- The real header is accepted and runs.
#guard rRefused (GoTest.ls (fromExternal go "for i := 0; i < n; i++ { v |= q }")) = false
#guard (GoTest.ls (fromExternal go "for i := 0; i < n; i++ { v |= q }"))
  = [.forCount "i" (.var "n") [.compound .or "v" (.var "q")]]

-- A non-zero initialiser: refused. It parses as its own form, `forFrom`,
-- which `lower` refuses (only `lowerFn` translates it).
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
  does; `i += 2` likewise runs half the iterations. Both are refused by the
  parser, which insists on the `++` atom after the post variable.

  RE-PINNED when the lexical pre-scan was added (spec Amendment 8). Before: "some (unexpected end
  of input; expected '++')" — which was NOT the refusal it claimed to be.
  Lean read `-- { v = q }` as a line comment, so the parser saw
  `for i := 0; i < n; i` and ran out of input; `"for i := 0; i < n; i"` gave
  the identical message. Now: the Go lexical pre-scan (DSLean change 8)
  rewrites `--` to its reserved spelling `~-~`, the parser sees the whole
  loop, and it fails at the decrement itself, wanting `++`. The truncated
  text keeps the old message, so the two are now told apart.

  RE-PINNED in Phase 1, which adds the `x++` and `x--` statements.
  The `for` rule's post clause is now a statement slot, parsed by those
  rules and checked by `Go.Surface.mkForCount` with the init and the
  condition (see the note there: an `x++` rule and a rule naming the `++`
  atom cannot coexist). Before: `i--` and `i += 2` failed to parse with
  "some (expected '++')", and the truncated header with "some (unexpected
  end of input; expected '++')". Now: `i--` and `i += 2` parse, the post
  clause fails `mkForCount`'s check, and the loop becomes `rejectStmt`,
  which `lower` refuses (class 2, like every other near-miss header above);
  the truncated header fails to parse wanting the body's `{`. Still refused
  in every case; the decrement is still never read as the counted loop.

  RE-PINNED for the AES block cipher path. Before: `lower` refused `i--` and
  `i += 2` as `rejectStmt`. Now they are post statements of the general
  three-clause loop (`SStmt.forThree`), which `lower` refuses by that name;
  `Go.lowerProgFn` translates them with Go's meaning (`Tests/Lower.lean`). -/

#guard (GoTest.ls (fromExternal go "for i := 0; i < n; i-- { v = q }")) = [Go.rejectStmt]
#guard rRefused (GoTest.ls (fromExternal go "for i := 0; i < n; i-- { v = q }")) = true
#guard refusedAs (fromExternal go "for i := 0; i < n; i-- { v = q }") "forThree"

/-- error: Syntax error in input: some (unexpected end of input; expected '{') -/
#guard_msgs(error) in
#check (fromExternal go "for i := 0; i < n; i" : List Go.Surface.SStmt)

#guard (GoTest.ls (fromExternal go "for i := 0; i < n; i += 2 { v = q }")) = [Go.rejectStmt]
#guard rRefused (GoTest.ls (fromExternal go "for i := 0; i < n; i += 2 { v = q }")) = true
#guard refusedAs (fromExternal go "for i := 0; i < n; i += 2 { v = q }") "forThree"

-- `refusedAs … "rejectStmt"`: `lower` names `Go.Surface.rejectStmt` (the
-- empty `define`) apart from `define` since it was reclassified; until then
-- the guards below read `"define"`. An assignment in the post clause is
-- refused the same way, and is not a post statement `forThree` holds, so it
-- is still `rejectStmt`.
#guard rRefused (GoTest.ls (fromExternal go "for i := 0; i < n; i = i + 1 { v = q }")) = true
#guard refusedAs (fromExternal go "for i := 0; i < n; i = i + 1 { v = q }") "rejectStmt"

/-! ## A loop body holds `;`-separated statements, and cannot be empty

  Until Phase 1 a loop body held exactly one statement: the
  sequencing rule sits BELOW the delimited-slot floor of 60 (or `var v byte`
  mis-parses), and the `for` rule's `"{" body "}"` slot, being delimited,
  refused it. Phase 1 added DSLean change 10, the block-body slot: the `for`
  rule carries `(blockBody := true)`, and its body slot is parsed as
  `atomic(body:0 lookahead("}")) <|> body:60`. The first alternative admits
  a `;`-separated sequence and is kept only when the closing `}` follows;
  otherwise the slot is parsed exactly as before, so every input that failed
  before and is not a sequence before a `}` fails with the same message. The
  note above `Go.Precedence.stmtLevel` has the argument that no previously
  accepted tree changes.

  What is still refused: a newline-separated body (the separator is `;`,
  constraint 1 in `Tests/GrammarStmt.lean`) and the empty body `{ }`, which
  has no statement to produce. Both are ordinary Go. -/

/-- error: Syntax error in input: some (expected '}') -/
#guard_msgs(error) in
#check (fromExternal go "for i := 0; i < n; i++ { v |= q
    w = r }" : List Go.Surface.SStmt)

-- RE-PINNED in Phase 1 (DSLean change 10, the block-body slot).
-- Old behaviour: refused, `Syntax error in input: some (expected '}')`,
-- pinned with `#guard_msgs` under the comment "A `;` separator inside the
-- braces does not rescue it either". New behaviour: parses, to a
-- two-statement body. This guard pinned exactly the refusal the change
-- removes and nothing else.
#guard (GoTest.ls (fromExternal go "for i := 0; i < n; i++ { v |= q; w = r }"))
  = [.forCount "i" (.var "n") [.compound .or "v" (.var "q"), .assign "w" (.var "r")]]

/-- error: Syntax error in input: some (expected go) -/
#guard_msgs(error) in
#check (fromExternal go "for i := 0; i < n; i++ { }" : List Go.Surface.SStmt)

/-! ### Expression items in a body (spike (a), rebuild item 10)

  An item of a body is parsed by the sequencing rule, whose operands are
  statement lists or expressions (`Go.Surface.ToStmts`, Phase 1). An
  expression that is not a call becomes `Go.Surface.rejectStmt`, which
  `lower` refuses. So `{ a + b; c = d }` and `{ c = d; a + b }` PARSE now and
  are refused by `lower`, by name, exactly as the one-item body `{ a + b }`
  already was. (On the spike, before `ToStmts`, all three were refused at
  elaboration with a type mismatch.) -/

#guard refusedAs (fromExternal go "for i := 0; i < n; i++ { a + b; c = d }") "rejectStmt"
#guard refusedAs (fromExternal go "for i := 0; i < n; i++ { c = d; a + b }") "rejectStmt"
#guard refusedAs (fromExternal go "for i := 0; i < n; i++ { a + b }") "rejectStmt"
#guard (GoTest.ls (fromExternal go "for i := 0; i < n; i++ { a + b; c = d }"))
  = [.forCount "i" (.var "n") [Go.rejectStmt, .assign "c" (.var "d")]]
#guard rRefused (GoTest.ls (fromExternal go "for i := 0; i < n; i++ { c = d; a + b }")) = true

/-! ### Composite-literal braces are not block bodies

  Only a slot whose rule says `(blockBody := true)` gets the wider parse; in
  the `go` table that is the `for` body alone. A composite literal's element
  list is not a statement list, so its braces keep the plain delimited
  floor: a `;` inside them is refused, with the message it had before
  Phase 1. Measured with the change applied to EVERY `"{" x "}"` slot, these
  inputs instead parsed and failed at elaboration ("failed to synthesize
  Go.Surface.ElemItems (List Go.Surface.SStmt)"); see NOTES.md, change 10.
  One guard per composite brace slot: the named type `T{…}`, the slice
  `[]T{…}`, the array `[2]T{…}` and the elided inner `{…}`. `T{a, b; c}`
  (a separator after a comma list) is pinned with them; it was not among
  the inputs measured with the change on every slot. -/

/-- error: Syntax error in input: some (expected '}') -/
#guard_msgs(error) in
#check (fromExternal go "x = T{a; b}" : List Go.Surface.SStmt)

/-- error: Syntax error in input: some (expected '}') -/
#guard_msgs(error) in
#check (fromExternal go "x = []T{a; b}" : List Go.Surface.SStmt)

/-- error: Syntax error in input: some (expected '}') -/
#guard_msgs(error) in
#check (fromExternal go "x = [2]T{a; b}" : List Go.Surface.SStmt)

/-- error: Syntax error in input: some (expected '}') -/
#guard_msgs(error) in
#check (fromExternal go "x = T{a, b; c}" : List Go.Surface.SStmt)

/-- error: Syntax error in input: some (expected '}') -/
#guard_msgs(error) in
#check (fromExternal go "x = T{{a = 1; b = 2}}" : List Go.Surface.SStmt)

/-! ## Go's automatic semicolon insertion is NOT what this grammar accepts

  Important enough to pin, because getting it wrong is the natural mistake.
  The sequencing rule takes `;` as a SEPARATOR between consecutive statements
  at the same nesting level. Go's ASI instead puts a semicolon at every
  statement END — including the last in a block — and all three of those
  positions are refused here.

  So a normalizer written as "apply Go's own lexer rule" would fail on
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

-- Two more separator shapes the block-body slot must not admit: an empty
-- statement between two separators, and a body that is only a separator.
-- Go accepts both (an empty statement); the grammar has no empty statement,
-- so both stay parse failures. The second fails at the slot's first token,
-- where both alternatives of the block-body slot fail alike.
/-- error: Syntax error in input: some (expected '}') -/
#guard_msgs(error) in
#check (fromExternal go "for i := 0; i < n; i++ { v = q;; w = r }" : List Go.Surface.SStmt)

/-- error: Syntax error in input: some (expected go) -/
#guard_msgs(error) in
#check (fromExternal go "for i := 0; i < n; i++ { ; }" : List Go.Surface.SStmt)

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
  on the "byte-identical to the stdlib file" criterion. See NOTES.md. -/

/-- error: Syntax error in input: some (tabs are not allowed; please configure your editor to expand them) -/
#guard_msgs(error) in
#check (fromExternal go "a\t+\tb" : Go.Surface.SExpr)

/-! ## The empty input

  Not a statement list; `GoStmt` has no empty-statement constructor and the
  sequencing rule needs a statement on each side. -/

/-- error: Syntax error in input: some (unexpected end of input) -/
#guard_msgs(error) in
#check (fromExternal go "" : List Go.Surface.SStmt)

/-! ## Dotted names, the blank identifier and argument lists (Phase 1)

  **A dotted name is a selector, never one identifier** (the empty-slice case).
  Lean's tokenizer reads `c.f` as ONE identifier token, so the fix is not in
  the rule table alone: DSLean never hands a dotted identifier to `identCast`.
  It re-parses the parts as `c . f`, which the grammar's selector rule reads
  as `sel (ident "c") "f"` (`-- GOFIPS`, see NOTES.md). A name on the left of
  `:=` or after `var` must be an identifier, so the `define` and `var` rules
  demand `Go.Surface.NotSelector` of it, and a selector there fails to
  elaborate. -/

/-- error: failed to synthesize
  Surface.NotSelector ((Surface.SExpr.ident "c").sel (Surface.selName (Surface.SExpr.ident "f")))

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "c.f := e" : List Go.Surface.SStmt)

/-- error: failed to synthesize
  Surface.NotSelector ((Surface.SExpr.ident "c").sel (Surface.selName (Surface.SExpr.ident "f")))

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "var c.f uint64" : List Go.Surface.SStmt)

-- An assignment THROUGH a selector is ordinary Go (a field or a package
-- variable), so it parses, as go/parser reads it; `lower` refuses it, since
-- the evaluated tree has no selector.
#guard (fromExternal go "c.f = e" : List Go.Surface.SStmt)
  = [.assign [.sel (.ident "c") "f"] [.ident "e"]]
#guard refusedAs (fromExternal go "c.f = e") "assign"
#guard (GoTest.ls (fromExternal go "c.f = e")) = [Go.rejectStmt]
#guard refusedAs (fromExternal go "return c.f") "sel"

/-! ### `_` is never a value (spec Amendment 15)

  `_` is a Lean token, not an identifier, so no expression rule can produce
  it; it is representable only as an assignment or define target, which
  the multi-value rules add.

  RE-PINNED in Phase 1, which gives `_` a rule, `"_"`, whose target
  is `Go.Surface.Blank` rather than an expression, so that a target list can
  hold it. Before: all three failed in the PARSER, with "unexpected trailing
  characters _", "some (expected ')' or go)" and "some (expected go)",
  because no rule read `_`. Now: `_` parses, and each fails to ELABORATE,
  because none of these slots takes a `Blank` (`ValueArgs` for a result,
  `CallArgs` for an argument, an `SExpr` for an operand). Still refused
  before any tree exists. -/

/-- error: failed to synthesize
  Surface.ValueArgs Surface.Blank

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "return _" : List Go.Surface.SStmt)

/-- error: failed to synthesize
  Surface.CallArgs Surface.Blank

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "f(_)" : Go.Surface.SExpr)

/-- error: Type mismatch when filling in blank 'b': Type mismatch when filling in blank 'b': expected to unify with ?m.2, got Surface.blank. -/
#guard_msgs(error) in
#check (fromExternal go "x + _" : Go.Surface.SExpr)

/-! ### A parenthesised list is not an argument

  The comma rule builds the argument list, and the parenthesis rule passes an
  EXPRESSION through and nothing else, so `f((a, b))`, which go/parser
  refuses, cannot flatten to `f(a, b)`. -/

-- RE-PINNED in Phase 1, message only. Before: "Type mismatch when
-- filling in blank 'args': Type mismatch when filling in blank 'e': Type
-- mismatch when filling in blank 'e': expected to unify with ?m.5, got
-- Surface.argsAppend (Surface.SExpr.ident "a") (Surface.SExpr.ident "b").".
-- Now the parenthesis rule takes an expression or a `TypeE` (`ParenArg`), so
-- the list fails as a missing instance instead. Still refused.
/-- error: Type mismatch when filling in blank 'args': failed to synthesize
  Surface.ParenArg (List Surface.SExpr)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "f((a, b))" : Go.Surface.SExpr)

/-! ### A type assertion is not a selector

  `x.(T)` is go/parser's `TypeAssertExpr`. Lean's tokenizer reads `.(` as one
  token, which no rule names, so it fails to parse rather than being read as
  the selector `x.T`. -/

/-- error: Syntax error in input: unexpected trailing characters .(T) -/
#guard_msgs(error) in
#check (fromExternal go "x.(T)" : Go.Surface.SExpr)

-- A KNOWN LIMITATION, pinned so it is not rediscovered: with a space after
-- the dot the tokenizer gives `.` and `(T)`, `SelName` looks through the
-- parenthesis marker (`Go.Surface.paren`, since Phase 1), and the
-- selector rule reads `x . (T)` as `x.T`. gofmt never writes
-- that space, and `go-oracle asts` refuses a type assertion, so a body
-- containing one fails `tools/oracle-check.sh asts` in either spelling. A
-- field that is not an identifier at all has no `SelName` and fails.
#guard (fromExternal go "x . (T)" : Go.Surface.SExpr) = .sel (.ident "x") "T"

-- RE-PINNED in Phase 1 (message text only). Before, the failed goal
-- printed as `SelName (SExpr.binop "+" …)`; now the parenthesis rule leaves
-- the marker `Go.Surface.paren` (equal to its operand in value), so the goal
-- prints as `SelName (paren (SExpr.binop "+" …))`. Refused as before.
/-- error: failed to synthesize
  Surface.SelName (Surface.paren (Surface.SExpr.binop "+" (Surface.SExpr.ident "a") (Surface.SExpr.ident "b")))

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "x . (a + b)" : Go.Surface.SExpr)

/-! ## Lean's comment openers are not Go (spec Amendment 8)

  Lean's tokenizer reads two minus signs as a line comment, and a slash
  followed by a minus sign as a block comment, anywhere after the first
  token. Go has neither: the first is the decrement token and the second is
  `/` then unary `-`. Before the Go lexical pre-scan (DSLean change 8, see
  NOTES.md), each text below parsed SILENTLY to a different program:

  | text | was |
  |---|---|
  | `x = a--b` | `x = a` |
  | `x = a -- b; y = c` | `x = a`, and `y = c` dropped too |
  | `x = s /- c -/ + 1` | `x = s + 1` |

  Now every one fails loudly. The scan rewrites `--` to the reserved spelling
  `~-~` (no rule names it yet; Phase 1 adds the decrement statement against
  it), and refuses a slash-minus pair, naming its byte offset. The
  normalizer writes such a pair as `a/ -b`, which Go reads identically, so
  real bodies still parse.

  RE-PINNED in Phase 1, which adds the decrement statement
  `x "~-~"`. Before: `x = a--b`, `x = a -- b; y = c` and `x = a---b` failed
  with "unexpected trailing characters ~-~b", "… ~-~ b; y = c" and
  "… ~-~-b", the parse stopping AT the decrement; `i--` failed with
  "unexpected trailing characters ~-~". Now: the decrement rule reads
  `x = a` followed by `~-~` (the statement `x = a` decremented, which the
  statement's type then refuses), so the parse stops one token later, at
  what follows the decrement: "unexpected trailing characters b",
  "… b; y = c" and "… -b". Each is still a parse failure, and `y = c` is
  still never silently dropped. `i--` now parses, to the decrement Go
  reads. -/

/-- error: Syntax error in input: unexpected trailing characters b -/
#guard_msgs(error) in
#check (fromExternal go "x = a--b" : List Go.Surface.SStmt)

/-- error: Syntax error in input: unexpected trailing characters b; y = c -/
#guard_msgs(error) in
#check (fromExternal go "x = a -- b; y = c" : List Go.Surface.SStmt)

/-- error: Syntax error in input: Go lexical scan: '/' followed by '-' at byte 6 would open a Lean comment; write '/ -' -/
#guard_msgs(error) in
#check (fromExternal go "x = s /- c -/ + 1" : List Go.Surface.SStmt)

-- Unspaced and hand-written: refused, at the slash.
/-- error: Syntax error in input: Go lexical scan: '/' followed by '-' at byte 8 would open a Lean comment; write '/ -' -/
#guard_msgs(error) in
#check (fromExternal go "return a/-b" : List Go.Surface.SStmt)

-- Go reads `---` as `--` then `-`; the rewrite leaves no `--` behind.
/-- error: Syntax error in input: unexpected trailing characters -b -/
#guard_msgs(error) in
#check (fromExternal go "x = a---b" : List Go.Surface.SStmt)

-- The reserved spelling itself is refused as input, so the rewrite cannot be
-- confused with text.
/-- error: Syntax error in input: Go lexical scan: '~-~' at byte 6 is reserved for Go's '--' -/
#guard_msgs(error) in
#check (fromExternal go "x = a ~-~ b" : List Go.Surface.SStmt)

-- The decrement statement (re-pinned in Phase 1, see above; until then it
-- failed to parse).
#guard (fromExternal go "i--" : List Go.Surface.SStmt) = [.incDec (.ident "i") false]

-- The spaced spelling the normalizer writes parses as Go reads it.
#guard (fromExternal go "return a/ -b" : List Go.Surface.SStmt)
  = [.ret [.binop "/" (.ident "a") (.unop "-" (.ident "b"))]]
#guard (fromExternal go "return x*y/ -z" : List Go.Surface.SStmt)
  = [.ret [.binop "/" (.binop "*" (.ident "x") (.ident "y")) (.unop "-" (.ident "z"))]]

/-! ## A trailing comma closes a call's argument list, and only that

  gofmt writes `f(a, b,)` when the `)` sits on its own line. The postfix
  comma's result is accepted by the call rule alone, so the two shapes
  go/parser refuses fail here too. -/

#guard (fromExternal go "f(a, b,)" : Go.Surface.SExpr)
  = .call (.ident "f") [.ident "a", .ident "b"]

-- RE-PINNED in Phase 1, messages only. Before, `f(a,,)` and
-- `f(a,, b)` parsed as postfix commas and failed at elaboration ("Type
-- mismatch when filling in blank 'args': failed to synthesize
-- Surface.ToArgs Surface.TrailingArgs"), and `f(,)` failed with "some
-- (expected ')' or go)". Now `var a, b T`'s leading comma rule (`"," y t`)
-- is tried at the second comma, gets further than the postfix comma before
-- failing, and Lean's longest match reports its error: all three fail to
-- parse. Still refused, as go/parser refuses them.
/-- error: Syntax error in input: some (expected go) -/
#guard_msgs(error) in
#check (fromExternal go "f(a,,)" : Go.Surface.SExpr)

/-- error: Syntax error in input: some (expected go) -/
#guard_msgs(error) in
#check (fromExternal go "f(a,, b)" : Go.Surface.SExpr)

/-- error: Syntax error in input: some (expected go) -/
#guard_msgs(error) in
#check (fromExternal go "f(,)" : Go.Surface.SExpr)

/-! ## The blank identifier is a target and nothing else (Phase 1)

  Spec Amendment 15: `_` is representable only as an assignment or define target.
  the multi-value rules produce it there (`Tests/GrammarStmt.lean`).
  A define whose every name is `_` declares nothing, which Go's type checker
  refuses ("no new variables on left side of :="), and a `var` name is not a
  target at all; all three fail to parse here. -/

/-- error: failed to synthesize
  Surface.DefineNames Surface.Blank

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "_ := e" : List Go.Surface.SStmt)

/-- error: failed to synthesize
  Surface.DefineNames (Surface.Targets false)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "_, _ := f()" : List Go.Surface.SStmt)

/-- error: Type mismatch when filling in blank 'x': Type mismatch when filling in blank 'x': expected to unify with ?m.1, got Surface.blank. -/
#guard_msgs(error) in
#check (fromExternal go "var _ uint64" : List Go.Surface.SStmt)

-- Never a value: not a result, not an operand, not an argument, not a
-- right-hand side.
/-- error: failed to synthesize
  Surface.ValueArgs Surface.Blank

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "x = _" : List Go.Surface.SStmt)

/-- error: failed to synthesize
  Surface.CallArgs (Surface.Targets true)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "f(a, _)" : Go.Surface.SExpr)

/-- error: failed to synthesize
  Surface.ValueArgs (Surface.Targets true)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "return a, _" : List Go.Surface.SStmt)

/-- error: Type mismatch when filling in blank 'x': Type mismatch when filling in blank 'x': expected to unify with ?m.1, got Surface.blank. -/
#guard_msgs(error) in
#check (fromExternal go "_++" : List Go.Surface.SStmt)

/-! ## Only a call is an expression statement (Phase 1)

  Go's parser accepts any expression as a statement and its type checker
  refuses all but calls and receives ("x + 1 (value of type int) is not
  used"). Here a call is `exprStmt`. Any other expression standing alone
  fails to elaborate (the coercion to a statement list exists for a call
  only); in a statement list or a loop body it becomes
  `Go.Surface.rejectStmt`, which `lower` refuses wherever it sits (class 2).
  Why the two differ: see "Call statements" in `Go/StmtBuilders.lean`. -/

/-- error: Type mismatch
  Surface.SExpr.binop "+" (Surface.SExpr.ident "x") (Surface.SExpr.lit 1)
has type
  Surface.SExpr
but is expected to have type
  List Surface.SStmt -/
#guard_msgs(error) in
#check (fromExternal go "x + 1" : List Go.Surface.SStmt)

#guard (fromExternal go "f(); x" : List Go.Surface.SStmt)
  = [.exprStmt (.call (.ident "f") []), Go.Surface.rejectStmt]
#guard (fromExternal go "x + 1; f()" : List Go.Surface.SStmt)
  = [Go.Surface.rejectStmt, .exprStmt (.call (.ident "f") [])]
#guard refusedAs (fromExternal go "a = b; x + 1; c = d") "rejectStmt"
#guard (fromExternal go "for i := 0; i < n; i++ { x[i] }" : List Go.Surface.SStmt)
  = [.forCount "i" (.ident "n") [Go.Surface.rejectStmt]]
#guard refusedAs (fromExternal go "for i := 0; i < n; i++ { x[i] }") "rejectStmt"

/-! ## A dotted name in a multi-name define (Phase 1)

  `c.f := e` fails to parse (the empty-slice case). In a list of names the selector
  reaches the builder, which gives `Go.Surface.rejectStmt`, and `lower`
  refuses that wherever it sits; go/parser refuses it too ("non-name c.f on
  left side of :="). -/

#guard (fromExternal go "a, c.f := e, g" : List Go.Surface.SStmt) = [Go.Surface.rejectStmt]
#guard refusedAs (fromExternal go "a, c.f := e, g") "rejectStmt"

/-! ## Identifiers are read as Lean reads them (spec Amendment 8)

  Lean's identifier reader continues through `'`, `!` and `?`
  (`Lean.isIdRest`), and a Go identifier contains none of them. The Go
  lexical pre-scan used to open a rune literal at every `'`, so after a quote
  inside an identifier it stopped looking for comment openers while Lean
  went on reading Go text. Measured at `abff1a1`, `x = a'`, two minus signs,
  ` b; y = c` parsed silently as `x = a'`, dropping `y = c`; `x = a'` with a
  slash-minus span parsed as `x = a' + 1`; and at `990c6cb`, after a first
  fix that looked only at the character before a quote, `x = a!'` and
  `x = a.b!'` with the same tail still dropped `y = c`, and `x = a?'` with a
  slash-minus span still parsed as `x = a?' + 1`.

  The scan now reads each identifier with Lean's own predicates
  (`Lean.isIdFirst`, `Lean.isIdRest`), refuses one that contains `'`, `!` or
  `?`, naming that character's byte offset, and opens a rune literal only at
  a quote outside an identifier. Unspaced `a!=b`, which is valid Go, is
  refused too; gofmt always writes `a != b` (see NOTES.md).

  RE-PINNED when the identifier scan was tightened: the five guards first committed in
  `990c6cb` read "quote at byte N directly follows an identifier character;
  Lean would read it as part of the identifier, and Go does not allow it
  there". Same inputs and same byte offsets; the message now names the
  character and where its identifier starts. -/

/-- error: Syntax error in input: Go lexical scan: `'` at byte 5 is inside the identifier starting at byte 4; Lean reads it as part of the identifier, and a Go identifier never contains it -/
#guard_msgs(error) in
#check (fromExternal go "x = a' -- b; y = c" : List Go.Surface.SStmt)

/-- error: Syntax error in input: Go lexical scan: `'` at byte 5 is inside the identifier starting at byte 4; Lean reads it as part of the identifier, and a Go identifier never contains it -/
#guard_msgs(error) in
#check (fromExternal go "x = a' /- b -/ + 1" : List Go.Surface.SStmt)

/-- error: Syntax error in input: Go lexical scan: `'` at byte 7 is inside the identifier starting at byte 6; Lean reads it as part of the identifier, and a Go identifier never contains it -/
#guard_msgs(error) in
#check (fromExternal go "x = a.b' -- b; y = c" : List Go.Surface.SStmt)

-- After a digit inside the identifier, and without a comment opener: `a.x'`
-- used to parse, as a selector with the field `x'` (NOTES.md, change 8).
/-- error: Syntax error in input: Go lexical scan: `'` at byte 6 is inside the identifier starting at byte 4; Lean reads it as part of the identifier, and a Go identifier never contains it -/
#guard_msgs(error) in
#check (fromExternal go "x = a1' + 1" : List Go.Surface.SStmt)

/-- error: Syntax error in input: Go lexical scan: `'` at byte 7 is inside the identifier starting at byte 6; Lean reads it as part of the identifier, and a Go identifier never contains it -/
#guard_msgs(error) in
#check (fromExternal go "x = a.x'" : List Go.Surface.SStmt)

-- `!` and `?` (spec Amendment 8): three inputs.
/-- error: Syntax error in input: Go lexical scan: `!` at byte 5 is inside the identifier starting at byte 4; Lean reads it as part of the identifier, and a Go identifier never contains it -/
#guard_msgs(error) in
#check (fromExternal go "x = a!' -- b; y = c" : List Go.Surface.SStmt)

/-- error: Syntax error in input: Go lexical scan: `?` at byte 5 is inside the identifier starting at byte 4; Lean reads it as part of the identifier, and a Go identifier never contains it -/
#guard_msgs(error) in
#check (fromExternal go "x = a?' /- b -/ + 1" : List Go.Surface.SStmt)

/-- error: Syntax error in input: Go lexical scan: `!` at byte 7 is inside the identifier starting at byte 6; Lean reads it as part of the identifier, and a Go identifier never contains it -/
#guard_msgs(error) in
#check (fromExternal go "x = a.b!' -- b; y = c" : List Go.Surface.SStmt)

/-! ### A backquote is refused

  Go's raw string is backquoted, but Lean's tokenizer reads a backquote as
  the opener of a name literal or a quotation, inside which two minus signs
  are a comment again, so the scan cannot model the region. It refuses the
  backquote and names its byte offset (the normalizer already refuses raw
  strings). -/

/-- error: Syntax error in input: Go lexical scan: a backquote at byte 4 would not open a raw string for Lean's tokenizer (it reads a name literal or a quotation there, and `--` inside is a comment again); raw strings are not accepted -/
#guard_msgs(error) in
#check (fromExternal go "x = `a`" : List Go.Surface.SStmt)

/-- error: Syntax error in input: Go lexical scan: a backquote at byte 11 would not open a raw string for Lean's tokenizer (it reads a name literal or a quotation there, and `--` inside is a comment again); raw strings are not accepted -/
#guard_msgs(error) in
#check (fromExternal go "x = 1; y = `-- b` + 2" : List Go.Surface.SStmt)

-- `a!b` no longer parses silently as the identifier `a!b`.
/-- error: Syntax error in input: Go lexical scan: `!` at byte 5 is inside the identifier starting at byte 4; Lean reads it as part of the identifier, and a Go identifier never contains it -/
#guard_msgs(error) in
#check (fromExternal go "x = a!b" : List Go.Surface.SStmt)

-- Unspaced `!=` is valid Go but refused here; gofmt always spaces it.
/-- error: Syntax error in input: Go lexical scan: `!` at byte 5 is inside the identifier starting at byte 4; Lean reads it as part of the identifier, and a Go identifier never contains it -/
#guard_msgs(error) in
#check (fromExternal go "x = a!=b" : List Go.Surface.SStmt)

-- Lean's escaped identifier `«…»` would swallow Go text up to `»`.
/-- error: Syntax error in input: Go lexical scan: `«` at byte 4 would open a Lean escaped identifier, and Go does not allow it there -/
#guard_msgs(error) in
#check (fromExternal go "x = «a -- b; y = c»" : List Go.Surface.SStmt)

-- A quote where a Go rune literal can begin is not the scan's business: it
-- reaches the parser, which has no rune rule and refuses it there. These
-- pass the scan (the messages are the parser's, not the scan's).
/-- error: Syntax error in input: some (expected go) -/
#guard_msgs(error) in
#check (fromExternal go "x = 'a'" : List Go.Surface.SStmt)

/-- error: Syntax error in input: some (expected go) -/
#guard_msgs(error) in
#check (fromExternal go "x = !'a'" : List Go.Surface.SStmt)

/-- error: Syntax error in input: some (expected ')' or go) -/
#guard_msgs(error) in
#check (fromExternal go "f('a')" : Go.Surface.SExpr)

-- RE-PINNED with fixed slices: the slice rules may also begin a bracket
-- with `:`, so the message now names it.
/-- error: Syntax error in input: some (expected ':' or go) -/
#guard_msgs(error) in
#check (fromExternal go "a['b']" : Go.Surface.SExpr)

-- A digit is not inside an identifier, so `1'a'` is a number then a rune
-- literal, as Lean reads it too; the parser reads `x = 1` and stops at the
-- rune.
/-- error: Syntax error in input: unexpected trailing characters 'a' -/
#guard_msgs(error) in
#check (fromExternal go "x = 1'a'" : List Go.Surface.SStmt)

-- The scan accepts a spaced `!=` and a `!` before an operand.
#guard (fromExternal go "x = a != b" : List Go.Surface.SStmt)
  = [.assign [.ident "x"] [.binop "!=" (.ident "a") (.ident "b")]]
#guard (fromExternal go "x = !a" : List Go.Surface.SStmt)
  = [.assign [.ident "x"] [.unop "!" (.ident "a")]]

/-! ## A literal's type is a type, never a keyword or a parenthesized expression (Phase 1)

  A composite literal's type is a name, `pkg.T`, `[N]T` or `[]T`, as
  go/parser's `isLiteralType` admits them. go/parser refuses a parenthesized
  type ("cannot parenthesize type in composite literal") and never reads a
  keyword as a type. Here `(T){}` fails because the parenthesis rule leaves a
  marker (`Go.Surface.paren`) that no literal-type instance accepts, and a
  keyword fails because `Go.Surface.TypeOf` reports it as one. -/

/-- error: failed to synthesize
  Surface.TypeOf (Surface.paren (Surface.SExpr.ident "T")) false

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "(T){}" : Go.Surface.SExpr)

/-- error: failed to synthesize
  Surface.TypeOf (Surface.SExpr.ident "select") false

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "select{}" : Go.Surface.SExpr)

/-- error: failed to synthesize
  Surface.TypeOf (Surface.SExpr.ident "func") false

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "func{}" : Go.Surface.SExpr)

namespace GoTest.Keywords

/-- The go1.24 keywords (the spec's "Keywords" section), all 25. -/
def goKeywords : List String :=
  [ "break", "case", "chan", "const", "continue", "default", "defer", "else",
    "fallthrough", "for", "func", "go", "goto", "if", "import", "interface",
    "map", "package", "range", "return", "select", "struct", "switch", "type",
    "var" ]

open Lean Elab Term Meta in
/-- Does `fromExternal go s` elaborate, at type `SExpr`, to a term with no
    open metavariable and no error? A parse failure, a failed instance and a
    logged error all count as `false`. -/
def elaboratesAsSExpr (s : String) : TermElabM Bool := do
  let saved ← Core.getMessageLog
  Core.resetMessageLog
  let ok ← try
      let e ← fromExternal' `go s (some (Lean.mkConst ``Go.Surface.SExpr))
      let e ← instantiateMVars e
      let ty ← instantiateMVars (← inferType e)
      pure (!e.hasExprMVar && ty == Lean.mkConst ``Go.Surface.SExpr)
    catch _ => pure false
  let errs := (← Core.getMessageLog).hasErrors
  Core.setMessageLog saved
  return ok && !errs

open Lean Elab Term in
-- Every keyword is refused as a literal's type, with `{}`, with an element,
-- and as the package of `pkg.T`; the same shapes with an ordinary name
-- elaborate, so the check can tell the two apart.
#eval show TermElabM Unit from do
  unless goKeywords.length == 25 do throwError "want 25 keywords"
  for ok in ["T{}", "T{1}", "pkg.T{}", "uint64{}"] do
    unless ← elaboratesAsSExpr ok do throwError m!"{ok} should elaborate"
  for kw in goKeywords do
    for s in [kw ++ "{}", kw ++ "{1}", kw ++ ".T{}"] do
      if ← elaboratesAsSExpr s then throwError m!"{s} elaborates, but its type is a keyword"

end GoTest.Keywords

-- The elided form is accepted only inside an outer literal.
/-- error: failed to synthesize
  Surface.ValueArgs Surface.Elided

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "x = {1}" : List Go.Surface.SStmt)

-- An array length must be a literal: `SType.array` holds a `Nat`, and
-- `go-oracle asts` refuses any other length too.
/-- error: Type mismatch when filling in blank 't': failed to synthesize
  Surface.ArrayLen (Surface.SExpr.ident "n")

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "var x [n]uint64" : List Go.Surface.SStmt)

-- `*T{}` is `*(T{})` to Go, a dereference; it is not the literal `(*T){}`.
-- RE-PINNED in Phase 1. Before: no rule read a dereference, and it
-- failed at elaboration ("Type mismatch when filling in blank 't': Type
-- mismatch when filling in blank 't': expected to unify with ?m.1, got
-- Surface.ptrTo (Surface.SExpr.ident "T")."). Now the `*` rule reads it as
-- go/parser does, the dereference of the literal `T{}`, and never as the
-- literal `(*T){}`.
#guard (fromExternal go "*T{}" : Go.Surface.SExpr) = .deref (.composite (some (.named none "T")) [])
/-- error: failed to synthesize
  Surface.TypeOf (Surface.paren (Surface.star (Surface.SExpr.ident "T"))) false

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "(*T){}" : Go.Surface.SExpr)

-- A keyed element is not a slice expression, and not an argument or value:
-- inside `x[…]` the slice rules read the `:`, and the keyed-element rule is
-- never tried there (DSLean change 11).
#guard (fromExternal go "x[a:b]" : Go.Surface.SExpr) = .sliceExpr (.ident "x") (some (.ident "a")) (some (.ident "b"))
#guard (fromExternal go "x[:b]" : Go.Surface.SExpr) = .sliceExpr (.ident "x") none (some (.ident "b"))
#guard (fromExternal go "x[a:]" : Go.Surface.SExpr) = .sliceExpr (.ident "x") (some (.ident "a")) none
#guard (fromExternal go "x[:]" : Go.Surface.SExpr) = .sliceExpr (.ident "x") none none

/-- error: failed to synthesize
  Surface.CallArgs Surface.KeyedElem

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "f(a: 1)" : Go.Surface.SExpr)

-- Every composite, type and `&` is refused by `lower`.
#guard exprRefusedAs (fromExternal go "T{}") "composite"
#guard exprRefusedAs (fromExternal go "[4]uint64{1}") "composite"
#guard refusedAs (fromExternal go "var x [4]uint64") "varDecl"
#guard refusedAs (fromExternal go "var p *T") "varDecl"

/-! ## Dereference, generic types and `var` lists: what stays refused (Phase 1)

  The forms Phase 1 added (`Tests/GrammarStmt.lean`, "Forms the Phase 1
  functions need") leave these refused. -/

-- A dereference is not a name: `*p := e` is refused by go/parser ("non-name
-- on left side of :="). `star e` has no `NotSelector` instance, so it fails
-- to elaborate.
/-- error: failed to synthesize
  Surface.NotSelector (Surface.star (Surface.SExpr.ident "p"))

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "*p := e" : List Go.Surface.SStmt)

-- `var x T = e` reads its name and type at `orOrLevel`, not `typeLevel` (see
-- the rule in Go/Grammar.lean), so two legal shapes are refused: an array
-- type reads the name as `x[4]`, which the builder refuses (`rejectStmt`);
-- with a pointer type the rule fails (`p * T` leaves no type), so the text
-- reads as `var p *T` followed by `= q`, whose target is a statement list
-- and fails to elaborate. A list of values is refused the same way, because
-- the value slot does not take the comma.
#guard refusedAs (fromExternal go "var x [4]uint64 = y") "rejectStmt"
/-- error: failed to synthesize
  Surface.ArgItems (List Surface.SStmt)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "var p *T = q" : List Go.Surface.SStmt)
/-- error: failed to synthesize
  Surface.ToArgs (List Surface.SStmt)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "var a, b uint64 = x, y" : List Go.Surface.SStmt)

-- A name in a `var` list must be an identifier.
#guard refusedAs (fromExternal go "var a, b.c T") "rejectStmt"

namespace GoTest.Keywords

open Lean Elab Term Meta in
/-- `elaboratesAsSExpr` for a statement list. -/
def elaboratesAsStmts (s : String) : TermElabM Bool := do
  let saved ← Core.getMessageLog
  Core.resetMessageLog
  let ty := Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) (Lean.mkConst ``Go.Surface.SStmt)
  let ok ← try
      let e ← fromExternal' `go s (some ty)
      let e ← instantiateMVars e
      pure (!e.hasExprMVar)
    catch _ => pure false
  let errs := (← Core.getMessageLog).hasErrors
  Core.setMessageLog saved
  return ok && !errs

open Lean Elab Term in
-- A keyword is refused as a type under `*`, as a generic type or its type
-- argument, and as the type of a `var` list or of a `var` with a value; the
-- same shapes with an ordinary name elaborate.
#eval show TermElabM Unit from do
  for ok in ["[]*T{}", "G[T]{}", "G[*pkg.T]{}"] do
    unless ← elaboratesAsSExpr ok do throwError m!"{ok} should elaborate"
  for ok in ["var p *T", "var a, b T", "var a, b *T", "var x T = 1"] do
    unless ← elaboratesAsStmts ok do throwError m!"{ok} should elaborate"
  for kw in goKeywords do
    for s in ["[]*" ++ kw ++ "{}", kw ++ "[T]{}", "G[" ++ kw ++ "]{}", "G[*" ++ kw ++ "]{}"] do
      if ← elaboratesAsSExpr s then throwError m!"{s} elaborates, but a type in it is a keyword"
    for s in ["var p *" ++ kw, "var a, b " ++ kw, "var a, b *" ++ kw, "var x " ++ kw ++ " = 1"] do
      if ← elaboratesAsStmts s then throwError m!"{s} elaborates, but its type is a keyword"

end GoTest.Keywords

/-! ## The edwards25519 points: what lowering refuses

  The point package of `Tests/Lower.lean` ("The edwards25519 points") and
  the miniature packages beside it. Each refusal is one the point functions
  must never be accepted around: `==` on a type that is not comparable, a
  variadic call lowering cannot pack, a local whose address is taken that
  cannot be moved to the heap, and a call lifted out of the right operand of
  `&&`. -/

namespace GoTest.PointRefusals

open Go Go.Surface Tests.Lower

-- `==` on a slice-typed operand, in a program and in `lowerFn`.
#guard Slices.lpRefusal Slices.sigMix (fromExternal go "if a == a { return 1 }; return 0")
  = some ("binop", "== on an operand whose type is not comparable (a slice, or an array or struct holding one)")
#guard (match Go.lowerFn [] [] (fromExternal go_sig "func f(a, b []byte) int")
    (fromExternal go "if a != b { return 1 }; return 0") with
  | .error r => (r.construct, r.detail) == ("binop", "!= on an operand whose type is not comparable (a slice, or an array or struct holding one)")
  | .ok _ => false)
-- And on a struct holding a slice.
#guard (match Go.lowerFn [("S", .strct [("s", .slice .byte)])] []
    (fromExternal go_sig "func f(a, b S) int") (fromExternal go "if a == b { return 1 }; return 0") with
  | .error r => r.construct == "binop"
  | .ok _ => false)

-- A call of the variadic `see` with no trailing arguments: Go passes `nil`.
#guard (match Points.Order.lpC Points.Order.sigMain (fromExternal go "see(); return 0") with
  | .error r => (r.construct, r.detail) == ("exprStmt", "a call of the variadic see with no trailing arguments (Go passes nil, which is not modelled)")
  | .ok _ => false)
-- A variadic function of another package has no entry in the package
-- table, so a call of it is refused rather than bound unpacked.
#guard extTabled [] [fromExternal go_sig "func Join(ps ...*Buf) int"] (by decide) = []
#guard (match Go.lowerProgFn (({} : Pkg).withImports [("bytes", extTabled [] [fromExternal go_sig "func Join(ps ...*Buf) int"] (by decide))])
    [] [] (fromExternal go_sig "func f(a []byte) int") (fromExternal go "return bytes.Join(a)") with
  | .error r => (r.construct, r.detail) == ("call", "bytes.Join, which the package table does not hold")
  | .ok _ => false)
-- A call of a function of the package with the wrong number of arguments.
#guard (match Points.Order.lpC Points.Order.sigMain (fromExternal go "p := f(cnt); return 0") with
  | .error r => (r.construct, r.detail) == ("call", "a call of f with 1 arguments for its 0 parameters")
  | .ok _ => false)

-- A method called on a local that no `var` declares (`w := *v`, a copy):
-- it cannot be moved to the heap, so the call would receive a frame
-- pointer. Refused, where the point package asks for struct locals on the
-- heap.
#guard Points.lpRefusal Go.Phase1.Edwards25519.Src.pointFromP2Sig
    (fromExternal go "w := *v; w.fromP2(p); return v")
  = some ("func", "a local whose address is taken that no `var` declares as an array or a struct, so it cannot be moved to the heap")
-- A parameter of struct type, likewise.
#guard Points.lpRefusal (fromExternal go_sig "func (v *Point) G(w Point, p *projP2) *Point")
    (fromExternal go "w.fromP2(p); return v")
  = some ("func", "a local whose address is taken that no `var` declares as an array or a struct, so it cannot be moved to the heap")
-- The same with `var w Point`, which can be moved, is accepted.
#guard Points.lpRefusal Go.Phase1.Edwards25519.Src.pointFromP2Sig
    (fromExternal go "var w Point; w.fromP2(p); return v") = none

-- A call in the right operand of `&&`: Go calls it only when the left
-- operand is true, so it is not lifted to run first.
#guard (match Points.Order.lpC Points.Order.sigMain
    (fromExternal go "if cnt.n == 0 && f().n == 1 { return 1 }; return 0") with
  | .error r => (r.construct, r.detail) == ("binop", "a call, new(T) or package variable in the right operand of && (Go evaluates it only when the left operand is true)")
  | .ok _ => false)
-- Likewise the right operand of `||`: Go calls it only when the left
-- operand is false.
#guard (match Points.Order.lpC Points.Order.sigMain
    (fromExternal go "if cnt.n == 0 || f().n == 1 { return 1 }; return 0") with
  | .error r => (r.construct, r.detail) == ("binop", "a call, new(T) or package variable in the right operand of || (Go evaluates it only when the left operand is false)")
  | .ok _ => false)

end GoTest.PointRefusals

/-! ## `int8`: a constant that does not fit is refused, never wrapped

  Go's compiler refuses `int8(200)`, and `x + 200` for `x int8`: an untyped
  constant must be representable in the type it is given. Both parse and
  lower to the evaluated tree as they stand (class 3), and the evaluator
  refuses them, where wrapping would give -56. The same constant at 127
  fits and evaluates. Where lowering itself gives a constant its type (a
  declared variable, a returned value), it refuses it by name. -/

namespace GoTest.Int8Refusals

open Go Go.Surface

def rInt8 : State := { env := [("x", .i8 1)], store := rStore }

-- `int8(200)`: lowered as written, refused by the evaluator.
#guard GoTest.lx (fromExternal go "int8(200)") = .conv .int8 (.lit 200)
#guard evalExpr rInt8 (GoTest.lx (fromExternal go "int8(200)")) = none
#guard evalExpr rInt8 (GoTest.lx (fromExternal go "int8(128)")) = none
#guard evalExpr rInt8 (GoTest.lx (fromExternal go "int8(127)")) = some (.i8 127)
-- `x + 200`: likewise; `x + 127` wraps at run time, as Go's does.
#guard GoTest.lx (fromExternal go "x + 200") = .bin .add (.var "x") (.lit 200)
#guard evalExpr rInt8 (GoTest.lx (fromExternal go "x + 200")) = none
#guard evalExpr rInt8 (GoTest.lx (fromExternal go "200 + x")) = none
#guard evalExpr rInt8 (GoTest.lx (fromExternal go "x + 127")) = some (.i8 (-128))

/-- `lowerFn` of `func f(x int8) int8` with this body: the refusal's detail. -/
def int8FnRefusal (body : List SStmt) : Option String :=
  match Go.lowerFn [] [] (fromExternal go_sig "func f(x int8) int8") body with
  | .error r => some r.detail
  | .ok _ => none

-- A declared `int8` and a returned value give the constant its type in
-- lowering, which refuses it there.
#guard int8FnRefusal (fromExternal go "var y int8 = 200; return y")
  = some "the constant 200 is out of range for its type"
#guard int8FnRefusal (fromExternal go "return 200")
  = some "the constant 200 is out of range for its type"
#guard int8FnRefusal (fromExternal go "var y int8 = 127; return y") = none

end GoTest.Int8Refusals

/-! ## The nistec points: what lowering refuses

  A miniature package in the shapes of the nistec points (`E` a field
  element, `PP` a point holding pointers, `VP` one holding values, as in
  `Tests/Heap.lean`), and the nistec helper's signature beside fiat's. Each
  refusal is one Go's type checker or the fragment makes:

  * a pointer field used where its pointee's value is wanted, or its
    address where the pointer is wanted;
  * a literal naming a field the type does not have, naming its fields out
    of order, or leaving a pointer field out (its zero value `nil` is not
    modelled);
  * a return of two values where one is wanted, and a function with two
    unnamed results under `lowerFn`;
  * a `bool` in arithmetic or converted to an integer type, in lowering and
    in the evaluator; and the predeclared constants `true`, `false` and a
    `bool`'s zero value, which evaluate as Go gives them;
  * two functions of one key in a set linked under unqualified names:
    nistec's helper `p256Square` beside fiat's `p256Square`, refused when the
    signature table is built (a program's package comes from the same list),
    and accepted once the helper is renamed `nistecP256Square`, as the
    normalizer writes it. -/

namespace GoTest.NistecRefusals

open Go Go.Surface

def tys : List STypeDecl :=
  fromExternal go_typedecl "type E struct { v uint64 }; type PP struct { x *E; y *E; z *E }; type VP struct { x E; y E; z E }"

set_option maxRecDepth 100000 in
#guard (Go.typeTable tys).isOk
def tt : TypeTable := typeTabled tys (by decide)

def sigs : List SSig :=
  [ fromExternal go_sig "func val(e E) uint64", fromExternal go_sig "func ptr(e *E) uint64" ]

set_option maxRecDepth 100000 in
#guard (Go.sigTable tt sigs).isOk
def st : SigTable := sigTabled tt sigs (by decide)

set_option maxRecDepth 100000 in
#guard (Go.pkgOf tt sigs []).isOk
def pk : Pkg := ((pkgOfd tt sigs [] (by decide)).withTypes tys).withHeapStructs

/-- `lowerProgFn` of `sig` with this body: the refusal, if any. -/
def lpRefusal (sig : SSig) (body : List SStmt) : Option (String × String) :=
  match Go.lowerProgFn pk tt st sig body with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

/-! ### A pointer field where its pointee is wanted -/

-- `e = p.x` with `e E` and `x *E`.
#guard lpRefusal (fromExternal go_sig "func f(p *PP) uint64")
    (fromExternal go "var e E; e = p.x; return e.v")
  = some ("assign", "a value with 1 pointers in front of its type where 0 are wanted (a pointer field used where its pointee is wanted, or the reverse)")
-- `return p.x` from a function returning an `E`.
#guard lpRefusal (fromExternal go_sig "func f(p *PP) E") (fromExternal go "return p.x")
  = some ("ret", "a value with 1 pointers in front of its type where 0 are wanted (a pointer field used where its pointee is wanted, or the reverse)")
-- `val(p.x)`, where `val` takes an `E`.
#guard lpRefusal (fromExternal go_sig "func f(p *PP) uint64") (fromExternal go "return val(p.x)")
  = some ("call", "an argument of val with 1 pointers in front of its type where the parameter has 0 (a pointer field passed where its pointee is wanted, or the reverse)")
-- `ptr(&p.x)`, a `**E` where `ptr` takes an `*E`: P-256's spelling on a
-- P-384 point.
#guard lpRefusal (fromExternal go_sig "func f(p *PP) uint64") (fromExternal go "return ptr(&p.x)")
  = some ("call", "an argument of ptr with 2 pointers in front of its type where the parameter has 1 (a pointer field passed where its pointee is wanted, or the reverse)")
-- Each the right way round is accepted: the pointer field passed as the
-- pointer, a value field's address, and a value field's value.
#guard lpRefusal (fromExternal go_sig "func f(p *PP) uint64") (fromExternal go "return ptr(p.x)") = none
#guard lpRefusal (fromExternal go_sig "func f(v *VP) uint64") (fromExternal go "return ptr(&v.x)") = none
#guard lpRefusal (fromExternal go_sig "func f(v *VP) uint64") (fromExternal go "return val(v.x)") = none
#guard lpRefusal (fromExternal go_sig "func f(v *VP) E") (fromExternal go "return v.x") = none

/-! ### Struct literals -/

-- A key that is not a field, with fields left out and with every field
-- named.
#guard lpRefusal (fromExternal go_sig "func f(a *E) *VP") (fromExternal go "return &VP{x: *a, w: *a}")
  = some ("composite", "the field w, which is not a field of the struct")
#guard lpRefusal (fromExternal go_sig "func f(a *E) VP") (fromExternal go "return VP{x: *a, y: *a, w: *a}")
  = some ("composite", "the field w where z is wanted (want every field, in declaration order)")
-- Keys out of declaration order.
#guard lpRefusal (fromExternal go_sig "func f(a *E) *VP") (fromExternal go "return &VP{y: *a, x: *a}")
  = some ("composite", "the field x named twice or out of declaration order in a keyed struct literal")
-- A pointer field left out: its zero value is `nil`.
#guard lpRefusal (fromExternal go_sig "func f() *PP") (fromExternal go "return &PP{x: new(E)}")
  = some ("composite", "a struct literal without the field y, whose type has an array, a slice or a pointer in it (no literal writes its zero value)")
-- A value field left out of a value literal is its zero value, written out
-- (`E` holds no array), so it is accepted.
#guard lpRefusal (fromExternal go_sig "func f(a *E) VP") (fromExternal go "return VP{x: *a}")
  = none

/-! ### Two results -/

#guard lpRefusal (fromExternal go_sig "func f(a *E) uint64") (fromExternal go "return a.v, a.v")
  = some ("ret", "at most one result")
#guard (match Go.lowerFn [] []
    { recv := none, name := "f", params := [{ names := ["a"], ty := .basic "uint64" }],
      results := [.basic "uint64", .basic "uint64"] }
    (fromExternal go "return a") with
  | .error r => (r.construct, r.detail) == ("results", "at most one result")
  | .ok _ => false)

/-! ### `bool` -/

-- Arithmetic, a bitwise operator, ordering and a conversion on a `bool`
-- parameter or a `bool` constant are refused in lowering.
#guard lpRefusal (fromExternal go_sig "func f(ok bool) bool") (fromExternal go "return ok + ok")
  = some ("binop", "operator + on a bool (Go defines only ==, != and && there)")
#guard lpRefusal (fromExternal go_sig "func f(ok bool) bool") (fromExternal go "return true & ok")
  = some ("binop", "operator & on a bool (Go defines only ==, != and && there)")
#guard lpRefusal (fromExternal go_sig "func f(ok bool) bool") (fromExternal go "return ok < true")
  = some ("binop", "operator < on a bool (Go defines only ==, != and && there)")
#guard lpRefusal (fromExternal go_sig "func f(ok bool) uint64") (fromExternal go "return uint64(ok)")
  = some ("call", "conversion of a bool to uint64 (Go converts no bool to an integer type)")
#guard lpRefusal (fromExternal go_sig "func f() int") (fromExternal go "return int(false)")
  = some ("call", "conversion of a bool to int (Go converts no bool to an integer type)")
#guard lpRefusal (fromExternal go_sig "func f(a *E) (ok bool)") (fromExternal go "x := uint8(ok); return")
  = some ("call", "conversion of a bool to uint8 (Go converts no bool to an integer type)")
-- `==`, `!=` and `&&` on bools are Go's, and accepted.
#guard lpRefusal (fromExternal go_sig "func f(ok bool) bool") (fromExternal go "return ok == true && ok != false")
  = none
-- The evaluator refuses the same, whatever lowering knows: arithmetic on two
-- bools, and a conversion of one; and gives `true`, `false` and the zero value
-- of a `bool` as Go does.
#guard evalExpr { env := [], store := { arrays := fun _ => #[] } }
  (.bin .add (.boolLit true) (.boolLit false)) = none
#guard evalExpr { env := [("b", .bool true)], store := { arrays := fun _ => #[] } }
  (.conv .uint64 (.var "b")) = none
#guard evalExpr { env := [], store := { arrays := fun _ => #[] } } (.boolLit true) = some (.bool true)
#guard evalExpr { env := [], store := { arrays := fun _ => #[] } } (.boolLit false) = some (.bool false)
#guard zeroVal .bool = some (.bool false)
#guard evalExpr { env := [], store := { arrays := fun _ => #[] } } (.conv .bool (.lit 1)) = none

/-! ### Two functions of one key -/

open Go.Phase1.Nistec.Src Go.Phase1.NistecFiat.Src in
/-- nistec's helper under its Go name, as it would be linked without the
    rename. -/
def helperAsInGo : SSig := { nistecP256SquareSig with name := "p256Square" }

open Go.Phase1.Nistec.Src Go.Phase1.NistecFiat.Src in
#guard (match Go.sigTable nistecFiatTypeTable [p256SquareSig, helperAsInGo] with
  | .error r => (r.construct, r.detail) == ("sigTable", "two functions with the key p256Square (a linked program's keys must be distinct)")
  | .ok _ => false)
-- Renamed, as the normalizer writes it, the two are distinct.
open Go.Phase1.Nistec.Src Go.Phase1.NistecFiat.Src in
#guard (Go.sigTable nistecFiatTypeTable [p256SquareSig, nistecP256SquareSig]).isOk
-- Two methods of one type and name are refused, under the key `T.M`; a
-- method and a plain function of one name are not, as their keys differ.
#guard (match Go.sigTable tt [fromExternal go_sig "func (e *E) M() uint64",
    fromExternal go_sig "func (f *E) M(k uint64) uint64"] with
  | .error r => (r.construct, r.detail) == ("sigTable", "two functions with the key E.M (a linked program's keys must be distinct)")
  | .ok _ => false)
#guard (Go.sigTable tt [fromExternal go_sig "func (e *E) M() uint64",
    fromExternal go_sig "func M(e *E) uint64"]).isOk

end GoTest.NistecRefusals

/-! ## Control flow that stays refused (the SHA-384/512 run)

  The general `if` with `else` and `else if`, `switch` with case lists and
  `default`, the condition loop, n-way assignment and `append` parse, and
  `lowerProgFn` translates them (Tests/Lower.lean, "The general `if`,
  `switch`, …"). These near misses stay refused, each by the grammar or by
  the translation, with its reason. -/

namespace GoTest.ControlRefusals

open Go Go.Surface Tests.Lower.Sh

/-! ### `fallthrough`

  No rule: `fallthrough` is an identifier standing as a statement, which the
  builders make `rejectStmt`, so the clause holding it is refused, never
  read as falling into the next clause or as ending this one. -/

#guard (fromExternal go "switch x {\ncase 1:\n    fallthrough;\ncase 2:\n    y = 1\n}" : List SStmt)
  = [.switch (.ident "x") [.caseOf [.lit 1] [Go.Surface.rejectStmt], .caseOf [.lit 2] [.assign [.ident "y"] [.lit 1]]]]
#guard (lpRefusal sigReset (fromExternal go "switch d.size {\ncase 1:\n    d.nx = 1;\n    fallthrough;\ncase 2:\n    d.nx = 2\n}")).map (·.1)
  = some "rejectStmt"

/-! ### Labelled `break` and `continue`, and a label

  Both parse with their label (`SStmt.brk`, `SStmt.cont`) and the
  translation refuses them by name, inside a condition loop and inside an
  `if` there too. A labelled statement `L: …` has no rule: the keyed-element
  rule reads `L: for …` as a key and a value, and a statement is no element
  value, so it fails to elaborate. -/

#guard lpRefusal sigBlk (fromExternal go "for len(p) > 0 {\n    break L\n}")
  = some ("brk", "the labelled break L")
#guard lpRefusal sigBlk (fromExternal go "for len(p) > 0 {\n    if len(p) > 1 {\n        break L\n    };\n    p = p[1:]\n}")
  = some ("brk", "the labelled break L")
#guard lpRefusal sigBlk (fromExternal go "for len(p) > 0 {\n    continue L\n}")
  = some ("cont", "continue (only break leaves a loop early)")

/-- error: failed to synthesize
  ElemValue (List SStmt)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go "L:\nfor len(p) > 0 {\n    p = p[1:]\n}" : List SStmt)

/-! ### `goto`

  `goto L` is two identifiers with nothing between them, as above
  ("`goto` and `select`"); inside a condition loop too. -/

/-- error: Syntax error in input: unexpected trailing characters L -/
#guard_msgs(error) in
#check (fromExternal go "goto L" : List SStmt)

/-! ### A `switch` or an `if` with an init statement, and a tagless `switch`

  The tag and the condition slots are delimited, so they take no sequencing
  node: the rule stops at the `;` wanting `{`. An init statement without a
  tag, `switch x := f() {`, parses the statement into the tag slot, which
  must be an expression, and fails to elaborate. A `switch` with no tag has
  no rule: its tag slot, a header slot, meets the forbidden `{`. -/

/-- error: Syntax error in input: some (expected '{') -/
#guard_msgs(error) in
#check (fromExternal go "switch x := d.size; x {\ncase 1:\n    y = 1\n}" : List SStmt)

/-- error: Syntax error in input: some (expected '{') -/
#guard_msgs(error) in
#check (fromExternal go "if x := f(); x > 0 {\n    y = 1\n}" : List SStmt)

/-- error: Syntax error in input: some (expected forbidden token) -/
#guard_msgs(error) in
#check (fromExternal go "switch {\ncase a:\n    y = 1\n}" : List SStmt)

/-! ### `select`

  `select { … }` reads as a composite literal of the type `select`, which
  `Go.Surface.TypeOf` refuses as a keyword (above, "`goto` and `select`");
  with a communication clause it fails to parse (the case list, parsed with
  `:` forbidden, stops at `<-`, which no rule continues). -/

/-- error: Syntax error in input: some (expected ':') -/
#guard_msgs(error) in
#check (fromExternal go "select {\ncase c <- 1:\n}" : List SStmt)

end GoTest.ControlRefusals

/-! ## Embedded fields, unnamed results and three-clause loops that stay refused

  Embedded fields, parenthesized unnamed result lists and the general
  three-clause loop parse, and `lowerProgFn` translates them
  (Tests/Lower.lean, "Embedded fields, unnamed results, three-clause loops
  …"). These near misses stay refused, each by the grammar, the type table
  or the translation, with its reason. -/

namespace GoTest.EmbedRefusals

open Go Go.Surface

/-! ### `continue` in a three-clause loop

  Refused by name, as everywhere: the condition-loop translation runs the
  post statement at the end of the body, which a `continue` would skip. -/

#guard Tests.Lower.Emb.lpRefusal Tests.Lower.Emb.sigFill
    (fromExternal go "for i := 0; i < n; i++ {\n    if i > 2 {\n        continue\n    };\n    n = n - 1\n};\nreturn n")
  = some ("cont", "continue (only break leaves a loop early)")
#guard Tests.Lower.Emb.lpRefusal Tests.Lower.Emb.sigFill
    (fromExternal go "for ; n > 0; n += 1 {\n    continue\n};\nreturn n")
  = some ("cont", "continue (only break leaves a loop early)")

/-! ### A three-clause header with an empty clause

  A slot cannot be empty: a missing post statement has no rule (the post
  slot, a header slot, meets the forbidden `{`). -/

/-- error: Syntax error in input: some (expected forbidden token) -/
#guard_msgs(error) in
#check (fromExternal go "for i := 0; i < n; { x = 1 }" : List SStmt)

/-! ### An embedded pointer field, a qualified embedded field, a tag

  Only an identifier is an embedded field. `*B` and `p.B` parse into a field
  whose type no Go type has, which the type table refuses; a tag has no rule
  (no string constant parses in the `go_typedecl` category). -/

#guard (match typeTable (fromExternal go_typedecl "type B struct { x int }; type A struct { *B }") with
  | .error r => (r.construct, r.detail)
      == ("basic", "type (embedded field that is not a type name) (want one of the eight basic types)")
  | .ok _ => false)
#guard (match typeTable (fromExternal go_typedecl "type A struct { p.B; x int }; type C struct { y int }") with
  | .error r => (r.construct, r.detail)
      == ("basic", "type (embedded field that is not a type name) (want one of the eight basic types)")
  | .ok _ => false)

/-- error: Syntax error in input: some (expected '}') -/
#guard_msgs(error) in
#check (fromExternal go_typedecl "type A struct { x int \"tag\" }" : STypeDecl)

/-- error: Syntax error in input: some (expected '}') -/
#guard_msgs(error) in
#check (fromExternal go_typedecl "type A struct { B \"tag\" }" : STypeDecl)

/-! ### An ambiguous promoted field

  Go's selector rule takes the field at the shallowest depth and makes the
  selector illegal when that depth has two: `R` embeds `P` and `Q`, which
  both have `f`. Refused, at every form that selects a field. -/

def tys : List STypeDecl :=
  fromExternal go_typedecl "type P struct { f int }; type Q struct { f int }; type R struct { P; Q }; type S struct { R; g int }"

#guard (typeTable tys).isOk
def tt : TypeTable := typeTabled tys (by decide)

def sigH : SSig := fromExternal go_sig "func h(s *S) int"
def sigK : SSig := fromExternal go_sig "func k(r *R) int"
def sigP : SSig := fromExternal go_sig "func p(x *int) int"
def sigs : List SSig := [sigH, sigK, sigP]

#guard (sigTable tt sigs).isOk
def st : SigTable := sigTabled tt sigs (by decide)

#guard (pkgOf tt sigs []).isOk
def pk : Pkg := (pkgOfd tt sigs [] (by decide)).withTypes tys

/-- `lowerProgFn` of `sig` with this body: the refusal, if any. -/
def lpRefusal (sig : SSig) (body : List SStmt) : Option (String × String) :=
  match Go.lowerProgFn pk tt st sig body with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

def ambiguous (c : String) : Option (String × String) :=
  some (c, "the selector .f, ambiguous: more than one embedded field at the shallowest depth has a field f")

#guard lpRefusal sigK (fromExternal go "return r.f") = ambiguous "sel"
#guard lpRefusal sigH (fromExternal go "return s.f") = ambiguous "sel"
#guard lpRefusal sigH (fromExternal go "s.f = 1;\nreturn 0") = ambiguous "assign"
#guard lpRefusal sigH (fromExternal go "return p(&s.f)") = ambiguous "addrOf"
#guard lpRefusal sigK (fromExternal go "return p(&r.f)") = ambiguous "addrOf"
#guard lpRefusal sigH (fromExternal go "return k(&s.R)") = none
-- The field each embedded struct has, named through it, is not ambiguous.
#guard lpRefusal sigH (fromExternal go "return s.P.f + s.Q.f + s.g") = none

/-! ### Promotion through a defined or alias type name

  An embedded field whose type is declared as another type name, `type A B`
  or `type A = B` with `B` a struct, has `B`'s fields in Go, promoted at the
  embedded field's depth. Lowering does not follow the name: it refuses the
  promotion. Skipping the field would be wrong. With `S { A; C }`, `A`
  over `struct { f int }` and `C` embedding `D` embedding `E struct { f int }`,
  go1.24.7 selects `s.A.f` (depth 1), where a search that skipped `A` would
  take `s.C.D.E.f` (depth 3). go-oracle accepts these declarations (an
  embedded identifier field, a definition and an alias are parses it
  checks); the refusal is lowering's, at every form that selects a field.
  Named through embedded fields declared as struct types written out, the
  deep field is accepted. -/

/-- The counterexample, with `A` a definition (`defn`) or an alias. -/
def tysChain (alias : Bool) : List STypeDecl :=
  (fromExternal go_typedecl "type B struct { f int }; type E struct { f int }; type D struct { E }; type C struct { D }; type S struct { A; C }" : List STypeDecl)
    ++ [if alias then .alias "A" (.named none "B") else .defn "A" (.named none "B")]

#guard (typeTable (tysChain false)).isOk
#guard (typeTable (tysChain true)).isOk
#guard (typeTable (fromExternal go_typedecl "type B struct { f int }; type A B" : List STypeDecl)).isOk
#guard (fromExternal go_typedecl "type A B" : STypeDecl) = .defn "A" (.named none "B")
#guard (fromExternal go_typedecl "type A = B" : STypeDecl) = .alias "A" (.named none "B")

/-- `lowerProgFn` of `func g(s *S) int` with this body, over `tysChain`. -/
def chainRefusal (alias : Bool) (body : List SStmt) : Option (String × String) :=
  let ds := tysChain alias
  let sig : SSig := fromExternal go_sig "func g(s *S) int"
  let sigP' : SSig := fromExternal go_sig "func p(x *int) int"
  match typeTable ds with
  | .error r => some (r.construct, r.detail)
  | .ok tt =>
    match sigTable tt [sig, sigP'] with
    | .error r => some (r.construct, r.detail)
    | .ok st =>
      match pkgOf tt [sig, sigP'] [] with
      | .error r => some (r.construct, r.detail)
      | .ok pk =>
        match Go.lowerProgFn (pk.withTypes ds) tt st sig body with
        | .error r => some (r.construct, r.detail)
        | .ok _ => none

def throughA (c : String) : Option (String × String) :=
  some (c, "the selector .f, looked for through the embedded field A, whose type is not declared as a struct type written out (promotion through a defined or alias type name is not followed)")

#guard chainRefusal false (fromExternal go "return s.f") = throughA "sel"
#guard chainRefusal true (fromExternal go "return s.f") = throughA "sel"
#guard chainRefusal false (fromExternal go "s.f = 1;\nreturn 0") = throughA "assign"
#guard chainRefusal true (fromExternal go "return p(&s.f)") = throughA "addrOf"
-- Named through the struct types written out, the deep field is accepted.
#guard chainRefusal false (fromExternal go "return s.C.D.E.f") = none
#guard chainRefusal true (fromExternal go "return s.C.f") = none

end GoTest.EmbedRefusals

/-! ## Nil slices are refused, by name

The fragment has no nil slice (`zeroVal` of a slice is `none`; there is no
`GoValue` for one), so every way a nil slice could arise in translated code
must be refused, by lowering, by the parser or by the evaluator, and never
given a stand-in value. The sources, and the guard that pins each:

* `nil` passed where a `[]byte` parameter is wanted: lowering, below;
* `x = nil` for a slice local: lowering, below;
* `var s []byte` with no value: lowering, below, and Tests/Lower.lean (the
  `varDecl` refusals), and the evaluator's `varDecl` (Tests/SemanticsStmt.lean);
* `return nil` from a function with a `[]byte` result: lowering, below;
* a named `[]byte` result the body names, or a bare `return`: lowering, below,
  and Tests/Lower.lean (named results of pointer or slice type);
* `s == nil` (and `!=`, and `nil == s`) for a slice `s`: lowering writes the
  comparison with the nil error and the evaluator refuses it
  (Tests/SemanticsStmt.lean, "Nil slices are refused by the evaluator");
* `[]byte(nil)`: the grammar, below;
* a variadic call with no trailing arguments: lowering, above ("A call of
  the variadic `see` with no trailing arguments");
* `new(T)` for a struct `T` with a slice field: lowering writes `newObj`
  and the evaluator refuses it (Tests/SemanticsStmt.lean); `T{}` and
  `var p T`: lowering, below. -/

namespace GoTest.NilSliceRefusals

open Go Go.Surface Tests.Lower

def nilWanted : String :=
  "nil or an error where a value of a type other than error is wanted (a nil pointer is lowered only as a returned result)"
def zeroNil : String := "a type whose zero value is nil (a pointer or a slice)"
def namedRes : String :=
  "a named result of pointer or slice type that the body names, or that a bare return returns (its zero value nil is not modelled)"
def sigNR : SSig := fromExternal go_sig "func nr(a []byte) (r []byte, n int)"
def lpNR (body : List SStmt) : Option (String × String) :=
  match Go.lowerProgFn Slices.pkF Slices.ttF Slices.stF sigNR body with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none
def sigS : SSig := fromExternal go_sig "func f(a int) int"
def lowS (body : List SStmt) : Except Refusal GoFunc :=
  Go.lowerFn [("S", .strct [("s", .slice .byte)])] [] sigS body

#guard Slices.lpRefusal Slices.sigMix (fromExternal go "inv(nil); return 0") = some ("exprStmt", nilWanted)
#guard Slices.lpRefusal Slices.sigMix (fromExternal go "c := a[1:]; c = nil; return 0") = some ("assign", nilWanted)
#guard Slices.lpRefusal Slices.sigMix (fromExternal go "var s []byte; return 0") = some ("varDecl", zeroNil)
#guard Slices.lpRefusal Slices.sigBts (fromExternal go "return nil") = some ("ret", nilWanted)
#guard lpNR (fromExternal go "n = 1; return r, n")
  = some ("ident", "r is not a parameter or a local (a package-level name, such as a named constant, is not lowered)")
#guard lpNR (fromExternal go "n = 1; return") = some ("results", namedRes)
#guard (match Slices.lp Slices.sigMix (fromExternal go "if a == nil { return 1 }; return 0") with
  | .ok f => f.body == [.ifReturn (.bin .eq (.var "a") .errNil) (.conv .int (.lit 1)), .ret (.conv .int (.lit 0))]
  | .error _ => false)
#guard (match Slices.lp Slices.sigMix (fromExternal go "if nil == a { return 1 }; return 0") with
  | .ok f => f.body == [.ifReturn (.bin .eq .errNil (.var "a")) (.conv .int (.lit 1)), .ret (.conv .int (.lit 0))]
  | .error _ => false)
#guard (match Slices.lp Slices.sigMix (fromExternal go "if a != nil { return 1 }; return 0") with
  | .ok f => f.body == [.ifReturn (.bin .ne (.var "a") .errNil) (.conv .int (.lit 1)), .ret (.conv .int (.lit 0))]
  | .error _ => false)
/-- error: Syntax error in input: some (expected '{') -/
#guard_msgs(error) in
#check (fromExternal go "c := []byte(nil); return 0" : List Go.Surface.SStmt)
/-- error: Syntax error in input: some (unexpected end of input; expected '{') -/
#guard_msgs(error) in
#check (fromExternal go "return []byte(nil)" : List Go.Surface.SStmt)
/-- error: Syntax error in input: some (expected '{') -/
#guard_msgs(error) in
#check (fromExternal go "inv([]byte(nil))" : List Go.Surface.SStmt)
#guard (match lowS (fromExternal go "p := new(S); return 0") with
  | .ok f => f.body == [.define "p" (.newObj (.strct [("s", .slice .byte)])), .ret (.conv .int (.lit 0))]
  | .error _ => false)
#guard (match lowS (fromExternal go "p := S{}; return 0") with
  | .error r => (r.construct, r.detail) == ("define", "T{} for a struct with a pointer or a slice in it (its zero value is nil)")
  | .ok _ => false)
#guard (match lowS (fromExternal go "var p S; return 0") with
  | .error r => (r.construct, r.detail) == ("varDecl", zeroNil)
  | .ok _ => false)

end GoTest.NilSliceRefusals

/-! ## `uint16` and `||`

  A `uint16` is read and widened to `uint64` (`uint64(x)`), as AES-GCM's
  `ghashMul` reads its reduction table, and nothing else. Lowering
  translates a `uint16` parameter, local and `uint64(x)`, and refuses a
  conversion to `uint16`; the evaluator refuses every operator on one
  (class 3) and every conversion of one other than to `uint64`
  (Tests/SemanticsExpr.lean holds the full list). `a || b` on two bools
  lowers to `.or`; a call in its right operand is refused (above, beside
  `&&`, and here). -/

namespace GoTest.U16OrRefusals

open Go Go.Surface

/-- The refusal of a translation, if it refuses. -/
def refusalOf : Except Refusal GoFunc → Option (String × String)
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

/-- Run the translated function `f` on `args` from an empty state: the value
    it returns, or `none` when it stops (or the translation refused). -/
def run (f : Except Refusal GoFunc) (args : List GoValue) : Option GoValue :=
  match f with
  | .error _ => none
  | .ok g =>
      match runProg [("f", g)] 4 "f" args { env := [], store := { arrays := fun _ => #[] } } with
      | .ok (v, _) => v
      | .error _ => none

def sig2 : SSig := fromExternal go_sig "func f(x uint16, y uint16) uint64"
def sig1 : SSig := fromExternal go_sig "func f(x uint16) uint64"
def sig1u32 : SSig := fromExternal go_sig "func f(x uint16) uint32"
def sigZ : SSig := fromExternal go_sig "func f(z uint64) uint64"

/-- `return uint64(x) << 48`, the read `ghashMul` makes. -/
def widenFn : Except Refusal GoFunc :=
  Go.lowerFn [] [] sig1 (fromExternal go "return uint64(x) << 48")

-- Accepted: a `uint16` parameter, widened and shifted.
#guard refusalOf widenFn = none
#guard run widenFn [.u16 0xe100] = some (.u64 0xe100000000000000)

-- `x + y` on two `uint16`s lowers as written (class 3) and the evaluator
-- refuses it: the run stops.
def addFn : Except Refusal GoFunc :=
  Go.lowerFn [] [] sig2 (fromExternal go "z := x + y; return uint64(z)")
#guard refusalOf addFn = none
#guard run addFn [.u16 1, .u16 2] = none
#guard (match addFn with
  | .ok g => g.body.head? == some (.define "z" (.bin .add (.var "x") (.var "y")))
  | .error _ => false)
-- So do a comparison and a shift.
#guard run (Go.lowerFn [] [] sig2 (fromExternal go "if x < y { return 1 }; return 0")) [.u16 1, .u16 2]
  = none
#guard run (Go.lowerFn [] [] sig1 (fromExternal go "return uint64(x << 1)")) [.u16 1] = none
-- Lowering accepts both: it is the evaluator that refuses them.
#guard refusalOf (Go.lowerFn [] [] sig2 (fromExternal go "if x < y { return 1 }; return 0")) = none
#guard refusalOf (Go.lowerFn [] [] sig1 (fromExternal go "return uint64(x << 1)")) = none

-- A `uint16` local: `var x uint16` is its zero value, widened.
def sig0 : SSig := fromExternal go_sig "func f() uint64"
def localFn : Except Refusal GoFunc :=
  Go.lowerFn [] [] sig0 (fromExternal go "var x uint16; return uint64(x)")
#guard (match localFn with
  | .ok g => g.body == [.varDecl "x" .uint16, .ret (.conv .uint64 (.var "x"))]
  | .error _ => false)
#guard run localFn [] = some (.u64 0)
-- `lower`, which reads `var x T` without a type table, declares it too.
#guard GoTest.ls (fromExternal go "var x uint16") = [.varDecl "x" .uint16]

-- `x == nil` for a `uint16` `x`: refused by lowering, as for every other
-- integer type (Go refuses it).
#guard refusalOf (Go.lowerFn [] [] (fromExternal go_sig "func f(x uint16) bool") (fromExternal go "return x == nil"))
  = some ("binop", "== between nil and a value of an integer type or bool (Go refuses it)")

-- `uint16(z)` of a `uint64`: refused by lowering, by `lowerFn` and by
-- `lower`, and by the evaluator.
#guard refusalOf (Go.lowerFn [] [] sigZ (fromExternal go "y := uint16(z); return uint64(y)"))
  = some ("call", "conversion to uint16 (a uint16 is only read and widened to uint64)")
#guard exprRefusedAs (fromExternal go "uint16(z)") "call"
#guard evalExpr { env := [("z", .u64 7)], store := { arrays := fun _ => #[] } }
    (.conv .uint16 (.var "z")) = none

-- `uint32(x)` of a `uint16`: lowers as written, refused by the evaluator.
def u32Fn : Except Refusal GoFunc :=
  Go.lowerFn [] [] sig1u32 (fromExternal go "return uint32(x)")
#guard refusalOf u32Fn = none
#guard run u32Fn [.u16 0x1c20] = none

-- `a || g()` is refused beside `&&` above: a call is lifted out of an
-- expression to run first, and Go calls it only when `a` is false. A
-- package variable in the right operand is read into a temporary first
-- just as a call's result is, so it is refused too.
#guard (match Tests.Lower.Points.Order.lpC Tests.Lower.Points.Order.sigMain
    (fromExternal go "if f().n == 1 || cnt.n == 2 { return 1 }; return 0") with
  | .error r => (r.construct, r.detail) == ("binop", "a call, new(T) or package variable in the right operand of || (Go evaluates it only when the left operand is false)")
  | .ok _ => false)
-- `new(T)` in the right operand, with the same text.
#guard (match Tests.Lower.Points.Order.lpC Tests.Lower.Points.Order.sigMain
    (fromExternal go "if f().n == 1 || new(C).n == 0 { return 1 }; return 0") with
  | .error r => (r.construct, r.detail) == ("binop", "a call, new(T) or package variable in the right operand of || (Go evaluates it only when the left operand is false)")
  | .ok _ => false)

end GoTest.U16OrRefusals

/-! ## `errors.New`, `make`, package tables and error variables

  What stays refused around the forms AES-GCM's core needs (Tests/Lower.lean,
  "A package table of uint16, an error variable, …", holds the forms
  accepted): a string literal with a backslash escape, `errors.New` of a
  value that is not a constant string, `make` with a length that is not a
  constant or of a map, and every use of a package table but an element
  read. -/

namespace GoTest.GcmRefusals

open Go Go.Surface Tests.Lower.Gcm

-- A string literal with a backslash escape, as in `panic`.
/-- error: Type mismatch when filling in blank 'e': Type mismatch when filling in blank 'args': string literal "a\n": a backslash escape is not accepted -/
#guard_msgs(error) in
#check (fromExternal go "x := errors.New(\"a\\n\")" : List Go.Surface.SStmt)
-- `errors.New(s)` of a name, in a body and as a package variable.
#guard lpRefusal sigChk (fromExternal go "return errors.New(s)")
  = some ("call", "errors.New with an argument that is not a constant string")
#guard (match pkgOf ttG sigsG (fromExternal go "e := errors.New(s)") with
  | .error r => (r.construct, r.detail)
      == ("varInit", "the package variable e: errors.New with an argument that is not a constant string")
  | .ok _ => false)
-- `make` with a length that is not a constant, and `make` of a map, which
-- has no rule.
#guard lpRefusal sigWide (fromExternal go "b := make([]byte, i);\nreturn 0")
  = some ("call", "make with a length that is not a constant")
/-- error: Syntax error in input: some (expected '[') -/
#guard_msgs(error) in
#check (fromExternal go "x := make(map[int]int)" : List Go.Surface.SStmt)
-- `make` with no length, or with a capacity, parses and is refused.
#guard lpRefusal sigWide (fromExternal go "b := make([]byte);\nreturn 0")
  = some ("call", "make other than make([]T, k)")
#guard lpRefusal sigWide (fromExternal go "b := make([]byte, 16, 32);\nreturn 0")
  = some ("call", "make other than make([]T, k)")
-- A package table written, sliced or read whole.
#guard lpRefusal sigWide (fromExternal go "tab[0] = 1;\nreturn 0")
  = some ("assign", "element of tab (want a pointer to an array or an array)")
#guard lpRefusal sigWide (fromExternal go "s := tab[:2];\nreturn 0")
  = some ("sliceExpr", "slice of tab (want a slice, an array or a pointer to an array)")
#guard lpRefusal sigWide (fromExternal go "x := tab;\nreturn 0")
  = some ("ident", "tab is not a parameter or a local (a package-level name, such as a named constant, is not lowered)")
-- An error variable written.
#guard lpRefusal sigWide (fromExternal go "errBad = nil;\nreturn 0")
  = some ("assign", "errBad is not a parameter or a local")
-- A string argument of any call but `errors.New` parses, as go/parser reads
-- it, and is refused: by `lowerProgFn` and by `lower`.
#guard lpRefusal sigWide (fromExternal go "x := g(\"x\");\nreturn 0")
  = some ("str", "a string constant other than the argument of errors.New")
#guard (match Go.lower (fromExternal go "x := g(\"x\")") with
  | .error r => (r.construct, r.detail)
      == ("str", "a string constant (only `errors.New` takes one, in `lowerFn`)")
  | .ok _ => false)
-- A call in a target's index is lifted only where the target is otherwise
-- translated: `op=` on a table element, and a call in a table's index,
-- stay refused; and a read of a location next to the lifted call stays
-- refused by the order check.
#guard lpRefusal sigWide (fromExternal go "tab[0] += 1;\nreturn 0")
  = some ("assign", "element of tab (want a pointer to an array or an array)")
#guard lpRefusal sigWide (fromExternal go "c := new(C);\ntab[f(c, 1)] = 1;\nreturn 0")
  = some ("call", "call of f in expression position (a call's result is not lowered; want it as a statement)")
#guard lpRefusal sigWide
    (fromExternal go "c := new(C);\nvar a [4]uint64;\na[f(c, 1)] = uint64(c.calls);\nreturn 0")
  = some ("func", "an operand read next to a call in the same statement, which a call could change (Go leaves the order of the two unspecified)")
#guard lpRefusal sigWide
    (fromExternal go "c := new(C);\nvar a [4]uint64;\na[f(c, 1)] += uint64(c.calls);\nreturn 0")
  = some ("func", "an operand read next to a call in the same statement, which a call could change (Go leaves the order of the two unspecified)")
-- A `[]uint16` package table with a constant out of range, empty, or keyed;
-- an array `[N]uint16` table is not one.
/-- `pkgOf` in `gcmmini` on the declarations `ds`, as construct and detail. -/
def declRefusal (ds : List SStmt) : Option (String × String) :=
  match pkgOf ttG sigsG ds with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none
#guard declRefusal (fromExternal go "t := []uint16{0x10000}")
  = some ("varInit", "the constant 65536 is out of range for its type")
#guard declRefusal (fromExternal go "t := []uint16{}") = some ("varInit", "the package slice t of length 0")
#guard declRefusal (fromExternal go "t := []uint16{0: 1}")
  = some ("varInit", "the package slice t (want its elements, none keyed)")
#guard declRefusal (fromExternal go "t := []uint16{-1}")
  = some ("varInit", "the package slice t with an element that is not a constant")
#guard declRefusal (fromExternal go "t := []E{}")
  = some ("varInit", "the package slice t of an element type that is not an integer type")
#guard declRefusal (fromExternal go "t := [2]uint16{1, 2}")
  = some ("varInit", "the package array t of an element type that is not an integer type")
#guard declRefusal (fromExternal go "t := []uint64{1, 2}") = none
-- A read-only listing is checked against the listed body, whichever
-- function is being lowered: `f` stores through its pointer, so listing it
-- refuses even `wide`, which calls nothing; listing `ro` and `wr` together
-- refuses on `wr`.
#guard lpInRefusal (pkG.withReadOnly [("gcmmini.f", fnOf (lp sigF fBody))]) sigWide wideBody
  = some ("readOnly", "gcmmini.f, listed as read-only, whose lowered body writes through a pointer, a slice element or a heap place, copies, appends, calls, or declares a heap local")
#guard lpInRefusal (pkG.withReadOnly [("gcmmini.ro", roFn), ("gcmmini.wr", wrFn)]) sigBad badBody
  = some ("readOnly", "gcmmini.wr, listed as read-only, whose lowered body writes through a pointer, a slice element or a heap place, copies, appends, calls, or declares a heap local")
-- A statement that calls a listed function and one that is not listed
-- keeps the order check: `f` writes `c.calls`.
#guard lpInRefusal pkR sigUpd (fromExternal go "c := new(C);\ny.lo ^= ro(b) + uint64(f(c, 1))")
  = some ("func", "an operand read next to a call in the same statement, which a call could change (Go leaves the order of the two unspecified)")
-- The analysis on each form it refuses, alone and under a loop or a
-- branch, and on the writes it allows: a local's place reached by name.
/-- A function of no parameters with body `b`. -/
def fnB (b : List GoStmt) : GoFunc := { params := [], body := b }
#guard !Analysis.readOnly (fnB [.store (.deref (.var "p")) (.lit 1)])
#guard !Analysis.readOnly (fnB [.store (.fld (.deref (.var "p")) "lo") (.lit 1)])
#guard !Analysis.readOnly (fnB [.store (.sliceIdx (.var "s") (.lit 0)) (.lit 1)])
#guard !Analysis.readOnly (fnB [.store2 (.var "x") (.sliceIdx (.var "s") (.lit 0)) (.lit 1) (.lit 2)])
#guard !Analysis.readOnly (fnB [.storeN [.var "x", .deref (.var "p")] [.lit 1, .lit 2]])
#guard !Analysis.readOnly (fnB [.assignIdx (.var "s") (.lit 0) (.lit 1)])
#guard !Analysis.readOnly (fnB [.copyTo none (.var "d") (.var "s")])
#guard !Analysis.readOnly (fnB [.appendTo (.var "s") (.var "s") [.lit 1]])
#guard !Analysis.readOnly (fnB [.appendSpread (.var "s") (.var "s") (.var "t")])
#guard !Analysis.readOnly (fnB [.call "g" []])
#guard !Analysis.readOnly (fnB [.callTo none "g" []])
#guard !Analysis.readOnly (fnB [.tuple [none, none] .add64 [.lit 1, .lit 2, .lit 0]])
#guard !Analysis.readOnly (fnB [.varDeclHeap "a" (.array 4 .uint64)])
#guard !Analysis.readOnly (fnB [.forCount "i" (.lit 4) [.call "g" []]])
#guard !Analysis.readOnly (fnB [.forRange "i" none (.var "s") [.assignIdx (.var "s") (.var "i") (.lit 0)]])
#guard !Analysis.readOnly (fnB [.forCond (.boolLit true) [.brk, .call "g" []]])
#guard !Analysis.readOnly (fnB [.ifElse (.boolLit true) [] [.store (.deref (.var "p")) (.lit 1)]])
#guard Analysis.readOnly (fnB [.varDecl "a" (.array 4 .uint64), .store (.idx (.var "a") (.lit 0)) (.lit 1),
  .storeN [.var "x", .fld (.var "t") "lo"] [.lit 1, .lit 2], .compound .add "x" (.lit 1),
  .forCount "i" (.lit 4) [.define "y" (.load (.deref (.var "p"))), .brkIf (.var "c")],
  .ifElse (.var "c") [.ifPanic (.var "c") "m"] [.ret (.var "x")]])

end GoTest.GcmRefusals
