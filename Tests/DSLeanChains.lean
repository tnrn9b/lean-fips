import DSLean

/-! # Chains through a binder: DSLean's bounded-depth elaboration

`elabExternal` elaborates a chain of nodes of one syntax kind bottom-up in a
loop rather than by one level of recursion per link (`-- GOFIPS`, see
NOTES.md, "DSLean changes Phase 1 needed"). That is only sound where the
rule's target places the chained blank under no binder. Here it does: the
`let` rule below (upstream's own example, `DSLean/Examples.lean`) puts `rest`
in the body of a `let`, so `rest` must be elaborated with `name` in scope.

The checks pin upstream's behaviour on that shape. A first version of the
loop elaborated `rest` outside the `let`, and then

* the text below failed with `Unknown identifier 'x'`, and
* with an ambient Lean `x := 5`, it silently evaluated to 10.0 rather
  than 2.0, by reading the outer `x`.

The loop now follows a chain only through a rule whose target has no binder,
so this DSL takes upstream's recursive path.

The `external` declaration is at the top level, outside any namespace, for
the reason NOTES.md gives under "`external` must be declared at the TOP
LEVEL". -/

-- The `let`'s bound name is supplied by the parsed text, so the linter sees
-- it as unreferenced in the rule itself (as in `DSLean/Examples.lean`).
set_option linter.unusedVariables false in
external chainsLet where
  "float(1)" <==> (1 : Float)
  a "+" b <==> a + b
  ($name) "=" val ";" rest <==> let name := val; rest

namespace GoTest.Chains

/--
info: let x := 1;
let y := x + x;
y : Float
-/
#guard_msgs in
#check fromExternal chainsLet "x = float(1); y = x + x; y"

#guard (fromExternal chainsLet "x = float(1); y = x + x; y") == (2.0 : Float)

set_option linter.unusedVariables false in
/-- An ambient Lean `x` must not be what the Go-side `x` reads. -/
def ambient : Float := let x : Float := 5; fromExternal chainsLet "x = float(1); y = x + x; y"

#guard ambient == 2.0

end GoTest.Chains

-- A binder-free chain, which does take the loop: same value as upstream.
external chainsSum where
  "one" <==> (1 : Nat)
  a ";" b <==> (a + b : Nat)

#guard (fromExternal chainsSum "one ; one ; one ; one") == 4

/-! ## A spine blank under `.mdata` takes upstream's path (Phase 1, Task 6)

`ExprPattern.unify` does not descend into an `.mdata` node, so upstream never
elaborates a blank that sits under one (here `no_index a`): the blank stays a
metavariable, and the target is `?m.1 + 1` however long the chain. The
chain loop must not elaborate it either, so `chainable` refuses a rule whose
spine blank is under `.mdata` (`-- GOFIPS`, `DSLean/ExternalToLean/Main.lean`).
Before that condition, the four-element chain below gave a different term
from the two-element one, because the loop filled the blank upstream leaves
open. A rule whose blank under `.mdata` is NOT the spine
(`chainsMDataOther`) still takes the loop, and gives upstream's term, with
each non-spine blank left open. -/

external chainsMData where
  "one" <==> (1 : Nat)
  a ";" b <==> (no_index a + b : Nat)

/-- info: ?m.1 + 1 : Nat -/
#guard_msgs in
#check fromExternal chainsMData "one ; one"

/-- info: ?m.1 + 1 : Nat -/
#guard_msgs in
#check fromExternal chainsMData "one ; one ; one ; one"

external chainsMDataOther where
  "one" <==> (1 : Nat)
  a ";" b <==> (a + no_index b : Nat)

/-- info: 1 + ?m.2 + ?m.4 + ?m.6 : Nat -/
#guard_msgs in
#check fromExternal chainsMDataOther "one ; one ; one ; one"
