import DSLean

/-! # Feasibility gate (Task 2)

`fromExternal` must be able to produce a value of a user-defined inductive type,
rather than only a `Prop` or a numeral as `DSLean/Examples.lean` does.

Finding: it can, on the vendored DSLean with **no local modification at all**.
The constructors in the targets (`Toy.leaf`, `Toy.node`) pin the result type on
their own, so the ambient expected type is never needed to reach a user
inductive. The plan expected these guards to fail until `fromExternal` was
patched to propagate the expected type; they do not. DSLean stays byte-identical
with upstream, and this file is the evidence that it is sufficient.

The guards below are the gate. They are load-bearing: mutating an expected value
(`Toy.leaf 2` to `Toy.leaf 9`) makes the first one fail.

`NOTES.md` records the expected-type patch that was investigated and reverted,
in case a later task turns out to need it. -/

inductive Toy where
  | leaf (n : Nat)
  | node (l r : Toy)
  deriving DecidableEq, Repr

external toy where
  "leaf" n <==> Toy.leaf n
  "(" a "+" b ")" <==> Toy.node a b

#guard (fromExternal toy "(leaf 1 + leaf 2)") = Toy.node (Toy.leaf 1) (Toy.leaf 2)

/-! Nesting, to confirm the recursive case really builds the inductive and is not
collapsing to a single constructor application. -/

#guard (fromExternal toy "((leaf 1 + leaf 2) + leaf 3)")
  = Toy.node (Toy.node (Toy.leaf 1) (Toy.leaf 2)) (Toy.leaf 3)

/-! A polymorphic user inductive. The type parameter is fixed by the ascription,
via Lean's outer unification of the elaborator's result against it -- not by
anything inside DSLean. -/

inductive Box (a : Type) where
  | empty
  | full (x : a)
  deriving Repr

external boxg where
  "empty" <==> Box.empty
  "full" x <==> Box.full x

#guard ((fromExternal boxg "empty" : Box Nat) matches Box.empty)
#guard ((fromExternal boxg "full 7" : Box Nat) matches Box.full 7)

/-! `fromExternal` must also work in a position that supplies the type from the
outside rather than from an ascription, and with a single-constructor input. -/

example : Toy := fromExternal toy "leaf 1"
