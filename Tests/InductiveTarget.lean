import DSLean

/-! # Feasibility gate (Task 2)

`fromExternal` must be able to produce a value of a user-defined inductive type,
rather than only a `Prop` or a numeral as `DSLean/Examples.lean` does.

Finding: the `#guard` below passes on the *unmodified* vendored DSLean as well.
The constructors in the targets (`Toy.leaf`, `Toy.node`) pin the result type on
their own, so the ambient expected type is not needed to reach a user inductive.
The `-- GOFIPS` change in `DSLean/ExternalToLean/Main.lean` is still correct and
is kept -- it makes the ambient expected type reach `elabExternal`, which is what
`fromExternal'`'s `expectedType?` parameter exists for -- but it is not what makes
this gate pass. See `NOTES.md` for the cases where the change is observable. -/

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

/-! A polymorphic user inductive. The type parameter is fixed by the ambient
expected type. (This also passes pre-change, via Lean's outer unification of the
elaborator's result against the ascription.) -/

inductive Box (a : Type) where
  | empty
  | full (x : a)
  deriving Repr

external boxg where
  "empty" <==> Box.empty
  "full" x <==> Box.full x

#guard ((fromExternal boxg "empty" : Box Nat) matches Box.empty)
#guard ((fromExternal boxg "full 7" : Box Nat) matches Box.full 7)

/-! `fromExternal` must keep working with no ambient expected type at all. This
is why the `-- GOFIPS` change uses an explicit `TermElab` rather than `elab`'s
`<= ty` binder: that sugar expands to `Term.withExpectedType`, which throws
"expected type must be known" when there is none. -/

#check fromExternal toy "leaf 1"
