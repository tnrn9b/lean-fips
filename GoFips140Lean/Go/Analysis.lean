/-
  Go/Analysis.lean — static analysis over the Go fragment's syntax.

  Everything here inspects a `GoExpr` or `GoStmt` WITHOUT evaluating it: no
  `State`, no `Store`, no `GoValue`. It is deliberately separate from
  Go/Semantics.lean, which gives these trees their meaning, because the two
  answer different questions and only the semantics needs a state.

  These functions exist to protect the counted loop's
  bound-evaluated-once assumption, which `Go/Semantics.lean`'s `forCount`
  case states and enforces. They are CONSERVATIVE by design: each over-
  approximates what a statement could do, so a wrong answer here is a
  refused program and never a wrongly-accepted one.
-/
import GoFips140Lean.Go.Syntax

namespace Go

/-- The variables a Go expression reads. Used to protect the
    bound-evaluated-once assumption; see `evalStmt`'s `forCount` case. -/
def GoExpr.vars : GoExpr → List String
  | .lit _ => []
  | .var x => [x]
  | .bnot e | .neg e | .conv _ e | .len e => e.vars
  | .bin _ l r => l.vars ++ r.vars
  | .index s i => s.vars ++ i.vars
  | .min2 a b => a.vars ++ b.vars

/-! ### Which variables a statement list can REBIND

  `GoStmt.assigned` collects the targets of `assign` and `compound` — the two
  statements that change what an already-bound name means — recursing into
  nested loop bodies.

  It deliberately does NOT collect:

  * `define` targets. `x := e` inside a loop body introduces a
    block-scoped variable that shadows, which is Go's own behaviour, and the
    scope restoration at the end of each iteration discards it. It cannot
    change the outer binding.
  * `assignIdx` targets. `x[i] = v` writes through a slice into the backing
    array. It changes the slice's CONTENTS and not its header, so `len(x)` is
    unaffected — which matters, because `ConstantTimeCopy`'s body does
    exactly this to the slice its own loop is bounded by. Collecting it would
    refuse the one function this task exists to support.
  * a nested loop's own counter name. That counter is a fresh binding inside
    the nested loop, so it cannot mutate an outer variable of the same name.
    An `assign` to that name from inside the nested body IS collected,
    conservatively, because this analysis does not track shadowing; the
    result is a refusal rather than a wrong answer. -/

mutual

/-- The variables this statement can rebind. See the note above. -/
def GoStmt.assigned : GoStmt → List String
  | .varDecl _ _ => []
  | .define _ _ => []
  | .assign x _ => [x]
  | .assignIdx _ _ _ => []
  | .compound _ x _ => [x]
  | .ifReturn _ _ => []
  | .ifPanic _ _ => []
  | .forCount _ _ body => GoStmt.assignedList body
  | .ret _ => []
  | .retVoid => []

/-- `GoStmt.assigned` over a statement list. -/
def GoStmt.assignedList : List GoStmt → List String
  | [] => []
  | s :: rest => s.assigned ++ GoStmt.assignedList rest

end

end Go
