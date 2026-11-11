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
  refused program and never a wrongly-accepted one. `heapArrays`, near the
  end, serves lowering instead: it names the locals that may have to live
  on the heap, and a miss there stops evaluation rather than changing a
  result.
-/
import GoFips140Lean.Go.Syntax

namespace Go

mutual

/-- The variables a Go expression reads. Used to protect the
    bound-evaluated-once assumption; see `evalStmt`'s `forCount` case.

    NAMES ONLY. This does not and cannot express "reads the store", which is
    a separate axis — see `GoExpr.readsStore` below, and the note there on
    why the two together are what the loop guard needs. -/
def GoExpr.vars : GoExpr → List String
  | .lit _ => []
  | .var x => [x]
  | .bnot e | .neg e | .conv _ e | .len e => e.vars
  | .bin _ l r => l.vars ++ r.vars
  | .index s i => s.vars ++ i.vars
  | .min2 a b => a.vars ++ b.vars
  | .addr p | .load p => p.vars
  -- `new(T)` and a package variable's pointer read no local.
  | .newObj _ | .global _ => []
  | .strctLit fs => GoExpr.varsFields fs
  -- A slice expression reads its operand and both bounds; `cap` and a
  -- pointer conversion read their operand. `make`, `errors.New` and `nil`
  -- read no local.
  | .slice s lo hi => s.vars ++ lo.vars ++ hi.vars
  | .cap e | .convPtr _ e => e.vars
  | .makeSlice _ _ | .errNew _ | .errNil => []
  -- A slice literal reads its elements.
  | .sliceLit _ es => GoExpr.varsList es
  -- `true` and `false` read no local.
  | .boolLit _ => []
  -- The nil pointer reads no local; an error of a declared integer type
  -- reads its operand.
  | .nilPtr => []
  | .errOf _ e => e.vars

/-- The variables a place names or reads: its root and its index operands. -/
def GoPlace.vars : GoPlace → List String
  | .var x => [x]
  | .idx p i => p.vars ++ i.vars
  | .fld p _ => p.vars
  | .deref e => e.vars
  | .sliceIdx s i => s.vars ++ i.vars

/-- `GoExpr.vars` over a struct literal's fields. -/
def GoExpr.varsFields : List (String × GoExpr) → List String
  | [] => []
  | (_, e) :: fs => e.vars ++ GoExpr.varsFields fs

/-- `GoExpr.vars` over a list of expressions. -/
def GoExpr.varsList : List GoExpr → List String
  | [] => []
  | e :: es => e.vars ++ GoExpr.varsList es

end

/-- The local a place is rooted at, when it reaches no pointer: `x` for
    `x`, `x[i]` and `x.f`, and `none` for anything under a `*`. A write to a
    place with a root rebinds that local; a write under a `*` can reach any
    variable of any frame. -/
def GoPlace.root? : GoPlace → Option String
  | .var x => some x
  | .idx p _ => p.root?
  | .fld p _ => p.root?
  | .deref _ => none
  -- An element of a heap slice lives in a heap cell, like a place under `*`.
  | .sliceIdx _ _ => none

/-- Is the place a bare variable, `x`? A write to one rebinds `x` in the
    current frame and writes no other location. -/
def GoPlace.isVar : GoPlace → Bool
  | .var _ => true
  | _ => false

/-! ### Reading the store

  A second axis, independent of `GoExpr.vars`, and the loop guard needs both.

  `GoExpr.vars` answers "which NAMES does this read". It cannot answer "does
  this read the backing arrays", and the distinction is load-bearing: a
  statement list can move a bound WITHOUT rebinding any name the bound reads,
  by writing through a slice into the store that the bound reads from.

  Concretely, with array 0 holding `#[3,2,3,4]`:

      bound = int(uint32(x[0]))           -- evaluates to 3
      body  = x[0] = byte(0); acc += 1    -- an assignIdx

  `bound.vars` is `["x"]` and the body's `assignedList` is `["acc"]`, so a
  name-based guard sees no collision and accepts the loop. It then runs three
  iterations, while Go — re-testing `i < int(uint32(x[0]))` each time — runs
  exactly ONE. That is a silent disagreement with Go on an ACCEPTED program,
  which is the one outcome the fragment must never produce.

  ### Why `.index` is exactly the store-read marker

  `evalExpr` touches `State.store` in precisely one place: the `.index` case.
  `len` does NOT — it reads the slice HEADER out of the environment and
  returns `r.len`, never consulting `Store.arrays`. That is what makes the
  `assignIdx` exemption sound for a `len` bound and unsound in general: a
  write through a slice changes the array's CONTENTS, which `.index` sees and
  `len` does not.

  So "every store read sits under a `len`" is equivalent here to "there is no
  `.index` anywhere", and the two remedies offered collapse into
  one check. `.index` is used as the marker because it is the syntactic form
  of the thing that actually reads the store, so it stays correct if `len`'s
  own rule is ever revisited. -/

mutual

/-- Does this expression read the backing arrays? True exactly when it
    contains an `.index`, which is the only `GoExpr` form `evalExpr` consults
    `State.store` for; `len` reads only the slice header. See the note
    above. -/
def GoExpr.readsStore : GoExpr → Bool
  | .lit _ => false
  | .var _ => false
  | .bnot e | .neg e | .conv _ e | .len e => e.readsStore
  | .bin _ l r => l.readsStore || r.readsStore
  | .index _ _ => true
  | .min2 a b => a.readsStore || b.readsStore
  -- `&p` reads nothing at `p`; only its index and pointer operands are read.
  | .addr p => p.readsStore
  -- A load reads a location, which a write through a pointer can change
  -- without naming it. Counted as a store read, conservatively.
  | .load _ => true
  -- `new(T)` and a package variable's pointer read no location. Counted as
  -- store reads anyway, conservatively.
  | .newObj _ | .global _ => true
  | .strctLit fs => GoExpr.readsStoreFields fs
  -- Slicing a pointer to an array reads the array to learn its length, and a
  -- pointer conversion reads its pointee to check its type: both read a
  -- location. `make` allocates. All three are counted as store reads.
  | .slice _ _ _ | .convPtr _ _ | .makeSlice _ _ => true
  -- `cap`, like `len`, reads only the slice header.
  | .cap e => e.readsStore
  | .errNew _ | .errNil => false
  -- A slice literal allocates, like `make`: counted as a store read.
  | .sliceLit _ _ => true
  -- `true` and `false` read nothing.
  | .boolLit _ => false
  -- The nil pointer reads nothing; an error of a declared integer type
  -- reads what its operand reads.
  | .nilPtr => false
  | .errOf _ e => e.readsStore

/-- Does evaluating this place's operands read the store or a location? -/
def GoPlace.readsStore : GoPlace → Bool
  | .var _ => false
  | .idx p i => p.readsStore || i.readsStore
  | .fld p _ => p.readsStore
  | .deref e => e.readsStore
  -- Resolving `s[i]` reads the slice header and the index, not the element.
  | .sliceIdx s i => s.readsStore || i.readsStore

/-- `GoExpr.readsStore` over a struct literal's fields. -/
def GoExpr.readsStoreFields : List (String × GoExpr) → Bool
  | [] => false
  | (_, e) :: fs => e.readsStore || GoExpr.readsStoreFields fs

end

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
    refuse the one function this check exists to support.

    **This exemption is about NAMES only, and it is not the whole story.** An
    `assignIdx` still writes the store, so it can move a bound that READS the
    store. `GoStmt.writesStore` below tracks that separately, and the loop
    guard uses both. Do not read this omission as "an `assignIdx` cannot move
    a bound" — it cannot move a `len` bound, which is a strictly weaker
    claim.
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
  -- A write to a place rooted at a local rebinds that local. A write under a
  -- `*`, and a call, can reach any variable; `GoStmt.writesIndirect` below
  -- carries those.
  | .store p _ => p.root?.toList
  | .tuple lhs _ _ => lhs.filterMap (fun t => t.bind GoPlace.root?)
  | .call _ _ => []
  | .callTo lhs _ _ => (lhs.bind GoPlace.root?).toList
  | .brk => []
  -- A conditional `break` reads its condition and writes nothing.
  | .brkIf _ => []
  -- A range loop's variables are bound afresh each iteration; they are
  -- counted as assigned, conservatively, with everything its body assigns.
  | .forRange i x _ body => i :: x.toList ++ GoStmt.assignedList body
  -- Both targets of a tuple assignment, and the place a copy's count goes.
  | .store2 p1 p2 _ _ => p1.root?.toList ++ p2.root?.toList
  | .copyTo lhs _ _ => (lhs.bind GoPlace.root?).toList
  -- A declaration, like `var x T`, rebinds nothing outside its scope.
  | .varDeclHeap _ _ => []
  -- Either branch may run, and a condition loop's body: everything they
  -- assign. The condition reads and writes nothing.
  | .ifElse _ t e => GoStmt.assignedList t ++ GoStmt.assignedList e
  | .forCond _ body => GoStmt.assignedList body
  -- An `append` rebinds the root of the place its result goes to; an n-way
  -- assignment every target's root. An n-way definition, like `x := e`,
  -- rebinds nothing outside its scope.
  | .appendTo lhs _ _ | .appendSpread lhs _ _ => lhs.root?.toList
  | .storeN ps _ => ps.filterMap GoPlace.root?
  | .defineN _ _ => []

/-- `GoStmt.assigned` over a statement list. -/
def GoStmt.assignedList : List GoStmt → List String
  | [] => []
  | s :: rest => s.assigned ++ GoStmt.assignedList rest

end

/-! ### Which statements WRITE the store

  The companion to `GoExpr.readsStore`, and the other half of what the loop
  guard needs. `assignIdx` is the only `GoStmt` that writes a backing array,
  so this is just "is there an `assignIdx` anywhere", recursing into nested
  loop bodies.

  Note this says nothing about WHICH array is written. It does not have to:
  the fragment has no way to prove two `SliceRef`s have different `base`
  values at analysis time, so a write to any array is treated as a write to
  all of them. Conservative in the safe direction — the result is a refused
  program, never a wrongly-accepted one. -/

mutual

/-- Does this statement write a backing array? -/
def GoStmt.writesStore : GoStmt → Bool
  | .varDecl _ _ => false
  | .define _ _ => false
  | .assign _ _ => false
  | .assignIdx _ _ _ => true
  | .compound _ _ _ => false
  | .ifReturn _ _ => false
  | .ifPanic _ _ => false
  | .forCount _ _ body => GoStmt.writesStoreList body
  | .ret _ => false
  | .retVoid => false
  -- A write to a location, and a call, are counted as store writes,
  -- conservatively: a `load` in a bound could read what they write.
  | .store _ _ => true
  | .tuple _ _ _ => true
  | .call _ _ => true
  | .callTo _ _ _ => true
  | .brk | .brkIf _ => false
  | .forRange _ _ _ body => GoStmt.writesStoreList body
  -- A tuple assignment writes locations, a copy writes heap elements, and a
  -- heap declaration allocates a cell. All count as store writes.
  | .store2 _ _ _ _ => true
  | .copyTo _ _ _ => true
  | .varDeclHeap _ _ => true
  -- Whatever either branch, or a condition loop's body, writes.
  | .ifElse _ t e => GoStmt.writesStoreList t || GoStmt.writesStoreList e
  | .forCond _ body => GoStmt.writesStoreList body
  -- An `append` writes array elements in place or allocates a cell: a store
  -- write. An n-way assignment writes locations, a store write, unless
  -- every target is a bare variable (`s0, s1, s2, s3 = t0, t1, t2, t3`):
  -- then it rebinds those names in the current frame and writes no
  -- location, as `assign` does, and `GoStmt.assigned` counts the names. An
  -- n-way definition binds names only.
  | .appendTo _ _ _ | .appendSpread _ _ _ => true
  | .storeN ps _ => !ps.all GoPlace.isVar
  | .defineN _ _ => false

/-- `GoStmt.writesStore` over a statement list. -/
def GoStmt.writesStoreList : List GoStmt → Bool
  | [] => false
  | s :: rest => s.writesStore || GoStmt.writesStoreList rest

end

/-! ### Which statements can write a variable they do not name

  A write under a `*` lands in whatever variable, of whatever frame, the
  pointer names, and a call can make such writes. Neither shows up in
  `GoStmt.assigned`, which sees names only. The loop guard refuses a body
  that contains one. No embedded loop has such a body. -/

/-- Does this place go through a pointer? -/
def GoPlace.indirect : GoPlace → Bool
  | .var _ => false
  | .idx p _ => p.indirect
  | .fld p _ => p.indirect
  | .deref _ => true
  -- A heap slice element is reached through the slice, not by a name.
  -- Counted as indirect, conservatively.
  | .sliceIdx _ _ => true

mutual

/-- Can this statement write a variable without naming it? -/
def GoStmt.writesIndirect : GoStmt → Bool
  | .varDecl _ _ => false
  | .define _ _ => false
  | .assign _ _ => false
  | .assignIdx _ _ _ => false
  | .compound _ _ _ => false
  | .ifReturn _ _ => false
  | .ifPanic _ _ => false
  | .forCount _ _ body => GoStmt.writesIndirectList body
  | .ret _ => false
  | .retVoid => false
  | .store p _ => p.indirect
  | .tuple lhs _ _ => lhs.any (fun t => match t with | some p => p.indirect | none => false)
  | .call _ _ => true
  | .callTo _ _ _ => true
  | .brk | .brkIf _ => false
  | .forRange _ _ _ body => GoStmt.writesIndirectList body
  | .store2 p1 p2 _ _ => p1.indirect || p2.indirect
  -- A copy writes heap elements through its destination slice, and a heap
  -- declaration writes a fresh cell. Both are counted as indirect writes,
  -- conservatively.
  | .copyTo _ _ _ => true
  | .varDeclHeap _ _ => true
  -- Whatever either branch, or a condition loop's body, writes.
  | .ifElse _ t e => GoStmt.writesIndirectList t || GoStmt.writesIndirectList e
  | .forCond _ body => GoStmt.writesIndirectList body
  -- An `append` writes heap elements through its slice, or a fresh cell:
  -- indirect, conservatively, as `copy`. An n-way assignment writes through
  -- whichever of its targets go through a pointer or a slice.
  | .appendTo _ _ _ | .appendSpread _ _ _ => true
  | .storeN ps _ => ps.any GoPlace.indirect
  | .defineN _ _ => false

/-- `GoStmt.writesIndirect` over a statement list. -/
def GoStmt.writesIndirectList : List GoStmt → Bool
  | [] => false
  | s :: rest => s.writesIndirect || GoStmt.writesIndirectList rest

end

/-! ### Addressed names and declarations

  A pointer to a local names it by frame and name (Go/Semantics.lean,
  "Locations"). `addrShadowFree` checks statically, for the whole body, that
  a function that takes `&x` declares no second `x` the name could come to
  mean. The check is defensive: the other two pointer restrictions (no
  stored pointers, no pointer returned into the returning frame or above)
  already ensure that a pointer never outlives the call it is passed to, so
  no later declaration can meet a live pointer. -/

mutual

/-- The locals whose address an expression takes: the root of every `&p`. -/
def GoExpr.addrRoots : GoExpr → List String
  | .lit _ | .var _ => []
  | .bnot e | .neg e | .conv _ e | .len e => e.addrRoots
  | .bin _ l r => l.addrRoots ++ r.addrRoots
  | .index s i => s.addrRoots ++ i.addrRoots
  | .min2 a b => a.addrRoots ++ b.addrRoots
  | .addr p => p.root?.toList ++ p.addrRoots
  | .load p => p.addrRoots
  | .newObj _ | .global _ => []
  | .strctLit fs => GoExpr.addrRootsFields fs
  | .slice s lo hi => s.addrRoots ++ lo.addrRoots ++ hi.addrRoots
  | .cap e | .convPtr _ e => e.addrRoots
  | .makeSlice _ _ | .errNew _ | .errNil | .boolLit _ | .nilPtr => []
  | .errOf _ e => e.addrRoots
  | .sliceLit _ es => GoExpr.addrRootsList es

/-- `GoExpr.addrRoots` over a place's operands. -/
def GoPlace.addrRoots : GoPlace → List String
  | .var _ => []
  | .idx p i => p.addrRoots ++ i.addrRoots
  | .fld p _ => p.addrRoots
  | .deref e => e.addrRoots
  | .sliceIdx s i => s.addrRoots ++ i.addrRoots

/-- `GoExpr.addrRoots` over a struct literal's fields. -/
def GoExpr.addrRootsFields : List (String × GoExpr) → List String
  | [] => []
  | (_, e) :: fs => e.addrRoots ++ GoExpr.addrRootsFields fs

/-- `GoExpr.addrRoots` over a list of expressions. -/
def GoExpr.addrRootsList : List GoExpr → List String
  | [] => []
  | e :: es => e.addrRoots ++ GoExpr.addrRootsList es

end

/-- `GoPlace.addrRoots` over tuple targets. -/
def GoPlace.addrRootsTargets : List (Option GoPlace) → List String
  | [] => []
  | none :: ts => GoPlace.addrRootsTargets ts
  | some p :: ts => p.addrRoots ++ GoPlace.addrRootsTargets ts

mutual

/-- The locals whose address a statement takes, recursing into loop bodies. -/
def GoStmt.addrRoots : GoStmt → List String
  | .varDecl _ _ | .retVoid => []
  | .define _ e | .assign _ e | .compound _ _ e | .ret e => e.addrRoots
  | .assignIdx s i e => s.addrRoots ++ i.addrRoots ++ e.addrRoots
  | .ifReturn c e => c.addrRoots ++ e.addrRoots
  | .ifPanic c _ => c.addrRoots
  | .forCount _ b body => b.addrRoots ++ GoStmt.addrRootsList body
  | .store p e => p.addrRoots ++ e.addrRoots
  | .tuple lhs _ args => GoPlace.addrRootsTargets lhs ++ GoExpr.addrRootsList args
  | .call _ args => GoExpr.addrRootsList args
  | .callTo lhs _ args =>
      GoPlace.addrRootsTargets [lhs] ++ GoExpr.addrRootsList args
  | .brk | .varDeclHeap _ _ => []
  | .brkIf c => c.addrRoots
  | .forRange _ _ e body => e.addrRoots ++ GoStmt.addrRootsList body
  | .store2 p1 p2 e1 e2 =>
      p1.addrRoots ++ p2.addrRoots ++ e1.addrRoots ++ e2.addrRoots
  | .copyTo lhs d s => GoPlace.addrRootsTargets [lhs] ++ d.addrRoots ++ s.addrRoots
  | .ifElse c t e => c.addrRoots ++ GoStmt.addrRootsList t ++ GoStmt.addrRootsList e
  | .forCond c body => c.addrRoots ++ GoStmt.addrRootsList body
  | .appendTo lhs s xs =>
      GoPlace.addrRootsTargets [some lhs] ++ s.addrRoots ++ GoExpr.addrRootsList xs
  | .appendSpread lhs s src =>
      GoPlace.addrRootsTargets [some lhs] ++ s.addrRoots ++ src.addrRoots
  | .storeN ps es => GoPlace.addrRootsTargets (ps.map some) ++ GoExpr.addrRootsList es
  | .defineN _ es => GoExpr.addrRootsList es

/-- `GoStmt.addrRoots` over a statement list. -/
def GoStmt.addrRootsList : List GoStmt → List String
  | [] => []
  | s :: rest => s.addrRoots ++ GoStmt.addrRootsList rest

end

mutual

/-- The names a statement declares: `var x T`, `x := e`, and a loop's
    counter, recursing into loop bodies. `callTo` with a plain local on the
    left declares it when it is not yet bound, so it is counted as a
    declaration, conservatively. -/
def GoStmt.declared : GoStmt → List String
  | .varDecl x _ | .define x _ => [x]
  | .callTo (some (.var x)) _ _ => [x]
  | .callTo _ _ _ => []
  | .forCount i _ body => i :: GoStmt.declaredList body
  -- A range loop declares its variables; a heap declaration its name; a copy
  -- whose count goes to a plain local may declare it, as `callTo` may.
  | .forRange i x _ body => i :: x.toList ++ GoStmt.declaredList body
  | .varDeclHeap x _ => [x]
  | .copyTo (some (.var x)) _ _ => [x]
  | .copyTo _ _ _ => []
  -- What either branch, or a condition loop's body, declares; counted
  -- though each is scoped to its block, as a loop body's are.
  | .ifElse _ t e => GoStmt.declaredList t ++ GoStmt.declaredList e
  | .forCond _ body => GoStmt.declaredList body
  -- An `append` whose result goes to a plain local may declare it, as
  -- `callTo` may; an n-way definition declares each of its names.
  | .appendTo (.var x) _ _ | .appendSpread (.var x) _ _ => [x]
  | .appendTo _ _ _ | .appendSpread _ _ _ => []
  | .defineN xs _ => xs
  | .assign _ _ | .assignIdx _ _ _ | .compound _ _ _ | .ifReturn _ _
  | .ifPanic _ _ | .ret _ | .retVoid | .store _ _ | .tuple _ _ _ | .call _ _
  | .brk | .brkIf _ | .store2 _ _ _ _ | .storeN _ _ => []

/-- `GoStmt.declared` over a statement list. -/
def GoStmt.declaredList : List GoStmt → List String
  | [] => []
  | s :: rest => s.declared ++ GoStmt.declaredList rest

end

/-- Every name whose address the body takes is declared at most once,
    parameters included, so the name means one variable throughout. For
    pointers it is a defensive check, redundant given the other two pointer
    restrictions (see the section comment above); it is not what makes
    pointers sound. It is no longer only defensive, though: lowering's move
    of a sliced `:=` array to the heap (`splitDef` in Go/Lower.lean) relies
    on it, so it must not be relaxed without changing that rewrite. A
    declaration inside a loop body counts once: each iteration's binding is
    discarded before the next, and a pointer cannot outlive the call it is
    passed to. -/
def addrShadowFree (params : List String) (body : List GoStmt) : Bool :=
  let decls := params ++ GoStmt.declaredList body
  (GoStmt.addrRootsList body).all (fun x => decls.count x ≤ 1)

/-! ### Locals that must live on the heap

  A slice can only be made from a heap cell (`Go/Semantics.lean`, "Heap
  slices"), so a local array that is sliced must be declared on the heap
  (`varDeclHeap`), as Go's escape analysis would put it there. So must one
  whose address a call receives, since the callee may slice it
  (`Element.bytes` slices the `out` it is given by `Bytes`), and one whose
  address is stored. `heapArrays` names the candidates in a lowered body
  written with every local in its frame: the root of every `&p` the body
  takes, whether a slice expression slices it, a call receives it (as the
  receiver of a method on a pointer, too), a value written to a variable, a
  location or a slice literal holds it, or a condition or a place's operand
  reads it. It does not know types, so the names it gives are structs as
  well as arrays. Lowering promotes the names it declared as arrays, and in
  a package that asks for it the struct locals too, and there it refuses a
  candidate it cannot promote (`Go.Lower.promoteLocals`).

  Missing a local here is never unsound: slicing through a frame pointer
  stops evaluation (`sliceVal`), and so does putting one in a slice literal
  or any other heap cell (`reqNoPtr`). Naming one too many only moves a
  local to the heap, which changes no value the program computes. -/

mutual

/-- The locals a slice expression in `e` slices through their address: the
    root of `p` in every `slice (addr p) lo hi`. -/
def GoExpr.slicedRoots : GoExpr → List String
  | .lit _ | .var _ | .newObj _ | .global _ | .makeSlice _ _ | .errNew _ | .errNil
  | .boolLit _ | .nilPtr => []
  | .bnot e | .neg e | .conv _ e | .len e | .cap e | .convPtr _ e | .errOf _ e => e.slicedRoots
  | .bin _ l r | .index l r | .min2 l r => l.slicedRoots ++ r.slicedRoots
  | .addr p | .load p => p.slicedRoots
  | .strctLit fs => GoExpr.slicedRootsFields fs
  | .sliceLit _ es => GoExpr.slicedRootsList es
  | .slice s lo hi =>
      (match s with
        | .addr p => p.root?.toList
        | _ => []) ++ s.slicedRoots ++ lo.slicedRoots ++ hi.slicedRoots

/-- `GoExpr.slicedRoots` over a place's operands. -/
def GoPlace.slicedRoots : GoPlace → List String
  | .var _ => []
  | .idx p i => p.slicedRoots ++ i.slicedRoots
  | .fld p _ => p.slicedRoots
  | .deref e => e.slicedRoots
  | .sliceIdx s i => s.slicedRoots ++ i.slicedRoots

/-- `GoExpr.slicedRoots` over a struct literal's fields. -/
def GoExpr.slicedRootsFields : List (String × GoExpr) → List String
  | [] => []
  | (_, e) :: fs => e.slicedRoots ++ GoExpr.slicedRootsFields fs

/-- `GoExpr.slicedRoots` over a list of expressions. -/
def GoExpr.slicedRootsList : List GoExpr → List String
  | [] => []
  | e :: es => e.slicedRoots ++ GoExpr.slicedRootsList es

end

/-- `GoPlace.slicedRoots` over assignment targets. -/
def GoPlace.slicedRootsTargets : List (Option GoPlace) → List String
  | [] => []
  | none :: ts => GoPlace.slicedRootsTargets ts
  | some p :: ts => p.slicedRoots ++ GoPlace.slicedRootsTargets ts

mutual

/-- The candidates for the heap in one statement, recursing into loop
    bodies: the locals its expressions slice through their address, and the
    root of every address it takes anywhere else (`addrRoots`): in a call
    argument, a written value, a condition, a place's operands or a slice
    literal. See the note above. -/
def GoStmt.heapArrays : GoStmt → List String
  | .varDecl _ _ | .varDeclHeap _ _ | .retVoid | .brk => []
  | .define _ e | .assign _ e => e.slicedRoots ++ e.addrRoots
  | .compound _ _ e | .ret e => e.slicedRoots ++ e.addrRoots
  | .assignIdx s i e =>
      s.slicedRoots ++ i.slicedRoots ++ e.slicedRoots ++ e.addrRoots
        ++ s.addrRoots ++ i.addrRoots
  | .ifReturn c e => c.slicedRoots ++ e.slicedRoots ++ c.addrRoots ++ e.addrRoots
  | .ifPanic c _ | .brkIf c => c.slicedRoots ++ c.addrRoots
  | .forCount _ b body => b.slicedRoots ++ b.addrRoots ++ GoStmt.heapArraysList body
  | .forRange _ _ e body => e.slicedRoots ++ e.addrRoots ++ GoStmt.heapArraysList body
  | .store p e => p.slicedRoots ++ e.slicedRoots ++ e.addrRoots ++ p.addrRoots
  | .store2 p1 p2 e1 e2 =>
      p1.slicedRoots ++ p2.slicedRoots ++ e1.slicedRoots ++ e1.addrRoots
        ++ e2.slicedRoots ++ e2.addrRoots ++ p1.addrRoots ++ p2.addrRoots
  | .tuple lhs _ args =>
      GoPlace.slicedRootsTargets lhs ++ GoExpr.slicedRootsList args
        ++ GoPlace.addrRootsTargets lhs ++ GoExpr.addrRootsList args
  | .call _ args => GoExpr.slicedRootsList args ++ GoExpr.addrRootsList args
  | .callTo lhs _ args =>
      GoPlace.slicedRootsTargets [lhs] ++ GoExpr.slicedRootsList args
        ++ GoExpr.addrRootsList args ++ GoPlace.addrRootsTargets [lhs]
  | .copyTo lhs d s =>
      GoPlace.slicedRootsTargets [lhs] ++ d.slicedRoots ++ s.slicedRoots
        ++ GoPlace.addrRootsTargets [lhs] ++ d.addrRoots ++ s.addrRoots
  | .ifElse c t e =>
      c.slicedRoots ++ c.addrRoots ++ GoStmt.heapArraysList t ++ GoStmt.heapArraysList e
  | .forCond c body => c.slicedRoots ++ c.addrRoots ++ GoStmt.heapArraysList body
  | .appendTo lhs s xs =>
      GoPlace.slicedRootsTargets [some lhs] ++ s.slicedRoots ++ GoExpr.slicedRootsList xs
        ++ GoPlace.addrRootsTargets [some lhs] ++ s.addrRoots ++ GoExpr.addrRootsList xs
  | .appendSpread lhs s src =>
      GoPlace.slicedRootsTargets [some lhs] ++ s.slicedRoots ++ src.slicedRoots
        ++ GoPlace.addrRootsTargets [some lhs] ++ s.addrRoots ++ src.addrRoots
  | .storeN ps es =>
      GoPlace.slicedRootsTargets (ps.map some) ++ GoExpr.slicedRootsList es
        ++ GoPlace.addrRootsTargets (ps.map some) ++ GoExpr.addrRootsList es
  | .defineN _ es => GoExpr.slicedRootsList es ++ GoExpr.addrRootsList es

/-- `GoStmt.heapArrays` over a statement list. -/
def GoStmt.heapArraysList : List GoStmt → List String
  | [] => []
  | s :: rest => s.heapArrays ++ GoStmt.heapArraysList rest

end

/-- The locals of a lowered body, written with every local in its frame,
    that may have to live on the heap: every local whose address the body
    takes. The arrays among them are declared there, and the structs in a
    package that asks for it. See the note above. -/
def heapArrays (body : List GoStmt) : List String :=
  GoStmt.heapArraysList body

/-- Is the loop bound a constant: a literal, or a literal converted to a
    type (`int(4)`, as lowering writes a constant bound)? It reads no
    variable and no location, so no statement can change it. -/
def GoExpr.isLitBound : GoExpr → Bool
  | .lit _ => true
  | .conv _ (.lit _) => true
  | _ => false

/-! ## The loop-bound safety check

  The single predicate `Go/Semantics.lean`'s `forCount` case applies. It is
  here rather than there because it is a question about syntax, and keeping it
  next to the two axes it combines means a reader checks one definition
  rather than reconstructing the conjunction from the evaluator. -/

/-- May `for i := 0; i < bound; i++ { body }` be modelled by evaluating
    `bound` ONCE and running `body` that many times?

    True only when the body cannot move the bound, by either route:

    1. **By name** — the body rebinds (via `assign` or `compound`) a variable
       the bound reads, or rebinds the counter `i` itself. An assignment to
       `i` means the loop is not the counted loop being modelled.
    2. **Through the store** — the bound reads a backing array (contains an
       `.index`) and the body writes one (contains an `assignIdx`).

    Route 2 is the gap a names-only check misses; `GoExpr.readsStore` carries
    the counter-example. Note the asymmetry that makes this usable: a `len`
    bound does not read the store, so `ConstantTimeCopy` — whose body writes
    `x[i]` while its loop is bounded by `len(x)` — still passes. No embedded
    function has a store-reading bound, so route 2 costs nothing in practice
    and is deliberately strict.

    A third condition closes the routes the first two cannot see: a write
    through a pointer or a call (`GoStmt.writesIndirectList`) can change a
    variable without naming it. Such a body is allowed when the body never
    takes the address of the counter (`GoStmt.addrRootsList`), and the bound
    is either a constant (`GoExpr.isLitBound`), or reads no location
    (`!bound.readsStore`) and only names whose address the body never takes.
    The first is the case of the edwards25519 field code, whose loops square
    a value a constant number of times; the second is `InvertEndianness`'s
    `len(v)/2`, whose body writes elements of `v` through the slice.

    **Why the second is sound.** A bound that reads no location is a
    function of the values bound to its names in the current frame
    (`evalExpr` reads `State.store` only under `.index`, the heap and the
    caller frames only under `load` and the slicing and conversion forms, all
    store reads, and `len` and `cap` read a slice's header, which is the
    value bound to the name). A write can change such a binding only by
    naming it, which route 1 refuses, or through a frame pointer to it. A
    frame pointer to a local of frame `k` is made only by evaluating an
    `addr` of a place rooted at that local IN frame `k` (`resolvePlace`),
    and never outlives the statement that made it: a variable, a location
    and a heap cell never hold one (`reqNoPtr`), a returned pointer must
    point below the returning frame (`reqRet`), and the fresh local a
    `callTo` binds may hold one only into a frame below its own. So while
    the loop runs, a pointer to one of the bound's names exists only while
    a statement of the body that evaluates an `addr` rooted at that name is
    running, and every such `addr` is in `GoStmt.addrRootsList body`. A
    write through a heap pointer or into a heap slice changes a heap cell,
    never a binding. The same argument for the counter is the existing
    `addrRootsList` condition.

    So a body that re-slices or reassigns `v` is refused by route 1, and a
    body that passes `&v` to a call by this condition; a callee can reach
    `v`'s header no other way.

    All three are over-approximations: a `false` here is a refused program,
    never a silently wrong answer. -/
def loopBoundSafe (i : String) (bound : GoExpr) (body : List GoStmt) : Bool :=
  !(GoStmt.assignedList body).any (fun y => bound.vars.contains y || y == i)
  && !(bound.readsStore && GoStmt.writesStoreList body)
  && (!GoStmt.writesIndirectList body
      || ((bound.isLitBound
            || (!bound.readsStore
                && !(GoStmt.addrRootsList body).any (fun y => bound.vars.contains y)))
          && !(GoStmt.addrRootsList body).contains i))

/-! ## Read-only bodies

  A function whose body writes nothing its caller can see: lowering lets an
  operand read next to a call of such a function in the same statement
  (`Pkg.readOnly` in Go/Lower.lean), since Go leaves the order of the read
  and the call unspecified and, when the callee writes nothing, the two
  orders agree. They agree on the values and state of runs that complete;
  when both the read and the call can stop the run, the stop reported is
  the call's.

  A body is read-only when it holds no write through a pointer, a heap
  slice's element or any place reached through one (`GoPlace.indirect`), in
  `store`, `store2` or `storeN`; no `assignIdx` (a write into a backing
  array); no `copyTo`, `appendTo` or `appendSpread` (each may write a backing
  array in place); no `call`, `callTo` or `tuple`; and no `varDeclHeap`. It
  may define, declare and assign its own locals, write a place of one
  reached by name only, and hold guards, returns, panics, `break` and loops
  and branches whose statements are read-only in turn. A write to a place
  rooted at a name lands in the callee's own frame, which its caller cannot
  see. Conservative: a `false` is a refused package, never a wrong value. -/

mutual

/-- Is the statement read-only (see above)? -/
def GoStmt.readOnly : GoStmt → Bool
  | .varDecl _ _ | .define _ _ | .assign _ _ | .compound _ _ _ => true
  | .ifReturn _ _ | .ifPanic _ _ | .ret _ | .retVoid | .brk | .brkIf _ => true
  | .defineN _ _ => true
  | .store p _ => !p.indirect
  | .store2 p1 p2 _ _ => !p1.indirect && !p2.indirect
  | .storeN ps _ => ps.all (fun p => !p.indirect)
  | .assignIdx _ _ _ => false
  | .copyTo _ _ _ | .appendTo _ _ _ | .appendSpread _ _ _ => false
  | .call _ _ | .callTo _ _ _ | .tuple _ _ _ => false
  | .varDeclHeap _ _ => false
  | .forCount _ _ body | .forRange _ _ _ body | .forCond _ body => GoStmt.readOnlyList body
  | .ifElse _ t e => GoStmt.readOnlyList t && GoStmt.readOnlyList e

/-- `GoStmt.readOnly` over a statement list. -/
def GoStmt.readOnlyList : List GoStmt → Bool
  | [] => true
  | s :: rest => s.readOnly && GoStmt.readOnlyList rest

end

end Go
