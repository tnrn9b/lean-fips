import GoFips140Lean.Gate.P256Points
import GoFips140Lean.Gate.ElemAny

/-! # The P-256 point functions from any state: canonical runs

The point stubs (GoFips140Lean/Compose/RelocAlloc.lean, to come) answer a
point call from any state by moving a canonical run into place. This file
holds the canonical runs of P-256, over a free store and free globals.

## The forms the point code uses

`pointShapes` writes each statement of a lowered body as its shape: the
constructor, with every expression and place written as its constructor tree
(variables `var`, constants `lit`, `new(T)` as `new`, a package variable as
`global x`). The guards below list the shapes of the fifteen point functions
and of every function they reach that has no field stub, and check that no
package variable other than the curve's `_pNNNB` is read.

## The canonical state over free globals

The canonical state of `P256Point.Add` holds the three points in cells 0, 1,
2 and `_p256B`'s value in cell 3, an empty environment, no frames, any store
`s`, and the globals `gB g`: `_p256B` bound to cell 3 in front of any list
`g` of other bindings (which may bind `_p256B` again; the first binding is
the one `global` finds). `add_canon_lit` checks the run, with the field
operations abstract as in GoFips140Lean/Gate/P256Points.lean, by one
`kernel_rfl` over the limbs, the fuel, the store and `g`; `add_canon` is the
run with the field stubs `p256ElemStubs`: it returns the receiver's pointer
and leaves Algorithm 4 in cell 0, the other three cells as they were, the
cells the run made after them, and the environment, frames, store and
globals as they were.
-/

set_option autoImplicit false

namespace Go.Gate.P256PointAny

open Go Go.Compose Go.Arith Go.Spec Go.Gate.P256Points Go.Gate.P256Any
open Go.Gate.ElemAny (canon)

/-! ## The forms the point code uses -/

mutual
/-- An expression's constructor tree. -/
partial def shapeE : GoExpr → String
  | .lit _ => "lit"
  | .var _ => "var"
  | .bnot e => s!"bnot({shapeE e})"
  | .neg e => s!"neg({shapeE e})"
  | .bin _ l r => s!"bin({shapeE l},{shapeE r})"
  | .conv _ e => s!"conv({shapeE e})"
  | .index s i => s!"index({shapeE s},{shapeE i})"
  | .len s => s!"len({shapeE s})"
  | .min2 a b => s!"min2({shapeE a},{shapeE b})"
  | .addr p => s!"addr({shapeP p})"
  | .load p => s!"load({shapeP p})"
  | .newObj _ => "new"
  | .strctLit fs => s!"strctLit({",".intercalate (fs.map fun f => shapeE f.2)})"
  | .global x => s!"global {x}"
  | .slice s lo hi => s!"slice({shapeE s},{shapeE lo},{shapeE hi})"
  | .cap s => s!"cap({shapeE s})"
  | .makeSlice _ _ => "makeSlice"
  | .errNew _ => "errNew"
  | .errNil => "errNil"
  | .convPtr _ e => s!"convPtr({shapeE e})"
  | .sliceLit _ es => s!"sliceLit({",".intercalate (es.map shapeE)})"
  | .boolLit _ => "boolLit"
/-- A place's constructor tree. -/
partial def shapeP : GoPlace → String
  | .var _ => "var"
  | .idx p i => s!"idx({shapeP p},{shapeE i})"
  | .fld p _ => s!"fld({shapeP p})"
  | .deref e => s!"deref({shapeE e})"
  | .sliceIdx s i => s!"sliceIdx({shapeE s},{shapeE i})"
end

/-- The shape of a call's or a tuple's target: `_` or the place's. -/
def shapeT (o : Option GoPlace) : String :=
  match o with
  | none => "_"
  | some p => shapeP p

/-- The shapes of a list of arguments. -/
def shapeArgs (es : List GoExpr) : String := s!"[{",".intercalate (es.map shapeE)}]"

/-- A statement's shape, followed by those of the statements of a loop body. -/
partial def shapeS : GoStmt → List String
  | .varDecl _ _ => ["varDecl"]
  | .define _ e => [s!"define {shapeE e}"]
  | .assign _ e => [s!"assign {shapeE e}"]
  | .assignIdx s i e => [s!"assignIdx {shapeE s} {shapeE i} {shapeE e}"]
  | .compound _ _ e => [s!"compound {shapeE e}"]
  | .ifReturn c e => [s!"ifReturn {shapeE c} {shapeE e}"]
  | .ifPanic c _ => [s!"ifPanic {shapeE c}"]
  | .forCount _ b body => s!"forCount {shapeE b}" :: body.flatMap shapeS
  | .ret e => [s!"ret {shapeE e}"]
  | .retVoid => ["retVoid"]
  | .store p e => [s!"store {shapeP p} {shapeE e}"]
  | .tuple lhs _ args => [s!"tuple [{",".intercalate (lhs.map shapeT)}] {shapeArgs args}"]
  | .call _ args => [s!"call {shapeArgs args}"]
  | .callTo lhs _ args => [s!"callTo {shapeT lhs} {shapeArgs args}"]
  | .brk => ["brk"]
  | .brkIf c => [s!"brkIf {shapeE c}"]
  | .forRange _ _ e body => s!"forRange {shapeE e}" :: body.flatMap shapeS
  | .store2 p1 p2 e1 e2 => [s!"store2 {shapeP p1} {shapeP p2} {shapeE e1} {shapeE e2}"]
  | .copyTo lhs d s => [s!"copyTo {shapeT lhs} {shapeE d} {shapeE s}"]
  | .varDeclHeap _ _ => ["varDeclHeap"]

/-- The functions a statement calls. -/
partial def calleesS : GoStmt → List String
  | .call f _ => [f]
  | .callTo _ f _ => [f]
  | .forCount _ _ body => body.flatMap calleesS
  | .forRange _ _ _ body => body.flatMap calleesS
  | _ => []

/-- `l` with each repeat after the first left out. -/
def dedup (l : List String) : List String :=
  l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- The shapes of a lowered body, each once, in order of first use. -/
def pointShapes (body : List GoStmt) : List String := dedup (body.flatMap shapeS)

/-- Every shape that occurs in the fifteen point functions and the functions
    they reach without a field stub (the guards below). -/
def pointFormList : List String :=
  [ "callTo var [new,addr(fld(deref(var))),addr(fld(deref(var)))]"
  , "define var"
  , "call [var,var,var]"
  , "call [var,addr(fld(deref(var))),addr(fld(deref(var)))]"
  , "callTo var []"
  , "callTo var [new,var,var]"
  , "call [addr(fld(deref(var))),var]"
  , "ret var"
  , "callTo var [new,addr(fld(deref(var)))]"
  , "call [addr(fld(deref(var))),addr(fld(deref(var))),addr(fld(deref(var))),var]"
  , "call [var,var,addr(fld(deref(var)))]"
  , "callTo var [new,var,addr(fld(deref(var)))]"
  , "call [addr(fld(deref(var))),addr(fld(deref(var))),var,var]"
  , "define new"
  , "call [addr(fld(deref(var))),var,addr(fld(deref(var))),var]"
  , "store fld(deref(var)) load(fld(deref(var)))"
  , "call [addr(fld(deref(var)))]"
  , "define global _p256B"
  , "store idx(deref(var),lit) conv(lit)"
  , "callTo var [new,load(fld(deref(var))),load(fld(deref(var)))]"
  , "call [var,load(fld(deref(var))),load(fld(deref(var)))]"
  , "call [load(fld(deref(var))),var]"
  , "callTo var [new,load(fld(deref(var)))]"
  , "call [load(fld(deref(var))),load(fld(deref(var))),load(fld(deref(var))),var]"
  , "define global _p224B"
  , "define global _p384B"
  , "define global _p521B" ]

/-- Whether every statement of `body` has a shape of `pointFormList`. -/
def pointForms (body : List GoStmt) : Bool := (pointShapes body).all pointFormList.contains

/-- A key with a field stub: an Element's `Mul`, `Square`, `Add`, `Sub` or
    `Select`. -/
def elemStubKey (k : String) : Bool :=
  ["Mul", "Square", "Add", "Sub", "Select"].any fun m =>
    ["P224", "P256", "P384", "P521"].any fun c => k == s!"{c}Element.{m}"

/-- The fifteen point functions, by curve program. -/
def fifteen : List (Program × List String) :=
  [ (Phase1.Nistec.p256Prog, ["P256Point.Add", "P256Point.Double", "P256Point.Select",
      "P256Point.AddAffine", "P256Point.Negate", "p256AffinePoint.Projective"]),
    (Phase1.Nistec.p224Prog, ["P224Point.Add", "P224Point.Double", "P224Point.Select"]),
    (Phase1.Nistec.p384Prog, ["P384Point.Add", "P384Point.Double", "P384Point.Select"]),
    (Phase1.Nistec.p521Prog, ["P521Point.Add", "P521Point.Double", "P521Point.Select"]) ]

/-- `fs` with every function they call that has no field stub, repeated up
    to `k` times. -/
def reach (prog : Program) (fs : List String) : Nat → List String
  | 0 => fs
  | k + 1 =>
    let more := fs.flatMap fun f => match prog.lookup f with
      | some fn => (fn.body.flatMap calleesS).filter (!elemStubKey ·)
      | none => []
    let fs' := dedup (fs ++ more)
    if fs'.length == fs.length then fs else reach prog fs' k

/-- The body of each function reached, by name. -/
def reachedBodies : List (String × List GoStmt) := fifteen.flatMap fun (prog, fs) =>
  (reach prog fs 10).filterMap fun f => (prog.lookup f).map fun fn => (f, fn.body)

/-- The package variables a statement reads. -/
partial def globalsS : GoStmt → List String
  | .define _ (.global x) => [x]
  | .assign _ (.global x) => [x]
  | .callTo _ _ args => args.filterMap fun | .global x => some x | _ => none
  | .forCount _ _ body => body.flatMap globalsS
  | .forRange _ _ _ body => body.flatMap globalsS
  | _ => []

-- The functions reached: each point function's, and, without a field stub,
-- `pNNNB`, `PNNNElement.Set`, and for `Projective` `P256Element.One` and the
-- fiat `p256SetOne`. No point function calls another.
#guard reachedBodies.map Prod.fst ==
  [ "P256Point.Add", "P256Point.Double", "P256Point.Select", "P256Point.AddAffine",
    "P256Point.Negate", "p256AffinePoint.Projective", "p256B", "P256Element.Set",
    "P256Element.One", "p256SetOne",
    "P224Point.Add", "P224Point.Double", "P224Point.Select", "p224B", "P224Element.Set",
    "P384Point.Add", "P384Point.Double", "P384Point.Select", "p384B", "P384Element.Set",
    "P521Point.Add", "P521Point.Double", "P521Point.Select", "p521B", "P521Element.Set" ]
-- Every shape that occurs, each once, in order of first use, is the list.
#guard dedup (reachedBodies.flatMap fun (_, b) => pointShapes b) == pointFormList
#guard reachedBodies.all fun (_, b) => pointForms b
-- The only package variable read is the curve's b, each by its `pNNNB`.
#guard (reachedBodies.filter fun (_, b) => !(b.flatMap globalsS).isEmpty).map
    (fun (f, b) => (f, b.flatMap globalsS)) ==
  [("p256B", ["_p256B"]), ("p224B", ["_p224B"]), ("p384B", ["_p384B"]), ("p521B", ["_p521B"])]

/-! ## `Add` from a canonical state with free globals -/

/-- The canonical globals: `_p256B` bound to cell 3, in front of `g`. -/
def gB (g : List (String × Nat)) : List (String × Nat) := ("_p256B", 3) :: g

/-- What a run leaves, up to the cells past the first `k`: the returned
    value, the first `k` heap cells, the environment, the frames, the store
    and the globals. -/
def canonObs (k : Nat) (r : Except GoPanic (Option GoValue × State)) :
    Except GoPanic (Option GoValue × List GoValue × List (String × GoValue) ×
      List (List (String × GoValue)) × Store × List (String × Nat)) :=
  r.map fun p => (p.1, p.2.heap.take k, p.2.env, p.2.frames, p.2.store, p.2.globals)

/-- What the guards compare (`Store` has no `==`): the returned value, the
    first `cells.length` heap cells, the environment, the frames and the
    globals. -/
def canonOk (r : Except GoPanic (Option GoValue × State)) (ret : GoValue) (cells : List GoValue)
    (G : List (String × Nat)) : Bool :=
  match r with
  | .ok (some v, st) =>
    v == ret && st.heap.take cells.length == cells && st.env == [] && st.frames == [] &&
      st.globals == G
  | _ => false

/-- Concrete limbs for the guards. -/
private def tv (k : UInt64) : V := #v[k, k + 1, k + 2, k + 3]

/-- A concrete point for the guards. -/
private def tp (k : UInt64) : MPoint 4 := ⟨tv k, tv (k + 4), tv (k + 8)⟩

/-- An empty store for the guards. -/
private def s0 : Store := (Phase1.Nistec.opsState []).store

/-- Globals for the guards: unrelated bindings after `_p256B`'s, one of them
    a second binding of `_p256B` to another cell. -/
private def g0 : List (String × Nat) := [("_x", 7), ("_p256B", 1), ("_y", 0)]

-- The canonical run at the least fuel (`m = 0`) and at more, with globals
-- the harness never has: with the stubs written as in `add_canon_lit`
-- (abstract operations taken at the real ones), with `p256ElemStubs`, and
-- with no stubs (every field call running its fiat body).
#guard [0, 4].all fun m =>
  canonOk (invoke Phase1.Nistec.p256Prog
      (stubbed Phase1.Nistec.p256Prog (stubsF (eta2 fmul) (eta1 fsq) (eta2 fadd) (eta2 fsub)) (m + 3))
      "P256Point.Add" [.hptr 0 [], .hptr 1 [], .hptr 2 []]
      (canon s0 (gB g0) [ptP (etaP (tp 1)), ptP (etaP (tp 13)), ptP (etaP (tp 25)), bVal]))
    (.hptr 0 [])
    [ptP (addLF (eta2 fmul) (eta2 fadd) (eta2 fsub) (etaP (tp 13)) (etaP (tp 25))),
      ptP (etaP (tp 13)), ptP (etaP (tp 25)), bVal] (gB g0)
#guard [0, 4].all fun m =>
  canonOk (invoke Phase1.Nistec.p256Prog (stubbed Phase1.Nistec.p256Prog p256ElemStubs (m + 3))
      "P256Point.Add" [.hptr 0 [], .hptr 1 [], .hptr 2 []]
      (canon s0 (gB g0) [ptP (tp 1), ptP (tp 13), ptP (tp 25), bVal]))
    (.hptr 0 []) [ptP (addL (tp 13) (tp 25)), ptP (tp 13), ptP (tp 25), bVal] (gB g0)
#guard [4].all fun m =>
  canonOk (invoke Phase1.Nistec.p256Prog (callWith Phase1.Nistec.p256Prog (m + 3))
      "P256Point.Add" [.hptr 0 [], .hptr 1 [], .hptr 2 []]
      (canon s0 (gB g0) [ptP (tp 1), ptP (tp 13), ptP (tp 25), bVal]))
    (.hptr 0 []) [ptP (addL (tp 13) (tp 25)), ptP (tp 13), ptP (tp 25), bVal] (gB g0)
-- The run makes eight cells (t0 … t4, x3, y3, z3) after the four.
#guard (match invoke Phase1.Nistec.p256Prog (stubbed Phase1.Nistec.p256Prog p256ElemStubs 3)
      "P256Point.Add" [.hptr 0 [], .hptr 1 [], .hptr 2 []]
      (canon s0 (gB g0) [ptP (tp 1), ptP (tp 13), ptP (tp 25), bVal]) with
  | .ok (_, st) => st.heap.length == 12
  | .error _ => false)
-- Below that fuel the field stubs decline and the run differs: at fuel 2 the
-- fiat bodies run out of fuel.
#guard !canonOk (invoke Phase1.Nistec.p256Prog (stubbed Phase1.Nistec.p256Prog p256ElemStubs 2)
      "P256Point.Add" [.hptr 0 [], .hptr 1 [], .hptr 2 []]
      (canon s0 (gB g0) [ptP (tp 1), ptP (tp 13), ptP (tp 25), bVal]))
    (.hptr 0 []) [ptP (addL (tp 13) (tp 25)), ptP (tp 13), ptP (tp 25), bVal] (gB g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl add_canon_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (m : Nat) (s : Store)
    (g : List (String × Nat)) (q P1 P2 : MPoint 4),
    canonObs 4 (invoke Phase1.Nistec.p256Prog
      (stubbed Phase1.Nistec.p256Prog (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) (m + 3))
      "P256Point.Add" [.hptr 0 [], .hptr 1 [], .hptr 2 []]
      (canon s (gB g) [ptP (etaP q), ptP (etaP P1), ptP (etaP P2), bVal])) =
    .ok (some (.hptr 0 []),
      [ptP (addLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P1) (etaP P2)), ptP (etaP P1), ptP (etaP P2), bVal],
      [], [], s, gB g)

/-- **`q.Add(p1, p2)` from the canonical state, free globals.** For any
    limbs, any fuel from 3 up, any store `s` and any globals `g` after
    `_p256B`'s binding to cell 3: with the field stubs, the run returns the
    pointer to cell 0 and leaves Algorithm 4 there, the other three cells as
    they were, then the cells it made, with the environment, frames, store and
    globals as they were. -/
theorem add_canon (m : Nat) (s : Store) (g : List (String × Nat)) (q P1 P2 : MPoint 4) :
    ∃ fresh : List GoValue,
      invoke Phase1.Nistec.p256Prog (stubbed Phase1.Nistec.p256Prog p256ElemStubs (m + 3))
        "P256Point.Add" [.hptr 0 [], .hptr 1 [], .hptr 2 []]
        (canon s (gB g) [ptP q, ptP P1, ptP P2, bVal]) =
      .ok (some (.hptr 0 []), canon s (gB g) ([ptP (addL P1 P2), ptP P1, ptP P2, bVal] ++ fresh)) := by
  have h := add_canon_lit fmul fsq fadd fsub m s g q P1 P2
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  rw [p256ElemStubs_eq]
  revert h
  generalize invoke Phase1.Nistec.p256Prog
    (stubbed Phase1.Nistec.p256Prog (stubsF fmul fsq fadd fsub) (m + 3))
    "P256Point.Add" [.hptr 0 [], .hptr 1 [], .hptr 2 []]
    (canon s (gB g) [ptP q, ptP P1, ptP P2, bVal]) = r
  intro h
  cases r with
  | error e => cases h
  | ok p =>
    obtain ⟨v, st⟩ := p
    simp only [canonObs, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, htake, henv, hfr, hs, hg⟩ := h
    refine ⟨st.heap.drop 4, ?_⟩
    rw [show addL P1 P2 = addLF fmul fadd fsub P1 P2 from rfl, ← htake, List.take_append_drop]
    cases st
    simp only at henv hfr hs hg
    subst henv hfr hs hg
    rfl

end Go.Gate.P256PointAny
