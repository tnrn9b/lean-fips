import GoFips140Lean.Gate.P521Points
import GoFips140Lean.Gate.P256PointAny
import GoFips140Lean.Compose.RelocAlloc
import GoFips140Lean.Compose.PointStub

/-! # The P-521 point functions from any state

The point stubs answer a point call from any state by moving a canonical run
into place (GoFips140Lean/Compose/RelocAlloc.lean,
GoFips140Lean/Compose/PointStub.lean). This file holds the canonical runs of
P-521, over a free store and free globals, the three P-521 point stubs, and
`p521PointStubs_sound`. As in GoFips140Lean/Gate/P224PointAny.lean, P-521's
points hold their coordinates through pointers (`x, y, z *fiat.P521Element`),
the `ptrs` layout, and the file follows that one.

## The forms the point code uses

`p521PtNames` is every function `Add`, `Double` and `Select` reach (the
closure `reachAll` of GoFips140Lean/Gate/P256PointAny.lean, written out).
Each is in `p521Prog` and in the point fragment for `_p521B`, in five parts
(`FragPtProg.of_parts`). Three parts are kernel checks. The other two, the
fiat `p521Mul` and `p521Square` (1510 statements each), come from the field
layer's check of their bodies (`P521Any.p521_frag_mul`, `p521_frag_square`,
made there on the bodies' pieces) by `Compose.fragPtSub_of_fragS`; their
bodies are never reduced here.

## The canonical runs over free globals

The canonical state of a call on `k` distinct operands holds them as points
of pointers in cells `0 … k-1`, their coordinate cells after them (three per
point, in order: `PtrPoints.lay`), and `_p521B`'s value in cell `4k`; an
empty environment, no frames, any store `s`, and the globals `gb (4k) g`:
`_p521B` bound to cell `4k` in front of any list `g` of other bindings
(which may bind `_p521B` again). For every aliasing pattern with a `*_run`
theorem in GoFips140Lean/Gate/P521Points.lean there is a `*_canon` theorem:
from fuel 3 up the program's run returns the receiver's pointer, leaves the
point cells as they were, the receiver's three coordinate cells replaced and
every other cell as it was, followed by exactly the cells the run makes
(`addCells`, `doubleCells`: `Compose.rcbAddCells`, `Compose.rcbDoubleCells`
at P-521's b and field operations, transcribed from the Go bodies), with the
environment, frames, store and globals as they were. Each is derived from
`*_lit` kernel checks with the field operations abstract, as in
GoFips140Lean/Gate/P521Points.lean.

## The stubs

`p521PointStubs` gives `P521Point.Add`, `.Double` and `.Select` each a
`pointStub` in the `ptrs` layout. The canonical runs give `PointCanon` for
each, and `pointStub_sound` gives `p521PointStubs_sound`. Guards check, on
states with frames below the call, cells before and after the points,
points inside an array cell, coordinate cells scattered through the heap
(not next to their point, not in order, two inside an array cell) and other
globals, that each stub answers as the body runs; and that it declines when
the receiver is the b cell, any operand has a coordinate there, two points
share a coordinate cell, two coordinates of one point are the same cell, the
pattern has no canonical run, the condition is not 0 or 1, the arguments
have the wrong number or type, `_p521B` is unbound or not b, a limb is not
below p, or the fuel is below 3.
-/

set_option autoImplicit false

namespace Go.Gate.P521PointAny

open Go Go.Compose Go.Arith Go.Spec Go.Gate.P521Points Go.Gate.P521Any Go.Gate.PointRun
open Go.Gate.ElemAny (fragOne)
open Go.Gate.PtrPoints (lay)
open Go.Phase1.Nistec (p521Prog)
open Go.Phase1.NistecFiat (elementValue)

/-! ## The functions the point code reaches, as a literal list -/

/-- Every function the three P-521 point functions reach, stubbed or not. -/
def p521PtNames : List String :=
  [ "P521Point.Add", "P521Point.Double", "P521Point.Select", "P521Element.Mul", "P521Element.Add",
    "P521Element.Sub", "p521B", "P521Element.Set", "P521Element.Square", "P521Element.Select",
    "p521Mul", "p521Add", "p521Sub", "p521Square", "p521Selectznz", "p521CmovznzU64" ]

/-- `p521PtNames` in the parts checked one at a time, in order: the point
    functions with the Element methods and `p521B`; the fiat `p521Mul`;
    `p521Add` and `p521Sub`; `p521Square`; the rest of the fiat code. -/
def p521PtParts : List (List String) :=
  [ [ "P521Point.Add", "P521Point.Double", "P521Point.Select", "P521Element.Mul",
      "P521Element.Add", "P521Element.Sub", "p521B", "P521Element.Set", "P521Element.Square",
      "P521Element.Select" ],
    [ "p521Mul" ],
    [ "p521Add", "p521Sub" ],
    [ "p521Square" ],
    [ "p521Selectznz", "p521CmovznzU64" ] ]

#guard P256PointAny.reachAll p521Prog ["P521Point.Add", "P521Point.Double", "P521Point.Select"] 30 ==
  p521PtNames
#guard p521PtParts.flatten == p521PtNames
#guard fragPtProg p521Prog "_p521B" p521PtNames
#guard p521PtParts.all (fragPtSub p521Prog "_p521B" p521PtNames)
-- With another curve's b the check fails.
#guard ["_p224B", "_p256B", "_p384B"].all fun b => !fragPtProg p521Prog b p521PtNames

#guard fragPtSub p521Prog "_p521B" p521PtNames
    [ "P521Point.Add", "P521Point.Double", "P521Point.Select", "P521Element.Mul",
      "P521Element.Add", "P521Element.Sub", "p521B", "P521Element.Set", "P521Element.Square",
      "P521Element.Select" ]
set_option maxRecDepth 100000 in
kernel_rfl p521_fragPt_points : fragPtSub p521Prog "_p521B" p521PtNames
    [ "P521Point.Add", "P521Point.Double", "P521Point.Select", "P521Element.Mul",
      "P521Element.Add", "P521Element.Sub", "p521B", "P521Element.Set", "P521Element.Square",
      "P521Element.Select" ] = true

/-- The body the field layer's check of `f` covers, without reducing the
    lookup: the check is a match on it. -/
theorem fragOne_body {f : String}
    (h : fragOne Phase1.NistecFiat.p521LinkProg p521FragNames f = true) :
    ∃ fn, Phase1.NistecFiat.p521LinkProg.lookup f = some fn ∧
      fn.body.all (fragS p521FragNames) = true := by
  unfold fragOne at h
  revert h
  cases Phase1.NistecFiat.p521LinkProg.lookup f with
  | none => intro h; simp at h
  | some fn => intro h; exact ⟨fn, rfl, h⟩

-- `p521Mul` is a field-layer name, and the field layer's names are among
-- the point code's (the two `decide`s below).
#guard p521FragNames.contains "p521Mul"
#guard p521FragNames.all p521PtNames.contains
/-- `p521Mul` is point code: from the field layer's check of its body
    (`P521Any.p521_frag_mul`, checked there on the body's pieces), which
    the program here holds unchanged. The body (1510 statements) is never
    reduced here. -/
theorem p521_fragPt_mul : fragPtSub p521Prog "_p521B" p521PtNames ["p521Mul"] = true :=
  fragPtSub_of_fragS (p521Prog_lookup "p521Mul" (by decide)) (by decide)
    (fragOne_body p521_frag_mul)

#guard fragPtSub p521Prog "_p521B" p521PtNames ["p521Add", "p521Sub"]
set_option maxRecDepth 100000 in
kernel_rfl p521_fragPt_addSub : fragPtSub p521Prog "_p521B" p521PtNames ["p521Add", "p521Sub"] = true

-- `p521Square` is a field-layer name, and the field layer's names are among
-- the point code's (the two `decide`s below).
#guard p521FragNames.contains "p521Square"
#guard p521FragNames.all p521PtNames.contains
/-- `p521Square` is point code, as `p521Mul` is. -/
theorem p521_fragPt_square : fragPtSub p521Prog "_p521B" p521PtNames ["p521Square"] = true :=
  fragPtSub_of_fragS (p521Prog_lookup "p521Square" (by decide)) (by decide)
    (fragOne_body p521_frag_square)

#guard fragPtSub p521Prog "_p521B" p521PtNames ["p521Selectznz", "p521CmovznzU64"]
set_option maxRecDepth 100000 in
kernel_rfl p521_fragPt_select : fragPtSub p521Prog "_p521B" p521PtNames
    ["p521Selectznz", "p521CmovznzU64"] = true

/-- Every function the P-521 point functions reach is in `p521Prog` and in
    the point fragment for `_p521B`, from its five parts. -/
theorem p521_fragPtProg : FragPtProg p521Prog "_p521B" p521PtNames :=
  FragPtProg.of_parts p521PtParts rfl
    ⟨p521_fragPt_points, p521_fragPt_mul, p521_fragPt_addSub, p521_fragPt_square,
      p521_fragPt_select, trivial⟩

/-! ## The cells each function makes

  `Add` and `Double` have the bodies P-256's have (p521.go), so the cells
  they make are `Compose.rcbAddCells` and `Compose.rcbDoubleCells` at
  P-521's b. `Select` makes none. -/

/-- The cells `q.Add(p1, p2)` makes: `t0, t1, t2, t3, t4, x3, y3, z3`. -/
def addCells (P1 P2 : MPoint 9) : List V := rcbAddCells bL fmul fadd fsub P1 P2

/-- The cells `q.Double(p)` makes: `t0, t1, t2, t3, z3, y3, x3`. -/
def doubleCells (P : MPoint 9) : List V := rcbDoubleCells bL fmul fadd fsub fsq P

/-! ## The canonical runs over free globals

  The canonical state of a call on `k` distinct operands is `lay` of them
  followed by `_p521B`'s cell `4k`; its globals are `gb (4k) g`. Each
  `*_lit` is one `kernel_rfl` over all limbs, the fuel, the store and `g`,
  with the field operations abstract (as in
  GoFips140Lean/Gate/P521Points.lean) and the condition fixed at 0 or at 1.
  `*_canon` is the run of the program itself (`callWith`): the field stubs
  are taken out by `stubbed_eq` and `p521ElemStubs_sound`. -/

/-- The canonical globals: `_p521B` bound to cell `b`, in front of `g`. -/
def gb (b : Nat) (g : List (String × Nat)) : List (String × Nat) := ("_p521B", b) :: g

/-- What the guards compare (`Store` has no `==`): the returned value, the
    whole heap, an empty environment, no frames, and the globals. -/
def runIs (r : Except GoPanic (Option GoValue × State)) (ret : GoValue) (cells : List GoValue)
    (G : List (String × Nat)) : Bool :=
  match r with
  | .ok (some v, st) =>
    v == ret && st.heap == cells && st.env == [] && st.frames == [] && st.globals == G
  | _ => false

/-- Concrete limbs for the guards. -/
private def tv (k : UInt64) : V := #v[k, k + 1, k + 2, k + 3, k + 4, k + 5, k + 6, k + 7, k + 8]

/-- A concrete point for the guards. -/
private def tp (k : UInt64) : MPoint 9 := ⟨tv k, tv (k + 9), tv (k + 18)⟩

/-- An empty store for the guards. -/
private def s0 : Store := (Phase1.Nistec.opsState []).store

/-- Globals for the guards: unrelated bindings, one of them a second binding
    of `_p521B` to another cell. -/
private def g0 : List (String × Nat) := [("_x", 7), ("_p521B", 1), ("_y", 0)]

/-- The field stubs of the `*_lit` checks, at the real operations. -/
private abbrev sF : List (String × Stub) := stubsF (eta2 fmul) (eta1 fsq) (eta2 fadd) (eta2 fsub)

/-- The real run, every field call running its fiat body. -/
private abbrev realRun (m : Nat) (f : String) (args : List GoValue) (st : State) :
    Except GoPanic (Option GoValue × State) :=
  invoke p521Prog (callWith p521Prog (m + 3)) f args st

/-- The cells `Add` makes at the field operations of the checks. -/
private abbrev addCellsS (P1 P2 : MPoint 9) : List V :=
  rcbAddCells bL (eta2 fmul) (eta2 fadd) (eta2 fsub) (etaP P1) (etaP P2)

/-- The result of `Add` at the field operations of the checks. -/
private abbrev addLS (P1 P2 : MPoint 9) : MPoint 9 :=
  addLF (eta2 fmul) (eta2 fadd) (eta2 fsub) (etaP P1) (etaP P2)

/-- The cells `Double` makes at the field operations of the checks. -/
private abbrev doubleCellsS (P : MPoint 9) : List V :=
  rcbDoubleCells bL (eta2 fmul) (eta2 fadd) (eta2 fsub) (eta1 fsq) (etaP P)

/-- The result of `Double` at the field operations of the checks. -/
private abbrev doubleLS (P : MPoint 9) : MPoint 9 :=
  doubleLF (eta2 fmul) (eta2 fadd) (eta2 fsub) (eta1 fsq) (etaP P)

/-! ### `Add`: `q.Add(p1, p2)`, `q.Add(q, q)`, `q.Add(q, p2)`, `q.Add(p1, q)` -/

#guard [0, 4].all fun m =>
  runIs (realRun m "P521Point.Add" [.hptr 0 [], .hptr 1 [], .hptr 2 []]
      (cstate s0 (gb 12 g0) (lay [tp 1, tp 28, tp 55] ++ [bVal])))
    (.hptr 0 [])
    (lay [addL (tp 28) (tp 55), tp 28, tp 55] ++ [bVal] ++ (addCells (tp 28) (tp 55)).map elementValue)
    (gb 12 g0)
-- Below the canonical fuel the field stubs decline and the run differs.
#guard !runIs (invoke p521Prog (stubbed p521Prog p521ElemStubs 2) "P521Point.Add"
      [.hptr 0 [], .hptr 1 [], .hptr 2 []]
      (cstate s0 (gb 12 g0) (lay [tp 1, tp 28, tp 55] ++ [bVal])))
    (.hptr 0 [])
    (lay [addL (tp 28) (tp 55), tp 28, tp 55] ++ [bVal] ++ (addCells (tp 28) (tp 55)).map elementValue)
    (gb 12 g0)
#guard [0, 4].all fun m =>
  runIs (invoke p521Prog (stubbed p521Prog sF (m + 3)) "P521Point.Add"
      [.hptr 0 [], .hptr 1 [], .hptr 2 []]
      (cstate s0 (gb 12 g0) (lay [etaP (tp 1), etaP (tp 28), etaP (tp 55)] ++ [bVal])))
    (.hptr 0 [])
    (lay [addLS (tp 28) (tp 55), etaP (tp 28), etaP (tp 55)] ++ [bVal] ++
      (addCellsS (tp 28) (tp 55)).map elementValue)
    (gb 12 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl add_canon_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (m : Nat) (s : Store)
    (g : List (String × Nat)) (q P1 P2 : MPoint 9),
    invoke p521Prog (stubbed p521Prog (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) (m + 3))
      "P521Point.Add" [.hptr 0 [], .hptr 1 [], .hptr 2 []]
      (cstate s (gb 12 g) (lay [etaP q, etaP P1, etaP P2] ++ [bVal])) =
    .ok (some (.hptr 0 []), cstate s (gb 12 g)
      (lay [addLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P1) (etaP P2), etaP P1, etaP P2] ++ [bVal] ++
        (rcbAddCells bL (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P1) (etaP P2)).map elementValue))

/-- **`q.Add(p1, p2)` from the canonical state, free globals.** For any
    limbs, any fuel from 3 up, any store `s` and any globals `g` after
    `_p521B`'s binding to cell 12: the run returns the pointer to cell 0,
    leaves the point cells as they were, Algorithm 4 in `q`'s coordinate
    cells and the other coordinate cells as they were, then exactly the
    eight cells it made, with the environment, frames, store and globals as
    they were. -/
theorem add_canon (m : Nat) (s : Store) (g : List (String × Nat)) (q P1 P2 : MPoint 9) :
    invoke p521Prog (callWith p521Prog (m + 3)) "P521Point.Add" [.hptr 0 [], .hptr 1 [], .hptr 2 []]
      (cstate s (gb 12 g) (lay [q, P1, P2] ++ [bVal])) =
    .ok (some (.hptr 0 []), cstate s (gb 12 g)
      (lay [addL P1 P2, P1, P2] ++ [bVal] ++ (addCells P1 P2).map elementValue)) := by
  rw [← stubbed_eq p521ElemStubs_sound, p521ElemStubs_eq]
  have h := add_canon_lit fmul fsq fadd fsub m s g q P1 P2
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

#guard runIs (realRun 0 "P521Point.Add" [.hptr 0 [], .hptr 0 [], .hptr 0 []]
      (cstate s0 (gb 4 g0) (lay [tp 28] ++ [bVal])))
    (.hptr 0 []) (lay [addL (tp 28) (tp 28)] ++ [bVal] ++ (addCells (tp 28) (tp 28)).map elementValue)
    (gb 4 g0)
#guard [0, 4].all fun m =>
  runIs (invoke p521Prog (stubbed p521Prog sF (m + 3)) "P521Point.Add"
      [.hptr 0 [], .hptr 0 [], .hptr 0 []] (cstate s0 (gb 4 g0) (lay [etaP (tp 28)] ++ [bVal])))
    (.hptr 0 [])
    (lay [addLS (tp 28) (tp 28)] ++ [bVal] ++ (addCellsS (tp 28) (tp 28)).map elementValue)
    (gb 4 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl add_alias_canon_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (m : Nat)
    (s : Store) (g : List (String × Nat)) (P : MPoint 9),
    invoke p521Prog (stubbed p521Prog (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) (m + 3))
      "P521Point.Add" [.hptr 0 [], .hptr 0 [], .hptr 0 []]
      (cstate s (gb 4 g) (lay [etaP P] ++ [bVal])) =
    .ok (some (.hptr 0 []), cstate s (gb 4 g)
      (lay [addLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P) (etaP P)] ++ [bVal] ++
        (rcbAddCells bL (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P) (etaP P)).map elementValue))

/-- `q.Add(q, q)` from the canonical state, free globals. -/
theorem add_alias_canon (m : Nat) (s : Store) (g : List (String × Nat)) (P : MPoint 9) :
    invoke p521Prog (callWith p521Prog (m + 3)) "P521Point.Add" [.hptr 0 [], .hptr 0 [], .hptr 0 []]
      (cstate s (gb 4 g) (lay [P] ++ [bVal])) =
    .ok (some (.hptr 0 []), cstate s (gb 4 g)
      (lay [addL P P] ++ [bVal] ++ (addCells P P).map elementValue)) := by
  rw [← stubbed_eq p521ElemStubs_sound, p521ElemStubs_eq]
  have h := add_alias_canon_lit fmul fsq fadd fsub m s g P
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

#guard runIs (realRun 0 "P521Point.Add" [.hptr 0 [], .hptr 0 [], .hptr 1 []]
      (cstate s0 (gb 8 g0) (lay [tp 28, tp 55] ++ [bVal])))
    (.hptr 0 [])
    (lay [addL (tp 28) (tp 55), tp 55] ++ [bVal] ++ (addCells (tp 28) (tp 55)).map elementValue)
    (gb 8 g0)
#guard [0, 4].all fun m =>
  runIs (invoke p521Prog (stubbed p521Prog sF (m + 3)) "P521Point.Add"
      [.hptr 0 [], .hptr 0 [], .hptr 1 []]
      (cstate s0 (gb 8 g0) (lay [etaP (tp 28), etaP (tp 55)] ++ [bVal])))
    (.hptr 0 [])
    (lay [addLS (tp 28) (tp 55), etaP (tp 55)] ++ [bVal] ++ (addCellsS (tp 28) (tp 55)).map elementValue)
    (gb 8 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl add_alias_left_canon_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (m : Nat)
    (s : Store) (g : List (String × Nat)) (P1 P2 : MPoint 9),
    invoke p521Prog (stubbed p521Prog (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) (m + 3))
      "P521Point.Add" [.hptr 0 [], .hptr 0 [], .hptr 1 []]
      (cstate s (gb 8 g) (lay [etaP P1, etaP P2] ++ [bVal])) =
    .ok (some (.hptr 0 []), cstate s (gb 8 g)
      (lay [addLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P1) (etaP P2), etaP P2] ++ [bVal] ++
        (rcbAddCells bL (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P1) (etaP P2)).map elementValue))

/-- `q.Add(q, p2)` from the canonical state, free globals. -/
theorem add_alias_left_canon (m : Nat) (s : Store) (g : List (String × Nat)) (P1 P2 : MPoint 9) :
    invoke p521Prog (callWith p521Prog (m + 3)) "P521Point.Add" [.hptr 0 [], .hptr 0 [], .hptr 1 []]
      (cstate s (gb 8 g) (lay [P1, P2] ++ [bVal])) =
    .ok (some (.hptr 0 []), cstate s (gb 8 g)
      (lay [addL P1 P2, P2] ++ [bVal] ++ (addCells P1 P2).map elementValue)) := by
  rw [← stubbed_eq p521ElemStubs_sound, p521ElemStubs_eq]
  have h := add_alias_left_canon_lit fmul fsq fadd fsub m s g P1 P2
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

#guard runIs (realRun 0 "P521Point.Add" [.hptr 0 [], .hptr 1 [], .hptr 0 []]
      (cstate s0 (gb 8 g0) (lay [tp 55, tp 28] ++ [bVal])))
    (.hptr 0 [])
    (lay [addL (tp 28) (tp 55), tp 28] ++ [bVal] ++ (addCells (tp 28) (tp 55)).map elementValue)
    (gb 8 g0)
#guard [0, 4].all fun m =>
  runIs (invoke p521Prog (stubbed p521Prog sF (m + 3)) "P521Point.Add"
      [.hptr 0 [], .hptr 1 [], .hptr 0 []]
      (cstate s0 (gb 8 g0) (lay [etaP (tp 55), etaP (tp 28)] ++ [bVal])))
    (.hptr 0 [])
    (lay [addLS (tp 28) (tp 55), etaP (tp 28)] ++ [bVal] ++ (addCellsS (tp 28) (tp 55)).map elementValue)
    (gb 8 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl add_alias_right_canon_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (m : Nat)
    (s : Store) (g : List (String × Nat)) (P1 P2 : MPoint 9),
    invoke p521Prog (stubbed p521Prog (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) (m + 3))
      "P521Point.Add" [.hptr 0 [], .hptr 1 [], .hptr 0 []]
      (cstate s (gb 8 g) (lay [etaP P2, etaP P1] ++ [bVal])) =
    .ok (some (.hptr 0 []), cstate s (gb 8 g)
      (lay [addLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P1) (etaP P2), etaP P1] ++ [bVal] ++
        (rcbAddCells bL (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P1) (etaP P2)).map elementValue))

/-- `q.Add(p1, q)` from the canonical state, free globals: operand 0 is the
    receiver and `p2`, operand 1 is `p1`. -/
theorem add_alias_right_canon (m : Nat) (s : Store) (g : List (String × Nat)) (P1 P2 : MPoint 9) :
    invoke p521Prog (callWith p521Prog (m + 3)) "P521Point.Add" [.hptr 0 [], .hptr 1 [], .hptr 0 []]
      (cstate s (gb 8 g) (lay [P2, P1] ++ [bVal])) =
    .ok (some (.hptr 0 []), cstate s (gb 8 g)
      (lay [addL P1 P2, P1] ++ [bVal] ++ (addCells P1 P2).map elementValue)) := by
  rw [← stubbed_eq p521ElemStubs_sound, p521ElemStubs_eq]
  have h := add_alias_right_canon_lit fmul fsq fadd fsub m s g P1 P2
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-! ### `Double`: `q.Double(p)`, `q.Double(q)` -/

#guard runIs (realRun 0 "P521Point.Double" [.hptr 0 [], .hptr 1 []]
      (cstate s0 (gb 8 g0) (lay [tp 1, tp 28] ++ [bVal])))
    (.hptr 0 []) (lay [doubleL (tp 28), tp 28] ++ [bVal] ++ (doubleCells (tp 28)).map elementValue)
    (gb 8 g0)
#guard [0, 4].all fun m =>
  runIs (invoke p521Prog (stubbed p521Prog sF (m + 3)) "P521Point.Double"
      [.hptr 0 [], .hptr 1 []] (cstate s0 (gb 8 g0) (lay [etaP (tp 1), etaP (tp 28)] ++ [bVal])))
    (.hptr 0 [])
    (lay [doubleLS (tp 28), etaP (tp 28)] ++ [bVal] ++ (doubleCellsS (tp 28)).map elementValue)
    (gb 8 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl double_canon_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (m : Nat)
    (s : Store) (g : List (String × Nat)) (q P : MPoint 9),
    invoke p521Prog (stubbed p521Prog (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) (m + 3))
      "P521Point.Double" [.hptr 0 [], .hptr 1 []]
      (cstate s (gb 8 g) (lay [etaP q, etaP P] ++ [bVal])) =
    .ok (some (.hptr 0 []), cstate s (gb 8 g)
      (lay [doubleLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (eta1 Fq) (etaP P), etaP P] ++ [bVal] ++
        (rcbDoubleCells bL (eta2 Fm) (eta2 Fa) (eta2 Fs) (eta1 Fq) (etaP P)).map elementValue))

/-- `q.Double(p)` from the canonical state, free globals. -/
theorem double_canon (m : Nat) (s : Store) (g : List (String × Nat)) (q P : MPoint 9) :
    invoke p521Prog (callWith p521Prog (m + 3)) "P521Point.Double" [.hptr 0 [], .hptr 1 []]
      (cstate s (gb 8 g) (lay [q, P] ++ [bVal])) =
    .ok (some (.hptr 0 []), cstate s (gb 8 g)
      (lay [doubleL P, P] ++ [bVal] ++ (doubleCells P).map elementValue)) := by
  rw [← stubbed_eq p521ElemStubs_sound, p521ElemStubs_eq]
  have h := double_canon_lit fmul fsq fadd fsub m s g q P
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

#guard runIs (realRun 0 "P521Point.Double" [.hptr 0 [], .hptr 0 []]
      (cstate s0 (gb 4 g0) (lay [tp 28] ++ [bVal])))
    (.hptr 0 []) (lay [doubleL (tp 28)] ++ [bVal] ++ (doubleCells (tp 28)).map elementValue) (gb 4 g0)
#guard [0, 4].all fun m =>
  runIs (invoke p521Prog (stubbed p521Prog sF (m + 3)) "P521Point.Double"
      [.hptr 0 [], .hptr 0 []] (cstate s0 (gb 4 g0) (lay [etaP (tp 28)] ++ [bVal])))
    (.hptr 0 [])
    (lay [doubleLS (tp 28)] ++ [bVal] ++ (doubleCellsS (tp 28)).map elementValue)
    (gb 4 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl double_alias_canon_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (m : Nat)
    (s : Store) (g : List (String × Nat)) (P : MPoint 9),
    invoke p521Prog (stubbed p521Prog (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) (m + 3))
      "P521Point.Double" [.hptr 0 [], .hptr 0 []] (cstate s (gb 4 g) (lay [etaP P] ++ [bVal])) =
    .ok (some (.hptr 0 []), cstate s (gb 4 g)
      (lay [doubleLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (eta1 Fq) (etaP P)] ++ [bVal] ++
        (rcbDoubleCells bL (eta2 Fm) (eta2 Fa) (eta2 Fs) (eta1 Fq) (etaP P)).map elementValue))

/-- `q.Double(q)` from the canonical state, free globals. -/
theorem double_alias_canon (m : Nat) (s : Store) (g : List (String × Nat)) (P : MPoint 9) :
    invoke p521Prog (callWith p521Prog (m + 3)) "P521Point.Double" [.hptr 0 [], .hptr 0 []]
      (cstate s (gb 4 g) (lay [P] ++ [bVal])) =
    .ok (some (.hptr 0 []), cstate s (gb 4 g)
      (lay [doubleL P] ++ [bVal] ++ (doubleCells P).map elementValue)) := by
  rw [← stubbed_eq p521ElemStubs_sound, p521ElemStubs_eq]
  have h := double_alias_canon_lit fmul fsq fadd fsub m s g P
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-! ### `Select`: `q.Select(p1, p2, c)`, `p.Select(p1, p, c)`

  `Select` makes no cell. Its `Select` stub computes `modSelect c` itself,
  so each condition has its own check. -/

#guard [(0 : Int64), 1].all fun c =>
  runIs (realRun 0 "P521Point.Select" [.hptr 0 [], .hptr 1 [], .hptr 2 [], .i64 c]
      (cstate s0 (gb 12 g0) (lay [tp 1, tp 28, tp 55] ++ [bVal])))
    (.hptr 0 []) (lay [if c = 1 then tp 28 else tp 55, tp 28, tp 55] ++ [bVal]) (gb 12 g0)
#guard [0, 4].all fun m =>
  runIs (invoke p521Prog (stubbed p521Prog p521ElemStubs (m + 3)) "P521Point.Select"
      [.hptr 0 [], .hptr 1 [], .hptr 2 [], .i64 0]
      (cstate s0 (gb 12 g0) (lay [etaP (tp 1), etaP (tp 28), etaP (tp 55)] ++ [bVal])))
    (.hptr 0 [])
    (lay [selP 0 (etaP (tp 28)) (etaP (tp 55)), etaP (tp 28), etaP (tp 55)] ++ [bVal])
    (gb 12 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select0_canon_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (q P1 P2 : MPoint 9),
    invoke p521Prog (stubbed p521Prog p521ElemStubs (m + 3)) "P521Point.Select"
      [.hptr 0 [], .hptr 1 [], .hptr 2 [], .i64 0]
      (cstate s (gb 12 g) (lay [etaP q, etaP P1, etaP P2] ++ [bVal])) =
    .ok (some (.hptr 0 []), cstate s (gb 12 g)
      (lay [selP 0 (etaP P1) (etaP P2), etaP P1, etaP P2] ++ [bVal]))

#guard [0, 4].all fun m =>
  runIs (invoke p521Prog (stubbed p521Prog p521ElemStubs (m + 3)) "P521Point.Select"
      [.hptr 0 [], .hptr 1 [], .hptr 2 [], .i64 1]
      (cstate s0 (gb 12 g0) (lay [etaP (tp 1), etaP (tp 28), etaP (tp 55)] ++ [bVal])))
    (.hptr 0 [])
    (lay [selP 1 (etaP (tp 28)) (etaP (tp 55)), etaP (tp 28), etaP (tp 55)] ++ [bVal])
    (gb 12 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select1_canon_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (q P1 P2 : MPoint 9),
    invoke p521Prog (stubbed p521Prog p521ElemStubs (m + 3)) "P521Point.Select"
      [.hptr 0 [], .hptr 1 [], .hptr 2 [], .i64 1]
      (cstate s (gb 12 g) (lay [etaP q, etaP P1, etaP P2] ++ [bVal])) =
    .ok (some (.hptr 0 []), cstate s (gb 12 g)
      (lay [selP 1 (etaP P1) (etaP P2), etaP P1, etaP P2] ++ [bVal]))

-- The condition 0 is not 1 (used by `decide` below).
#guard (0 : Int64) != 1

/-- `q.Select(p1, p2, c)`, c ∈ {0, 1}, from the canonical state, free
    globals. -/
theorem select_canon (m : Nat) (s : Store) (g : List (String × Nat)) (q P1 P2 : MPoint 9) (c : Int64)
    (hc : c = 0 ∨ c = 1) :
    invoke p521Prog (callWith p521Prog (m + 3)) "P521Point.Select"
      [.hptr 0 [], .hptr 1 [], .hptr 2 [], .i64 c] (cstate s (gb 12 g) (lay [q, P1, P2] ++ [bVal])) =
    .ok (some (.hptr 0 []), cstate s (gb 12 g)
      (lay [if c = 1 then P1 else P2, P1, P2] ++ [bVal])) := by
  rw [← stubbed_eq p521ElemStubs_sound]
  rcases hc with rfl | rfl
  · have h := select0_canon_lit m s g q P1 P2
    simp only [etaP_eq, selP_zero] at h
    rw [ite_eq_right (by decide)]
    exact h
  · have h := select1_canon_lit m s g q P1 P2
    simp only [etaP_eq, selP_one] at h
    rw [ite_eq_left rfl]
    exact h

#guard [(0 : Int64), 1].all fun c =>
  runIs (realRun 0 "P521Point.Select" [.hptr 0 [], .hptr 1 [], .hptr 0 [], .i64 c]
      (cstate s0 (gb 8 g0) (lay [tp 55, tp 28] ++ [bVal])))
    (.hptr 0 []) (lay [if c = 1 then tp 28 else tp 55, tp 28] ++ [bVal]) (gb 8 g0)
#guard [0, 4].all fun m =>
  runIs (invoke p521Prog (stubbed p521Prog p521ElemStubs (m + 3)) "P521Point.Select"
      [.hptr 0 [], .hptr 1 [], .hptr 0 [], .i64 0]
      (cstate s0 (gb 8 g0) (lay [etaP (tp 55), etaP (tp 28)] ++ [bVal])))
    (.hptr 0 []) (lay [selP 0 (etaP (tp 28)) (etaP (tp 55)), etaP (tp 28)] ++ [bVal])
    (gb 8 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select_alias0_canon_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (P1 P2 : MPoint 9),
    invoke p521Prog (stubbed p521Prog p521ElemStubs (m + 3)) "P521Point.Select"
      [.hptr 0 [], .hptr 1 [], .hptr 0 [], .i64 0]
      (cstate s (gb 8 g) (lay [etaP P2, etaP P1] ++ [bVal])) =
    .ok (some (.hptr 0 []), cstate s (gb 8 g) (lay [selP 0 (etaP P1) (etaP P2), etaP P1] ++ [bVal]))

#guard [0, 4].all fun m =>
  runIs (invoke p521Prog (stubbed p521Prog p521ElemStubs (m + 3)) "P521Point.Select"
      [.hptr 0 [], .hptr 1 [], .hptr 0 [], .i64 1]
      (cstate s0 (gb 8 g0) (lay [etaP (tp 55), etaP (tp 28)] ++ [bVal])))
    (.hptr 0 []) (lay [selP 1 (etaP (tp 28)) (etaP (tp 55)), etaP (tp 28)] ++ [bVal])
    (gb 8 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select_alias1_canon_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (P1 P2 : MPoint 9),
    invoke p521Prog (stubbed p521Prog p521ElemStubs (m + 3)) "P521Point.Select"
      [.hptr 0 [], .hptr 1 [], .hptr 0 [], .i64 1]
      (cstate s (gb 8 g) (lay [etaP P2, etaP P1] ++ [bVal])) =
    .ok (some (.hptr 0 []), cstate s (gb 8 g) (lay [selP 1 (etaP P1) (etaP P2), etaP P1] ++ [bVal]))

-- The condition 0 is not 1 (used by `decide` below).
#guard (0 : Int64) != 1

/-- `p.Select(p1, p, c)`, c ∈ {0, 1}, from the canonical state, free
    globals: operand 0 is the receiver and `p2`, operand 1 is `p1`. -/
theorem select_alias_canon (m : Nat) (s : Store) (g : List (String × Nat)) (P1 P2 : MPoint 9)
    (c : Int64) (hc : c = 0 ∨ c = 1) :
    invoke p521Prog (callWith p521Prog (m + 3)) "P521Point.Select"
      [.hptr 0 [], .hptr 1 [], .hptr 0 [], .i64 c] (cstate s (gb 8 g) (lay [P2, P1] ++ [bVal])) =
    .ok (some (.hptr 0 []), cstate s (gb 8 g) (lay [if c = 1 then P1 else P2, P1] ++ [bVal])) := by
  rw [← stubbed_eq p521ElemStubs_sound]
  rcases hc with rfl | rfl
  · have h := select_alias0_canon_lit m s g P1 P2
    simp only [etaP_eq, selP_zero] at h
    rw [ite_eq_right (by decide)]
    exact h
  · have h := select_alias1_canon_lit m s g P1 P2
    simp only [etaP_eq, selP_one] at h
    rw [ite_eq_left rfl]
    exact h

/-! ## The stubs

  One `pointStub` (GoFips140Lean/Compose/PointStub.lean) per function, in
  the `ptrs` layout, with b's limbs `bL`, the package variable `_p521B`, and
  canonical fuel 3. Each answers exactly the aliasing patterns stated above,
  and only for operands whose limbs are below p (`ltp521`). -/

/-- Below p. -/
def ltp521 (v : V) : Bool := decide (val v < c521.p)

def shAdd : PointShape :=
  { kinds := [.proj, .proj, .proj], cond := false,
    pats := [[0, 1, 2], [0, 0, 1], [0, 1, 0], [0, 0, 0]], lt := [1, 2] }
def shDouble : PointShape :=
  { kinds := [.proj, .proj], cond := false, pats := [[0, 1], [0, 0]], lt := [1] }
def shSelect : PointShape :=
  { kinds := [.proj, .proj, .proj], cond := true, pats := [[0, 1, 2], [0, 1, 0]], lt := [1, 2] }

/-- `Add`'s result: Algorithm 4 in the receiver, and its eight cells. -/
def addF : List Nat → List (APt 9) → Int64 → PtOut 9
  | _, [_, .proj P1, .proj P2], _ =>
    { recv := some (.proj (addL P1 P2)), ret := none, fresh := (addCells P1 P2).map .elem }
  | _, _, _ => { recv := none, ret := none, fresh := [] }

/-- `Double`'s result: Algorithm 6 in the receiver, and its seven cells. -/
def doubleF : List Nat → List (APt 9) → Int64 → PtOut 9
  | _, [_, .proj P], _ =>
    { recv := some (.proj (doubleL P)), ret := none, fresh := (doubleCells P).map .elem }
  | _, _, _ => { recv := none, ret := none, fresh := [] }

/-- `Select`'s result: `p1` if c = 1, `p2` otherwise; no cells. -/
def selectF : List Nat → List (APt 9) → Int64 → PtOut 9
  | _, [_, .proj P1, .proj P2], c =>
    { recv := some (.proj (if c = 1 then P1 else P2)), ret := none, fresh := [] }
  | _, _, _ => { recv := none, ret := none, fresh := [] }

/-- **The P-521 point stubs.** -/
def p521PointStubs : List (String × Stub) :=
  [ ("P521Point.Add", pointStub 9 bL ltp521 .ptrs shAdd addF "_p521B" 3),
    ("P521Point.Double", pointStub 9 bL ltp521 .ptrs shDouble doubleF "_p521B" 3),
    ("P521Point.Select", pointStub 9 bL ltp521 .ptrs shSelect selectF "_p521B" 3) ]

/-! ## The stubs answer as the program runs, from states unlike the harness

  A state with a frame below the call and an environment; cells before,
  between and after the points; two points of pointers inside one array
  cell (`hptr 1 [idx 0]`, `hptr 1 [idx 1]`, as table entries); coordinate
  cells scattered through the heap, not next to their point and not in
  order, two of them inside one array cell; `_p521B` bound to cell 4
  between other globals. For each answered call the guard checks that the
  stub answers, that its answer is the run of the body
  (`invoke … (callWith …)`), and that the program run with the field and
  point stubs equals the run without stubs. -/

/-- The result value, heap, environment, frames and globals agree (`Store`
    has no `==`). -/
def sameRun (r1 r2 : Except GoPanic (Option GoValue × State)) : Bool :=
  match r1, r2 with
  | .ok (v1, s1), .ok (v2, s2) =>
    v1 == v2 && s1.heap == s2.heap && s1.env == s2.env && s1.frames == s2.frames &&
      s1.globals == s2.globals
  | _, _ => false

/-- The stub of `f` answers the call, its answer is the body's run, and the
    program run with all the P-521 stubs is the run without them. -/
def stubOk (f : String) (n : Nat) (args : List GoValue) (st : State) : Bool :=
  match p521PointStubs.lookup f with
  | some sb =>
    match sb n args st with
    | some r =>
      sameRun r (invoke p521Prog (callWith p521Prog n) f args st) &&
        sameRun (stubbed p521Prog (p521ElemStubs ++ p521PointStubs) (n + 1) f args st)
          (callWith p521Prog (n + 1) f args st)
    | none => false
  | none => false

/-- The stub of `f` declines the call. -/
def stubNo (f : String) (n : Nat) (args : List GoValue) (st : State) : Bool :=
  match p521PointStubs.lookup f with
  | some sb => (sb n args st).isNone
  | none => false

/-- A point of pointers to the given coordinate locations. -/
private def pS (x y z : Nat × List Step) : GoValue := ptrStruct [x, y, z]

private abbrev eV (v : V) : GoValue := elementValue v

/-- The points of the real heap: `A` at `1 [0]`, `B` at `1 [1]`, `C` at 2,
    `D` at 8. -/
private abbrev pA : MPoint 9 := tp 1
private abbrev pB : MPoint 9 := tp 28
private abbrev pC : MPoint 9 := tp 55
private abbrev pD : MPoint 9 := tp 82

/-- The real heap, with `A`'s point cell given (so a guard can vary it):
    cell 1 is an array of the points `A` and `B`; `C` is at 2 and `D` at 8;
    `_p521B`'s cell is 4; the coordinate cells are A: x 20, y 5, z `9 [1]`;
    B: x 14, y 3, z 11; C: x 16, y `9 [0]`, z 7; D: x 12, y 18, z 13; the
    other cells hold `u64`s. -/
private def hA (a : GoValue) : List GoValue :=
  [.u64 99, .arr [a, pS (14, []) (3, []) (11, [])], pS (16, []) (9, [.idx 0]) (7, []), eV pB.y, bVal,
    eV pA.y, .u64 42, eV pC.z, pS (12, []) (18, []) (13, []), .arr [eV pC.y, eV pA.z], .u64 7,
    eV pB.z, eV pD.x, eV pD.z, eV pB.x, .u64 5, eV pC.x, .u64 1, eV pD.y, .u64 3, eV pA.x, .u64 0]

/-- `A`'s point cell. -/
private def aCell : GoValue := pS (20, []) (5, []) (9, [.idx 1])

/-- The real heap. -/
private def H : List GoValue := hA aCell

/-- The real globals. -/
private def G : List (String × Nat) := [("_x", 0), ("_p521B", 4), ("_y", 1)]

/-- A real state: an environment, two frames below, the given heap and
    globals. -/
private def rs (h : List GoValue) (g : List (String × Nat)) : State :=
  { env := [("v", .u64 3)], store := s0, frames := [[("w", .u64 1)], []], heap := h, globals := g }

private def qA : GoValue := .hptr 1 [.idx 0]
private def qB : GoValue := .hptr 1 [.idx 1]
private def qC : GoValue := .hptr 2 []
private def qD : GoValue := .hptr 8 []

-- The stub reads the points the heap holds.
#guard (readOps 9 .ptrs (rs H G) [(1, [.idx 0]), (1, [.idx 1]), (2, []), (8, [])]).map Prod.fst ==
  some [.proj pA, .proj pB, .proj pC, .proj pD]

-- Add: distinct, receiver = p1, receiver = p2, all three the same; fuel 3
-- and more.
#guard [3, 9].all fun n => stubOk "P521Point.Add" n [qA, qB, qC] (rs H G)
#guard stubOk "P521Point.Add" 3 [qA, qA, qD] (rs H G)
#guard stubOk "P521Point.Add" 3 [qB, qC, qB] (rs H G)
#guard stubOk "P521Point.Add" 3 [qC, qC, qC] (rs H G)
-- The answer: the receiver's pointer, Algorithm 4 written in A's three
-- scattered coordinate cells (one inside an array cell), every other cell
-- as it was, the eight made cells after the last cell.
#guard (match pointStub 9 bL ltp521 .ptrs shAdd addF "_p521B" 3 3 [qA, qB, qC] (rs H G) with
  | some (.ok (some v, st)) =>
    v == qA &&
      st.heap == ((H.set 20 (eV (addL pB pC).x)).set 5 (eV (addL pB pC).y)).set 9
          (.arr [eV pC.y, eV (addL pB pC).z]) ++ (addCells pB pC).map elementValue &&
      st.heap.length == 30 && st.env == (rs H G).env && st.frames == (rs H G).frames &&
      st.globals == G
  | _ => false)
-- Double: distinct, receiver = p.
#guard stubOk "P521Point.Double" 3 [qA, qD] (rs H G)
#guard stubOk "P521Point.Double" 3 [qB, qB] (rs H G)
-- Select: distinct and receiver = p2, conditions 0 and 1.
#guard [(0 : Int64), 1].all fun c => stubOk "P521Point.Select" 3 [qA, qB, qC, .i64 c] (rs H G)
#guard [(0 : Int64), 1].all fun c => stubOk "P521Point.Select" 3 [qA, qD, qA, .i64 c] (rs H G)
#guard [(0 : Int64), 1].all fun c => stubOk "P521Point.Select" 3 [qC, qB, qC, .i64 c] (rs H G)

/-! ### Declined calls -/

-- The receiver is the b cell; the receiver's x coordinate is the b cell.
#guard stubNo "P521Point.Add" 3 [.hptr 4 [], qB, qC] (rs H G)
#guard stubNo "P521Point.Select" 3 [.hptr 4 [], qB, qC, .i64 0] (rs H G)
#guard stubNo "P521Point.Double" 3 [.hptr 4 [], qB] (rs H G)
#guard stubNo "P521Point.Add" 3 [qA, qB, qC] (rs (hA (pS (4, []) (5, []) (9, [.idx 1]))) G)
-- Each of the receiver's coordinates in turn is the b cell (x, y, z), for
-- all three functions and both conditions.
#guard [pS (4, []) (5, []) (9, [.idx 1]), pS (20, []) (4, []) (9, [.idx 1]),
    pS (20, []) (5, []) (4, [])].all fun a =>
  stubNo "P521Point.Add" 3 [qA, qB, qC] (rs (hA a) G) &&
  stubNo "P521Point.Double" 3 [qA, qB] (rs (hA a) G) &&
  [(0 : Int64), 1].all fun c => stubNo "P521Point.Select" 3 [qA, qB, qC, .i64 c] (rs (hA a) G)
-- With A's coordinates restored, `Double [A, B]` is answered (here), as are
-- `Add [A, B, C]` and `Select [A, B, C]` at both conditions (the answered
-- calls above); so the declines above are the b cell's doing.
#guard stubOk "P521Point.Double" 3 [qA, qB] (rs H G)
-- An operand other than the receiver has a coordinate in the b cell: B's x
-- (B a point inside the array cell 1), C's z.
#guard stubNo "P521Point.Add" 3 [qA, qB, qC] (rs (H.set 1 (.arr [aCell, pS (4, []) (3, []) (11, [])])) G)
#guard stubNo "P521Point.Double" 3 [qA, qB] (rs (H.set 1 (.arr [aCell, pS (4, []) (3, []) (11, [])])) G)
#guard stubNo "P521Point.Add" 3 [qA, qB, qC] (rs (H.set 2 (pS (16, []) (9, [.idx 0]) (4, []))) G)
#guard [(0 : Int64), 1].all fun c =>
  stubNo "P521Point.Select" 3 [qA, qB, qC, .i64 c]
    (rs (H.set 1 (.arr [aCell, pS (4, []) (3, []) (11, [])])) G) &&
  stubNo "P521Point.Select" 3 [qA, qB, qC, .i64 c] (rs (H.set 2 (pS (16, []) (9, [.idx 0]) (4, []))) G)
-- Partial overlap: A's x coordinate is B's (two points share a coordinate
-- cell); A's z coordinate is C's y (inside the array cell 9); p1 is the
-- array cell holding the receiver.
#guard stubNo "P521Point.Add" 3 [qA, qB, qC] (rs (hA (pS (14, []) (5, []) (9, [.idx 1]))) G)
#guard stubNo "P521Point.Double" 3 [qA, qB] (rs (hA (pS (14, []) (5, []) (9, [.idx 1]))) G)
#guard stubNo "P521Point.Select" 3 [qA, qB, qC, .i64 1]
  (rs (hA (pS (20, []) (5, []) (9, [.idx 0]))) G)
#guard stubNo "P521Point.Add" 3 [qA, .hptr 1 [], qC] (rs H G)
-- Two coordinates of one point are the same cell (A's x and y; A's y and
-- z), the point alone or with others.
#guard stubNo "P521Point.Add" 3 [qA, qB, qC] (rs (hA (pS (20, []) (20, []) (9, [.idx 1]))) G)
#guard stubNo "P521Point.Add" 3 [qA, qA, qA] (rs (hA (pS (20, []) (20, []) (9, [.idx 1]))) G)
#guard stubNo "P521Point.Double" 3 [qA, qA] (rs (hA (pS (20, []) (9, [.idx 1]) (9, [.idx 1]))) G)
#guard stubNo "P521Point.Select" 3 [qA, qB, qC, .i64 0]
  (rs (hA (pS (20, []) (20, []) (9, [.idx 1]))) G)
-- A pattern with no canonical run: p1 = p2 ≠ q in Add; q = p1 in Select.
#guard stubNo "P521Point.Add" 3 [qA, qB, qB] (rs H G)
#guard stubNo "P521Point.Select" 3 [qA, qA, qB, .i64 0] (rs H G)
#guard stubNo "P521Point.Select" 3 [qA, qB, qB, .i64 0] (rs H G)
-- Condition 2 (and -1).
#guard [(2 : Int64), -1].all fun c => stubNo "P521Point.Select" 3 [qA, qB, qC, .i64 c] (rs H G)
-- A trailing extra argument, a missing condition, a condition of the wrong
-- type, a value where a pointer goes.
#guard stubNo "P521Point.Select" 3 [qA, qB, qC, .i64 0, .i64 0] (rs H G)
#guard stubNo "P521Point.Add" 3 [qA, qB, qC, .i64 0] (rs H G)
#guard stubNo "P521Point.Double" 3 [qA, qB, qC] (rs H G)
#guard stubNo "P521Point.Select" 3 [qA, qB, qC] (rs H G)
#guard stubNo "P521Point.Select" 3 [qA, qB, qC, .u64 1] (rs H G)
#guard stubNo "P521Point.Add" 3 [qA, .u64 1, qC] (rs H G)
-- A coordinate pointer to a cell that is not an Element (A's x the u64 at
-- 0); a point whose fields are not pointers (P-256's layout).
#guard stubNo "P521Point.Add" 3 [qA, qB, qC] (rs (hA (pS (0, []) (5, []) (9, [.idx 1]))) G)
#guard stubNo "P521Point.Add" 3 [qA, qB, qC] (rs (hA (ptP pA)) G)
-- `_p521B` unbound; bound to a cell that is not an Element (shadowing a
-- correct later binding); bound to a cell whose limbs are not b's.
#guard stubNo "P521Point.Add" 3 [qA, qB, qC] (rs H [("_x", 0), ("_y", 1)])
#guard stubNo "P521Point.Add" 3 [qA, qB, qC] (rs H [("_p521B", 6), ("_p521B", 4)])
#guard stubNo "P521Point.Double" 3 [qA, qB] (rs (H.set 4 (elementValue (tv 3))) G)
-- An operand limb not below p (B's x).
#guard stubNo "P521Point.Add" 3 [qA, qB, qC]
  (rs (H.set 14 (elementValue (Vector.replicate 9 0xFFFFFFFFFFFFFFFF))) G)
-- Fuel below the canonical run's, for all three functions.
#guard [0, 1, 2].all fun n =>
  stubNo "P521Point.Add" n [qA, qB, qC] (rs H G) &&
  stubNo "P521Point.Double" n [qA, qD] (rs H G) &&
  stubNo "P521Point.Select" n [qA, qB, qC, .i64 0] (rs H G)

/-! ## Soundness

  Each `PointCanon` is the canonical runs above: the canonical heap
  `canonCells .ptrs bL ops` is `lay` of the operands' points followed by the
  b cell, by `rfl`. -/

theorem pcAdd : PointCanon p521Prog "P521Point.Add" 9 bL ltp521 .ptrs shAdd addF "_p521B" 3 := by
  intro pat hpat ops c m s g hlen hk _ _
  simp only [shAdd, List.mem_cons, List.not_mem_nil, or_false] at hpat
  rcases hpat with rfl | rfl | rfl | rfl
  · obtain ⟨a, b, d, rfl⟩ := aptList3 hlen
    rcases a with q | _ <;> rcases b with P1 | _ <;> rcases d with P2 | _ <;>
      simp [pick, nth?, APt.kind, shAdd] at hk
    exact add_canon m s g q P1 P2
  · obtain ⟨a, b, rfl⟩ := aptList2 hlen
    rcases a with P1 | _ <;> rcases b with P2 | _ <;> simp [pick, nth?, APt.kind, shAdd] at hk
    exact add_alias_left_canon m s g P1 P2
  · obtain ⟨a, b, rfl⟩ := aptList2 hlen
    rcases a with P2 | _ <;> rcases b with P1 | _ <;> simp [pick, nth?, APt.kind, shAdd] at hk
    exact add_alias_right_canon m s g P1 P2
  · obtain ⟨a, rfl⟩ := aptList1 hlen
    rcases a with P | _ <;> simp [pick, nth?, APt.kind, shAdd] at hk
    exact add_alias_canon m s g P

theorem pcDouble :
    PointCanon p521Prog "P521Point.Double" 9 bL ltp521 .ptrs shDouble doubleF "_p521B" 3 := by
  intro pat hpat ops c m s g hlen hk _ _
  simp only [shDouble, List.mem_cons, List.not_mem_nil, or_false] at hpat
  rcases hpat with rfl | rfl
  · obtain ⟨a, b, rfl⟩ := aptList2 hlen
    rcases a with q | _ <;> rcases b with P | _ <;> simp [pick, nth?, APt.kind, shDouble] at hk
    exact double_canon m s g q P
  · obtain ⟨a, rfl⟩ := aptList1 hlen
    rcases a with P | _ <;> simp [pick, nth?, APt.kind, shDouble] at hk
    exact double_alias_canon m s g P

theorem pcSelect :
    PointCanon p521Prog "P521Point.Select" 9 bL ltp521 .ptrs shSelect selectF "_p521B" 3 := by
  intro pat hpat ops c m s g hlen hk hc _
  have hc' : c = 0 ∨ c = 1 := by simpa [condOk, shSelect] using hc
  simp only [shSelect, List.mem_cons, List.not_mem_nil, or_false] at hpat
  rcases hpat with rfl | rfl
  · obtain ⟨a, b, d, rfl⟩ := aptList3 hlen
    rcases a with q | _ <;> rcases b with P1 | _ <;> rcases d with P2 | _ <;>
      simp [pick, nth?, APt.kind, shSelect] at hk
    exact select_canon m s g q P1 P2 c hc'
  · obtain ⟨a, b, rfl⟩ := aptList2 hlen
    rcases a with P2 | _ <;> rcases b with P1 | _ <;> simp [pick, nth?, APt.kind, shSelect] at hk
    exact select_alias_canon m s g P1 P2 c hc'

-- Each stub's key is among the functions checked by `p521_fragPtProg`
-- (used by `decide` below, one claim per stub).
#guard p521PtNames.contains "P521Point.Add"
#guard p521PtNames.contains "P521Point.Double"
#guard p521PtNames.contains "P521Point.Select"
#guard p521PointStubs.map Prod.fst == ["P521Point.Add", "P521Point.Double", "P521Point.Select"]

/-- **The P-521 point stubs are sound from any state**: every answer one of
    them gives is the run of the function's body, `invoke p521Prog
    (callWith p521Prog n) f args st`. Each is `pointStub_sound` applied to
    the canonical runs above. -/
theorem p521PointStubs_sound : StubSound Go.Phase1.Nistec.p521Prog p521PointStubs := by
  apply stubSound_of_each
  intro f sb h
  simp only [p521PointStubs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact pointStub_sound p521_fragPtProg (by decide) pcAdd
  · exact pointStub_sound p521_fragPtProg (by decide) pcDouble
  · exact pointStub_sound p521_fragPtProg (by decide) pcSelect

/-- **The combined P-521 stub list is sound**: the field-element stubs and the
    point stubs together, the list the guards and later pieces run
    `stubbed` with. -/
theorem p521AllStubs_sound :
    StubSound Go.Phase1.Nistec.p521Prog (p521ElemStubs ++ p521PointStubs) :=
  StubSound.append p521ElemStubs_sound p521PointStubs_sound

end Go.Gate.P521PointAny
