import GoFips140Lean.Gate.P256Points
import GoFips140Lean.Gate.ElemAny
import GoFips140Lean.Compose.RelocAlloc
import GoFips140Lean.Compose.PointStub

/-! # The P-256 point functions from any state

The point stubs answer a point call from any state by moving a canonical run
into place (GoFips140Lean/Compose/RelocAlloc.lean,
GoFips140Lean/Compose/PointStub.lean). This file holds the canonical runs of
P-256, over a free store and free globals, the six P-256 point stubs, and
`p256PointStubs_sound`.

## The forms the point code uses

The guards below check that the fifteen point functions, and every function
they reach, are in the point fragment `fragPt` with the curve's `_pNNNB` as
the one package variable read, and list the functions reached. For P-256 the
kernel checks it on the literal list `p256PtNames` (`p256_fragPtProg`).

## The canonical runs over free globals

The canonical state of a call on `k` distinct operands holds them in cells
`0 … k-1` and `_p256B`'s value in cell `k`, an empty environment, no frames,
any store `s`, and the globals `gb k g`: `_p256B` bound to cell `k` in front
of any list `g` of other bindings (which may bind `_p256B` again; the first
binding is the one `global` finds). For every aliasing pattern with a `*_run`
theorem in GoFips140Lean/Gate/P256Points.lean there is a `*_canon` theorem:
from fuel 3 up the program's run returns the receiver's pointer (for
`Projective`, the pointer to the cell it makes), leaves the receiver replaced
and the other cells as they were, followed by exactly the cells the run makes
(`addCells`, `doubleCells`, `addAffineCells`, `negateCells`, transcribed from
the Go bodies), with the environment, frames, store and globals as they
were. Each is derived from `*_lit` kernel checks with the field operations
abstract, as in GoFips140Lean/Gate/P256Points.lean.

## The stubs

`p256PointStubs` gives `P256Point.Add`, `.Double`, `.Select`, `.AddAffine`,
`.Negate` and `p256AffinePoint.Projective` each a `pointStub` (inline
layout). The canonical runs give `PointCanon` for each, and
`pointStub_sound` gives `p256PointStubs_sound`. Guards check, on states with
frames below the call, cells before and after the points, points inside
array cells and other globals, that each stub answers as the body runs, and
that it declines when the receiver is the b cell, points overlap, the
pattern has no canonical run, the condition is not 0 or 1, the arguments
have the wrong number or type, `_p256B` is unbound or not b, a limb is not
below p, or the fuel is below 3.
-/

set_option autoImplicit false

namespace Go.Gate.P256PointAny

open Go Go.Compose Go.Arith Go.Spec Go.Gate.P256Points Go.Gate.P256Any
open Go.Phase1.Nistec (p256Prog)
open Go.Phase1.NistecFiat (elementValue)

/-! ## The forms the point code uses -/

/-- The functions a statement calls. -/
partial def calleesS : GoStmt → List String
  | .call f _ => [f]
  | .callTo _ f _ => [f]
  | .forCount _ _ body => body.flatMap calleesS
  | .forRange _ _ _ body => body.flatMap calleesS
  | .ifElse _ t e => t.flatMap calleesS ++ e.flatMap calleesS
  | .forCond _ body => body.flatMap calleesS
  | _ => []

/-- `l` with each repeat after the first left out. -/
def dedup (l : List String) : List String :=
  l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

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

/-- `fs` with every function they call, stubbed or not, repeated up to `k`
    times. -/
def reachAll (prog : Program) (fs : List String) : Nat → List String
  | 0 => fs
  | k + 1 =>
    let more := fs.flatMap fun f => match prog.lookup f with
      | some fn => fn.body.flatMap calleesS
      | none => []
    let fs' := dedup (fs ++ more)
    if fs'.length == fs.length then fs else reachAll prog fs' k

/-- Each curve's package variable for b. -/
def bNames : List String := ["_p256B", "_p224B", "_p384B", "_p521B"]

-- Every function the fifteen reach, the field-stubbed Element methods and
-- the fiat code under them included, is in the program and in the point
-- fragment `fragPt` (GoFips140Lean/Compose/RelocAlloc.lean) for its curve's
-- b, and so reads no package variable but that one: with any other curve's
-- b the check fails.
#guard reachAll Phase1.Nistec.p256Prog (fifteen.head!.2) 30 ==
  [ "P256Point.Add", "P256Point.Double", "P256Point.Select", "P256Point.AddAffine",
    "P256Point.Negate", "p256AffinePoint.Projective", "P256Element.Mul", "P256Element.Add",
    "P256Element.Sub", "p256B", "P256Element.Set", "P256Element.Square", "P256Element.Select",
    "P256Element.One", "p256Mul", "p256Add", "p256Sub", "p256Square", "p256Selectznz",
    "p256SetOne", "p256CmovznzU64" ]
#guard (fifteen.zip bNames).all fun ((prog, fs), b) => fragPtProg prog b (reachAll prog fs 30)
#guard (fifteen.zip bNames).all fun ((prog, fs), b) =>
  bNames.all fun b' => b' == b || !fragPtProg prog b' (reachAll prog fs 30)

/-! ## The functions the point code reaches, as a literal list

  `p256PtNames` is the closure computed above, written out; the kernel
  checks that every one of them is in `p256Prog` and in the point fragment
  for `_p256B`. -/

/-- Every function the six P-256 point functions reach, stubbed or not. -/
def p256PtNames : List String :=
  [ "P256Point.Add", "P256Point.Double", "P256Point.Select", "P256Point.AddAffine",
    "P256Point.Negate", "p256AffinePoint.Projective", "P256Element.Mul", "P256Element.Add",
    "P256Element.Sub", "p256B", "P256Element.Set", "P256Element.Square", "P256Element.Select",
    "P256Element.One", "p256Mul", "p256Add", "p256Sub", "p256Square", "p256Selectznz",
    "p256SetOne", "p256CmovznzU64" ]

#guard reachAll p256Prog (fifteen.head!.2) 30 == p256PtNames
#guard fragPtProg p256Prog "_p256B" p256PtNames

set_option maxRecDepth 100000 in
kernel_rfl p256_fragPtProg_eq : fragPtProg p256Prog "_p256B" p256PtNames = true

theorem p256_fragPtProg : FragPtProg p256Prog "_p256B" p256PtNames :=
  FragPtProg.of_check p256_fragPtProg_eq

/-! ## The cells each function makes

  Transcribed from the Go bodies (p256.go): each temporary `new(E)` makes
  one cell, in the order the body makes them; the lists give each cell's
  value when the function returns, at the field operations `Fm`, `Fa`, `Fs`
  (and `Fq`). -/

/-- The cells `q.Add(p1, p2)` makes: `t0, t1, t2, t3, t4, x3, y3, z3`. -/
def addCellsF (Fm Fa Fs : V → V → V) (P1 P2 : MPoint 4) : List V :=
  let t0 := Fm P1.x P2.x
  let t1 := Fm P1.y P2.y
  let t2 := Fm P1.z P2.z
  let t3 := Fa P1.x P1.y
  let t4 := Fa P2.x P2.y
  let t3 := Fm t3 t4
  let t4 := Fa t0 t1
  let t3 := Fs t3 t4
  let t4 := Fa P1.y P1.z
  let x3 := Fa P2.y P2.z
  let t4 := Fm t4 x3
  let x3 := Fa t1 t2
  let t4 := Fs t4 x3
  let x3 := Fa P1.x P1.z
  let y3 := Fa P2.x P2.z
  let x3 := Fm x3 y3
  let y3 := Fa t0 t2
  let y3 := Fs x3 y3
  let z3 := Fm bL t2
  let x3 := Fs y3 z3
  let z3 := Fa x3 x3
  let x3 := Fa x3 z3
  let z3 := Fs t1 x3
  let x3 := Fa t1 x3
  let y3 := Fm bL y3
  let t1 := Fa t2 t2
  let t2 := Fa t1 t2
  let y3 := Fs y3 t2
  let y3 := Fs y3 t0
  let t1 := Fa y3 y3
  let y3 := Fa t1 y3
  let t1 := Fa t0 t0
  let t0 := Fa t1 t0
  let t0 := Fs t0 t2
  let t1 := Fm t4 y3
  let t2 := Fm t0 y3
  let y3 := Fm x3 z3
  let y3 := Fa y3 t2
  let x3 := Fm t3 x3
  let x3 := Fs x3 t1
  let z3 := Fm t4 z3
  let t1 := Fm t3 t0
  let z3 := Fa z3 t1
  [t0, t1, t2, t3, t4, x3, y3, z3]

/-- The cells `Add` makes, at the real field operations. -/
def addCells (P1 P2 : MPoint 4) : List V := addCellsF fmul fadd fsub P1 P2

/-- The cells `q.Double(p)` makes: `t0, t1, t2, t3, z3, y3, x3`. -/
def doubleCellsF (Fm Fa Fs : V → V → V) (Fq : V → V) (P : MPoint 4) : List V :=
  let t0 := Fq P.x
  let t1 := Fq P.y
  let t2 := Fq P.z
  let t3 := Fm P.x P.y
  let t3 := Fa t3 t3
  let z3 := Fm P.x P.z
  let z3 := Fa z3 z3
  let y3 := Fm bL t2
  let y3 := Fs y3 z3
  let x3 := Fa y3 y3
  let y3 := Fa x3 y3
  let x3 := Fs t1 y3
  let y3 := Fa t1 y3
  let y3 := Fm x3 y3
  let x3 := Fm x3 t3
  let t3 := Fa t2 t2
  let t2 := Fa t2 t3
  let z3 := Fm bL z3
  let z3 := Fs z3 t2
  let z3 := Fs z3 t0
  let t3 := Fa z3 z3
  let z3 := Fa z3 t3
  let t3 := Fa t0 t0
  let t0 := Fa t3 t0
  let t0 := Fs t0 t2
  let t0 := Fm t0 z3
  let y3 := Fa y3 t0
  let t0 := Fm P.y P.z
  let t0 := Fa t0 t0
  let z3 := Fm t0 z3
  let x3 := Fs x3 z3
  let z3 := Fm t0 t1
  let z3 := Fa z3 z3
  let z3 := Fa z3 z3
  [t0, t1, t2, t3, z3, y3, x3]

/-- The cells `Double` makes, at the real field operations. -/
def doubleCells (P : MPoint 4) : List V := doubleCellsF fmul fadd fsub fsq P

/-- The cells `q.AddAffine(p1, a, inf)` makes: `t0, t1, t3, t4, y3, z3, x3,
    t2` (the same for both conditions). -/
def addAffineCellsF (Fm Fa Fs : V → V → V) (P : MPoint 4) (A : MAffine 4) : List V :=
  let t0 := Fm P.x A.x
  let t1 := Fm P.y A.y
  let t3 := Fa A.x A.y
  let t4 := Fa P.x P.y
  let t3 := Fm t3 t4
  let t4 := Fa t0 t1
  let t3 := Fs t3 t4
  let t4 := Fm A.y P.z
  let t4 := Fa t4 P.y
  let y3 := Fm A.x P.z
  let y3 := Fa y3 P.x
  let z3 := Fm bL P.z
  let x3 := Fs y3 z3
  let z3 := Fa x3 x3
  let x3 := Fa x3 z3
  let z3 := Fs t1 x3
  let x3 := Fa t1 x3
  let y3 := Fm bL y3
  let t1 := Fa P.z P.z
  let t2 := Fa t1 P.z
  let y3 := Fs y3 t2
  let y3 := Fs y3 t0
  let t1 := Fa y3 y3
  let y3 := Fa t1 y3
  let t1 := Fa t0 t0
  let t0 := Fa t1 t0
  let t0 := Fs t0 t2
  let t1 := Fm t4 y3
  let t2 := Fm t0 y3
  let y3 := Fm x3 z3
  let y3 := Fa y3 t2
  let x3 := Fm t3 x3
  let x3 := Fs x3 t1
  let z3 := Fm t4 z3
  let t1 := Fm t3 t0
  let z3 := Fa z3 t1
  [t0, t1, t3, t4, y3, z3, x3, t2]

/-- The cells `AddAffine` makes, at the real field operations. -/
def addAffineCells (P : MPoint 4) (A : MAffine 4) : List V := addAffineCellsF fmul fadd fsub P A

/-- The cell `p.Negate(c)` makes: `negY`, which holds `0 - y` (for both
    conditions). -/
def negateCellsF (Fs : V → V → V) (P : MPoint 4) : List V := [Fs c256.zeroLimbs P.y]

/-- The cell `Negate` makes, at the real `Sub`. -/
def negateCells (P : MPoint 4) : List V := negateCellsF fsub P

/-! ## The canonical runs over free globals

  The canonical state of a call on `k` distinct operands holds them in cells
  `0 … k-1` and `_p256B`'s value in cell `k`; its globals are `gb k g`,
  `_p256B` bound to cell `k` in front of any list `g` (which may bind
  `_p256B` again). Each `*_lit` is one `kernel_rfl` over all limbs, the fuel,
  the store and `g`, with the field operations abstract where the run calls
  `Mul`, `Square`, `Add` or `Sub` (as in GoFips140Lean/Gate/P256Points.lean)
  and the condition fixed at 0 or at 1. The run returns the receiver's
  pointer (for `Projective`, the cell it makes) and leaves exactly the cells
  it started with, the receiver replaced, followed by exactly the cells it
  makes, with the environment, frames, store and globals as they were.
  `*_canon` is the run of the program itself (`callWith`): the field stubs
  are taken out by `stubbed_eq` and `p256ElemStubs_sound`. -/

/-- The canonical globals: `_p256B` bound to cell `k`, in front of `g`. -/
def gb (k : Nat) (g : List (String × Nat)) : List (String × Nat) := ("_p256B", k) :: g

/-- What the guards compare (`Store` has no `==`): the returned value, the
    whole heap, an empty environment, no frames, and the globals. -/
def runIs (r : Except GoPanic (Option GoValue × State)) (ret : GoValue) (cells : List GoValue)
    (G : List (String × Nat)) : Bool :=
  match r with
  | .ok (some v, st) =>
    v == ret && st.heap == cells && st.env == [] && st.frames == [] && st.globals == G
  | _ => false

/-- Concrete limbs for the guards. -/
private def tv (k : UInt64) : V := #v[k, k + 1, k + 2, k + 3]

/-- A concrete point for the guards. -/
private def tp (k : UInt64) : MPoint 4 := ⟨tv k, tv (k + 4), tv (k + 8)⟩

/-- A concrete affine point for the guards. -/
private def ta (k : UInt64) : MAffine 4 := ⟨tv k, tv (k + 4)⟩

/-- An empty store for the guards. -/
private def s0 : Store := (Phase1.Nistec.opsState []).store

/-- Globals for the guards: unrelated bindings, one of them a second binding
    of `_p256B` to another cell. -/
private def g0 : List (String × Nat) := [("_x", 7), ("_p256B", 1), ("_y", 0)]

/-- The field stubs of the `*_lit` checks, at the real operations. -/
private abbrev sF : List (String × Stub) := stubsF (eta2 fmul) (eta1 fsq) (eta2 fadd) (eta2 fsub)

/-- The real run, every field call running its fiat body. -/
private abbrev realRun (m : Nat) (f : String) (args : List GoValue) (st : State) :
    Except GoPanic (Option GoValue × State) :=
  invoke p256Prog (callWith p256Prog (m + 3)) f args st

/-! ### `Add`: `q.Add(p1, p2)`, `q.Add(q, q)`, `q.Add(q, p2)` -/

#guard [0, 4].all fun m =>
  runIs (realRun m "P256Point.Add" [.hptr 0 [], .hptr 1 [], .hptr 2 []]
      (cstate s0 (gb 3 g0) [ptP (tp 1), ptP (tp 13), ptP (tp 25), bVal]))
    (.hptr 0 [])
    ([ptP (addL (tp 13) (tp 25)), ptP (tp 13), ptP (tp 25), bVal] ++
      (addCells (tp 13) (tp 25)).map elementValue) (gb 3 g0)
-- Below the canonical fuel the field stubs decline and the run differs.
#guard !runIs (invoke p256Prog (stubbed p256Prog p256ElemStubs 2) "P256Point.Add"
      [.hptr 0 [], .hptr 1 [], .hptr 2 []]
      (cstate s0 (gb 3 g0) [ptP (tp 1), ptP (tp 13), ptP (tp 25), bVal]))
    (.hptr 0 [])
    ([ptP (addL (tp 13) (tp 25)), ptP (tp 13), ptP (tp 25), bVal] ++
      (addCells (tp 13) (tp 25)).map elementValue) (gb 3 g0)
#guard [0, 4].all fun m =>
  runIs (invoke p256Prog (stubbed p256Prog sF (m + 3)) "P256Point.Add"
      [.hptr 0 [], .hptr 1 [], .hptr 2 []]
      (cstate s0 (gb 3 g0) [ptP (etaP (tp 1)), ptP (etaP (tp 13)), ptP (etaP (tp 25)), bVal]))
    (.hptr 0 [])
    ([ptP (addLF (eta2 fmul) (eta2 fadd) (eta2 fsub) (etaP (tp 13)) (etaP (tp 25))),
      ptP (etaP (tp 13)), ptP (etaP (tp 25)), bVal] ++
      (addCellsF (eta2 fmul) (eta2 fadd) (eta2 fsub) (etaP (tp 13)) (etaP (tp 25))).map elementValue)
    (gb 3 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl add_canon_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (m : Nat) (s : Store)
    (g : List (String × Nat)) (q P1 P2 : MPoint 4),
    invoke p256Prog (stubbed p256Prog (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) (m + 3))
      "P256Point.Add" [.hptr 0 [], .hptr 1 [], .hptr 2 []]
      (cstate s (gb 3 g) [ptP (etaP q), ptP (etaP P1), ptP (etaP P2), bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 3 g)
      ([ptP (addLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P1) (etaP P2)), ptP (etaP P1), ptP (etaP P2), bVal] ++
        (addCellsF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P1) (etaP P2)).map elementValue))

/-- **`q.Add(p1, p2)` from the canonical state, free globals.** For any
    limbs, any fuel from 3 up, any store `s` and any globals `g` after
    `_p256B`'s binding to cell 3: the run returns the pointer to cell 0,
    leaves Algorithm 4 there and the other three cells as they were, then
    exactly the eight cells it made, with the environment, frames, store and
    globals as they were. -/
theorem add_canon (m : Nat) (s : Store) (g : List (String × Nat)) (q P1 P2 : MPoint 4) :
    invoke p256Prog (callWith p256Prog (m + 3)) "P256Point.Add" [.hptr 0 [], .hptr 1 [], .hptr 2 []]
      (cstate s (gb 3 g) [ptP q, ptP P1, ptP P2, bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 3 g)
      ([ptP (addL P1 P2), ptP P1, ptP P2, bVal] ++ (addCells P1 P2).map elementValue)) := by
  rw [← stubbed_eq p256ElemStubs_sound, p256ElemStubs_eq]
  have h := add_canon_lit fmul fsq fadd fsub m s g q P1 P2
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

#guard runIs (realRun 0 "P256Point.Add" [.hptr 0 [], .hptr 0 [], .hptr 0 []]
      (cstate s0 (gb 1 g0) [ptP (tp 13), bVal]))
    (.hptr 0 []) ([ptP (addL (tp 13) (tp 13)), bVal] ++ (addCells (tp 13) (tp 13)).map elementValue)
    (gb 1 g0)
#guard [0, 4].all fun m =>
  runIs (invoke p256Prog (stubbed p256Prog sF (m + 3)) "P256Point.Add"
      [.hptr 0 [], .hptr 0 [], .hptr 0 []] (cstate s0 (gb 1 g0) [ptP (etaP (tp 13)), bVal]))
    (.hptr 0 [])
    ([ptP (addLF (eta2 fmul) (eta2 fadd) (eta2 fsub) (etaP (tp 13)) (etaP (tp 13))), bVal] ++
      (addCellsF (eta2 fmul) (eta2 fadd) (eta2 fsub) (etaP (tp 13)) (etaP (tp 13))).map elementValue)
    (gb 1 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl add_alias_canon_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (m : Nat)
    (s : Store) (g : List (String × Nat)) (P : MPoint 4),
    invoke p256Prog (stubbed p256Prog (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) (m + 3))
      "P256Point.Add" [.hptr 0 [], .hptr 0 [], .hptr 0 []] (cstate s (gb 1 g) [ptP (etaP P), bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 1 g)
      ([ptP (addLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P) (etaP P)), bVal] ++
        (addCellsF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P) (etaP P)).map elementValue))

/-- `q.Add(q, q)` from the canonical state, free globals. -/
theorem add_alias_canon (m : Nat) (s : Store) (g : List (String × Nat)) (P : MPoint 4) :
    invoke p256Prog (callWith p256Prog (m + 3)) "P256Point.Add" [.hptr 0 [], .hptr 0 [], .hptr 0 []]
      (cstate s (gb 1 g) [ptP P, bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 1 g)
      ([ptP (addL P P), bVal] ++ (addCells P P).map elementValue)) := by
  rw [← stubbed_eq p256ElemStubs_sound, p256ElemStubs_eq]
  have h := add_alias_canon_lit fmul fsq fadd fsub m s g P
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

#guard runIs (realRun 0 "P256Point.Add" [.hptr 0 [], .hptr 0 [], .hptr 1 []]
      (cstate s0 (gb 2 g0) [ptP (tp 13), ptP (tp 25), bVal]))
    (.hptr 0 [])
    ([ptP (addL (tp 13) (tp 25)), ptP (tp 25), bVal] ++ (addCells (tp 13) (tp 25)).map elementValue)
    (gb 2 g0)
#guard [0, 4].all fun m =>
  runIs (invoke p256Prog (stubbed p256Prog sF (m + 3)) "P256Point.Add"
      [.hptr 0 [], .hptr 0 [], .hptr 1 []]
      (cstate s0 (gb 2 g0) [ptP (etaP (tp 13)), ptP (etaP (tp 25)), bVal]))
    (.hptr 0 [])
    ([ptP (addLF (eta2 fmul) (eta2 fadd) (eta2 fsub) (etaP (tp 13)) (etaP (tp 25))),
      ptP (etaP (tp 25)), bVal] ++
      (addCellsF (eta2 fmul) (eta2 fadd) (eta2 fsub) (etaP (tp 13)) (etaP (tp 25))).map elementValue)
    (gb 2 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl add_alias_left_canon_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (m : Nat)
    (s : Store) (g : List (String × Nat)) (P1 P2 : MPoint 4),
    invoke p256Prog (stubbed p256Prog (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) (m + 3))
      "P256Point.Add" [.hptr 0 [], .hptr 0 [], .hptr 1 []]
      (cstate s (gb 2 g) [ptP (etaP P1), ptP (etaP P2), bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 2 g)
      ([ptP (addLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P1) (etaP P2)), ptP (etaP P2), bVal] ++
        (addCellsF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P1) (etaP P2)).map elementValue))

/-- `q.Add(q, p2)` from the canonical state, free globals. -/
theorem add_alias_left_canon (m : Nat) (s : Store) (g : List (String × Nat)) (P1 P2 : MPoint 4) :
    invoke p256Prog (callWith p256Prog (m + 3)) "P256Point.Add" [.hptr 0 [], .hptr 0 [], .hptr 1 []]
      (cstate s (gb 2 g) [ptP P1, ptP P2, bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 2 g)
      ([ptP (addL P1 P2), ptP P2, bVal] ++ (addCells P1 P2).map elementValue)) := by
  rw [← stubbed_eq p256ElemStubs_sound, p256ElemStubs_eq]
  have h := add_alias_left_canon_lit fmul fsq fadd fsub m s g P1 P2
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-! ### `Double`: `q.Double(p)`, `q.Double(q)` -/

#guard runIs (realRun 0 "P256Point.Double" [.hptr 0 [], .hptr 1 []]
      (cstate s0 (gb 2 g0) [ptP (tp 1), ptP (tp 13), bVal]))
    (.hptr 0 []) ([ptP (doubleL (tp 13)), ptP (tp 13), bVal] ++ (doubleCells (tp 13)).map elementValue)
    (gb 2 g0)
#guard [0, 4].all fun m =>
  runIs (invoke p256Prog (stubbed p256Prog sF (m + 3)) "P256Point.Double"
      [.hptr 0 [], .hptr 1 []] (cstate s0 (gb 2 g0) [ptP (etaP (tp 1)), ptP (etaP (tp 13)), bVal]))
    (.hptr 0 [])
    ([ptP (doubleLF (eta2 fmul) (eta2 fadd) (eta2 fsub) (eta1 fsq) (etaP (tp 13))),
      ptP (etaP (tp 13)), bVal] ++
      (doubleCellsF (eta2 fmul) (eta2 fadd) (eta2 fsub) (eta1 fsq) (etaP (tp 13))).map elementValue)
    (gb 2 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl double_canon_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (m : Nat)
    (s : Store) (g : List (String × Nat)) (q P : MPoint 4),
    invoke p256Prog (stubbed p256Prog (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) (m + 3))
      "P256Point.Double" [.hptr 0 [], .hptr 1 []]
      (cstate s (gb 2 g) [ptP (etaP q), ptP (etaP P), bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 2 g)
      ([ptP (doubleLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (eta1 Fq) (etaP P)), ptP (etaP P), bVal] ++
        (doubleCellsF (eta2 Fm) (eta2 Fa) (eta2 Fs) (eta1 Fq) (etaP P)).map elementValue))

/-- `q.Double(p)` from the canonical state, free globals. -/
theorem double_canon (m : Nat) (s : Store) (g : List (String × Nat)) (q P : MPoint 4) :
    invoke p256Prog (callWith p256Prog (m + 3)) "P256Point.Double" [.hptr 0 [], .hptr 1 []]
      (cstate s (gb 2 g) [ptP q, ptP P, bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 2 g)
      ([ptP (doubleL P), ptP P, bVal] ++ (doubleCells P).map elementValue)) := by
  rw [← stubbed_eq p256ElemStubs_sound, p256ElemStubs_eq]
  have h := double_canon_lit fmul fsq fadd fsub m s g q P
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

#guard runIs (realRun 0 "P256Point.Double" [.hptr 0 [], .hptr 0 []]
      (cstate s0 (gb 1 g0) [ptP (tp 13), bVal]))
    (.hptr 0 []) ([ptP (doubleL (tp 13)), bVal] ++ (doubleCells (tp 13)).map elementValue) (gb 1 g0)
#guard [0, 4].all fun m =>
  runIs (invoke p256Prog (stubbed p256Prog sF (m + 3)) "P256Point.Double"
      [.hptr 0 [], .hptr 0 []] (cstate s0 (gb 1 g0) [ptP (etaP (tp 13)), bVal]))
    (.hptr 0 [])
    ([ptP (doubleLF (eta2 fmul) (eta2 fadd) (eta2 fsub) (eta1 fsq) (etaP (tp 13))), bVal] ++
      (doubleCellsF (eta2 fmul) (eta2 fadd) (eta2 fsub) (eta1 fsq) (etaP (tp 13))).map elementValue)
    (gb 1 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl double_alias_canon_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (m : Nat)
    (s : Store) (g : List (String × Nat)) (P : MPoint 4),
    invoke p256Prog (stubbed p256Prog (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) (m + 3))
      "P256Point.Double" [.hptr 0 [], .hptr 0 []] (cstate s (gb 1 g) [ptP (etaP P), bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 1 g)
      ([ptP (doubleLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (eta1 Fq) (etaP P)), bVal] ++
        (doubleCellsF (eta2 Fm) (eta2 Fa) (eta2 Fs) (eta1 Fq) (etaP P)).map elementValue))

/-- `q.Double(q)` from the canonical state, free globals. -/
theorem double_alias_canon (m : Nat) (s : Store) (g : List (String × Nat)) (P : MPoint 4) :
    invoke p256Prog (callWith p256Prog (m + 3)) "P256Point.Double" [.hptr 0 [], .hptr 0 []]
      (cstate s (gb 1 g) [ptP P, bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 1 g)
      ([ptP (doubleL P), bVal] ++ (doubleCells P).map elementValue)) := by
  rw [← stubbed_eq p256ElemStubs_sound, p256ElemStubs_eq]
  have h := double_alias_canon_lit fmul fsq fadd fsub m s g P
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-! ### `Select`: `q.Select(p1, p2, c)`, `p.Select(p1, p, c)`

  `Select` makes no cell. Its `Select` stub computes `modSelect c` itself,
  so each condition has its own check. -/

#guard [(0 : Int64), 1].all fun c =>
  runIs (realRun 0 "P256Point.Select" [.hptr 0 [], .hptr 1 [], .hptr 2 [], .i64 c]
      (cstate s0 (gb 3 g0) [ptP (tp 1), ptP (tp 13), ptP (tp 25), bVal]))
    (.hptr 0 []) [ptP (if c = 1 then tp 13 else tp 25), ptP (tp 13), ptP (tp 25), bVal] (gb 3 g0)
#guard [0, 4].all fun m =>
  runIs (invoke p256Prog (stubbed p256Prog p256ElemStubs (m + 3)) "P256Point.Select"
      [.hptr 0 [], .hptr 1 [], .hptr 2 [], .i64 0]
      (cstate s0 (gb 3 g0) [ptP (etaP (tp 1)), ptP (etaP (tp 13)), ptP (etaP (tp 25)), bVal]))
    (.hptr 0 [])
    [ptP (selP 0 (etaP (tp 13)) (etaP (tp 25))), ptP (etaP (tp 13)), ptP (etaP (tp 25)), bVal]
    (gb 3 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select0_canon_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (q P1 P2 : MPoint 4),
    invoke p256Prog (stubbed p256Prog p256ElemStubs (m + 3)) "P256Point.Select"
      [.hptr 0 [], .hptr 1 [], .hptr 2 [], .i64 0]
      (cstate s (gb 3 g) [ptP (etaP q), ptP (etaP P1), ptP (etaP P2), bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 3 g)
      [ptP (selP 0 (etaP P1) (etaP P2)), ptP (etaP P1), ptP (etaP P2), bVal])

#guard [0, 4].all fun m =>
  runIs (invoke p256Prog (stubbed p256Prog p256ElemStubs (m + 3)) "P256Point.Select"
      [.hptr 0 [], .hptr 1 [], .hptr 2 [], .i64 1]
      (cstate s0 (gb 3 g0) [ptP (etaP (tp 1)), ptP (etaP (tp 13)), ptP (etaP (tp 25)), bVal]))
    (.hptr 0 [])
    [ptP (selP 1 (etaP (tp 13)) (etaP (tp 25))), ptP (etaP (tp 13)), ptP (etaP (tp 25)), bVal]
    (gb 3 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select1_canon_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (q P1 P2 : MPoint 4),
    invoke p256Prog (stubbed p256Prog p256ElemStubs (m + 3)) "P256Point.Select"
      [.hptr 0 [], .hptr 1 [], .hptr 2 [], .i64 1]
      (cstate s (gb 3 g) [ptP (etaP q), ptP (etaP P1), ptP (etaP P2), bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 3 g)
      [ptP (selP 1 (etaP P1) (etaP P2)), ptP (etaP P1), ptP (etaP P2), bVal])

-- The condition 0 is not 1 (used by `decide` below).
#guard (0 : Int64) != 1

/-- `q.Select(p1, p2, c)`, c ∈ {0, 1}, from the canonical state, free
    globals. -/
theorem select_canon (m : Nat) (s : Store) (g : List (String × Nat)) (q P1 P2 : MPoint 4) (c : Int64)
    (hc : c = 0 ∨ c = 1) :
    invoke p256Prog (callWith p256Prog (m + 3)) "P256Point.Select"
      [.hptr 0 [], .hptr 1 [], .hptr 2 [], .i64 c] (cstate s (gb 3 g) [ptP q, ptP P1, ptP P2, bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 3 g)
      [ptP (if c = 1 then P1 else P2), ptP P1, ptP P2, bVal]) := by
  rw [← stubbed_eq p256ElemStubs_sound]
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
  runIs (realRun 0 "P256Point.Select" [.hptr 0 [], .hptr 1 [], .hptr 0 [], .i64 c]
      (cstate s0 (gb 2 g0) [ptP (tp 25), ptP (tp 13), bVal]))
    (.hptr 0 []) [ptP (if c = 1 then tp 13 else tp 25), ptP (tp 13), bVal] (gb 2 g0)
#guard [0, 4].all fun m =>
  runIs (invoke p256Prog (stubbed p256Prog p256ElemStubs (m + 3)) "P256Point.Select"
      [.hptr 0 [], .hptr 1 [], .hptr 0 [], .i64 0]
      (cstate s0 (gb 2 g0) [ptP (etaP (tp 25)), ptP (etaP (tp 13)), bVal]))
    (.hptr 0 []) [ptP (selP 0 (etaP (tp 13)) (etaP (tp 25))), ptP (etaP (tp 13)), bVal]
    (gb 2 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select_alias0_canon_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (P1 P2 : MPoint 4),
    invoke p256Prog (stubbed p256Prog p256ElemStubs (m + 3)) "P256Point.Select"
      [.hptr 0 [], .hptr 1 [], .hptr 0 [], .i64 0]
      (cstate s (gb 2 g) [ptP (etaP P2), ptP (etaP P1), bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 2 g) [ptP (selP 0 (etaP P1) (etaP P2)), ptP (etaP P1), bVal])

#guard [0, 4].all fun m =>
  runIs (invoke p256Prog (stubbed p256Prog p256ElemStubs (m + 3)) "P256Point.Select"
      [.hptr 0 [], .hptr 1 [], .hptr 0 [], .i64 1]
      (cstate s0 (gb 2 g0) [ptP (etaP (tp 25)), ptP (etaP (tp 13)), bVal]))
    (.hptr 0 []) [ptP (selP 1 (etaP (tp 13)) (etaP (tp 25))), ptP (etaP (tp 13)), bVal]
    (gb 2 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select_alias1_canon_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (P1 P2 : MPoint 4),
    invoke p256Prog (stubbed p256Prog p256ElemStubs (m + 3)) "P256Point.Select"
      [.hptr 0 [], .hptr 1 [], .hptr 0 [], .i64 1]
      (cstate s (gb 2 g) [ptP (etaP P2), ptP (etaP P1), bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 2 g) [ptP (selP 1 (etaP P1) (etaP P2)), ptP (etaP P1), bVal])

-- The condition 0 is not 1 (used by `decide` below).
#guard (0 : Int64) != 1

/-- `p.Select(p1, p, c)`, c ∈ {0, 1}, from the canonical state, free
    globals: operand 0 is the receiver and `p2`, operand 1 is `p1`. -/
theorem select_alias_canon (m : Nat) (s : Store) (g : List (String × Nat)) (P1 P2 : MPoint 4)
    (c : Int64) (hc : c = 0 ∨ c = 1) :
    invoke p256Prog (callWith p256Prog (m + 3)) "P256Point.Select"
      [.hptr 0 [], .hptr 1 [], .hptr 0 [], .i64 c] (cstate s (gb 2 g) [ptP P2, ptP P1, bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 2 g) [ptP (if c = 1 then P1 else P2), ptP P1, bVal]) := by
  rw [← stubbed_eq p256ElemStubs_sound]
  rcases hc with rfl | rfl
  · have h := select_alias0_canon_lit m s g P1 P2
    simp only [etaP_eq, selP_zero] at h
    rw [ite_eq_right (by decide)]
    exact h
  · have h := select_alias1_canon_lit m s g P1 P2
    simp only [etaP_eq, selP_one] at h
    rw [ite_eq_left rfl]
    exact h

/-! ### `Negate`: `p.Negate(c)` -/

#guard [(0 : Int64), 1].all fun c =>
  runIs (realRun 0 "P256Point.Negate" [.hptr 0 [], .i64 c] (cstate s0 (gb 1 g0) [ptP (tp 1), bVal]))
    (.hptr 0 [])
    ([ptP (if c = 1 then ⟨(tp 1).x, fsub c256.zeroLimbs (tp 1).y, (tp 1).z⟩ else tp 1), bVal] ++
      (negateCells (tp 1)).map elementValue) (gb 1 g0)
#guard [0, 4].all fun m =>
  runIs (invoke p256Prog (stubbed p256Prog sF (m + 3)) "P256Point.Negate" [.hptr 0 [], .i64 0]
      (cstate s0 (gb 1 g0) [ptP (etaP (tp 1)), bVal]))
    (.hptr 0 [])
    ([ptP (negPF 0 (eta2 fsub) (etaP (tp 1))), bVal] ++
      (negateCellsF (eta2 fsub) (etaP (tp 1))).map elementValue) (gb 1 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl negate0_canon_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (m : Nat)
    (s : Store) (g : List (String × Nat)) (P : MPoint 4),
    invoke p256Prog (stubbed p256Prog (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) (m + 3))
      "P256Point.Negate" [.hptr 0 [], .i64 0] (cstate s (gb 1 g) [ptP (etaP P), bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 1 g)
      ([ptP (negPF 0 (eta2 Fs) (etaP P)), bVal] ++ (negateCellsF (eta2 Fs) (etaP P)).map elementValue))

#guard [0, 4].all fun m =>
  runIs (invoke p256Prog (stubbed p256Prog sF (m + 3)) "P256Point.Negate" [.hptr 0 [], .i64 1]
      (cstate s0 (gb 1 g0) [ptP (etaP (tp 1)), bVal]))
    (.hptr 0 [])
    ([ptP (negPF 1 (eta2 fsub) (etaP (tp 1))), bVal] ++
      (negateCellsF (eta2 fsub) (etaP (tp 1))).map elementValue) (gb 1 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl negate1_canon_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (m : Nat)
    (s : Store) (g : List (String × Nat)) (P : MPoint 4),
    invoke p256Prog (stubbed p256Prog (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) (m + 3))
      "P256Point.Negate" [.hptr 0 [], .i64 1] (cstate s (gb 1 g) [ptP (etaP P), bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 1 g)
      ([ptP (negPF 1 (eta2 Fs) (etaP P)), bVal] ++ (negateCellsF (eta2 Fs) (etaP P)).map elementValue))

-- The condition 0 is not 1 (used by `decide` below).
#guard (0 : Int64) != 1

/-- `p.Negate(c)`, c ∈ {0, 1}, from the canonical state, free globals: the
    cell it makes holds `0 - y` for both conditions. -/
theorem negate_canon (m : Nat) (s : Store) (g : List (String × Nat)) (P : MPoint 4) (c : Int64)
    (hc : c = 0 ∨ c = 1) :
    invoke p256Prog (callWith p256Prog (m + 3)) "P256Point.Negate" [.hptr 0 [], .i64 c]
      (cstate s (gb 1 g) [ptP P, bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 1 g)
      ([ptP (if c = 1 then ⟨P.x, fsub c256.zeroLimbs P.y, P.z⟩ else P), bVal] ++
        (negateCells P).map elementValue)) := by
  rw [← stubbed_eq p256ElemStubs_sound, p256ElemStubs_eq]
  rcases hc with rfl | rfl
  · have h := negate0_canon_lit fmul fsq fadd fsub m s g P
    simp only [etaP_eq, eta2_eq, eta1_eq, negPF_zero] at h
    rw [ite_eq_right (by decide)]
    exact h
  · have h := negate1_canon_lit fmul fsq fadd fsub m s g P
    simp only [etaP_eq, eta2_eq, eta1_eq, negPF_one] at h
    rw [ite_eq_left rfl]
    exact h

/-! ### `Projective`: `a.Projective()`

  It makes one cell, the new point, and returns a pointer to it. It makes no
  call that has a field stub, so it is checked on the program directly. -/

#guard [0, 4].all fun m =>
  runIs (realRun m "p256AffinePoint.Projective" [.hptr 0 []]
      (cstate s0 (gb 1 g0) [affA (etaA (ta 1)), bVal]))
    (.hptr 2 []) [affA (etaA (ta 1)), bVal, ptP ⟨(etaA (ta 1)).x, (etaA (ta 1)).y, c256.oneLimbs⟩]
    (gb 1 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl projective_canon_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (A : MAffine 4),
    invoke p256Prog (callWith p256Prog (m + 3)) "p256AffinePoint.Projective" [.hptr 0 []]
      (cstate s (gb 1 g) [affA (etaA A), bVal]) =
    .ok (some (.hptr 2 []), cstate s (gb 1 g)
      [affA (etaA A), bVal, ptP ⟨(etaA A).x, (etaA A).y, c256.oneLimbs⟩])

/-- `a.Projective()` from the canonical state, free globals: it returns a
    pointer to the one cell it makes, the point (x, y, `One()`). -/
theorem projective_canon (m : Nat) (s : Store) (g : List (String × Nat)) (A : MAffine 4) :
    invoke p256Prog (callWith p256Prog (m + 3)) "p256AffinePoint.Projective" [.hptr 0 []]
      (cstate s (gb 1 g) [affA A, bVal]) =
    .ok (some (.hptr 2 []), cstate s (gb 1 g) [affA A, bVal, ptP ⟨A.x, A.y, c256.oneLimbs⟩]) := by
  have h := projective_canon_lit m s g A
  simp only [etaA_eq] at h
  exact h

/-! ### `AddAffine`: `q.AddAffine(p1, a, inf)`, `p.AddAffine(p, a, inf)` -/

#guard [(0 : Int64), 1].all fun c =>
  runIs (realRun 0 "P256Point.AddAffine" [.hptr 0 [], .hptr 1 [], .hptr 2 [], .i64 c]
      (cstate s0 (gb 3 g0) [ptP (tp 1), ptP (tp 13), affA (ta 25), bVal]))
    (.hptr 0 [])
    ([ptP (if c = 1 then tp 13 else addMixedL (tp 13) (ta 25)), ptP (tp 13), affA (ta 25), bVal] ++
      (addAffineCells (tp 13) (ta 25)).map elementValue) (gb 3 g0)
#guard [0, 4].all fun m =>
  runIs (invoke p256Prog (stubbed p256Prog sF (m + 3)) "P256Point.AddAffine"
      [.hptr 0 [], .hptr 1 [], .hptr 2 [], .i64 0]
      (cstate s0 (gb 3 g0) [ptP (etaP (tp 1)), ptP (etaP (tp 13)), affA (etaA (ta 25)), bVal]))
    (.hptr 0 [])
    ([ptP (selP 0 (etaP (tp 13))
        (addMixedLF (eta2 fmul) (eta2 fadd) (eta2 fsub) (etaP (tp 13)) (etaA (ta 25)))),
      ptP (etaP (tp 13)), affA (etaA (ta 25)), bVal] ++
      (addAffineCellsF (eta2 fmul) (eta2 fadd) (eta2 fsub) (etaP (tp 13)) (etaA (ta 25))).map
        elementValue)
    (gb 3 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl addAffine0_canon_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (m : Nat)
    (s : Store) (g : List (String × Nat)) (q P : MPoint 4) (A : MAffine 4),
    invoke p256Prog (stubbed p256Prog (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) (m + 3))
      "P256Point.AddAffine" [.hptr 0 [], .hptr 1 [], .hptr 2 [], .i64 0]
      (cstate s (gb 3 g) [ptP (etaP q), ptP (etaP P), affA (etaA A), bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 3 g)
      ([ptP (selP 0 (etaP P) (addMixedLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P) (etaA A))),
        ptP (etaP P), affA (etaA A), bVal] ++
        (addAffineCellsF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P) (etaA A)).map elementValue))

#guard [0, 4].all fun m =>
  runIs (invoke p256Prog (stubbed p256Prog sF (m + 3)) "P256Point.AddAffine"
      [.hptr 0 [], .hptr 1 [], .hptr 2 [], .i64 1]
      (cstate s0 (gb 3 g0) [ptP (etaP (tp 1)), ptP (etaP (tp 13)), affA (etaA (ta 25)), bVal]))
    (.hptr 0 [])
    ([ptP (selP 1 (etaP (tp 13))
        (addMixedLF (eta2 fmul) (eta2 fadd) (eta2 fsub) (etaP (tp 13)) (etaA (ta 25)))),
      ptP (etaP (tp 13)), affA (etaA (ta 25)), bVal] ++
      (addAffineCellsF (eta2 fmul) (eta2 fadd) (eta2 fsub) (etaP (tp 13)) (etaA (ta 25))).map
        elementValue)
    (gb 3 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl addAffine1_canon_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (m : Nat)
    (s : Store) (g : List (String × Nat)) (q P : MPoint 4) (A : MAffine 4),
    invoke p256Prog (stubbed p256Prog (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) (m + 3))
      "P256Point.AddAffine" [.hptr 0 [], .hptr 1 [], .hptr 2 [], .i64 1]
      (cstate s (gb 3 g) [ptP (etaP q), ptP (etaP P), affA (etaA A), bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 3 g)
      ([ptP (selP 1 (etaP P) (addMixedLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P) (etaA A))),
        ptP (etaP P), affA (etaA A), bVal] ++
        (addAffineCellsF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P) (etaA A)).map elementValue))

-- The condition 0 is not 1 (used by `decide` below).
#guard (0 : Int64) != 1

/-- `q.AddAffine(p1, a, inf)`, inf ∈ {0, 1}, from the canonical state, free
    globals. -/
theorem addAffine_canon (m : Nat) (s : Store) (g : List (String × Nat)) (q P : MPoint 4)
    (A : MAffine 4) (inf : Int64) (hinf : inf = 0 ∨ inf = 1) :
    invoke p256Prog (callWith p256Prog (m + 3)) "P256Point.AddAffine"
      [.hptr 0 [], .hptr 1 [], .hptr 2 [], .i64 inf]
      (cstate s (gb 3 g) [ptP q, ptP P, affA A, bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 3 g)
      ([ptP (if inf = 1 then P else addMixedL P A), ptP P, affA A, bVal] ++
        (addAffineCells P A).map elementValue)) := by
  rw [← stubbed_eq p256ElemStubs_sound, p256ElemStubs_eq]
  rcases hinf with rfl | rfl
  · have h := addAffine0_canon_lit fmul fsq fadd fsub m s g q P A
    simp only [etaP_eq, etaA_eq, eta2_eq, eta1_eq, selP_zero] at h
    rw [ite_eq_right (by decide)]
    exact h
  · have h := addAffine1_canon_lit fmul fsq fadd fsub m s g q P A
    simp only [etaP_eq, etaA_eq, eta2_eq, eta1_eq, selP_one] at h
    rw [ite_eq_left rfl]
    exact h

#guard [(0 : Int64), 1].all fun c =>
  runIs (realRun 0 "P256Point.AddAffine" [.hptr 0 [], .hptr 0 [], .hptr 1 [], .i64 c]
      (cstate s0 (gb 2 g0) [ptP (tp 13), affA (ta 25), bVal]))
    (.hptr 0 [])
    ([ptP (if c = 1 then tp 13 else addMixedL (tp 13) (ta 25)), affA (ta 25), bVal] ++
      (addAffineCells (tp 13) (ta 25)).map elementValue) (gb 2 g0)
#guard [0, 4].all fun m =>
  runIs (invoke p256Prog (stubbed p256Prog sF (m + 3)) "P256Point.AddAffine"
      [.hptr 0 [], .hptr 0 [], .hptr 1 [], .i64 0]
      (cstate s0 (gb 2 g0) [ptP (etaP (tp 13)), affA (etaA (ta 25)), bVal]))
    (.hptr 0 [])
    ([ptP (selP 0 (etaP (tp 13))
        (addMixedLF (eta2 fmul) (eta2 fadd) (eta2 fsub) (etaP (tp 13)) (etaA (ta 25)))),
      affA (etaA (ta 25)), bVal] ++
      (addAffineCellsF (eta2 fmul) (eta2 fadd) (eta2 fsub) (etaP (tp 13)) (etaA (ta 25))).map
        elementValue)
    (gb 2 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl addAffine_alias0_canon_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (m : Nat)
    (s : Store) (g : List (String × Nat)) (P : MPoint 4) (A : MAffine 4),
    invoke p256Prog (stubbed p256Prog (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) (m + 3))
      "P256Point.AddAffine" [.hptr 0 [], .hptr 0 [], .hptr 1 [], .i64 0]
      (cstate s (gb 2 g) [ptP (etaP P), affA (etaA A), bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 2 g)
      ([ptP (selP 0 (etaP P) (addMixedLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P) (etaA A))),
        affA (etaA A), bVal] ++
        (addAffineCellsF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P) (etaA A)).map elementValue))

#guard [0, 4].all fun m =>
  runIs (invoke p256Prog (stubbed p256Prog sF (m + 3)) "P256Point.AddAffine"
      [.hptr 0 [], .hptr 0 [], .hptr 1 [], .i64 1]
      (cstate s0 (gb 2 g0) [ptP (etaP (tp 13)), affA (etaA (ta 25)), bVal]))
    (.hptr 0 [])
    ([ptP (selP 1 (etaP (tp 13))
        (addMixedLF (eta2 fmul) (eta2 fadd) (eta2 fsub) (etaP (tp 13)) (etaA (ta 25)))),
      affA (etaA (ta 25)), bVal] ++
      (addAffineCellsF (eta2 fmul) (eta2 fadd) (eta2 fsub) (etaP (tp 13)) (etaA (ta 25))).map
        elementValue)
    (gb 2 g0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl addAffine_alias1_canon_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (m : Nat)
    (s : Store) (g : List (String × Nat)) (P : MPoint 4) (A : MAffine 4),
    invoke p256Prog (stubbed p256Prog (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) (m + 3))
      "P256Point.AddAffine" [.hptr 0 [], .hptr 0 [], .hptr 1 [], .i64 1]
      (cstate s (gb 2 g) [ptP (etaP P), affA (etaA A), bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 2 g)
      ([ptP (selP 1 (etaP P) (addMixedLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P) (etaA A))),
        affA (etaA A), bVal] ++
        (addAffineCellsF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P) (etaA A)).map elementValue))

-- The condition 0 is not 1 (used by `decide` below).
#guard (0 : Int64) != 1

/-- `p.AddAffine(p, a, inf)`, inf ∈ {0, 1}, from the canonical state, free
    globals: operand 0 is the receiver and `p1`, operand 1 is `a`. -/
theorem addAffine_alias_canon (m : Nat) (s : Store) (g : List (String × Nat)) (P : MPoint 4)
    (A : MAffine 4) (inf : Int64) (hinf : inf = 0 ∨ inf = 1) :
    invoke p256Prog (callWith p256Prog (m + 3)) "P256Point.AddAffine"
      [.hptr 0 [], .hptr 0 [], .hptr 1 [], .i64 inf] (cstate s (gb 2 g) [ptP P, affA A, bVal]) =
    .ok (some (.hptr 0 []), cstate s (gb 2 g)
      ([ptP (if inf = 1 then P else addMixedL P A), affA A, bVal] ++
        (addAffineCells P A).map elementValue)) := by
  rw [← stubbed_eq p256ElemStubs_sound, p256ElemStubs_eq]
  rcases hinf with rfl | rfl
  · have h := addAffine_alias0_canon_lit fmul fsq fadd fsub m s g P A
    simp only [etaP_eq, etaA_eq, eta2_eq, eta1_eq, selP_zero] at h
    rw [ite_eq_right (by decide)]
    exact h
  · have h := addAffine_alias1_canon_lit fmul fsq fadd fsub m s g P A
    simp only [etaP_eq, etaA_eq, eta2_eq, eta1_eq, selP_one] at h
    rw [ite_eq_left rfl]
    exact h

/-! ## The stubs

  One `pointStub` (GoFips140Lean/Compose/PointStub.lean) per function, in
  the inline layout, with b's limbs `bL`, the package variable `_p256B`, and
  canonical fuel 3. Each answers exactly the aliasing patterns stated above,
  and only for operands whose limbs are below p (`ltp256`). -/

/-- Below p. -/
def ltp256 (v : V) : Bool := decide (val v < c256.p)

def shAdd : PointShape :=
  { kinds := [.proj, .proj, .proj], cond := false, pats := [[0, 1, 2], [0, 0, 1], [0, 0, 0]],
    lt := [1, 2] }
def shDouble : PointShape :=
  { kinds := [.proj, .proj], cond := false, pats := [[0, 1], [0, 0]], lt := [1] }
def shSelect : PointShape :=
  { kinds := [.proj, .proj, .proj], cond := true, pats := [[0, 1, 2], [0, 1, 0]], lt := [1, 2] }
def shAddAffine : PointShape :=
  { kinds := [.proj, .proj, .aff], cond := true, pats := [[0, 1, 2], [0, 0, 1]], lt := [1, 2] }
def shNegate : PointShape := { kinds := [.proj], cond := true, pats := [[0]], lt := [0] }
def shProjective : PointShape := { kinds := [.aff], cond := false, pats := [[0]], lt := [0] }

/-- `Add`'s result: Algorithm 4 in the receiver, and its eight cells. -/
def addF : List Nat → List (APt 4) → Int64 → PtOut 4
  | _, [_, .proj P1, .proj P2], _ =>
    { recv := some (.proj (addL P1 P2)), ret := none, fresh := (addCells P1 P2).map .elem }
  | _, _, _ => { recv := none, ret := none, fresh := [] }

/-- `Double`'s result: Algorithm 6 in the receiver, and its seven cells. -/
def doubleF : List Nat → List (APt 4) → Int64 → PtOut 4
  | _, [_, .proj P], _ =>
    { recv := some (.proj (doubleL P)), ret := none, fresh := (doubleCells P).map .elem }
  | _, _, _ => { recv := none, ret := none, fresh := [] }

/-- `Select`'s result: `p1` if c = 1, `p2` otherwise; no cells. -/
def selectF : List Nat → List (APt 4) → Int64 → PtOut 4
  | _, [_, .proj P1, .proj P2], c =>
    { recv := some (.proj (if c = 1 then P1 else P2)), ret := none, fresh := [] }
  | _, _, _ => { recv := none, ret := none, fresh := [] }

/-- `AddAffine`'s result: `p1` if inf = 1, Algorithm 5 otherwise; its eight
    cells. -/
def addAffineF : List Nat → List (APt 4) → Int64 → PtOut 4
  | _, [_, .proj P, .aff A], c =>
    { recv := some (.proj (if c = 1 then P else addMixedL P A)), ret := none,
      fresh := (addAffineCells P A).map .elem }
  | _, _, _ => { recv := none, ret := none, fresh := [] }

/-- `Negate`'s result: y negated if c = 1, the point otherwise; its one
    cell. -/
def negateF : List Nat → List (APt 4) → Int64 → PtOut 4
  | _, [.proj P], c =>
    { recv := some (.proj (if c = 1 then ⟨P.x, fsub c256.zeroLimbs P.y, P.z⟩ else P)), ret := none,
      fresh := (negateCells P).map .elem }
  | _, _, _ => { recv := none, ret := none, fresh := [] }

/-- `Projective`'s result: the receiver unchanged, a pointer to the one cell
    it makes, the point (x, y, `One()`). -/
def projectiveF : List Nat → List (APt 4) → Int64 → PtOut 4
  | _, [.aff A], _ =>
    { recv := none, ret := some 0, fresh := [.pt (.proj ⟨A.x, A.y, c256.oneLimbs⟩)] }
  | _, _, _ => { recv := none, ret := none, fresh := [] }

/-- **The P-256 point stubs.** -/
def p256PointStubs : List (String × Stub) :=
  [ ("P256Point.Add", pointStub 4 bL ltp256 .inline shAdd addF "_p256B" 3),
    ("P256Point.Double", pointStub 4 bL ltp256 .inline shDouble doubleF "_p256B" 3),
    ("P256Point.Select", pointStub 4 bL ltp256 .inline shSelect selectF "_p256B" 3),
    ("P256Point.AddAffine", pointStub 4 bL ltp256 .inline shAddAffine addAffineF "_p256B" 3),
    ("P256Point.Negate", pointStub 4 bL ltp256 .inline shNegate negateF "_p256B" 3),
    ("p256AffinePoint.Projective", pointStub 4 bL ltp256 .inline shProjective projectiveF "_p256B" 3) ]

/-! ## The stubs answer as the program runs, from states unlike the harness

  A state with a frame below the call and an environment; cells before,
  between and after the points; a point inside an array cell
  (`hptr 1 [idx 1]`, as a table entry); an affine point inside an array cell
  (`hptr 7 [idx 1]`); `_p256B` bound to cell 5 between other globals. For
  each answered call the guard checks that the stub answers, that its answer
  is the run of the body (`invoke … (callWith …)`), and that the program run
  with the field and point stubs equals the run without stubs. -/

/-- The result value, heap, environment, frames and globals agree (`Store`
    has no `==`). -/
def sameRun (r1 r2 : Except GoPanic (Option GoValue × State)) : Bool :=
  match r1, r2 with
  | .ok (v1, s1), .ok (v2, s2) =>
    v1 == v2 && s1.heap == s2.heap && s1.env == s2.env && s1.frames == s2.frames &&
      s1.globals == s2.globals
  | _, _ => false

/-- The stub of `f` answers the call, its answer is the body's run, and the
    program run with all the P-256 stubs is the run without them. -/
def stubOk (f : String) (n : Nat) (args : List GoValue) (st : State) : Bool :=
  match p256PointStubs.lookup f with
  | some sb =>
    match sb n args st with
    | some r =>
      sameRun r (invoke p256Prog (callWith p256Prog n) f args st) &&
        sameRun (stubbed p256Prog (p256ElemStubs ++ p256PointStubs) (n + 1) f args st)
          (callWith p256Prog (n + 1) f args st)
    | none => false
  | none => false

/-- The stub of `f` declines the call. -/
def stubNo (f : String) (n : Nat) (args : List GoValue) (st : State) : Bool :=
  match p256PointStubs.lookup f with
  | some sb => (sb n args st).isNone
  | none => false

/-- The real heap: `u64`, an array of two points, a point, an affine point,
    a point, `_p256B`'s cell, a `u64`, an array of two affine points. -/
private def H : List GoValue :=
  [.u64 99, .arr [ptP (tp 50), ptP (tp 1)], ptP (tp 13), affA (ta 37), ptP (tp 25), bVal, .u64 42,
    .arr [affA (ta 60), affA (ta 70)]]

/-- The real globals. -/
private def G : List (String × Nat) := [("_x", 0), ("_p256B", 5), ("_y", 1)]

/-- A real state: an environment, two frames below, the given heap and
    globals. -/
private def rs (h : List GoValue) (g : List (String × Nat)) : State :=
  { env := [("v", .u64 3)], store := s0, frames := [[("w", .u64 1)], []], heap := h, globals := g }

private def q1 : GoValue := .hptr 1 [.idx 1]

-- Add: distinct, receiver = p1, all three the same; fuel 3 and more.
#guard [3, 9].all fun n => stubOk "P256Point.Add" n [q1, .hptr 2 [], .hptr 4 []] (rs H G)
#guard stubOk "P256Point.Add" 3 [q1, q1, .hptr 4 []] (rs H G)
#guard stubOk "P256Point.Add" 3 [.hptr 2 [], .hptr 2 [], .hptr 2 []] (rs H G)
-- The answer: the receiver's pointer, Algorithm 4 written inside the array
-- cell, every other cell as it was, the eight made cells after the last cell.
#guard (match pointStub 4 bL ltp256 .inline shAdd addF "_p256B" 3 3 [q1, .hptr 2 [], .hptr 4 []]
      (rs H G) with
  | some (.ok (some v, st)) =>
    v == q1 && st.heap == H.set 1 (.arr [ptP (tp 50), ptP (addL (tp 13) (tp 25))]) ++
      (addCells (tp 13) (tp 25)).map elementValue && st.env == (rs H G).env &&
      st.frames == (rs H G).frames && st.globals == G
  | _ => false)
-- Double: distinct, receiver = p.
#guard stubOk "P256Point.Double" 3 [q1, .hptr 4 []] (rs H G)
#guard stubOk "P256Point.Double" 3 [q1, q1] (rs H G)
-- Select: distinct and receiver = p2, conditions 0 and 1.
#guard [(0 : Int64), 1].all fun c => stubOk "P256Point.Select" 3 [q1, .hptr 2 [], .hptr 4 [], .i64 c] (rs H G)
#guard [(0 : Int64), 1].all fun c => stubOk "P256Point.Select" 3 [q1, .hptr 2 [], q1, .i64 c] (rs H G)
-- Negate: conditions 0 and 1, a point in a cell and in an array cell.
#guard [(0 : Int64), 1].all fun c => stubOk "P256Point.Negate" 3 [q1, .i64 c] (rs H G)
#guard [(0 : Int64), 1].all fun c => stubOk "P256Point.Negate" 3 [.hptr 4 [], .i64 c] (rs H G)
-- AddAffine: distinct and receiver = p1, conditions 0 and 1, the affine
-- point in a cell and in an array cell.
#guard [(0 : Int64), 1].all fun c =>
  stubOk "P256Point.AddAffine" 3 [q1, .hptr 2 [], .hptr 3 [], .i64 c] (rs H G)
#guard [(0 : Int64), 1].all fun c =>
  stubOk "P256Point.AddAffine" 3 [q1, .hptr 2 [], .hptr 7 [.idx 1], .i64 c] (rs H G)
#guard [(0 : Int64), 1].all fun c =>
  stubOk "P256Point.AddAffine" 3 [.hptr 2 [], .hptr 2 [], .hptr 7 [.idx 1], .i64 c] (rs H G)
-- Projective: from a cell and from an array cell; the result is a pointer to
-- the cell made after the last cell.
#guard stubOk "p256AffinePoint.Projective" 3 [.hptr 3 []] (rs H G)
#guard stubOk "p256AffinePoint.Projective" 3 [.hptr 7 [.idx 1]] (rs H G)
#guard (match pointStub 4 bL ltp256 .inline shProjective projectiveF "_p256B" 3 3 [.hptr 7 [.idx 1]]
      (rs H G) with
  | some (.ok (some v, st)) =>
    v == .hptr 8 [] && st.heap == H ++ [ptP ⟨(ta 70).x, (ta 70).y, c256.oneLimbs⟩]
  | _ => false)

/-! ### Declined calls -/

-- The receiver is the b cell.
#guard stubNo "P256Point.Add" 3 [.hptr 5 [], .hptr 2 [], .hptr 4 []] (rs H G)
#guard stubNo "P256Point.Select" 3 [.hptr 5 [], .hptr 2 [], .hptr 4 [], .i64 0] (rs H G)
#guard stubNo "P256Point.Negate" 3 [.hptr 5 [], .i64 1] (rs H G)
-- Partial overlap: p1 is the array cell that holds the receiver.
#guard stubNo "P256Point.Add" 3 [q1, .hptr 1 [], .hptr 4 []] (rs H G)
#guard stubNo "P256Point.AddAffine" 3 [q1, .hptr 1 [], .hptr 3 [], .i64 0] (rs H G)
-- A pattern with no canonical run: the receiver equal to p2 in Add,
-- equal to p1 in Select.
#guard stubNo "P256Point.Add" 3 [.hptr 2 [], .hptr 4 [], .hptr 2 []] (rs H G)
#guard stubNo "P256Point.Select" 3 [.hptr 2 [], .hptr 2 [], .hptr 4 [], .i64 0] (rs H G)
-- Condition 2 (and -1).
#guard [(2 : Int64), -1].all fun c => stubNo "P256Point.Select" 3 [q1, .hptr 2 [], .hptr 4 [], .i64 c] (rs H G)
#guard [(2 : Int64), -1].all fun c => stubNo "P256Point.Negate" 3 [q1, .i64 c] (rs H G)
#guard [(2 : Int64), -1].all fun c =>
  stubNo "P256Point.AddAffine" 3 [q1, .hptr 2 [], .hptr 3 [], .i64 c] (rs H G)
-- A trailing extra argument, a missing condition, a condition of the wrong
-- type.
#guard stubNo "P256Point.Select" 3 [q1, .hptr 2 [], .hptr 4 [], .i64 0, .i64 0] (rs H G)
#guard stubNo "P256Point.Negate" 3 [q1, .i64 1, .i64 1] (rs H G)
#guard stubNo "P256Point.AddAffine" 3 [q1, .hptr 2 [], .hptr 3 [], .i64 1, .i64 0] (rs H G)
#guard stubNo "P256Point.Add" 3 [q1, .hptr 2 [], .hptr 4 [], .i64 0] (rs H G)
#guard stubNo "p256AffinePoint.Projective" 3 [.hptr 3 [], .hptr 3 []] (rs H G)
#guard stubNo "P256Point.Select" 3 [q1, .hptr 2 [], .hptr 4 []] (rs H G)
#guard stubNo "P256Point.Negate" 3 [q1, .u64 1] (rs H G)
-- A point of the wrong kind.
#guard stubNo "P256Point.AddAffine" 3 [q1, .hptr 2 [], .hptr 4 [], .i64 0] (rs H G)
#guard stubNo "p256AffinePoint.Projective" 3 [.hptr 2 []] (rs H G)
-- `_p256B` unbound; bound to a cell that is not an Element; bound to a cell
-- whose limbs are not b's.
#guard stubNo "P256Point.Add" 3 [q1, .hptr 2 [], .hptr 4 []] (rs H [("_x", 0), ("_y", 1)])
#guard stubNo "P256Point.Add" 3 [q1, .hptr 2 [], .hptr 4 []] (rs H [("_p256B", 6), ("_p256B", 5)])
#guard stubNo "P256Point.Double" 3 [q1, .hptr 4 []] (rs (H.set 5 (elementValue (tv 3))) G)
-- An operand limb not below p.
#guard stubNo "P256Point.Add" 3 [q1, .hptr 2 [], .hptr 4 []]
  (rs (H.set 2 (ptP ⟨#v[0, 0, 0, 0xFFFFFFFFFFFFFFFF], tv 5, tv 9⟩)) G)
-- Fuel below the canonical run's.
#guard [1, 2].all fun n =>
  stubNo "P256Point.Add" n [q1, .hptr 2 [], .hptr 4 []] (rs H G) &&
  stubNo "P256Point.Select" n [q1, .hptr 2 [], .hptr 4 [], .i64 0] (rs H G) &&
  stubNo "p256AffinePoint.Projective" n [.hptr 3 []] (rs H G)

/-! ## Soundness -/

theorem ops1 {ops : List (APt 4)} (h : ops.length = 1) : ∃ a, ops = [a] := by
  rcases ops with _ | ⟨a, _ | ⟨_, _⟩⟩
  all_goals (try (simp only [List.length_cons, List.length_nil] at h; omega))
  exact ⟨a, rfl⟩

theorem ops2 {ops : List (APt 4)} (h : ops.length = 2) : ∃ a b, ops = [a, b] := by
  rcases ops with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
  all_goals (try (simp only [List.length_cons, List.length_nil] at h; omega))
  exact ⟨a, b, rfl⟩

theorem ops3 {ops : List (APt 4)} (h : ops.length = 3) : ∃ a b c, ops = [a, b, c] := by
  rcases ops with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩
  all_goals (try (simp only [List.length_cons, List.length_nil] at h; omega))
  exact ⟨a, b, c, rfl⟩

theorem pcAdd : PointCanon p256Prog "P256Point.Add" 4 bL ltp256 .inline shAdd addF "_p256B" 3 := by
  intro pat hpat ops c m s g hlen hk _ _
  simp only [shAdd, List.mem_cons, List.not_mem_nil, or_false] at hpat
  rcases hpat with rfl | rfl | rfl
  · obtain ⟨a, b, d, rfl⟩ := ops3 hlen
    rcases a with q | _ <;> rcases b with P1 | _ <;> rcases d with P2 | _ <;>
      simp [pick, nth?, APt.kind, shAdd] at hk
    exact add_canon m s g q P1 P2
  · obtain ⟨a, b, rfl⟩ := ops2 hlen
    rcases a with P1 | _ <;> rcases b with P2 | _ <;> simp [pick, nth?, APt.kind, shAdd] at hk
    exact add_alias_left_canon m s g P1 P2
  · obtain ⟨a, rfl⟩ := ops1 hlen
    rcases a with P | _ <;> simp [pick, nth?, APt.kind, shAdd] at hk
    exact add_alias_canon m s g P

theorem pcDouble :
    PointCanon p256Prog "P256Point.Double" 4 bL ltp256 .inline shDouble doubleF "_p256B" 3 := by
  intro pat hpat ops c m s g hlen hk _ _
  simp only [shDouble, List.mem_cons, List.not_mem_nil, or_false] at hpat
  rcases hpat with rfl | rfl
  · obtain ⟨a, b, rfl⟩ := ops2 hlen
    rcases a with q | _ <;> rcases b with P | _ <;> simp [pick, nth?, APt.kind, shDouble] at hk
    exact double_canon m s g q P
  · obtain ⟨a, rfl⟩ := ops1 hlen
    rcases a with P | _ <;> simp [pick, nth?, APt.kind, shDouble] at hk
    exact double_alias_canon m s g P

theorem pcSelect :
    PointCanon p256Prog "P256Point.Select" 4 bL ltp256 .inline shSelect selectF "_p256B" 3 := by
  intro pat hpat ops c m s g hlen hk hc _
  have hc' : c = 0 ∨ c = 1 := by simpa [condOk, shSelect] using hc
  simp only [shSelect, List.mem_cons, List.not_mem_nil, or_false] at hpat
  rcases hpat with rfl | rfl
  · obtain ⟨a, b, d, rfl⟩ := ops3 hlen
    rcases a with q | _ <;> rcases b with P1 | _ <;> rcases d with P2 | _ <;>
      simp [pick, nth?, APt.kind, shSelect] at hk
    exact select_canon m s g q P1 P2 c hc'
  · obtain ⟨a, b, rfl⟩ := ops2 hlen
    rcases a with P2 | _ <;> rcases b with P1 | _ <;> simp [pick, nth?, APt.kind, shSelect] at hk
    exact select_alias_canon m s g P1 P2 c hc'

theorem pcAddAffine :
    PointCanon p256Prog "P256Point.AddAffine" 4 bL ltp256 .inline shAddAffine addAffineF "_p256B" 3 := by
  intro pat hpat ops c m s g hlen hk hc _
  have hc' : c = 0 ∨ c = 1 := by simpa [condOk, shAddAffine] using hc
  simp only [shAddAffine, List.mem_cons, List.not_mem_nil, or_false] at hpat
  rcases hpat with rfl | rfl
  · obtain ⟨a, b, d, rfl⟩ := ops3 hlen
    rcases a with q | _ <;> rcases b with P | _ <;> rcases d with _ | A <;>
      simp [pick, nth?, APt.kind, shAddAffine] at hk
    exact addAffine_canon m s g q P A c hc'
  · obtain ⟨a, b, rfl⟩ := ops2 hlen
    rcases a with P | _ <;> rcases b with _ | A <;> simp [pick, nth?, APt.kind, shAddAffine] at hk
    exact addAffine_alias_canon m s g P A c hc'

theorem pcNegate :
    PointCanon p256Prog "P256Point.Negate" 4 bL ltp256 .inline shNegate negateF "_p256B" 3 := by
  intro pat hpat ops c m s g hlen hk hc _
  have hc' : c = 0 ∨ c = 1 := by simpa [condOk, shNegate] using hc
  simp only [shNegate, List.mem_cons, List.not_mem_nil, or_false] at hpat
  subst hpat
  obtain ⟨a, rfl⟩ := ops1 hlen
  rcases a with P | _ <;> simp [pick, nth?, APt.kind, shNegate] at hk
  exact negate_canon m s g P c hc'

theorem pcProjective :
    PointCanon p256Prog "p256AffinePoint.Projective" 4 bL ltp256 .inline shProjective projectiveF
      "_p256B" 3 := by
  intro pat hpat ops c m s g hlen hk _ _
  simp only [shProjective, List.mem_cons, List.not_mem_nil, or_false] at hpat
  subst hpat
  obtain ⟨a, rfl⟩ := ops1 hlen
  rcases a with _ | A <;> simp [pick, nth?, APt.kind, shProjective] at hk
  exact projective_canon m s g A

-- Each stub's key is among the functions checked by `p256_fragPtProg`
-- (used by `decide` below, one claim per stub).
#guard p256PtNames.contains "P256Point.Add"
#guard p256PtNames.contains "P256Point.Double"
#guard p256PtNames.contains "P256Point.Select"
#guard p256PtNames.contains "P256Point.AddAffine"
#guard p256PtNames.contains "P256Point.Negate"
#guard p256PtNames.contains "p256AffinePoint.Projective"
#guard p256PointStubs.map Prod.fst == ["P256Point.Add", "P256Point.Double", "P256Point.Select", "P256Point.AddAffine", "P256Point.Negate", "p256AffinePoint.Projective"]

/-- **The P-256 point stubs are sound from any state**: every answer one of
    them gives is the run of the function's body, `invoke p256Prog
    (callWith p256Prog n) f args st`. Each is `pointStub_sound` applied to
    the canonical runs above. -/
theorem p256PointStubs_sound : StubSound Go.Phase1.Nistec.p256Prog p256PointStubs := by
  apply stubSound_of_each
  intro f sb h
  simp only [p256PointStubs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact pointStub_sound p256_fragPtProg (by decide) pcAdd
  · exact pointStub_sound p256_fragPtProg (by decide) pcDouble
  · exact pointStub_sound p256_fragPtProg (by decide) pcSelect
  · exact pointStub_sound p256_fragPtProg (by decide) pcAddAffine
  · exact pointStub_sound p256_fragPtProg (by decide) pcNegate
  · exact pointStub_sound p256_fragPtProg (by decide) pcProjective

/-- **The combined P-256 stub list is sound**: the field-element stubs and the
    point stubs together, the list the guards and later pieces run
    `stubbed` with. -/
theorem p256AllStubs_sound :
    StubSound Go.Phase1.Nistec.p256Prog (p256ElemStubs ++ p256PointStubs) :=
  StubSound.append p256ElemStubs_sound p256PointStubs_sound

end Go.Gate.P256PointAny
