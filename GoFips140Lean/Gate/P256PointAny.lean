import GoFips140Lean.Gate.P256Points
import GoFips140Lean.Gate.ElemAny
import GoFips140Lean.Compose.RelocAlloc

/-! # The P-256 point functions from any state: canonical runs

The point stubs answer a point call from any state by moving a canonical run
into place (GoFips140Lean/Compose/RelocAlloc.lean). This file holds the
canonical runs of P-256, over a free store and free globals.

## The forms the point code uses

The guards below check that the fifteen point functions, and every function
they reach, are in the point fragment `fragPt` with the curve's `_pNNNB` as
the one package variable read, and list the functions reached.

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
