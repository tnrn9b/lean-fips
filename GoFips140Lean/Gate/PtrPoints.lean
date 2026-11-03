import GoFips140Lean.Gate.P256Points

/-! # Points of pointers: the harness's layout, read back

P-224 and P-384 points hold their coordinates through three pointers
(`x, y, z *fiat.PNNNElement`). The nistec harness (`nRun`, `nCall`,
GoFips140Lean/Phase1/NistecHarness.lean) lays such operands out as
`layoutOps true`: operand `i`'s cell holds a struct of three heap pointers,
and the coordinate cells follow all the operands, three per point, in order;
the package variable `_pNNNB` comes after them. This file holds what the
point theorems of those curves share:

* `ptP P`, the point `P` as the harness's operand value, and `lay Ps`, the
  heap `layoutOps true` makes of the points `Ps` (`layoutOps_lay`), written
  out so that a kernel check can state it;
* `nCallP_of_obs`: the harness's `nCall` result from what the run leaves in
  the first cells (`P256Points.obs`), the pointer-curve counterpart of
  `P256Points.nCall_of_obs`. The pointer cells must be left as they were
  (`ptrsKept`), and each operand is read back through its pointer fields
  (`viewOf`). The tactic `lay_simp` closes the side conditions it leaves
  for points laid out by `lay`;
* `selP`, the point a coordinate-wise `modSelect` leaves.
-/

namespace Go.Gate.PtrPoints

open Go Go.Compose Go.Arith Go.Phase1.NistecFiat Go.Spec

/-! ## Points and the heap of their coordinates -/

/-- The point `P` as the harness's operand value (`nPoint`): a struct of three
    Elements. -/
def ptP {n : Nat} (P : MPoint n) : GoValue :=
  .strct [("x", elementValue P.x), ("y", elementValue P.y), ("z", elementValue P.z)]

/-- A point of pointers whose coordinates are the cells `c`, `c + 1`,
    `c + 2`. -/
def pcell (c : Nat) : GoValue :=
  .strct [("x", .hptr c []), ("y", .hptr (c + 1) []), ("z", .hptr (c + 2) [])]

/-- The three coordinate cells of `P`. -/
def coords {n : Nat} (P : MPoint n) : List GoValue :=
  [elementValue P.x, elementValue P.y, elementValue P.z]

/-- The point cells and the coordinate cells of the points `Ps`, the first
    point's coordinates at cell `c`. -/
def layAt {n : Nat} (c : Nat) : List (MPoint n) → List GoValue × List GoValue
  | [] => ([], [])
  | P :: Ps => (pcell c :: (layAt (c + 3) Ps).1, coords P ++ (layAt (c + 3) Ps).2)

/-- The heap the harness lays the points `Ps` out in: a point cell each, then
    their coordinate cells. -/
def lay {n : Nat} (Ps : List (MPoint n)) : List GoValue :=
  (layAt Ps.length Ps).1 ++ (layAt Ps.length Ps).2

theorem ptrLayout_map {n : Nat} (c : Nat) (Ps : List (MPoint n)) :
    Phase1.Nistec.ptrLayout c (Ps.map ptP) = layAt c Ps := by
  induction Ps generalizing c with
  | nil => rfl
  | cons P Ps ih =>
    simp only [List.map_cons, ptP, Phase1.Nistec.ptrLayout, ih, layAt, pcell, coords]
    rfl

/-- `layoutOps true` of points is `lay`. -/
theorem layoutOps_lay {n : Nat} (Ps : List (MPoint n)) :
    Phase1.Nistec.layoutOps true (Ps.map ptP) = lay Ps := by
  simp only [Phase1.Nistec.layoutOps, ↓reduceIte, List.length_map, ptrLayout_map, lay]

/-! ## The harness, from what the run leaves -/

/-- `ptrsKept` holds when the heap after the call starts with the operand
    cells of the layout. -/
theorem ptrsKept_of_take {ops h after : List GoValue}
    (heq : after.take ops.length = h.take ops.length) :
    Phase1.Nistec.ptrsKept ops h after = true := by
  simp only [Phase1.Nistec.ptrsKept, List.all_eq_true, List.mem_range]
  intro i hi
  have : after[i]? = h[i]? := by
    have e := congrArg (·[i]?) heq
    simp only [List.getElem?_take, hi, ↓reduceIte] at e
    exact e
  simp [this]

/-- The harness `nCall` on a curve whose points hold pointers, from what the
    run leaves. The operands `ops` are laid out as the heap `H`; if the run
    returns the pointer to operand `r0` (the first reference), leaves the
    first `H.length` cells holding `H'`, whose operand cells are `H`'s (the
    pointer fields are kept), and the package variable's cell holding its
    value `bv`, and if the operand cells read back through their pointers as
    `outs`, `nCall` gives `outs`. -/
theorem nCallP_of_obs {prog : Program} {vars : List (String × GoValue)} {bv : GoValue}
    (hvars : vars.map Prod.snd = [bv]) {f : String} {ops : List GoValue} {refs : List Nat}
    {extra : List GoValue} {r0 N : Nat} {H H' outs : List GoValue}
    (hH : Phase1.Nistec.layoutOps true ops = H) (hN : H.length + 1 = N)
    (h : P256Points.obs N (Phase1.Nistec.runNistec prog vars f
      (refs.map (GoValue.hptr · []) ++ extra) H) = some (some (.hptr r0 []), H' ++ [bv]))
    (hlen : H'.length = H.length) (hk : ops.length ≤ H.length)
    (hkeep : H'.take ops.length = H.take ops.length) (hr : refs.head? = some r0)
    (hv : ∀ rest, (H.take ops.length).mapM (Phase1.Nistec.viewOf (H' ++ bv :: rest)) = some outs) :
    Phase1.Nistec.nCall prog ⟨vars, true⟩ f ops refs extra = some outs := by
  subst hN
  simp only [P256Points.obs, Option.map_eq_some_iff] at h
  obtain ⟨⟨r, st⟩, hrun, hEq⟩ := h
  simp only [Prod.mk.injEq] at hEq
  obtain ⟨rfl, htake⟩ := hEq
  have hst : st.heap = H' ++ bv :: st.heap.drop (H.length + 1) := by
    conv => lhs; rw [← List.take_append_drop (H.length + 1) st.heap, htake]
    simp
  have hvl : vars.length = 1 := by simpa using congrArg List.length hvars
  have hkH' : ops.length ≤ H'.length := hlen ▸ hk
  have hdrop : (st.heap.drop H.length).take vars.length = [bv] := by
    rw [hst, hvl, List.drop_append_of_le_length (by omega), ← hlen, List.drop_length]
    rfl
  have htk : st.heap.take ops.length = H.take ops.length := by
    rw [hst, List.take_append_of_le_length hkH', hkeep]
  have hmap : (st.heap.take ops.length).mapM (Phase1.Nistec.viewOf st.heap) = some outs := by
    rw [htk, hst]
    exact hv _
  simp [Phase1.Nistec.nCall, Phase1.Nistec.nRun, hH, hrun, hdrop, hvars, ptrsKept_of_take htk,
    hmap, hr]

/-- Closes the side conditions `nCallP_of_obs` leaves for points laid out by
    `lay`: the lengths, the kept point cells, and the operands read back
    through their pointer fields. -/
macro "lay_simp" : tactic =>
  `(tactic| simp [Go.Gate.PtrPoints.lay, Go.Gate.PtrPoints.layAt, Go.Gate.PtrPoints.coords,
    Go.Gate.PtrPoints.pcell, Go.Gate.PtrPoints.ptP, Go.Phase1.Nistec.viewOf,
    Go.Phase1.Nistec.derefField, Go.readPath, List.mapM_cons])

/-! ## Select -/

/-- The point a coordinate-wise `Select(p1, p2, c)` leaves, written as the
    stub computes it: `modSelect c` of `p2`'s and `p1`'s coordinates. -/
def selP {n : Nat} (c : UInt64) (P1 P2 : MPoint n) : MPoint n :=
  ⟨modSelect c P2.x P1.x, modSelect c P2.y P1.y, modSelect c P2.z P1.z⟩

theorem selP_zero {n : Nat} (P1 P2 : MPoint n) : selP 0 P1 P2 = P2 := by
  simp only [selP, (modSelect_correct _ _).1]

theorem selP_one {n : Nat} (P1 P2 : MPoint n) : selP 1 P1 P2 = P1 := by
  simp only [selP, (modSelect_correct _ _).2]

end Go.Gate.PtrPoints
