import GoFips140Lean.Go.KernelRfl
import GoFips140Lean.Gate.P224Any
import GoFips140Lean.Gate.PtrPoints
import GoFips140Lean.Spec.Decode

/-! # The P-224 point functions, at the level of formulas

For points whose coordinates are below p, each P-224 point function, run by
the nistec harness (`nCall`, GoFips140Lean/Phase1/NistecHarness.lean) on the
linked program `p224Prog`, returns normally, leaves every output coordinate
below p, and its result decoded out of the Montgomery domain (`c224.decP`,
GoFips140Lean/Spec/Curve.lean) is the complete formula of eprint 2015/1060
applied to the decoded inputs (GoFips140Lean/Spec/RCB.lean):

| function | decoded result |
|---|---|
| `q.Add(p1, p2)` | Algorithm 4 (`rcbAdd`) |
| `q.Double(p)` | Algorithm 6 (`rcbDouble`) |
| `q.Select(p1, p2, c)`, c ∈ {0, 1} | `p1` if c = 1, `p2` if c = 0 |

The aliased calls Go makes, `q.Add(q, p)`, `q.Double(q)` and
`p.Select(p1, p, c)` (the table lookup's), are stated as well, plus
`q.Add(q, q)` and `q.Add(p, q)`, which Go does not make. P-224 has
no `AddAffine`, `Negate` or `Projective`.

A P-224 point holds its coordinates through three pointers
(`x, y, z *fiat.P224Element`). The harness lays each point operand out as a
cell of three heap pointers, with the coordinate cells after all the operands
(`lay`, GoFips140Lean/Gate/PtrPoints.lean), and reads each operand back
through its pointer fields (`viewOf`).

## How

As GoFips140Lean/Gate/P256Points.lean:

1. **Patched calls.** By `stubbed_eq` and `p224ElemStubs_sound`
   (GoFips140Lean/Gate/P224Any.lean), `runNistec` equals the run in which
   every call of an Element method is answered by its stub
   (`PointRun.runNistec_eq_S`).
2. **One kernel check per function, with the field operations left
   abstract.** `stubsF Fm Fq Fa Fs` answers `Mul`, `Square`, `Add` and `Sub`
   with arbitrary functions, and `p224ElemStubs` is `stubsF` at `montMul`
   and `montSquare` (at `Curves.p224.m'`), `modAdd` and `modSub`, by `rfl`.
   Each `*_lit` is a `kernel_rfl` for all four functions and all input
   limbs, so it pins the order of Go's field operations: the run returns the
   generic algorithm (`rcbAddWith`, `rcbDoubleWith`) at those functions.
   Each function is wrapped in `eta4` so that a result a stub writes can be
   read back by the next stub without knowing the function.
3. **The harness.** `nCallP_of_obs` (PtrPoints.lean) derives `nCall`'s
   result from what the run leaves in the operand, coordinate and `_p224B`
   cells (`PointRun.obs`).
4. **Decoding.** `Curve.addWith_dec` and `Curve.doubleWith_dec`
   (GoFips140Lean/Spec/Decode.lean), at `c224.fieldOk`, `c224.bLimbs_lt`
   and `c224.b_ok`.

Every `kernel_rfl` is preceded by `#guard`s on concrete limbs: the stubbed
run and the real run (`runNistec`, every field call running its fiat body)
both give the right-hand side at the real field operations. `Select` is
guarded at both conditions, in both its distinct and its aliased form.

## Where a stub declines

None of the field calls these functions make is declined. Every pointer
argument is a heap pointer to an Element: a point operand's pointer field,
which names one of the coordinate cells, a `new` Element, or `_p224B`'s
cell. Any two are equal (the same coordinate cell, when operands are
aliased) or disjoint, the fuel is `nistecFuel`, and every condition passed to
`Select` is the theorem's 0 or 1. A declined call would leave the stubbed run
with the fiat body inline, whose result is not the abstract function's, and
the `kernel_rfl` would be refused. `Set` has no stub and runs its body.
-/

namespace Go.Gate.P224Points

open Go Go.Compose Go.Arith Go.Gate.ElemAny Go.Gate.P224Any Go.Gate.PtrPoints Go.Spec
open Go.Phase1.NistecFiat (elementValue)
open Go.Phase1.Nistec (p224Prog p224Vars runNistec nCall)
open Go.Gate.PointRun

/-! ## Abstract field operations -/

/-- A P-224 Element's limbs. -/
abbrev V := Vector UInt64 4

/-- `v` rebuilt from its four limbs. -/
def eta4 (v : V) : V := #v[v[0], v[1], v[2], v[3]]

/-- A two-operand field operation whose result is rebuilt from its limbs. -/
def eta2 (F : V → V → V) (a b : V) : V := eta4 (F a b)

/-- A one-operand field operation whose result is rebuilt from its limbs. -/
def eta1 (F : V → V) (a : V) : V := eta4 (F a)

/-- `vec4_eta` is a fact about `Vector UInt64 4` alone, re-exported by P224Rows. -/
theorem eta4_eq (v : V) : eta4 v = v := (P224Rows.vec4_eta v).symm

theorem eta2_eq (F : V → V → V) : eta2 F = F := by
  funext a b; exact eta4_eq _

theorem eta1_eq (F : V → V) : eta1 F = F := by
  funext a; exact eta4_eq _

/-- The P-224 Element-method stubs with the field operations given as
    arguments: `Mul` by `Fm`, `Square` by `Fq`, `Add` by `Fa`, `Sub` by `Fs`;
    `Select` by `modSelect`, as in `p224ElemStubs`. -/
def stubsF (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) : List (String × Stub) :=
  [ ("P224Element.Mul", stub3 4 Fm), ("P224Element.Square", stub2 4 Fq),
    ("P224Element.Add", stub3 4 Fa), ("P224Element.Sub", stub3 4 Fs),
    ("P224Element.Select", stubSelect 4) ]

/-- The field operations of P-224 as the stubs compute them. -/
abbrev fmul : V → V → V := montMul Curves.p224.p Curves.p224.m'
abbrev fsq : V → V := montSquare Curves.p224.p Curves.p224.m'
abbrev fadd : V → V → V := modAdd Curves.p224.p
abbrev fsub : V → V → V := modSub Curves.p224.p

theorem p224ElemStubs_eq : p224ElemStubs = stubsF fmul fsq fadd fsub := rfl

/-! ## The algorithms on limbs -/

/-- `_p224B`'s limbs. -/
abbrev bL : V := Phase1.Nistec.Vars.p224BLimbs

/-- The value of `_p224B`'s cell. -/
abbrev bVal : GoValue := elementValue bL

theorem p224Vars_vals : p224Vars.map Prod.snd = [bVal] := rfl

/-- Algorithm 4 on limbs at the field operations `Fm`, `Fa`, `Fs`. -/
def addLF (Fm Fa Fs : V → V → V) (P1 P2 : MPoint 4) : MPoint 4 :=
  .ofTriple (rcbAddWith Fm Fa Fs bL P1.x P1.y P1.z P2.x P2.y P2.z)

/-- Algorithm 6 on limbs at the field operations `Fm`, `Fa`, `Fs`, `Fq`. -/
def doubleLF (Fm Fa Fs : V → V → V) (Fq : V → V) (P : MPoint 4) : MPoint 4 :=
  .ofTriple (rcbDoubleWith Fm Fa Fs Fq bL P.x P.y P.z)

/-- Algorithm 4 on limbs, as `Add` computes it. -/
def addL (P1 P2 : MPoint 4) : MPoint 4 := addLF fmul fadd fsub P1 P2

/-- Algorithm 6 on limbs, as `Double` computes it. -/
def doubleL (P : MPoint 4) : MPoint 4 := doubleLF fmul fadd fsub fsq P

/-- Every coordinate rebuilt from its limbs (`eta4`). -/
def etaP (P : MPoint 4) : MPoint 4 := ⟨eta4 P.x, eta4 P.y, eta4 P.z⟩

theorem etaP_eq (P : MPoint 4) : etaP P = P := by
  simp only [etaP, eta4_eq]

theorem addL_dec (P1 P2 : MPoint 4) (h1 : c224.LtP P1) (h2 : c224.LtP P2) :
    c224.LtP (addL P1 P2) ∧ c224.decP (addL P1 P2) = rcbAdd c224.bF (c224.decP P1) (c224.decP P2) :=
  Curve.addWith_dec c224.fieldOk c224.bLimbs_lt c224.b_ok P1 P2 h1 h2

theorem doubleL_dec (P : MPoint 4) (h : c224.LtP P) :
    c224.LtP (doubleL P) ∧ c224.decP (doubleL P) = rcbDouble c224.bF (c224.decP P) :=
  Curve.doubleWith_dec c224.fieldOk c224.bLimbs_lt c224.b_ok P h

/-- Concrete limbs for the guards. -/
private def tv (k : UInt64) : V := #v[k, k + 1, k + 2, k + 3]

/-- A concrete point for the guards. -/
private def tp (k : UInt64) : MPoint 4 := ⟨tv k, tv (k + 4), tv (k + 8)⟩

-- The harness lays the points out as `lay` does, and the guards' run is the
-- harness's: `nCall` reads the result back through the pointer fields.
#guard Phase1.Nistec.layoutOps true [ptP (tp 1), ptP (tp 13), ptP (tp 25)] ==
  lay [tp 1, tp 13, tp 25]
#guard nCall p224Prog Phase1.Nistec.c224 "P224Point.Add" [ptP (tp 1), ptP (tp 13), ptP (tp 25)]
    [0, 1, 2] [] == some [ptP (addL (tp 13) (tp 25)), ptP (tp 13), ptP (tp 25)]

/-! ## `Add`

  `q.Add(p1, p2)` with three distinct operands, `q.Add(q, q)` and
  `q.Add(q, p2)`. -/

#guard obs 13 (runNistecS p224ElemStubs p224Prog p224Vars "P224Point.Add"
    ([0, 1, 2].map (GoValue.hptr · []) ++ []) (lay [tp 1, tp 13, tp 25])) ==
  some (some (.hptr 0 []), lay [addL (tp 13) (tp 25), tp 13, tp 25] ++ [bVal])
#guard obs 13 (runNistec p224Prog p224Vars "P224Point.Add"
    ([0, 1, 2].map (GoValue.hptr · []) ++ []) (lay [tp 1, tp 13, tp 25])) ==
  some (some (.hptr 0 []), lay [addL (tp 13) (tp 25), tp 13, tp 25] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl add_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (q P1 P2 : MPoint 4),
    obs 13 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) p224Prog p224Vars
      "P224Point.Add" ([0, 1, 2].map (GoValue.hptr · []) ++ []) (lay [etaP q, etaP P1, etaP P2])) =
    some (some (.hptr 0 []), lay [addLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P1) (etaP P2),
      etaP P1, etaP P2] ++ [bVal])

theorem add_obs (q P1 P2 : MPoint 4) :
    obs 13 (runNistec p224Prog p224Vars "P224Point.Add" ([0, 1, 2].map (GoValue.hptr · []) ++ [])
      (lay [q, P1, P2])) =
    some (some (.hptr 0 []), lay [addL P1 P2, P1, P2] ++ [bVal]) := by
  rw [runNistec_eq_S p224ElemStubs_sound, p224ElemStubs_eq]
  have h := add_lit fmul fsq fadd fsub q P1 P2
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-- `q.Add(p1, p2)` on any limbs: the run returns and leaves Algorithm 4, at
    the field operations, in `q`'s coordinate cells. -/
theorem add_run (q P1 P2 : MPoint 4) :
    nCall p224Prog Phase1.Nistec.c224 "P224Point.Add" [ptP q, ptP P1, ptP P2] [0, 1, 2] [] =
      some [ptP (addL P1 P2), ptP P1, ptP P2] := by
  refine nCallP_of_obs p224Vars_vals (layoutOps_lay [q, P1, P2]) ?_ (add_obs q P1 P2) ?_ ?_ ?_
    rfl ?_ <;> lay_simp

/-- `q.Add(p1, p2)`, coordinates below p: the run returns, the result is
    below p and decodes to Algorithm 4 of the decoded inputs. -/
theorem add_correct (q P1 P2 : MPoint 4) (h1 : c224.LtP P1) (h2 : c224.LtP P2) :
    ∃ R : MPoint 4,
      nCall p224Prog Phase1.Nistec.c224 "P224Point.Add" [ptP q, ptP P1, ptP P2] [0, 1, 2] [] =
        some [ptP R, ptP P1, ptP P2] ∧
      c224.LtP R ∧ c224.decP R = rcbAdd c224.bF (c224.decP P1) (c224.decP P2) :=
  ⟨addL P1 P2, add_run q P1 P2, addL_dec P1 P2 h1 h2⟩

#guard obs 5 (runNistecS p224ElemStubs p224Prog p224Vars "P224Point.Add"
    ([0, 0, 0].map (GoValue.hptr · []) ++ []) (lay [tp 13])) ==
  some (some (.hptr 0 []), lay [addL (tp 13) (tp 13)] ++ [bVal])
#guard obs 5 (runNistec p224Prog p224Vars "P224Point.Add"
    ([0, 0, 0].map (GoValue.hptr · []) ++ []) (lay [tp 13])) ==
  some (some (.hptr 0 []), lay [addL (tp 13) (tp 13)] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl add_alias_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (P : MPoint 4),
    obs 5 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) p224Prog p224Vars
      "P224Point.Add" ([0, 0, 0].map (GoValue.hptr · []) ++ []) (lay [etaP P])) =
    some (some (.hptr 0 []), lay [addLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P) (etaP P)] ++ [bVal])

theorem add_alias_obs (P : MPoint 4) :
    obs 5 (runNistec p224Prog p224Vars "P224Point.Add" ([0, 0, 0].map (GoValue.hptr · []) ++ [])
      (lay [P])) =
    some (some (.hptr 0 []), lay [addL P P] ++ [bVal]) := by
  rw [runNistec_eq_S p224ElemStubs_sound, p224ElemStubs_eq]
  have h := add_alias_lit fmul fsq fadd fsub P
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-- `q.Add(q, q)` on any limbs. -/
theorem add_alias_run (P : MPoint 4) :
    nCall p224Prog Phase1.Nistec.c224 "P224Point.Add" [ptP P] [0, 0, 0] [] =
      some [ptP (addL P P)] := by
  refine nCallP_of_obs p224Vars_vals (layoutOps_lay [P]) ?_ (add_alias_obs P) ?_ ?_ ?_
    rfl ?_ <;> lay_simp

/-- `q.Add(q, q)`, coordinates below p: Algorithm 4 of the decoded point with
    itself. Every operand of every field call is read before its receiver is
    written. -/
theorem add_alias (P : MPoint 4) (h : c224.LtP P) :
    ∃ R : MPoint 4,
      nCall p224Prog Phase1.Nistec.c224 "P224Point.Add" [ptP P] [0, 0, 0] [] = some [ptP R] ∧
      c224.LtP R ∧ c224.decP R = rcbAdd c224.bF (c224.decP P) (c224.decP P) :=
  ⟨addL P P, add_alias_run P, addL_dec P P h h⟩

#guard obs 9 (runNistecS p224ElemStubs p224Prog p224Vars "P224Point.Add"
    ([0, 0, 1].map (GoValue.hptr · []) ++ []) (lay [tp 13, tp 25])) ==
  some (some (.hptr 0 []), lay [addL (tp 13) (tp 25), tp 25] ++ [bVal])
#guard obs 9 (runNistec p224Prog p224Vars "P224Point.Add"
    ([0, 0, 1].map (GoValue.hptr · []) ++ []) (lay [tp 13, tp 25])) ==
  some (some (.hptr 0 []), lay [addL (tp 13) (tp 25), tp 25] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl add_alias_left_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V)
    (P1 P2 : MPoint 4),
    obs 9 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) p224Prog p224Vars
      "P224Point.Add" ([0, 0, 1].map (GoValue.hptr · []) ++ []) (lay [etaP P1, etaP P2])) =
    some (some (.hptr 0 []), lay [addLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P1) (etaP P2),
      etaP P2] ++ [bVal])

theorem add_alias_left_obs (P1 P2 : MPoint 4) :
    obs 9 (runNistec p224Prog p224Vars "P224Point.Add" ([0, 0, 1].map (GoValue.hptr · []) ++ [])
      (lay [P1, P2])) =
    some (some (.hptr 0 []), lay [addL P1 P2, P2] ++ [bVal]) := by
  rw [runNistec_eq_S p224ElemStubs_sound, p224ElemStubs_eq]
  have h := add_alias_left_lit fmul fsq fadd fsub P1 P2
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-- `q.Add(q, p2)` on any limbs. -/
theorem add_alias_left_run (P1 P2 : MPoint 4) :
    nCall p224Prog Phase1.Nistec.c224 "P224Point.Add" [ptP P1, ptP P2] [0, 0, 1] [] =
      some [ptP (addL P1 P2), ptP P2] := by
  refine nCallP_of_obs p224Vars_vals (layoutOps_lay [P1, P2]) ?_ (add_alias_left_obs P1 P2) ?_ ?_
    ?_ rfl ?_ <;> lay_simp

/-- `q.Add(q, p2)`, coordinates below p: Algorithm 4 of the decoded `q` and
    `p2`. -/
theorem add_alias_left (P1 P2 : MPoint 4) (h1 : c224.LtP P1) (h2 : c224.LtP P2) :
    ∃ R : MPoint 4,
      nCall p224Prog Phase1.Nistec.c224 "P224Point.Add" [ptP P1, ptP P2] [0, 0, 1] [] =
        some [ptP R, ptP P2] ∧
      c224.LtP R ∧ c224.decP R = rcbAdd c224.bF (c224.decP P1) (c224.decP P2) :=
  ⟨addL P1 P2, add_alias_left_run P1 P2, addL_dec P1 P2 h1 h2⟩

/-! `q.Add(p1, q)`, the receiver aliased with the second operand. Operand 0
  is the receiver and `p2`, operand 1 is `p1`. -/

#guard obs 9 (runNistecS p224ElemStubs p224Prog p224Vars "P224Point.Add"
    ([0, 1, 0].map (GoValue.hptr · []) ++ []) (lay [tp 25, tp 13])) ==
  some (some (.hptr 0 []), lay [addL (tp 13) (tp 25), tp 13] ++ [bVal])
#guard obs 9 (runNistec p224Prog p224Vars "P224Point.Add"
    ([0, 1, 0].map (GoValue.hptr · []) ++ []) (lay [tp 25, tp 13])) ==
  some (some (.hptr 0 []), lay [addL (tp 13) (tp 25), tp 13] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl add_alias_right_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V)
    (P1 P2 : MPoint 4),
    obs 9 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) p224Prog p224Vars
      "P224Point.Add" ([0, 1, 0].map (GoValue.hptr · []) ++ []) (lay [etaP P2, etaP P1])) =
    some (some (.hptr 0 []), lay [addLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P1) (etaP P2),
      etaP P1] ++ [bVal])

theorem add_alias_right_obs (P1 P2 : MPoint 4) :
    obs 9 (runNistec p224Prog p224Vars "P224Point.Add" ([0, 1, 0].map (GoValue.hptr · []) ++ [])
      (lay [P2, P1])) =
    some (some (.hptr 0 []), lay [addL P1 P2, P1] ++ [bVal]) := by
  rw [runNistec_eq_S p224ElemStubs_sound, p224ElemStubs_eq]
  have h := add_alias_right_lit fmul fsq fadd fsub P1 P2
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-- `q.Add(p1, q)` on any limbs. -/
theorem add_alias_right_run (P1 P2 : MPoint 4) :
    nCall p224Prog Phase1.Nistec.c224 "P224Point.Add" [ptP P2, ptP P1] [0, 1, 0] [] =
      some [ptP (addL P1 P2), ptP P1] := by
  refine nCallP_of_obs p224Vars_vals (layoutOps_lay [P2, P1]) ?_ (add_alias_right_obs P1 P2) ?_
    ?_ ?_ rfl ?_ <;> lay_simp

/-- `q.Add(p1, q)`, coordinates below p: Algorithm 4 of the decoded `p1` and
    `q`. -/
theorem add_alias_right (P1 P2 : MPoint 4) (h1 : c224.LtP P1) (h2 : c224.LtP P2) :
    ∃ R : MPoint 4,
      nCall p224Prog Phase1.Nistec.c224 "P224Point.Add" [ptP P2, ptP P1] [0, 1, 0] [] =
        some [ptP R, ptP P1] ∧
      c224.LtP R ∧ c224.decP R = rcbAdd c224.bF (c224.decP P1) (c224.decP P2) :=
  ⟨addL P1 P2, add_alias_right_run P1 P2, addL_dec P1 P2 h1 h2⟩

/-! ## `Double`

  `q.Double(p)` with two distinct operands, and `q.Double(q)`. -/

#guard obs 9 (runNistecS p224ElemStubs p224Prog p224Vars "P224Point.Double"
    ([0, 1].map (GoValue.hptr · []) ++ []) (lay [tp 1, tp 13])) ==
  some (some (.hptr 0 []), lay [doubleL (tp 13), tp 13] ++ [bVal])
#guard obs 9 (runNistec p224Prog p224Vars "P224Point.Double"
    ([0, 1].map (GoValue.hptr · []) ++ []) (lay [tp 1, tp 13])) ==
  some (some (.hptr 0 []), lay [doubleL (tp 13), tp 13] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl double_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (q P : MPoint 4),
    obs 9 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) p224Prog p224Vars
      "P224Point.Double" ([0, 1].map (GoValue.hptr · []) ++ []) (lay [etaP q, etaP P])) =
    some (some (.hptr 0 []), lay [doubleLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (eta1 Fq) (etaP P),
      etaP P] ++ [bVal])

theorem double_obs (q P : MPoint 4) :
    obs 9 (runNistec p224Prog p224Vars "P224Point.Double" ([0, 1].map (GoValue.hptr · []) ++ [])
      (lay [q, P])) =
    some (some (.hptr 0 []), lay [doubleL P, P] ++ [bVal]) := by
  rw [runNistec_eq_S p224ElemStubs_sound, p224ElemStubs_eq]
  have h := double_lit fmul fsq fadd fsub q P
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-- `q.Double(p)` on any limbs: Algorithm 6 at the field operations. -/
theorem double_run (q P : MPoint 4) :
    nCall p224Prog Phase1.Nistec.c224 "P224Point.Double" [ptP q, ptP P] [0, 1] [] =
      some [ptP (doubleL P), ptP P] := by
  refine nCallP_of_obs p224Vars_vals (layoutOps_lay [q, P]) ?_ (double_obs q P) ?_ ?_ ?_
    rfl ?_ <;> lay_simp

/-- `q.Double(p)`, coordinates below p: Algorithm 6 of the decoded input. -/
theorem double_correct (q P : MPoint 4) (h : c224.LtP P) :
    ∃ R : MPoint 4,
      nCall p224Prog Phase1.Nistec.c224 "P224Point.Double" [ptP q, ptP P] [0, 1] [] =
        some [ptP R, ptP P] ∧
      c224.LtP R ∧ c224.decP R = rcbDouble c224.bF (c224.decP P) :=
  ⟨doubleL P, double_run q P, doubleL_dec P h⟩

#guard obs 5 (runNistecS p224ElemStubs p224Prog p224Vars "P224Point.Double"
    ([0, 0].map (GoValue.hptr · []) ++ []) (lay [tp 13])) ==
  some (some (.hptr 0 []), lay [doubleL (tp 13)] ++ [bVal])
#guard obs 5 (runNistec p224Prog p224Vars "P224Point.Double"
    ([0, 0].map (GoValue.hptr · []) ++ []) (lay [tp 13])) ==
  some (some (.hptr 0 []), lay [doubleL (tp 13)] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl double_alias_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (P : MPoint 4),
    obs 5 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) p224Prog p224Vars
      "P224Point.Double" ([0, 0].map (GoValue.hptr · []) ++ []) (lay [etaP P])) =
    some (some (.hptr 0 []),
      lay [doubleLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (eta1 Fq) (etaP P)] ++ [bVal])

theorem double_alias_obs (P : MPoint 4) :
    obs 5 (runNistec p224Prog p224Vars "P224Point.Double" ([0, 0].map (GoValue.hptr · []) ++ [])
      (lay [P])) =
    some (some (.hptr 0 []), lay [doubleL P] ++ [bVal]) := by
  rw [runNistec_eq_S p224ElemStubs_sound, p224ElemStubs_eq]
  have h := double_alias_lit fmul fsq fadd fsub P
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-- `q.Double(q)` on any limbs. -/
theorem double_alias_run (P : MPoint 4) :
    nCall p224Prog Phase1.Nistec.c224 "P224Point.Double" [ptP P] [0, 0] [] =
      some [ptP (doubleL P)] := by
  refine nCallP_of_obs p224Vars_vals (layoutOps_lay [P]) ?_ (double_alias_obs P) ?_ ?_ ?_
    rfl ?_ <;> lay_simp

/-- `q.Double(q)`, coordinates below p: Algorithm 6 of the decoded point. -/
theorem double_alias (P : MPoint 4) (h : c224.LtP P) :
    ∃ R : MPoint 4,
      nCall p224Prog Phase1.Nistec.c224 "P224Point.Double" [ptP P] [0, 0] [] = some [ptP R] ∧
      c224.LtP R ∧ c224.decP R = rcbDouble c224.bF (c224.decP P) :=
  ⟨doubleL P, double_alias_run P, doubleL_dec P h⟩

/-! ## `Select`

  `q.Select(p1, p2, c)`: `p1` if c = 1, `p2` if c = 0. The `Select` stub
  computes `modSelect c` itself, so each condition has its own check. -/

#guard obs 13 (runNistecS p224ElemStubs p224Prog p224Vars "P224Point.Select"
    ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 0]) (lay [tp 1, tp 13, tp 25])) ==
  some (some (.hptr 0 []), lay [tp 25, tp 13, tp 25] ++ [bVal])
#guard obs 13 (runNistec p224Prog p224Vars "P224Point.Select"
    ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 0]) (lay [tp 1, tp 13, tp 25])) ==
  some (some (.hptr 0 []), lay [tp 25, tp 13, tp 25] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select0_lit : ∀ (q P1 P2 : MPoint 4),
    obs 13 (runNistecS p224ElemStubs p224Prog p224Vars "P224Point.Select"
      ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 0]) (lay [etaP q, etaP P1, etaP P2])) =
    some (some (.hptr 0 []), lay [selP 0 (etaP P1) (etaP P2), etaP P1, etaP P2] ++ [bVal])

#guard obs 13 (runNistecS p224ElemStubs p224Prog p224Vars "P224Point.Select"
    ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 1]) (lay [tp 1, tp 13, tp 25])) ==
  some (some (.hptr 0 []), lay [tp 13, tp 13, tp 25] ++ [bVal])
#guard obs 13 (runNistec p224Prog p224Vars "P224Point.Select"
    ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 1]) (lay [tp 1, tp 13, tp 25])) ==
  some (some (.hptr 0 []), lay [tp 13, tp 13, tp 25] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select1_lit : ∀ (q P1 P2 : MPoint 4),
    obs 13 (runNistecS p224ElemStubs p224Prog p224Vars "P224Point.Select"
      ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 1]) (lay [etaP q, etaP P1, etaP P2])) =
    some (some (.hptr 0 []), lay [selP 1 (etaP P1) (etaP P2), etaP P1, etaP P2] ++ [bVal])

-- The condition 0 is not 1 (used by `decide` below).
#guard (0 : Int64) != 1

theorem select_obs (q P1 P2 : MPoint 4) (c : Int64) (hc : c = 0 ∨ c = 1) :
    obs 13 (runNistec p224Prog p224Vars "P224Point.Select"
      ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 c]) (lay [q, P1, P2])) =
    some (some (.hptr 0 []), lay [if c = 1 then P1 else P2, P1, P2] ++ [bVal]) := by
  rw [runNistec_eq_S p224ElemStubs_sound]
  rcases hc with rfl | rfl
  · have h := select0_lit q P1 P2
    simp only [etaP_eq, selP_zero] at h
    rw [ite_eq_right (by decide)]
    exact h
  · have h := select1_lit q P1 P2
    simp only [etaP_eq, selP_one] at h
    rw [ite_eq_left rfl]
    exact h

/-- `q.Select(p1, p2, c)` on any limbs, c ∈ {0, 1}. -/
theorem select_run (q P1 P2 : MPoint 4) (c : Int64) (hc : c = 0 ∨ c = 1) :
    nCall p224Prog Phase1.Nistec.c224 "P224Point.Select" [ptP q, ptP P1, ptP P2] [0, 1, 2]
      [.i64 c] = some [ptP (if c = 1 then P1 else P2), ptP P1, ptP P2] := by
  refine nCallP_of_obs p224Vars_vals (layoutOps_lay [q, P1, P2]) ?_ (select_obs q P1 P2 c hc) ?_
    ?_ ?_ rfl ?_ <;> lay_simp

/-- `q.Select(p1, p2, c)`, c ∈ {0, 1}, coordinates below p: `p1` if c = 1,
    `p2` if c = 0. -/
theorem select_correct (q P1 P2 : MPoint 4) (c : Int64) (hc : c = 0 ∨ c = 1)
    (h1 : c224.LtP P1) (h2 : c224.LtP P2) :
    ∃ R : MPoint 4,
      nCall p224Prog Phase1.Nistec.c224 "P224Point.Select" [ptP q, ptP P1, ptP P2] [0, 1, 2]
        [.i64 c] = some [ptP R, ptP P1, ptP P2] ∧
      c224.LtP R ∧ c224.decP R = if c = 1 then c224.decP P1 else c224.decP P2 :=
  ⟨if c = 1 then P1 else P2, select_run q P1 P2 c hc, by by_cases h : c = 1 <;> simp [h, h1, h2]⟩

/-! `p.Select(p1, p, c)`, the receiver aliased with the second operand, as the
  table lookup `p224Table.Select` calls it (`p.Select(table[i-1], p, cond)`):
  each coordinate's `Select` has its receiver and second operand in the same
  cell. Operand 0 is the receiver and `p2`, operand 1 is `p1`. -/

#guard obs 9 (runNistecS p224ElemStubs p224Prog p224Vars "P224Point.Select"
    ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 0]) (lay [tp 25, tp 13])) ==
  some (some (.hptr 0 []), lay [tp 25, tp 13] ++ [bVal])
#guard obs 9 (runNistec p224Prog p224Vars "P224Point.Select"
    ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 0]) (lay [tp 25, tp 13])) ==
  some (some (.hptr 0 []), lay [tp 25, tp 13] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select_alias0_lit : ∀ (P1 P2 : MPoint 4),
    obs 9 (runNistecS p224ElemStubs p224Prog p224Vars "P224Point.Select"
      ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 0]) (lay [etaP P2, etaP P1])) =
    some (some (.hptr 0 []), lay [selP 0 (etaP P1) (etaP P2), etaP P1] ++ [bVal])

#guard obs 9 (runNistecS p224ElemStubs p224Prog p224Vars "P224Point.Select"
    ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 1]) (lay [tp 25, tp 13])) ==
  some (some (.hptr 0 []), lay [tp 13, tp 13] ++ [bVal])
#guard obs 9 (runNistec p224Prog p224Vars "P224Point.Select"
    ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 1]) (lay [tp 25, tp 13])) ==
  some (some (.hptr 0 []), lay [tp 13, tp 13] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select_alias1_lit : ∀ (P1 P2 : MPoint 4),
    obs 9 (runNistecS p224ElemStubs p224Prog p224Vars "P224Point.Select"
      ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 1]) (lay [etaP P2, etaP P1])) =
    some (some (.hptr 0 []), lay [selP 1 (etaP P1) (etaP P2), etaP P1] ++ [bVal])

-- The condition 0 is not 1 (used by `decide` below).
#guard (0 : Int64) != 1

theorem select_alias_obs (P1 P2 : MPoint 4) (c : Int64) (hc : c = 0 ∨ c = 1) :
    obs 9 (runNistec p224Prog p224Vars "P224Point.Select"
      ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 c]) (lay [P2, P1])) =
    some (some (.hptr 0 []), lay [if c = 1 then P1 else P2, P1] ++ [bVal]) := by
  rw [runNistec_eq_S p224ElemStubs_sound]
  rcases hc with rfl | rfl
  · have h := select_alias0_lit P1 P2
    simp only [etaP_eq, selP_zero] at h
    rw [ite_eq_right (by decide)]
    exact h
  · have h := select_alias1_lit P1 P2
    simp only [etaP_eq, selP_one] at h
    rw [ite_eq_left rfl]
    exact h

/-- `p.Select(p1, p, c)` on any limbs, c ∈ {0, 1}. -/
theorem select_alias_run (P1 P2 : MPoint 4) (c : Int64) (hc : c = 0 ∨ c = 1) :
    nCall p224Prog Phase1.Nistec.c224 "P224Point.Select" [ptP P2, ptP P1] [0, 1, 0] [.i64 c] =
      some [ptP (if c = 1 then P1 else P2), ptP P1] := by
  refine nCallP_of_obs p224Vars_vals (layoutOps_lay [P2, P1]) ?_ (select_alias_obs P1 P2 c hc) ?_
    ?_ ?_ rfl ?_ <;> lay_simp

/-- `p.Select(p1, p, c)`, c ∈ {0, 1}, coordinates below p: `p1` if c = 1,
    `p` as it was if c = 0. -/
theorem select_alias (P1 P2 : MPoint 4) (c : Int64) (hc : c = 0 ∨ c = 1)
    (h1 : c224.LtP P1) (h2 : c224.LtP P2) :
    ∃ R : MPoint 4,
      nCall p224Prog Phase1.Nistec.c224 "P224Point.Select" [ptP P2, ptP P1] [0, 1, 0] [.i64 c] =
        some [ptP R, ptP P1] ∧
      c224.LtP R ∧ c224.decP R = if c = 1 then c224.decP P1 else c224.decP P2 :=
  ⟨if c = 1 then P1 else P2, select_alias_run P1 P2 c hc, by by_cases h : c = 1 <;> simp [h, h1, h2]⟩

end Go.Gate.P224Points
