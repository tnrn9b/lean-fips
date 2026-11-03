import GoFips140Lean.Go.KernelRfl
import GoFips140Lean.Gate.P384Any
import GoFips140Lean.Gate.PtrPoints
import GoFips140Lean.Spec.Decode

/-! # The P-384 point functions, at the level of formulas

For points whose coordinates are below p, each P-384 point function, run by
the nistec harness (`nCall`, GoFips140Lean/Phase1/NistecHarness.lean) on the
linked program `p384Prog`, returns normally, leaves every output coordinate
below p, and its result decoded out of the Montgomery domain (`c384.decP`,
GoFips140Lean/Spec/Curve.lean) is the complete formula of eprint 2015/1060
applied to the decoded inputs (GoFips140Lean/Spec/RCB.lean):

| function | decoded result |
|---|---|
| `q.Add(p1, p2)` | Algorithm 4 (`rcbAdd`) |
| `q.Double(p)` | Algorithm 6 (`rcbDouble`) |
| `q.Select(p1, p2, c)`, c ∈ {0, 1} | `p1` if c = 1, `p2` if c = 0 |

The aliased calls Go makes, `q.Add(q, p)`, `q.Double(q)` and
`p.Select(p1, p, c)` (the table lookup's), are stated as well, plus
`q.Add(q, q)` and `q.Add(p, q)`, which Go does not make. P-384 has
no `AddAffine`, `Negate` or `Projective`.

A P-384 point holds its coordinates through three pointers
(`x, y, z *fiat.P384Element`). The harness lays each point operand out as a
cell of three heap pointers, with the coordinate cells after all the operands
(`lay`, GoFips140Lean/Gate/PtrPoints.lean), and reads each operand back
through its pointer fields (`viewOf`).

## How

As GoFips140Lean/Gate/P256Points.lean:

1. **Patched calls.** By `stubbed_eq` and `p384ElemStubs_sound`
   (GoFips140Lean/Gate/P384Any.lean), `runNistec` equals the run in which
   every call of an Element method is answered by its stub
   (`PointRun.runNistec_eq_S`).
2. **One kernel check per function, with the field operations left
   abstract.** `stubsF Fm Fq Fa Fs` answers `Mul`, `Square`, `Add` and `Sub`
   with arbitrary functions, and `p384ElemStubs` is `stubsF` at `montMul`
   and `montSquare` (at `Curves.p384.m'`), `modAdd` and `modSub`, by `rfl`.
   Each `*_lit` is a `kernel_rfl` for all four functions and all input
   limbs, so it pins the order of Go's field operations: the run returns the
   generic algorithm (`rcbAddWith`, `rcbDoubleWith`) at those functions.
   Each function is wrapped in `eta6` so that a result a stub writes can be
   read back by the next stub without knowing the function.
3. **The harness.** `nCallP_of_obs` (PtrPoints.lean) derives `nCall`'s
   result from what the run leaves in the operand, coordinate and `_p384B`
   cells (`PointRun.obs`).
4. **Decoding.** `Curve.addWith_dec` and `Curve.doubleWith_dec`
   (GoFips140Lean/Spec/Decode.lean), at `c384.fieldOk`, `c384.bLimbs_lt`
   and `c384.b_ok`.

Every `kernel_rfl` is preceded by `#guard`s on concrete limbs: the stubbed
run and the real run (`runNistec`, every field call running its fiat body)
both give the right-hand side at the real field operations. `Select` is
guarded at both conditions, in both its distinct and its aliased form.

## Where a stub declines

None of the field calls these functions make is declined. Every pointer
argument is a heap pointer to an Element: a point operand's pointer field,
which names one of the coordinate cells, a `new` Element, or `_p384B`'s
cell. Any two are equal (the same coordinate cell, when operands are
aliased) or disjoint, the fuel is `nistecFuel`, and every condition passed to
`Select` is the theorem's 0 or 1. A declined call would leave the stubbed run
with the fiat body inline, whose result is not the abstract function's, and
the `kernel_rfl` would be refused. `Set` has no stub and runs its body.
-/

namespace Go.Gate.P384Points

open Go Go.Compose Go.Arith Go.Gate.ElemAny Go.Gate.P384Any Go.Gate.PtrPoints Go.Spec
open Go.Phase1.NistecFiat (elementValue)
open Go.Phase1.Nistec (p384Prog p384Vars runNistec nCall)
open Go.Gate.PointRun

/-! ## Abstract field operations -/

/-- A P-384 Element's limbs. -/
abbrev V := Vector UInt64 6

/-- `v` rebuilt from its six limbs. -/
def eta6 (v : V) : V := #v[v[0], v[1], v[2], v[3], v[4], v[5]]

/-- A two-operand field operation whose result is rebuilt from its limbs. -/
def eta2 (F : V → V → V) (a b : V) : V := eta6 (F a b)

/-- A one-operand field operation whose result is rebuilt from its limbs. -/
def eta1 (F : V → V) (a : V) : V := eta6 (F a)

theorem eta6_eq (v : V) : eta6 v = v := (P384Rows.vec6_eta v).symm

theorem eta2_eq (F : V → V → V) : eta2 F = F := by
  funext a b; exact eta6_eq _

theorem eta1_eq (F : V → V) : eta1 F = F := by
  funext a; exact eta6_eq _

/-- The P-384 Element-method stubs with the field operations given as
    arguments: `Mul` by `Fm`, `Square` by `Fq`, `Add` by `Fa`, `Sub` by `Fs`;
    `Select` by `modSelect`, as in `p384ElemStubs`. -/
def stubsF (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) : List (String × Stub) :=
  [ ("P384Element.Mul", stub3 6 Fm), ("P384Element.Square", stub2 6 Fq),
    ("P384Element.Add", stub3 6 Fa), ("P384Element.Sub", stub3 6 Fs),
    ("P384Element.Select", stubSelect 6) ]

/-- The field operations of P-384 as the stubs compute them. -/
abbrev fmul : V → V → V := montMul Curves.p384.p Curves.p384.m'
abbrev fsq : V → V := montSquare Curves.p384.p Curves.p384.m'
abbrev fadd : V → V → V := modAdd Curves.p384.p
abbrev fsub : V → V → V := modSub Curves.p384.p

theorem p384ElemStubs_eq : p384ElemStubs = stubsF fmul fsq fadd fsub := rfl

/-! ## The algorithms on limbs -/

/-- `_p384B`'s limbs. -/
abbrev bL : V := Phase1.Nistec.Vars.p384BLimbs

/-- The value of `_p384B`'s cell. -/
abbrev bVal : GoValue := elementValue bL

theorem p384Vars_vals : p384Vars.map Prod.snd = [bVal] := rfl

/-- Algorithm 4 on limbs at the field operations `Fm`, `Fa`, `Fs`. -/
def addLF (Fm Fa Fs : V → V → V) (P1 P2 : MPoint 6) : MPoint 6 :=
  .ofTriple (rcbAddWith Fm Fa Fs bL P1.x P1.y P1.z P2.x P2.y P2.z)

/-- Algorithm 6 on limbs at the field operations `Fm`, `Fa`, `Fs`, `Fq`. -/
def doubleLF (Fm Fa Fs : V → V → V) (Fq : V → V) (P : MPoint 6) : MPoint 6 :=
  .ofTriple (rcbDoubleWith Fm Fa Fs Fq bL P.x P.y P.z)

/-- Algorithm 4 on limbs, as `Add` computes it. -/
def addL (P1 P2 : MPoint 6) : MPoint 6 := addLF fmul fadd fsub P1 P2

/-- Algorithm 6 on limbs, as `Double` computes it. -/
def doubleL (P : MPoint 6) : MPoint 6 := doubleLF fmul fadd fsub fsq P

/-- Every coordinate rebuilt from its limbs (`eta6`). -/
def etaP (P : MPoint 6) : MPoint 6 := ⟨eta6 P.x, eta6 P.y, eta6 P.z⟩

theorem etaP_eq (P : MPoint 6) : etaP P = P := by
  simp only [etaP, eta6_eq]

theorem addL_dec (P1 P2 : MPoint 6) (h1 : c384.LtP P1) (h2 : c384.LtP P2) :
    c384.LtP (addL P1 P2) ∧ c384.decP (addL P1 P2) = rcbAdd c384.bF (c384.decP P1) (c384.decP P2) :=
  Curve.addWith_dec c384.fieldOk c384.bLimbs_lt c384.b_ok P1 P2 h1 h2

theorem doubleL_dec (P : MPoint 6) (h : c384.LtP P) :
    c384.LtP (doubleL P) ∧ c384.decP (doubleL P) = rcbDouble c384.bF (c384.decP P) :=
  Curve.doubleWith_dec c384.fieldOk c384.bLimbs_lt c384.b_ok P h

/-- Concrete limbs for the guards. -/
private def tv (k : UInt64) : V := #v[k, k + 1, k + 2, k + 3, k + 4, k + 5]

/-- A concrete point for the guards. -/
private def tp (k : UInt64) : MPoint 6 := ⟨tv k, tv (k + 6), tv (k + 12)⟩

-- The harness lays the points out as `lay` does, and the guards' run is the
-- harness's: `nCall` reads the result back through the pointer fields.
#guard Phase1.Nistec.layoutOps true [ptP (tp 1), ptP (tp 19), ptP (tp 37)] ==
  lay [tp 1, tp 19, tp 37]
#guard nCall p384Prog Phase1.Nistec.c384 "P384Point.Add" [ptP (tp 1), ptP (tp 19), ptP (tp 37)]
    [0, 1, 2] [] == some [ptP (addL (tp 19) (tp 37)), ptP (tp 19), ptP (tp 37)]

/-! ## `Add`

  `q.Add(p1, p2)` with three distinct operands, `q.Add(q, q)` and
  `q.Add(q, p2)`. -/

#guard obs 13 (runNistecS p384ElemStubs p384Prog p384Vars "P384Point.Add"
    ([0, 1, 2].map (GoValue.hptr · []) ++ []) (lay [tp 1, tp 19, tp 37])) ==
  some (some (.hptr 0 []), lay [addL (tp 19) (tp 37), tp 19, tp 37] ++ [bVal])
#guard obs 13 (runNistec p384Prog p384Vars "P384Point.Add"
    ([0, 1, 2].map (GoValue.hptr · []) ++ []) (lay [tp 1, tp 19, tp 37])) ==
  some (some (.hptr 0 []), lay [addL (tp 19) (tp 37), tp 19, tp 37] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl add_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (q P1 P2 : MPoint 6),
    obs 13 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) p384Prog p384Vars
      "P384Point.Add" ([0, 1, 2].map (GoValue.hptr · []) ++ []) (lay [etaP q, etaP P1, etaP P2])) =
    some (some (.hptr 0 []), lay [addLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P1) (etaP P2),
      etaP P1, etaP P2] ++ [bVal])

theorem add_obs (q P1 P2 : MPoint 6) :
    obs 13 (runNistec p384Prog p384Vars "P384Point.Add" ([0, 1, 2].map (GoValue.hptr · []) ++ [])
      (lay [q, P1, P2])) =
    some (some (.hptr 0 []), lay [addL P1 P2, P1, P2] ++ [bVal]) := by
  rw [runNistec_eq_S p384ElemStubs_sound, p384ElemStubs_eq]
  have h := add_lit fmul fsq fadd fsub q P1 P2
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-- `q.Add(p1, p2)` on any limbs: the run returns and leaves Algorithm 4, at
    the field operations, in `q`'s coordinate cells. -/
theorem add_run (q P1 P2 : MPoint 6) :
    nCall p384Prog Phase1.Nistec.c384 "P384Point.Add" [ptP q, ptP P1, ptP P2] [0, 1, 2] [] =
      some [ptP (addL P1 P2), ptP P1, ptP P2] := by
  refine nCallP_of_obs p384Vars_vals (layoutOps_lay [q, P1, P2]) ?_ (add_obs q P1 P2) ?_ ?_ ?_
    rfl ?_ <;> lay_simp

/-- `q.Add(p1, p2)`, coordinates below p: the run returns, the result is
    below p and decodes to Algorithm 4 of the decoded inputs. -/
theorem add_correct (q P1 P2 : MPoint 6) (h1 : c384.LtP P1) (h2 : c384.LtP P2) :
    ∃ R : MPoint 6,
      nCall p384Prog Phase1.Nistec.c384 "P384Point.Add" [ptP q, ptP P1, ptP P2] [0, 1, 2] [] =
        some [ptP R, ptP P1, ptP P2] ∧
      c384.LtP R ∧ c384.decP R = rcbAdd c384.bF (c384.decP P1) (c384.decP P2) :=
  ⟨addL P1 P2, add_run q P1 P2, addL_dec P1 P2 h1 h2⟩

#guard obs 5 (runNistecS p384ElemStubs p384Prog p384Vars "P384Point.Add"
    ([0, 0, 0].map (GoValue.hptr · []) ++ []) (lay [tp 19])) ==
  some (some (.hptr 0 []), lay [addL (tp 19) (tp 19)] ++ [bVal])
#guard obs 5 (runNistec p384Prog p384Vars "P384Point.Add"
    ([0, 0, 0].map (GoValue.hptr · []) ++ []) (lay [tp 19])) ==
  some (some (.hptr 0 []), lay [addL (tp 19) (tp 19)] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl add_alias_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (P : MPoint 6),
    obs 5 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) p384Prog p384Vars
      "P384Point.Add" ([0, 0, 0].map (GoValue.hptr · []) ++ []) (lay [etaP P])) =
    some (some (.hptr 0 []), lay [addLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P) (etaP P)] ++ [bVal])

theorem add_alias_obs (P : MPoint 6) :
    obs 5 (runNistec p384Prog p384Vars "P384Point.Add" ([0, 0, 0].map (GoValue.hptr · []) ++ [])
      (lay [P])) =
    some (some (.hptr 0 []), lay [addL P P] ++ [bVal]) := by
  rw [runNistec_eq_S p384ElemStubs_sound, p384ElemStubs_eq]
  have h := add_alias_lit fmul fsq fadd fsub P
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-- `q.Add(q, q)` on any limbs. -/
theorem add_alias_run (P : MPoint 6) :
    nCall p384Prog Phase1.Nistec.c384 "P384Point.Add" [ptP P] [0, 0, 0] [] =
      some [ptP (addL P P)] := by
  refine nCallP_of_obs p384Vars_vals (layoutOps_lay [P]) ?_ (add_alias_obs P) ?_ ?_ ?_
    rfl ?_ <;> lay_simp

/-- `q.Add(q, q)`, coordinates below p: Algorithm 4 of the decoded point with
    itself. Every operand of every field call is read before its receiver is
    written. -/
theorem add_alias (P : MPoint 6) (h : c384.LtP P) :
    ∃ R : MPoint 6,
      nCall p384Prog Phase1.Nistec.c384 "P384Point.Add" [ptP P] [0, 0, 0] [] = some [ptP R] ∧
      c384.LtP R ∧ c384.decP R = rcbAdd c384.bF (c384.decP P) (c384.decP P) :=
  ⟨addL P P, add_alias_run P, addL_dec P P h h⟩

#guard obs 9 (runNistecS p384ElemStubs p384Prog p384Vars "P384Point.Add"
    ([0, 0, 1].map (GoValue.hptr · []) ++ []) (lay [tp 19, tp 37])) ==
  some (some (.hptr 0 []), lay [addL (tp 19) (tp 37), tp 37] ++ [bVal])
#guard obs 9 (runNistec p384Prog p384Vars "P384Point.Add"
    ([0, 0, 1].map (GoValue.hptr · []) ++ []) (lay [tp 19, tp 37])) ==
  some (some (.hptr 0 []), lay [addL (tp 19) (tp 37), tp 37] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl add_alias_left_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V)
    (P1 P2 : MPoint 6),
    obs 9 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) p384Prog p384Vars
      "P384Point.Add" ([0, 0, 1].map (GoValue.hptr · []) ++ []) (lay [etaP P1, etaP P2])) =
    some (some (.hptr 0 []), lay [addLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P1) (etaP P2),
      etaP P2] ++ [bVal])

theorem add_alias_left_obs (P1 P2 : MPoint 6) :
    obs 9 (runNistec p384Prog p384Vars "P384Point.Add" ([0, 0, 1].map (GoValue.hptr · []) ++ [])
      (lay [P1, P2])) =
    some (some (.hptr 0 []), lay [addL P1 P2, P2] ++ [bVal]) := by
  rw [runNistec_eq_S p384ElemStubs_sound, p384ElemStubs_eq]
  have h := add_alias_left_lit fmul fsq fadd fsub P1 P2
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-- `q.Add(q, p2)` on any limbs. -/
theorem add_alias_left_run (P1 P2 : MPoint 6) :
    nCall p384Prog Phase1.Nistec.c384 "P384Point.Add" [ptP P1, ptP P2] [0, 0, 1] [] =
      some [ptP (addL P1 P2), ptP P2] := by
  refine nCallP_of_obs p384Vars_vals (layoutOps_lay [P1, P2]) ?_ (add_alias_left_obs P1 P2) ?_ ?_
    ?_ rfl ?_ <;> lay_simp

/-- `q.Add(q, p2)`, coordinates below p: Algorithm 4 of the decoded `q` and
    `p2`. -/
theorem add_alias_left (P1 P2 : MPoint 6) (h1 : c384.LtP P1) (h2 : c384.LtP P2) :
    ∃ R : MPoint 6,
      nCall p384Prog Phase1.Nistec.c384 "P384Point.Add" [ptP P1, ptP P2] [0, 0, 1] [] =
        some [ptP R, ptP P2] ∧
      c384.LtP R ∧ c384.decP R = rcbAdd c384.bF (c384.decP P1) (c384.decP P2) :=
  ⟨addL P1 P2, add_alias_left_run P1 P2, addL_dec P1 P2 h1 h2⟩

/-! `q.Add(p1, q)`, the receiver aliased with the second operand. Operand 0
  is the receiver and `p2`, operand 1 is `p1`. -/

#guard obs 9 (runNistecS p384ElemStubs p384Prog p384Vars "P384Point.Add"
    ([0, 1, 0].map (GoValue.hptr · []) ++ []) (lay [tp 37, tp 19])) ==
  some (some (.hptr 0 []), lay [addL (tp 19) (tp 37), tp 19] ++ [bVal])
#guard obs 9 (runNistec p384Prog p384Vars "P384Point.Add"
    ([0, 1, 0].map (GoValue.hptr · []) ++ []) (lay [tp 37, tp 19])) ==
  some (some (.hptr 0 []), lay [addL (tp 19) (tp 37), tp 19] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl add_alias_right_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V)
    (P1 P2 : MPoint 6),
    obs 9 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) p384Prog p384Vars
      "P384Point.Add" ([0, 1, 0].map (GoValue.hptr · []) ++ []) (lay [etaP P2, etaP P1])) =
    some (some (.hptr 0 []), lay [addLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P1) (etaP P2),
      etaP P1] ++ [bVal])

theorem add_alias_right_obs (P1 P2 : MPoint 6) :
    obs 9 (runNistec p384Prog p384Vars "P384Point.Add" ([0, 1, 0].map (GoValue.hptr · []) ++ [])
      (lay [P2, P1])) =
    some (some (.hptr 0 []), lay [addL P1 P2, P1] ++ [bVal]) := by
  rw [runNistec_eq_S p384ElemStubs_sound, p384ElemStubs_eq]
  have h := add_alias_right_lit fmul fsq fadd fsub P1 P2
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-- `q.Add(p1, q)` on any limbs. -/
theorem add_alias_right_run (P1 P2 : MPoint 6) :
    nCall p384Prog Phase1.Nistec.c384 "P384Point.Add" [ptP P2, ptP P1] [0, 1, 0] [] =
      some [ptP (addL P1 P2), ptP P1] := by
  refine nCallP_of_obs p384Vars_vals (layoutOps_lay [P2, P1]) ?_ (add_alias_right_obs P1 P2) ?_
    ?_ ?_ rfl ?_ <;> lay_simp

/-- `q.Add(p1, q)`, coordinates below p: Algorithm 4 of the decoded `p1` and
    `q`. -/
theorem add_alias_right (P1 P2 : MPoint 6) (h1 : c384.LtP P1) (h2 : c384.LtP P2) :
    ∃ R : MPoint 6,
      nCall p384Prog Phase1.Nistec.c384 "P384Point.Add" [ptP P2, ptP P1] [0, 1, 0] [] =
        some [ptP R, ptP P1] ∧
      c384.LtP R ∧ c384.decP R = rcbAdd c384.bF (c384.decP P1) (c384.decP P2) :=
  ⟨addL P1 P2, add_alias_right_run P1 P2, addL_dec P1 P2 h1 h2⟩

/-! ## `Double`

  `q.Double(p)` with two distinct operands, and `q.Double(q)`. -/

#guard obs 9 (runNistecS p384ElemStubs p384Prog p384Vars "P384Point.Double"
    ([0, 1].map (GoValue.hptr · []) ++ []) (lay [tp 1, tp 19])) ==
  some (some (.hptr 0 []), lay [doubleL (tp 19), tp 19] ++ [bVal])
#guard obs 9 (runNistec p384Prog p384Vars "P384Point.Double"
    ([0, 1].map (GoValue.hptr · []) ++ []) (lay [tp 1, tp 19])) ==
  some (some (.hptr 0 []), lay [doubleL (tp 19), tp 19] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl double_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (q P : MPoint 6),
    obs 9 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) p384Prog p384Vars
      "P384Point.Double" ([0, 1].map (GoValue.hptr · []) ++ []) (lay [etaP q, etaP P])) =
    some (some (.hptr 0 []), lay [doubleLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (eta1 Fq) (etaP P),
      etaP P] ++ [bVal])

theorem double_obs (q P : MPoint 6) :
    obs 9 (runNistec p384Prog p384Vars "P384Point.Double" ([0, 1].map (GoValue.hptr · []) ++ [])
      (lay [q, P])) =
    some (some (.hptr 0 []), lay [doubleL P, P] ++ [bVal]) := by
  rw [runNistec_eq_S p384ElemStubs_sound, p384ElemStubs_eq]
  have h := double_lit fmul fsq fadd fsub q P
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-- `q.Double(p)` on any limbs: Algorithm 6 at the field operations. -/
theorem double_run (q P : MPoint 6) :
    nCall p384Prog Phase1.Nistec.c384 "P384Point.Double" [ptP q, ptP P] [0, 1] [] =
      some [ptP (doubleL P), ptP P] := by
  refine nCallP_of_obs p384Vars_vals (layoutOps_lay [q, P]) ?_ (double_obs q P) ?_ ?_ ?_
    rfl ?_ <;> lay_simp

/-- `q.Double(p)`, coordinates below p: Algorithm 6 of the decoded input. -/
theorem double_correct (q P : MPoint 6) (h : c384.LtP P) :
    ∃ R : MPoint 6,
      nCall p384Prog Phase1.Nistec.c384 "P384Point.Double" [ptP q, ptP P] [0, 1] [] =
        some [ptP R, ptP P] ∧
      c384.LtP R ∧ c384.decP R = rcbDouble c384.bF (c384.decP P) :=
  ⟨doubleL P, double_run q P, doubleL_dec P h⟩

#guard obs 5 (runNistecS p384ElemStubs p384Prog p384Vars "P384Point.Double"
    ([0, 0].map (GoValue.hptr · []) ++ []) (lay [tp 19])) ==
  some (some (.hptr 0 []), lay [doubleL (tp 19)] ++ [bVal])
#guard obs 5 (runNistec p384Prog p384Vars "P384Point.Double"
    ([0, 0].map (GoValue.hptr · []) ++ []) (lay [tp 19])) ==
  some (some (.hptr 0 []), lay [doubleL (tp 19)] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl double_alias_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (P : MPoint 6),
    obs 5 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) p384Prog p384Vars
      "P384Point.Double" ([0, 0].map (GoValue.hptr · []) ++ []) (lay [etaP P])) =
    some (some (.hptr 0 []),
      lay [doubleLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (eta1 Fq) (etaP P)] ++ [bVal])

theorem double_alias_obs (P : MPoint 6) :
    obs 5 (runNistec p384Prog p384Vars "P384Point.Double" ([0, 0].map (GoValue.hptr · []) ++ [])
      (lay [P])) =
    some (some (.hptr 0 []), lay [doubleL P] ++ [bVal]) := by
  rw [runNistec_eq_S p384ElemStubs_sound, p384ElemStubs_eq]
  have h := double_alias_lit fmul fsq fadd fsub P
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-- `q.Double(q)` on any limbs. -/
theorem double_alias_run (P : MPoint 6) :
    nCall p384Prog Phase1.Nistec.c384 "P384Point.Double" [ptP P] [0, 0] [] =
      some [ptP (doubleL P)] := by
  refine nCallP_of_obs p384Vars_vals (layoutOps_lay [P]) ?_ (double_alias_obs P) ?_ ?_ ?_
    rfl ?_ <;> lay_simp

/-- `q.Double(q)`, coordinates below p: Algorithm 6 of the decoded point. -/
theorem double_alias (P : MPoint 6) (h : c384.LtP P) :
    ∃ R : MPoint 6,
      nCall p384Prog Phase1.Nistec.c384 "P384Point.Double" [ptP P] [0, 0] [] = some [ptP R] ∧
      c384.LtP R ∧ c384.decP R = rcbDouble c384.bF (c384.decP P) :=
  ⟨doubleL P, double_alias_run P, doubleL_dec P h⟩

/-! ## `Select`

  `q.Select(p1, p2, c)`: `p1` if c = 1, `p2` if c = 0. The `Select` stub
  computes `modSelect c` itself, so each condition has its own check. -/

#guard obs 13 (runNistecS p384ElemStubs p384Prog p384Vars "P384Point.Select"
    ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 0]) (lay [tp 1, tp 19, tp 37])) ==
  some (some (.hptr 0 []), lay [tp 37, tp 19, tp 37] ++ [bVal])
#guard obs 13 (runNistec p384Prog p384Vars "P384Point.Select"
    ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 0]) (lay [tp 1, tp 19, tp 37])) ==
  some (some (.hptr 0 []), lay [tp 37, tp 19, tp 37] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select0_lit : ∀ (q P1 P2 : MPoint 6),
    obs 13 (runNistecS p384ElemStubs p384Prog p384Vars "P384Point.Select"
      ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 0]) (lay [etaP q, etaP P1, etaP P2])) =
    some (some (.hptr 0 []), lay [selP 0 (etaP P1) (etaP P2), etaP P1, etaP P2] ++ [bVal])

#guard obs 13 (runNistecS p384ElemStubs p384Prog p384Vars "P384Point.Select"
    ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 1]) (lay [tp 1, tp 19, tp 37])) ==
  some (some (.hptr 0 []), lay [tp 19, tp 19, tp 37] ++ [bVal])
#guard obs 13 (runNistec p384Prog p384Vars "P384Point.Select"
    ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 1]) (lay [tp 1, tp 19, tp 37])) ==
  some (some (.hptr 0 []), lay [tp 19, tp 19, tp 37] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select1_lit : ∀ (q P1 P2 : MPoint 6),
    obs 13 (runNistecS p384ElemStubs p384Prog p384Vars "P384Point.Select"
      ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 1]) (lay [etaP q, etaP P1, etaP P2])) =
    some (some (.hptr 0 []), lay [selP 1 (etaP P1) (etaP P2), etaP P1, etaP P2] ++ [bVal])

-- The condition 0 is not 1 (used by `decide` below).
#guard (0 : Int64) != 1

theorem select_obs (q P1 P2 : MPoint 6) (c : Int64) (hc : c = 0 ∨ c = 1) :
    obs 13 (runNistec p384Prog p384Vars "P384Point.Select"
      ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 c]) (lay [q, P1, P2])) =
    some (some (.hptr 0 []), lay [if c = 1 then P1 else P2, P1, P2] ++ [bVal]) := by
  rw [runNistec_eq_S p384ElemStubs_sound]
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
theorem select_run (q P1 P2 : MPoint 6) (c : Int64) (hc : c = 0 ∨ c = 1) :
    nCall p384Prog Phase1.Nistec.c384 "P384Point.Select" [ptP q, ptP P1, ptP P2] [0, 1, 2]
      [.i64 c] = some [ptP (if c = 1 then P1 else P2), ptP P1, ptP P2] := by
  refine nCallP_of_obs p384Vars_vals (layoutOps_lay [q, P1, P2]) ?_ (select_obs q P1 P2 c hc) ?_
    ?_ ?_ rfl ?_ <;> lay_simp

/-- `q.Select(p1, p2, c)`, c ∈ {0, 1}, coordinates below p: `p1` if c = 1,
    `p2` if c = 0. -/
theorem select_correct (q P1 P2 : MPoint 6) (c : Int64) (hc : c = 0 ∨ c = 1)
    (h1 : c384.LtP P1) (h2 : c384.LtP P2) :
    ∃ R : MPoint 6,
      nCall p384Prog Phase1.Nistec.c384 "P384Point.Select" [ptP q, ptP P1, ptP P2] [0, 1, 2]
        [.i64 c] = some [ptP R, ptP P1, ptP P2] ∧
      c384.LtP R ∧ c384.decP R = if c = 1 then c384.decP P1 else c384.decP P2 :=
  ⟨if c = 1 then P1 else P2, select_run q P1 P2 c hc, by by_cases h : c = 1 <;> simp [h, h1, h2]⟩

/-! `p.Select(p1, p, c)`, the receiver aliased with the second operand, as the
  table lookup `p384Table.Select` calls it (`p.Select(table[i-1], p, cond)`):
  each coordinate's `Select` has its receiver and second operand in the same
  cell. Operand 0 is the receiver and `p2`, operand 1 is `p1`. -/

#guard obs 9 (runNistecS p384ElemStubs p384Prog p384Vars "P384Point.Select"
    ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 0]) (lay [tp 37, tp 19])) ==
  some (some (.hptr 0 []), lay [tp 37, tp 19] ++ [bVal])
#guard obs 9 (runNistec p384Prog p384Vars "P384Point.Select"
    ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 0]) (lay [tp 37, tp 19])) ==
  some (some (.hptr 0 []), lay [tp 37, tp 19] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select_alias0_lit : ∀ (P1 P2 : MPoint 6),
    obs 9 (runNistecS p384ElemStubs p384Prog p384Vars "P384Point.Select"
      ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 0]) (lay [etaP P2, etaP P1])) =
    some (some (.hptr 0 []), lay [selP 0 (etaP P1) (etaP P2), etaP P1] ++ [bVal])

#guard obs 9 (runNistecS p384ElemStubs p384Prog p384Vars "P384Point.Select"
    ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 1]) (lay [tp 37, tp 19])) ==
  some (some (.hptr 0 []), lay [tp 19, tp 19] ++ [bVal])
#guard obs 9 (runNistec p384Prog p384Vars "P384Point.Select"
    ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 1]) (lay [tp 37, tp 19])) ==
  some (some (.hptr 0 []), lay [tp 19, tp 19] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select_alias1_lit : ∀ (P1 P2 : MPoint 6),
    obs 9 (runNistecS p384ElemStubs p384Prog p384Vars "P384Point.Select"
      ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 1]) (lay [etaP P2, etaP P1])) =
    some (some (.hptr 0 []), lay [selP 1 (etaP P1) (etaP P2), etaP P1] ++ [bVal])

-- The condition 0 is not 1 (used by `decide` below).
#guard (0 : Int64) != 1

theorem select_alias_obs (P1 P2 : MPoint 6) (c : Int64) (hc : c = 0 ∨ c = 1) :
    obs 9 (runNistec p384Prog p384Vars "P384Point.Select"
      ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 c]) (lay [P2, P1])) =
    some (some (.hptr 0 []), lay [if c = 1 then P1 else P2, P1] ++ [bVal]) := by
  rw [runNistec_eq_S p384ElemStubs_sound]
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
theorem select_alias_run (P1 P2 : MPoint 6) (c : Int64) (hc : c = 0 ∨ c = 1) :
    nCall p384Prog Phase1.Nistec.c384 "P384Point.Select" [ptP P2, ptP P1] [0, 1, 0] [.i64 c] =
      some [ptP (if c = 1 then P1 else P2), ptP P1] := by
  refine nCallP_of_obs p384Vars_vals (layoutOps_lay [P2, P1]) ?_ (select_alias_obs P1 P2 c hc) ?_
    ?_ ?_ rfl ?_ <;> lay_simp

/-- `p.Select(p1, p, c)`, c ∈ {0, 1}, coordinates below p: `p1` if c = 1,
    `p` as it was if c = 0. -/
theorem select_alias (P1 P2 : MPoint 6) (c : Int64) (hc : c = 0 ∨ c = 1)
    (h1 : c384.LtP P1) (h2 : c384.LtP P2) :
    ∃ R : MPoint 6,
      nCall p384Prog Phase1.Nistec.c384 "P384Point.Select" [ptP P2, ptP P1] [0, 1, 0] [.i64 c] =
        some [ptP R, ptP P1] ∧
      c384.LtP R ∧ c384.decP R = if c = 1 then c384.decP P1 else c384.decP P2 :=
  ⟨if c = 1 then P1 else P2, select_alias_run P1 P2 c hc, by by_cases h : c = 1 <;> simp [h, h1, h2]⟩

end Go.Gate.P384Points
