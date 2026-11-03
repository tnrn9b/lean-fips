import GoFips140Lean.Go.KernelRfl
import GoFips140Lean.Gate.P521Any
import GoFips140Lean.Gate.PtrPoints
import GoFips140Lean.Spec.Decode

/-! # The P-521 point functions, at the level of formulas

For points whose coordinates are below p, each P-521 point function, run by
the nistec harness (`nCall`, GoFips140Lean/Phase1/NistecHarness.lean) on the
linked program `p521Prog`, returns normally, leaves every output coordinate
below p, and its result decoded out of the Montgomery domain (`c521.decP`,
GoFips140Lean/Spec/Curve.lean) is the complete formula of eprint 2015/1060
applied to the decoded inputs (GoFips140Lean/Spec/RCB.lean):

| function | decoded result |
|---|---|
| `q.Add(p1, p2)` | Algorithm 4 (`rcbAdd`) |
| `q.Double(p)` | Algorithm 6 (`rcbDouble`) |
| `q.Select(p1, p2, c)`, c ∈ {0, 1} | `p1` if c = 1, `p2` if c = 0 |

The curve constant is `c521.bF`, the b of SP 800-186 §3.2.1.5; the limbs
of `_p521B` decode to it (`c521.b_ok`).

The aliased calls go1.24.7's p521.go makes, `p.Add(p, t)`, `p.Double(p)`
and `p.Select(table[i-1], p, cond)` (in `p521Table.Select`), are stated as
well (`add_alias_left`, `double_alias`, `select_alias`), plus `q.Add(q, q)`
and `q.Add(p1, q)` (`add_alias`, `add_alias_right`), calls go1.24.7 does not
make. P-521 has no `AddAffine`, `Negate` or `Projective`.

A P-521 point holds its coordinates through three pointers
(`x, y, z *fiat.P521Element`). The harness lays each point operand out as a
cell of three heap pointers, with the coordinate cells after all the operands
(`lay`, GoFips140Lean/Gate/PtrPoints.lean), and reads each operand back
through its pointer fields (`viewOf`).

## How

As GoFips140Lean/Gate/P384Points.lean:

1. **Patched calls.** By `stubbed_eq` and `p521ElemStubs_sound`
   (GoFips140Lean/Gate/P521Any.lean), `runNistec` equals the run in which
   every call of an Element method is answered by its stub
   (`PointRun.runNistec_eq_S`). The fiat bodies of `p521Mul` and
   `p521Square` (1510 statements each) are reached only through that
   soundness theorem, never reduced here.
2. **One kernel check per function, with the field operations left
   abstract.** `stubsF Fm Fq Fa Fs` answers `Mul`, `Square`, `Add` and `Sub`
   with arbitrary functions, and `p521ElemStubs` is `stubsF` at `montMul`
   and `montSquare` (at `Curves.p521.m'`), `modAdd` and `modSub`, by `rfl`.
   Each `*_lit` is a `kernel_rfl` for all four functions and all input
   limbs, so it pins the order of Go's field operations: the run returns the
   generic algorithm (`rcbAddWith`, `rcbDoubleWith`) at those functions.
   Each function is wrapped in `eta9` so that a result a stub writes can be
   read back by the next stub without knowing the function.
3. **The harness.** `nCallP_of_obs` (PtrPoints.lean) derives `nCall`'s
   result from what the run leaves in the operand, coordinate and `_p521B`
   cells (`PointRun.obs`).
4. **Decoding.** `Curve.addWith_dec` and `Curve.doubleWith_dec`
   (GoFips140Lean/Spec/Decode.lean), at `c521.fieldOk`, `c521.bLimbs_lt`
   and `c521.b_ok`.

Every `kernel_rfl` is preceded by `#guard`s on concrete limbs: the stubbed
run and the real run (`runNistec`, every field call running its fiat body)
both give the right-hand side at the real field operations. `Select` is
guarded at both conditions, in both its distinct and its aliased form.

## Where a stub declines

None of the field calls these functions make is declined. Every pointer
argument is a heap pointer to an Element: a point operand's pointer field,
which names one of the coordinate cells, a `new` Element, or `_p521B`'s
cell. Any two are equal (the same coordinate cell, when operands are
aliased) or disjoint, the fuel is `nistecFuel`, and every condition passed to
`Select` is the theorem's 0 or 1. A declined call would leave the stubbed run
with the fiat body inline, whose result is not the abstract function's, and
the `kernel_rfl` would be refused. `Set` has no stub and runs its body.
-/

namespace Go.Gate.P521Points

open Go Go.Compose Go.Arith Go.Gate.ElemAny Go.Gate.P521Any Go.Gate.PtrPoints Go.Spec
open Go.Phase1.NistecFiat (elementValue)
open Go.Phase1.Nistec (p521Prog p521Vars runNistec nCall)
open Go.Gate.PointRun

/-! ## Abstract field operations -/

/-- A P-521 Element's limbs. -/
abbrev V := Vector UInt64 9

/-- `v` rebuilt from its nine limbs. -/
def eta9 (v : V) : V := #v[v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8]]

/-- A two-operand field operation whose result is rebuilt from its limbs. -/
def eta2 (F : V → V → V) (a b : V) : V := eta9 (F a b)

/-- A one-operand field operation whose result is rebuilt from its limbs. -/
def eta1 (F : V → V) (a : V) : V := eta9 (F a)

theorem eta9_eq (v : V) : eta9 v = v := (P521Rows.vec9_eta v).symm

theorem eta2_eq (F : V → V → V) : eta2 F = F := by
  funext a b; exact eta9_eq _

theorem eta1_eq (F : V → V) : eta1 F = F := by
  funext a; exact eta9_eq _

/-- The P-521 Element-method stubs with the field operations given as
    arguments: `Mul` by `Fm`, `Square` by `Fq`, `Add` by `Fa`, `Sub` by `Fs`;
    `Select` by `modSelect`, as in `p521ElemStubs`. -/
def stubsF (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) : List (String × Stub) :=
  [ ("P521Element.Mul", stub3 9 Fm), ("P521Element.Square", stub2 9 Fq),
    ("P521Element.Add", stub3 9 Fa), ("P521Element.Sub", stub3 9 Fs),
    ("P521Element.Select", stubSelect 9) ]

/-- The field operations of P-521 as the stubs compute them. -/
abbrev fmul : V → V → V := montMul Curves.p521.p Curves.p521.m'
abbrev fsq : V → V := montSquare Curves.p521.p Curves.p521.m'
abbrev fadd : V → V → V := modAdd Curves.p521.p
abbrev fsub : V → V → V := modSub Curves.p521.p

theorem p521ElemStubs_eq : p521ElemStubs = stubsF fmul fsq fadd fsub := rfl

/-! ## The algorithms on limbs -/

/-- `_p521B`'s limbs. -/
abbrev bL : V := Phase1.Nistec.Vars.p521BLimbs

/-- The value of `_p521B`'s cell. -/
abbrev bVal : GoValue := elementValue bL

theorem p521Vars_vals : p521Vars.map Prod.snd = [bVal] := rfl

/-- Algorithm 4 on limbs at the field operations `Fm`, `Fa`, `Fs`. -/
def addLF (Fm Fa Fs : V → V → V) (P1 P2 : MPoint 9) : MPoint 9 :=
  .ofTriple (rcbAddWith Fm Fa Fs bL P1.x P1.y P1.z P2.x P2.y P2.z)

/-- Algorithm 6 on limbs at the field operations `Fm`, `Fa`, `Fs`, `Fq`. -/
def doubleLF (Fm Fa Fs : V → V → V) (Fq : V → V) (P : MPoint 9) : MPoint 9 :=
  .ofTriple (rcbDoubleWith Fm Fa Fs Fq bL P.x P.y P.z)

/-- Algorithm 4 on limbs, as `Add` computes it. -/
def addL (P1 P2 : MPoint 9) : MPoint 9 := addLF fmul fadd fsub P1 P2

/-- Algorithm 6 on limbs, as `Double` computes it. -/
def doubleL (P : MPoint 9) : MPoint 9 := doubleLF fmul fadd fsub fsq P

/-- Every coordinate rebuilt from its limbs (`eta9`). -/
def etaP (P : MPoint 9) : MPoint 9 := ⟨eta9 P.x, eta9 P.y, eta9 P.z⟩

theorem etaP_eq (P : MPoint 9) : etaP P = P := by
  simp only [etaP, eta9_eq]

theorem addL_dec (P1 P2 : MPoint 9) (h1 : c521.LtP P1) (h2 : c521.LtP P2) :
    c521.LtP (addL P1 P2) ∧ c521.decP (addL P1 P2) = rcbAdd c521.bF (c521.decP P1) (c521.decP P2) :=
  Curve.addWith_dec c521.fieldOk c521.bLimbs_lt c521.b_ok P1 P2 h1 h2

theorem doubleL_dec (P : MPoint 9) (h : c521.LtP P) :
    c521.LtP (doubleL P) ∧ c521.decP (doubleL P) = rcbDouble c521.bF (c521.decP P) :=
  Curve.doubleWith_dec c521.fieldOk c521.bLimbs_lt c521.b_ok P h

/-- Concrete limbs for the guards. -/
private def tv (k : UInt64) : V :=
  #v[k, k + 1, k + 2, k + 3, k + 4, k + 5, k + 6, k + 7, k + 8]

/-- A concrete point for the guards. -/
private def tp (k : UInt64) : MPoint 9 := ⟨tv k, tv (k + 9), tv (k + 18)⟩

/-- Field operations other than P-521's, for the guards below that no field
    call is declined: with a declined call the run would compute that call
    with the fiat body, not with these. -/
private abbrev gm : V → V → V := eta2 fsub
private abbrev gq : V → V := eta1 fun a => fadd a a
private abbrev ga : V → V → V := eta2 fmul
private abbrev gs : V → V → V := eta2 fadd

-- The harness lays the points out as `lay` does, and the guards' run is the
-- harness's: `nCall` reads the result back through the pointer fields.
#guard Phase1.Nistec.layoutOps true [ptP (tp 1), ptP (tp 28), ptP (tp 55)] ==
  lay [tp 1, tp 28, tp 55]
#guard nCall p521Prog Phase1.Nistec.c521 "P521Point.Add" [ptP (tp 1), ptP (tp 28), ptP (tp 55)]
    [0, 1, 2] [] == some [ptP (addL (tp 28) (tp 55)), ptP (tp 28), ptP (tp 55)]

/-! ## `Add`

  `q.Add(p1, p2)` with three distinct operands, `q.Add(q, q)` and
  `q.Add(q, p2)`. -/

#guard obs 13 (runNistecS p521ElemStubs p521Prog p521Vars "P521Point.Add"
    ([0, 1, 2].map (GoValue.hptr · []) ++ []) (lay [tp 1, tp 28, tp 55])) ==
  some (some (.hptr 0 []), lay [addL (tp 28) (tp 55), tp 28, tp 55] ++ [bVal])
#guard obs 13 (runNistec p521Prog p521Vars "P521Point.Add"
    ([0, 1, 2].map (GoValue.hptr · []) ++ []) (lay [tp 1, tp 28, tp 55])) ==
  some (some (.hptr 0 []), lay [addL (tp 28) (tp 55), tp 28, tp 55] ++ [bVal])

-- The same run with other field operations: no field call is declined.
#guard obs 13 (runNistecS (stubsF gm gq ga gs) p521Prog p521Vars "P521Point.Add"
    ([0, 1, 2].map (GoValue.hptr · []) ++ []) (lay [etaP (tp 1), etaP (tp 28), etaP (tp 55)])) ==
  some (some (.hptr 0 []), lay [addLF gm ga gs (etaP (tp 28)) (etaP (tp 55)), etaP (tp 28), etaP (tp 55)] ++ [bVal])
-- and differs from the run at P-521's field operations.
#guard obs 13 (runNistecS (stubsF gm gq ga gs) p521Prog p521Vars "P521Point.Add"
    ([0, 1, 2].map (GoValue.hptr · []) ++ []) (lay [etaP (tp 1), etaP (tp 28), etaP (tp 55)])) !=
  obs 13 (runNistecS p521ElemStubs p521Prog p521Vars "P521Point.Add"
    ([0, 1, 2].map (GoValue.hptr · []) ++ []) (lay [etaP (tp 1), etaP (tp 28), etaP (tp 55)]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl add_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (q P1 P2 : MPoint 9),
    obs 13 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) p521Prog p521Vars
      "P521Point.Add" ([0, 1, 2].map (GoValue.hptr · []) ++ []) (lay [etaP q, etaP P1, etaP P2])) =
    some (some (.hptr 0 []), lay [addLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P1) (etaP P2),
      etaP P1, etaP P2] ++ [bVal])

theorem add_obs (q P1 P2 : MPoint 9) :
    obs 13 (runNistec p521Prog p521Vars "P521Point.Add" ([0, 1, 2].map (GoValue.hptr · []) ++ [])
      (lay [q, P1, P2])) =
    some (some (.hptr 0 []), lay [addL P1 P2, P1, P2] ++ [bVal]) := by
  rw [runNistec_eq_S p521ElemStubs_sound, p521ElemStubs_eq]
  have h := add_lit fmul fsq fadd fsub q P1 P2
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-- `q.Add(p1, p2)` on any limbs: the run returns and leaves Algorithm 4, at
    the field operations, in `q`'s coordinate cells. -/
theorem add_run (q P1 P2 : MPoint 9) :
    nCall p521Prog Phase1.Nistec.c521 "P521Point.Add" [ptP q, ptP P1, ptP P2] [0, 1, 2] [] =
      some [ptP (addL P1 P2), ptP P1, ptP P2] := by
  refine nCallP_of_obs p521Vars_vals (layoutOps_lay [q, P1, P2]) ?_ (add_obs q P1 P2) ?_ ?_ ?_
    rfl ?_ <;> lay_simp

/-- `q.Add(p1, p2)`, coordinates below p: the run returns, the result is
    below p and decodes to Algorithm 4 of the decoded inputs. -/
theorem add_correct (q P1 P2 : MPoint 9) (h1 : c521.LtP P1) (h2 : c521.LtP P2) :
    ∃ R : MPoint 9,
      nCall p521Prog Phase1.Nistec.c521 "P521Point.Add" [ptP q, ptP P1, ptP P2] [0, 1, 2] [] =
        some [ptP R, ptP P1, ptP P2] ∧
      c521.LtP R ∧ c521.decP R = rcbAdd c521.bF (c521.decP P1) (c521.decP P2) :=
  ⟨addL P1 P2, add_run q P1 P2, addL_dec P1 P2 h1 h2⟩

#guard obs 5 (runNistecS p521ElemStubs p521Prog p521Vars "P521Point.Add"
    ([0, 0, 0].map (GoValue.hptr · []) ++ []) (lay [tp 28])) ==
  some (some (.hptr 0 []), lay [addL (tp 28) (tp 28)] ++ [bVal])
#guard obs 5 (runNistec p521Prog p521Vars "P521Point.Add"
    ([0, 0, 0].map (GoValue.hptr · []) ++ []) (lay [tp 28])) ==
  some (some (.hptr 0 []), lay [addL (tp 28) (tp 28)] ++ [bVal])

-- The same run with other field operations: no field call is declined.
#guard obs 5 (runNistecS (stubsF gm gq ga gs) p521Prog p521Vars "P521Point.Add"
    ([0, 0, 0].map (GoValue.hptr · []) ++ []) (lay [etaP (tp 28)])) ==
  some (some (.hptr 0 []), lay [addLF gm ga gs (etaP (tp 28)) (etaP (tp 28))] ++ [bVal])
-- and differs from the run at P-521's field operations.
#guard obs 5 (runNistecS (stubsF gm gq ga gs) p521Prog p521Vars "P521Point.Add"
    ([0, 0, 0].map (GoValue.hptr · []) ++ []) (lay [etaP (tp 28)])) !=
  obs 5 (runNistecS p521ElemStubs p521Prog p521Vars "P521Point.Add"
    ([0, 0, 0].map (GoValue.hptr · []) ++ []) (lay [etaP (tp 28)]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl add_alias_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (P : MPoint 9),
    obs 5 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) p521Prog p521Vars
      "P521Point.Add" ([0, 0, 0].map (GoValue.hptr · []) ++ []) (lay [etaP P])) =
    some (some (.hptr 0 []), lay [addLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P) (etaP P)] ++ [bVal])

theorem add_alias_obs (P : MPoint 9) :
    obs 5 (runNistec p521Prog p521Vars "P521Point.Add" ([0, 0, 0].map (GoValue.hptr · []) ++ [])
      (lay [P])) =
    some (some (.hptr 0 []), lay [addL P P] ++ [bVal]) := by
  rw [runNistec_eq_S p521ElemStubs_sound, p521ElemStubs_eq]
  have h := add_alias_lit fmul fsq fadd fsub P
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-- `q.Add(q, q)` on any limbs. -/
theorem add_alias_run (P : MPoint 9) :
    nCall p521Prog Phase1.Nistec.c521 "P521Point.Add" [ptP P] [0, 0, 0] [] =
      some [ptP (addL P P)] := by
  refine nCallP_of_obs p521Vars_vals (layoutOps_lay [P]) ?_ (add_alias_obs P) ?_ ?_ ?_
    rfl ?_ <;> lay_simp

/-- `q.Add(q, q)`, coordinates below p: Algorithm 4 of the decoded point with
    itself. Every operand of every field call is read before its receiver is
    written. go1.24.7 does not make this call. -/
theorem add_alias (P : MPoint 9) (h : c521.LtP P) :
    ∃ R : MPoint 9,
      nCall p521Prog Phase1.Nistec.c521 "P521Point.Add" [ptP P] [0, 0, 0] [] = some [ptP R] ∧
      c521.LtP R ∧ c521.decP R = rcbAdd c521.bF (c521.decP P) (c521.decP P) :=
  ⟨addL P P, add_alias_run P, addL_dec P P h h⟩

#guard obs 9 (runNistecS p521ElemStubs p521Prog p521Vars "P521Point.Add"
    ([0, 0, 1].map (GoValue.hptr · []) ++ []) (lay [tp 28, tp 55])) ==
  some (some (.hptr 0 []), lay [addL (tp 28) (tp 55), tp 55] ++ [bVal])
#guard obs 9 (runNistec p521Prog p521Vars "P521Point.Add"
    ([0, 0, 1].map (GoValue.hptr · []) ++ []) (lay [tp 28, tp 55])) ==
  some (some (.hptr 0 []), lay [addL (tp 28) (tp 55), tp 55] ++ [bVal])

-- The same run with other field operations: no field call is declined.
#guard obs 9 (runNistecS (stubsF gm gq ga gs) p521Prog p521Vars "P521Point.Add"
    ([0, 0, 1].map (GoValue.hptr · []) ++ []) (lay [etaP (tp 28), etaP (tp 55)])) ==
  some (some (.hptr 0 []), lay [addLF gm ga gs (etaP (tp 28)) (etaP (tp 55)), etaP (tp 55)] ++ [bVal])
-- and differs from the run at P-521's field operations.
#guard obs 9 (runNistecS (stubsF gm gq ga gs) p521Prog p521Vars "P521Point.Add"
    ([0, 0, 1].map (GoValue.hptr · []) ++ []) (lay [etaP (tp 28), etaP (tp 55)])) !=
  obs 9 (runNistecS p521ElemStubs p521Prog p521Vars "P521Point.Add"
    ([0, 0, 1].map (GoValue.hptr · []) ++ []) (lay [etaP (tp 28), etaP (tp 55)]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl add_alias_left_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V)
    (P1 P2 : MPoint 9),
    obs 9 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) p521Prog p521Vars
      "P521Point.Add" ([0, 0, 1].map (GoValue.hptr · []) ++ []) (lay [etaP P1, etaP P2])) =
    some (some (.hptr 0 []), lay [addLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P1) (etaP P2),
      etaP P2] ++ [bVal])

theorem add_alias_left_obs (P1 P2 : MPoint 9) :
    obs 9 (runNistec p521Prog p521Vars "P521Point.Add" ([0, 0, 1].map (GoValue.hptr · []) ++ [])
      (lay [P1, P2])) =
    some (some (.hptr 0 []), lay [addL P1 P2, P2] ++ [bVal]) := by
  rw [runNistec_eq_S p521ElemStubs_sound, p521ElemStubs_eq]
  have h := add_alias_left_lit fmul fsq fadd fsub P1 P2
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-- `q.Add(q, p2)` on any limbs. -/
theorem add_alias_left_run (P1 P2 : MPoint 9) :
    nCall p521Prog Phase1.Nistec.c521 "P521Point.Add" [ptP P1, ptP P2] [0, 0, 1] [] =
      some [ptP (addL P1 P2), ptP P2] := by
  refine nCallP_of_obs p521Vars_vals (layoutOps_lay [P1, P2]) ?_ (add_alias_left_obs P1 P2) ?_ ?_
    ?_ rfl ?_ <;> lay_simp

/-- `q.Add(q, p2)`, coordinates below p: Algorithm 4 of the decoded `q` and
    `p2`. go1.24.7's scalar multiplications make it as `p.Add(p, t)`. -/
theorem add_alias_left (P1 P2 : MPoint 9) (h1 : c521.LtP P1) (h2 : c521.LtP P2) :
    ∃ R : MPoint 9,
      nCall p521Prog Phase1.Nistec.c521 "P521Point.Add" [ptP P1, ptP P2] [0, 0, 1] [] =
        some [ptP R, ptP P2] ∧
      c521.LtP R ∧ c521.decP R = rcbAdd c521.bF (c521.decP P1) (c521.decP P2) :=
  ⟨addL P1 P2, add_alias_left_run P1 P2, addL_dec P1 P2 h1 h2⟩

/-! `q.Add(p1, q)`, the receiver aliased with the second operand. Operand 0
  is the receiver and `p2`, operand 1 is `p1`. -/

#guard obs 9 (runNistecS p521ElemStubs p521Prog p521Vars "P521Point.Add"
    ([0, 1, 0].map (GoValue.hptr · []) ++ []) (lay [tp 55, tp 28])) ==
  some (some (.hptr 0 []), lay [addL (tp 28) (tp 55), tp 28] ++ [bVal])
#guard obs 9 (runNistec p521Prog p521Vars "P521Point.Add"
    ([0, 1, 0].map (GoValue.hptr · []) ++ []) (lay [tp 55, tp 28])) ==
  some (some (.hptr 0 []), lay [addL (tp 28) (tp 55), tp 28] ++ [bVal])

-- The same run with other field operations: no field call is declined.
#guard obs 9 (runNistecS (stubsF gm gq ga gs) p521Prog p521Vars "P521Point.Add"
    ([0, 1, 0].map (GoValue.hptr · []) ++ []) (lay [etaP (tp 55), etaP (tp 28)])) ==
  some (some (.hptr 0 []), lay [addLF gm ga gs (etaP (tp 28)) (etaP (tp 55)), etaP (tp 28)] ++ [bVal])
-- and differs from the run at P-521's field operations.
#guard obs 9 (runNistecS (stubsF gm gq ga gs) p521Prog p521Vars "P521Point.Add"
    ([0, 1, 0].map (GoValue.hptr · []) ++ []) (lay [etaP (tp 55), etaP (tp 28)])) !=
  obs 9 (runNistecS p521ElemStubs p521Prog p521Vars "P521Point.Add"
    ([0, 1, 0].map (GoValue.hptr · []) ++ []) (lay [etaP (tp 55), etaP (tp 28)]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl add_alias_right_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V)
    (P1 P2 : MPoint 9),
    obs 9 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) p521Prog p521Vars
      "P521Point.Add" ([0, 1, 0].map (GoValue.hptr · []) ++ []) (lay [etaP P2, etaP P1])) =
    some (some (.hptr 0 []), lay [addLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P1) (etaP P2),
      etaP P1] ++ [bVal])

theorem add_alias_right_obs (P1 P2 : MPoint 9) :
    obs 9 (runNistec p521Prog p521Vars "P521Point.Add" ([0, 1, 0].map (GoValue.hptr · []) ++ [])
      (lay [P2, P1])) =
    some (some (.hptr 0 []), lay [addL P1 P2, P1] ++ [bVal]) := by
  rw [runNistec_eq_S p521ElemStubs_sound, p521ElemStubs_eq]
  have h := add_alias_right_lit fmul fsq fadd fsub P1 P2
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-- `q.Add(p1, q)` on any limbs. -/
theorem add_alias_right_run (P1 P2 : MPoint 9) :
    nCall p521Prog Phase1.Nistec.c521 "P521Point.Add" [ptP P2, ptP P1] [0, 1, 0] [] =
      some [ptP (addL P1 P2), ptP P1] := by
  refine nCallP_of_obs p521Vars_vals (layoutOps_lay [P2, P1]) ?_ (add_alias_right_obs P1 P2) ?_
    ?_ ?_ rfl ?_ <;> lay_simp

/-- `q.Add(p1, q)`, coordinates below p: Algorithm 4 of the decoded `p1` and
    `q`. go1.24.7 does not make this call. -/
theorem add_alias_right (P1 P2 : MPoint 9) (h1 : c521.LtP P1) (h2 : c521.LtP P2) :
    ∃ R : MPoint 9,
      nCall p521Prog Phase1.Nistec.c521 "P521Point.Add" [ptP P2, ptP P1] [0, 1, 0] [] =
        some [ptP R, ptP P1] ∧
      c521.LtP R ∧ c521.decP R = rcbAdd c521.bF (c521.decP P1) (c521.decP P2) :=
  ⟨addL P1 P2, add_alias_right_run P1 P2, addL_dec P1 P2 h1 h2⟩

/-! ## `Double`

  `q.Double(p)` with two distinct operands, and `q.Double(q)`. -/

#guard obs 9 (runNistecS p521ElemStubs p521Prog p521Vars "P521Point.Double"
    ([0, 1].map (GoValue.hptr · []) ++ []) (lay [tp 1, tp 28])) ==
  some (some (.hptr 0 []), lay [doubleL (tp 28), tp 28] ++ [bVal])
#guard obs 9 (runNistec p521Prog p521Vars "P521Point.Double"
    ([0, 1].map (GoValue.hptr · []) ++ []) (lay [tp 1, tp 28])) ==
  some (some (.hptr 0 []), lay [doubleL (tp 28), tp 28] ++ [bVal])

-- The same run with other field operations: no field call is declined.
#guard obs 9 (runNistecS (stubsF gm gq ga gs) p521Prog p521Vars "P521Point.Double"
    ([0, 1].map (GoValue.hptr · []) ++ []) (lay [etaP (tp 1), etaP (tp 28)])) ==
  some (some (.hptr 0 []), lay [doubleLF gm ga gs gq (etaP (tp 28)), etaP (tp 28)] ++ [bVal])
-- and differs from the run at P-521's field operations.
#guard obs 9 (runNistecS (stubsF gm gq ga gs) p521Prog p521Vars "P521Point.Double"
    ([0, 1].map (GoValue.hptr · []) ++ []) (lay [etaP (tp 1), etaP (tp 28)])) !=
  obs 9 (runNistecS p521ElemStubs p521Prog p521Vars "P521Point.Double"
    ([0, 1].map (GoValue.hptr · []) ++ []) (lay [etaP (tp 1), etaP (tp 28)]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl double_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (q P : MPoint 9),
    obs 9 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) p521Prog p521Vars
      "P521Point.Double" ([0, 1].map (GoValue.hptr · []) ++ []) (lay [etaP q, etaP P])) =
    some (some (.hptr 0 []), lay [doubleLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (eta1 Fq) (etaP P),
      etaP P] ++ [bVal])

theorem double_obs (q P : MPoint 9) :
    obs 9 (runNistec p521Prog p521Vars "P521Point.Double" ([0, 1].map (GoValue.hptr · []) ++ [])
      (lay [q, P])) =
    some (some (.hptr 0 []), lay [doubleL P, P] ++ [bVal]) := by
  rw [runNistec_eq_S p521ElemStubs_sound, p521ElemStubs_eq]
  have h := double_lit fmul fsq fadd fsub q P
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-- `q.Double(p)` on any limbs: Algorithm 6 at the field operations. -/
theorem double_run (q P : MPoint 9) :
    nCall p521Prog Phase1.Nistec.c521 "P521Point.Double" [ptP q, ptP P] [0, 1] [] =
      some [ptP (doubleL P), ptP P] := by
  refine nCallP_of_obs p521Vars_vals (layoutOps_lay [q, P]) ?_ (double_obs q P) ?_ ?_ ?_
    rfl ?_ <;> lay_simp

/-- `q.Double(p)`, coordinates below p: Algorithm 6 of the decoded input. -/
theorem double_correct (q P : MPoint 9) (h : c521.LtP P) :
    ∃ R : MPoint 9,
      nCall p521Prog Phase1.Nistec.c521 "P521Point.Double" [ptP q, ptP P] [0, 1] [] =
        some [ptP R, ptP P] ∧
      c521.LtP R ∧ c521.decP R = rcbDouble c521.bF (c521.decP P) :=
  ⟨doubleL P, double_run q P, doubleL_dec P h⟩

#guard obs 5 (runNistecS p521ElemStubs p521Prog p521Vars "P521Point.Double"
    ([0, 0].map (GoValue.hptr · []) ++ []) (lay [tp 28])) ==
  some (some (.hptr 0 []), lay [doubleL (tp 28)] ++ [bVal])
#guard obs 5 (runNistec p521Prog p521Vars "P521Point.Double"
    ([0, 0].map (GoValue.hptr · []) ++ []) (lay [tp 28])) ==
  some (some (.hptr 0 []), lay [doubleL (tp 28)] ++ [bVal])

-- The same run with other field operations: no field call is declined.
#guard obs 5 (runNistecS (stubsF gm gq ga gs) p521Prog p521Vars "P521Point.Double"
    ([0, 0].map (GoValue.hptr · []) ++ []) (lay [etaP (tp 28)])) ==
  some (some (.hptr 0 []), lay [doubleLF gm ga gs gq (etaP (tp 28))] ++ [bVal])
-- and differs from the run at P-521's field operations.
#guard obs 5 (runNistecS (stubsF gm gq ga gs) p521Prog p521Vars "P521Point.Double"
    ([0, 0].map (GoValue.hptr · []) ++ []) (lay [etaP (tp 28)])) !=
  obs 5 (runNistecS p521ElemStubs p521Prog p521Vars "P521Point.Double"
    ([0, 0].map (GoValue.hptr · []) ++ []) (lay [etaP (tp 28)]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl double_alias_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (P : MPoint 9),
    obs 5 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) p521Prog p521Vars
      "P521Point.Double" ([0, 0].map (GoValue.hptr · []) ++ []) (lay [etaP P])) =
    some (some (.hptr 0 []),
      lay [doubleLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (eta1 Fq) (etaP P)] ++ [bVal])

theorem double_alias_obs (P : MPoint 9) :
    obs 5 (runNistec p521Prog p521Vars "P521Point.Double" ([0, 0].map (GoValue.hptr · []) ++ [])
      (lay [P])) =
    some (some (.hptr 0 []), lay [doubleL P] ++ [bVal]) := by
  rw [runNistec_eq_S p521ElemStubs_sound, p521ElemStubs_eq]
  have h := double_alias_lit fmul fsq fadd fsub P
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-- `q.Double(q)` on any limbs. -/
theorem double_alias_run (P : MPoint 9) :
    nCall p521Prog Phase1.Nistec.c521 "P521Point.Double" [ptP P] [0, 0] [] =
      some [ptP (doubleL P)] := by
  refine nCallP_of_obs p521Vars_vals (layoutOps_lay [P]) ?_ (double_alias_obs P) ?_ ?_ ?_
    rfl ?_ <;> lay_simp

/-- `q.Double(q)`, coordinates below p: Algorithm 6 of the decoded point.
    go1.24.7's scalar multiplications make it as `p.Double(p)`. -/
theorem double_alias (P : MPoint 9) (h : c521.LtP P) :
    ∃ R : MPoint 9,
      nCall p521Prog Phase1.Nistec.c521 "P521Point.Double" [ptP P] [0, 0] [] = some [ptP R] ∧
      c521.LtP R ∧ c521.decP R = rcbDouble c521.bF (c521.decP P) :=
  ⟨doubleL P, double_alias_run P, doubleL_dec P h⟩

/-! ## `Select`

  `q.Select(p1, p2, c)`: `p1` if c = 1, `p2` if c = 0. The `Select` stub
  computes `modSelect c` itself, so each condition has its own check. -/

#guard obs 13 (runNistecS p521ElemStubs p521Prog p521Vars "P521Point.Select"
    ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 0]) (lay [tp 1, tp 28, tp 55])) ==
  some (some (.hptr 0 []), lay [tp 55, tp 28, tp 55] ++ [bVal])
#guard obs 13 (runNistec p521Prog p521Vars "P521Point.Select"
    ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 0]) (lay [tp 1, tp 28, tp 55])) ==
  some (some (.hptr 0 []), lay [tp 55, tp 28, tp 55] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select0_lit : ∀ (q P1 P2 : MPoint 9),
    obs 13 (runNistecS p521ElemStubs p521Prog p521Vars "P521Point.Select"
      ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 0]) (lay [etaP q, etaP P1, etaP P2])) =
    some (some (.hptr 0 []), lay [selP 0 (etaP P1) (etaP P2), etaP P1, etaP P2] ++ [bVal])

#guard obs 13 (runNistecS p521ElemStubs p521Prog p521Vars "P521Point.Select"
    ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 1]) (lay [tp 1, tp 28, tp 55])) ==
  some (some (.hptr 0 []), lay [tp 28, tp 28, tp 55] ++ [bVal])
#guard obs 13 (runNistec p521Prog p521Vars "P521Point.Select"
    ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 1]) (lay [tp 1, tp 28, tp 55])) ==
  some (some (.hptr 0 []), lay [tp 28, tp 28, tp 55] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select1_lit : ∀ (q P1 P2 : MPoint 9),
    obs 13 (runNistecS p521ElemStubs p521Prog p521Vars "P521Point.Select"
      ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 1]) (lay [etaP q, etaP P1, etaP P2])) =
    some (some (.hptr 0 []), lay [selP 1 (etaP P1) (etaP P2), etaP P1, etaP P2] ++ [bVal])

-- The condition 0 is not 1 (used by `decide` below).
#guard (0 : Int64) != 1

theorem select_obs (q P1 P2 : MPoint 9) (c : Int64) (hc : c = 0 ∨ c = 1) :
    obs 13 (runNistec p521Prog p521Vars "P521Point.Select"
      ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 c]) (lay [q, P1, P2])) =
    some (some (.hptr 0 []), lay [if c = 1 then P1 else P2, P1, P2] ++ [bVal]) := by
  rw [runNistec_eq_S p521ElemStubs_sound]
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
theorem select_run (q P1 P2 : MPoint 9) (c : Int64) (hc : c = 0 ∨ c = 1) :
    nCall p521Prog Phase1.Nistec.c521 "P521Point.Select" [ptP q, ptP P1, ptP P2] [0, 1, 2]
      [.i64 c] = some [ptP (if c = 1 then P1 else P2), ptP P1, ptP P2] := by
  refine nCallP_of_obs p521Vars_vals (layoutOps_lay [q, P1, P2]) ?_ (select_obs q P1 P2 c hc) ?_
    ?_ ?_ rfl ?_ <;> lay_simp

/-- `q.Select(p1, p2, c)`, c ∈ {0, 1}, coordinates below p: `p1` if c = 1,
    `p2` if c = 0. -/
theorem select_correct (q P1 P2 : MPoint 9) (c : Int64) (hc : c = 0 ∨ c = 1)
    (h1 : c521.LtP P1) (h2 : c521.LtP P2) :
    ∃ R : MPoint 9,
      nCall p521Prog Phase1.Nistec.c521 "P521Point.Select" [ptP q, ptP P1, ptP P2] [0, 1, 2]
        [.i64 c] = some [ptP R, ptP P1, ptP P2] ∧
      c521.LtP R ∧ c521.decP R = if c = 1 then c521.decP P1 else c521.decP P2 :=
  ⟨if c = 1 then P1 else P2, select_run q P1 P2 c hc, by by_cases h : c = 1 <;> simp [h, h1, h2]⟩

/-! `p.Select(p1, p, c)`, the receiver aliased with the second operand, as the
  table lookup `p521Table.Select` calls it (`p.Select(table[i-1], p, cond)`):
  each coordinate's `Select` has its receiver and second operand in the same
  cell. Operand 0 is the receiver and `p2`, operand 1 is `p1`. -/

#guard obs 9 (runNistecS p521ElemStubs p521Prog p521Vars "P521Point.Select"
    ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 0]) (lay [tp 55, tp 28])) ==
  some (some (.hptr 0 []), lay [tp 55, tp 28] ++ [bVal])
#guard obs 9 (runNistec p521Prog p521Vars "P521Point.Select"
    ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 0]) (lay [tp 55, tp 28])) ==
  some (some (.hptr 0 []), lay [tp 55, tp 28] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select_alias0_lit : ∀ (P1 P2 : MPoint 9),
    obs 9 (runNistecS p521ElemStubs p521Prog p521Vars "P521Point.Select"
      ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 0]) (lay [etaP P2, etaP P1])) =
    some (some (.hptr 0 []), lay [selP 0 (etaP P1) (etaP P2), etaP P1] ++ [bVal])

#guard obs 9 (runNistecS p521ElemStubs p521Prog p521Vars "P521Point.Select"
    ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 1]) (lay [tp 55, tp 28])) ==
  some (some (.hptr 0 []), lay [tp 28, tp 28] ++ [bVal])
#guard obs 9 (runNistec p521Prog p521Vars "P521Point.Select"
    ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 1]) (lay [tp 55, tp 28])) ==
  some (some (.hptr 0 []), lay [tp 28, tp 28] ++ [bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select_alias1_lit : ∀ (P1 P2 : MPoint 9),
    obs 9 (runNistecS p521ElemStubs p521Prog p521Vars "P521Point.Select"
      ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 1]) (lay [etaP P2, etaP P1])) =
    some (some (.hptr 0 []), lay [selP 1 (etaP P1) (etaP P2), etaP P1] ++ [bVal])

-- The condition 0 is not 1 (used by `decide` below).
#guard (0 : Int64) != 1

theorem select_alias_obs (P1 P2 : MPoint 9) (c : Int64) (hc : c = 0 ∨ c = 1) :
    obs 9 (runNistec p521Prog p521Vars "P521Point.Select"
      ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 c]) (lay [P2, P1])) =
    some (some (.hptr 0 []), lay [if c = 1 then P1 else P2, P1] ++ [bVal]) := by
  rw [runNistec_eq_S p521ElemStubs_sound]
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
theorem select_alias_run (P1 P2 : MPoint 9) (c : Int64) (hc : c = 0 ∨ c = 1) :
    nCall p521Prog Phase1.Nistec.c521 "P521Point.Select" [ptP P2, ptP P1] [0, 1, 0] [.i64 c] =
      some [ptP (if c = 1 then P1 else P2), ptP P1] := by
  refine nCallP_of_obs p521Vars_vals (layoutOps_lay [P2, P1]) ?_ (select_alias_obs P1 P2 c hc) ?_
    ?_ ?_ rfl ?_ <;> lay_simp

/-- `p.Select(p1, p, c)`, c ∈ {0, 1}, coordinates below p: `p1` if c = 1,
    `p` as it was if c = 0. -/
theorem select_alias (P1 P2 : MPoint 9) (c : Int64) (hc : c = 0 ∨ c = 1)
    (h1 : c521.LtP P1) (h2 : c521.LtP P2) :
    ∃ R : MPoint 9,
      nCall p521Prog Phase1.Nistec.c521 "P521Point.Select" [ptP P2, ptP P1] [0, 1, 0] [.i64 c] =
        some [ptP R, ptP P1] ∧
      c521.LtP R ∧ c521.decP R = if c = 1 then c521.decP P1 else c521.decP P2 :=
  ⟨if c = 1 then P1 else P2, select_alias_run P1 P2 c hc, by by_cases h : c = 1 <;> simp [h, h1, h2]⟩

end Go.Gate.P521Points
