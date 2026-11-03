import GoFips140Lean.Go.KernelRfl
import GoFips140Lean.Gate.P256Any
import GoFips140Lean.Phase1.NistecHarness
import GoFips140Lean.Spec.RCB
import GoFips140Lean.Spec.Curve
import GoFips140Lean.Spec.Decode
import GoFips140Lean.Gate.PointRun

/-! # The P-256 point functions, at the level of formulas

For points whose coordinates are below p, each P-256 point function, run by
the nistec harness (`nCall`, `nFresh`, GoFips140Lean/Phase1/NistecHarness.lean)
on the linked program `p256Prog`, returns normally, leaves every output
coordinate below p, and its result decoded out of the Montgomery domain
(`c256.decP`, GoFips140Lean/Spec/Curve.lean) is the complete formula of
eprint 2015/1060 applied to the decoded inputs (GoFips140Lean/Spec/RCB.lean):

| function | decoded result |
|---|---|
| `q.Add(p1, p2)` | Algorithm 4 (`rcbAdd`) |
| `q.Double(p)` | Algorithm 6 (`rcbDouble`) |
| `q.Select(p1, p2, c)`, c ∈ {0, 1} | `p1` if c = 1, `p2` if c = 0 |
| `p.Negate(c)`, c ∈ {0, 1} | y negated if c = 1, unchanged if c = 0 |
| `a.Projective()` | (x, y, 1) |
| `q.AddAffine(p1, a, inf)`, inf ∈ {0, 1} | `p1` if inf = 1, Algorithm 5 (`rcbAddMixed`) if inf = 0 |

The aliased calls Go's scalar multiplication makes are stated as well:
`q.Add(q, p)`, `q.Double(q)`, `p.Select(p1, p, c)` (the table lookup's) and
`p.AddAffine(p, a, inf)` (`ScalarBaseMult`'s). `q.Add(q, q)`, which Go does
not make, is stated too.

## How

1. **Patched calls.** `runNistec` runs the program with `callWith`. By
   `stubbed_eq` and `p256ElemStubs_sound` (Compose/Calls.lean,
   Gate/P256Any.lean) it equals the run in which every call of an Element
   method is answered by its stub, in one step (`runNistec_eq_S`).
2. **One kernel check per function, with the field operations left
   abstract.** The stubs `stubsF Fm Fq Fa Fs` answer `Mul`, `Square`, `Add`
   and `Sub` with arbitrary functions; `p256ElemStubs` is
   `stubsF (montMul p 1) (montSquare p 1) (modAdd p) (modSub p)` by `rfl`.
   Each `*_lit` theorem is a `kernel_rfl` for ALL four functions and all
   input limbs: the run of the point function returns the generic algorithm
   (`rcbAddWith` and the others) evaluated with those functions. The kernel
   never unfolds a field operation, so the check costs about as much as the
   point function's own statements. Each function is wrapped in `eta4`
   (`v ↦ #v[v[0], v[1], v[2], v[3]]`, equal to `v`), so that the limbs a
   stub writes can be read back by the next stub without knowing the
   function. A `Select` stub computes `modSelect c` itself, so the condition
   is checked once at 0 and once at 1.
3. **The harness.** `nCall` and `nFresh` compare operand values with `==`,
   which the kernel cannot decide on variable limbs; `nCall_of_obs` and
   `nFresh_of_obs` derive the harness's result, in ordinary proofs, from
   what the run leaves in the operand cells and in `_p256B`'s cell (`obs`).
4. **Decoding.** `Curve.addWith_dec` and its counterparts (Spec/Decode.lean,
   by `rcbAddWith_map` and its counterparts in Spec/RCB.lean) carry "below
   p" through every step and move the decoding through each operation
   (`c256.fieldOk`, from `c256.dec_montMul` and the others in
   Spec/Curve.lean), so the decoded run is the algorithm over `Fp p`;
   `_p256B` decodes to the SP 800-186 b (`c256.b_ok`).

Every `kernel_rfl` is preceded by `#guard`s on concrete limbs: the stubbed
run and the real run (`runNistec`, every field call running its fiat body)
both give the right-hand side at the real field operations. For `Select`,
`Negate` and `AddAffine` both conditions are guarded.

## Where a stub declines

None of the field calls these functions make is declined: every pointer
argument is a heap pointer to an Element (a point operand's field, a `new`
Element, or `_p256B`'s cell), any two are equal or disjoint, the fuel is
`nistecFuel`, and every condition passed to `Select` is the theorem's 0 or
1. A declined call would leave the stubbed run with the fiat body inline,
whose result is not the abstract function's, and the `kernel_rfl` would be
refused. `Set` and `One` have no stub and run their bodies.
-/

namespace Go.Gate.P256Points

open Go Go.Compose Go.Arith Go.Phase1.NistecFiat Go.Gate.P256Any Go.Spec

/-! ## Abstract field operations -/

/-- A P-256 Element's limbs. -/
abbrev V := Vector UInt64 4

/-- `v` rebuilt from its four limbs: `#v[v[0], v[1], v[2], v[3]]`. -/
def eta4 (v : V) : V := #v[v[0], v[1], v[2], v[3]]

/-- A two-operand field operation whose result is rebuilt from its limbs. -/
def eta2 (F : V → V → V) (a b : V) : V := eta4 (F a b)

/-- A one-operand field operation whose result is rebuilt from its limbs. -/
def eta1 (F : V → V) (a : V) : V := eta4 (F a)

theorem eta4_eq (v : V) : eta4 v = v := (P256Rows.vec4_eta v).symm

theorem eta2_eq (F : V → V → V) : eta2 F = F := by
  funext a b; exact eta4_eq _

theorem eta1_eq (F : V → V) : eta1 F = F := by
  funext a; exact eta4_eq _

/-- The Element-method stubs with the field operations given as arguments:
    `Mul` by `Fm`, `Square` by `Fq`, `Add` by `Fa`, `Sub` by `Fs`; `Select`
    by `modSelect`, as in `p256ElemStubs`. -/
def stubsF (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) : List (String × Stub) :=
  [ ("P256Element.Mul", stub3 4 Fm), ("P256Element.Square", stub2 4 Fq),
    ("P256Element.Add", stub3 4 Fa), ("P256Element.Sub", stub3 4 Fs),
    ("P256Element.Select", stubSelect 4) ]

theorem p256ElemStubs_eq :
    p256ElemStubs = stubsF (montMul Curves.p256.p 1) (montSquare Curves.p256.p 1)
      (modAdd Curves.p256.p) (modSub Curves.p256.p) := rfl

/-! ## The harness with patched calls

  The curve-independent definitions are in GoFips140Lean/Gate/PointRun.lean;
  the names here are abbreviations of them. -/

/-- `runProg` with every call answered by `stubbed prog stubs`. -/
abbrev runProgS (prog : Program) (stubs : List (String × Stub)) (fuel : Nat) (f : String)
    (args : List GoValue) (st : State) : Except GoPanic (Option GoValue × State) :=
  PointRun.runProgS prog stubs fuel f args st

/-- `runNistec` with every call answered by `stubbed prog stubs`. -/
abbrev runNistecS (stubs : List (String × Stub)) (prog : Program) (vars : List (String × GoValue))
    (fn : String) (args : List GoValue) (ops : List GoValue := [])
    (fuel : Nat := Phase1.Nistec.nistecFuel) : Option (Option GoValue × State) :=
  PointRun.runNistecS stubs prog vars fn args ops fuel

theorem runProg_eq_S {prog : Program} {stubs : List (String × Stub)} (h : StubSound prog stubs)
    (fuel : Nat) (f : String) (args : List GoValue) (st : State) :
    runProg prog fuel f args st = runProgS prog stubs fuel f args st :=
  PointRun.runProg_eq_S h fuel f args st

theorem runNistec_eq_S {prog : Program} {stubs : List (String × Stub)} (h : StubSound prog stubs)
    (vars : List (String × GoValue)) (fn : String) (args ops : List GoValue) (fuel : Nat) :
    Phase1.Nistec.runNistec prog vars fn args ops fuel = runNistecS stubs prog vars fn args ops fuel :=
  PointRun.runNistec_eq_S h vars fn args ops fuel

/-- What a run leaves that the harness reads: the returned value and the
    first `k` heap cells. -/
abbrev obs (k : Nat) (o : Option (Option GoValue × State)) : Option (Option GoValue × List GoValue) :=
  PointRun.obs k o

/-- The value of `_p256B`'s cell. -/
abbrev bVal : GoValue := elementValue Phase1.Nistec.Vars.p256BLimbs

theorem p256Vars_vals : Phase1.Nistec.p256Vars.map Prod.snd = [bVal] := rfl

theorem p256Vars_length : Phase1.Nistec.p256Vars.length = 1 := rfl

theorem take_drop_one {l : List GoValue} {n : Nat} {outs : List GoValue} {v : GoValue}
    (h : l.take (n + 1) = outs ++ [v]) (hlen : outs.length = n) : (l.drop n).take 1 = [v] := by
  have : (l.take (n + 1)).drop n = (l.drop n).take 1 := by
    rw [List.drop_take]; congr 1; omega
  rw [← this, h, List.drop_left' hlen]

theorem take_of_take {l : List GoValue} {n m : Nat} {outs rest : List GoValue}
    (h : l.take (n + m) = outs ++ rest) (hlen : outs.length = n) : l.take n = outs := by
  have : (l.take (n + m)).take n = l.take n := by rw [List.take_take]; congr 1; omega
  rw [← this, h, List.take_left' hlen]

theorem ptrsKept_self (ops after : List GoValue) : Phase1.Nistec.ptrsKept ops ops after = true := by
  simp [Phase1.Nistec.ptrsKept]

/-- The harness `nCall` on P-256, from what the run leaves: if the run
    returns the pointer to operand `r0` (the first reference) and leaves the
    operand cells holding `outs`, each of which reads back as itself, and
    `_p256B`'s cell unchanged, `nCall` gives `outs`. -/
theorem nCall_of_obs {f : String} {ops : List GoValue} {refs : List Nat} {extra : List GoValue}
    {r0 : Nat} {outs : List GoValue}
    (h : obs (ops.length + 1) (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars f
      (refs.map (GoValue.hptr · []) ++ extra) ops) = some (some (.hptr r0 []), outs ++ [bVal]))
    (hlen : outs.length = ops.length) (hr : refs.head? = some r0)
    (hv : ∀ hp, outs.mapM (Phase1.Nistec.viewOf hp) = some outs) :
    Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 f ops refs extra = some outs := by
  simp only [obs, PointRun.obs, Option.map_eq_some_iff] at h
  obtain ⟨⟨r, st⟩, hrun, hEq⟩ := h
  simp only [Prod.mk.injEq] at hEq
  obtain ⟨rfl, htake⟩ := hEq
  have h1 := take_drop_one htake hlen
  have h2 : st.heap.take ops.length = outs := take_of_take (m := 1) htake hlen
  simp only [Phase1.Nistec.nCall, Phase1.Nistec.nRun, Phase1.Nistec.c256, Phase1.Nistec.layoutOps,
    Bool.false_eq_true, ↓reduceIte, hrun]
  simp [p256Vars_length, p256Vars_vals, h1, h2, hv, hr, ptrsKept_self]

/-- The harness `nFresh` on P-256, from what the run leaves: the run returns
    the pointer to the cell after `_p256B`'s, which holds `v`. -/
theorem nFresh_of_obs {f : String} {ops : List GoValue} {refs : List Nat} {extra : List GoValue}
    {outs : List GoValue} {v : GoValue}
    (h : obs (ops.length + 2) (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars f
      (refs.map (GoValue.hptr · []) ++ extra) ops) =
        some (some (.hptr (ops.length + 1) []), outs ++ [bVal, v]))
    (hlen : outs.length = ops.length)
    (hv : ∀ hp, outs.mapM (Phase1.Nistec.viewOf hp) = some outs)
    (hvv : ∀ hp, Phase1.Nistec.viewOf hp v = some v) :
    Phase1.Nistec.nFresh Phase1.Nistec.p256Prog Phase1.Nistec.c256 f ops refs extra = some (v, outs) := by
  simp only [obs, PointRun.obs, Option.map_eq_some_iff] at h
  obtain ⟨⟨r, st⟩, hrun, hEq⟩ := h
  simp only [Prod.mk.injEq] at hEq
  obtain ⟨rfl, htake⟩ := hEq
  have htake1 : st.heap.take (ops.length + 1) = (outs ++ [bVal]) := by
    have := take_of_take (n := ops.length + 1) (m := 1) (outs := outs ++ [bVal]) (rest := [v])
      (by rw [htake]; simp) (by simp [hlen])
    exact this
  have h1 := take_drop_one htake1 hlen
  have h2 : st.heap.take ops.length = outs := take_of_take (m := 2) htake hlen
  have h3 : st.heap[ops.length + 1]? = some v := by
    have : (st.heap.take (ops.length + 2))[ops.length + 1]? = some v := by
      rw [htake]; simp [hlen]
    rw [List.getElem?_take] at this
    simpa using this
  simp only [Phase1.Nistec.nFresh, Phase1.Nistec.nRun, Phase1.Nistec.c256, Phase1.Nistec.layoutOps,
    Bool.false_eq_true, ↓reduceIte, hrun]
  simp [p256Vars_length, p256Vars_vals, h1, h2, hv, h3, readPath, hvv, ptrsKept_self]

/-! ## Points as values -/

/-- A P-256 point of values with coordinates the Elements `x`, `y`, `z`. -/
def ptV (x y z : V) : GoValue := .strct [("x", elementValue x), ("y", elementValue y), ("z", elementValue z)]

/-- The point `P` as the value Go holds (`PointRun.ptP`, which is
    `ptV P.x P.y P.z`). -/
abbrev ptP (P : MPoint 4) : GoValue := PointRun.ptP P

/-- A `p256AffinePoint` with coordinates `x`, `y`. -/
def affV (x y : V) : GoValue := .strct [("x", elementValue x), ("y", elementValue y)]

/-- The affine point `A` as the value Go holds. -/
def affA (A : MAffine 4) : GoValue := affV A.x A.y

theorem viewOf_ptV (hp : List GoValue) (x y z : V) :
    Phase1.Nistec.viewOf hp (ptV x y z) = some (ptV x y z) := by
  simp [Phase1.Nistec.viewOf, Phase1.Nistec.derefField, ptV, elementValue, List.mapM_cons]

theorem viewOf_ptP (hp : List GoValue) (P : MPoint 4) :
    Phase1.Nistec.viewOf hp (ptP P) = some (ptP P) :=
  viewOf_ptV hp P.x P.y P.z

theorem viewOf_affV (hp : List GoValue) (x y : V) :
    Phase1.Nistec.viewOf hp (affV x y) = some (affV x y) := by
  simp [Phase1.Nistec.viewOf, Phase1.Nistec.derefField, affV, elementValue, List.mapM_cons]

/-! ## The algorithms at the real field operations -/

/-- The field operations of P-256 as the stubs compute them. -/
abbrev fmul : V → V → V := montMul Curves.p256.p 1
abbrev fsq : V → V := montSquare Curves.p256.p 1
abbrev fadd : V → V → V := modAdd Curves.p256.p
abbrev fsub : V → V → V := modSub Curves.p256.p

/-- `_p256B`'s limbs. -/
abbrev bL : V := Phase1.Nistec.Vars.p256BLimbs

/-- Algorithm 4 on limbs at the field operations `Fm`, `Fa`, `Fs`. -/
def addLF (Fm Fa Fs : V → V → V) (P1 P2 : MPoint 4) : MPoint 4 :=
  .ofTriple (rcbAddWith Fm Fa Fs bL P1.x P1.y P1.z P2.x P2.y P2.z)

/-- Algorithm 6 on limbs at the field operations `Fm`, `Fa`, `Fs`, `Fq`. -/
def doubleLF (Fm Fa Fs : V → V → V) (Fq : V → V) (P : MPoint 4) : MPoint 4 :=
  .ofTriple (rcbDoubleWith Fm Fa Fs Fq bL P.x P.y P.z)

/-- Algorithm 5 on limbs at the field operations `Fm`, `Fa`, `Fs`. -/
def addMixedLF (Fm Fa Fs : V → V → V) (P : MPoint 4) (A : MAffine 4) : MPoint 4 :=
  .ofTriple (rcbAddMixedWith Fm Fa Fs bL P.x P.y P.z A.x A.y)

/-- Algorithm 4 on limbs, as `Add` computes it. -/
def addL (P1 P2 : MPoint 4) : MPoint 4 := addLF fmul fadd fsub P1 P2

/-- Algorithm 6 on limbs, as `Double` computes it. -/
def doubleL (P : MPoint 4) : MPoint 4 := doubleLF fmul fadd fsub fsq P

/-- Algorithm 5 on limbs, as `AddAffine` computes it before its `Select`s. -/
def addMixedL (P : MPoint 4) (A : MAffine 4) : MPoint 4 := addMixedLF fmul fadd fsub P A

/-- Every coordinate rebuilt from its limbs (`eta4`). -/
def etaP (P : MPoint 4) : MPoint 4 := ⟨eta4 P.x, eta4 P.y, eta4 P.z⟩

/-- Both coordinates rebuilt from their limbs. -/
def etaA (A : MAffine 4) : MAffine 4 := ⟨eta4 A.x, eta4 A.y⟩

theorem etaP_eq (P : MPoint 4) : etaP P = P := by
  simp only [etaP, eta4_eq]

theorem etaA_eq (A : MAffine 4) : etaA A = A := by
  simp only [etaA, eta4_eq]

/-- The point `Select(p1, p2, c)` leaves for the condition `c`, written as the
    stub computes it: `modSelect c` of `p2`'s and `p1`'s coordinates
    (`PointRun.selP`). -/
abbrev selP (c : UInt64) (P1 P2 : MPoint 4) : MPoint 4 := PointRun.selP c P1 P2

theorem selP_zero (P1 P2 : MPoint 4) : selP 0 P1 P2 = P2 := PointRun.selP_zero P1 P2

theorem selP_one (P1 P2 : MPoint 4) : selP 1 P1 P2 = P1 := PointRun.selP_one P1 P2

/-- Concrete limbs for the guards. -/
private def tv (k : UInt64) : V := #v[k, k + 1, k + 2, k + 3]

/-- A concrete point for the guards. -/
private def tp (k : UInt64) : MPoint 4 := ⟨tv k, tv (k + 4), tv (k + 8)⟩

/-- A concrete affine point for the guards. -/
private def ta (k : UInt64) : MAffine 4 := ⟨tv k, tv (k + 4)⟩

/-! ## Decoding: each operation keeps "below p" and decodes to `Fp p` -/

/-- Below p. -/
abbrev Lt (v : V) : Prop := val v < c256.p

theorem lt_sub (x y : V) (hx : Lt x) (hy : Lt y) : Lt (fsub x y) := (c256.dec_modSub hx hy).1
theorem dec_sub (x y : V) (hx : Lt x) (hy : Lt y) : c256.dec (fsub x y) = c256.dec x - c256.dec y :=
  (c256.dec_modSub hx hy).2

theorem addL_dec (P1 P2 : MPoint 4) (h1 : c256.LtP P1) (h2 : c256.LtP P2) :
    c256.LtP (addL P1 P2) ∧ c256.decP (addL P1 P2) = rcbAdd c256.bF (c256.decP P1) (c256.decP P2) :=
  Curve.addWith_dec c256.fieldOk c256.bLimbs_lt c256.b_ok P1 P2 h1 h2

theorem doubleL_dec (P : MPoint 4) (h : c256.LtP P) :
    c256.LtP (doubleL P) ∧ c256.decP (doubleL P) = rcbDouble c256.bF (c256.decP P) :=
  Curve.doubleWith_dec c256.fieldOk c256.bLimbs_lt c256.b_ok P h

theorem addMixedL_dec (P : MPoint 4) (A : MAffine 4) (h1 : c256.LtP P) (h2 : c256.LtA A) :
    c256.LtP (addMixedL P A) ∧
      c256.decP (addMixedL P A) = rcbAddMixed c256.bF (c256.decP P) (c256.dec A.x) (c256.dec A.y) :=
  Curve.addMixedWith_dec c256.fieldOk c256.bLimbs_lt c256.b_ok P A h1 h2

theorem viewOf_ptPs (hp : List GoValue) (Ps : List (MPoint 4)) :
    (Ps.map ptP).mapM (Phase1.Nistec.viewOf hp) = some (Ps.map ptP) := by
  induction Ps with
  | nil => rfl
  | cons P Ps ih => simp [List.mapM_cons, viewOf_ptP, ih]

/-! ## `Add`

  `q.Add(p1, p2)` with three distinct operands, `q.Add(q, q)` and
  `q.Add(q, p2)`. -/

#guard obs 4 (runNistecS p256ElemStubs Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Add"
    ([0, 1, 2].map (GoValue.hptr · []) ++ []) [ptP (tp 1), ptP (tp 13), ptP (tp 25)]) ==
  some (some (.hptr 0 []), [ptP (addL (tp 13) (tp 25)), ptP (tp 13), ptP (tp 25), bVal])
#guard obs 4 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Add"
    ([0, 1, 2].map (GoValue.hptr · []) ++ []) [ptP (tp 1), ptP (tp 13), ptP (tp 25)]) ==
  some (some (.hptr 0 []), [ptP (addL (tp 13) (tp 25)), ptP (tp 13), ptP (tp 25), bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl add_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (q P1 P2 : MPoint 4),
    obs 4 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) Phase1.Nistec.p256Prog
      Phase1.Nistec.p256Vars "P256Point.Add" ([0, 1, 2].map (GoValue.hptr · []) ++ [])
      [ptP (etaP q), ptP (etaP P1), ptP (etaP P2)]) =
    some (some (.hptr 0 []), [ptP (addLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P1) (etaP P2)),
      ptP (etaP P1), ptP (etaP P2), bVal])

theorem add_obs (q P1 P2 : MPoint 4) :
    obs 4 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Add"
      ([0, 1, 2].map (GoValue.hptr · []) ++ []) [ptP q, ptP P1, ptP P2]) =
    some (some (.hptr 0 []), [ptP (addL P1 P2), ptP P1, ptP P2, bVal]) := by
  rw [runNistec_eq_S p256ElemStubs_sound, p256ElemStubs_eq]
  have h := add_lit fmul fsq fadd fsub q P1 P2
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-- `q.Add(p1, p2)` on any limbs: the run returns and leaves Algorithm 4, at
    the field operations, in `q`. -/
theorem add_run (q P1 P2 : MPoint 4) :
    Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.Add"
      [ptP q, ptP P1, ptP P2] [0, 1, 2] [] = some [ptP (addL P1 P2), ptP P1, ptP P2] := by
  refine nCall_of_obs (r0 := 0) ?_ ?_ ?_ ?_
  · exact add_obs q P1 P2
  · simp only [List.length_cons, List.length_nil]
  · rfl
  · exact fun hp => viewOf_ptPs hp [addL P1 P2, P1, P2]

/-- `q.Add(p1, p2)`, coordinates below p: the run returns, the result is
    below p and decodes to Algorithm 4 of the decoded inputs. -/
theorem add_correct (q P1 P2 : MPoint 4) (h1 : c256.LtP P1) (h2 : c256.LtP P2) :
    ∃ R : MPoint 4,
      Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.Add"
        [ptP q, ptP P1, ptP P2] [0, 1, 2] [] = some [ptP R, ptP P1, ptP P2] ∧
      c256.LtP R ∧ c256.decP R = rcbAdd c256.bF (c256.decP P1) (c256.decP P2) :=
  ⟨addL P1 P2, add_run q P1 P2, addL_dec P1 P2 h1 h2⟩

#guard obs 2 (runNistecS p256ElemStubs Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Add"
    ([0, 0, 0].map (GoValue.hptr · []) ++ []) [ptP (tp 13)]) ==
  some (some (.hptr 0 []), [ptP (addL (tp 13) (tp 13)), bVal])
#guard obs 2 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Add"
    ([0, 0, 0].map (GoValue.hptr · []) ++ []) [ptP (tp 13)]) ==
  some (some (.hptr 0 []), [ptP (addL (tp 13) (tp 13)), bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl add_alias_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (P : MPoint 4),
    obs 2 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) Phase1.Nistec.p256Prog
      Phase1.Nistec.p256Vars "P256Point.Add" ([0, 0, 0].map (GoValue.hptr · []) ++ []) [ptP (etaP P)]) =
    some (some (.hptr 0 []), [ptP (addLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P) (etaP P)), bVal])

theorem add_alias_obs (P : MPoint 4) :
    obs 2 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Add"
      ([0, 0, 0].map (GoValue.hptr · []) ++ []) [ptP P]) =
    some (some (.hptr 0 []), [ptP (addL P P), bVal]) := by
  rw [runNistec_eq_S p256ElemStubs_sound, p256ElemStubs_eq]
  have h := add_alias_lit fmul fsq fadd fsub P
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-- `q.Add(q, q)` on any limbs. -/
theorem add_alias_run (P : MPoint 4) :
    Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.Add"
      [ptP P] [0, 0, 0] [] = some [ptP (addL P P)] := by
  refine nCall_of_obs (r0 := 0) ?_ ?_ ?_ ?_
  · exact add_alias_obs P
  · simp only [List.length_cons, List.length_nil]
  · rfl
  · exact fun hp => viewOf_ptPs hp [addL P P]

/-- `q.Add(q, q)`, coordinates below p: Algorithm 4 of the decoded point with
    itself. Every operand of every field call is read before its receiver is
    written. -/
theorem add_alias (P : MPoint 4) (h : c256.LtP P) :
    ∃ R : MPoint 4,
      Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.Add"
        [ptP P] [0, 0, 0] [] = some [ptP R] ∧
      c256.LtP R ∧ c256.decP R = rcbAdd c256.bF (c256.decP P) (c256.decP P) :=
  ⟨addL P P, add_alias_run P, addL_dec P P h h⟩

#guard obs 3 (runNistecS p256ElemStubs Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Add"
    ([0, 0, 1].map (GoValue.hptr · []) ++ []) [ptP (tp 13), ptP (tp 25)]) ==
  some (some (.hptr 0 []), [ptP (addL (tp 13) (tp 25)), ptP (tp 25), bVal])
#guard obs 3 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Add"
    ([0, 0, 1].map (GoValue.hptr · []) ++ []) [ptP (tp 13), ptP (tp 25)]) ==
  some (some (.hptr 0 []), [ptP (addL (tp 13) (tp 25)), ptP (tp 25), bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl add_alias_left_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (P1 P2 : MPoint 4),
    obs 3 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) Phase1.Nistec.p256Prog
      Phase1.Nistec.p256Vars "P256Point.Add" ([0, 0, 1].map (GoValue.hptr · []) ++ [])
      [ptP (etaP P1), ptP (etaP P2)]) =
    some (some (.hptr 0 []), [ptP (addLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P1) (etaP P2)),
      ptP (etaP P2), bVal])

theorem add_alias_left_obs (P1 P2 : MPoint 4) :
    obs 3 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Add"
      ([0, 0, 1].map (GoValue.hptr · []) ++ []) [ptP P1, ptP P2]) =
    some (some (.hptr 0 []), [ptP (addL P1 P2), ptP P2, bVal]) := by
  rw [runNistec_eq_S p256ElemStubs_sound, p256ElemStubs_eq]
  have h := add_alias_left_lit fmul fsq fadd fsub P1 P2
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-- `q.Add(q, p2)` on any limbs. -/
theorem add_alias_left_run (P1 P2 : MPoint 4) :
    Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.Add"
      [ptP P1, ptP P2] [0, 0, 1] [] = some [ptP (addL P1 P2), ptP P2] := by
  refine nCall_of_obs (r0 := 0) ?_ ?_ ?_ ?_
  · exact add_alias_left_obs P1 P2
  · simp only [List.length_cons, List.length_nil]
  · rfl
  · exact fun hp => viewOf_ptPs hp [addL P1 P2, P2]

/-- `q.Add(q, p2)`, coordinates below p: Algorithm 4 of the decoded `q` and
    `p2`. -/
theorem add_alias_left (P1 P2 : MPoint 4) (h1 : c256.LtP P1) (h2 : c256.LtP P2) :
    ∃ R : MPoint 4,
      Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.Add"
        [ptP P1, ptP P2] [0, 0, 1] [] = some [ptP R, ptP P2] ∧
      c256.LtP R ∧ c256.decP R = rcbAdd c256.bF (c256.decP P1) (c256.decP P2) :=
  ⟨addL P1 P2, add_alias_left_run P1 P2, addL_dec P1 P2 h1 h2⟩

/-! ## `Double`

  `q.Double(p)` with two distinct operands, and `q.Double(q)`. -/

#guard obs 3 (runNistecS p256ElemStubs Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Double"
    ([0, 1].map (GoValue.hptr · []) ++ []) [ptP (tp 1), ptP (tp 13)]) ==
  some (some (.hptr 0 []), [ptP (doubleL (tp 13)), ptP (tp 13), bVal])
#guard obs 3 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Double"
    ([0, 1].map (GoValue.hptr · []) ++ []) [ptP (tp 1), ptP (tp 13)]) ==
  some (some (.hptr 0 []), [ptP (doubleL (tp 13)), ptP (tp 13), bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl double_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (q P : MPoint 4),
    obs 3 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) Phase1.Nistec.p256Prog
      Phase1.Nistec.p256Vars "P256Point.Double" ([0, 1].map (GoValue.hptr · []) ++ [])
      [ptP (etaP q), ptP (etaP P)]) =
    some (some (.hptr 0 []), [ptP (doubleLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (eta1 Fq) (etaP P)),
      ptP (etaP P), bVal])

theorem double_obs (q P : MPoint 4) :
    obs 3 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Double"
      ([0, 1].map (GoValue.hptr · []) ++ []) [ptP q, ptP P]) =
    some (some (.hptr 0 []), [ptP (doubleL P), ptP P, bVal]) := by
  rw [runNistec_eq_S p256ElemStubs_sound, p256ElemStubs_eq]
  have h := double_lit fmul fsq fadd fsub q P
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-- `q.Double(p)` on any limbs: Algorithm 6 at the field operations. -/
theorem double_run (q P : MPoint 4) :
    Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.Double"
      [ptP q, ptP P] [0, 1] [] = some [ptP (doubleL P), ptP P] := by
  refine nCall_of_obs (r0 := 0) ?_ ?_ ?_ ?_
  · exact double_obs q P
  · simp only [List.length_cons, List.length_nil]
  · rfl
  · exact fun hp => viewOf_ptPs hp [doubleL P, P]

/-- `q.Double(p)`, coordinates below p: Algorithm 6 of the decoded input. -/
theorem double_correct (q P : MPoint 4) (h : c256.LtP P) :
    ∃ R : MPoint 4,
      Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.Double"
        [ptP q, ptP P] [0, 1] [] = some [ptP R, ptP P] ∧
      c256.LtP R ∧ c256.decP R = rcbDouble c256.bF (c256.decP P) :=
  ⟨doubleL P, double_run q P, doubleL_dec P h⟩

#guard obs 2 (runNistecS p256ElemStubs Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Double"
    ([0, 0].map (GoValue.hptr · []) ++ []) [ptP (tp 13)]) ==
  some (some (.hptr 0 []), [ptP (doubleL (tp 13)), bVal])
#guard obs 2 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Double"
    ([0, 0].map (GoValue.hptr · []) ++ []) [ptP (tp 13)]) ==
  some (some (.hptr 0 []), [ptP (doubleL (tp 13)), bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl double_alias_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (P : MPoint 4),
    obs 2 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) Phase1.Nistec.p256Prog
      Phase1.Nistec.p256Vars "P256Point.Double" ([0, 0].map (GoValue.hptr · []) ++ []) [ptP (etaP P)]) =
    some (some (.hptr 0 []), [ptP (doubleLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (eta1 Fq) (etaP P)), bVal])

theorem double_alias_obs (P : MPoint 4) :
    obs 2 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Double"
      ([0, 0].map (GoValue.hptr · []) ++ []) [ptP P]) =
    some (some (.hptr 0 []), [ptP (doubleL P), bVal]) := by
  rw [runNistec_eq_S p256ElemStubs_sound, p256ElemStubs_eq]
  have h := double_alias_lit fmul fsq fadd fsub P
  simp only [etaP_eq, eta2_eq, eta1_eq] at h
  exact h

/-- `q.Double(q)` on any limbs. -/
theorem double_alias_run (P : MPoint 4) :
    Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.Double"
      [ptP P] [0, 0] [] = some [ptP (doubleL P)] := by
  refine nCall_of_obs (r0 := 0) ?_ ?_ ?_ ?_
  · exact double_alias_obs P
  · simp only [List.length_cons, List.length_nil]
  · rfl
  · exact fun hp => viewOf_ptPs hp [doubleL P]

/-- `q.Double(q)`, coordinates below p: Algorithm 6 of the decoded point. -/
theorem double_alias (P : MPoint 4) (h : c256.LtP P) :
    ∃ R : MPoint 4,
      Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.Double"
        [ptP P] [0, 0] [] = some [ptP R] ∧
      c256.LtP R ∧ c256.decP R = rcbDouble c256.bF (c256.decP P) :=
  ⟨doubleL P, double_alias_run P, doubleL_dec P h⟩


/-! ## `Select`

  `q.Select(p1, p2, c)`: `p1` if c = 1, `p2` if c = 0. The `Select` stub
  computes `modSelect c` itself, so each condition has its own check. -/
#guard obs 4 (runNistecS p256ElemStubs Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Select"
    ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 0]) [ptP (tp 1), ptP (tp 13), ptP (tp 25)]) ==
  some (some (.hptr 0 []), [ptP (tp 25), ptP (tp 13), ptP (tp 25), bVal])
#guard obs 4 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Select"
    ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 0]) [ptP (tp 1), ptP (tp 13), ptP (tp 25)]) ==
  some (some (.hptr 0 []), [ptP (tp 25), ptP (tp 13), ptP (tp 25), bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select0_lit : ∀ (q P1 P2 : MPoint 4),
    obs 4 (runNistecS p256ElemStubs Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Select"
      ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 0]) [ptP (etaP q), ptP (etaP P1), ptP (etaP P2)]) =
    some (some (.hptr 0 []), [ptP (selP 0 (etaP P1) (etaP P2)), ptP (etaP P1), ptP (etaP P2), bVal])

#guard obs 4 (runNistecS p256ElemStubs Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Select"
    ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 1]) [ptP (tp 1), ptP (tp 13), ptP (tp 25)]) ==
  some (some (.hptr 0 []), [ptP (tp 13), ptP (tp 13), ptP (tp 25), bVal])
#guard obs 4 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Select"
    ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 1]) [ptP (tp 1), ptP (tp 13), ptP (tp 25)]) ==
  some (some (.hptr 0 []), [ptP (tp 13), ptP (tp 13), ptP (tp 25), bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select1_lit : ∀ (q P1 P2 : MPoint 4),
    obs 4 (runNistecS p256ElemStubs Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Select"
      ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 1]) [ptP (etaP q), ptP (etaP P1), ptP (etaP P2)]) =
    some (some (.hptr 0 []), [ptP (selP 1 (etaP P1) (etaP P2)), ptP (etaP P1), ptP (etaP P2), bVal])

-- The condition 0 is not 1 (used by `decide` below).
#guard (0 : Int64) != 1

theorem select_obs (q P1 P2 : MPoint 4) (c : Int64) (hc : c = 0 ∨ c = 1) :
    obs 4 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Select"
      ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 c]) [ptP q, ptP P1, ptP P2]) =
    some (some (.hptr 0 []), [ptP (if c = 1 then P1 else P2), ptP P1, ptP P2, bVal]) := by
  rw [runNistec_eq_S p256ElemStubs_sound]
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
    Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.Select"
      [ptP q, ptP P1, ptP P2] [0, 1, 2] [.i64 c] = some [ptP (if c = 1 then P1 else P2), ptP P1, ptP P2] := by
  refine nCall_of_obs (r0 := 0) ?_ ?_ ?_ ?_
  · exact select_obs q P1 P2 c hc
  · simp only [List.length_cons, List.length_nil]
  · rfl
  · exact fun hp => viewOf_ptPs hp [if c = 1 then P1 else P2, P1, P2]

/-- `q.Select(p1, p2, c)`, c ∈ {0, 1}, coordinates below p: `p1` if c = 1,
    `p2` if c = 0. -/
theorem select_correct (q P1 P2 : MPoint 4) (c : Int64) (hc : c = 0 ∨ c = 1)
    (h1 : c256.LtP P1) (h2 : c256.LtP P2) :
    ∃ R : MPoint 4,
      Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.Select"
        [ptP q, ptP P1, ptP P2] [0, 1, 2] [.i64 c] = some [ptP R, ptP P1, ptP P2] ∧
      c256.LtP R ∧ c256.decP R = if c = 1 then c256.decP P1 else c256.decP P2 :=
  ⟨if c = 1 then P1 else P2, select_run q P1 P2 c hc, by by_cases h : c = 1 <;> simp [h, h1, h2]⟩

/-! `p.Select(p1, p, c)`, the receiver aliased with the second operand, as the
  table lookup `p256Table.Select` calls it (`p.Select(&table[i-1], p, cond)`).
  Operand 0 is the receiver and `p2`, operand 1 is `p1`. -/

#guard obs 3 (runNistecS p256ElemStubs Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Select"
    ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 0]) [ptP (tp 25), ptP (tp 13)]) ==
  some (some (.hptr 0 []), [ptP (tp 25), ptP (tp 13), bVal])
#guard obs 3 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Select"
    ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 0]) [ptP (tp 25), ptP (tp 13)]) ==
  some (some (.hptr 0 []), [ptP (tp 25), ptP (tp 13), bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select_alias0_lit : ∀ (P1 P2 : MPoint 4),
    obs 3 (runNistecS p256ElemStubs Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Select"
      ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 0]) [ptP (etaP P2), ptP (etaP P1)]) =
    some (some (.hptr 0 []), [ptP (selP 0 (etaP P1) (etaP P2)), ptP (etaP P1), bVal])

#guard obs 3 (runNistecS p256ElemStubs Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Select"
    ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 1]) [ptP (tp 25), ptP (tp 13)]) ==
  some (some (.hptr 0 []), [ptP (tp 13), ptP (tp 13), bVal])
#guard obs 3 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Select"
    ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 1]) [ptP (tp 25), ptP (tp 13)]) ==
  some (some (.hptr 0 []), [ptP (tp 13), ptP (tp 13), bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl select_alias1_lit : ∀ (P1 P2 : MPoint 4),
    obs 3 (runNistecS p256ElemStubs Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Select"
      ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 1]) [ptP (etaP P2), ptP (etaP P1)]) =
    some (some (.hptr 0 []), [ptP (selP 1 (etaP P1) (etaP P2)), ptP (etaP P1), bVal])

-- The condition 0 is not 1 (used by `decide` below).
#guard (0 : Int64) != 1

theorem select_alias_obs (P1 P2 : MPoint 4) (c : Int64) (hc : c = 0 ∨ c = 1) :
    obs 3 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Select"
      ([0, 1, 0].map (GoValue.hptr · []) ++ [.i64 c]) [ptP P2, ptP P1]) =
    some (some (.hptr 0 []), [ptP (if c = 1 then P1 else P2), ptP P1, bVal]) := by
  rw [runNistec_eq_S p256ElemStubs_sound]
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
    Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.Select"
      [ptP P2, ptP P1] [0, 1, 0] [.i64 c] = some [ptP (if c = 1 then P1 else P2), ptP P1] := by
  refine nCall_of_obs (r0 := 0) ?_ ?_ ?_ ?_
  · exact select_alias_obs P1 P2 c hc
  · simp only [List.length_cons, List.length_nil]
  · rfl
  · exact fun hp => viewOf_ptPs hp [if c = 1 then P1 else P2, P1]

/-- `p.Select(p1, p, c)`, c ∈ {0, 1}, coordinates below p: `p1` if c = 1,
    `p` as it was if c = 0. -/
theorem select_alias (P1 P2 : MPoint 4) (c : Int64) (hc : c = 0 ∨ c = 1)
    (h1 : c256.LtP P1) (h2 : c256.LtP P2) :
    ∃ R : MPoint 4,
      Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.Select"
        [ptP P2, ptP P1] [0, 1, 0] [.i64 c] = some [ptP R, ptP P1] ∧
      c256.LtP R ∧ c256.decP R = if c = 1 then c256.decP P1 else c256.decP P2 :=
  ⟨if c = 1 then P1 else P2, select_alias_run P1 P2 c hc, by by_cases h : c = 1 <;> simp [h, h1, h2]⟩

/-! ## `Negate`

  `p.Negate(c)`: y replaced by `0 - y` if c = 1, unchanged if c = 0. The
  body computes `negY.Sub(negY, &p.y)` with `negY` a new zero Element, then
  `p.y.Select(negY, &p.y, c)`. -/

/-- The point `Negate` leaves for the condition `c`, with `Fs` its `Sub`. -/
def negPF (c : UInt64) (Fs : V → V → V) (P : MPoint 4) : MPoint 4 :=
  ⟨P.x, modSelect c P.y (Fs c256.zeroLimbs P.y), P.z⟩

theorem negPF_zero (Fs : V → V → V) (P : MPoint 4) : negPF 0 Fs P = P := by
  simp only [negPF, (modSelect_correct _ _).1]

theorem negPF_one (Fs : V → V → V) (P : MPoint 4) :
    negPF 1 Fs P = ⟨P.x, Fs c256.zeroLimbs P.y, P.z⟩ := by
  simp only [negPF, (modSelect_correct _ _).2]

#guard obs 2 (runNistecS p256ElemStubs Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Negate"
    ([0].map (GoValue.hptr · []) ++ [.i64 0]) [ptP (tp 1)]) ==
  some (some (.hptr 0 []), [ptP (tp 1), bVal])
#guard obs 2 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Negate"
    ([0].map (GoValue.hptr · []) ++ [.i64 0]) [ptP (tp 1)]) ==
  some (some (.hptr 0 []), [ptP (tp 1), bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl negate0_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (P : MPoint 4),
    obs 2 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Negate"
      ([0].map (GoValue.hptr · []) ++ [.i64 0]) [ptP (etaP P)]) =
    some (some (.hptr 0 []), [ptP (negPF 0 (eta2 Fs) (etaP P)), bVal])

#guard obs 2 (runNistecS p256ElemStubs Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Negate"
    ([0].map (GoValue.hptr · []) ++ [.i64 1]) [ptP (tp 1)]) ==
  some (some (.hptr 0 []), [ptP (⟨(tp 1).x, fsub c256.zeroLimbs (tp 1).y, (tp 1).z⟩), bVal])
#guard obs 2 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Negate"
    ([0].map (GoValue.hptr · []) ++ [.i64 1]) [ptP (tp 1)]) ==
  some (some (.hptr 0 []), [ptP (⟨(tp 1).x, fsub c256.zeroLimbs (tp 1).y, (tp 1).z⟩), bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl negate1_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (P : MPoint 4),
    obs 2 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Negate"
      ([0].map (GoValue.hptr · []) ++ [.i64 1]) [ptP (etaP P)]) =
    some (some (.hptr 0 []), [ptP (negPF 1 (eta2 Fs) (etaP P)), bVal])

-- The condition 0 is not 1 (used by `decide` below).
#guard (0 : Int64) != 1

theorem negate_obs (P : MPoint 4) (c : Int64) (hc : c = 0 ∨ c = 1) :
    obs 2 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.Negate"
      ([0].map (GoValue.hptr · []) ++ [.i64 c]) [ptP P]) =
    some (some (.hptr 0 []), [ptP (if c = 1 then ⟨P.x, fsub c256.zeroLimbs P.y, P.z⟩ else P), bVal]) := by
  rw [runNistec_eq_S p256ElemStubs_sound, p256ElemStubs_eq]
  rcases hc with rfl | rfl
  · have h := negate0_lit fmul fsq fadd fsub P
    simp only [etaP_eq, eta2_eq, eta1_eq, negPF_zero] at h
    rw [ite_eq_right (by decide)]
    exact h
  · have h := negate1_lit fmul fsq fadd fsub P
    simp only [etaP_eq, eta2_eq, eta1_eq, negPF_one] at h
    rw [ite_eq_left rfl]
    exact h

/-- `p.Negate(c)` on any limbs, c ∈ {0, 1}. -/
theorem negate_run (P : MPoint 4) (c : Int64) (hc : c = 0 ∨ c = 1) :
    Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.Negate" [ptP P] [0] [.i64 c] =
      some [ptP (if c = 1 then ⟨P.x, fsub c256.zeroLimbs P.y, P.z⟩ else P)] := by
  refine nCall_of_obs (r0 := 0) ?_ ?_ ?_ ?_
  · exact negate_obs P c hc
  · simp only [List.length_cons, List.length_nil]
  · rfl
  · exact fun hp => viewOf_ptPs hp [if c = 1 then ⟨P.x, fsub c256.zeroLimbs P.y, P.z⟩ else P]

/-- `p.Negate(c)`, c ∈ {0, 1}, coordinates below p: y negated if c = 1,
    the point unchanged if c = 0. -/
theorem negate_correct (P : MPoint 4) (c : Int64) (hc : c = 0 ∨ c = 1) (h : c256.LtP P) :
    ∃ R : MPoint 4,
      Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.Negate" [ptP P] [0] [.i64 c] = some [ptP R] ∧
      c256.LtP R ∧
      c256.decP R = if c = 1 then ⟨(c256.decP P).x, -(c256.decP P).y, (c256.decP P).z⟩ else c256.decP P := by
  refine ⟨_, negate_run P c hc, ?_⟩
  by_cases hc1 : c = 1
  · simp only [hc1, ite_eq_left]
    refine ⟨⟨h.1, lt_sub _ _ c256.zeroLimbs_lt h.2.1, h.2.2⟩, ?_⟩
    simp only [Curve.decP, dec_sub _ _ c256.zeroLimbs_lt h.2.1, c256.dec_zero, Fp.zero_sub]
  · simp only [hc1, ite_eq_right, not_false_eq_true]
    exact ⟨h, by simp⟩

/-! ## `Projective`

  `a.Projective()`: a new point (x, y, 1), `1` being `One()`'s limbs. The
  function makes no call that has a stub, so it is checked on the real run
  directly. -/

#guard obs 3 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "p256AffinePoint.Projective"
    ([0].map (GoValue.hptr · []) ++ []) [affA (ta 1)]) ==
  some (some (.hptr 2 []), [affA (ta 1), bVal, ptP ⟨(ta 1).x, (ta 1).y, c256.oneLimbs⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl projective_lit : ∀ (A : MAffine 4),
    obs 3 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "p256AffinePoint.Projective"
      ([0].map (GoValue.hptr · []) ++ []) [affA (etaA A)]) =
    some (some (.hptr 2 []), [affA (etaA A), bVal, ptP ⟨(etaA A).x, (etaA A).y, c256.oneLimbs⟩])

theorem projective_obs (A : MAffine 4) :
    obs 3 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "p256AffinePoint.Projective"
      ([0].map (GoValue.hptr · []) ++ []) [affA A]) =
    some (some (.hptr 2 []), [affA A, bVal, ptP ⟨A.x, A.y, c256.oneLimbs⟩]) := by
  have h := projective_lit A
  simp only [etaA_eq] at h
  exact h

/-- `a.Projective()` on any limbs: a new point with `a`'s x and y and z
    `One()`. -/
theorem projective_run (A : MAffine 4) :
    Phase1.Nistec.nFresh Phase1.Nistec.p256Prog Phase1.Nistec.c256 "p256AffinePoint.Projective"
      [affA A] [0] [] = some (ptP ⟨A.x, A.y, c256.oneLimbs⟩, [affA A]) := by
  refine nFresh_of_obs ?_ ?_ ?_ ?_
  · exact projective_obs A
  · simp only [List.length_cons, List.length_nil]
  · exact fun hp => by simp [List.mapM_cons, affA, viewOf_affV]
  · exact fun hp => viewOf_ptP hp _

/-- `a.Projective()`, coordinates below p: (x, y, 1). -/
theorem projective_correct (A : MAffine 4) (h : c256.LtA A) :
    ∃ R : MPoint 4,
      Phase1.Nistec.nFresh Phase1.Nistec.p256Prog Phase1.Nistec.c256 "p256AffinePoint.Projective"
        [affA A] [0] [] = some (ptP R, [affA A]) ∧
      c256.LtP R ∧ c256.decP R = ⟨c256.dec A.x, c256.dec A.y, 1⟩ :=
  ⟨⟨A.x, A.y, c256.oneLimbs⟩, projective_run A, ⟨h.1, h.2, c256.oneLimbs_lt⟩, by
    simp only [Curve.decP, c256.dec_one]⟩

/-! ## `AddAffine`

  `q.AddAffine(p1, a, inf)`: Algorithm 5 of `p1` and `a`, then
  `q.x.Select(&p1.x, x3, inf)` and likewise for y and z, so `p1` if
  inf = 1 and Algorithm 5 if inf = 0. -/

#guard obs 4 (runNistecS p256ElemStubs Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.AddAffine"
    ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 0]) [ptP (tp 1), ptP (tp 13), affA (ta 25)]) ==
  some (some (.hptr 0 []), [ptP (addMixedL (tp 13) (ta 25)), ptP (tp 13), affA (ta 25), bVal])
#guard obs 4 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.AddAffine"
    ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 0]) [ptP (tp 1), ptP (tp 13), affA (ta 25)]) ==
  some (some (.hptr 0 []), [ptP (addMixedL (tp 13) (ta 25)), ptP (tp 13), affA (ta 25), bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl addAffine0_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (q P : MPoint 4) (A : MAffine 4),
    obs 4 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.AddAffine"
      ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 0]) [ptP (etaP q), ptP (etaP P), affA (etaA A)]) =
    some (some (.hptr 0 []), [ptP (selP 0 (etaP P) (addMixedLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P) (etaA A))),
      ptP (etaP P), affA (etaA A), bVal])

#guard obs 4 (runNistecS p256ElemStubs Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.AddAffine"
    ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 1]) [ptP (tp 1), ptP (tp 13), affA (ta 25)]) ==
  some (some (.hptr 0 []), [ptP (tp 13), ptP (tp 13), affA (ta 25), bVal])
#guard obs 4 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.AddAffine"
    ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 1]) [ptP (tp 1), ptP (tp 13), affA (ta 25)]) ==
  some (some (.hptr 0 []), [ptP (tp 13), ptP (tp 13), affA (ta 25), bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl addAffine1_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (q P : MPoint 4) (A : MAffine 4),
    obs 4 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.AddAffine"
      ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 1]) [ptP (etaP q), ptP (etaP P), affA (etaA A)]) =
    some (some (.hptr 0 []), [ptP (selP 1 (etaP P) (addMixedLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P) (etaA A))),
      ptP (etaP P), affA (etaA A), bVal])

-- The condition 0 is not 1 (used by `decide` below).
#guard (0 : Int64) != 1

theorem addAffine_obs (q P : MPoint 4) (A : MAffine 4) (inf : Int64) (hinf : inf = 0 ∨ inf = 1) :
    obs 4 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.AddAffine"
      ([0, 1, 2].map (GoValue.hptr · []) ++ [.i64 inf]) [ptP q, ptP P, affA A]) =
    some (some (.hptr 0 []), [ptP (if inf = 1 then P else addMixedL P A), ptP P, affA A, bVal]) := by
  rw [runNistec_eq_S p256ElemStubs_sound, p256ElemStubs_eq]
  rcases hinf with rfl | rfl
  · have h := addAffine0_lit fmul fsq fadd fsub q P A
    simp only [etaP_eq, etaA_eq, eta2_eq, eta1_eq, selP_zero] at h
    rw [ite_eq_right (by decide)]
    exact h
  · have h := addAffine1_lit fmul fsq fadd fsub q P A
    simp only [etaP_eq, etaA_eq, eta2_eq, eta1_eq, selP_one] at h
    rw [ite_eq_left rfl]
    exact h

/-- `q.AddAffine(p1, a, inf)` on any limbs, inf ∈ {0, 1}. -/
theorem addAffine_run (q P : MPoint 4) (A : MAffine 4) (inf : Int64) (hinf : inf = 0 ∨ inf = 1) :
    Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.AddAffine"
      [ptP q, ptP P, affA A] [0, 1, 2] [.i64 inf] =
      some [ptP (if inf = 1 then P else addMixedL P A), ptP P, affA A] := by
  refine nCall_of_obs (r0 := 0) ?_ ?_ ?_ ?_
  · exact addAffine_obs q P A inf hinf
  · simp only [List.length_cons, List.length_nil]
  · rfl
  · exact fun hp => by simp [List.mapM_cons, affA, viewOf_ptP, viewOf_affV]

/-- `q.AddAffine(p1, a, inf)`, inf ∈ {0, 1}, coordinates below p: `p1` if
    inf = 1, Algorithm 5 of the decoded `p1` and `a` if inf = 0. -/
theorem addAffine_correct (q P : MPoint 4) (A : MAffine 4) (inf : Int64) (hinf : inf = 0 ∨ inf = 1)
    (h1 : c256.LtP P) (h2 : c256.LtA A) :
    ∃ R : MPoint 4,
      Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.AddAffine"
        [ptP q, ptP P, affA A] [0, 1, 2] [.i64 inf] = some [ptP R, ptP P, affA A] ∧
      c256.LtP R ∧
      c256.decP R = if inf = 1 then c256.decP P
        else rcbAddMixed c256.bF (c256.decP P) (c256.dec A.x) (c256.dec A.y) := by
  refine ⟨_, addAffine_run q P A inf hinf, ?_⟩
  by_cases hi : inf = 1
  · simp only [hi, ite_eq_left]
    exact ⟨h1, by simp⟩
  · simp only [hi, ite_eq_right, not_false_eq_true]
    exact addMixedL_dec P A h1 h2

/-! `p.AddAffine(p, a, inf)`, the receiver aliased with `p1`, as
  `ScalarBaseMult` calls it (`p.AddAffine(p, t, selIsZero)`). Operand 0 is
  the receiver and `p1`, operand 1 is `a`. Every coordinate of `p1` is read
  into a new Element before the three `Select`s write the receiver, and each
  `Select` reads the coordinate it writes. -/

#guard obs 3 (runNistecS p256ElemStubs Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.AddAffine"
    ([0, 0, 1].map (GoValue.hptr · []) ++ [.i64 0]) [ptP (tp 13), affA (ta 25)]) ==
  some (some (.hptr 0 []), [ptP (addMixedL (tp 13) (ta 25)), affA (ta 25), bVal])
#guard obs 3 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.AddAffine"
    ([0, 0, 1].map (GoValue.hptr · []) ++ [.i64 0]) [ptP (tp 13), affA (ta 25)]) ==
  some (some (.hptr 0 []), [ptP (addMixedL (tp 13) (ta 25)), affA (ta 25), bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl addAffine_alias0_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (P : MPoint 4) (A : MAffine 4),
    obs 3 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.AddAffine"
      ([0, 0, 1].map (GoValue.hptr · []) ++ [.i64 0]) [ptP (etaP P), affA (etaA A)]) =
    some (some (.hptr 0 []), [ptP (selP 0 (etaP P) (addMixedLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P) (etaA A))),
      affA (etaA A), bVal])

#guard obs 3 (runNistecS p256ElemStubs Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.AddAffine"
    ([0, 0, 1].map (GoValue.hptr · []) ++ [.i64 1]) [ptP (tp 13), affA (ta 25)]) ==
  some (some (.hptr 0 []), [ptP (tp 13), affA (ta 25), bVal])
#guard obs 3 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.AddAffine"
    ([0, 0, 1].map (GoValue.hptr · []) ++ [.i64 1]) [ptP (tp 13), affA (ta 25)]) ==
  some (some (.hptr 0 []), [ptP (tp 13), affA (ta 25), bVal])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl addAffine_alias1_lit : ∀ (Fm : V → V → V) (Fq : V → V) (Fa Fs : V → V → V) (P : MPoint 4) (A : MAffine 4),
    obs 3 (runNistecS (stubsF (eta2 Fm) (eta1 Fq) (eta2 Fa) (eta2 Fs)) Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.AddAffine"
      ([0, 0, 1].map (GoValue.hptr · []) ++ [.i64 1]) [ptP (etaP P), affA (etaA A)]) =
    some (some (.hptr 0 []), [ptP (selP 1 (etaP P) (addMixedLF (eta2 Fm) (eta2 Fa) (eta2 Fs) (etaP P) (etaA A))),
      affA (etaA A), bVal])

-- The condition 0 is not 1 (used by `decide` below).
#guard (0 : Int64) != 1

theorem addAffine_alias_obs (P : MPoint 4) (A : MAffine 4) (inf : Int64) (hinf : inf = 0 ∨ inf = 1) :
    obs 3 (Phase1.Nistec.runNistec Phase1.Nistec.p256Prog Phase1.Nistec.p256Vars "P256Point.AddAffine"
      ([0, 0, 1].map (GoValue.hptr · []) ++ [.i64 inf]) [ptP P, affA A]) =
    some (some (.hptr 0 []), [ptP (if inf = 1 then P else addMixedL P A), affA A, bVal]) := by
  rw [runNistec_eq_S p256ElemStubs_sound, p256ElemStubs_eq]
  rcases hinf with rfl | rfl
  · have h := addAffine_alias0_lit fmul fsq fadd fsub P A
    simp only [etaP_eq, etaA_eq, eta2_eq, eta1_eq, selP_zero] at h
    rw [ite_eq_right (by decide)]
    exact h
  · have h := addAffine_alias1_lit fmul fsq fadd fsub P A
    simp only [etaP_eq, etaA_eq, eta2_eq, eta1_eq, selP_one] at h
    rw [ite_eq_left rfl]
    exact h

/-- `p.AddAffine(p, a, inf)` on any limbs, inf ∈ {0, 1}. -/
theorem addAffine_alias_run (P : MPoint 4) (A : MAffine 4) (inf : Int64) (hinf : inf = 0 ∨ inf = 1) :
    Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.AddAffine"
      [ptP P, affA A] [0, 0, 1] [.i64 inf] =
      some [ptP (if inf = 1 then P else addMixedL P A), affA A] := by
  refine nCall_of_obs (r0 := 0) ?_ ?_ ?_ ?_
  · exact addAffine_alias_obs P A inf hinf
  · simp only [List.length_cons, List.length_nil]
  · rfl
  · exact fun hp => by simp [List.mapM_cons, affA, viewOf_ptP, viewOf_affV]

/-- `p.AddAffine(p, a, inf)`, inf ∈ {0, 1}, coordinates below p: `p` as it
    was if inf = 1, Algorithm 5 of the decoded `p` and `a` if inf = 0. -/
theorem addAffine_alias (P : MPoint 4) (A : MAffine 4) (inf : Int64) (hinf : inf = 0 ∨ inf = 1)
    (h1 : c256.LtP P) (h2 : c256.LtA A) :
    ∃ R : MPoint 4,
      Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.AddAffine"
        [ptP P, affA A] [0, 0, 1] [.i64 inf] = some [ptP R, affA A] ∧
      c256.LtP R ∧
      c256.decP R = if inf = 1 then c256.decP P
        else rcbAddMixed c256.bF (c256.decP P) (c256.dec A.x) (c256.dec A.y) := by
  refine ⟨_, addAffine_alias_run P A inf hinf, ?_⟩
  by_cases hi : inf = 1
  · simp only [hi, ite_eq_left]
    exact ⟨h1, by simp⟩
  · simp only [hi, ite_eq_right, not_false_eq_true]
    exact addMixedL_dec P A h1 h2

end Go.Gate.P256Points
