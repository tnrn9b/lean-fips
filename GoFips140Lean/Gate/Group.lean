/-
  Gate/Group.lean — the facts about each NIST curve that agreement with
  affine addition needs: p is prime, p > 3, and x³ − 3x + b has no root mod p (so no point
  of the curve has y = 0, and doubling never meets a zero denominator).

  Primality is `checkPrime_sound` (Spec/Pocklington.lean) applied to the
  Pocklington certificate `pNNNPrime`, and the no-root fact is
  `checkNoRoot_sound` (Spec/NoRoot.lean) applied to `pNNNRoot`; both
  certificates are in GoFips140Lean/Generated/Certs.lean, written by
  tools/gen-certs.py and not trusted. Each check runs in the kernel by
  `decide +kernel` (the elaborator's own `decide` evaluation runs out of
  recursion depth on these terms), after a `#guard` of the same call.

  The curve's b in `Fp p` is `c.bF = ⟨c.b % c.p, _⟩`, definitionally
  `Fin.ofNat c.p c.b`, the form `checkNoRoot_sound` concludes with.

  The end of the file joins these facts to the point theorems of
  Gate/PNNNPoints.lean. Those say that `Add`, `Double` and P-256's
  `AddAffine` compute the complete formulas (`rcbAdd`, `rcbDouble`,
  `rcbAddMixed`) on the decoded inputs; Spec/RCBGroup.lean says that, for
  inputs on the curve over a prime p > 3 with no root of the cubic, the
  formulas give a point on the curve whose affine image is the
  chord-and-tangent sum (`affAdd`). Together: for inputs on the curve, the
  Go functions' results are on the curve and are the affine sums. Each
  corollary keeps the call exactly as its point theorem states it.
-/
import GoFips140Lean.Spec.Curve
import GoFips140Lean.Spec.Pocklington
import GoFips140Lean.Spec.NoRoot
import GoFips140Lean.Spec.RCBGroup
import GoFips140Lean.Generated.Certs
import GoFips140Lean.Gate.P224Points
import GoFips140Lean.Gate.P256Points
import GoFips140Lean.Gate.P384Points
import GoFips140Lean.Gate.P521Points

set_option autoImplicit false

namespace Go.Gate.Group

open Go.Spec Go.Generated.Certs

/-! ## P-224 -/

#guard checkPrime p224Prime && p224Prime.n == c224.p

theorem c224_prime : IsPrime c224.p := by
  have h : (checkPrime p224Prime && p224Prime.n == c224.p) = true := by decide +kernel
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2 ▸ checkPrime_sound p224Prime h.1

#guard 3 < c224.p

theorem c224_p_gt_three : 3 < c224.p := by decide +kernel

#guard checkNoRoot c224.p c224.b p224Root

theorem c224_noRoot : NoRoot c224.p c224.bF := by
  have h : checkNoRoot c224.p c224.b p224Root = true := by decide +kernel
  exact checkNoRoot_sound c224_prime h

/-! ## P-256 -/

#guard checkPrime p256Prime && p256Prime.n == c256.p

theorem c256_prime : IsPrime c256.p := by
  have h : (checkPrime p256Prime && p256Prime.n == c256.p) = true := by decide +kernel
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2 ▸ checkPrime_sound p256Prime h.1

#guard 3 < c256.p

theorem c256_p_gt_three : 3 < c256.p := by decide +kernel

#guard checkNoRoot c256.p c256.b p256Root

theorem c256_noRoot : NoRoot c256.p c256.bF := by
  have h : checkNoRoot c256.p c256.b p256Root = true := by decide +kernel
  exact checkNoRoot_sound c256_prime h

/-! ## P-384 -/

#guard checkPrime p384Prime && p384Prime.n == c384.p

theorem c384_prime : IsPrime c384.p := by
  have h : (checkPrime p384Prime && p384Prime.n == c384.p) = true := by decide +kernel
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2 ▸ checkPrime_sound p384Prime h.1

#guard 3 < c384.p

theorem c384_p_gt_three : 3 < c384.p := by decide +kernel

#guard checkNoRoot c384.p c384.b p384Root

theorem c384_noRoot : NoRoot c384.p c384.bF := by
  have h : checkNoRoot c384.p c384.b p384Root = true := by decide +kernel
  exact checkNoRoot_sound c384_prime h

/-! ## P-521 -/

#guard checkPrime p521Prime && p521Prime.n == c521.p

theorem c521_prime : IsPrime c521.p := by
  have h : (checkPrime p521Prime && p521Prime.n == c521.p) = true := by decide +kernel
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2 ▸ checkPrime_sound p521Prime h.1

#guard 3 < c521.p

theorem c521_p_gt_three : 3 < c521.p := by decide +kernel

#guard checkNoRoot c521.p c521.b p521Root

theorem c521_noRoot : NoRoot c521.p c521.bF := by
  have h : checkNoRoot c521.p c521.b p521Root = true := by decide +kernel
  exact checkNoRoot_sound c521_prime h

/-! ## The point functions agree with affine addition

  For inputs below p whose decoded points are on the curve, each result is
  below p, decodes to a point on the curve, and its affine image is
  `affAdd` of the inputs' affine images. The proofs take the point
  theorem's result and rewrite with the generic theorems of
  Spec/RCBGroup.lean at the curve's prime, p > 3 and no-root facts. -/

/-! ### P-224 -/

theorem p224_add_aff (q P1 P2 : MPoint 4) (h1 : c224.LtP P1) (h2 : c224.LtP P2)
    (hc1 : ProjOnCurve c224.bF (c224.decP P1)) (hc2 : ProjOnCurve c224.bF (c224.decP P2)) :
    ∃ R : MPoint 4,
      Phase1.Nistec.nCall Phase1.Nistec.p224Prog Phase1.Nistec.c224 "P224Point.Add"
        [PointRun.ptP q, PointRun.ptP P1, PointRun.ptP P2] [0, 1, 2] [] =
        some [PointRun.ptP R, PointRun.ptP P1, PointRun.ptP P2] ∧
      c224.LtP R ∧ ProjOnCurve c224.bF (c224.decP R) ∧
      toAff (c224.decP R) = affAdd c224.bF (toAff (c224.decP P1)) (toAff (c224.decP P2)) := by
  obtain ⟨R, hrun, hlt, hdec⟩ := P224Points.add_correct q P1 P2 h1 h2
  refine ⟨R, hrun, hlt, ?_, ?_⟩ <;> rw [hdec]
  · exact rcbAdd_onCurve c224_prime c224_p_gt_three c224_noRoot hc1 hc2
  · exact rcbAdd_aff c224_prime c224_p_gt_three c224_noRoot hc1 hc2

theorem p224_double_aff (q P : MPoint 4) (h : c224.LtP P)
    (hc : ProjOnCurve c224.bF (c224.decP P)) :
    ∃ R : MPoint 4,
      Phase1.Nistec.nCall Phase1.Nistec.p224Prog Phase1.Nistec.c224 "P224Point.Double"
        [PointRun.ptP q, PointRun.ptP P] [0, 1] [] =
        some [PointRun.ptP R, PointRun.ptP P] ∧
      c224.LtP R ∧ ProjOnCurve c224.bF (c224.decP R) ∧
      toAff (c224.decP R) = affAdd c224.bF (toAff (c224.decP P)) (toAff (c224.decP P)) := by
  obtain ⟨R, hrun, hlt, hdec⟩ := P224Points.double_correct q P h
  refine ⟨R, hrun, hlt, ?_, ?_⟩ <;> rw [hdec]
  · exact rcbDouble_onCurve c224_prime c224_p_gt_three c224_noRoot hc
  · exact rcbDouble_aff c224_prime c224_p_gt_three c224_noRoot hc

/-! ### P-256 -/

theorem p256_add_aff (q P1 P2 : MPoint 4) (h1 : c256.LtP P1) (h2 : c256.LtP P2)
    (hc1 : ProjOnCurve c256.bF (c256.decP P1)) (hc2 : ProjOnCurve c256.bF (c256.decP P2)) :
    ∃ R : MPoint 4,
      Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.Add"
        [P256Points.ptP q, P256Points.ptP P1, P256Points.ptP P2] [0, 1, 2] [] =
        some [P256Points.ptP R, P256Points.ptP P1, P256Points.ptP P2] ∧
      c256.LtP R ∧ ProjOnCurve c256.bF (c256.decP R) ∧
      toAff (c256.decP R) = affAdd c256.bF (toAff (c256.decP P1)) (toAff (c256.decP P2)) := by
  obtain ⟨R, hrun, hlt, hdec⟩ := P256Points.add_correct q P1 P2 h1 h2
  refine ⟨R, hrun, hlt, ?_, ?_⟩ <;> rw [hdec]
  · exact rcbAdd_onCurve c256_prime c256_p_gt_three c256_noRoot hc1 hc2
  · exact rcbAdd_aff c256_prime c256_p_gt_three c256_noRoot hc1 hc2

theorem p256_double_aff (q P : MPoint 4) (h : c256.LtP P)
    (hc : ProjOnCurve c256.bF (c256.decP P)) :
    ∃ R : MPoint 4,
      Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.Double"
        [P256Points.ptP q, P256Points.ptP P] [0, 1] [] =
        some [P256Points.ptP R, P256Points.ptP P] ∧
      c256.LtP R ∧ ProjOnCurve c256.bF (c256.decP R) ∧
      toAff (c256.decP R) = affAdd c256.bF (toAff (c256.decP P)) (toAff (c256.decP P)) := by
  obtain ⟨R, hrun, hlt, hdec⟩ := P256Points.double_correct q P h
  refine ⟨R, hrun, hlt, ?_, ?_⟩ <;> rw [hdec]
  · exact rcbDouble_onCurve c256_prime c256_p_gt_three c256_noRoot hc
  · exact rcbDouble_aff c256_prime c256_p_gt_three c256_noRoot hc

/-- `AddAffine` with `inf = 1` returns `p1` unchanged, as
    `P256Points.addAffine_correct` states; with `inf = 0` and the affine
    operand on the curve, the result is on the curve and is the affine sum. -/
theorem p256_addAffine_aff (q P : MPoint 4) (A : MAffine 4) (inf : Int64)
    (hinf : inf = 0 ∨ inf = 1) (h1 : c256.LtP P) (h2 : c256.LtA A)
    (hc : ProjOnCurve c256.bF (c256.decP P))
    (hA : inf = 0 → OnCurve c256.bF (c256.dec A.x) (c256.dec A.y)) :
    ∃ R : MPoint 4,
      Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.AddAffine"
        [P256Points.ptP q, P256Points.ptP P, P256Points.affA A] [0, 1, 2] [.i64 inf] =
        some [P256Points.ptP R, P256Points.ptP P, P256Points.affA A] ∧
      c256.LtP R ∧
      if inf = 1 then c256.decP R = c256.decP P
      else ProjOnCurve c256.bF (c256.decP R) ∧
        toAff (c256.decP R) =
          affAdd c256.bF (toAff (c256.decP P)) (some (c256.dec A.x, c256.dec A.y)) := by
  obtain ⟨R, hrun, hlt, hdec⟩ := P256Points.addAffine_correct q P A inf hinf h1 h2
  refine ⟨R, hrun, hlt, ?_⟩
  by_cases hi : inf = 1
  · rw [ite_eq_left hi] at hdec ⊢
    exact hdec
  · rw [ite_eq_right hi] at hdec ⊢
    have hxy := hA (hinf.resolve_right hi)
    rw [hdec]
    exact ⟨rcbAddMixed_onCurve c256_prime c256_p_gt_three c256_noRoot hc hxy,
      rcbAddMixed_aff c256_prime c256_p_gt_three c256_noRoot hc hxy⟩

/-! ### P-384 -/

theorem p384_add_aff (q P1 P2 : MPoint 6) (h1 : c384.LtP P1) (h2 : c384.LtP P2)
    (hc1 : ProjOnCurve c384.bF (c384.decP P1)) (hc2 : ProjOnCurve c384.bF (c384.decP P2)) :
    ∃ R : MPoint 6,
      Phase1.Nistec.nCall Phase1.Nistec.p384Prog Phase1.Nistec.c384 "P384Point.Add"
        [PointRun.ptP q, PointRun.ptP P1, PointRun.ptP P2] [0, 1, 2] [] =
        some [PointRun.ptP R, PointRun.ptP P1, PointRun.ptP P2] ∧
      c384.LtP R ∧ ProjOnCurve c384.bF (c384.decP R) ∧
      toAff (c384.decP R) = affAdd c384.bF (toAff (c384.decP P1)) (toAff (c384.decP P2)) := by
  obtain ⟨R, hrun, hlt, hdec⟩ := P384Points.add_correct q P1 P2 h1 h2
  refine ⟨R, hrun, hlt, ?_, ?_⟩ <;> rw [hdec]
  · exact rcbAdd_onCurve c384_prime c384_p_gt_three c384_noRoot hc1 hc2
  · exact rcbAdd_aff c384_prime c384_p_gt_three c384_noRoot hc1 hc2

theorem p384_double_aff (q P : MPoint 6) (h : c384.LtP P)
    (hc : ProjOnCurve c384.bF (c384.decP P)) :
    ∃ R : MPoint 6,
      Phase1.Nistec.nCall Phase1.Nistec.p384Prog Phase1.Nistec.c384 "P384Point.Double"
        [PointRun.ptP q, PointRun.ptP P] [0, 1] [] =
        some [PointRun.ptP R, PointRun.ptP P] ∧
      c384.LtP R ∧ ProjOnCurve c384.bF (c384.decP R) ∧
      toAff (c384.decP R) = affAdd c384.bF (toAff (c384.decP P)) (toAff (c384.decP P)) := by
  obtain ⟨R, hrun, hlt, hdec⟩ := P384Points.double_correct q P h
  refine ⟨R, hrun, hlt, ?_, ?_⟩ <;> rw [hdec]
  · exact rcbDouble_onCurve c384_prime c384_p_gt_three c384_noRoot hc
  · exact rcbDouble_aff c384_prime c384_p_gt_three c384_noRoot hc

/-! ### P-521 -/

theorem p521_add_aff (q P1 P2 : MPoint 9) (h1 : c521.LtP P1) (h2 : c521.LtP P2)
    (hc1 : ProjOnCurve c521.bF (c521.decP P1)) (hc2 : ProjOnCurve c521.bF (c521.decP P2)) :
    ∃ R : MPoint 9,
      Phase1.Nistec.nCall Phase1.Nistec.p521Prog Phase1.Nistec.c521 "P521Point.Add"
        [PointRun.ptP q, PointRun.ptP P1, PointRun.ptP P2] [0, 1, 2] [] =
        some [PointRun.ptP R, PointRun.ptP P1, PointRun.ptP P2] ∧
      c521.LtP R ∧ ProjOnCurve c521.bF (c521.decP R) ∧
      toAff (c521.decP R) = affAdd c521.bF (toAff (c521.decP P1)) (toAff (c521.decP P2)) := by
  obtain ⟨R, hrun, hlt, hdec⟩ := P521Points.add_correct q P1 P2 h1 h2
  refine ⟨R, hrun, hlt, ?_, ?_⟩ <;> rw [hdec]
  · exact rcbAdd_onCurve c521_prime c521_p_gt_three c521_noRoot hc1 hc2
  · exact rcbAdd_aff c521_prime c521_p_gt_three c521_noRoot hc1 hc2

theorem p521_double_aff (q P : MPoint 9) (h : c521.LtP P)
    (hc : ProjOnCurve c521.bF (c521.decP P)) :
    ∃ R : MPoint 9,
      Phase1.Nistec.nCall Phase1.Nistec.p521Prog Phase1.Nistec.c521 "P521Point.Double"
        [PointRun.ptP q, PointRun.ptP P] [0, 1] [] =
        some [PointRun.ptP R, PointRun.ptP P] ∧
      c521.LtP R ∧ ProjOnCurve c521.bF (c521.decP R) ∧
      toAff (c521.decP R) = affAdd c521.bF (toAff (c521.decP P)) (toAff (c521.decP P)) := by
  obtain ⟨R, hrun, hlt, hdec⟩ := P521Points.double_correct q P h
  refine ⟨R, hrun, hlt, ?_, ?_⟩ <;> rw [hdec]
  · exact rcbDouble_onCurve c521_prime c521_p_gt_three c521_noRoot hc
  · exact rcbDouble_aff c521_prime c521_p_gt_three c521_noRoot hc

end Go.Gate.Group
