/-
  Spec/Weierstrass.lean — short Weierstrass curves with a = −3, affine
  chord-and-tangent addition, and the map from projective points.

  The curve is y² = x³ − 3x + b over `Fp p`. This file fixes the reference
  that the complete formulas of Spec/RCB.lean are proved against:
  - `OnCurve b x y` and `ProjOnCurve b P` (Y²Z = X³ − 3XZ² + bZ³, not all
    three coordinates zero);
  - `NoRoot p b`: the cubic x³ − 3x + b has no root in `Fp p`. Spec/RCBGroup.lean
    states the same body inline as its hypothesis `hnr`;
  - `Aff p = Option (Fp p × Fp p)`, `none` the point at infinity, with
    `affNeg` and the textbook `affAdd`;
  - `toAff`, from (X : Y : Z) to (X/Z, Y/Z), `none` when Z = 0.

  Division is multiplication by `Fp.inv a = a ^ (p − 2)` (Spec/Prime.lean),
  so every definition computes and the guards below run on 𝔽₁₁.

  The lemmas:
  - `toAff_smul`: scaling all three coordinates by k ≠ 0 does not change the
    affine image. Go's points are never normalised, so this is what lets a
    statement about Z = 1 carry over to every representative.
  - `ProjOnCurve.z_eq_zero`: on the curve, Z = 0 forces X³ = 0, so X = 0 (no
    zero divisors), and then Y ≠ 0: the only point at infinity is (0 : Y : 0).
  - `ProjOnCurve.toAff_onCurve`: Z ≠ 0 maps to an affine point on the curve;
    the projective equation times (Z⁻¹)³ is the affine one.
  Each ring step is a standalone lemma (`scale_inv_eq`, `cube_of_z_zero`,
  `onCurve_of_inv`) proved by `grind` with no disjunction in its context.
-/
import GoFips140Lean.Spec.Prime

set_option autoImplicit false

namespace Go.Spec

/-! ## Definitions -/

/-- The cubic x³ − 3x + b has no root in `Fp p`. -/
def NoRoot (p : Nat) [NeZero p] (b : Fp p) : Prop := ∀ x : Fp p, x * x * x - 3 * x + b ≠ 0

/-- Decided by enumerating `Fp p`; for the guards only. -/
instance (p : Nat) [NeZero p] (b : Fp p) : Decidable (NoRoot p b) :=
  decidable_of_iff ((List.finRange p).all fun x => x * x * x - 3 * x + b != 0) (by
    simp [NoRoot, List.all_eq_true, List.mem_finRange])

/-- A point of the curve in affine coordinates, `none` the point at infinity. -/
abbrev Aff (p : Nat) := Option (Fp p × Fp p)

/-- The negative of an affine point. -/
def affNeg {p : Nat} : Aff p → Aff p
  | none => none
  | some (x, y) => some (x, -y)

/-- `k` times each coordinate of `P`: another representative of the same
    projective point when `k ≠ 0`. -/
def Proj.smul {p : Nat} (k : Fp p) (P : Proj p) : Proj p := ⟨k * P.x, k * P.y, k * P.z⟩

section Curve
variable {p : Nat} [NeZero p]

/-- `(x, y)` lies on y² = x³ − 3x + b. -/
def OnCurve (b x y : Fp p) : Prop := y * y = x * x * x - 3 * x + b

instance (b x y : Fp p) : Decidable (OnCurve b x y) := by
  unfold OnCurve; infer_instance

/-- `P` lies on Y²Z = X³ − 3XZ² + bZ³ and is not (0 : 0 : 0). -/
def ProjOnCurve (b : Fp p) (P : Proj p) : Prop :=
  P.y * P.y * P.z = P.x ^ 3 - 3 * P.x * P.z ^ 2 + b * P.z ^ 3 ∧ (P.x, P.y, P.z) ≠ (0, 0, 0)

instance (b : Fp p) (P : Proj p) : Decidable (ProjOnCurve b P) := by
  unfold ProjOnCurve; infer_instance

set_option linter.unusedVariables false in
/-- Chord-and-tangent addition on y² = x³ − 3x + b. `none` is the identity;
    x₁ = x₂ with y₁ = −y₂ gives `none`; x₁ = x₂ otherwise takes the tangent
    slope (3x₁² − 3)/(2y₁), x₁ ≠ x₂ the chord slope (y₂ − y₁)/(x₂ − x₁); then
    x₃ = λ² − x₁ − x₂ and y₃ = λ(x₁ − x₃) − y₁. The formulas do not mention
    `b`; it names the curve the points are on. -/
def affAdd (b : Fp p) : Aff p → Aff p → Aff p
  | none, Q => Q
  | P, none => P
  | some (x₁, y₁), some (x₂, y₂) =>
    if x₁ = x₂ then
      if y₁ = -y₂ then none
      else
        let l := (3 * x₁ ^ 2 - 3) * Fp.inv (2 * y₁)
        let x₃ := l ^ 2 - x₁ - x₂
        some (x₃, l * (x₁ - x₃) - y₁)
    else
      let l := (y₂ - y₁) * Fp.inv (x₂ - x₁)
      let x₃ := l ^ 2 - x₁ - x₂
      some (x₃, l * (x₁ - x₃) - y₁)

/-- The affine point of (X : Y : Z): `none` when Z = 0, else (X/Z, Y/Z). -/
def toAff (P : Proj p) : Aff p :=
  if P.z = 0 then none else some (P.x * Fp.inv P.z, P.y * Fp.inv P.z)

end Curve

/-! ## Guards over 𝔽₁₁, b = 1 -/

/-- The affine points of y² = x³ − 3x + 1 over 𝔽₁₁, the point at infinity first. -/
private def aff11 : List (Aff 11) :=
  none :: (List.finRange 11).flatMap fun x =>
    ((List.finRange 11).filter fun y => y * y == x * x * x - 3 * x + 1).map fun y => some (x, y)

/-- The non-zero elements of 𝔽₁₁. -/
private def nonzero11 : List (Fp 11) := (List.finRange 11).filter (· != 0)

/-- Representatives (x·z : y·z : z) of the affine points for z = 2 and 7, and
    (0 : y : 0) for every non-zero y. -/
private def proj11 : List (Proj 11) :=
  (aff11.flatMap fun
    | none => []
    | some (x, y) => [(2 : Fp 11), 7].map fun z => Proj.mk (x * z) (y * z) z) ++
  nonzero11.map fun y => Proj.mk 0 y 0

/-- All 1331 triples over 𝔽₁₁. -/
private def allProj11 : List (Proj 11) :=
  (List.finRange 11).flatMap fun x => (List.finRange 11).flatMap fun y =>
    (List.finRange 11).map fun z => Proj.mk x y z

-- The cubic x³ − 3x + 1 has no root mod 11; x³ − 3x + 3 has the root 4.
#guard NoRoot 11 1
#guard ¬ NoRoot 11 3
-- Sixteen affine points and the point at infinity, all on the curve.
#guard aff11.length = 17
#guard aff11.all fun
  | none => true
  | some (x, y) => decide (OnCurve 1 x y)

-- affAdd stays on the curve.
#guard aff11.all fun P => aff11.all fun Q => aff11.contains (affAdd 1 P Q)
-- none is the identity on both sides.
#guard aff11.all fun P => affAdd 1 none P == P && affAdd 1 P none == P
-- affAdd is commutative.
#guard aff11.all fun P => aff11.all fun Q => affAdd 1 P Q == affAdd 1 Q P
-- P + (−P) = none, and −P is on the curve.
#guard aff11.all fun P => aff11.contains (affNeg P) && affAdd 1 P (affNeg P) == none
-- Associativity on all 4913 triples: not used later, but a wrong slope would
-- break it.
#guard aff11.all fun P => aff11.all fun Q => aff11.all fun R =>
  affAdd 1 (affAdd 1 P Q) R == affAdd 1 P (affAdd 1 Q R)

-- The representatives with z ≠ 1 are on the curve and map back.
#guard proj11.all fun P => decide (ProjOnCurve 1 P)
#guard aff11.all fun
  | none => true
  | some (x, y) => [(2 : Fp 11), 7].all fun z => toAff (Proj.mk (x * z) (y * z) z) == some (x, y)
-- toAff_smul: every non-zero k, on every representative.
#guard proj11.all fun P => nonzero11.all fun k => toAff (P.smul k) == toAff P
-- k = 0 is excluded: it sends an affine point to none.
#guard toAff ((Proj.mk 2 6 2 : Proj 11).smul 0) != toAff (Proj.mk 2 6 2)
-- 170 projective points: 16 affine points times 10 scalings, and (0 : y : 0).
#guard (allProj11.filter fun P => decide (ProjOnCurve 1 P)).length = 16 * 10 + 10
-- z_eq_zero and toAff_onCurve on all 1331 triples.
#guard allProj11.all fun P => !decide (ProjOnCurve 1 P) ||
  if P.z == 0 then P.x == 0 && P.y != 0
  else match toAff P with
    | some (x, y) => toAff P == some (P.x * Fp.inv P.z, P.y * Fp.inv P.z) && decide (OnCurve 1 x y)
    | none => false

/-! ## Lemmas -/

section Lemmas
variable {p : Nat} [NeZero p]

/-- The ring step of `toAff_smul`: if u inverts k·z and v inverts z, then
    k·a·u = a·v. -/
theorem scale_inv_eq {k a z u v : Fp p} (hu : k * z * u = 1) (hv : z * v = 1) :
    k * a * u = a * v := by
  grind

/-- Scaling by a non-zero `k` does not change the affine image. -/
theorem toAff_smul (hp : IsPrime p) {k : Fp p} {P : Proj p} (hk : k ≠ 0) :
    toAff (P.smul k) = toAff P := by
  by_cases hz : P.z = 0
  · have hkz : (P.smul k).z = 0 := by show k * P.z = 0; rw [hz]; grind
    simp only [toAff, hz, hkz, ↓reduceIte]
  · have hkz : k * P.z ≠ 0 := fun h => (Fp.mul_eq_zero hp h).elim hk hz
    have hkz' : (P.smul k).z ≠ 0 := hkz
    simp only [toAff, hz, hkz', ↓reduceIte]
    have hu : k * P.z * Fp.inv (k * P.z) = 1 := Fp.mul_inv hp hkz
    have hv : P.z * Fp.inv P.z = 1 := Fp.mul_inv hp hz
    show some (k * P.x * Fp.inv (k * P.z), k * P.y * Fp.inv (k * P.z)) = _
    rw [scale_inv_eq (a := P.x) hu hv, scale_inv_eq (a := P.y) hu hv]

/-- The ring step of `ProjOnCurve.z_eq_zero`: the curve equation at Z = 0. -/
theorem cube_of_z_zero {b x y : Fp p}
    (h : y * y * 0 = x ^ 3 - 3 * x * 0 ^ 2 + b * 0 ^ 3) : x * (x * x) = 0 := by
  grind

/-- On the curve, Z = 0 forces X = 0 and Y ≠ 0. -/
theorem ProjOnCurve.z_eq_zero (hp : IsPrime p) {b : Fp p} {P : Proj p}
    (hP : ProjOnCurve b P) (hz : P.z = 0) : P.x = 0 ∧ P.y ≠ 0 := by
  obtain ⟨he, hne⟩ := hP
  rw [hz] at he
  have hx : P.x = 0 := by
    rcases Fp.mul_eq_zero hp (cube_of_z_zero he) with h | h
    · exact h
    · rcases Fp.mul_eq_zero hp h with h | h <;> exact h
  refine ⟨hx, fun hy => hne ?_⟩
  rw [hx, hy, hz]

/-- The ring step of `ProjOnCurve.toAff_onCurve`: the projective equation
    times w³, with z·w = 1, is the affine equation at (x·w, y·w). -/
theorem onCurve_of_inv {b x y z w : Fp p}
    (h : y * y * z = x ^ 3 - 3 * x * z ^ 2 + b * z ^ 3) (hw : z * w = 1) :
    (y * w) * (y * w) = (x * w) * (x * w) * (x * w) - 3 * (x * w) + b := by
  grind

/-- A point of the curve with Z ≠ 0 maps to (X/Z, Y/Z), which is on the curve. -/
theorem ProjOnCurve.toAff_onCurve (hp : IsPrime p) {b : Fp p} {P : Proj p}
    (hP : ProjOnCurve b P) (hz : P.z ≠ 0) :
    toAff P = some (P.x * Fp.inv P.z, P.y * Fp.inv P.z) ∧
      OnCurve b (P.x * Fp.inv P.z) (P.y * Fp.inv P.z) :=
  ⟨by simp only [toAff, hz, ↓reduceIte], onCurve_of_inv hP.1 (Fp.mul_inv hp hz)⟩

end Lemmas

end Go.Spec
