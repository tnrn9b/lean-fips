/-
  Spec/RCBGroup.lean — the complete addition formulas against chord and
  tangent.

  Algorithm 4 of Renes, Costello and Batina (eprint 2015/1060, a = -3;
  `rcbAdd` in Spec/RCB.lean) on two affine points P = (x₁ : y₁ : 1) and
  Q = (x₂ : y₂ : 1) of y² = x³ − 3x + b, through its closed form
  `rcbAdd_closed`. Write (X₃ : Y₃ : Z₃) for the output.

  The identities. Each is a polynomial identity modulo the two curve
  equations, proved by `grind`'s ring solver with the equations as
  hypotheses; no division appears, the slopes' denominators are cleared.
  - `chord_x`, `chord_y`: with λ = (y₂ − y₁)/(x₂ − x₁), x₃ = λ² − x₁ − x₂ and
    y₃ = λ(x₁ − x₃) − y₁, X₃ · (x₂ − x₁)² = x₃ (x₂ − x₁)² · Z₃ and
    Y₃ · (x₂ − x₁)³ = y₃ (x₂ − x₁)³ · Z₃. They hold for every pair of curve
    points, x₁ = x₂ included (then the left side is 0 and the right is
    (y₂ − y₁)²·Z₃, which is 0 modulo the two curve equations: for curve
    points y₂ = ±y₁, and Z₃ = 0 at y₂ = −y₁ by `neg_case`), so they need no
    hypothesis beyond the curve.
  - `tangent_x`, `tangent_y`, `tangent_z`: Q = P, λ = (3x₁² − 3)/(2y₁),
    denominators cleared by powers of 2y₁; and Z₃ = 8y₁³.
  - `neg_case`: Q = (x₁ : −y₁ : 1). Then Z₃ = 0 and X₃ = 0 as ring identities,
    and Y₃ = W with
      W = (3x₁² − 3)(12x₁y₁² − (3x₁² − 3)²) − 8y₁⁴,
    which is (2y₁)³ times the y-coordinate of 2P.

  The non-vanishing argument (`affine_triple_ne_zero`). Under no zero
  divisors (`hdom`) and no root of x³ − 3x + b (`hnr`), with 2 ≠ 0:
  1. In a ring with no zero divisors on `Fin p`, a non-zero element is
     invertible (`Fp.exists_mul_eq_one`: multiplication by it is injective on
     the p elements, so it hits 1). Hence the homogenised cubic
     F(N, D) = N³ − 3ND² + bD³ is non-zero whenever D ≠ 0
     (`cubic_hom_ne_zero`): F(N, D) = 0 would make N·D⁻¹ a root.
  2. y₁ ≠ 0, since y₁ = 0 makes x₁ a root.
  3. Each case gives a coordinate C with C · C = F(N, D) modulo the curve
     equations, for an explicit N and a D that is a non-zero square:
     - x₁ ≠ x₂: C = Z₃, D = (x₁ − x₂)², N = (y₁ + y₂)² − (x₁ + x₂)(x₁ − x₂)²
       (`chord_z_ne_zero`). Here −Z₃ is (x₁ − x₂)³ times the y-coordinate of
       P − Q, and C · C = F(N, D) is the curve equation of P − Q with its
       denominators cleared.
     - x₁ = x₂, y₂ = −y₁: C = Y₃ = W, D = (2y₁)², N = (3x₁² − 3)² − 8x₁y₁²,
       the curve equation of 2P cleared (`neg_case_y_ne_zero`).
     - x₁ = x₂, y₂ = y₁: Z₃ = 8y₁³ = 2 · 2 · 2 · y₁ · y₁ · y₁, a product of
       non-zero factors.
     The curve equations give (y₂ − y₁)(y₂ + y₁) = 0 when x₁ = x₂, so the
     three cases are all.
  The cubic's no-root hypothesis is used at x₁ (step 2) and at the
  x-coordinate of P − Q or 2P (step 3), never only at the inputs: y₁ ≠ 0
  alone does not make W non-zero. Over 𝔽₁₁ with b = 3 the point (5, 5) has
  W = 0 (2P has y = 0), and the guards below pin that.

  The generic theorems. For a prime p > 3 and b with `NoRoot p b`, on points
  of the curve (`ProjOnCurve`, Spec/Weierstrass.lean): `rcbAdd_onCurve` and
  `rcbAdd_aff` (Algorithm 4 gives a point of the curve whose affine image is
  `affAdd` of the inputs' images), and likewise `rcbDouble_onCurve`,
  `rcbDouble_aff`, `rcbAddMixed_onCurve`, `rcbAddMixed_aff`. The route:
  - Scaling (`rcbAdd_smul`, `rcbDouble_smul`, `rcbAddMixed_smul`): each
    algorithm is homogeneous, of degree 2 in each input of addition, 4 for
    doubling and 2 for mixed addition, from the closed forms. With
    `toAff_smul`, any representative with Z ≠ 0 reduces to Z = 1
    (`Proj.eq_smul_affine`).
  - The identity as an input (`rcbAdd_inf_left`, `rcbAdd_inf_right`): with
    (0 : Y₁ : 0) on the left the output is Q scaled by Y₁²Y₂, on the right P
    scaled by Y₁Y₂². The scale is non-zero because no curve point has Y = 0
    when the cubic has no root (`ProjOnCurve.y_ne_zero`).
  - Two affine points (`rcbAdd_affine`): x₁ ≠ x₂ is the chord, where Z₃ ≠ 0
    and `chord_x`, `chord_y` divided by (x₂ − x₁)² and (x₂ − x₁)³ give
    (X₃ : Y₃ : Z₃) = Z₃ · (x₃ : y₃ : 1); x₁ = x₂ with y₁ = −y₂ is
    (0 : W : 0) with W ≠ 0, the identity; x₁ = x₂ otherwise forces y₂ = y₁
    (the curve equations give (y₂ − y₁)(y₂ + y₁) = 0) and y₁ ≠ 0, the tangent,
    likewise with 2y₁ and Z₃ = 8y₁³. That (x₃, y₃) is on the curve is a small
    identity with the slope's denominator inverted (`chord_onCurve`,
    `tangent_onCurve`); the projective curve equation of (X₃ : Y₃ : Z₃) proved
    outright modulo the two curve equations would be a degree-12 identity,
    which `grind` proves only with a raised `maxRecDepth`, in about ten
    seconds and 2 GB.
  - Doubling is addition of the point to itself on the curve
    (`rcbDouble_eq_rcbAdd`: X and Y agree as polynomials, Z modulo the curve
    equation), and mixed addition is addition with Z₂ = 1
    (`rcbAddMixed_eq_rcbAdd`).

  Guards: every identity and every non-vanishing claim on all pairs of the
  sixteen affine points of y² = x³ − 3x + 1 over 𝔽₁₁ (whose cubic has no
  root), and the failure of non-vanishing for curves whose cubic has one;
  the generic theorems and the scaling helpers on fifty projective points of
  that curve (the identity twice, each affine point at Z = 1, 2 and 7).
-/
import GoFips140Lean.Spec.RCB
import GoFips140Lean.Spec.Weierstrass

set_option autoImplicit false

namespace Go.Spec

/-! ## Guards over 𝔽₁₁ -/

/-- The affine points of y² = x³ − 3x + b over 𝔽₁₁. -/
private def pts11 (b : Fp 11) : List (Fp 11 × Fp 11) :=
  (List.finRange 11).flatMap fun x =>
    ((List.finRange 11).filter fun y => y * y == x * x * x - 3 * x + b).map (x, ·)

/-- Algorithm 4 on two affine points over 𝔽₁₁. -/
private def add11 (b : Fp 11) (P Q : Fp 11 × Fp 11) : Proj 11 :=
  rcbAdd b (Proj.mk P.1 P.2 1) (Proj.mk Q.1 Q.2 1)

-- b = 1: the cubic has no root, and there are sixteen affine points.
#guard (pts11 1).length = 16
#guard (List.finRange 11).all fun x => x * x * x - 3 * x + 1 != 0

-- chord_x and chord_y, on all 256 pairs.
#guard (pts11 1).all fun (x₁, y₁) => (pts11 1).all fun (x₂, y₂) =>
  let R := add11 1 (x₁, y₁) (x₂, y₂)
  R.x * (x₂ - x₁) ^ 2 == ((y₂ - y₁) ^ 2 - (x₁ + x₂) * (x₂ - x₁) ^ 2) * R.z
#guard (pts11 1).all fun (x₁, y₁) => (pts11 1).all fun (x₂, y₂) =>
  let R := add11 1 (x₁, y₁) (x₂, y₂)
  R.y * (x₂ - x₁) ^ 3 ==
    ((y₂ - y₁) * (x₁ * (x₂ - x₁) ^ 2 - ((y₂ - y₁) ^ 2 - (x₁ + x₂) * (x₂ - x₁) ^ 2))
      - y₁ * (x₂ - x₁) ^ 3) * R.z

-- tangent_x, tangent_y, tangent_z, on all sixteen points.
#guard (pts11 1).all fun (x₁, y₁) =>
  let R := add11 1 (x₁, y₁) (x₁, y₁)
  R.x * (2 * y₁) ^ 2 == ((3 * x₁ ^ 2 - 3) ^ 2 - 2 * x₁ * (2 * y₁) ^ 2) * R.z &&
  R.y * (2 * y₁) ^ 3 ==
    ((3 * x₁ ^ 2 - 3) * (x₁ * (2 * y₁) ^ 2 - ((3 * x₁ ^ 2 - 3) ^ 2 - 2 * x₁ * (2 * y₁) ^ 2))
      - y₁ * (2 * y₁) ^ 3) * R.z &&
  R.z == 8 * y₁ ^ 3

-- neg_case and neg_case_y_ne_zero, on all sixteen points.
#guard (pts11 1).all fun (x₁, y₁) =>
  let R := add11 1 (x₁, y₁) (x₁, -y₁)
  R.z == 0 && R.x == 0 &&
  R.y == (3 * x₁ ^ 2 - 3) * (12 * x₁ * y₁ ^ 2 - (3 * x₁ ^ 2 - 3) ^ 2) - 8 * y₁ ^ 4 &&
  R.y != 0

-- neg_y_sq on all sixteen points, chord_z_sq on all 256 pairs.
#guard (pts11 1).all fun (x₁, y₁) =>
  let R := add11 1 (x₁, y₁) (x₁, -y₁)
  let N := (3 * x₁ ^ 2 - 3) ^ 2 - 8 * x₁ * y₁ ^ 2
  let D := (2 * y₁) * (2 * y₁)
  R.y * R.y == N ^ 3 - 3 * N * D ^ 2 + 1 * D ^ 3
#guard (pts11 1).all fun (x₁, y₁) => (pts11 1).all fun (x₂, y₂) =>
  let R := add11 1 (x₁, y₁) (x₂, y₂)
  let N := (y₁ + y₂) ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2
  let D := (x₁ - x₂) * (x₁ - x₂)
  R.z * R.z == N ^ 3 - 3 * N * D ^ 2 + 1 * D ^ 3

-- chord_z_ne_zero and affine_triple_ne_zero, on all 256 pairs.
#guard (pts11 1).all fun P => (pts11 1).all fun Q =>
  P.1 == Q.1 || (add11 1 P Q).z != 0
#guard (pts11 1).all fun P => (pts11 1).all fun Q =>
  let R := add11 1 P Q
  (R.x, R.y, R.z) != (0, 0, 0)

-- Where the cubic has a root the triple can vanish. b = 3 (root 4): the
-- chord case at (0, 5), (1, 10), and P + (−P) at (5, 5), whose y is not 0
-- but whose double has y = 0.
#guard (List.finRange 11).any fun x => x * x * x - 3 * x + 3 == 0
#guard (pts11 3).contains (0, 5) && (pts11 3).contains (1, 10) && (pts11 3).contains (5, 5)
#guard let R := add11 3 (0, 5) (1, 10); (R.x, R.y, R.z) == (0, 0, 0)
#guard let R := add11 3 (5, 5) (5, -5); (R.x, R.y, R.z) == (0, 0, 0)

/-! ## Guards for the generic theorems, over 𝔽₁₁ with b = 1 -/

/-- Points of y² = x³ − 3x + 1 over 𝔽₁₁ in projective coordinates: the
    identity as (0 : 1 : 0) and (0 : 5 : 0), and each affine point (x, y) as
    (x·z : y·z : z) for z = 1, 2 and 7. -/
private def projPts11 : List (Proj 11) :=
  [Proj.mk 0 1 0, Proj.mk 0 5 0] ++
    (pts11 1).flatMap fun (x, y) => [(1 : Fp 11), 2, 7].map fun z => Proj.mk (x * z) (y * z) z

#guard projPts11.length = 50
#guard projPts11.all fun P => decide (ProjOnCurve 1 P)

-- rcbAdd_onCurve and rcbAdd_aff, on all 2500 pairs.
#guard projPts11.all fun P => projPts11.all fun Q =>
  decide (ProjOnCurve 1 (rcbAdd 1 P Q)) && toAff (rcbAdd 1 P Q) == affAdd 1 (toAff P) (toAff Q)
-- rcbDouble_onCurve and rcbDouble_aff, on all fifty points.
#guard projPts11.all fun P =>
  decide (ProjOnCurve 1 (rcbDouble 1 P)) && toAff (rcbDouble 1 P) == affAdd 1 (toAff P) (toAff P)
-- rcbAddMixed_onCurve and rcbAddMixed_aff, on all fifty points against the
-- sixteen affine points.
#guard projPts11.all fun P => (pts11 1).all fun (x, y) =>
  decide (ProjOnCurve 1 (rcbAddMixed 1 P x y)) &&
    toAff (rcbAddMixed 1 P x y) == affAdd 1 (toAff P) (some (x, y))
-- The scaling helpers, with k, m ∈ {3, 10}.
#guard projPts11.all fun P => projPts11.all fun Q => [(3 : Fp 11), 10].all fun k =>
  [(3 : Fp 11), 10].all fun m =>
    rcbAdd 1 (P.smul k) (Q.smul m) == (rcbAdd 1 P Q).smul (k ^ 2 * m ^ 2)
#guard projPts11.all fun P => [(3 : Fp 11), 10].all fun k =>
  rcbDouble 1 (P.smul k) == (rcbDouble 1 P).smul (k ^ 4) &&
    (pts11 1).all fun (x, y) => rcbAddMixed 1 (P.smul k) x y == (rcbAddMixed 1 P x y).smul (k ^ 2)
-- Doubling is addition of a point to itself only on the curve: off it the
-- Z-coordinates differ (Z₃ = 8Y³Z uses the curve equation).
#guard projPts11.all fun P => rcbDouble 1 P == rcbAdd 1 P P
#guard rcbDouble (1 : Fp 11) (Proj.mk 1 1 1) != rcbAdd 1 (Proj.mk 1 1 1) (Proj.mk 1 1 1)

/-! ## The identities -/

section Identities
variable {p : Nat} [NeZero p]

theorem chord_x (b x₁ y₁ x₂ y₂ : Fp p)
    (h₁ : y₁ * y₁ = x₁ * x₁ * x₁ - 3 * x₁ + b) (h₂ : y₂ * y₂ = x₂ * x₂ * x₂ - 3 * x₂ + b) :
    (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₂ y₂ 1)).x * (x₂ - x₁) ^ 2 =
      ((y₂ - y₁) ^ 2 - (x₁ + x₂) * (x₂ - x₁) ^ 2) *
        (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₂ y₂ 1)).z := by
  obtain ⟨hx, -, hz⟩ := rcbAdd_closed b (Proj.mk x₁ y₁ 1) (Proj.mk x₂ y₂ 1)
  simp only at hx hz
  rw [hx, hz]
  grind

theorem chord_y (b x₁ y₁ x₂ y₂ : Fp p)
    (h₁ : y₁ * y₁ = x₁ * x₁ * x₁ - 3 * x₁ + b) (h₂ : y₂ * y₂ = x₂ * x₂ * x₂ - 3 * x₂ + b) :
    (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₂ y₂ 1)).y * (x₂ - x₁) ^ 3 =
      ((y₂ - y₁) * (x₁ * (x₂ - x₁) ^ 2 - ((y₂ - y₁) ^ 2 - (x₁ + x₂) * (x₂ - x₁) ^ 2))
        - y₁ * (x₂ - x₁) ^ 3) * (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₂ y₂ 1)).z := by
  obtain ⟨-, hy, hz⟩ := rcbAdd_closed b (Proj.mk x₁ y₁ 1) (Proj.mk x₂ y₂ 1)
  simp only at hy hz
  rw [hy, hz]
  grind

theorem tangent_x (b x₁ y₁ : Fp p) (h₁ : y₁ * y₁ = x₁ * x₁ * x₁ - 3 * x₁ + b) :
    (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₁ y₁ 1)).x * (2 * y₁) ^ 2 =
      ((3 * x₁ ^ 2 - 3) ^ 2 - 2 * x₁ * (2 * y₁) ^ 2) *
        (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₁ y₁ 1)).z := by
  obtain ⟨hx, -, hz⟩ := rcbAdd_closed b (Proj.mk x₁ y₁ 1) (Proj.mk x₁ y₁ 1)
  simp only at hx hz
  rw [hx, hz]
  grind

theorem tangent_y (b x₁ y₁ : Fp p) (h₁ : y₁ * y₁ = x₁ * x₁ * x₁ - 3 * x₁ + b) :
    (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₁ y₁ 1)).y * (2 * y₁) ^ 3 =
      ((3 * x₁ ^ 2 - 3) * (x₁ * (2 * y₁) ^ 2 - ((3 * x₁ ^ 2 - 3) ^ 2 - 2 * x₁ * (2 * y₁) ^ 2))
        - y₁ * (2 * y₁) ^ 3) * (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₁ y₁ 1)).z := by
  obtain ⟨-, hy, hz⟩ := rcbAdd_closed b (Proj.mk x₁ y₁ 1) (Proj.mk x₁ y₁ 1)
  simp only at hy hz
  rw [hy, hz]
  grind

theorem tangent_z (b x₁ y₁ : Fp p) (h₁ : y₁ * y₁ = x₁ * x₁ * x₁ - 3 * x₁ + b) :
    (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₁ y₁ 1)).z = 8 * y₁ ^ 3 := by
  obtain ⟨-, -, hz⟩ := rcbAdd_closed b (Proj.mk x₁ y₁ 1) (Proj.mk x₁ y₁ 1)
  simp only at hz
  rw [hz]
  grind

/-- P + (−P): the output is (0 : W : 0), W being (2y₁)³ times the
    y-coordinate of 2P. `neg_case_y_ne_zero` shows W ≠ 0 when the cubic has
    no root. -/
theorem neg_case (b x₁ y₁ : Fp p) (h₁ : y₁ * y₁ = x₁ * x₁ * x₁ - 3 * x₁ + b) :
    (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₁ (-y₁) 1)).z = 0 ∧
    (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₁ (-y₁) 1)).x = 0 ∧
    (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₁ (-y₁) 1)).y =
      (3 * x₁ ^ 2 - 3) * (12 * x₁ * y₁ ^ 2 - (3 * x₁ ^ 2 - 3) ^ 2) - 8 * y₁ ^ 4 := by
  obtain ⟨hx, hy, hz⟩ := rcbAdd_closed b (Proj.mk x₁ y₁ 1) (Proj.mk x₁ (-y₁) 1)
  simp only at hx hy hz
  refine ⟨?_, ?_, ?_⟩
  · rw [hz]; grind
  · rw [hx]; grind
  · rw [hy]; grind

/-- P + (−P): Y₃ · Y₃ is the homogenised cubic N³ − 3ND² + bD³ at
    N = (3x₁² − 3)² − 8x₁y₁², D = (2y₁)², the curve equation of 2P with its
    denominators cleared (x(2P) = N/D). -/
theorem neg_y_sq (b x₁ y₁ : Fp p) (h₁ : y₁ * y₁ = x₁ * x₁ * x₁ - 3 * x₁ + b) :
    (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₁ (-y₁) 1)).y *
        (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₁ (-y₁) 1)).y =
      ((3 * x₁ ^ 2 - 3) ^ 2 - 8 * x₁ * y₁ ^ 2) ^ 3 -
        3 * ((3 * x₁ ^ 2 - 3) ^ 2 - 8 * x₁ * y₁ ^ 2) * ((2 * y₁) * (2 * y₁)) ^ 2 +
        b * ((2 * y₁) * (2 * y₁)) ^ 3 := by
  obtain ⟨-, -, hW⟩ := neg_case b x₁ y₁ h₁
  rw [hW]
  grind

/-- Z₃ · Z₃ is the homogenised cubic N³ − 3ND² + bD³ at
    N = (y₁ + y₂)² − (x₁ + x₂)(x₁ − x₂)², D = (x₁ − x₂)²: −Z₃ is (x₁ − x₂)³
    times the y-coordinate of P − Q, and this is the curve equation of P − Q
    with its denominators cleared (x(P − Q) = N/D). -/
theorem chord_z_sq (b x₁ y₁ x₂ y₂ : Fp p)
    (h₁ : y₁ * y₁ = x₁ * x₁ * x₁ - 3 * x₁ + b) (h₂ : y₂ * y₂ = x₂ * x₂ * x₂ - 3 * x₂ + b) :
    (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₂ y₂ 1)).z *
        (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₂ y₂ 1)).z =
      ((y₁ + y₂) ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2) ^ 3 -
        3 * ((y₁ + y₂) ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2) * ((x₁ - x₂) * (x₁ - x₂)) ^ 2 +
        b * ((x₁ - x₂) * (x₁ - x₂)) ^ 3 := by
  obtain ⟨-, -, hz⟩ := rcbAdd_closed b (Proj.mk x₁ y₁ 1) (Proj.mk x₂ y₂ 1)
  simp only at hz
  rw [hz]
  grind

end Identities

/-! ## Non-vanishing -/

section NonVanishing
variable {p : Nat} [NeZero p]

/-- With no zero divisors, a non-zero element of `Fp p` is invertible:
    multiplication by it is injective on the p elements, so 1 is among its
    values. -/
theorem Fp.exists_mul_eq_one (hdom : ∀ u v : Fp p, u * v = 0 → u = 0 ∨ v = 0)
    (a : Fp p) (ha : a ≠ 0) : ∃ c, a * c = 1 := by
  refine Classical.byContradiction fun hno => ?_
  have hnd : ((List.finRange p).map (a * ·)).Nodup :=
    List.Pairwise.map (a * ·) (fun x y hxy hxy' => hxy (by
      rcases hdom a (x - y) (by grind) with h | h
      · exact absurd h ha
      · grind)) (List.nodup_finRange p)
  have hsub : (List.finRange p).map (a * ·) ⊆ (List.finRange p).erase 1 := by
    intro z hz
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hz
    exact (List.mem_erase_of_ne (fun h => hno ⟨c, h⟩)).2 (List.mem_finRange _)
  have hle := hnd.length_le_of_subset hsub
  rw [List.length_map, List.length_erase_of_mem (List.mem_finRange _),
    List.length_finRange] at hle
  have := NeZero.ne p
  omega

/-- The homogenised cubic N³ − 3ND² + bD³ is non-zero when D ≠ 0 and the
    cubic has no root: otherwise N · D⁻¹ would be a root. -/
theorem cubic_hom_ne_zero (hdom : ∀ u v : Fp p, u * v = 0 → u = 0 ∨ v = 0)
    {b : Fp p} (hnr : ∀ x : Fp p, x * x * x - 3 * x + b ≠ 0) (N D : Fp p) (hD : D ≠ 0) :
    N ^ 3 - 3 * N * D ^ 2 + b * D ^ 3 ≠ 0 := by
  intro h
  obtain ⟨c, hc⟩ := Fp.exists_mul_eq_one hdom D hD
  apply hnr (N * c)
  grind

/-- P + (−P) gives a non-zero Y₃: Y₃ · Y₃ is the homogenised cubic at the
    x-coordinate of 2P, with denominator (2y₁)², and y₁ ≠ 0 since the cubic
    has no root at x₁. -/
theorem neg_case_y_ne_zero (hdom : ∀ u v : Fp p, u * v = 0 → u = 0 ∨ v = 0)
    {b : Fp p} (hnr : ∀ x : Fp p, x * x * x - 3 * x + b ≠ 0) (h2 : (2 : Fp p) ≠ 0)
    (x₁ y₁ : Fp p) (h₁ : y₁ * y₁ = x₁ * x₁ * x₁ - 3 * x₁ + b) :
    (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₁ (-y₁) 1)).y ≠ 0 := by
  have hy : y₁ ≠ 0 := fun h => hnr x₁ (by rw [← h₁, h]; grind)
  have h2y : 2 * y₁ ≠ 0 := fun h => by rcases hdom _ _ h with h | h <;> contradiction
  have hD : (2 * y₁) * (2 * y₁) ≠ 0 := fun h => by
    rcases hdom _ _ h with h | h <;> exact h2y h
  have hF := cubic_hom_ne_zero hdom hnr ((3 * x₁ ^ 2 - 3) ^ 2 - 8 * x₁ * y₁ ^ 2) _ hD
  intro h0
  apply hF
  rw [← neg_y_sq b x₁ y₁ h₁, h0, Fin.zero_mul]

/-- For x₁ ≠ x₂ the output's Z₃ is non-zero: Z₃ · Z₃ is the homogenised cubic
    at the x-coordinate of P − Q, with denominator (x₁ − x₂)². -/
theorem chord_z_ne_zero (hdom : ∀ u v : Fp p, u * v = 0 → u = 0 ∨ v = 0)
    {b : Fp p} (hnr : ∀ x : Fp p, x * x * x - 3 * x + b ≠ 0) (x₁ y₁ x₂ y₂ : Fp p)
    (h₁ : y₁ * y₁ = x₁ * x₁ * x₁ - 3 * x₁ + b) (h₂ : y₂ * y₂ = x₂ * x₂ * x₂ - 3 * x₂ + b)
    (hx : x₁ ≠ x₂) :
    (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₂ y₂ 1)).z ≠ 0 := by
  have hd : x₁ - x₂ ≠ 0 := fun h => hx (by grind)
  have hD : (x₁ - x₂) * (x₁ - x₂) ≠ 0 := fun h => by
    rcases hdom _ _ h with h | h <;> exact hd h
  have hF := cubic_hom_ne_zero hdom hnr
    ((y₁ + y₂) ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2) _ hD
  intro h0
  apply hF
  rw [← chord_z_sq b x₁ y₁ x₂ y₂ h₁ h₂, h0, Fin.zero_mul]

/-- The output of Algorithm 4 on two affine curve points is never the
    all-zero triple, when there are no zero divisors, 2 ≠ 0 and the cubic
    has no root. -/
theorem affine_triple_ne_zero (hdom : ∀ u v : Fp p, u * v = 0 → u = 0 ∨ v = 0)
    {b : Fp p} (hnr : ∀ x : Fp p, x * x * x - 3 * x + b ≠ 0) (h2 : (2 : Fp p) ≠ 0)
    (x₁ y₁ x₂ y₂ : Fp p)
    (h₁ : y₁ * y₁ = x₁ * x₁ * x₁ - 3 * x₁ + b) (h₂ : y₂ * y₂ = x₂ * x₂ * x₂ - 3 * x₂ + b) :
    ((rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₂ y₂ 1)).x,
      (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₂ y₂ 1)).y,
      (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₂ y₂ 1)).z) ≠ (0, 0, 0) := by
  intro h
  simp only [Prod.mk.injEq] at h
  obtain ⟨-, hY, hZ⟩ := h
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ 0 := fun h => hnr x₁ (by rw [← h₁, h]; grind)
    rcases hdom (y₂ - y₁) (y₂ + y₁) (by grind) with h | h
    · have e : y₂ = y₁ := by grind
      subst e
      rw [tangent_z b x₁ y₂ h₁] at hZ
      have h8 : (8 : Fp p) * y₂ ^ 3 = (2 * 2) * (2 * (y₂ * (y₂ * y₂))) := by grind
      rw [h8] at hZ
      rcases hdom _ _ hZ with h | h
      · rcases hdom _ _ h with h | h <;> contradiction
      · rcases hdom _ _ h with h | h
        · contradiction
        · rcases hdom _ _ h with h | h
          · contradiction
          · rcases hdom _ _ h with h | h <;> contradiction
    · have e : y₂ = -y₁ := by grind
      subst e
      exact neg_case_y_ne_zero hdom hnr h2 x₁ y₁ h₁ hY
  · exact chord_z_ne_zero hdom hnr x₁ y₁ x₂ y₂ h₁ h₂ hx hZ

end NonVanishing

/-! ## Representatives and scaling -/

/-- Two points with the same three coordinates are equal. -/
theorem Proj.coords_eq {p : Nat} {P Q : Proj p} (hx : P.x = Q.x) (hy : P.y = Q.y)
    (hz : P.z = Q.z) : P = Q := by
  cases P; cases Q
  simp only at hx hy hz
  subst hx hy hz
  rfl

section Scaling
variable {p : Nat} [NeZero p]

/-- Algorithm 4 is homogeneous of degree 2 in each input. -/
theorem rcbAdd_smul (b : Fp p) (P Q : Proj p) (k m : Fp p) :
    rcbAdd b (P.smul k) (Q.smul m) = (rcbAdd b P Q).smul (k ^ 2 * m ^ 2) := by
  obtain ⟨hx, hy, hz⟩ := rcbAdd_closed b (P.smul k) (Q.smul m)
  obtain ⟨hx', hy', hz'⟩ := rcbAdd_closed b P Q
  apply Proj.coords_eq
  · rw [hx]; show _ = k ^ 2 * m ^ 2 * (rcbAdd b P Q).x
    rw [hx']; simp only [Proj.smul]; grind
  · rw [hy]; show _ = k ^ 2 * m ^ 2 * (rcbAdd b P Q).y
    rw [hy']; simp only [Proj.smul]; grind
  · rw [hz]; show _ = k ^ 2 * m ^ 2 * (rcbAdd b P Q).z
    rw [hz']; simp only [Proj.smul]; grind

/-- Algorithm 6 is homogeneous of degree 4. -/
theorem rcbDouble_smul (b : Fp p) (P : Proj p) (k : Fp p) :
    rcbDouble b (P.smul k) = (rcbDouble b P).smul (k ^ 4) := by
  obtain ⟨hx, hy, hz⟩ := rcbDouble_closed b (P.smul k)
  obtain ⟨hx', hy', hz'⟩ := rcbDouble_closed b P
  apply Proj.coords_eq
  · rw [hx]; show _ = k ^ 4 * (rcbDouble b P).x
    rw [hx']; simp only [Proj.smul]; grind
  · rw [hy]; show _ = k ^ 4 * (rcbDouble b P).y
    rw [hy']; simp only [Proj.smul]; grind
  · rw [hz]; show _ = k ^ 4 * (rcbDouble b P).z
    rw [hz']; simp only [Proj.smul]; grind

/-- Algorithm 5 is homogeneous of degree 2 in its projective input. -/
theorem rcbAddMixed_smul (b : Fp p) (P : Proj p) (x y k : Fp p) :
    rcbAddMixed b (P.smul k) x y = (rcbAddMixed b P x y).smul (k ^ 2) := by
  obtain ⟨hx, hy, hz⟩ := rcbAddMixed_closed b (P.smul k) x y
  obtain ⟨hx', hy', hz'⟩ := rcbAddMixed_closed b P x y
  apply Proj.coords_eq
  · rw [hx]; show _ = k ^ 2 * (rcbAddMixed b P x y).x
    rw [hx']; simp only [Proj.smul]; grind
  · rw [hy]; show _ = k ^ 2 * (rcbAddMixed b P x y).y
    rw [hy']; simp only [Proj.smul]; grind
  · rw [hz]; show _ = k ^ 2 * (rcbAddMixed b P x y).z
    rw [hz']; simp only [Proj.smul]; grind

/-- With the identity (0 : Y₁ : 0) on the left, the output is Q scaled by
    Y₁²Y₂. -/
theorem rcbAdd_inf_left (b : Fp p) {P Q : Proj p} (hx : P.x = 0) (hz : P.z = 0) :
    rcbAdd b P Q = Q.smul (P.y ^ 2 * Q.y) := by
  obtain ⟨hX, hY, hZ⟩ := rcbAdd_closed b P Q
  rw [hx, hz] at hX hY hZ
  apply Proj.coords_eq
  · rw [hX]; show _ = P.y ^ 2 * Q.y * Q.x; grind
  · rw [hY]; show _ = P.y ^ 2 * Q.y * Q.y; grind
  · rw [hZ]; show _ = P.y ^ 2 * Q.y * Q.z; grind

/-- With the identity (0 : Y₂ : 0) on the right, the output is P scaled by
    Y₁Y₂². -/
theorem rcbAdd_inf_right (b : Fp p) {P Q : Proj p} (hx : Q.x = 0) (hz : Q.z = 0) :
    rcbAdd b P Q = P.smul (P.y * Q.y ^ 2) := by
  obtain ⟨hX, hY, hZ⟩ := rcbAdd_closed b P Q
  rw [hx, hz] at hX hY hZ
  apply Proj.coords_eq
  · rw [hX]; show _ = P.y * Q.y ^ 2 * P.x; grind
  · rw [hY]; show _ = P.y * Q.y ^ 2 * P.y; grind
  · rw [hZ]; show _ = P.y * Q.y ^ 2 * P.z; grind

/-- On the curve, doubling is addition of the point to itself. The X and Y
    polynomials agree outright; the Z polynomials agree modulo the curve
    equation (2Y(Y²Z + 3(X³ − 3XZ² + bZ³)) = 8Y³Z). -/
theorem rcbDouble_eq_rcbAdd {b : Fp p} {P : Proj p}
    (h : P.y * P.y * P.z = P.x ^ 3 - 3 * P.x * P.z ^ 2 + b * P.z ^ 3) :
    rcbDouble b P = rcbAdd b P P := by
  obtain ⟨hx, hy, hz⟩ := rcbDouble_closed b P
  obtain ⟨hx', hy', hz'⟩ := rcbAdd_closed b P P
  apply Proj.coords_eq
  · rw [hx, hx']; grind
  · rw [hy, hy']; grind
  · rw [hz, hz']; grind

/-- Mixed addition is addition with the second point at Z = 1. -/
theorem rcbAddMixed_eq_rcbAdd (b : Fp p) (P : Proj p) (x y : Fp p) :
    rcbAddMixed b P x y = rcbAdd b P (Proj.mk x y 1) := by
  obtain ⟨hx, hy, hz⟩ := rcbAddMixed_closed b P x y
  obtain ⟨hx', hy', hz'⟩ := rcbAdd_closed b P (Proj.mk x y 1)
  simp only at hx hy hz hx' hy' hz'
  apply Proj.coords_eq
  · rw [hx, hx']; grind
  · rw [hy, hy']; grind
  · rw [hz, hz']; grind

end Scaling

/-! ## Ring steps for the affine cases

  Standalone, so that `grind` sees no disjunction. -/

section RingSteps
variable {p : Nat} [NeZero p]

/-- The projective curve equation scales by k³. -/
theorem curve_eq_smul {b k x y z : Fp p} (h : y * y * z = x ^ 3 - 3 * x * z ^ 2 + b * z ^ 3) :
    (k * y) * (k * y) * (k * z) = (k * x) ^ 3 - 3 * (k * x) * (k * z) ^ 2 + b * (k * z) ^ 3 := by
  grind

/-- The affine curve equation is the projective one at Z = 1. -/
theorem curve_eq_one {b x y : Fp p} (h : y * y = x * x * x - 3 * x + b) :
    y * y * 1 = x ^ 3 - 3 * x * 1 ^ 2 + b * 1 ^ 3 := by
  grind

/-- The point at infinity (0 : W : 0) satisfies the projective curve equation. -/
theorem curve_eq_inf (b w : Fp p) : w * w * 0 = (0 : Fp p) ^ 3 - 3 * 0 * 0 ^ 2 + b * 0 ^ 3 := by
  grind

/-- Multiplying by the inverse of 1 changes nothing. -/
theorem mul_inv_of_one {x w : Fp p} (h : 1 * w = 1) : x * w = x := by
  grind

/-- z · (x · z⁻¹) = x. -/
theorem mul_mul_inv_cancel {x z w : Fp p} (h : z * w = 1) : x = z * (x * w) := by
  grind

/-- On two affine points with x₁ = x₂, (y₂ − y₁)(y₂ + y₁) = 0. -/
theorem same_x_y_sq {b x y₁ y₂ : Fp p}
    (h₁ : y₁ * y₁ = x * x * x - 3 * x + b) (h₂ : y₂ * y₂ = x * x * x - 3 * x + b) :
    (y₂ - y₁) * (y₂ + y₁) = 0 := by
  grind

/-- An X-coordinate known up to a cleared denominator d: if X · d² =
    (s² − t·d²) · Z and d·e = 1, then X = ((s·e)² − u − v) · Z for t = u + v. -/
theorem coord_x_of_cleared {X Z d e s t u v : Fp p}
    (hX : X * d ^ 2 = (s ^ 2 - t * d ^ 2) * Z) (ht : t = u + v) (he : d * e = 1) :
    X = ((s * e) ^ 2 - u - v) * Z := by
  grind

/-- The Y-coordinate likewise, with denominator d³. -/
theorem coord_y_of_cleared {Y Z d e s t u v x₁ y₁ : Fp p}
    (hY : Y * d ^ 3 = (s * (x₁ * d ^ 2 - (s ^ 2 - t * d ^ 2)) - y₁ * d ^ 3) * Z)
    (ht : t = u + v) (he : d * e = 1) :
    Y = ((s * e) * (x₁ - ((s * e) ^ 2 - u - v)) - y₁) * Z := by
  grind

/-- The chord sum of two affine curve points is on the curve, the slope's
    denominator x₂ − x₁ inverted by e. -/
theorem chord_onCurve {b x₁ y₁ x₂ y₂ e : Fp p}
    (h₁ : y₁ * y₁ = x₁ * x₁ * x₁ - 3 * x₁ + b) (h₂ : y₂ * y₂ = x₂ * x₂ * x₂ - 3 * x₂ + b)
    (he : (x₂ - x₁) * e = 1) :
    OnCurve b (((y₂ - y₁) * e) ^ 2 - x₁ - x₂)
      (((y₂ - y₁) * e) * (x₁ - (((y₂ - y₁) * e) ^ 2 - x₁ - x₂)) - y₁) := by
  unfold OnCurve
  grind

/-- The tangent double of an affine curve point is on the curve, the slope's
    denominator 2y₁ inverted by e. -/
theorem tangent_onCurve {b x₁ y₁ e : Fp p}
    (h₁ : y₁ * y₁ = x₁ * x₁ * x₁ - 3 * x₁ + b) (he : (2 * y₁) * e = 1) :
    OnCurve b (((3 * x₁ ^ 2 - 3) * e) ^ 2 - x₁ - x₁)
      (((3 * x₁ ^ 2 - 3) * e) * (x₁ - (((3 * x₁ ^ 2 - 3) * e) ^ 2 - x₁ - x₁)) - y₁) := by
  unfold OnCurve
  grind

/-- 8y³ = (2y)·((2y)·(2y)). -/
theorem eight_cube (y : Fp p) : 8 * y ^ 3 = (2 * y) * ((2 * y) * (2 * y)) := by
  grind

end RingSteps

/-! ## Points on the curve -/

section Points
variable {p : Nat} [NeZero p] {b : Fp p}

/-- Scaling by a non-zero k keeps a point on the curve. -/
theorem ProjOnCurve.smul (hp : IsPrime p) {k : Fp p} {P : Proj p} (hk : k ≠ 0)
    (hP : ProjOnCurve b P) : ProjOnCurve b (P.smul k) := by
  refine ⟨curve_eq_smul hP.1, fun h => hP.2 ?_⟩
  simp only [Proj.smul, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [(Fp.mul_eq_zero hp h1).resolve_left hk, (Fp.mul_eq_zero hp h2).resolve_left hk,
    (Fp.mul_eq_zero hp h3).resolve_left hk]

/-- An affine curve point is a projective one at Z = 1. -/
theorem ProjOnCurve.of_onCurve (hp : IsPrime p) {x y : Fp p} (h : OnCurve b x y) :
    ProjOnCurve b (Proj.mk x y 1) :=
  ⟨curve_eq_one h, fun h' => Fp.one_ne_zero hp (by
    simp only [Prod.mk.injEq] at h'
    exact h'.2.2)⟩

/-- (x : y : 1) maps to (x, y). -/
theorem toAff_mk_one (hp : IsPrime p) (x y : Fp p) : toAff (Proj.mk x y 1) = some (x, y) := by
  have h1 := Fp.one_ne_zero hp
  have hi : 1 * Fp.inv (1 : Fp p) = 1 := Fp.mul_inv hp h1
  simp only [toAff, h1, ↓reduceIte]
  rw [mul_inv_of_one hi, mul_inv_of_one hi]

/-- A point with Z ≠ 0 is (X/Z : Y/Z : 1) scaled by Z. -/
theorem Proj.eq_smul_affine (hp : IsPrime p) {P : Proj p} (hz : P.z ≠ 0) :
    P = (Proj.mk (P.x * Fp.inv P.z) (P.y * Fp.inv P.z) 1).smul P.z := by
  have hw := Fp.mul_inv hp hz
  apply Proj.coords_eq
  · exact mul_mul_inv_cancel hw
  · exact mul_mul_inv_cancel hw
  · show P.z = P.z * 1
    grind

/-- When the cubic has no root, no point of the curve has Y = 0: at Z = 0 the
    point is (0 : Y : 0) with Y ≠ 0, and otherwise X/Z would be a root. -/
theorem ProjOnCurve.y_ne_zero (hp : IsPrime p) (hnr : NoRoot p b) {P : Proj p}
    (hP : ProjOnCurve b P) : P.y ≠ 0 := by
  by_cases hz : P.z = 0
  · exact (hP.z_eq_zero hp hz).2
  · intro hy
    obtain ⟨-, hc⟩ := hP.toAff_onCurve hp hz
    unfold OnCurve at hc
    apply hnr (P.x * Fp.inv P.z)
    rw [← hc, hy]
    grind

end Points

/-! ## The generic theorems -/

section Generic
variable {p : Nat} [NeZero p] {b : Fp p}

/-- Algorithm 4 on two affine curve points: on the curve, and the
    chord-and-tangent sum. Cases: x₁ ≠ x₂ (chord), x₁ = x₂ with y₁ = −y₂ (the
    identity), x₁ = x₂ otherwise, which forces y₂ = y₁ ≠ 0 (tangent). -/
theorem rcbAdd_affine (hp : IsPrime p) (h3 : 3 < p) (hnr : NoRoot p b) {x₁ y₁ x₂ y₂ : Fp p}
    (h₁ : OnCurve b x₁ y₁) (h₂ : OnCurve b x₂ y₂) :
    ProjOnCurve b (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₂ y₂ 1)) ∧
      toAff (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₂ y₂ 1)) =
        affAdd b (some (x₁, y₁)) (some (x₂, y₂)) := by
  have hdom : ∀ u v : Fp p, u * v = 0 → u = 0 ∨ v = 0 := fun _ _ => Fp.mul_eq_zero hp
  have h2 := Fp.two_ne_zero hp h3
  unfold OnCurve at h₁ h₂
  by_cases hx : x₁ = x₂
  · subst hx
    by_cases hy : y₁ = -y₂
    · -- P + (−P): the output is (0 : W : 0) with W ≠ 0.
      have e : y₂ = -y₁ := by rw [hy]; grind
      have ha : affAdd b (some (x₁, y₁)) (some (x₁, y₂)) = none := by
        simp only [affAdd, ↓reduceIte, hy]
      rw [ha, e]
      obtain ⟨hz, hX, -⟩ := neg_case b x₁ y₁ h₁
      have hW := neg_case_y_ne_zero hdom hnr h2 x₁ y₁ h₁
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hz, hX]; exact curve_eq_inf b _
      · intro h
        simp only [Prod.mk.injEq] at h
        exact hW h.2.1
      · simp only [toAff, hz, ↓reduceIte]
    · -- Tangent: y₂ = y₁, and y₁ ≠ 0 since y₁ ≠ −y₁.
      have e : y₁ = y₂ := by
        rcases hdom _ _ (same_x_y_sq h₁ h₂) with h | h
        · grind
        · exact absurd (by grind) hy
      subst e
      have hy0 : y₁ ≠ 0 := fun h => hy (by rw [h]; grind)
      have hd : 2 * y₁ ≠ 0 := fun h => (hdom _ _ h).elim h2 hy0
      have he := Fp.mul_inv hp hd
      have hZ : (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₁ y₁ 1)).z ≠ 0 := by
        rw [tangent_z b x₁ y₁ h₁, eight_cube]
        intro h
        rcases hdom _ _ h with h | h
        · exact hd h
        · exact (hdom _ _ h).elim hd hd
      have hX := coord_x_of_cleared (tangent_x b x₁ y₁ h₁) (show 2 * x₁ = x₁ + x₁ by grind) he
      have hY := coord_y_of_cleared (tangent_y b x₁ y₁ h₁) (show 2 * x₁ = x₁ + x₁ by grind) he
      have hc := tangent_onCurve h₁ he
      have ha : affAdd b (some (x₁, y₁)) (some (x₁, y₁)) =
          some (((3 * x₁ ^ 2 - 3) * Fp.inv (2 * y₁)) ^ 2 - x₁ - x₁,
            ((3 * x₁ ^ 2 - 3) * Fp.inv (2 * y₁)) *
              (x₁ - (((3 * x₁ ^ 2 - 3) * Fp.inv (2 * y₁)) ^ 2 - x₁ - x₁)) - y₁) := by
        simp only [affAdd, ↓reduceIte, hy]
      have hR : rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₁ y₁ 1) =
          (Proj.mk (((3 * x₁ ^ 2 - 3) * Fp.inv (2 * y₁)) ^ 2 - x₁ - x₁)
            (((3 * x₁ ^ 2 - 3) * Fp.inv (2 * y₁)) *
              (x₁ - (((3 * x₁ ^ 2 - 3) * Fp.inv (2 * y₁)) ^ 2 - x₁ - x₁)) - y₁) 1).smul
            (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₁ y₁ 1)).z := by
        apply Proj.coords_eq
        · rw [hX]; show _ = _ * _; grind
        · rw [hY]; show _ = _ * _; grind
        · show _ = _ * 1; grind
      rw [ha, hR]
      exact ⟨(ProjOnCurve.of_onCurve hp hc).smul hp hZ, by rw [toAff_smul hp hZ, toAff_mk_one hp]⟩
  · -- Chord.
    have hd : x₂ - x₁ ≠ 0 := fun h => hx (by grind)
    have he := Fp.mul_inv hp hd
    have hZ := chord_z_ne_zero hdom hnr x₁ y₁ x₂ y₂ h₁ h₂ hx
    have hX := coord_x_of_cleared (chord_x b x₁ y₁ x₂ y₂ h₁ h₂) rfl he
    have hY := coord_y_of_cleared (chord_y b x₁ y₁ x₂ y₂ h₁ h₂) rfl he
    have hc := chord_onCurve h₁ h₂ he
    have ha : affAdd b (some (x₁, y₁)) (some (x₂, y₂)) =
        some (((y₂ - y₁) * Fp.inv (x₂ - x₁)) ^ 2 - x₁ - x₂,
          ((y₂ - y₁) * Fp.inv (x₂ - x₁)) *
            (x₁ - (((y₂ - y₁) * Fp.inv (x₂ - x₁)) ^ 2 - x₁ - x₂)) - y₁) := by
      simp only [affAdd, ↓reduceIte, hx]
    have hR : rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₂ y₂ 1) =
        (Proj.mk (((y₂ - y₁) * Fp.inv (x₂ - x₁)) ^ 2 - x₁ - x₂)
          (((y₂ - y₁) * Fp.inv (x₂ - x₁)) *
            (x₁ - (((y₂ - y₁) * Fp.inv (x₂ - x₁)) ^ 2 - x₁ - x₂)) - y₁) 1).smul
          (rcbAdd b (Proj.mk x₁ y₁ 1) (Proj.mk x₂ y₂ 1)).z := by
      apply Proj.coords_eq
      · rw [hX]; show _ = _ * _; grind
      · rw [hY]; show _ = _ * _; grind
      · show _ = _ * 1; grind
    rw [ha, hR]
    exact ⟨(ProjOnCurve.of_onCurve hp hc).smul hp hZ, by rw [toAff_smul hp hZ, toAff_mk_one hp]⟩

/-- Algorithm 4 on two projective curve points, both claims at once. -/
theorem rcbAdd_spec (hp : IsPrime p) (h3 : 3 < p) (hnr : NoRoot p b) {P Q : Proj p}
    (hP : ProjOnCurve b P) (hQ : ProjOnCurve b Q) :
    ProjOnCurve b (rcbAdd b P Q) ∧ toAff (rcbAdd b P Q) = affAdd b (toAff P) (toAff Q) := by
  by_cases hPz : P.z = 0
  · -- The identity on the left.
    obtain ⟨hPx, hPy⟩ := hP.z_eq_zero hp hPz
    have hk : P.y ^ 2 * Q.y ≠ 0 := fun h =>
      (Fp.mul_eq_zero hp h).elim
        (fun h => (Fp.mul_eq_zero hp (by rw [← h]; grind : P.y * P.y = 0)).elim hPy hPy)
        (hQ.y_ne_zero hp hnr)
    have hA : toAff P = none := by simp only [toAff, hPz, ↓reduceIte]
    rw [rcbAdd_inf_left b hPx hPz, hA]
    exact ⟨hQ.smul hp hk, by rw [toAff_smul hp hk]; rfl⟩
  · by_cases hQz : Q.z = 0
    · -- The identity on the right.
      obtain ⟨hQx, hQy⟩ := hQ.z_eq_zero hp hQz
      have hk : P.y * Q.y ^ 2 ≠ 0 := fun h =>
        (Fp.mul_eq_zero hp h).elim (hP.y_ne_zero hp hnr)
          (fun h => (Fp.mul_eq_zero hp (by rw [← h]; grind : Q.y * Q.y = 0)).elim hQy hQy)
      have hA : toAff Q = none := by simp only [toAff, hQz, ↓reduceIte]
      rw [rcbAdd_inf_right b hQx hQz, hA, toAff_smul hp hk]
      refine ⟨hP.smul hp hk, ?_⟩
      cases toAff P <;> rfl
    · -- Both affine: scale down to Z = 1.
      obtain ⟨hA1, hc1⟩ := hP.toAff_onCurve hp hPz
      obtain ⟨hA2, hc2⟩ := hQ.toAff_onCurve hp hQz
      have hk : P.z ^ 2 * Q.z ^ 2 ≠ 0 := by
        intro h
        rcases Fp.mul_eq_zero hp h with h | h
        · exact (Fp.mul_eq_zero hp (by rw [← h]; grind : P.z * P.z = 0)).elim hPz hPz
        · exact (Fp.mul_eq_zero hp (by rw [← h]; grind : Q.z * Q.z = 0)).elim hQz hQz
      have hR : rcbAdd b P Q =
          (rcbAdd b (Proj.mk (P.x * Fp.inv P.z) (P.y * Fp.inv P.z) 1)
            (Proj.mk (Q.x * Fp.inv Q.z) (Q.y * Fp.inv Q.z) 1)).smul (P.z ^ 2 * Q.z ^ 2) := by
        rw [← rcbAdd_smul]
        exact congr (congrArg (rcbAdd b) (Proj.eq_smul_affine hp hPz)) (Proj.eq_smul_affine hp hQz)
      obtain ⟨hon, haff⟩ := rcbAdd_affine hp h3 hnr hc1 hc2
      rw [hR, hA1, hA2, toAff_smul hp hk, haff]
      exact ⟨hon.smul hp hk, rfl⟩

/-- Algorithm 4 maps two points of the curve to a point of the curve. -/
theorem rcbAdd_onCurve (hp : IsPrime p) (h3 : 3 < p) (hnr : NoRoot p b) {P Q : Proj p}
    (hP : ProjOnCurve b P) (hQ : ProjOnCurve b Q) : ProjOnCurve b (rcbAdd b P Q) :=
  (rcbAdd_spec hp h3 hnr hP hQ).1

/-- Algorithm 4 represents the chord-and-tangent sum. -/
theorem rcbAdd_aff (hp : IsPrime p) (h3 : 3 < p) (hnr : NoRoot p b) {P Q : Proj p}
    (hP : ProjOnCurve b P) (hQ : ProjOnCurve b Q) :
    toAff (rcbAdd b P Q) = affAdd b (toAff P) (toAff Q) :=
  (rcbAdd_spec hp h3 hnr hP hQ).2

/-- Algorithm 6 maps a point of the curve to a point of the curve. -/
theorem rcbDouble_onCurve (hp : IsPrime p) (h3 : 3 < p) (hnr : NoRoot p b) {P : Proj p}
    (hP : ProjOnCurve b P) : ProjOnCurve b (rcbDouble b P) := by
  rw [rcbDouble_eq_rcbAdd hP.1]
  exact rcbAdd_onCurve hp h3 hnr hP hP

/-- Algorithm 6 represents the tangent double. -/
theorem rcbDouble_aff (hp : IsPrime p) (h3 : 3 < p) (hnr : NoRoot p b) {P : Proj p}
    (hP : ProjOnCurve b P) : toAff (rcbDouble b P) = affAdd b (toAff P) (toAff P) := by
  rw [rcbDouble_eq_rcbAdd hP.1]
  exact rcbAdd_aff hp h3 hnr hP hP

/-- Algorithm 5 maps a point of the curve and an affine point of the curve to
    a point of the curve. -/
theorem rcbAddMixed_onCurve (hp : IsPrime p) (h3 : 3 < p) (hnr : NoRoot p b) {P : Proj p}
    {x y : Fp p} (hP : ProjOnCurve b P) (hxy : OnCurve b x y) :
    ProjOnCurve b (rcbAddMixed b P x y) := by
  rw [rcbAddMixed_eq_rcbAdd]
  exact rcbAdd_onCurve hp h3 hnr hP (ProjOnCurve.of_onCurve hp hxy)

/-- Algorithm 5 represents the chord-and-tangent sum with the affine point. -/
theorem rcbAddMixed_aff (hp : IsPrime p) (h3 : 3 < p) (hnr : NoRoot p b) {P : Proj p}
    {x y : Fp p} (hP : ProjOnCurve b P) (hxy : OnCurve b x y) :
    toAff (rcbAddMixed b P x y) = affAdd b (toAff P) (some (x, y)) := by
  rw [rcbAddMixed_eq_rcbAdd, rcbAdd_aff hp h3 hnr hP (ProjOnCurve.of_onCurve hp hxy),
    toAff_mk_one hp]

end Generic

end Go.Spec
