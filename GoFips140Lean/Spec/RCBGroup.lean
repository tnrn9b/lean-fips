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
    points, x₁ = x₂ included (both sides are then multiples of Z₃ that the
    identity makes agree), so they need no hypothesis beyond the curve.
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

  Guards: every identity and every non-vanishing claim on all pairs of the
  sixteen affine points of y² = x³ − 3x + 1 over 𝔽₁₁ (whose cubic has no
  root), and the failure of non-vanishing for curves whose cubic has one.
-/
import GoFips140Lean.Spec.RCB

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

end Go.Spec
