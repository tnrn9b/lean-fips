/-
  Spec/RCB.lean — the complete formulas of Renes, Costello and Batina for
  a = -3.

  Source: J. Renes, C. Costello, L. Batina, "Complete addition formulas for
  prime order elliptic curves", eprint 2015/1060, §A.2: Algorithm 4
  (addition), Algorithm 5 (mixed addition, the second point affine) and
  Algorithm 6 (doubling), for curves y² = x³ + ax + b with a = -3. These are
  the algorithms Go's nistec cites in the comments of `Add`, `AddAffine` and
  `Double`.

  Each algorithm is written once, line for line from the paper with its step
  numbers, as a straight-line program over any type with a multiplication,
  an addition and a subtraction given as arguments (`rcbAddWith`,
  `rcbAddMixedWith`, `rcbDoubleWith`; doubling also takes the squaring its
  first three steps use). The specification proper instantiates them at
  `Fp p` (`rcbAdd`, `rcbAddMixed`, `rcbDouble`).

  The closed forms. Each coordinate of each algorithm over `Fp p` equals the
  paper's polynomial for it (§3, the formulas the algorithms evaluate): for
  mixed addition that is the addition polynomial with Z2 = 1, and for
  doubling the doubling polynomials, whose Z3 is 8Y³Z,
  proved by `grind`'s ring solver (`rcbAdd_closed` and the others). A slip in
  transcribing a step would have to be matched by the same slip in the
  polynomial to go unnoticed.

  Maps. If a function `f` takes each operation of one instance to the
  operation of another, it takes the algorithm's result to the algorithm on
  the images (`rcbAddWith_hom` and the others). The versions with an
  invariant (`rcbAddWith_map`) are what the point theorems use, with `f` the
  decoding out of the Montgomery domain and the invariant "below p", which
  the field operations need of their operands.
-/
import GoFips140Lean.Spec.Fp

namespace Go.Spec

/-! ## The algorithms -/

/-- Algorithm 4 of eprint 2015/1060 (§A.2): complete addition for a = -3,
    of (X1 : Y1 : Z1) and (X2 : Y2 : Z2), with `b` the curve's constant.
    Returns (X3, Y3, Z3). -/
def rcbAddWith {α : Type} (mul add sub : α → α → α) (b X1 Y1 Z1 X2 Y2 Z2 : α) : α × α × α :=
  let t0 := mul X1 X2   -- 1. t0 ← X1 · X2
  let t1 := mul Y1 Y2   -- 2. t1 ← Y1 · Y2
  let t2 := mul Z1 Z2   -- 3. t2 ← Z1 · Z2
  let t3 := add X1 Y1   -- 4. t3 ← X1 + Y1
  let t4 := add X2 Y2   -- 5. t4 ← X2 + Y2
  let t3 := mul t3 t4   -- 6. t3 ← t3 · t4
  let t4 := add t0 t1   -- 7. t4 ← t0 + t1
  let t3 := sub t3 t4   -- 8. t3 ← t3 − t4
  let t4 := add Y1 Z1   -- 9. t4 ← Y1 + Z1
  let X3 := add Y2 Z2   -- 10. X3 ← Y2 + Z2
  let t4 := mul t4 X3   -- 11. t4 ← t4 · X3
  let X3 := add t1 t2   -- 12. X3 ← t1 + t2
  let t4 := sub t4 X3   -- 13. t4 ← t4 − X3
  let X3 := add X1 Z1   -- 14. X3 ← X1 + Z1
  let Y3 := add X2 Z2   -- 15. Y3 ← X2 + Z2
  let X3 := mul X3 Y3   -- 16. X3 ← X3 · Y3
  let Y3 := add t0 t2   -- 17. Y3 ← t0 + t2
  let Y3 := sub X3 Y3   -- 18. Y3 ← X3 − Y3
  let Z3 := mul b t2    -- 19. Z3 ← b · t2
  let X3 := sub Y3 Z3   -- 20. X3 ← Y3 − Z3
  let Z3 := add X3 X3   -- 21. Z3 ← X3 + X3
  let X3 := add X3 Z3   -- 22. X3 ← X3 + Z3
  let Z3 := sub t1 X3   -- 23. Z3 ← t1 − X3
  let X3 := add t1 X3   -- 24. X3 ← t1 + X3
  let Y3 := mul b Y3    -- 25. Y3 ← b · Y3
  let t1 := add t2 t2   -- 26. t1 ← t2 + t2
  let t2 := add t1 t2   -- 27. t2 ← t1 + t2
  let Y3 := sub Y3 t2   -- 28. Y3 ← Y3 − t2
  let Y3 := sub Y3 t0   -- 29. Y3 ← Y3 − t0
  let t1 := add Y3 Y3   -- 30. t1 ← Y3 + Y3
  let Y3 := add t1 Y3   -- 31. Y3 ← t1 + Y3
  let t1 := add t0 t0   -- 32. t1 ← t0 + t0
  let t0 := add t1 t0   -- 33. t0 ← t1 + t0
  let t0 := sub t0 t2   -- 34. t0 ← t0 − t2
  let t1 := mul t4 Y3   -- 35. t1 ← t4 · Y3
  let t2 := mul t0 Y3   -- 36. t2 ← t0 · Y3
  let Y3 := mul X3 Z3   -- 37. Y3 ← X3 · Z3
  let Y3 := add Y3 t2   -- 38. Y3 ← Y3 + t2
  let X3 := mul t3 X3   -- 39. X3 ← t3 · X3
  let X3 := sub X3 t1   -- 40. X3 ← X3 − t1
  let Z3 := mul t4 Z3   -- 41. Z3 ← t4 · Z3
  let t1 := mul t3 t0   -- 42. t1 ← t3 · t0
  let Z3 := add Z3 t1   -- 43. Z3 ← Z3 + t1
  (X3, Y3, Z3)

/-- Algorithm 5 of eprint 2015/1060 (§A.2): complete mixed addition for
    a = -3, of (X1 : Y1 : Z1) and the affine (X2, Y2), that is (X2 : Y2 : 1).
    Returns (X3, Y3, Z3). -/
def rcbAddMixedWith {α : Type} (mul add sub : α → α → α) (b X1 Y1 Z1 X2 Y2 : α) : α × α × α :=
  let t0 := mul X1 X2   -- 1. t0 ← X1 · X2
  let t1 := mul Y1 Y2   -- 2. t1 ← Y1 · Y2
  let t3 := add X2 Y2   -- 3. t3 ← X2 + Y2
  let t4 := add X1 Y1   -- 4. t4 ← X1 + Y1
  let t3 := mul t3 t4   -- 5. t3 ← t3 · t4
  let t4 := add t0 t1   -- 6. t4 ← t0 + t1
  let t3 := sub t3 t4   -- 7. t3 ← t3 − t4
  let t4 := mul Y2 Z1   -- 8. t4 ← Y2 · Z1
  let t4 := add t4 Y1   -- 9. t4 ← t4 + Y1
  let Y3 := mul X2 Z1   -- 10. Y3 ← X2 · Z1
  let Y3 := add Y3 X1   -- 11. Y3 ← Y3 + X1
  let Z3 := mul b Z1    -- 12. Z3 ← b · Z1
  let X3 := sub Y3 Z3   -- 13. X3 ← Y3 − Z3
  let Z3 := add X3 X3   -- 14. Z3 ← X3 + X3
  let X3 := add X3 Z3   -- 15. X3 ← X3 + Z3
  let Z3 := sub t1 X3   -- 16. Z3 ← t1 − X3
  let X3 := add t1 X3   -- 17. X3 ← t1 + X3
  let Y3 := mul b Y3    -- 18. Y3 ← b · Y3
  let t1 := add Z1 Z1   -- 19. t1 ← Z1 + Z1
  let t2 := add t1 Z1   -- 20. t2 ← t1 + Z1
  let Y3 := sub Y3 t2   -- 21. Y3 ← Y3 − t2
  let Y3 := sub Y3 t0   -- 22. Y3 ← Y3 − t0
  let t1 := add Y3 Y3   -- 23. t1 ← Y3 + Y3
  let Y3 := add t1 Y3   -- 24. Y3 ← t1 + Y3
  let t1 := add t0 t0   -- 25. t1 ← t0 + t0
  let t0 := add t1 t0   -- 26. t0 ← t1 + t0
  let t0 := sub t0 t2   -- 27. t0 ← t0 − t2
  let t1 := mul t4 Y3   -- 28. t1 ← t4 · Y3
  let t2 := mul t0 Y3   -- 29. t2 ← t0 · Y3
  let Y3 := mul X3 Z3   -- 30. Y3 ← X3 · Z3
  let Y3 := add Y3 t2   -- 31. Y3 ← Y3 + t2
  let X3 := mul t3 X3   -- 32. X3 ← t3 · X3
  let X3 := sub X3 t1   -- 33. X3 ← X3 − t1
  let Z3 := mul t4 Z3   -- 34. Z3 ← t4 · Z3
  let t1 := mul t3 t0   -- 35. t1 ← t3 · t0
  let Z3 := add Z3 t1   -- 36. Z3 ← Z3 + t1
  (X3, Y3, Z3)

/-- Algorithm 6 of eprint 2015/1060 (§A.2): exception-free doubling for
    a = -3, of (X : Y : Z). Steps 1 to 3 are the squarings `sq`, X · X, Y · Y
    and Z · Z (at `Fp p`, `sq x = x * x`). Returns (X3, Y3, Z3). -/
def rcbDoubleWith {α : Type} (mul add sub : α → α → α) (sq : α → α) (b X Y Z : α) : α × α × α :=
  let t0 := sq X        -- 1. t0 ← X · X
  let t1 := sq Y        -- 2. t1 ← Y · Y
  let t2 := sq Z        -- 3. t2 ← Z · Z
  let t3 := mul X Y     -- 4. t3 ← X · Y
  let t3 := add t3 t3   -- 5. t3 ← t3 + t3
  let Z3 := mul X Z     -- 6. Z3 ← X · Z
  let Z3 := add Z3 Z3   -- 7. Z3 ← Z3 + Z3
  let Y3 := mul b t2    -- 8. Y3 ← b · t2
  let Y3 := sub Y3 Z3   -- 9. Y3 ← Y3 − Z3
  let X3 := add Y3 Y3   -- 10. X3 ← Y3 + Y3
  let Y3 := add X3 Y3   -- 11. Y3 ← X3 + Y3
  let X3 := sub t1 Y3   -- 12. X3 ← t1 − Y3
  let Y3 := add t1 Y3   -- 13. Y3 ← t1 + Y3
  let Y3 := mul X3 Y3   -- 14. Y3 ← X3 · Y3
  let X3 := mul X3 t3   -- 15. X3 ← X3 · t3
  let t3 := add t2 t2   -- 16. t3 ← t2 + t2
  let t2 := add t2 t3   -- 17. t2 ← t2 + t3
  let Z3 := mul b Z3    -- 18. Z3 ← b · Z3
  let Z3 := sub Z3 t2   -- 19. Z3 ← Z3 − t2
  let Z3 := sub Z3 t0   -- 20. Z3 ← Z3 − t0
  let t3 := add Z3 Z3   -- 21. t3 ← Z3 + Z3
  let Z3 := add Z3 t3   -- 22. Z3 ← Z3 + t3
  let t3 := add t0 t0   -- 23. t3 ← t0 + t0
  let t0 := add t3 t0   -- 24. t0 ← t3 + t0
  let t0 := sub t0 t2   -- 25. t0 ← t0 − t2
  let t0 := mul t0 Z3   -- 26. t0 ← t0 · Z3
  let Y3 := add Y3 t0   -- 27. Y3 ← Y3 + t0
  let t0 := mul Y Z     -- 28. t0 ← Y · Z
  let t0 := add t0 t0   -- 29. t0 ← t0 + t0
  let Z3 := mul t0 Z3   -- 30. Z3 ← t0 · Z3
  let X3 := sub X3 Z3   -- 31. X3 ← X3 − Z3
  let Z3 := mul t0 t1   -- 32. Z3 ← t0 · t1
  let Z3 := add Z3 Z3   -- 33. Z3 ← Z3 + Z3
  let Z3 := add Z3 Z3   -- 34. Z3 ← Z3 + Z3
  (X3, Y3, Z3)

/-! ## The specification over `Fp p` -/

section Spec
variable {p : Nat}

/-- Complete addition (Algorithm 4) over `Fp p`. -/
def rcbAdd (b : Fp p) (P Q : Proj p) : Proj p :=
  .ofTriple (rcbAddWith (· * ·) (· + ·) (· - ·) b P.x P.y P.z Q.x Q.y Q.z)

/-- Complete mixed addition (Algorithm 5) over `Fp p`: `P` projective, the
    second point the affine (Qx, Qy). -/
def rcbAddMixed (b : Fp p) (P : Proj p) (Qx Qy : Fp p) : Proj p :=
  .ofTriple (rcbAddMixedWith (· * ·) (· + ·) (· - ·) b P.x P.y P.z Qx Qy)

/-- Exception-free doubling (Algorithm 6) over `Fp p`. -/
def rcbDouble (b : Fp p) (P : Proj p) : Proj p :=
  .ofTriple (rcbDoubleWith (· * ·) (· + ·) (· - ·) (fun x => x * x) b P.x P.y P.z)

end Spec

/-! ## The closed forms

  The paper's polynomials (§3) at a = -3, so `3b` is `3 * b`, `a²` is 9, and
  each `a·t` is written `-3·t` folded into the neighbouring sum. -/

section Closed
variable {p : Nat} [NeZero p]

theorem rcbAdd_closed (b : Fp p) (P Q : Proj p) :
    let X1 := P.x; let Y1 := P.y; let Z1 := P.z; let X2 := Q.x; let Y2 := Q.y; let Z2 := Q.z
    (rcbAdd b P Q).x =
        (X1 * Y2 + X2 * Y1) * (Y1 * Y2 + 3 * (X1 * Z2 + X2 * Z1) - 3 * b * (Z1 * Z2)) -
          (Y1 * Z2 + Y2 * Z1) * (3 * b * (X1 * Z2 + X2 * Z1) - 3 * (X1 * X2) - 9 * (Z1 * Z2)) ∧
    (rcbAdd b P Q).y =
        (Y1 * Y2 - 3 * (X1 * Z2 + X2 * Z1) + 3 * b * (Z1 * Z2)) *
            (Y1 * Y2 + 3 * (X1 * Z2 + X2 * Z1) - 3 * b * (Z1 * Z2)) +
          (3 * (X1 * X2) - 3 * (Z1 * Z2)) *
            (3 * b * (X1 * Z2 + X2 * Z1) - 3 * (X1 * X2) - 9 * (Z1 * Z2)) ∧
    (rcbAdd b P Q).z =
        (Y1 * Z2 + Y2 * Z1) * (Y1 * Y2 - 3 * (X1 * Z2 + X2 * Z1) + 3 * b * (Z1 * Z2)) +
          (X1 * Y2 + X2 * Y1) * (3 * (X1 * X2) - 3 * (Z1 * Z2)) := by
  simp only [rcbAdd, rcbAddWith, Proj.ofTriple]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem rcbAddMixed_closed (b : Fp p) (P : Proj p) (X2 Y2 : Fp p) :
    let X1 := P.x; let Y1 := P.y; let Z1 := P.z
    (rcbAddMixed b P X2 Y2).x =
        (X1 * Y2 + X2 * Y1) * (Y1 * Y2 + 3 * (X1 + X2 * Z1) - 3 * b * Z1) -
          (Y1 + Y2 * Z1) * (3 * b * (X1 + X2 * Z1) - 3 * (X1 * X2) - 9 * Z1) ∧
    (rcbAddMixed b P X2 Y2).y =
        (Y1 * Y2 - 3 * (X1 + X2 * Z1) + 3 * b * Z1) * (Y1 * Y2 + 3 * (X1 + X2 * Z1) - 3 * b * Z1) +
          (3 * (X1 * X2) - 3 * Z1) * (3 * b * (X1 + X2 * Z1) - 3 * (X1 * X2) - 9 * Z1) ∧
    (rcbAddMixed b P X2 Y2).z =
        (Y1 + Y2 * Z1) * (Y1 * Y2 - 3 * (X1 + X2 * Z1) + 3 * b * Z1) +
          (X1 * Y2 + X2 * Y1) * (3 * (X1 * X2) - 3 * Z1) := by
  simp only [rcbAddMixed, rcbAddMixedWith, Proj.ofTriple]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem rcbDouble_closed (b : Fp p) (P : Proj p) :
    let X := P.x; let Y := P.y; let Z := P.z
    (rcbDouble b P).x =
        2 * (X * Y) * (Y * Y + 6 * (X * Z) - 3 * b * (Z * Z)) -
          2 * (Y * Z) * (6 * b * (X * Z) - 3 * (X * X) - 9 * (Z * Z)) ∧
    (rcbDouble b P).y =
        (Y * Y - 6 * (X * Z) + 3 * b * (Z * Z)) * (Y * Y + 6 * (X * Z) - 3 * b * (Z * Z)) +
          (3 * (X * X) - 3 * (Z * Z)) * (6 * b * (X * Z) - 3 * (X * X) - 9 * (Z * Z)) ∧
    (rcbDouble b P).z = 8 * (Y * Y * Y) * Z := by
  simp only [rcbDouble, rcbDoubleWith, Proj.ofTriple]
  refine ⟨?_, ?_, ?_⟩ <;> grind

end Closed

/-! ## Maps that commute with the operations -/

section Hom
variable {α β : Type} (f : α → β) (mul add sub : α → α → α) (mul' add' sub' : β → β → β)

theorem rcbAddWith_hom
    (hm : ∀ x y, f (mul x y) = mul' (f x) (f y)) (ha : ∀ x y, f (add x y) = add' (f x) (f y))
    (hs : ∀ x y, f (sub x y) = sub' (f x) (f y)) (b X1 Y1 Z1 X2 Y2 Z2 : α) :
    let r := rcbAddWith mul add sub b X1 Y1 Z1 X2 Y2 Z2
    (f r.1, f r.2.1, f r.2.2) = rcbAddWith mul' add' sub' (f b) (f X1) (f Y1) (f Z1) (f X2) (f Y2) (f Z2) := by
  simp only [rcbAddWith, hm, ha, hs]

theorem rcbAddMixedWith_hom
    (hm : ∀ x y, f (mul x y) = mul' (f x) (f y)) (ha : ∀ x y, f (add x y) = add' (f x) (f y))
    (hs : ∀ x y, f (sub x y) = sub' (f x) (f y)) (b X1 Y1 Z1 X2 Y2 : α) :
    let r := rcbAddMixedWith mul add sub b X1 Y1 Z1 X2 Y2
    (f r.1, f r.2.1, f r.2.2) = rcbAddMixedWith mul' add' sub' (f b) (f X1) (f Y1) (f Z1) (f X2) (f Y2) := by
  simp only [rcbAddMixedWith, hm, ha, hs]

theorem rcbDoubleWith_hom (sq : α → α) (sq' : β → β)
    (hm : ∀ x y, f (mul x y) = mul' (f x) (f y)) (ha : ∀ x y, f (add x y) = add' (f x) (f y))
    (hs : ∀ x y, f (sub x y) = sub' (f x) (f y)) (hq : ∀ x, f (sq x) = sq' (f x)) (b X Y Z : α) :
    let r := rcbDoubleWith mul add sub sq b X Y Z
    (f r.1, f r.2.1, f r.2.2) = rcbDoubleWith mul' add' sub' sq' (f b) (f X) (f Y) (f Z) := by
  simp only [rcbDoubleWith, hm, ha, hs, hq]

end Hom

/-! ## Maps that commute with the operations on an invariant

  `P` is kept by every operation whose operands satisfy it, and `f`
  commutes with the operations there. Then every output satisfies `P` and
  `f` takes the result to the algorithm on the images. The proof runs the
  algorithm on the subtype `{x // P x}`: its values are the original ones
  (`rcbAddWith_hom` with `Subtype.val`), and `f ∘ Subtype.val` commutes with
  its operations everywhere. -/

section Map
variable {α β : Type} (P : α → Prop) (f : α → β) (mul add sub : α → α → α) (mul' add' sub' : β → β → β)

theorem rcbAddWith_map
    (hmP : ∀ x y, P x → P y → P (mul x y)) (haP : ∀ x y, P x → P y → P (add x y))
    (hsP : ∀ x y, P x → P y → P (sub x y))
    (hm : ∀ x y, P x → P y → f (mul x y) = mul' (f x) (f y))
    (ha : ∀ x y, P x → P y → f (add x y) = add' (f x) (f y))
    (hs : ∀ x y, P x → P y → f (sub x y) = sub' (f x) (f y))
    {b X1 Y1 Z1 X2 Y2 Z2 : α} (hb : P b) (h1 : P X1) (h2 : P Y1) (h3 : P Z1)
    (h4 : P X2) (h5 : P Y2) (h6 : P Z2) :
    let r := rcbAddWith mul add sub b X1 Y1 Z1 X2 Y2 Z2
    (P r.1 ∧ P r.2.1 ∧ P r.2.2) ∧
      (f r.1, f r.2.1, f r.2.2) = rcbAddWith mul' add' sub' (f b) (f X1) (f Y1) (f Z1) (f X2) (f Y2) (f Z2) := by
  let mS : {x // P x} → {x // P x} → {x // P x} := fun x y => ⟨mul x.1 y.1, hmP _ _ x.2 y.2⟩
  let aS : {x // P x} → {x // P x} → {x // P x} := fun x y => ⟨add x.1 y.1, haP _ _ x.2 y.2⟩
  let sS : {x // P x} → {x // P x} → {x // P x} := fun x y => ⟨sub x.1 y.1, hsP _ _ x.2 y.2⟩
  let R := rcbAddWith mS aS sS ⟨b, hb⟩ ⟨X1, h1⟩ ⟨Y1, h2⟩ ⟨Z1, h3⟩ ⟨X2, h4⟩ ⟨Y2, h5⟩ ⟨Z2, h6⟩
  have e1 : (R.1.val, R.2.1.val, R.2.2.val) = rcbAddWith mul add sub b X1 Y1 Z1 X2 Y2 Z2 :=
    rcbAddWith_hom Subtype.val mS aS sS mul add sub (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) ⟨b, hb⟩ ⟨X1, h1⟩ ⟨Y1, h2⟩ ⟨Z1, h3⟩ ⟨X2, h4⟩ ⟨Y2, h5⟩ ⟨Z2, h6⟩
  have e2 : (f R.1.val, f R.2.1.val, f R.2.2.val) =
      rcbAddWith mul' add' sub' (f b) (f X1) (f Y1) (f Z1) (f X2) (f Y2) (f Z2) := rcbAddWith_hom (f ∘ Subtype.val) mS aS sS mul' add' sub'
    (fun x y => hm x.1 y.1 x.2 y.2) (fun x y => ha x.1 y.1 x.2 y.2) (fun x y => hs x.1 y.1 x.2 y.2)
    ⟨b, hb⟩ ⟨X1, h1⟩ ⟨Y1, h2⟩ ⟨Z1, h3⟩ ⟨X2, h4⟩ ⟨Y2, h5⟩ ⟨Z2, h6⟩
  intro r
  rw [show r = _ from e1.symm]
  exact ⟨⟨R.1.2, R.2.1.2, R.2.2.2⟩, e2⟩

theorem rcbAddMixedWith_map
    (hmP : ∀ x y, P x → P y → P (mul x y)) (haP : ∀ x y, P x → P y → P (add x y))
    (hsP : ∀ x y, P x → P y → P (sub x y))
    (hm : ∀ x y, P x → P y → f (mul x y) = mul' (f x) (f y))
    (ha : ∀ x y, P x → P y → f (add x y) = add' (f x) (f y))
    (hs : ∀ x y, P x → P y → f (sub x y) = sub' (f x) (f y))
    {b X1 Y1 Z1 X2 Y2 : α} (hb : P b) (h1 : P X1) (h2 : P Y1) (h3 : P Z1)
    (h4 : P X2) (h5 : P Y2) :
    let r := rcbAddMixedWith mul add sub b X1 Y1 Z1 X2 Y2
    (P r.1 ∧ P r.2.1 ∧ P r.2.2) ∧
      (f r.1, f r.2.1, f r.2.2) = rcbAddMixedWith mul' add' sub' (f b) (f X1) (f Y1) (f Z1) (f X2) (f Y2) := by
  let mS : {x // P x} → {x // P x} → {x // P x} := fun x y => ⟨mul x.1 y.1, hmP _ _ x.2 y.2⟩
  let aS : {x // P x} → {x // P x} → {x // P x} := fun x y => ⟨add x.1 y.1, haP _ _ x.2 y.2⟩
  let sS : {x // P x} → {x // P x} → {x // P x} := fun x y => ⟨sub x.1 y.1, hsP _ _ x.2 y.2⟩
  let R := rcbAddMixedWith mS aS sS ⟨b, hb⟩ ⟨X1, h1⟩ ⟨Y1, h2⟩ ⟨Z1, h3⟩ ⟨X2, h4⟩ ⟨Y2, h5⟩
  have e1 : (R.1.val, R.2.1.val, R.2.2.val) = rcbAddMixedWith mul add sub b X1 Y1 Z1 X2 Y2 :=
    rcbAddMixedWith_hom Subtype.val mS aS sS mul add sub (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) ⟨b, hb⟩ ⟨X1, h1⟩ ⟨Y1, h2⟩ ⟨Z1, h3⟩ ⟨X2, h4⟩ ⟨Y2, h5⟩
  have e2 : (f R.1.val, f R.2.1.val, f R.2.2.val) =
      rcbAddMixedWith mul' add' sub' (f b) (f X1) (f Y1) (f Z1) (f X2) (f Y2) := rcbAddMixedWith_hom (f ∘ Subtype.val) mS aS sS mul' add' sub'
    (fun x y => hm x.1 y.1 x.2 y.2) (fun x y => ha x.1 y.1 x.2 y.2) (fun x y => hs x.1 y.1 x.2 y.2)
    ⟨b, hb⟩ ⟨X1, h1⟩ ⟨Y1, h2⟩ ⟨Z1, h3⟩ ⟨X2, h4⟩ ⟨Y2, h5⟩
  intro r
  rw [show r = _ from e1.symm]
  exact ⟨⟨R.1.2, R.2.1.2, R.2.2.2⟩, e2⟩

theorem rcbDoubleWith_map (sq : α → α) (sq' : β → β)
    (hmP : ∀ x y, P x → P y → P (mul x y)) (haP : ∀ x y, P x → P y → P (add x y))
    (hsP : ∀ x y, P x → P y → P (sub x y)) (hqP : ∀ x, P x → P (sq x))
    (hm : ∀ x y, P x → P y → f (mul x y) = mul' (f x) (f y))
    (ha : ∀ x y, P x → P y → f (add x y) = add' (f x) (f y))
    (hs : ∀ x y, P x → P y → f (sub x y) = sub' (f x) (f y))
    (hq : ∀ x, P x → f (sq x) = sq' (f x))
    {b X Y Z : α} (hb : P b) (h1 : P X) (h2 : P Y) (h3 : P Z) :
    let r := rcbDoubleWith mul add sub sq b X Y Z
    (P r.1 ∧ P r.2.1 ∧ P r.2.2) ∧
      (f r.1, f r.2.1, f r.2.2) = rcbDoubleWith mul' add' sub' sq' (f b) (f X) (f Y) (f Z) := by
  let mS : {x // P x} → {x // P x} → {x // P x} := fun x y => ⟨mul x.1 y.1, hmP _ _ x.2 y.2⟩
  let aS : {x // P x} → {x // P x} → {x // P x} := fun x y => ⟨add x.1 y.1, haP _ _ x.2 y.2⟩
  let sS : {x // P x} → {x // P x} → {x // P x} := fun x y => ⟨sub x.1 y.1, hsP _ _ x.2 y.2⟩
  let qS : {x // P x} → {x // P x} := fun x => ⟨sq x.1, hqP _ x.2⟩
  let R := rcbDoubleWith mS aS sS qS ⟨b, hb⟩ ⟨X, h1⟩ ⟨Y, h2⟩ ⟨Z, h3⟩
  have e1 : (R.1.val, R.2.1.val, R.2.2.val) = rcbDoubleWith mul add sub sq b X Y Z :=
    rcbDoubleWith_hom Subtype.val mS aS sS mul add sub qS sq (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) ⟨b, hb⟩ ⟨X, h1⟩ ⟨Y, h2⟩ ⟨Z, h3⟩
  have e2 : (f R.1.val, f R.2.1.val, f R.2.2.val) =
      rcbDoubleWith mul' add' sub' sq' (f b) (f X) (f Y) (f Z) := rcbDoubleWith_hom (f ∘ Subtype.val) mS aS sS mul' add' sub' qS sq'
    (fun x y => hm x.1 y.1 x.2 y.2) (fun x y => ha x.1 y.1 x.2 y.2) (fun x y => hs x.1 y.1 x.2 y.2)
    (fun x => hq x.1 x.2) ⟨b, hb⟩ ⟨X, h1⟩ ⟨Y, h2⟩ ⟨Z, h3⟩
  intro r
  rw [show r = _ from e1.symm]
  exact ⟨⟨R.1.2, R.2.1.2, R.2.2.2⟩, e2⟩

end Map

end Go.Spec
