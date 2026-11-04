/-
  Spec/Prime.lean — primes, Fermat's little theorem and inverses mod p.

  `IsPrime p` is the textbook definition: p ≥ 2 and its only divisors are 1
  and p. From it:
  - `IsPrime.dvd_mul` (Euclid's lemma), from core's `Nat.gcd`: gcd(p, a) is 1
    or p; if 1, p and a are coprime and p ∣ ab gives p ∣ b.
  - `Fp.mul_eq_zero`: `Fp p` has no zero divisors, since a · b = 0 in `Fp p`
    says p ∣ a.val · b.val.
  - `Fp.pow_card_sub_one` (Fermat): a^(p−1) = 1 for a ≠ 0, by the permutation
    route. Let L be the list of the p − 1 non-zero residues. Multiplication by
    a maps L into itself without repeats (no zero divisors), so the image has
    the same product as L (`Fp.list_prod_eq_of_subset`, which needs no
    permutation library: it peels one element at a time with
    `Fp.list_prod_erase`). The image's product is a^(p−1) times L's product
    (`Fp.list_prod_map_mul`), and L's product is non-zero
    (`Fp.list_prod_ne_zero`), so it cancels.
  - `Fp.pow_card`: a^p = a for every a.
  - `Fp.inv a := a ^ (p − 2)` and `Fp.mul_inv`: a · a⁻¹ = 1 for a ≠ 0. The
    inverse is a closed term, computable and usable in `#guard`s.

  Spec/RCBGroup.lean proves, separately, that a non-zero element is invertible
  under the weaker hypothesis of no zero divisors (`Fp.exists_mul_eq_one`, an
  existence proof by counting); this file does not import it, and with
  `Fp.mul_eq_zero` that hypothesis is discharged for any prime p.

  The theorems about `Fp p` take `[NeZero p]` (their statements mention 0
  and 1 of `Fp p`) beside the explicit `hp : IsPrime p`; a caller holding only
  `hp` gets the instance with `haveI := hp.neZero`.
-/
import GoFips140Lean.Spec.Fp

set_option autoImplicit false

namespace Go.Spec

/-- `p` is prime: at least 2, and divisible only by 1 and itself. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- The inverse of `a` in `Fp p`, as `a ^ (p - 2)`; it is an inverse of every
    non-zero `a` when `p` is prime (`Fp.mul_inv`). -/
def Fp.inv {p : Nat} (a : Fp p) : Fp p := a ^ (p - 2)

/-! ## Guards -/

-- Fp.inv a is an inverse of every non-zero a, in 𝔽₁₁ and 𝔽₁₃.
#guard (List.finRange 11).all fun a : Fp 11 => a == 0 || a * Fp.inv a == 1
#guard (List.finRange 13).all fun a : Fp 13 => a == 0 || a * Fp.inv a == 1
-- Fermat in 𝔽₁₁.
#guard (5 : Fp 11) ^ 10 = 1
-- Fp.inv is not an inverse modulo a composite: 2 in ℤ/12.
#guard (2 : Fp 12) * Fp.inv 2 != 1

/-! ## Primes -/

/-- A prime is non-zero. `NeZero` is a `Prop`, so this proof is itself the
    instance: `haveI := hp.neZero`. -/
theorem IsPrime.neZero {p : Nat} (hp : IsPrime p) : NeZero p :=
  ⟨by have := hp.1; omega⟩

/-- Euclid's lemma. -/
theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | h1
  · exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left h1 h)
  · have := Nat.gcd_dvd_right p a
    rw [h1] at this
    exact Or.inl this

/-! ## No zero divisors and small constants -/

section Field
variable {p : Nat} [NeZero p]

/-- `Fp p` has no zero divisors when `p` is prime. -/
theorem Fp.mul_eq_zero (hp : IsPrime p) {a b : Fp p} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have hv : (a * b).val = 0 := by rw [h]; simp
  rw [Fin.val_mul] at hv
  rcases hp.dvd_mul (Nat.dvd_of_mod_eq_zero hv) with h1 | h1
  · left
    apply Fin.ext
    simp only [Fin.val_zero]
    exact Nat.eq_zero_of_dvd_of_lt h1 a.isLt
  · right
    apply Fin.ext
    simp only [Fin.val_zero]
    exact Nat.eq_zero_of_dvd_of_lt h1 b.isLt

theorem Fp.one_ne_zero (hp : IsPrime p) : (1 : Fp p) ≠ 0 := by
  intro h
  have h' : (1 : Fp p).val = (0 : Fp p).val := congrArg Fin.val h
  rw [show (1 : Fp p).val = 1 % p from rfl, Fin.val_zero,
    Nat.mod_eq_of_lt (by have := hp.1; omega)] at h'
  omega

/-- `2 ≠ 0` in `Fp p`. Primality is not needed; `hp` is kept for a uniform
    interface with `Fp.three_ne_zero` and the callers. -/
theorem Fp.two_ne_zero (_hp : IsPrime p) (h3 : 3 < p) : (2 : Fp p) ≠ 0 := by
  intro h
  have h' : (2 : Fp p).val = (0 : Fp p).val := congrArg Fin.val h
  rw [show (2 : Fp p).val = 2 % p from rfl, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h'
  omega

/-- `3 ≠ 0` in `Fp p`, for `p > 3`. -/
theorem Fp.three_ne_zero (_hp : IsPrime p) (h3 : 3 < p) : (3 : Fp p) ≠ 0 := by
  intro h
  have h' : (3 : Fp p).val = (0 : Fp p).val := congrArg Fin.val h
  rw [show (3 : Fp p).val = 3 % p from rfl, Fin.val_zero, Nat.mod_eq_of_lt h3] at h'
  omega

/-! ## Products of lists -/

/-- Taking one occurrence of `x` out of a product. -/
theorem Fp.list_prod_erase {x : Fp p} :
    ∀ {l : List (Fp p)}, x ∈ l → l.prod = x * (l.erase x).prod
  | [], h => absurd h List.not_mem_nil
  | y :: ys, h => by
    by_cases hxy : y = x
    · subst hxy
      simp
    · have hx : x ∈ ys := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hxy
        · exact h
      rw [List.erase_cons_tail (by simpa using hxy), List.prod_cons, List.prod_cons,
        Fp.list_prod_erase hx]
      grind

/-- Two lists, the first without repeats, inside the second, and no shorter,
    have the same product. -/
theorem Fp.list_prod_eq_of_subset :
    ∀ {l₁ l₂ : List (Fp p)}, l₁.Nodup → l₁ ⊆ l₂ → l₂.length ≤ l₁.length →
      l₁.prod = l₂.prod
  | [], l₂, _, _, hl => by
    rw [List.eq_nil_of_length_eq_zero (l := l₂) (Nat.le_zero.1 hl)]
  | x :: t, l₂, hn, hs, hl => by
    have hx : x ∈ l₂ := hs (by simp)
    have hn' := List.nodup_cons.1 hn
    have hsub : t ⊆ l₂.erase x := fun z hz =>
      (List.mem_erase_of_ne (by rintro rfl; exact hn'.1 hz)).2 (hs (by simp [hz]))
    have hlen : (l₂.erase x).length ≤ t.length := by
      rw [List.length_erase_of_mem hx]
      simp at hl
      omega
    rw [Fp.list_prod_erase hx, List.prod_cons, Fp.list_prod_eq_of_subset hn'.2 hsub hlen]

/-- Multiplying every element by `a` multiplies the product by a power of `a`. -/
theorem Fp.list_prod_map_mul (a : Fp p) :
    ∀ l : List (Fp p), (l.map (a * ·)).prod = a ^ l.length * l.prod
  | [] => by
    rw [List.map_nil, List.length_nil, Lean.Grind.Semiring.pow_zero, List.prod_nil]
    grind
  | x :: t => by
    rw [List.map_cons, List.prod_cons, List.prod_cons, Fp.list_prod_map_mul a t,
      List.length_cons, Lean.Grind.Semiring.pow_succ]
    grind

/-- A product of non-zero elements is non-zero. -/
theorem Fp.list_prod_ne_zero (hp : IsPrime p) :
    ∀ l : List (Fp p), (∀ x ∈ l, x ≠ 0) → l.prod ≠ 0
  | [], _ => by simpa using Fp.one_ne_zero hp
  | x :: t, h => by
    rw [List.prod_cons]
    intro h0
    rcases Fp.mul_eq_zero hp h0 with h1 | h1
    · exact h x (by simp) h1
    · exact Fp.list_prod_ne_zero hp t (fun y hy => h y (by simp [hy])) h1

/-! ## Fermat and inverses -/

/-- If `u * P = P` and `P ≠ 0` then `u = 1`. -/
theorem Fp.eq_one_of_mul_eq_self (hp : IsPrime p) {u P : Fp p} (h : u * P = P)
    (hP : P ≠ 0) : u = 1 := by
  have h0 : (u - 1) * P = 0 := by grind
  rcases Fp.mul_eq_zero hp h0 with h1 | h1
  · grind
  · exact absurd h1 hP

/-- Fermat's little theorem. -/
theorem Fp.pow_card_sub_one (hp : IsPrime p) (a : Fp p) (ha : a ≠ 0) : a ^ (p - 1) = 1 := by
  let L := (List.finRange p).erase 0
  have hLn : L.Nodup := (List.nodup_finRange p).erase 0
  have hLmem : ∀ x, x ∈ L ↔ x ≠ 0 := fun x => by
    rw [List.Nodup.mem_erase_iff (List.nodup_finRange p)]
    simp
  have hLlen : L.length = p - 1 := by
    rw [List.length_erase_of_mem (List.mem_finRange _), List.length_finRange]
  have hinj : ∀ x y : Fp p, a * x = a * y → x = y := fun x y hxy => by
    rcases Fp.mul_eq_zero hp (show a * (x - y) = 0 by grind) with h | h
    · exact absurd h ha
    · grind
  have hMn : (L.map (a * ·)).Nodup :=
    List.Pairwise.map _ (fun x y hxy h => hxy (hinj x y h)) hLn
  have hMs : L.map (a * ·) ⊆ L := by
    intro z hz
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
    rw [hLmem] at hc ⊢
    intro h0
    rcases Fp.mul_eq_zero hp h0 with h | h
    · exact ha h
    · exact hc h
  have heq := Fp.list_prod_eq_of_subset hMn hMs (by simp)
  rw [Fp.list_prod_map_mul, hLlen] at heq
  exact Fp.eq_one_of_mul_eq_self hp heq
    (Fp.list_prod_ne_zero hp L fun x hx => (hLmem x).1 hx)

/-- a^p = a for every `a`. -/
theorem Fp.pow_card (hp : IsPrime p) (a : Fp p) : a ^ p = a := by
  have hsplit : a ^ p = a ^ (p - 1) * a := by
    rw [← Lean.Grind.Semiring.pow_succ, Nat.sub_add_cancel (by have := hp.1; omega)]
  rw [hsplit]
  by_cases ha : a = 0
  · subst ha
    grind
  · rw [Fp.pow_card_sub_one hp a ha]
    grind

/-- `Fp.inv a` is an inverse of every non-zero `a`. -/
theorem Fp.mul_inv (hp : IsPrime p) {a : Fp p} (ha : a ≠ 0) : a * Fp.inv a = 1 := by
  have h := Fp.pow_card_sub_one hp a ha
  rw [show p - 1 = (p - 2) + 1 by have := hp.1; omega, Lean.Grind.Semiring.pow_succ] at h
  unfold Fp.inv
  grind

end Field

end Go.Spec
