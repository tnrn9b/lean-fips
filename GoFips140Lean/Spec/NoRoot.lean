/-
  Spec/NoRoot.lean — certificates that the cubic x³ − 3x + b has no root
  mod a prime p, checked by the kernel.

  Write f = x³ − 3x + b. A residue mod f is a polynomial of degree at most 2,
  `Quad` (c0 + c1·x + c2·x², each coefficient a Nat, below p after a
  product). `Quad.mul p b` multiplies two of them and reduces with
  x³ = 3x − b and x⁴ = 3x² − bx; `Quad.pow p b q e` squares and multiplies
  over the bits of e, as `powMod` does in Spec/Pocklington.lean. Everything
  is Nat arithmetic followed by `% p`, so the kernel computes it on literals.

  The checker. g = x^p mod f (`Quad.pow p b ⟨0, 1, 0⟩ p`) and h = g − x.
  A certificate (`RootCert`) is A = a1·x + a0, B = b2·x² + b1·x + b0 and a
  constant c; `checkNoRoot` accepts it when
      A·f + B·h = c   (as polynomials over 𝔽ₚ, all five coefficients)
  and c ≢ 0 (mod p). A has degree < deg h and B degree < deg f, the degrees
  the extended Euclidean algorithm on (f, h) produces when gcd(f, h) = 1.

  Soundness (`checkNoRoot_sound`). Let r ∈ 𝔽ₚ be a root of f. Evaluation at
  r respects `Quad.mul` (`Quad.eval_mul`: the reduction used f(r) = 0) and
  so `Quad.pow` (`Quad.eval_pow`), hence g(r) = r^p = r by Fermat
  (`Fp.pow_card`) and h(r) = 0. Evaluating the identity at r gives
  c = A(r)·0 + B(r)·0 = 0 in 𝔽ₚ, against c ≢ 0. So f has no root.

  The roots of f in 𝔽ₚ are the common roots of f and x^p − x, so a
  certificate exists exactly when f has none. If f splits completely then
  g = x, h = 0, and no certificate passes (A·f = c forces A = 0, then c = 0).

  The casts: a Nat n stands for `Fin.ofNat p n` in `Fp p`. `Fp.ofNat_add`,
  `Fp.ofNat_mul`, `Fp.ofNat_mod` and `Fp.ofNat_sub_mod` (p − n % p is −n)
  push the cast through the checker's arithmetic, after which each claim is
  a ring identity in `Fp p`, closed by `grind`. `Fp.ofNat_val` turns
  `Fin.ofNat p x.val` back into x.
-/
import GoFips140Lean.Spec.Weierstrass
import GoFips140Lean.Spec.Pocklington

set_option autoImplicit false

namespace Go.Spec

/-! ## Residues mod f = x³ − 3x + b -/

/-- c0 + c1·x + c2·x², a residue mod x³ − 3x + b. -/
structure Quad where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  deriving DecidableEq, Repr

/-- The product of two residues mod x³ − 3x + b, coefficients mod p. The
    degree-3 and degree-4 coefficients d3, d4 fold back with x³ = 3x − b and
    x⁴ = 3x² − bx; −b is `p - b % p`. -/
def Quad.mul (p b : Nat) (u v : Quad) : Quad :=
  let nb := p - b % p
  let d3 := (u.c1 * v.c2 + u.c2 * v.c1) % p
  let d4 := u.c2 * v.c2 % p
  ⟨(u.c0 * v.c0 + d3 * nb) % p,
   (u.c0 * v.c1 + u.c1 * v.c0 + 3 * d3 + d4 * nb) % p,
   (u.c0 * v.c2 + u.c1 * v.c1 + u.c2 * v.c0 + 3 * d4) % p⟩

/-- The residue 1. -/
def Quad.one (p : Nat) : Quad := ⟨1 % p, 0, 0⟩

/-- `Quad.powAux p b fuel q e` is q^e when `e < fuel`: square-and-multiply,
    halving e each step. -/
def Quad.powAux (p b : Nat) : Nat → Quad → Nat → Quad
  | 0, _, _ => Quad.one p
  | fuel + 1, q, e =>
    if e == 0 then Quad.one p
    else if e % 2 == 1 then Quad.mul p b q (Quad.powAux p b fuel (Quad.mul p b q q) (e / 2))
    else Quad.powAux p b fuel (Quad.mul p b q q) (e / 2)

/-- q^e mod (x³ − 3x + b, p), by recursion on the bits of e. -/
def Quad.pow (p b : Nat) (q : Quad) (e : Nat) : Quad := Quad.powAux p b (e + 1) q e

/-- The value of a residue at r. -/
def Quad.eval {p : Nat} [NeZero p] (q : Quad) (r : Fp p) : Fp p :=
  Fin.ofNat p q.c0 + Fin.ofNat p q.c1 * r + Fin.ofNat p q.c2 * (r * r)

/-! ## Certificates -/

/-- A no-root certificate for x³ − 3x + b mod p: A = a1·x + a0,
    B = b2·x² + b1·x + b0 and c with A·f + B·h = c, where f = x³ − 3x + b
    and h = (x^p mod f) − x. -/
structure RootCert where
  a0 : Nat
  a1 : Nat
  b0 : Nat
  b1 : Nat
  b2 : Nat
  c : Nat
  deriving DecidableEq, Repr

/-- Accepts `cert` when A·f + B·h = c coefficient by coefficient mod p and
    c ≢ 0, with g = x^p mod f by `Quad.pow`, h = g − x, f = x³ + f1·x + f0
    (f1 = −3, f0 = b). -/
def checkNoRoot (p b : Nat) (cert : RootCert) : Bool :=
  let g := Quad.pow p b ⟨0, 1, 0⟩ p
  let h0 := g.c0
  let h1 := g.c1 + (p - 1 % p)
  let h2 := g.c2
  let f0 := b % p
  let f1 := p - 3 % p
  (cert.a0 * f0 + cert.b0 * h0) % p == cert.c % p &&
  (cert.a0 * f1 + cert.a1 * f0 + cert.b0 * h1 + cert.b1 * h0) % p == 0 &&
  (cert.a1 * f1 + cert.b0 * h2 + cert.b1 * h1 + cert.b2 * h0) % p == 0 &&
  (cert.a0 + cert.b1 * h2 + cert.b2 * h1) % p == 0 &&
  (cert.a1 + cert.b2 * h2) % p == 0 &&
  cert.c % p != 0

/-! ## Casts from Nat -/

section Casts
variable {p : Nat} [NeZero p]

theorem Fp.ofNat_add (a b : Nat) :
    (Fin.ofNat p (a + b) : Fp p) = Fin.ofNat p a + Fin.ofNat p b :=
  Fin.ext (by simp only [Fin.val_ofNat, Fin.val_add]; exact Nat.add_mod a b p)

theorem Fp.ofNat_mul (a b : Nat) :
    (Fin.ofNat p (a * b) : Fp p) = Fin.ofNat p a * Fin.ofNat p b :=
  Fin.ext (by simp only [Fin.val_ofNat, Fin.val_mul]; exact Nat.mul_mod a b p)

theorem Fp.ofNat_mod (a : Nat) : (Fin.ofNat p (a % p) : Fp p) = Fin.ofNat p a :=
  Fin.ext (by simp only [Fin.val_ofNat, Nat.mod_mod])

theorem Fp.ofNat_sub_mod (a : Nat) : (Fin.ofNat p (p - a % p) : Fp p) = -Fin.ofNat p a :=
  Fin.ext rfl

theorem Fp.ofNat_zero : (Fin.ofNat p 0 : Fp p) = 0 := rfl
theorem Fp.ofNat_one : (Fin.ofNat p 1 : Fp p) = 1 := rfl
theorem Fp.ofNat_three : (Fin.ofNat p 3 : Fp p) = 3 := rfl

/-- The cast of `x.val` is `x`. -/
theorem Fp.ofNat_val (x : Fp p) : (Fin.ofNat p x.val : Fp p) = x :=
  Fin.ext (by simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt x.isLt)

theorem Fp.ofNat_eq_of_mod {a b : Nat} (h : a % p = b % p) :
    (Fin.ofNat p a : Fp p) = Fin.ofNat p b :=
  Fin.ext (by simp only [Fin.val_ofNat]; exact h)

theorem Fp.ofNat_ne_zero {a : Nat} (h : a % p ≠ 0) : (Fin.ofNat p a : Fp p) ≠ 0 := by
  intro h0
  have := congrArg Fin.val h0
  rw [Fin.val_ofNat, Fin.val_zero] at this
  exact h this

/-- x^(2k) = (x·x)^k. -/
theorem Fp.pow_two_mul (x : Fp p) : ∀ k : Nat, x ^ (2 * k) = (x * x) ^ k
  | 0 => by rw [Nat.mul_zero, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_zero]
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    simp only [Lean.Grind.Semiring.pow_succ]
    rw [Fp.pow_two_mul x k]
    grind

end Casts

/-! ## Evaluation at a root of f -/

section Eval
variable {p : Nat} [NeZero p]

/-- The ring identity behind `Quad.eval_mul`, with the casts pushed out. -/
theorem Quad.mul_identity (r B u0 u1 u2 v0 v1 v2 : Fp p)
    (hr : r * r * r - 3 * r + B = 0) :
    (u0 * v0 + (u1 * v2 + u2 * v1) * -B) +
      (u0 * v1 + u1 * v0 + 3 * (u1 * v2 + u2 * v1) + u2 * v2 * -B) * r +
      (u0 * v2 + u1 * v1 + u2 * v0 + 3 * (u2 * v2)) * (r * r) =
    (u0 + u1 * r + u2 * (r * r)) * (v0 + v1 * r + v2 * (r * r)) := by
  have hB : B = 3 * r - r * r * r := by grind
  subst hB
  grind

/-- At a root r of x³ − 3x + b, evaluation respects `Quad.mul`. -/
theorem Quad.eval_mul {b : Nat} {r : Fp p} (hr : r * r * r - 3 * r + Fin.ofNat p b = 0)
    (u v : Quad) : (Quad.mul p b u v).eval r = u.eval r * v.eval r := by
  simp only [Quad.mul, Quad.eval, Fp.ofNat_mod, Fp.ofNat_add, Fp.ofNat_mul, Fp.ofNat_sub_mod,
    Fp.ofNat_three]
  exact Quad.mul_identity r _ _ _ _ _ _ _ hr

theorem Quad.eval_one (r : Fp p) : (Quad.one p).eval r = 1 := by
  simp only [Quad.one, Quad.eval, Fp.ofNat_mod, Fp.ofNat_one, Fp.ofNat_zero]
  grind

theorem Quad.eval_powAux {b : Nat} {r : Fp p} (hr : r * r * r - 3 * r + Fin.ofNat p b = 0) :
    ∀ fuel q e, e < fuel → (Quad.powAux p b fuel q e).eval r = q.eval r ^ e
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, q, e, h => by
    rw [Quad.powAux]
    split
    · next he =>
      simp only [beq_iff_eq] at he
      subst he
      rw [Quad.eval_one, Lean.Grind.Semiring.pow_zero]
    · next he =>
      simp only [beq_iff_eq] at he
      have ih := Quad.eval_powAux hr fuel (Quad.mul p b q q) (e / 2) (by omega)
      rw [Quad.eval_mul hr] at ih
      split
      · next ho =>
        simp only [beq_iff_eq] at ho
        rw [Quad.eval_mul hr, ih, ← Fp.pow_two_mul]
        conv => rhs; rw [show e = 2 * (e / 2) + 1 by omega]
        rw [Lean.Grind.Semiring.pow_succ]
        grind
      · next ho =>
        simp only [beq_iff_eq] at ho
        rw [ih, ← Fp.pow_two_mul, show 2 * (e / 2) = e by omega]

/-- At a root r of x³ − 3x + b, evaluation respects `Quad.pow`. -/
theorem Quad.eval_pow {b : Nat} {r : Fp p} (hr : r * r * r - 3 * r + Fin.ofNat p b = 0)
    (q : Quad) (e : Nat) : (Quad.pow p b q e).eval r = q.eval r ^ e :=
  Quad.eval_powAux hr (e + 1) q e (Nat.lt_succ_self e)

end Eval

/-! ## Soundness -/

/-- The certificate identity evaluated at a root r of f: if r is a root of
    f = x³ − 3x + B and of h = g − x, and A·f + B'·h has coefficients
    C, 0, 0, 0, 0, then C = 0. -/
theorem noRoot_eval {p : Nat} [NeZero p] (r a0 a1 b0 b1 b2 g0 g1 g2 B C : Fp p)
    (hx : r * r * r - 3 * r + B = 0) (hg : g0 + g1 * r + g2 * (r * r) = r)
    (e0 : a0 * B + b0 * g0 = C)
    (e1 : a0 * -3 + a1 * B + b0 * (g1 + -1) + b1 * g0 = 0)
    (e2 : a1 * -3 + b0 * g2 + b1 * (g1 + -1) + b2 * g0 = 0)
    (e3 : a0 + b1 * g2 + b2 * (g1 + -1) = 0)
    (e4 : a1 + b2 * g2 = 0) : C = 0 := by
  have key : (a0 * B + b0 * g0) + (a0 * -3 + a1 * B + b0 * (g1 + -1) + b1 * g0) * r +
      (a1 * -3 + b0 * g2 + b1 * (g1 + -1) + b2 * g0) * (r * r) +
      (a0 + b1 * g2 + b2 * (g1 + -1)) * (r * r * r) +
      (a1 + b2 * g2) * (r * r * r * r) =
    (a0 + a1 * r) * (r * r * r - 3 * r + B) +
      (b0 + b1 * r + b2 * (r * r)) * ((g0 + g1 * r + g2 * (r * r)) - r) := by
    grind
  rw [e0, e1, e2, e3, e4, hx, hg] at key
  clear e0 e1 e2 e3 e4 hx hg
  grind

/-- A certificate that checks proves that x³ − 3x + b has no root mod p. -/
theorem checkNoRoot_sound {p : Nat} [NeZero p] {b : Nat} {cert : RootCert} (hp : IsPrime p)
    (h : checkNoRoot p b cert = true) : NoRoot p (Fin.ofNat p b) := by
  intro x hx
  simp only [checkNoRoot, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, hc⟩ := h
  have hg : (Quad.pow p b ⟨0, 1, 0⟩ p).eval x = x := by
    rw [Quad.eval_pow hx, Fp.pow_card hp]
    simp only [Quad.eval, Fp.ofNat_zero, Fp.ofNat_one]
    grind
  generalize Quad.pow p b ⟨0, 1, 0⟩ p = g at h0 h1 h2 h3 h4 hg
  have e0 := Fp.ofNat_eq_of_mod (p := p) h0
  have e1 := Fp.ofNat_eq_of_mod (p := p) (b := 0) (by rw [h1, Nat.zero_mod])
  have e2 := Fp.ofNat_eq_of_mod (p := p) (b := 0) (by rw [h2, Nat.zero_mod])
  have e3 := Fp.ofNat_eq_of_mod (p := p) (b := 0) (by rw [h3, Nat.zero_mod])
  have e4 := Fp.ofNat_eq_of_mod (p := p) (b := 0) (by rw [h4, Nat.zero_mod])
  simp only [Fp.ofNat_mod, Fp.ofNat_add, Fp.ofNat_mul, Fp.ofNat_sub_mod, Fp.ofNat_zero,
    Fp.ofNat_one, Fp.ofNat_three] at e0 e1 e2 e3 e4
  simp only [Quad.eval] at hg
  exact Fp.ofNat_ne_zero hc (noRoot_eval x _ _ _ _ _ _ _ _ _ _ hx hg e0 e1 e2 e3 e4)

/-! ## Guards and examples -/

-- Quad.pow against repeated Quad.mul, including e = 0.
#guard (List.range 40).all fun e =>
  Quad.pow 13 5 ⟨3, 7, 2⟩ e == (List.range e).foldl (fun a _ => Quad.mul 13 5 a ⟨3, 7, 2⟩)
    (Quad.one 13)
-- Evaluation at the roots 1 and 9 of x³ − 3x + 2 mod 11 respects mul and pow.
#guard [(1 : Fp 11), 9].all fun r =>
  (List.range 30).all fun e =>
    (Quad.pow 11 2 ⟨4, 6, 10⟩ e).eval r == (Quad.eval ⟨4, 6, 10⟩ r) ^ e
#guard [(1 : Fp 11), 9].all fun r =>
  (Quad.mul 11 2 ⟨4, 6, 10⟩ ⟨7, 3, 5⟩).eval r == Quad.eval ⟨4, 6, 10⟩ r * Quad.eval ⟨7, 3, 5⟩ r
-- x^11 mod (x³ − 3x + 1, 11) is x² + 9.
#guard Quad.pow 11 1 ⟨0, 1, 0⟩ 11 == ⟨9, 0, 1⟩

/-- x³ − 3x + 1 mod 11: h = x² − x + 9 and 1·f + (10 + 10x)·h = 3. -/
def cert11 : RootCert := { a0 := 1, a1 := 0, b0 := 10, b1 := 10, b2 := 0, c := 3 }

#guard checkNoRoot 11 1 cert11
#guard decide (NoRoot 11 (1 : Fp 11))
-- Rejected for b = 2, whose cubic has the root 1 mod 11 (1 − 3 + 2 = 0).
#guard (1 : Fp 11) * 1 * 1 - 3 * 1 + 2 == 0
#guard !decide (NoRoot 11 (2 : Fp 11))
#guard checkNoRoot 11 2 cert11 == false
-- Rejected: each field off by one.
#guard checkNoRoot 11 1 { cert11 with a0 := 2 } == false
#guard checkNoRoot 11 1 { cert11 with a1 := 1 } == false
#guard checkNoRoot 11 1 { cert11 with b0 := 0 } == false
#guard checkNoRoot 11 1 { cert11 with b1 := 0 } == false
#guard checkNoRoot 11 1 { cert11 with b2 := 1 } == false
#guard checkNoRoot 11 1 { cert11 with c := 4 } == false
-- Rejected: the all-zero certificate (c ≡ 0), and c = 11 ≡ 0.
#guard checkNoRoot 11 1 ⟨0, 0, 0, 0, 0, 0⟩ == false
#guard checkNoRoot 11 1 { cert11 with c := 11 } == false
-- Accepted: the same certificate with every field shifted by 11.
#guard checkNoRoot 11 1 ⟨12, 11, 21, 21, 11, 14⟩
-- x³ − 3x mod 11 splits (roots 0, 5, 6): g = x, h = 0, and no certificate exists.
#guard Quad.pow 11 0 ⟨0, 1, 0⟩ 11 == ⟨0, 1, 0⟩
#guard checkNoRoot 11 0 cert11 == false

/-- x³ − 3x + 1 mod 13: (1 + 9x)·f + (12 + 9x + 9x²)·h = 12. -/
def cert13 : RootCert := { a0 := 1, a1 := 9, b0 := 12, b1 := 9, b2 := 9, c := 12 }

#guard checkNoRoot 13 1 cert13
#guard decide (NoRoot 13 (1 : Fp 13))
#guard checkNoRoot 13 1 { cert13 with b1 := 10 } == false

/-- x³ − 3x + 6 mod 2^61 − 1. -/
def certM61b6 : RootCert :=
  { a0 := 204290519110534103, a1 := 1017352453529733367, b0 := 618839065253652418,
    b1 := 2086567929275955223, b2 := 669299118386825779, c := 2206569478847136508 }

#guard checkNoRoot (2 ^ 61 - 1) 6 certM61b6
#guard checkNoRoot (2 ^ 61 - 1) 6 { certM61b6 with b2 := 669299118386825780 } == false
#guard checkNoRoot (2 ^ 61 - 1) 5 certM61b6 == false

#guard checkPrime (.small 11)

theorem prime11_check : checkPrime (.small 11) = true := by decide +kernel

#guard decide (checkNoRoot 11 1 cert11 = true)
theorem cert11_check : checkNoRoot 11 1 cert11 = true := by decide +kernel

theorem certM61b6_check : checkNoRoot (2 ^ 61 - 1) 6 certM61b6 = true := by decide +kernel

/-- x³ − 3x + 1 has no root mod 11. -/
theorem noRoot_11_1 : NoRoot 11 (Fin.ofNat 11 1) :=
  checkNoRoot_sound (checkPrime_sound (.small 11) prime11_check) cert11_check

/-- x³ − 3x + 6 has no root mod 2^61 − 1 (written as a literal, for the
    `NeZero` instance). -/
theorem noRoot_mersenne61_6 : NoRoot 2305843009213693951 (Fin.ofNat 2305843009213693951 6) :=
  checkNoRoot_sound isPrime_mersenne61 certM61b6_check

end Go.Spec
