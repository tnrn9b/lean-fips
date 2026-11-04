/-
  Spec/Pocklington.lean — Pocklington primality certificates, checked by the
  kernel.

  A certificate is a tree. `PrimeCert.small n` claims n is prime and is
  checked by trial division; it is accepted only for 2 ≤ n < 2^16, so the
  trial division costs at most 255 steps. `PrimeCert.pock n a fs` claims n is
  prime with witness a; each entry `(q, k, c)` of `fs` is a factor q, an
  exponent k, and a certificate c for q. With F = ∏ qᵏ, `checkPrime` accepts
  it when
  - every `c` checks and `c.n = q`,
  - 2 ≤ n, F ∣ n − 1 and n < F · F,
  - a^(n−1) ≡ 1 (mod n), and
  - gcd(a^((n−1)/q) mod n + n − 1, n) = 1 for every listed q.
  Every check is Nat arithmetic the kernel does on literals (`+`, `-`, `*`,
  `/`, `%`, `^`, `Nat.gcd`, `Nat.ble`, `Nat.beq`), and `powMod` squares and
  multiplies over the bits of the exponent, so a certificate is checked by
  `decide +kernel` (the kernel alone; the elaborator's own evaluation of
  `decide` runs out of recursion depth), after a `#guard` of the same call.

  Soundness (`checkPrime_sound`). Let r be a prime factor of n. Then
  a^(n−1) ≡ 1 and, by Fermat (`Fp.pow_card_sub_one`, carried to Nat by
  `Fp.val_pow_ofNat`), a^(r−1) ≡ 1 mod r, so a^g ≡ 1 mod r for
  g = gcd(n − 1, r − 1) (`pow_gcd_mod_eq_one`, along Euclid's algorithm).
  Write n − 1 = g · h. A listed prime q cannot divide h: else g divides
  (n − 1)/q, so a^((n−1)/q) ≡ 1 mod r and r divides both n and
  a^((n−1)/q) mod n + n − 1, whose gcd is 1. So F, a product of powers of the
  listed q, is coprime to h, and F ∣ g · h gives F ∣ g ∣ r − 1. Hence r > F
  and r · r > F · F > n. A number all of whose prime factors exceed its square
  root is prime (`isPrime_of_factors_large`). No valuations are needed, and a
  factor listed twice is harmless.

  The recursion runs through the nested `List (Nat × Nat × PrimeCert)`, so
  `checkPrime` is mutual with `checkFactors` (the per-factor checks), both by
  structural recursion; `powMod` is structural on a fuel argument (e + 1,
  more than the number of halvings it takes e to reach 0) and `trialAux` on
  a fuel of 256.
-/
import GoFips140Lean.Spec.Prime

set_option autoImplicit false

namespace Go.Spec

/-! ## Modular exponentiation -/

/-- `powModAux n fuel b e = b ^ e % n` when `e < fuel`: square-and-multiply,
    halving `e` each step. -/
def powModAux (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % n
  | fuel + 1, b, e =>
    if e == 0 then 1 % n
    else if e % 2 == 1 then b * powModAux n fuel (b * b % n) (e / 2) % n
    else powModAux n fuel (b * b % n) (e / 2)

/-- `a ^ e % n`, by recursion on the bits of `e`. -/
def powMod (a e n : Nat) : Nat := powModAux n (e + 1) a e

theorem powModAux_eq (n : Nat) : ∀ fuel b e, e < fuel → powModAux n fuel b e = b ^ e % n
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, b, e, h => by
    rw [powModAux]
    split
    · next he =>
      simp only [beq_iff_eq] at he
      subst he
      simp
    · next he =>
      simp only [beq_iff_eq] at he
      have ih := powModAux_eq n fuel (b * b % n) (e / 2) (by omega)
      have hsq : (b * b % n) ^ (e / 2) % n = b ^ (2 * (e / 2)) % n := by
        rw [← Nat.pow_mod, Nat.pow_mul, Nat.pow_two]
      split
      · next ho =>
        simp only [beq_iff_eq] at ho
        rw [ih, hsq, Nat.mul_mod_mod, ← Nat.pow_succ']
        congr 2
        omega
      · next ho =>
        simp only [beq_iff_eq] at ho
        rw [ih, hsq, show 2 * (e / 2) = e by omega]

theorem powMod_eq (a e n : Nat) : powMod a e n = a ^ e % n :=
  powModAux_eq n (e + 1) a e (Nat.lt_succ_self e)

/-! ## Trial division -/

/-- No `m` with `d ≤ m` and `m * m ≤ n` divides `n`; `false` when the fuel
    runs out. -/
def trialAux (n : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, d => n < d * d || (n % d != 0 && trialAux n fuel (d + 1))

/-- `n` is a prime below 2^16, by trial division up to √n. -/
def checkSmall (n : Nat) : Bool := 2 ≤ n && n < 65536 && trialAux n 256 2

theorem trialAux_sound (n : Nat) :
    ∀ fuel d, trialAux n fuel d = true → ∀ m, d ≤ m → m * m ≤ n → n % m ≠ 0
  | 0, _, h => by simp [trialAux] at h
  | fuel + 1, d, h => by
    intro m hdm hmm
    simp only [trialAux, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have := Nat.mul_le_mul hdm hdm
      omega
    · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact h1
      · exact trialAux_sound n fuel (d + 1) h2 m hlt hmm

/-! ## Primes from the absence of small factors -/

/-- `n ≥ 2` with no divisor `m ≥ 2` with `m * m ≤ n` is prime. -/
theorem isPrime_of_no_small_dvd {n : Nat} (h2 : 2 ≤ n)
    (h : ∀ m, 2 ≤ m → m * m ≤ n → ¬ m ∣ n) : IsPrime n := by
  refine ⟨h2, fun d hd => ?_⟩
  obtain ⟨e, he⟩ := hd
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  by_cases he1 : e = 1
  · subst he1
    rw [Nat.mul_one] at he
    exact Or.inr he.symm
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [Nat.zero_mul] at he
    omega
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [Nat.mul_zero] at he
    omega
  exfalso
  rcases Nat.le_total d e with hde | hed
  · exact h d (by omega) (by rw [he]; exact Nat.mul_le_mul_left d hde) ⟨e, he⟩
  · exact h e (by omega) (by rw [he]; exact Nat.mul_le_mul_right e hed)
      ⟨d, by rw [he, Nat.mul_comm]⟩

/-- Every `m ≥ 2` has a prime factor. -/
theorem exists_prime_dvd (m : Nat) (hm : 2 ≤ m) : ∃ r, IsPrime r ∧ r ∣ m := by
  by_cases hp : IsPrime m
  · exact ⟨m, hp, Nat.dvd_refl m⟩
  · have hex : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
      apply Classical.byContradiction
      intro hc
      apply hp
      refine ⟨hm, fun d hd => ?_⟩
      by_cases h1 : d = 1
      · exact Or.inl h1
      by_cases h2 : d = m
      · exact Or.inr h2
      exact absurd ⟨d, hd, h1, h2⟩ hc
    obtain ⟨d, hd, h1, h2⟩ := hex
    have hd0 : d ≠ 0 := by
      rintro rfl
      have := Nat.eq_zero_of_zero_dvd hd
      omega
    have hle := Nat.le_of_dvd (by omega) hd
    have hlt : d < m := by omega
    obtain ⟨r, hr, hrd⟩ := exists_prime_dvd d (by omega)
    exact ⟨r, hr, Nat.dvd_trans hrd hd⟩
termination_by m

/-- `n ≥ 2` whose prime factors all exceed its square root is prime. -/
theorem isPrime_of_factors_large {n : Nat} (h2 : 2 ≤ n)
    (h : ∀ r, IsPrime r → r ∣ n → n < r * r) : IsPrime n :=
  isPrime_of_no_small_dvd h2 fun m hm hmm hdvd => by
    obtain ⟨r, hr, hrm⟩ := exists_prime_dvd m hm
    have hle : r ≤ m := Nat.le_of_dvd (by omega) hrm
    have h1 := h r hr (Nat.dvd_trans hrm hdvd)
    have h2 := Nat.mul_le_mul hle hle
    omega

theorem checkSmall_sound {n : Nat} (h : checkSmall n = true) : IsPrime n := by
  simp only [checkSmall, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, _⟩, ht⟩ := h
  exact isPrime_of_no_small_dvd h2 fun m hm hmm hdvd =>
    trialAux_sound n 256 2 ht m hm hmm (Nat.mod_eq_zero_of_dvd hdvd)

/-! ## Fermat over Nat -/

/-- The bridge from `Fp r` to Nat: powers of a residue are powers mod r. -/
theorem Fp.val_pow_ofNat {r : Nat} [NeZero r] (x : Nat) :
    ∀ e : Nat, ((Fin.ofNat r x : Fp r) ^ e).val = x ^ e % r
  | 0 => by
    rw [Lean.Grind.Semiring.pow_zero]
    rfl
  | e + 1 => by
    rw [Lean.Grind.Semiring.pow_succ, Fin.val_mul, Fp.val_pow_ofNat x e, Fin.val_ofNat,
      ← Nat.mul_mod, Nat.pow_succ]

/-- Fermat's little theorem over Nat. -/
theorem pow_sub_one_mod {r a : Nat} (hr : IsPrime r) (ha : a % r ≠ 0) :
    a ^ (r - 1) % r = 1 := by
  haveI := hr.neZero
  have hne : (Fin.ofNat r a : Fp r) ≠ 0 := by
    intro h0
    apply ha
    have := congrArg Fin.val h0
    rwa [Fin.val_ofNat, Fin.val_zero] at this
  have h := congrArg Fin.val (Fp.pow_card_sub_one hr _ hne)
  rw [Fp.val_pow_ofNat] at h
  rw [h]
  show 1 % r = 1
  exact Nat.mod_eq_of_lt (by have := hr.1; omega)

/-- If a^x ≡ 1 and a^y ≡ 1 mod r then a^gcd(x, y) ≡ 1. -/
theorem pow_gcd_mod_eq_one {a r : Nat} (hr : 1 < r) :
    ∀ x y, a ^ x % r = 1 → a ^ y % r = 1 → a ^ Nat.gcd x y % r = 1 := by
  intro x y
  induction x, y using Nat.gcd.induction with
  | H0 y =>
    intro _ hy
    rwa [Nat.gcd_zero_left]
  | H1 x y _ ih =>
    intro hx1 hy1
    rw [Nat.gcd_rec]
    apply ih _ hx1
    have hy : a ^ y = (a ^ x) ^ (y / x) * a ^ (y % x) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
    rw [hy, Nat.mul_mod, Nat.pow_mod (a ^ x), hx1, Nat.one_pow, Nat.mod_eq_of_lt hr,
      Nat.one_mul, Nat.mod_mod] at hy1
    exact hy1

theorem pow_mod_one_of_dvd {a r g x : Nat} (hr : 1 < r) (hg : a ^ g % r = 1) (hd : g ∣ x) :
    a ^ x % r = 1 := by
  obtain ⟨t, rfl⟩ := hd
  rw [Nat.pow_mul, Nat.pow_mod, hg, Nat.one_pow, Nat.mod_eq_of_lt hr]

/-! ## Certificates -/

/-- A primality certificate: `small n` (trial division, n < 2^16), or
    `pock n a fs` with witness `a` and factor entries `(q, k, cert of q)`,
    meaning qᵏ divides n − 1. -/
inductive PrimeCert where
  | small (n : Nat)
  | pock (n a : Nat) (fs : List (Nat × Nat × PrimeCert))

/-- The number a certificate is about. -/
def PrimeCert.n : PrimeCert → Nat
  | .small n => n
  | .pock n _ _ => n

/-- F = ∏ qᵏ over the factor entries. -/
def factorProd : List (Nat × Nat × PrimeCert) → Nat
  | [] => 1
  | (q, k, _) :: rest => q ^ k * factorProd rest

/-- The Pocklington condition for one factor `q`:
    gcd(a^((n−1)/q) mod n + n − 1, n) = 1. -/
def pockWitness (n a q : Nat) : Bool :=
  Nat.gcd (powMod a ((n - 1) / q) n + n - 1) n == 1

mutual
/-- The certificate checker. -/
def checkPrime : PrimeCert → Bool
  | .small n => checkSmall n
  | .pock n a fs =>
    checkFactors n a fs && 2 ≤ n && (n - 1) % factorProd fs == 0 &&
      n < factorProd fs * factorProd fs && powMod a (n - 1) n == 1

/-- The per-factor checks of `checkPrime (.pock n a fs)`: each entry's
    certificate checks and names its `q`, and `pockWitness n a q` holds. -/
def checkFactors (n a : Nat) : List (Nat × Nat × PrimeCert) → Bool
  | [] => true
  | (q, _, c) :: rest =>
    checkPrime c && c.n == q && pockWitness n a q && checkFactors n a rest
end

/-! ## Soundness -/

theorem coprime_factorProd {h : Nat} :
    ∀ fs : List (Nat × Nat × PrimeCert), (∀ p ∈ fs, Nat.Coprime p.1 h) →
      Nat.Coprime (factorProd fs) h
  | [], _ => Nat.coprime_one_left h
  | (q, k, c) :: rest, H => by
    rw [factorProd]
    exact Nat.Coprime.mul_left (Nat.Coprime.pow_left k (H (q, k, c) (by simp)))
      (coprime_factorProd rest fun p hp => H p (by simp [hp]))

/-- Pocklington's theorem, for the factor list of a certificate. -/
theorem pocklington {n a : Nat} (fs : List (Nat × Nat × PrimeCert)) (hn : 2 ≤ n)
    (hF : factorProd fs ∣ n - 1) (hFF : n < factorProd fs * factorProd fs)
    (ha : a ^ (n - 1) % n = 1)
    (hq : ∀ p ∈ fs, IsPrime p.1 ∧ Nat.gcd (a ^ ((n - 1) / p.1) % n + n - 1) n = 1) :
    IsPrime n := by
  apply isPrime_of_factors_large hn
  intro r hr hrn
  have hr1 : 1 < r := hr.1
  have han : a ^ (n - 1) % r = 1 := by
    rw [← Nat.mod_mod_of_dvd (a ^ (n - 1)) hrn, ha, Nat.mod_eq_of_lt hr1]
  have har : a % r ≠ 0 := by
    intro h0
    have hdiv : r ∣ a ^ (n - 1) := by
      rw [show n - 1 = (n - 2) + 1 by omega, Nat.pow_succ]
      exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_mul_left a _)
    rw [Nat.mod_eq_zero_of_dvd hdiv] at han
    exact absurd han Nat.zero_ne_one
  have hfr := pow_sub_one_mod hr har
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd (n - 1) (r - 1) := ⟨_, rfl⟩
  have hag : a ^ g % r = 1 := by
    rw [hg]
    exact pow_gcd_mod_eq_one hr1 _ _ han hfr
  have hgr : g ∣ r - 1 := by
    rw [hg]
    exact Nat.gcd_dvd_right _ _
  obtain ⟨h, hh⟩ : g ∣ n - 1 := by
    rw [hg]
    exact Nat.gcd_dvd_left _ _
  have hcop : ∀ p ∈ fs, Nat.Coprime p.1 h := by
    intro p hp
    obtain ⟨hqp, hgcd⟩ := hq p hp
    rcases hqp.2 _ (Nat.gcd_dvd_left p.1 h) with h1 | h1
    · exact h1
    · exfalso
      have hqh : p.1 ∣ h := by
        have := Nat.gcd_dvd_right p.1 h
        rwa [h1] at this
      obtain ⟨t, ht⟩ := hqh
      have hq0 : 0 < p.1 := by have := hqp.1; omega
      have hdiv : (n - 1) / p.1 = g * t := by
        rw [hh, ht, Nat.mul_left_comm, Nat.mul_div_cancel_left _ hq0]
      have h1' : a ^ ((n - 1) / p.1) % r = 1 := pow_mod_one_of_dvd hr1 hag ⟨t, hdiv⟩
      have hrx : r ∣ a ^ ((n - 1) / p.1) % n + n - 1 := by
        have hxr : a ^ ((n - 1) / p.1) % n % r = 1 := by
          rw [Nat.mod_mod_of_dvd _ hrn, h1']
        generalize a ^ ((n - 1) / p.1) % n = x at hxr ⊢
        obtain ⟨s, hs⟩ := hrn
        refine ⟨x / r + s, ?_⟩
        have := Nat.div_add_mod x r
        rw [Nat.mul_add]
        omega
      have hr1' : r ∣ 1 := by
        have := Nat.dvd_gcd hrx hrn
        rwa [hgcd] at this
      have := Nat.le_of_dvd (by omega) hr1'
      omega
  have hFg : factorProd fs ∣ g := by
    apply Nat.Coprime.dvd_of_dvd_mul_right (coprime_factorProd fs hcop)
    rw [← hh]
    exact hF
  have hFr : factorProd fs ≤ r - 1 := Nat.le_of_dvd (by omega) (Nat.dvd_trans hFg hgr)
  have hFr' : factorProd fs ≤ r := Nat.le_trans hFr (Nat.sub_le r 1)
  have := Nat.mul_le_mul hFr' hFr'
  omega

mutual
/-- A certificate that checks proves its number prime. -/
theorem checkPrime_sound : (c : PrimeCert) → checkPrime c = true → IsPrime c.n
  | .small n, h => by
    rw [checkPrime] at h
    exact checkSmall_sound h
  | .pock n a fs, h => by
    rw [checkPrime] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hfs, hn⟩, hF⟩, hFF⟩, ha⟩ := h
    have hq := checkFactors_sound n a fs hfs
    rw [powMod_eq] at ha
    refine pocklington fs hn (Nat.dvd_of_mod_eq_zero hF) hFF ha fun p hp => ?_
    obtain ⟨h1, h2⟩ := hq p hp
    refine ⟨h1, ?_⟩
    unfold pockWitness at h2
    rw [powMod_eq] at h2
    exact beq_iff_eq.mp h2

/-- The per-factor checks give a prime `q` satisfying the Pocklington
    condition, for every entry. -/
theorem checkFactors_sound (n a : Nat) :
    (fs : List (Nat × Nat × PrimeCert)) → checkFactors n a fs = true →
      ∀ p ∈ fs, IsPrime p.1 ∧ pockWitness n a p.1 = true
  | [], _ => fun _ hp => absurd hp List.not_mem_nil
  | (q, k, c) :: rest, h => by
    rw [checkFactors] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hc, hcn⟩, hw⟩, hrest⟩ := h
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · refine ⟨?_, hw⟩
      show IsPrime q
      rw [← hcn]
      exact checkPrime_sound c hc
    · exact checkFactors_sound n a rest hrest p hp
end

/-! ## Guards and examples -/

-- powMod against `^` and `%`, including e = 0 and n = 1.
#guard (List.range 40).all fun e => powMod 7 e 13 == 7 ^ e % 13
#guard (List.range 40).all fun e => powMod 10 e 1000 == 10 ^ e % 1000
#guard powMod 5 0 1 == 0
#guard powMod 3 65536 65537 == 1
#guard powMod 37 (2 ^ 61 - 2) (2 ^ 61 - 1) == 1

-- Trial division: the largest prime below 2^16 is accepted; 2^16 + 1 is too
-- large for `small` though prime; composites are rejected.
#guard checkSmall 2 && checkSmall 3 && checkSmall 65521
#guard !checkSmall 0 && !checkSmall 1 && !checkSmall 4 && !checkSmall 65535
#guard !checkSmall 65537
#guard (List.range 200).all fun n =>
  checkSmall n == (2 ≤ n && (List.range n).all fun d => d < 2 || n % d != 0)

/-- 65537 = 2^16 + 1, with witness 3. -/
def cert65537 : PrimeCert := .pock 65537 3 [(2, 16, .small 2)]

/-- 166667, with 166666 = 2 · 167 · 499. -/
def cert166667 : PrimeCert :=
  .pock 166667 2 [(2, 1, .small 2), (167, 1, .small 167), (499, 1, .small 499)]

/-- 1000003, with 1000002 = 2 · 3 · 166667; a two-level certificate. -/
def cert1000003 : PrimeCert :=
  .pock 1000003 2 [(2, 1, .small 2), (3, 1, .small 3), (166667, 1, cert166667)]

/-- 2^61 − 1, with 2^61 − 2 = 2 · 3² · 5² · 7 · 11 · 13 · 31 · 41 · 61 · 151 · 331 · 1321. -/
def certM61 : PrimeCert :=
  .pock 2305843009213693951 37
    [(2, 1, .small 2), (3, 2, .small 3), (5, 2, .small 5), (7, 1, .small 7),
     (11, 1, .small 11), (13, 1, .small 13), (31, 1, .small 31), (41, 1, .small 41),
     (61, 1, .small 61), (151, 1, .small 151), (331, 1, .small 331),
     (1321, 1, .small 1321)]

#guard checkPrime cert65537
#guard checkPrime cert166667
#guard checkPrime cert1000003
#guard certM61.n == 2 ^ 61 - 1

-- Rejected: F · F ≤ n (2^61 − 1 with only 2 · 3² · 5² = 450 listed; the
-- witness and the listed factors are otherwise right).
#guard checkPrime (.pock 2305843009213693951 37 [(2, 1, .small 2), (3, 2, .small 3),
  (5, 2, .small 5)]) == false
#guard checkFactors 2305843009213693951 37 [(2, 1, .small 2), (3, 2, .small 3),
  (5, 2, .small 5)]
-- Rejected: a wrong witness (2 has order 32 mod 65537).
#guard checkPrime (.pock 65537 2 [(2, 16, .small 2)]) == false
-- Rejected: the composite 1000001 = 101 · 9901 with a forged certificate
-- (1000000 = 2^6 · 5^6, so F · F > n; Fermat fails).
#guard checkPrime (.pock 1000001 3 [(2, 6, .small 2), (5, 6, .small 5)]) == false
#guard checkPrime (.pock 1000001 2 [(2, 6, .small 2), (5, 6, .small 5)]) == false
-- Rejected: a factor certificate about a different number than its q.
#guard checkPrime (.pock 65537 3 [(2, 16, .small 3)]) == false
-- Rejected: one exponent too high (F = 2^17 does not divide 65536).
#guard checkPrime (.pock 65537 3 [(2, 17, .small 2)]) == false
-- Rejected: a sub-certificate that fails (its witness 3 is a square mod 166667).
#guard checkPrime (.pock 1000003 2 [(2, 1, .small 2), (3, 1, .small 3),
  (166667, 1, .pock 166667 3 [(2, 1, .small 2), (167, 1, .small 167),
    (499, 1, .small 499)])]) == false
-- Rejected: the Carmichael number 561 = 3 · 11 · 17 with base 2. It passes
-- the Fermat condition and F · F > n (560 = 2^4 · 5 · 7, all listed), and
-- fails only the gcd condition (gcd(2^280 − 1, 561) = 561).
#guard powMod 2 560 561 == 1
#guard 561 < 560 * 560 && 560 % 560 == 0
#guard !pockWitness 561 2 2 && !pockWitness 561 2 5 && !pockWitness 561 2 7
#guard checkPrime (.pock 561 2 [(2, 4, .small 2), (5, 1, .small 5), (7, 1, .small 7)]) == false
-- Rejected: n < 2.
#guard checkPrime (.pock 0 1 []) == false
#guard checkPrime (.pock 1 1 []) == false

#guard checkPrime certM61

theorem certM61_check : checkPrime certM61 = true := by decide +kernel

/-- 2^61 − 1 is prime. -/
theorem isPrime_mersenne61 : IsPrime (2 ^ 61 - 1) :=
  checkPrime_sound certM61 certM61_check

end Go.Spec
