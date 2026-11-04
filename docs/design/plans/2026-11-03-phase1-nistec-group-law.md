# The nistec complete formulas against affine addition: implementation plan

> Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Prove that Algorithms 4, 5 and 6 of eprint 2015/1060 agree with chord-and-tangent addition for on-curve points over any prime p > 3 whose cubic has no root, certify those field facts for P-224/256/384/521 in the kernel, and chain the result to Go's `Add`, `Double` and P-256's `AddAffine`.

**Architecture:** Generic number theory (`Spec/Prime`, `Spec/Pocklington`, `Spec/NoRoot`) and curve definitions (`Spec/Weierstrass`) feed the generic theorems (`Spec/RCBGroup`). An untrusted generator writes per-curve certificates (`Generated/Certs`), which the kernel checks in `Gate/Group`, where the existing point theorems are combined with the generic ones.

**Tech Stack:** Lean 4.35.0 core (no Mathlib), Lake, Python 3 generator, zsh tools.

**Spec:** docs/design/specs/2026-11-03-phase1-nistec-group-law-design.md

## Global Constraints

- Proofs are kernel-only: no `bv_decide`, no `native_decide`, no new axioms, no `sorry`; `ALLOW_NATIVE` in tools/check-axioms.sh stays empty.
- Every `decide`/`kernel_rfl` is preceded by a concrete `#guard` of the same claim; guards run first.
- Every new kernel check: peak under 4 GB and under 60 s, measured before commit.
- Every `lake`/`lean` run goes through `/tmp/wd.sh LOG zsh -c '…'`; one job at a time, never `-j`; build modules by name; never the whole library cold. Never run a deliberately false `decide`/`kernel_rfl` without `lake env lean -M 6000`.
- `set_option autoImplicit false` in every new Lean file.
- Never put `Element.Invert`, a table `FromP3`, or any `Sqrt`/`SqrtCandidate` under `decide +kernel`.
- New definitions live in namespace `Go.Spec` (Spec files) or `Go.Gate.Group` (Gate file); existing statements do not change.
- Tracked files and commit messages follow the wording rules for files shared with co-workers; no commit trailers.
- Each new theorem is listed in tools/check-axioms.sh; each new module is imported by `GoFips140Lean.lean`.

## Review Focus

1. The point at infinity as an input (Z = 0, on the curve): the formulas must give the other input back up to scaling — pinned by the `inf_left`/`inf_right` cases in Task 4 and the p = 11 exhaustive guards in Task 3.
2. P + (−P) and doubling a point with y = 0: the first must give the identity, the second must be ruled out by `NoRoot`, not silently mishandled — pinned by Task 1's `neg_case` and Task 4.
3. Projective inputs with Z ≠ 1 (Go's points are never normalised): the result must not depend on the representative — pinned by the scaling lemma in Task 3 and guards with Z ≠ 1 in Tasks 3 and 8.
4. A certificate that is almost right (one factor short, one coefficient off): the checker must reject it — pinned by the negative `#guard`s in Tasks 5 and 6 and the planted bugs in Task 9.
5. `AddAffine` with `inf = 1`: the corollary must keep today's behaviour (result is the projective input) — pinned in Task 8.

---

### Task 1: The hardest algebra first (spike gate)

**Files:**
- Create: `GoFips140Lean/Spec/RCBGroup.lean` (first section only)
- Modify: `GoFips140Lean.lean`, `tools/check-axioms.sh`

**Interfaces:**
- Consumes: `rcbAdd`, `rcbAdd_closed` (Spec/RCB.lean), `Fp`, `Proj` (Spec/Fp.lean).
- Produces, in `Go.Spec`, all over `Fp p` with `[NeZero p]`, affine inputs written as `Proj.mk x y 1`, curve hypotheses `h₁ : y₁*y₁ = x₁*x₁*x₁ - 3*x₁ + b`, `h₂` likewise:
  - `theorem chord_x` : `(rcbAdd b P Q).x * (x₂ - x₁)^2 = ((y₂ - y₁)^2 - (x₁ + x₂) * (x₂ - x₁)^2) * (rcbAdd b P Q).z`
  - `theorem chord_y` : the Y analogue, `(rcbAdd b P Q).y * (x₂ - x₁)^3 = (…) * (rcbAdd b P Q).z`, with `y₃ = λ(x₁ − x₃) − y₁` cleared by `(x₂ − x₁)^3`.
  - `theorem tangent_x`, `theorem tangent_y` : the same for Q = P with `λ = (3x₁² − 3)/(2y₁)` cleared by powers of `2y₁`.
  - `theorem neg_case` : for `x₂ = x₁`, `y₂ = -y₁`: `(rcbAdd b P Q).z = 0 ∧ (rcbAdd b P Q).x = 0`, and `(rcbAdd b P Q).y` equals an explicit polynomial that is non-zero when `y₁ ≠ 0` or the cubic has no root.
  - `theorem affine_triple_ne_zero` : under `hdom : ∀ u v : Fp p, u * v = 0 → u = 0 ∨ v = 0`, `hnr : ∀ x : Fp p, x*x*x - 3*x + b ≠ 0`, `h3 : (3 : Fp p) ≠ 0`, `h2 : (2 : Fp p) ≠ 0`: the output triple of `rcbAdd` on two affine on-curve points is not `(0, 0, 0)`. The implementer finds the argument (a polynomial combination of X₃, Y₃, Z₃ equal to a product of factors each non-zero under the hypotheses) and records it in the file header.

- [ ] **Step 1:** Add `#guard`s for each identity at p = 11, b = 1 on several on-curve pairs (enumerate on-curve points in the guard).
- [ ] **Step 2:** `/tmp/wd.sh /tmp/g1-LOG zsh -c 'lake build GoFips140Lean.Spec.RCBGroup'` — expect failure on missing names.
- [ ] **Step 3:** Prove `chord_y` first by `grind` with `h₁ h₂` as hypotheses; record time and peak. If over 60 s or 4 GB, use the fallback: compute multipliers cᵢ offline (a pure-Python polynomial reduction in the report, not committed) and prove `goal_lhs - goal_rhs = c₁ * (h₁ difference) + c₂ * (h₂ difference)` by `grind` as a ring identity.
- [ ] **Step 4:** Prove the remaining identities and `affine_triple_ne_zero` the same way.
  **Gate:** if `affine_triple_ne_zero` cannot be proved, or any identity stays over budget with the fallback, stop, write the measurements and the obstacle to the report, and report BLOCKED.
- [ ] **Step 5:** List the names in tools/check-axioms.sh; build alone; record per-theorem time and peak.
- [ ] **Step 6:** Commit: `git commit -m "Spec: the chord, tangent and non-vanishing identities of complete addition"`

### Task 2: Primes, Fermat and inverses

**Files:**
- Create: `GoFips140Lean/Spec/Prime.lean`
- Modify: `GoFips140Lean.lean`, `tools/check-axioms.sh`

**Interfaces:**
- Produces, in `Go.Spec`:
  - `def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p`
  - `theorem IsPrime.neZero : IsPrime p → NeZero p` (also as an instance-producing `def` the later files can use)
  - `theorem IsPrime.dvd_mul : IsPrime p → p ∣ a * b → p ∣ a ∨ p ∣ b`
  - `theorem Fp.pow_card_sub_one (hp : IsPrime p) (a : Fp p) (ha : a ≠ 0) : a ^ (p - 1) = 1` (Fermat)
  - `theorem Fp.pow_card (hp : IsPrime p) (a : Fp p) : a ^ p = a`
  - `def Fp.inv (a : Fp p) : Fp p := a ^ (p - 2)`; `theorem Fp.mul_inv (hp : IsPrime p) (ha : a ≠ 0) : a * Fp.inv a = 1`
  - `theorem Fp.mul_eq_zero (hp : IsPrime p) : a * b = 0 → a = 0 ∨ b = 0`
  - `theorem Fp.two_ne_zero`, `Fp.three_ne_zero` : for `IsPrime p` and `3 < p`.

- [ ] **Step 1:** `#guard`s: `Fp.inv` times its argument is 1 for every non-zero element of `Fp 11` and `Fp 13`; `(5 : Fp 11)^10 = 1`.
- [ ] **Step 2:** Build; expect failure on missing names.
- [ ] **Step 3:** Prove `IsPrime.dvd_mul` from core's `Nat.gcd`/`Nat.Coprime` lemmas; prove Fermat by the binomial route ((a + 1)^p = a^p + 1 mod p, since p divides each inner binomial coefficient) or by the permutation route (multiplication by a permutes the non-zero residues); implementer's choice, recorded in the header.
- [ ] **Step 4:** Prove the rest; build alone; list names; record times.
- [ ] **Step 5:** Commit: `git commit -m "Spec: primes, Fermat's little theorem and inverses mod p"`

### Task 3: Curve definitions, scaling, and small-prime guards

**Files:**
- Create: `GoFips140Lean/Spec/Weierstrass.lean`
- Modify: `GoFips140Lean.lean`, `tools/check-axioms.sh`

**Interfaces:**
- Consumes: Task 2's `IsPrime`, `Fp.inv`, `Fp.mul_inv`, `Fp.mul_eq_zero`.
- Produces, in `Go.Spec`, exactly the spec's definitions: `OnCurve`, `ProjOnCurve`, `NoRoot`, `Aff`, `affNeg`, `affAdd (b : Fp p) : Aff p → Aff p → Aff p`, `toAff : Proj p → Aff p`; plus
  - `def Proj.smul (k : Fp p) (P : Proj p) : Proj p` and `theorem toAff_smul (hp : IsPrime p) (hk : k ≠ 0) : toAff (P.smul k) = toAff P`
  - `theorem ProjOnCurve.z_eq_zero (hp : IsPrime p) : ProjOnCurve b P → P.z = 0 → P.x = 0 ∧ P.y ≠ 0`
  - `theorem ProjOnCurve.toAff_onCurve` : a `ProjOnCurve` point with `z ≠ 0` maps to `some (x, y)` with `OnCurve b x y`.

- [ ] **Step 1:** `#guard`s at p = 11, b = 1 (its cubic has no root): `NoRoot` holds (by enumeration), `affAdd` is commutative and has `none` as identity over all on-curve points, `affAdd P (affNeg P) = none`, and `toAff (P.smul k) = toAff P` for every non-zero k on a few points with z ≠ 1.
- [ ] **Step 2:** Build; expect failure.
- [ ] **Step 3:** Write the definitions and prove the three lemmas.
- [ ] **Step 4:** Build alone; list names; commit: `git commit -m "Spec: short Weierstrass curves with a = -3, affine addition and the map from projective points"`

### Task 4: The generic theorems

**Files:**
- Modify: `GoFips140Lean/Spec/RCBGroup.lean`, `tools/check-axioms.sh`

**Interfaces:**
- Consumes: Task 1's identities, Task 2, Task 3.
- Produces, in `Go.Spec`, each with hypotheses `(hp : IsPrime p) (h3 : 3 < p) (hnr : NoRoot p b) (hP : ProjOnCurve b P)` and, where used, `(hQ : ProjOnCurve b Q)` or `(hxy : OnCurve b x y)`:
  - `rcbAdd_onCurve`, `rcbAdd_aff`
  - `rcbDouble_onCurve`, `rcbDouble_aff` (target `affAdd b (toAff P) (toAff P)`)
  - `rcbAddMixed_onCurve`, `rcbAddMixed_aff` (second argument `some (x, y)`)
  - helpers `rcbAdd_smul : rcbAdd b (P.smul k) (Q.smul m) = (rcbAdd b P Q).smul (k^2 * m^2)` and the analogues for doubling (`k^4`) and mixed (`k^2`), proved from the closed forms.

- [ ] **Step 1:** `#guard`s at p = 11, b = 1: `toAff (rcbAdd 1 P Q) = affAdd 1 (toAff P) (toAff Q)` and `ProjOnCurve` of the result for all pairs of on-curve projective points with z ∈ {0 (the identity), 1, 2, 7}; the same for `rcbDouble` and `rcbAddMixed`.
- [ ] **Step 2:** Build; expect failure.
- [ ] **Step 3:** Prove the scaling helpers, then the cases: either input the identity (`inf_left`, `inf_right`), x₁ ≠ x₂, x₁ = x₂ with y₂ = −y₁, x₁ = x₂ with y₂ = y₁ (which forces y₁ ≠ 0 by `hnr`), using Task 1 with `hdom := Fp.mul_eq_zero hp`.
- [ ] **Step 4:** Build alone; record times; list names; commit: `git commit -m "Spec: complete addition agrees with affine addition on the curve"`

### Task 5: Pocklington certificates

**Files:**
- Create: `GoFips140Lean/Spec/Pocklington.lean`
- Modify: `GoFips140Lean.lean`, `tools/check-axioms.sh`

**Interfaces:**
- Consumes: Task 2's `IsPrime`, Fermat.
- Produces, in `Go.Spec`:
  - `def powMod (a e n : Nat) : Nat` by recursion on the bits of `e`, and `theorem powMod_eq : powMod a e n = a ^ e % n`.
  - `inductive PrimeCert | small (n : Nat) | pock (n a : Nat) (fs : List (Nat × Nat × PrimeCert))` — each factor entry is `(q, k, cert of q)`, meaning qᵏ divides n − 1; `small n` is checked by trial division and accepted only for `n < 2^16`.
  - `def PrimeCert.n : PrimeCert → Nat`, `def checkPrime : PrimeCert → Bool`, `theorem checkPrime_sound : checkPrime c = true → IsPrime c.n`.
  - `checkPrime (.pock n a fs)` requires: every factor's own certificate checks and names q; F = ∏ qᵏ divides n − 1; F * F > n; `powMod a (n-1) n = 1`; `Nat.gcd (powMod a ((n-1)/q) n + n - 1) n = 1` for each q.

- [ ] **Step 1:** `#guard`s: `checkPrime` accepts certificates for 65537, 1000003 and 2^61 − 1 (hand-written), and rejects: a certificate with F * F ≤ n, a wrong witness, and a composite n (for example 1000001) with a forged certificate.
- [ ] **Step 2:** Build; expect failure.
- [ ] **Step 3:** Prove `powMod_eq`, then Pocklington: for a prime factor r of n, the order of a mod r is divisible by each qᵏ, so F divides r − 1 and r > √n; hence n has no factor in (1, n).
- [ ] **Step 4:** One `decide` on `checkPrime c = true` for 2^61 − 1, after its guard; record time and peak.
- [ ] **Step 5:** Build alone; list names; commit: `git commit -m "Spec: Pocklington primality certificates, checked in the kernel"`

### Task 6: No-root certificates

**Files:**
- Create: `GoFips140Lean/Spec/NoRoot.lean`
- Modify: `GoFips140Lean.lean`, `tools/check-axioms.sh`

**Interfaces:**
- Consumes: Task 2's Fermat (`Fp.pow_card`), Task 3's `NoRoot`.
- Produces, in `Go.Spec`:
  - `structure Quad where c0 c1 c2 : Nat` (a residue mod f = x³ − 3x + b, degree ≤ 2, coefficients below p); `def Quad.mul (p b : Nat) : Quad → Quad → Quad`; `def Quad.pow (p b : Nat) (q : Quad) (e : Nat) : Quad` by bits.
  - `theorem Quad.eval_mul`, `Quad.eval_pow` : at r with `r^3 - 3r + b = 0` in `Fp p`, evaluation respects `mul` and `pow`.
  - `structure RootCert where a0 a1 b0 b1 b2 c : Nat` — A = a1·x + a0, B = b2·x² + b1·x + b0, constant c.
  - `def checkNoRoot (p b : Nat) (cert : RootCert) : Bool` — computes g = x^p mod f via `Quad.pow`, h = g − x, and checks `A·h + B·f = c` coefficient by coefficient mod p with `c % p ≠ 0`.
  - `theorem checkNoRoot_sound (hp : IsPrime p) : checkNoRoot p b cert = true → NoRoot p (b : Fp p)`.

- [ ] **Step 1:** `#guard`s: a certificate for p = 11, b = 1 is accepted; it is rejected after changing b to 2 (whose cubic has the root 1 mod 11 — confirm in the guard) and after adding 1 to `a0`.
- [ ] **Step 2:** Build; expect failure.
- [ ] **Step 3:** Implement and prove. Note: if g = x then f splits and no certificate exists; the checker simply fails.
- [ ] **Step 4:** Build alone; list names; commit: `git commit -m "Spec: certificates that a cubic has no root mod p"`

### Task 7: Generator, certificates, per-curve facts

**Files:**
- Create: `tools/gen-certs.py`, `tools/certs/p224.json`, `p256.json`, `p384.json`, `p521.json`, `GoFips140Lean/Generated/Certs.lean`, `GoFips140Lean/Gate/Group.lean` (facts only)
- Modify: `.github/workflows/lean_action_ci.yml` (a `python3 tools/gen-certs.py --check` step beside the others), `GoFips140Lean.lean`, `tools/check-axioms.sh`

**Interfaces:**
- Consumes: Tasks 5 and 6; `c224`, `c256`, `c384`, `c521`, `.p`, `.bF` (Spec/Curve.lean).
- Produces: in `Go.Generated.Certs`, `p224Prime p256Prime p384Prime p521Prime : PrimeCert` and `p224Root … p521Root : RootCert`; in `Go.Gate.Group`, for NNN ∈ {224, 256, 384, 521}: `cNNN_prime : IsPrime cNNN.p`, `cNNN_p_gt_three : 3 < cNNN.p`, `cNNN_noRoot : NoRoot cNNN.p cNNN.bF`.
- Generator modes: `--factor` (offline only; pure-Python trial division plus Pollard rho, writes the JSON with the factors of each p − 1 and of every recursive n − 1 until F² > n or n < 2^16), `--emit` (JSON → Certs.lean, deterministic), `--check` (recomputes every Pocklington and Bezout condition in Python from the JSON and fails if Certs.lean differs from what `--emit` would write). Bezout coefficients come from the extended Euclidean algorithm on h and f over `Fp p`, computed in `--emit`.

- [ ] **Step 1:** Run `--factor` for the four curves (stop after 20 minutes per curve; if one resists, record published factors of p − 1 in its JSON by hand and say so in the report).
- [ ] **Step 2:** `--emit`; then in Gate/Group.lean, a `#guard checkPrime p256Prime` (and the others) before each `decide`, and the same for `checkNoRoot`.
- [ ] **Step 3:** Prove the twelve facts via `checkPrime_sound`/`checkNoRoot_sound`; record time and peak for each `decide`.
- [ ] **Step 4:** `python3 tools/gen-certs.py --check` passes; add it to CI.
- [ ] **Step 5:** Build each module alone; list names; commit: `git commit -m "Primality and no-root certificates for the four NIST primes"`

### Task 8: Go corollaries

**Files:**
- Modify: `GoFips140Lean/Gate/Group.lean`, `Tests/NistecFormulas.lean`, `tools/check-axioms.sh`

**Interfaces:**
- Consumes: Task 4, Task 7, and the existing `Go.Gate.PNNNPoints.add_correct`, `double_correct`, `Go.Gate.P256Points.addAffine_correct`.
- Produces, in `Go.Gate.Group`: `p224_add_aff`, `p224_double_aff`, `p256_add_aff`, `p256_double_aff`, `p256_addAffine_aff`, `p384_add_aff`, `p384_double_aff`, `p521_add_aff`, `p521_double_aff`. Shape (P-256 `Add`): hypotheses `c256.LtP P1`, `c256.LtP P2`, `ProjOnCurve c256.bF (c256.decP P1)`, the same for `P2`; conclusion `∃ R, nCall … "P256Point.Add" … = some […] ∧ c256.LtP R ∧ ProjOnCurve c256.bF (c256.decP R) ∧ toAff (c256.decP R) = affAdd c256.bF (toAff (c256.decP P1)) (toAff (c256.decP P2))`, with the call exactly as in `add_correct`. `p256_addAffine_aff` takes `inf = 0 ∨ inf = 1` and, for `inf = 0`, `OnCurve c256.bF (c256.dec A.x) (c256.dec A.y)`; its conclusion is an `if inf = 1` with today's result on that branch.

- [ ] **Step 1:** In Tests/NistecFormulas.lean, `#guard`s on the P-256 and P-521 known-answer `Add` and `Double` vectors whose inputs are on the curve: `toAff` of the decoded result equals `affAdd` of the decoded inputs, with `Fp.inv` evaluated; include at least one vector whose inputs have Z ≠ 1.
- [ ] **Step 2:** State and prove the nine corollaries (each a few lines: the existing theorem, then the generic one with the Task 7 facts).
- [ ] **Step 3:** Build alone; list names; `lake test`; commit: `git commit -m "nistec Add, Double and AddAffine agree with affine addition on the curve"`

### Task 9: Planted bugs, documentation, full gate

**Files:**
- Modify: `tools/formula-mutations.sh`, `NOTES.md`, `README.md`, `docs/design/specs/2026-11-03-phase1-nistec-group-law-design.md` (status line and any amendments)

- [ ] **Step 1:** Add four planted bugs to tools/formula-mutations.sh, each run with `lake env lean -M 6000` on a file cut off before the false `decide`, each failing at its `#guard`: a wrong Pocklington witness for p256, a factor dropped from p384's certificate so F² < p, b changed in p521's no-root check, and `a0 + 1` in p224's Bezout certificate. All existing bugs still caught.
- [ ] **Step 2:** NOTES: a section "The complete formulas against affine addition" (what is proved, the certificates and how they are checked, measurements); remove "the group law" from the not-proved lists and say plainly that associativity is not proved. README: the status paragraph. Spec: status line and an amendment for anything that departed from it.
- [ ] **Step 3:** Full gate from the warm cache, module by module: `SERIAL_BUILD=1 tools/check-axioms.sh` passes; every generator `--check` CI runs passes; `lake test` passes; the mutation script exits 0 under the 6 GB watchdog copy.
- [ ] **Step 4:** Commit: `git commit -m "Affine addition: planted bugs, NOTES and spec status"`
