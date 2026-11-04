# Phase 1: the nistec complete formulas against affine addition

Date: 2026-11-03
Status: design approved, not yet implemented.

## Why

The nistec point formulas piece proved that `Add`, `Double` and `AddAffine`
of the four curves compute the complete formulas of Renes, Costello and
Batina (eprint 2015/1060, §A.2, Algorithms 4, 5 and 6) on the decoded
inputs. It stopped there: nothing says those formulas add points on the
curve. NOTES names this as the next piece, starting from the closed forms in
Spec/RCB.lean.

This piece proves it. For points on the curve, each algorithm's result is on
the curve, is never the all-zero triple, and represents the chord-and-tangent
sum of the inputs. Chained with the existing point theorems, the Go
functions' results are the affine sums. It gives scalar multiplication,
later, a meaning to build on.

## Decisions

1. **Target: agreement with affine addition, no associativity.** The
   reference is a hand-written chord-and-tangent addition on affine points
   with a point at infinity. The theorems say the formulas agree with it.
   That the affine points form a group (associativity) is not proved here.
2. **Endpoint: through to Go, all four curves.** One generic theorem over
   any prime p > 3 and any b whose cubic has no root, applied to P-224,
   P-256, P-384 and P-521, with corollaries for `Add` and `Double` on all
   four and P-256's `AddAffine`.
3. **Field facts by certificate, kernel-checked.** Primality by Pocklington's
   criterion; "x³ − 3x + b has no root mod p" by powering in the ring mod the
   cubic and a Bezout certificate. Fermat's little theorem and Pocklington's
   criterion are proved from scratch in core Lean. Certificates are data
   produced by an untrusted generator; the kernel checks them.
4. **Core Lean only.** No Mathlib, no `bv_decide`, no `native_decide`, no
   axioms; `ALLOW_NATIVE` stays empty. Every `decide` and `kernel_rfl` is
   preceded by a concrete `#guard` of the same claim.
5. **Budget.** Each kernel check under 4 GB and 60 s, built under the
   watchdog, one module at a time.

## Definitions

Over `Fp p` (Spec/Fp.lean), a = −3:

- `IsPrime p` : `2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p`.
- `OnCurve b x y` : `y * y = x * x * x - 3 * x + b`.
- `ProjOnCurve b P` : `P.y * P.y * P.z = P.x^3 - 3 * P.x * P.z^2 + b * P.z^3`
  and `(P.x, P.y, P.z) ≠ (0, 0, 0)`.
- `NoRoot p b` : `∀ x : Fp p, x * x * x - 3 * x + b ≠ 0`.
- `Aff p` : `Option (Fp p × Fp p)`, `none` the point at infinity.
- `affNeg`, `affAdd b : Aff p → Aff p → Aff p`: `none` is the identity;
  `x₁ = x₂ ∧ y₁ = -y₂` gives `none`; `x₁ = x₂` otherwise uses the tangent
  slope `(3x₁² − 3) / (2y₁)`; `x₁ ≠ x₂` the chord slope
  `(y₂ − y₁) / (x₂ − x₁)`; then `x₃ = λ² − x₁ − x₂`,
  `y₃ = λ(x₁ − x₃) − y₁`.
- `Fp.inv a = a^(p-2)`, with `a * Fp.inv a = 1` for `a ≠ 0` when
  `IsPrime p`.
- `toAff : Proj p → Aff p`: `Z = 0` gives `none`, otherwise
  `some (X · Z⁻¹, Y · Z⁻¹)`.

## Statements

Generic, for `IsPrime p`, `3 < p`, `NoRoot p b`, and `ProjOnCurve b P`,
`ProjOnCurve b Q`:

- `rcbAdd_onCurve` : `ProjOnCurve b (rcbAdd b P Q)`;
  `rcbAdd_aff` : `toAff (rcbAdd b P Q) = affAdd b (toAff P) (toAff Q)`.
- `rcbDouble_onCurve`, `rcbDouble_aff` : the same with `affAdd b (toAff P) (toAff P)`.
- `rcbAddMixed_onCurve`, `rcbAddMixed_aff` : for `OnCurve b x y`, the same
  with `affAdd b (toAff P) (some (x, y))`.

Per curve (`cNNN` for 224, 256, 384, 521): `cNNN.prime : IsPrime cNNN.p`,
`cNNN.p_gt_three : 3 < cNNN.p`, `cNNN.noRoot : NoRoot cNNN.p cNNN.bF`.

Go corollaries, from the existing `add_correct`, `double_correct` and
`addAffine_correct` plus the generic theorems. For example P-256 `Add`: for
`P1`, `P2` below p with `ProjOnCurve c256.bF (c256.decP Pi)`, the call returns
some `R` below p with `ProjOnCurve c256.bF (c256.decP R)` and
`toAff (c256.decP R) = affAdd c256.bF (toAff (c256.decP P1)) (toAff (c256.decP P2))`.
`AddAffine` with `inf = 0` and an affine input on the curve gives the mixed
sum; with `inf = 1` it returns the projective input unchanged, as today.

## Proof plan for the generic theorems

- **Homogeneity.** Each coordinate of Algorithm 4's closed form is
  bihomogeneous of degree (2, 2): scaling P by λ and Q by μ scales the
  output by λ²μ². `toAff` ignores scaling, so points with `Z ≠ 0` reduce to
  `Z = 1`.
- **Infinity.** On the curve, `Z = 0` forces `X = 0` and `Y ≠ 0` (no zero
  divisors), so the point is (0 : Y : 0); adding it is one closed-form
  identity.
- **Affine cases**, P = (x₁, y₁), Q = (x₂, y₂) on the curve:
  - `x₁ ≠ x₂`: `Z₃ ≠ 0`, and `X₃`, `Y₃` match the chord formulas with
    denominators cleared;
  - `x₁ = x₂ ∧ y₁ = −y₂`: `Z₃ = 0`, `X₃ = 0`, `Y₃ ≠ 0`;
  - `x₁ = x₂ ∧ y₁ = y₂`: `NoRoot` rules out `y₁ = 0`; `Z₃ ≠ 0` and the
    tangent formulas.
- `rcbDouble` and `rcbAddMixed` reduce to these cases through their closed
  forms (doubling is addition at P = Q; mixed is Z₂ = 1).
- **Algebra.** Each case is a polynomial identity modulo the two curve
  equations, proved by `grind` with the equations as hypotheses. If `grind`
  is too slow or fails on the larger identities, the fallback is an explicit
  certificate: the goal written as Σ cᵢ · hᵢ with the multipliers computed
  offline, leaving `grind` a plain ring identity. Division appears only in
  `toAff` and `affAdd` and is cleared with `a * Fp.inv a = 1`.
- p > 3 makes 2 and 3 invertible, which the tangent slope needs.

## Certificates

- **Pocklington.** For n − 1 = F · R with F fully factored and F² > n, a
  witness a with a^(n−1) ≡ 1 (mod n) and gcd(a^((n−1)/q) − 1, n) = 1 for each
  prime q dividing F proves n prime: every prime factor r of n has
  F ∣ r − 1, so r > √n. Each q has its own certificate, recursively, down to
  leaves below 2^16 checked by trial division.
- **No root.** With f = x³ − 3x + b, g = x^p mod f is computed by repeated
  squaring on coefficient triples. Evaluating at a root r of f respects
  multiplication mod f, so r^p = g(r); Fermat gives r^p = r, so r is a root of
  h = g − x. The certificate gives A, B and a non-zero constant c with
  A · h + B · f = c, checked coefficient by coefficient; at r this reads
  0 = c. `NoRoot` implies the curve is non-singular (a double root is a
  root), so there is no separate discriminant check.
- **In the kernel.** Each checker is a `Bool` function with a soundness
  theorem, applied by `decide` on `check cert = true` after a `#guard` of the
  same call. Modular powering recurses on the exponent's bits over the
  kernel's big-number arithmetic (about 521 squarings for P-521).
- **Generator.** `tools/gen-certs.py`. The partial factorizations of each
  p − 1 (enough for F² > p) are found once, offline, and recorded in
  `tools/certs/<curve>.json`. `--emit` writes `GoFips140Lean/Generated/Certs.lean`
  from that data; `--check` recomputes every certificate condition in Python
  and checks the Lean file is current. CI runs `--check` and never factors.

## Files

| File | Holds |
|---|---|
| `Spec/Prime.lean` | `IsPrime`, Fermat's little theorem over `Fp p`, `Fp.inv`, no zero divisors |
| `Spec/Pocklington.lean` | Pocklington's criterion, the certificate type, its checker and soundness |
| `Spec/NoRoot.lean` | `NoRoot`, powering mod the cubic, the Bezout checker and soundness |
| `Spec/Weierstrass.lean` | `OnCurve`, `ProjOnCurve`, `Aff`, `affAdd`, `toAff` |
| `Spec/RCBGroup.lean` | the generic theorems |
| `Generated/Certs.lean` | the four curves' certificates (generated) |
| `Gate/Group.lean` | per-curve facts and the Go corollaries |
| `tools/gen-certs.py`, `tools/certs/*.json` | generator and factor data |

`tools/check-axioms.sh` lists every new theorem; CI runs `gen-certs.py --check`.

## Testing

- `#guard`s pin `affAdd` and `toAff` exhaustively over a small prime with a
  root-free cubic (p = 11 or similar), independently of the proofs.
- `#guard`s on the existing nistec known-answer points of P-256 and P-521:
  `toAff` of the decoded Go result equals `affAdd` of the decoded inputs.
- Planted bugs in `tools/formula-mutations.sh`, each run under a 6 GB cap
  and failing at its `#guard` before any false `decide`: a wrong Pocklington
  witness, a factor dropped so F² < p, a wrong b in the cubic, and an
  off-by-one coefficient in a Bezout certificate.
- The full gate: `check-axioms.sh` passes, all generator checks pass,
  `lake test` passes.

## Risks

- **`grind` on degree 6–8 identities.** The first task proves the hardest
  case (`x₁ ≠ x₂`, the Y coordinate) and records its time and memory before
  anything is built on it; the certificate fallback is ready if it is over
  budget.
- **Factoring p − 1.** Pocklington needs only F² > p. If one curve's p − 1
  resists, its factors can be taken from published tables and recorded in
  the JSON; the kernel check does not trust them.
- **From-scratch number theory.** Fermat and Pocklington need element order
  mod a prime and Euclid's lemma; core Lean's `Nat.gcd` and `Nat.Coprime`
  lemmas are the starting point.

## Out of scope

Associativity and the group structure; scalar multiplication; `Select`,
`Negate` and `Projective` corollaries (they already state exact results);
`Invert`, `Sqrt`, `Bytes` and `SetBytes`; point functions called from any
state (still stated on the known-answer harness's layout).
