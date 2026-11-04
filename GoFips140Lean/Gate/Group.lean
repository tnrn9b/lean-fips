/-
  Gate/Group.lean — the facts about each NIST curve that the group law
  needs: p is prime, p > 3, and x³ − 3x + b has no root mod p (so no point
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
-/
import GoFips140Lean.Spec.Curve
import GoFips140Lean.Spec.Pocklington
import GoFips140Lean.Spec.NoRoot
import GoFips140Lean.Generated.Certs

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

end Go.Gate.Group
