/-
  Spec/Decode.lean — the algorithms on limbs decode to the algorithms over
  `Fp p`, for any curve.

  `Curve.FieldOk c fm fq fa fs` says that the four limb operations keep
  "below p" and decode to `*`, squaring, `+` and `-` of `Fp p`, with the
  preconditions the generic word-level arithmetic needs: Montgomery
  multiplication its second operand below p, squaring its operand, addition
  and subtraction both. Each curve's `dec_montMul`, `dec_montSquare`,
  `dec_modAdd` and `dec_modSub` (Spec/Curve.lean) are exactly that
  (`c224.fieldOk`, `c256.fieldOk`, `c384.fieldOk`, `c521.fieldOk`).

  Given that, and limbs for b that are below p and decode to the curve's b,
  each of Algorithms 4, 5 and 6 (Spec/RCB.lean) run on limbs with those
  operations, on inputs below p, leaves every output coordinate below p and
  decodes to the same algorithm over `Fp p` on the decoded inputs
  (`Curve.addWith_dec`, `Curve.addMixedWith_dec`, `Curve.doubleWith_dec`).
  The proofs are `rcbAddWith_map` and its counterparts with the invariant
  "below p" and the map `c.dec`; the point theorems of every curve use them.
-/
import GoFips140Lean.Spec.RCB
import GoFips140Lean.Spec.Curve

namespace Go.Spec

open Go.Arith

namespace Curve

/-- The limb operations `fm` (multiplication), `fq` (squaring), `fa`
    (addition) and `fs` (subtraction) keep "below p" and decode to the
    operations of `Fp p`. -/
structure FieldOk (c : Curve)
    (fm : Vector UInt64 c.limbs → Vector UInt64 c.limbs → Vector UInt64 c.limbs)
    (fq : Vector UInt64 c.limbs → Vector UInt64 c.limbs)
    (fa fs : Vector UInt64 c.limbs → Vector UInt64 c.limbs → Vector UInt64 c.limbs) : Prop where
  mul : ∀ {a b : Vector UInt64 c.limbs}, val b < c.p →
    val (fm a b) < c.p ∧ c.dec (fm a b) = c.dec a * c.dec b
  sq : ∀ {a : Vector UInt64 c.limbs}, val a < c.p →
    val (fq a) < c.p ∧ c.dec (fq a) = c.dec a * c.dec a
  add : ∀ {a b : Vector UInt64 c.limbs}, val a < c.p → val b < c.p →
    val (fa a b) < c.p ∧ c.dec (fa a b) = c.dec a + c.dec b
  sub : ∀ {a b : Vector UInt64 c.limbs}, val a < c.p → val b < c.p →
    val (fs a b) < c.p ∧ c.dec (fs a b) = c.dec a - c.dec b

variable {c : Curve}
  {fm : Vector UInt64 c.limbs → Vector UInt64 c.limbs → Vector UInt64 c.limbs}
  {fq : Vector UInt64 c.limbs → Vector UInt64 c.limbs}
  {fa fs : Vector UInt64 c.limbs → Vector UInt64 c.limbs → Vector UInt64 c.limbs}
  {bL : Vector UInt64 c.limbs}

/-- Algorithm 4 on limbs: below p, and decoded it is Algorithm 4 over
    `Fp p` of the decoded inputs. -/
theorem addWith_dec (h : c.FieldOk fm fq fa fs) (hbL : val bL < c.p) (hb : c.dec bL = c.bF)
    (P1 P2 : MPoint c.limbs) (h1 : c.LtP P1) (h2 : c.LtP P2) :
    c.LtP (.ofTriple (rcbAddWith fm fa fs bL P1.x P1.y P1.z P2.x P2.y P2.z)) ∧
      c.decP (.ofTriple (rcbAddWith fm fa fs bL P1.x P1.y P1.z P2.x P2.y P2.z)) =
        rcbAdd c.bF (c.decP P1) (c.decP P2) := by
  obtain ⟨⟨hx, hy, hz⟩, he⟩ := rcbAddWith_map (fun v : Vector UInt64 c.limbs => val v < c.p)
    c.dec fm fa fs (· * ·) (· + ·) (· - ·)
    (fun _ _ _ hy => (h.mul hy).1) (fun _ _ hx hy => (h.add hx hy).1)
    (fun _ _ hx hy => (h.sub hx hy).1) (fun _ _ _ hy => (h.mul hy).2)
    (fun _ _ hx hy => (h.add hx hy).2) (fun _ _ hx hy => (h.sub hx hy).2)
    hbL h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
  rw [hb] at he
  refine ⟨⟨hx, hy, hz⟩, ?_⟩
  simp only [Curve.decP, MPoint.ofTriple, rcbAdd]
  rw [← he]
  rfl

/-- Algorithm 6 on limbs: below p, and decoded it is Algorithm 6 over
    `Fp p` of the decoded input. -/
theorem doubleWith_dec (h : c.FieldOk fm fq fa fs) (hbL : val bL < c.p) (hb : c.dec bL = c.bF)
    (P : MPoint c.limbs) (hP : c.LtP P) :
    c.LtP (.ofTriple (rcbDoubleWith fm fa fs fq bL P.x P.y P.z)) ∧
      c.decP (.ofTriple (rcbDoubleWith fm fa fs fq bL P.x P.y P.z)) =
        rcbDouble c.bF (c.decP P) := by
  obtain ⟨⟨hx, hy, hz⟩, he⟩ := rcbDoubleWith_map (fun v : Vector UInt64 c.limbs => val v < c.p)
    c.dec fm fa fs (· * ·) (· + ·) (· - ·) fq (fun x => x * x)
    (fun _ _ _ hy => (h.mul hy).1) (fun _ _ hx hy => (h.add hx hy).1)
    (fun _ _ hx hy => (h.sub hx hy).1) (fun _ hx => (h.sq hx).1) (fun _ _ _ hy => (h.mul hy).2)
    (fun _ _ hx hy => (h.add hx hy).2) (fun _ _ hx hy => (h.sub hx hy).2)
    (fun _ hx => (h.sq hx).2) hbL hP.1 hP.2.1 hP.2.2
  rw [hb] at he
  refine ⟨⟨hx, hy, hz⟩, ?_⟩
  simp only [Curve.decP, MPoint.ofTriple, rcbDouble]
  rw [← he]
  rfl

/-- Algorithm 5 on limbs: below p, and decoded it is Algorithm 5 over
    `Fp p` of the decoded inputs. -/
theorem addMixedWith_dec (h : c.FieldOk fm fq fa fs) (hbL : val bL < c.p) (hb : c.dec bL = c.bF)
    (P : MPoint c.limbs) (A : MAffine c.limbs) (h1 : c.LtP P) (h2 : c.LtA A) :
    c.LtP (.ofTriple (rcbAddMixedWith fm fa fs bL P.x P.y P.z A.x A.y)) ∧
      c.decP (.ofTriple (rcbAddMixedWith fm fa fs bL P.x P.y P.z A.x A.y)) =
        rcbAddMixed c.bF (c.decP P) (c.dec A.x) (c.dec A.y) := by
  obtain ⟨⟨hx, hy, hz⟩, he⟩ := rcbAddMixedWith_map (fun v : Vector UInt64 c.limbs => val v < c.p)
    c.dec fm fa fs (· * ·) (· + ·) (· - ·)
    (fun _ _ _ hy => (h.mul hy).1) (fun _ _ hx hy => (h.add hx hy).1)
    (fun _ _ hx hy => (h.sub hx hy).1) (fun _ _ _ hy => (h.mul hy).2)
    (fun _ _ hx hy => (h.add hx hy).2) (fun _ _ hx hy => (h.sub hx hy).2)
    hbL h1.1 h1.2.1 h1.2.2 h2.1 h2.2
  rw [hb] at he
  refine ⟨⟨hx, hy, hz⟩, ?_⟩
  simp only [Curve.decP, MPoint.ofTriple, rcbAddMixed]
  rw [← he]
  rfl

end Curve

/-- P-256's limb operations, as its stubs compute them, decode to `Fp p`. -/
theorem c256.fieldOk : c256.FieldOk (montMul Curves.p256.p 1) (montSquare Curves.p256.p 1)
    (modAdd Curves.p256.p) (modSub Curves.p256.p) :=
  ⟨c256.dec_montMul, c256.dec_montSquare, c256.dec_modAdd, c256.dec_modSub⟩

/-- P-384's limb operations, as its stubs compute them, decode to `Fp p`. -/
theorem c384.fieldOk : c384.FieldOk (montMul Curves.p384.p Curves.p384.m')
    (montSquare Curves.p384.p Curves.p384.m') (modAdd Curves.p384.p) (modSub Curves.p384.p) :=
  ⟨c384.dec_montMul, c384.dec_montSquare, c384.dec_modAdd, c384.dec_modSub⟩

/-- P-224's limb operations, as its stubs compute them, decode to `Fp p`. -/
theorem c224.fieldOk : c224.FieldOk (montMul Curves.p224.p Curves.p224.m')
    (montSquare Curves.p224.p Curves.p224.m') (modAdd Curves.p224.p) (modSub Curves.p224.p) :=
  ⟨c224.dec_montMul, c224.dec_montSquare, c224.dec_modAdd, c224.dec_modSub⟩

/-- P-521's limb operations, as its stubs compute them, decode to `Fp p`. -/
theorem c521.fieldOk : c521.FieldOk (montMul Curves.p521.p Curves.p521.m')
    (montSquare Curves.p521.p Curves.p521.m') (modAdd Curves.p521.p) (modSub Curves.p521.p) :=
  ⟨c521.dec_montMul, c521.dec_montSquare, c521.dec_modAdd, c521.dec_modSub⟩

end Go.Spec
