import GoFips140Lean.Gate.P521Eval

/-! # The P-521 gate, for `Add`, `Sub` and `Select`

Running `Add`, `Sub` or `Select` of `P521Element`
(crypto/internal/fips140/nistec/fiat/p521.go at go1.24.7) through the
evaluator, from the translated program `p521Prog`, gives the generic modular
arithmetic of GoFips140Lean/Arith at P-521 (`p = Curves.p521.p`):

* `e.Add(a, b)` is `modAdd p a b`, `e.Sub(a, b)` is `modSub p a b`;
* `v.Select(a, b, c)` is `modSelect c b a` (fiat's first input is `b`, so `c = 1`
  gives `a` and `c = 0` gives `b`), for a condition `c` that is 0 or 1.

This is GoFips140Lean/Gate/P384.lean without `Mul` and `Square`. Their
evaluator checks at nine limbs were not run; extrapolated from the measured
four- and six-limb checks they would peak at about 11 to 16 GB each,
depending on the fit, above the 8 GB aim and with the top of the band at the
16 GB limit, so they are refused openly (NOTES, "The P-521 field layer"). fiat's `p521Mul` and `p521Square` references are
still proved equal to `montMul` and `montSquare` at `m' = 1` for all limb
vectors (GoFips140Lean/Gate/P521Rows.lean, `mul_eq`, `square_eq`); what is
missing is the link from the evaluator to those references.

## Two layers

The `_run` theorems are equalities. They hold for every limb vector, with no
`< p` hypothesis, and for the aliased calls `e.Add(e, t)`, `e.Sub(e, t)` and
`v.Select(v, b, c)` as well as the distinct ones. They are the evaluator's
result (GoFips140Lean/Gate/P521Eval.lean), carried to the generic functions
by the equalities of GoFips140Lean/Gate/P521Rows.lean. `Select` takes
`hc : c.toUInt64.toNat ≤ 1`: for another `c` fiat's mask mixes the inputs
and the result is not `modSelect`.

The `_correct` theorems read the equalities through the arithmetic of
GoFips140Lean/Arith/Curves.lean, and so carry its hypotheses: the operands are
below `p`, and the result has the stated value. Run by the evaluator, the
methods return `some r`, so these are statements about a run that succeeds,
not about one that gets stuck. -/

namespace Go.Gate.P521

open Go Go.Arith Go.Phase1.NistecFiat Go.Gate.P521Eval Go.Gate.P521Rows

/-! ## Equalities -/

/-- `e.Add(a, b)` is the modular addition at P-521. -/
theorem add_run (e a b : Vector UInt64 9) :
    runElement p521Prog "P521Element.Add" e [a, b] = some (modAdd Curves.p521.p a b) := by
  rw [eval_add, add_refWith_cmov, add_eq]
  rfl

/-- `e.Add(e, t)`, the receiver as the first operand. -/
theorem add_run_alias (e t : Vector UInt64 9) :
    runElementAt p521Prog "P521Element.Add" [e, t] [0, 0, 1]
      = some (modAdd Curves.p521.p e t) := by
  rw [eval_add_alias, add_refWith_cmov, add_eq]
  rfl

/-- `e.Sub(a, b)` is the modular subtraction at P-521. -/
theorem sub_run (e a b : Vector UInt64 9) :
    runElement p521Prog "P521Element.Sub" e [a, b] = some (modSub Curves.p521.p a b) := by
  rw [eval_sub, sub_refWith_cmov, sub_eq]
  rfl

/-- `e.Sub(e, t)`, the receiver as the first operand. -/
theorem sub_run_alias (e t : Vector UInt64 9) :
    runElementAt p521Prog "P521Element.Sub" [e, t] [0, 0, 1]
      = some (modSub Curves.p521.p e t) := by
  rw [eval_sub_alias, sub_refWith_cmov, sub_eq]
  rfl

/-- `v.Select(a, b, c)` for a condition of 0 or 1 is `modSelect c b a`. -/
theorem select_run (v a b : Vector UInt64 9) (c : Int64) (hc : c.toUInt64.toNat ≤ 1) :
    runElement p521Prog "P521Element.Select" v [a, b] [.i64 c]
      = some (modSelect c.toUInt64 b a) := by
  rw [eval_select, selectznz_refWith_cmov hc, selectznz_eq]

/-- `v.Select(v, b, c)`, the receiver as the first operand. -/
theorem select_run_alias (v b : Vector UInt64 9) (c : Int64) (hc : c.toUInt64.toNat ≤ 1) :
    runElementAt p521Prog "P521Element.Select" [v, b] [0, 0, 1] [.i64 c]
      = some (modSelect c.toUInt64 b v) := by
  rw [eval_select_alias, selectznz_refWith_cmov hc, selectznz_eq]

/-! ## Correctness of the methods -/

/-- `e.Add(a, b)` on operands below `p` returns `(a + b) mod p`. -/
theorem add_correct (e a b : Vector UInt64 9) (ha : val a < val Curves.p521.p)
    (hb : val b < val Curves.p521.p) :
    ∃ r, runElement p521Prog "P521Element.Add" e [a, b] = some r ∧
      val r = (val a + val b) % val Curves.p521.p :=
  ⟨_, add_run e a b, Curves.p521.add_correct ha hb⟩

/-- `e.Add(e, t)`. -/
theorem add_correct_alias (e t : Vector UInt64 9) (he : val e < val Curves.p521.p)
    (ht : val t < val Curves.p521.p) :
    ∃ r, runElementAt p521Prog "P521Element.Add" [e, t] [0, 0, 1] = some r ∧
      val r = (val e + val t) % val Curves.p521.p :=
  ⟨_, add_run_alias e t, Curves.p521.add_correct he ht⟩

/-- `e.Sub(a, b)` on operands below `p` returns `(a + p - b) mod p`. -/
theorem sub_correct (e a b : Vector UInt64 9) (ha : val a < val Curves.p521.p)
    (hb : val b < val Curves.p521.p) :
    ∃ r, runElement p521Prog "P521Element.Sub" e [a, b] = some r ∧
      val r = (val a + val Curves.p521.p - val b) % val Curves.p521.p :=
  ⟨_, sub_run e a b, Curves.p521.sub_correct ha hb⟩

/-- `e.Sub(e, t)`. -/
theorem sub_correct_alias (e t : Vector UInt64 9) (he : val e < val Curves.p521.p)
    (ht : val t < val Curves.p521.p) :
    ∃ r, runElementAt p521Prog "P521Element.Sub" [e, t] [0, 0, 1] = some r ∧
      val r = (val e + val Curves.p521.p - val t) % val Curves.p521.p :=
  ⟨_, sub_run_alias e t, Curves.p521.sub_correct he ht⟩

/-- `v.Select(a, b, c)` returns `a` when `c = 1` and `b` when `c = 0`. -/
theorem select_correct (v a b : Vector UInt64 9) (c : Int64) (hc : c.toUInt64.toNat ≤ 1) :
    ∃ r, runElement p521Prog "P521Element.Select" v [a, b] [.i64 c] = some r ∧
      (c = 1 → r = a) ∧ (c = 0 → r = b) := by
  refine ⟨_, select_run v a b c hc, fun h => ?_, fun h => ?_⟩
  · subst h
    exact (Curves.p521.select_correct b a).2
  · subst h
    exact (Curves.p521.select_correct b a).1

/-- `v.Select(v, b, c)`. -/
theorem select_correct_alias (v b : Vector UInt64 9) (c : Int64) (hc : c.toUInt64.toNat ≤ 1) :
    ∃ r, runElementAt p521Prog "P521Element.Select" [v, b] [0, 0, 1] [.i64 c] = some r ∧
      (c = 1 → r = v) ∧ (c = 0 → r = b) := by
  refine ⟨_, select_run_alias v b c hc, fun h => ?_, fun h => ?_⟩
  · subst h
    exact (Curves.p521.select_correct b v).2
  · subst h
    exact (Curves.p521.select_correct b v).1

end Go.Gate.P521
