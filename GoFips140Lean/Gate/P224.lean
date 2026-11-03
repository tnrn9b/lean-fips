import GoFips140Lean.Gate.P224Eval

/-! # The P-224 gate: the Element methods are the generic arithmetic

Running a method of `P224Element` (crypto/internal/fips140/nistec/fiat/p224.go
at go1.24.7) through the evaluator, from the translated program `p224Prog`,
gives the generic Montgomery and modular arithmetic of GoFips140Lean/Arith
at P-224 (`p = Curves.p224.p`, `m' = Curves.p224.m' = 0xffffffffffffffff`,
`R = 2^256`, since fiat holds the 224-bit field in four 64-bit limbs):

* `e.Mul(a, b)` is `montMul p m' a b`, `e.Square(a)` is `montSquare p m' a`;
* `e.Add(a, b)` is `modAdd p a b`, `e.Sub(a, b)` is `modSub p a b`;
* `v.Select(a, b, c)` is `modSelect c b a` (fiat's first input is `b`, so `c = 1`
  gives `a` and `c = 0` gives `b`), for a condition `c` that is 0 or 1.

## Two layers

The `_run` theorems are equalities. They hold for every limb vector, with no
`< p` hypothesis, and for the aliased calls `e.Mul(e, e)`, `e.Square(e)`,
`e.Add(e, t)`, `e.Sub(e, t)` and `v.Select(v, b, c)` as well as the distinct
ones. They are the evaluator's result (GoFips140Lean/Gate/P224Eval.lean),
carried to the generic functions by the equalities of
GoFips140Lean/Gate/P224Rows.lean. `Select` takes `hc : c.toUInt64.toNat ≤ 1`:
for another `c` fiat's mask mixes the inputs and the result is not
`modSelect`.

The `_correct` theorems read the equalities through the arithmetic of
GoFips140Lean/Arith/Curves.lean, and so carry its hypotheses: the operands are
below `p`, and the result is then below `p` as well and has the stated value.
Run by the evaluator, the methods return `some r`, so these are statements
about a run that succeeds, not about one that gets stuck. -/

/- The statements mention `2 ^ 256`; the threshold is set as in
   GoFips140Lean/Gate/P384.lean. -/
set_option exponentiation.threshold 1024

namespace Go.Gate.P224

open Go Go.Arith Go.Phase1.NistecFiat Go.Gate.P224Eval Go.Gate.P224Rows

/-! ## Equalities -/

/-- `e.Mul(a, b)` is the Montgomery product at P-224. -/
theorem mul_run (e a b : Vector UInt64 4) :
    runElement p224Prog "P224Element.Mul" e [a, b] = some (montMul Curves.p224.p Curves.p224.m' a b) := by
  rw [eval_mul, p224MulRefWith_cmov, mul_eq]
  rfl

/-- `e.Mul(e, e)`, the receiver as both operands. -/
theorem mul_run_alias (e : Vector UInt64 4) :
    runElementAt p224Prog "P224Element.Mul" [e] [0, 0, 0]
      = some (montMul Curves.p224.p Curves.p224.m' e e) := by
  rw [eval_mul_alias, p224MulRefWith_cmov, mul_eq]
  rfl

/-- `e.Square(a)` is the Montgomery squaring at P-224. -/
theorem square_run (e a : Vector UInt64 4) :
    runElement p224Prog "P224Element.Square" e [a] = some (montSquare Curves.p224.p Curves.p224.m' a) := by
  rw [eval_square, square_refWith_cmov, square_eq]
  rfl

/-- `e.Square(e)`. -/
theorem square_run_alias (e : Vector UInt64 4) :
    runElementAt p224Prog "P224Element.Square" [e] [0, 0]
      = some (montSquare Curves.p224.p Curves.p224.m' e) := by
  rw [eval_square_alias, square_refWith_cmov, square_eq]
  rfl

/-- `e.Add(a, b)` is the modular addition at P-224. -/
theorem add_run (e a b : Vector UInt64 4) :
    runElement p224Prog "P224Element.Add" e [a, b] = some (modAdd Curves.p224.p a b) := by
  rw [eval_add, add_refWith_cmov, add_eq]
  rfl

/-- `e.Add(e, t)`, the receiver as the first operand. -/
theorem add_run_alias (e t : Vector UInt64 4) :
    runElementAt p224Prog "P224Element.Add" [e, t] [0, 0, 1]
      = some (modAdd Curves.p224.p e t) := by
  rw [eval_add_alias, add_refWith_cmov, add_eq]
  rfl

/-- `e.Sub(a, b)` is the modular subtraction at P-224. -/
theorem sub_run (e a b : Vector UInt64 4) :
    runElement p224Prog "P224Element.Sub" e [a, b] = some (modSub Curves.p224.p a b) := by
  rw [eval_sub, sub_refWith_cmov, sub_eq]
  rfl

/-- `e.Sub(e, t)`, the receiver as the first operand. -/
theorem sub_run_alias (e t : Vector UInt64 4) :
    runElementAt p224Prog "P224Element.Sub" [e, t] [0, 0, 1]
      = some (modSub Curves.p224.p e t) := by
  rw [eval_sub_alias, sub_refWith_cmov, sub_eq]
  rfl

/-- `v.Select(a, b, c)` for a condition of 0 or 1 is `modSelect c b a`. -/
theorem select_run (v a b : Vector UInt64 4) (c : Int64) (hc : c.toUInt64.toNat ≤ 1) :
    runElement p224Prog "P224Element.Select" v [a, b] [.i64 c]
      = some (modSelect c.toUInt64 b a) := by
  rw [eval_select, selectznz_refWith_cmov hc, selectznz_eq]

/-- `v.Select(v, b, c)`, the receiver as the first operand. -/
theorem select_run_alias (v b : Vector UInt64 4) (c : Int64) (hc : c.toUInt64.toNat ≤ 1) :
    runElementAt p224Prog "P224Element.Select" [v, b] [0, 0, 1] [.i64 c]
      = some (modSelect c.toUInt64 b v) := by
  rw [eval_select_alias, selectznz_refWith_cmov hc, selectznz_eq]

/-! ## Correctness of the methods -/

/-- `e.Mul(a, b)` on operands below `p` returns a value below `p` whose
Montgomery product with `R = 2^256` is `a * b` modulo `p`. -/
theorem mul_correct (e a b : Vector UInt64 4) (_ha : val a < val Curves.p224.p)
    (hb : val b < val Curves.p224.p) :
    ∃ r, runElement p224Prog "P224Element.Mul" e [a, b] = some r ∧
      val r < val Curves.p224.p ∧
      val r * 2 ^ 256 % val Curves.p224.p = val a * val b % val Curves.p224.p :=
  ⟨_, mul_run e a b, Curves.p224.mul_correct hb⟩

/-- `e.Mul(e, e)`. -/
theorem mul_correct_alias (e : Vector UInt64 4) (he : val e < val Curves.p224.p) :
    ∃ r, runElementAt p224Prog "P224Element.Mul" [e] [0, 0, 0] = some r ∧
      val r < val Curves.p224.p ∧
      val r * 2 ^ 256 % val Curves.p224.p = val e * val e % val Curves.p224.p :=
  ⟨_, mul_run_alias e, Curves.p224.mul_correct he⟩

/-- `e.Square(a)` on an operand below `p`. -/
theorem square_correct (e a : Vector UInt64 4) (ha : val a < val Curves.p224.p) :
    ∃ r, runElement p224Prog "P224Element.Square" e [a] = some r ∧
      val r < val Curves.p224.p ∧
      val r * 2 ^ 256 % val Curves.p224.p = val a * val a % val Curves.p224.p :=
  ⟨_, square_run e a, Curves.p224.square_correct ha⟩

/-- `e.Add(a, b)` on operands below `p` returns `(a + b) mod p`. -/
theorem add_correct (e a b : Vector UInt64 4) (ha : val a < val Curves.p224.p)
    (hb : val b < val Curves.p224.p) :
    ∃ r, runElement p224Prog "P224Element.Add" e [a, b] = some r ∧
      val r = (val a + val b) % val Curves.p224.p :=
  ⟨_, add_run e a b, Curves.p224.add_correct ha hb⟩

/-- `e.Add(e, t)`. -/
theorem add_correct_alias (e t : Vector UInt64 4) (he : val e < val Curves.p224.p)
    (ht : val t < val Curves.p224.p) :
    ∃ r, runElementAt p224Prog "P224Element.Add" [e, t] [0, 0, 1] = some r ∧
      val r = (val e + val t) % val Curves.p224.p :=
  ⟨_, add_run_alias e t, Curves.p224.add_correct he ht⟩

/-- `e.Square(e)`. -/
theorem square_correct_alias (e : Vector UInt64 4) (he : val e < val Curves.p224.p) :
    ∃ r, runElementAt p224Prog "P224Element.Square" [e] [0, 0] = some r ∧
      val r < val Curves.p224.p ∧
      val r * 2 ^ 256 % val Curves.p224.p = val e * val e % val Curves.p224.p :=
  ⟨_, square_run_alias e, Curves.p224.square_correct he⟩

/-- `e.Sub(a, b)` on operands below `p` returns `(a + p - b) mod p`. -/
theorem sub_correct (e a b : Vector UInt64 4) (ha : val a < val Curves.p224.p)
    (hb : val b < val Curves.p224.p) :
    ∃ r, runElement p224Prog "P224Element.Sub" e [a, b] = some r ∧
      val r = (val a + val Curves.p224.p - val b) % val Curves.p224.p :=
  ⟨_, sub_run e a b, Curves.p224.sub_correct ha hb⟩

/-- `e.Sub(e, t)`. -/
theorem sub_correct_alias (e t : Vector UInt64 4) (he : val e < val Curves.p224.p)
    (ht : val t < val Curves.p224.p) :
    ∃ r, runElementAt p224Prog "P224Element.Sub" [e, t] [0, 0, 1] = some r ∧
      val r = (val e + val Curves.p224.p - val t) % val Curves.p224.p :=
  ⟨_, sub_run_alias e t, Curves.p224.sub_correct he ht⟩

/-- `v.Select(a, b, c)` returns `a` when `c = 1` and `b` when `c = 0`. -/
theorem select_correct (v a b : Vector UInt64 4) (c : Int64) (hc : c.toUInt64.toNat ≤ 1) :
    ∃ r, runElement p224Prog "P224Element.Select" v [a, b] [.i64 c] = some r ∧
      (c = 1 → r = a) ∧ (c = 0 → r = b) := by
  refine ⟨_, select_run v a b c hc, fun h => ?_, fun h => ?_⟩
  · subst h
    exact (Curves.p224.select_correct b a).2
  · subst h
    exact (Curves.p224.select_correct b a).1

/-- `v.Select(v, b, c)`. -/
theorem select_correct_alias (v b : Vector UInt64 4) (c : Int64) (hc : c.toUInt64.toNat ≤ 1) :
    ∃ r, runElementAt p224Prog "P224Element.Select" [v, b] [0, 0, 1] [.i64 c] = some r ∧
      (c = 1 → r = v) ∧ (c = 0 → r = b) := by
  refine ⟨_, select_run_alias v b c hc, fun h => ?_, fun h => ?_⟩
  · subst h
    exact (Curves.p224.select_correct b v).2
  · subst h
    exact (Curves.p224.select_correct b v).1

end Go.Gate.P224
