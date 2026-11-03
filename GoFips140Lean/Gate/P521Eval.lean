import GoFips140Lean.Go.KernelRfl
import GoFips140Lean.Phase1.NistecFiatProg
import GoFips140Lean.Phase1.P521Ref
import GoFips140Lean.Gate.P521Rows

/-! # The P-521 `Add`, `Sub` and `Select` through the evaluator are the references

The methods `Add`, `Sub` and `Select` of `P521Element`
(crypto/internal/fips140/nistec/fiat/p521.go at go1.24.7), each run by the
evaluator from the P-521 program `p521Prog`
(GoFips140Lean/Phase1/NistecFiatProg.lean), return the generated shallow
reference of GoFips140Lean/Phase1/P521Ref.lean applied to their operands, for
every limb vector. This is GoFips140Lean/Gate/P256Eval.lean at nine limbs; see
its header for the method of proof (a `kernel_rfl` over limb literals, then
`vec9_eta`), the aliased forms, and why the right-hand sides use fiat's masked
move `p521CmovznzU64Ref`.

Before each `kernel_rfl` a `#guard` runs the same equation on two concrete
operand sets, one of them with limbs near the top of the word (so that carries
and the final subtraction are exercised) and one of them above p.

`Mul` and `Square` are not here. Their checks at nine limbs were not run;
extrapolated from the measured four- and six-limb ones they would peak at
about 11 to 16 GB each, depending on the fit, above the 8 GB aim and with the
top of the band at the 16 GB limit. NOTES ("The P-521 field layer") has the
figures and the reason. -/

namespace Go.Gate.P521Eval

open Go.Phase1.NistecFiat Go.Phase1.P521Ref Go.Gate.P521Rows

/-- Concrete operands for the guards. `g3` is p + 1, above p. -/
private def g1 : Vector UInt64 9 := #v[1, 2, 3, 4, 5, 6, 7, 8, 9]
private def g2 : Vector UInt64 9 := #v[0xfffffffffffffff0, 0xffffffff00000001, 0x123456789abcdef0, 0xffffffffffffffff, 0x8000000000000000, 0xfedcba9876543210, 0xffffffffffffffff, 0x0123456789abcdef, 0x1fe]
private def g3 : Vector UInt64 9 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0x200]

/-! ## `Add` -/

#guard runElement p521Prog "P521Element.Add" g1 [g2, g3] == some (p521AddRefWith p521CmovznzU64Ref g2 g3)
#guard runElement p521Prog "P521Element.Add" g3 [g3, g2] == some (p521AddRefWith p521CmovznzU64Ref g3 g2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_add_lit : ∀ e0 e1 e2 e3 e4 e5 e6 e7 e8 a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : UInt64,
    runElement p521Prog "P521Element.Add" #v[e0, e1, e2, e3, e4, e5, e6, e7, e8] [#v[a0, a1, a2, a3, a4, a5, a6, a7, a8], #v[b0, b1, b2, b3, b4, b5, b6, b7, b8]]
      = some (p521AddRefWith p521CmovznzU64Ref #v[a0, a1, a2, a3, a4, a5, a6, a7, a8] #v[b0, b1, b2, b3, b4, b5, b6, b7, b8])

theorem eval_add (e a b : Vector UInt64 9) :
    runElement p521Prog "P521Element.Add" e [a, b] = some (p521AddRefWith p521CmovznzU64Ref a b) := by
  have h := eval_add_lit e[0] e[1] e[2] e[3] e[4] e[5] e[6] e[7] e[8] a[0] a[1] a[2] a[3] a[4] a[5] a[6] a[7] a[8] b[0] b[1] b[2] b[3] b[4] b[5] b[6] b[7] b[8]
  rwa [← vec9_eta e, ← vec9_eta a, ← vec9_eta b] at h

#guard runElementAt p521Prog "P521Element.Add" [g2, g3] [0, 0, 1] == some (p521AddRefWith p521CmovznzU64Ref g2 g3)
#guard runElementAt p521Prog "P521Element.Add" [g3, g1] [0, 0, 1] == some (p521AddRefWith p521CmovznzU64Ref g3 g1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_add_alias_lit : ∀ e0 e1 e2 e3 e4 e5 e6 e7 e8 t0 t1 t2 t3 t4 t5 t6 t7 t8 : UInt64,
    runElementAt p521Prog "P521Element.Add" [#v[e0, e1, e2, e3, e4, e5, e6, e7, e8], #v[t0, t1, t2, t3, t4, t5, t6, t7, t8]] [0, 0, 1]
      = some (p521AddRefWith p521CmovznzU64Ref #v[e0, e1, e2, e3, e4, e5, e6, e7, e8] #v[t0, t1, t2, t3, t4, t5, t6, t7, t8])

theorem eval_add_alias (e t : Vector UInt64 9) :
    runElementAt p521Prog "P521Element.Add" [e, t] [0, 0, 1]
      = some (p521AddRefWith p521CmovznzU64Ref e t) := by
  have h := eval_add_alias_lit e[0] e[1] e[2] e[3] e[4] e[5] e[6] e[7] e[8] t[0] t[1] t[2] t[3] t[4] t[5] t[6] t[7] t[8]
  rwa [← vec9_eta e, ← vec9_eta t] at h

/-! ## `Sub` -/

#guard runElement p521Prog "P521Element.Sub" g1 [g2, g3] == some (p521SubRefWith p521CmovznzU64Ref g2 g3)
#guard runElement p521Prog "P521Element.Sub" g3 [g3, g2] == some (p521SubRefWith p521CmovznzU64Ref g3 g2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_sub_lit : ∀ e0 e1 e2 e3 e4 e5 e6 e7 e8 a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : UInt64,
    runElement p521Prog "P521Element.Sub" #v[e0, e1, e2, e3, e4, e5, e6, e7, e8] [#v[a0, a1, a2, a3, a4, a5, a6, a7, a8], #v[b0, b1, b2, b3, b4, b5, b6, b7, b8]]
      = some (p521SubRefWith p521CmovznzU64Ref #v[a0, a1, a2, a3, a4, a5, a6, a7, a8] #v[b0, b1, b2, b3, b4, b5, b6, b7, b8])

theorem eval_sub (e a b : Vector UInt64 9) :
    runElement p521Prog "P521Element.Sub" e [a, b] = some (p521SubRefWith p521CmovznzU64Ref a b) := by
  have h := eval_sub_lit e[0] e[1] e[2] e[3] e[4] e[5] e[6] e[7] e[8] a[0] a[1] a[2] a[3] a[4] a[5] a[6] a[7] a[8] b[0] b[1] b[2] b[3] b[4] b[5] b[6] b[7] b[8]
  rwa [← vec9_eta e, ← vec9_eta a, ← vec9_eta b] at h

#guard runElementAt p521Prog "P521Element.Sub" [g2, g3] [0, 0, 1] == some (p521SubRefWith p521CmovznzU64Ref g2 g3)
#guard runElementAt p521Prog "P521Element.Sub" [g3, g1] [0, 0, 1] == some (p521SubRefWith p521CmovznzU64Ref g3 g1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_sub_alias_lit : ∀ e0 e1 e2 e3 e4 e5 e6 e7 e8 t0 t1 t2 t3 t4 t5 t6 t7 t8 : UInt64,
    runElementAt p521Prog "P521Element.Sub" [#v[e0, e1, e2, e3, e4, e5, e6, e7, e8], #v[t0, t1, t2, t3, t4, t5, t6, t7, t8]] [0, 0, 1]
      = some (p521SubRefWith p521CmovznzU64Ref #v[e0, e1, e2, e3, e4, e5, e6, e7, e8] #v[t0, t1, t2, t3, t4, t5, t6, t7, t8])

theorem eval_sub_alias (e t : Vector UInt64 9) :
    runElementAt p521Prog "P521Element.Sub" [e, t] [0, 0, 1]
      = some (p521SubRefWith p521CmovznzU64Ref e t) := by
  have h := eval_sub_alias_lit e[0] e[1] e[2] e[3] e[4] e[5] e[6] e[7] e[8] t[0] t[1] t[2] t[3] t[4] t[5] t[6] t[7] t[8]
  rwa [← vec9_eta e, ← vec9_eta t] at h

/-! ## `Select`

  `v.Select(a, b, c)` passes `b` as fiat's first input and `a` as its second,
  so the receiver becomes `b` when `c = 0` and `a` when `c = 1`. The guards
  also run `c = 2`, where fiat's mask mixes the inputs: the equation holds for
  every `c`. -/

#guard runElement p521Prog "P521Element.Select" g1 [g2, g3] [.i64 0] == some (p521SelectznzRefWith p521CmovznzU64Ref (0 : Int64).toUInt64 g3 g2)
#guard runElement p521Prog "P521Element.Select" g1 [g2, g3] [.i64 1] == some (p521SelectznzRefWith p521CmovznzU64Ref (1 : Int64).toUInt64 g3 g2)
#guard runElement p521Prog "P521Element.Select" g1 [g2, g3] [.i64 2] == some (p521SelectznzRefWith p521CmovznzU64Ref (2 : Int64).toUInt64 g3 g2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_select_lit : ∀ (v0 v1 v2 v3 v4 v5 v6 v7 v8 a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : UInt64) (c : Int64),
    runElement p521Prog "P521Element.Select" #v[v0, v1, v2, v3, v4, v5, v6, v7, v8]
        [#v[a0, a1, a2, a3, a4, a5, a6, a7, a8], #v[b0, b1, b2, b3, b4, b5, b6, b7, b8]] [.i64 c]
      = some (p521SelectznzRefWith p521CmovznzU64Ref c.toUInt64
          #v[b0, b1, b2, b3, b4, b5, b6, b7, b8] #v[a0, a1, a2, a3, a4, a5, a6, a7, a8])

theorem eval_select (v a b : Vector UInt64 9) (c : Int64) :
    runElement p521Prog "P521Element.Select" v [a, b] [.i64 c]
      = some (p521SelectznzRefWith p521CmovznzU64Ref c.toUInt64 b a) := by
  have h := eval_select_lit v[0] v[1] v[2] v[3] v[4] v[5] v[6] v[7] v[8] a[0] a[1] a[2] a[3] a[4] a[5] a[6] a[7] a[8] b[0] b[1] b[2] b[3] b[4] b[5] b[6] b[7] b[8] c
  rwa [← vec9_eta v, ← vec9_eta a, ← vec9_eta b] at h

-- `v.Select(v, b, c)`: the receiver is also the first argument.
#guard runElementAt p521Prog "P521Element.Select" [g2, g3] [0, 0, 1] [.i64 0] == some (p521SelectznzRefWith p521CmovznzU64Ref (0 : Int64).toUInt64 g3 g2)
#guard runElementAt p521Prog "P521Element.Select" [g2, g3] [0, 0, 1] [.i64 1] == some (p521SelectznzRefWith p521CmovznzU64Ref (1 : Int64).toUInt64 g3 g2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_select_alias_lit : ∀ (v0 v1 v2 v3 v4 v5 v6 v7 v8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : UInt64) (c : Int64),
    runElementAt p521Prog "P521Element.Select" [#v[v0, v1, v2, v3, v4, v5, v6, v7, v8], #v[b0, b1, b2, b3, b4, b5, b6, b7, b8]]
        [0, 0, 1] [.i64 c]
      = some (p521SelectznzRefWith p521CmovznzU64Ref c.toUInt64
          #v[b0, b1, b2, b3, b4, b5, b6, b7, b8] #v[v0, v1, v2, v3, v4, v5, v6, v7, v8])

theorem eval_select_alias (v b : Vector UInt64 9) (c : Int64) :
    runElementAt p521Prog "P521Element.Select" [v, b] [0, 0, 1] [.i64 c]
      = some (p521SelectznzRefWith p521CmovznzU64Ref c.toUInt64 b v) := by
  have h := eval_select_alias_lit v[0] v[1] v[2] v[3] v[4] v[5] v[6] v[7] v[8] b[0] b[1] b[2] b[3] b[4] b[5] b[6] b[7] b[8] c
  rwa [← vec9_eta v, ← vec9_eta b] at h

end Go.Gate.P521Eval
