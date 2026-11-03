import GoFips140Lean.Go.KernelRfl
import GoFips140Lean.Phase1.NistecFiatProg
import GoFips140Lean.Phase1.P384Ref
import GoFips140Lean.Gate.P384Rows

/-! # The P-384 Element methods through the evaluator are the references

Each method of `P384Element` (crypto/internal/fips140/nistec/fiat/p384.go at
go1.24.7), run by the evaluator from the P-384 program `p384Prog`
(GoFips140Lean/Phase1/NistecFiatProg.lean), returns the generated shallow
reference of GoFips140Lean/Phase1/P384Ref.lean applied to its operands, for
every limb vector. This is GoFips140Lean/Gate/P256Eval.lean at six limbs; see
its header for the method of proof (a `kernel_rfl` over limb literals, then
`vec6_eta`), the aliased forms, and why the right-hand sides use fiat's masked
move `p384CmovznzU64Ref`.

Before each `kernel_rfl` a `#guard` runs the same equation on two concrete
operand sets, one of them with limbs near the top of the word (so that carries
and the final subtraction are exercised) and one of them above p. -/

namespace Go.Gate.P384Eval

open Go.Phase1.NistecFiat Go.Phase1.P384Ref Go.Gate.P384Rows

/-- Concrete operands for the guards. `g3` is p + 1, above p. -/
private def g1 : Vector UInt64 6 := #v[1, 2, 3, 4, 5, 6]
private def g2 : Vector UInt64 6 := #v[0xfffffffffffffff0, 0xffffffff00000001, 0x123456789abcdef0, 0xffffffffffffffff, 0x8000000000000000, 0xfedcba9876543210]
private def g3 : Vector UInt64 6 := #v[0x100000000, 0xffffffff00000000, 0xfffffffffffffffe, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]

/-! ## `Mul` -/

#guard runElement p384Prog "P384Element.Mul" g1 [g2, g3] == some (p384MulRefWith p384CmovznzU64Ref g2 g3)
#guard runElement p384Prog "P384Element.Mul" g3 [g3, g2] == some (p384MulRefWith p384CmovznzU64Ref g3 g2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_mul_lit : ∀ e0 e1 e2 e3 e4 e5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : UInt64,
    runElement p384Prog "P384Element.Mul" #v[e0, e1, e2, e3, e4, e5] [#v[a0, a1, a2, a3, a4, a5], #v[b0, b1, b2, b3, b4, b5]]
      = some (p384MulRefWith p384CmovznzU64Ref #v[a0, a1, a2, a3, a4, a5] #v[b0, b1, b2, b3, b4, b5])

theorem eval_mul (e a b : Vector UInt64 6) :
    runElement p384Prog "P384Element.Mul" e [a, b] = some (p384MulRefWith p384CmovznzU64Ref a b) := by
  have h := eval_mul_lit e[0] e[1] e[2] e[3] e[4] e[5] a[0] a[1] a[2] a[3] a[4] a[5] b[0] b[1] b[2] b[3] b[4] b[5]
  rwa [← vec6_eta e, ← vec6_eta a, ← vec6_eta b] at h

#guard runElementAt p384Prog "P384Element.Mul" [g2] [0, 0, 0] == some (p384MulRefWith p384CmovznzU64Ref g2 g2)
#guard runElementAt p384Prog "P384Element.Mul" [g3] [0, 0, 0] == some (p384MulRefWith p384CmovznzU64Ref g3 g3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_mul_alias_lit : ∀ e0 e1 e2 e3 e4 e5 : UInt64,
    runElementAt p384Prog "P384Element.Mul" [#v[e0, e1, e2, e3, e4, e5]] [0, 0, 0]
      = some (p384MulRefWith p384CmovznzU64Ref #v[e0, e1, e2, e3, e4, e5] #v[e0, e1, e2, e3, e4, e5])

theorem eval_mul_alias (e : Vector UInt64 6) :
    runElementAt p384Prog "P384Element.Mul" [e] [0, 0, 0]
      = some (p384MulRefWith p384CmovznzU64Ref e e) := by
  have h := eval_mul_alias_lit e[0] e[1] e[2] e[3] e[4] e[5]
  rwa [← vec6_eta e] at h

/-! ## `Square` -/

#guard runElement p384Prog "P384Element.Square" g1 [g2] == some (p384SquareRefWith p384CmovznzU64Ref g2)
#guard runElement p384Prog "P384Element.Square" g2 [g3] == some (p384SquareRefWith p384CmovznzU64Ref g3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_square_lit : ∀ e0 e1 e2 e3 e4 e5 a0 a1 a2 a3 a4 a5 : UInt64,
    runElement p384Prog "P384Element.Square" #v[e0, e1, e2, e3, e4, e5] [#v[a0, a1, a2, a3, a4, a5]]
      = some (p384SquareRefWith p384CmovznzU64Ref #v[a0, a1, a2, a3, a4, a5])

theorem eval_square (e a : Vector UInt64 6) :
    runElement p384Prog "P384Element.Square" e [a]
      = some (p384SquareRefWith p384CmovznzU64Ref a) := by
  have h := eval_square_lit e[0] e[1] e[2] e[3] e[4] e[5] a[0] a[1] a[2] a[3] a[4] a[5]
  rwa [← vec6_eta e, ← vec6_eta a] at h

#guard runElementAt p384Prog "P384Element.Square" [g2] [0, 0] == some (p384SquareRefWith p384CmovznzU64Ref g2)
#guard runElementAt p384Prog "P384Element.Square" [g3] [0, 0] == some (p384SquareRefWith p384CmovznzU64Ref g3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_square_alias_lit : ∀ e0 e1 e2 e3 e4 e5 : UInt64,
    runElementAt p384Prog "P384Element.Square" [#v[e0, e1, e2, e3, e4, e5]] [0, 0]
      = some (p384SquareRefWith p384CmovznzU64Ref #v[e0, e1, e2, e3, e4, e5])

theorem eval_square_alias (e : Vector UInt64 6) :
    runElementAt p384Prog "P384Element.Square" [e] [0, 0]
      = some (p384SquareRefWith p384CmovznzU64Ref e) := by
  have h := eval_square_alias_lit e[0] e[1] e[2] e[3] e[4] e[5]
  rwa [← vec6_eta e] at h

/-! ## `Add` -/

#guard runElement p384Prog "P384Element.Add" g1 [g2, g3] == some (p384AddRefWith p384CmovznzU64Ref g2 g3)
#guard runElement p384Prog "P384Element.Add" g3 [g3, g2] == some (p384AddRefWith p384CmovznzU64Ref g3 g2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_add_lit : ∀ e0 e1 e2 e3 e4 e5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : UInt64,
    runElement p384Prog "P384Element.Add" #v[e0, e1, e2, e3, e4, e5] [#v[a0, a1, a2, a3, a4, a5], #v[b0, b1, b2, b3, b4, b5]]
      = some (p384AddRefWith p384CmovznzU64Ref #v[a0, a1, a2, a3, a4, a5] #v[b0, b1, b2, b3, b4, b5])

theorem eval_add (e a b : Vector UInt64 6) :
    runElement p384Prog "P384Element.Add" e [a, b] = some (p384AddRefWith p384CmovznzU64Ref a b) := by
  have h := eval_add_lit e[0] e[1] e[2] e[3] e[4] e[5] a[0] a[1] a[2] a[3] a[4] a[5] b[0] b[1] b[2] b[3] b[4] b[5]
  rwa [← vec6_eta e, ← vec6_eta a, ← vec6_eta b] at h

#guard runElementAt p384Prog "P384Element.Add" [g2, g3] [0, 0, 1] == some (p384AddRefWith p384CmovznzU64Ref g2 g3)
#guard runElementAt p384Prog "P384Element.Add" [g3, g1] [0, 0, 1] == some (p384AddRefWith p384CmovznzU64Ref g3 g1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_add_alias_lit : ∀ e0 e1 e2 e3 e4 e5 t0 t1 t2 t3 t4 t5 : UInt64,
    runElementAt p384Prog "P384Element.Add" [#v[e0, e1, e2, e3, e4, e5], #v[t0, t1, t2, t3, t4, t5]] [0, 0, 1]
      = some (p384AddRefWith p384CmovznzU64Ref #v[e0, e1, e2, e3, e4, e5] #v[t0, t1, t2, t3, t4, t5])

theorem eval_add_alias (e t : Vector UInt64 6) :
    runElementAt p384Prog "P384Element.Add" [e, t] [0, 0, 1]
      = some (p384AddRefWith p384CmovznzU64Ref e t) := by
  have h := eval_add_alias_lit e[0] e[1] e[2] e[3] e[4] e[5] t[0] t[1] t[2] t[3] t[4] t[5]
  rwa [← vec6_eta e, ← vec6_eta t] at h

/-! ## `Sub` -/

#guard runElement p384Prog "P384Element.Sub" g1 [g2, g3] == some (p384SubRefWith p384CmovznzU64Ref g2 g3)
#guard runElement p384Prog "P384Element.Sub" g3 [g3, g2] == some (p384SubRefWith p384CmovznzU64Ref g3 g2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_sub_lit : ∀ e0 e1 e2 e3 e4 e5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : UInt64,
    runElement p384Prog "P384Element.Sub" #v[e0, e1, e2, e3, e4, e5] [#v[a0, a1, a2, a3, a4, a5], #v[b0, b1, b2, b3, b4, b5]]
      = some (p384SubRefWith p384CmovznzU64Ref #v[a0, a1, a2, a3, a4, a5] #v[b0, b1, b2, b3, b4, b5])

theorem eval_sub (e a b : Vector UInt64 6) :
    runElement p384Prog "P384Element.Sub" e [a, b] = some (p384SubRefWith p384CmovznzU64Ref a b) := by
  have h := eval_sub_lit e[0] e[1] e[2] e[3] e[4] e[5] a[0] a[1] a[2] a[3] a[4] a[5] b[0] b[1] b[2] b[3] b[4] b[5]
  rwa [← vec6_eta e, ← vec6_eta a, ← vec6_eta b] at h

#guard runElementAt p384Prog "P384Element.Sub" [g2, g3] [0, 0, 1] == some (p384SubRefWith p384CmovznzU64Ref g2 g3)
#guard runElementAt p384Prog "P384Element.Sub" [g3, g1] [0, 0, 1] == some (p384SubRefWith p384CmovznzU64Ref g3 g1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_sub_alias_lit : ∀ e0 e1 e2 e3 e4 e5 t0 t1 t2 t3 t4 t5 : UInt64,
    runElementAt p384Prog "P384Element.Sub" [#v[e0, e1, e2, e3, e4, e5], #v[t0, t1, t2, t3, t4, t5]] [0, 0, 1]
      = some (p384SubRefWith p384CmovznzU64Ref #v[e0, e1, e2, e3, e4, e5] #v[t0, t1, t2, t3, t4, t5])

theorem eval_sub_alias (e t : Vector UInt64 6) :
    runElementAt p384Prog "P384Element.Sub" [e, t] [0, 0, 1]
      = some (p384SubRefWith p384CmovznzU64Ref e t) := by
  have h := eval_sub_alias_lit e[0] e[1] e[2] e[3] e[4] e[5] t[0] t[1] t[2] t[3] t[4] t[5]
  rwa [← vec6_eta e, ← vec6_eta t] at h

/-! ## `Select`

  `v.Select(a, b, c)` passes `b` as fiat's first input and `a` as its second,
  so the receiver becomes `b` when `c = 0` and `a` when `c = 1`. The guards
  also run `c = 2`, where fiat's mask mixes the inputs: the equation holds for
  every `c`. -/

#guard runElement p384Prog "P384Element.Select" g1 [g2, g3] [.i64 0] == some (p384SelectznzRefWith p384CmovznzU64Ref (0 : Int64).toUInt64 g3 g2)
#guard runElement p384Prog "P384Element.Select" g1 [g2, g3] [.i64 1] == some (p384SelectznzRefWith p384CmovznzU64Ref (1 : Int64).toUInt64 g3 g2)
#guard runElement p384Prog "P384Element.Select" g1 [g2, g3] [.i64 2] == some (p384SelectznzRefWith p384CmovznzU64Ref (2 : Int64).toUInt64 g3 g2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_select_lit : ∀ (v0 v1 v2 v3 v4 v5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : UInt64) (c : Int64),
    runElement p384Prog "P384Element.Select" #v[v0, v1, v2, v3, v4, v5]
        [#v[a0, a1, a2, a3, a4, a5], #v[b0, b1, b2, b3, b4, b5]] [.i64 c]
      = some (p384SelectznzRefWith p384CmovznzU64Ref c.toUInt64
          #v[b0, b1, b2, b3, b4, b5] #v[a0, a1, a2, a3, a4, a5])

theorem eval_select (v a b : Vector UInt64 6) (c : Int64) :
    runElement p384Prog "P384Element.Select" v [a, b] [.i64 c]
      = some (p384SelectznzRefWith p384CmovznzU64Ref c.toUInt64 b a) := by
  have h := eval_select_lit v[0] v[1] v[2] v[3] v[4] v[5] a[0] a[1] a[2] a[3] a[4] a[5] b[0] b[1] b[2] b[3] b[4] b[5] c
  rwa [← vec6_eta v, ← vec6_eta a, ← vec6_eta b] at h

-- `v.Select(v, b, c)`: the receiver is also the first argument.
#guard runElementAt p384Prog "P384Element.Select" [g2, g3] [0, 0, 1] [.i64 0] == some (p384SelectznzRefWith p384CmovznzU64Ref (0 : Int64).toUInt64 g3 g2)
#guard runElementAt p384Prog "P384Element.Select" [g2, g3] [0, 0, 1] [.i64 1] == some (p384SelectznzRefWith p384CmovznzU64Ref (1 : Int64).toUInt64 g3 g2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_select_alias_lit : ∀ (v0 v1 v2 v3 v4 v5 b0 b1 b2 b3 b4 b5 : UInt64) (c : Int64),
    runElementAt p384Prog "P384Element.Select" [#v[v0, v1, v2, v3, v4, v5], #v[b0, b1, b2, b3, b4, b5]]
        [0, 0, 1] [.i64 c]
      = some (p384SelectznzRefWith p384CmovznzU64Ref c.toUInt64
          #v[b0, b1, b2, b3, b4, b5] #v[v0, v1, v2, v3, v4, v5])

theorem eval_select_alias (v b : Vector UInt64 6) (c : Int64) :
    runElementAt p384Prog "P384Element.Select" [v, b] [0, 0, 1] [.i64 c]
      = some (p384SelectznzRefWith p384CmovznzU64Ref c.toUInt64 b v) := by
  have h := eval_select_alias_lit v[0] v[1] v[2] v[3] v[4] v[5] b[0] b[1] b[2] b[3] b[4] b[5] c
  rwa [← vec6_eta v, ← vec6_eta b] at h

end Go.Gate.P384Eval
