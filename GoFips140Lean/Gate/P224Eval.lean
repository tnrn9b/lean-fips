import GoFips140Lean.Go.KernelRfl
import GoFips140Lean.Phase1.NistecFiatProg
import GoFips140Lean.Phase1.P224Ref
import GoFips140Lean.Gate.P224Rows

/-! # The P-224 Element methods through the evaluator are the references

Each method of `P224Element` (crypto/internal/fips140/nistec/fiat/p224.go at
go1.24.7), run by the evaluator from the P-224 program `p224Prog`
(GoFips140Lean/Phase1/NistecFiatProg.lean), returns the generated shallow
reference of GoFips140Lean/Phase1/P224Ref.lean applied to its operands, for
every limb vector. This is GoFips140Lean/Gate/P256Eval.lean at four limbs; see
its header for the method of proof (a `kernel_rfl` over limb literals, then
`vec4_eta`), the aliased forms, and why the right-hand sides use fiat's masked
move `p224CmovznzU64Ref`.

Before each `kernel_rfl` a `#guard` runs the same equation on two concrete
operand sets, one of them with limbs near the top of the word (so that carries
and the final subtraction are exercised) and one of them above p. -/

namespace Go.Gate.P224Eval

open Go.Phase1.NistecFiat Go.Phase1.P224Ref Go.Gate.P224Rows

/-- Concrete operands for the guards. `g3` is p + 1, above p. -/
private def g1 : Vector UInt64 4 := #v[1, 2, 3, 4]
private def g2 : Vector UInt64 4 := #v[0xfffffffffffffff0, 0xffffffff00000001, 0x123456789abcdef0, 0xffffffff]
private def g3 : Vector UInt64 4 := #v[0x2, 0xffffffff00000000, 0xffffffffffffffff, 0xffffffff]

/-! ## `Mul` -/

#guard runElement p224Prog "P224Element.Mul" g1 [g2, g3] == some (p224MulRefWith p224CmovznzU64Ref g2 g3)
#guard runElement p224Prog "P224Element.Mul" g3 [g3, g2] == some (p224MulRefWith p224CmovznzU64Ref g3 g2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_mul_lit : ∀ e0 e1 e2 e3 a0 a1 a2 a3 b0 b1 b2 b3 : UInt64,
    runElement p224Prog "P224Element.Mul" #v[e0, e1, e2, e3] [#v[a0, a1, a2, a3], #v[b0, b1, b2, b3]]
      = some (p224MulRefWith p224CmovznzU64Ref #v[a0, a1, a2, a3] #v[b0, b1, b2, b3])

theorem eval_mul (e a b : Vector UInt64 4) :
    runElement p224Prog "P224Element.Mul" e [a, b] = some (p224MulRefWith p224CmovznzU64Ref a b) := by
  have h := eval_mul_lit e[0] e[1] e[2] e[3] a[0] a[1] a[2] a[3] b[0] b[1] b[2] b[3]
  rwa [← vec4_eta e, ← vec4_eta a, ← vec4_eta b] at h

#guard runElementAt p224Prog "P224Element.Mul" [g2] [0, 0, 0] == some (p224MulRefWith p224CmovznzU64Ref g2 g2)
#guard runElementAt p224Prog "P224Element.Mul" [g3] [0, 0, 0] == some (p224MulRefWith p224CmovznzU64Ref g3 g3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_mul_alias_lit : ∀ e0 e1 e2 e3 : UInt64,
    runElementAt p224Prog "P224Element.Mul" [#v[e0, e1, e2, e3]] [0, 0, 0]
      = some (p224MulRefWith p224CmovznzU64Ref #v[e0, e1, e2, e3] #v[e0, e1, e2, e3])

theorem eval_mul_alias (e : Vector UInt64 4) :
    runElementAt p224Prog "P224Element.Mul" [e] [0, 0, 0]
      = some (p224MulRefWith p224CmovznzU64Ref e e) := by
  have h := eval_mul_alias_lit e[0] e[1] e[2] e[3]
  rwa [← vec4_eta e] at h

/-! ## `Square` -/

#guard runElement p224Prog "P224Element.Square" g1 [g2] == some (p224SquareRefWith p224CmovznzU64Ref g2)
#guard runElement p224Prog "P224Element.Square" g2 [g3] == some (p224SquareRefWith p224CmovznzU64Ref g3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_square_lit : ∀ e0 e1 e2 e3 a0 a1 a2 a3 : UInt64,
    runElement p224Prog "P224Element.Square" #v[e0, e1, e2, e3] [#v[a0, a1, a2, a3]]
      = some (p224SquareRefWith p224CmovznzU64Ref #v[a0, a1, a2, a3])

theorem eval_square (e a : Vector UInt64 4) :
    runElement p224Prog "P224Element.Square" e [a]
      = some (p224SquareRefWith p224CmovznzU64Ref a) := by
  have h := eval_square_lit e[0] e[1] e[2] e[3] a[0] a[1] a[2] a[3]
  rwa [← vec4_eta e, ← vec4_eta a] at h

#guard runElementAt p224Prog "P224Element.Square" [g2] [0, 0] == some (p224SquareRefWith p224CmovznzU64Ref g2)
#guard runElementAt p224Prog "P224Element.Square" [g3] [0, 0] == some (p224SquareRefWith p224CmovznzU64Ref g3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_square_alias_lit : ∀ e0 e1 e2 e3 : UInt64,
    runElementAt p224Prog "P224Element.Square" [#v[e0, e1, e2, e3]] [0, 0]
      = some (p224SquareRefWith p224CmovznzU64Ref #v[e0, e1, e2, e3])

theorem eval_square_alias (e : Vector UInt64 4) :
    runElementAt p224Prog "P224Element.Square" [e] [0, 0]
      = some (p224SquareRefWith p224CmovznzU64Ref e) := by
  have h := eval_square_alias_lit e[0] e[1] e[2] e[3]
  rwa [← vec4_eta e] at h

/-! ## `Add` -/

#guard runElement p224Prog "P224Element.Add" g1 [g2, g3] == some (p224AddRefWith p224CmovznzU64Ref g2 g3)
#guard runElement p224Prog "P224Element.Add" g3 [g3, g2] == some (p224AddRefWith p224CmovznzU64Ref g3 g2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_add_lit : ∀ e0 e1 e2 e3 a0 a1 a2 a3 b0 b1 b2 b3 : UInt64,
    runElement p224Prog "P224Element.Add" #v[e0, e1, e2, e3] [#v[a0, a1, a2, a3], #v[b0, b1, b2, b3]]
      = some (p224AddRefWith p224CmovznzU64Ref #v[a0, a1, a2, a3] #v[b0, b1, b2, b3])

theorem eval_add (e a b : Vector UInt64 4) :
    runElement p224Prog "P224Element.Add" e [a, b] = some (p224AddRefWith p224CmovznzU64Ref a b) := by
  have h := eval_add_lit e[0] e[1] e[2] e[3] a[0] a[1] a[2] a[3] b[0] b[1] b[2] b[3]
  rwa [← vec4_eta e, ← vec4_eta a, ← vec4_eta b] at h

#guard runElementAt p224Prog "P224Element.Add" [g2, g3] [0, 0, 1] == some (p224AddRefWith p224CmovznzU64Ref g2 g3)
#guard runElementAt p224Prog "P224Element.Add" [g3, g1] [0, 0, 1] == some (p224AddRefWith p224CmovznzU64Ref g3 g1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_add_alias_lit : ∀ e0 e1 e2 e3 t0 t1 t2 t3 : UInt64,
    runElementAt p224Prog "P224Element.Add" [#v[e0, e1, e2, e3], #v[t0, t1, t2, t3]] [0, 0, 1]
      = some (p224AddRefWith p224CmovznzU64Ref #v[e0, e1, e2, e3] #v[t0, t1, t2, t3])

theorem eval_add_alias (e t : Vector UInt64 4) :
    runElementAt p224Prog "P224Element.Add" [e, t] [0, 0, 1]
      = some (p224AddRefWith p224CmovznzU64Ref e t) := by
  have h := eval_add_alias_lit e[0] e[1] e[2] e[3] t[0] t[1] t[2] t[3]
  rwa [← vec4_eta e, ← vec4_eta t] at h

/-! ## `Sub` -/

#guard runElement p224Prog "P224Element.Sub" g1 [g2, g3] == some (p224SubRefWith p224CmovznzU64Ref g2 g3)
#guard runElement p224Prog "P224Element.Sub" g3 [g3, g2] == some (p224SubRefWith p224CmovznzU64Ref g3 g2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_sub_lit : ∀ e0 e1 e2 e3 a0 a1 a2 a3 b0 b1 b2 b3 : UInt64,
    runElement p224Prog "P224Element.Sub" #v[e0, e1, e2, e3] [#v[a0, a1, a2, a3], #v[b0, b1, b2, b3]]
      = some (p224SubRefWith p224CmovznzU64Ref #v[a0, a1, a2, a3] #v[b0, b1, b2, b3])

theorem eval_sub (e a b : Vector UInt64 4) :
    runElement p224Prog "P224Element.Sub" e [a, b] = some (p224SubRefWith p224CmovznzU64Ref a b) := by
  have h := eval_sub_lit e[0] e[1] e[2] e[3] a[0] a[1] a[2] a[3] b[0] b[1] b[2] b[3]
  rwa [← vec4_eta e, ← vec4_eta a, ← vec4_eta b] at h

#guard runElementAt p224Prog "P224Element.Sub" [g2, g3] [0, 0, 1] == some (p224SubRefWith p224CmovznzU64Ref g2 g3)
#guard runElementAt p224Prog "P224Element.Sub" [g3, g1] [0, 0, 1] == some (p224SubRefWith p224CmovznzU64Ref g3 g1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_sub_alias_lit : ∀ e0 e1 e2 e3 t0 t1 t2 t3 : UInt64,
    runElementAt p224Prog "P224Element.Sub" [#v[e0, e1, e2, e3], #v[t0, t1, t2, t3]] [0, 0, 1]
      = some (p224SubRefWith p224CmovznzU64Ref #v[e0, e1, e2, e3] #v[t0, t1, t2, t3])

theorem eval_sub_alias (e t : Vector UInt64 4) :
    runElementAt p224Prog "P224Element.Sub" [e, t] [0, 0, 1]
      = some (p224SubRefWith p224CmovznzU64Ref e t) := by
  have h := eval_sub_alias_lit e[0] e[1] e[2] e[3] t[0] t[1] t[2] t[3]
  rwa [← vec4_eta e, ← vec4_eta t] at h

/-! ## `Select`

  `v.Select(a, b, c)` passes `b` as fiat's first input and `a` as its second,
  so the receiver becomes `b` when `c = 0` and `a` when `c = 1`. The guards
  also run `c = 2`, where fiat's mask mixes the inputs: the equation holds for
  every `c`. -/

#guard runElement p224Prog "P224Element.Select" g1 [g2, g3] [.i64 0] == some (p224SelectznzRefWith p224CmovznzU64Ref (0 : Int64).toUInt64 g3 g2)
#guard runElement p224Prog "P224Element.Select" g1 [g2, g3] [.i64 1] == some (p224SelectznzRefWith p224CmovznzU64Ref (1 : Int64).toUInt64 g3 g2)
#guard runElement p224Prog "P224Element.Select" g1 [g2, g3] [.i64 2] == some (p224SelectznzRefWith p224CmovznzU64Ref (2 : Int64).toUInt64 g3 g2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_select_lit : ∀ (v0 v1 v2 v3 a0 a1 a2 a3 b0 b1 b2 b3 : UInt64) (c : Int64),
    runElement p224Prog "P224Element.Select" #v[v0, v1, v2, v3]
        [#v[a0, a1, a2, a3], #v[b0, b1, b2, b3]] [.i64 c]
      = some (p224SelectznzRefWith p224CmovznzU64Ref c.toUInt64
          #v[b0, b1, b2, b3] #v[a0, a1, a2, a3])

theorem eval_select (v a b : Vector UInt64 4) (c : Int64) :
    runElement p224Prog "P224Element.Select" v [a, b] [.i64 c]
      = some (p224SelectznzRefWith p224CmovznzU64Ref c.toUInt64 b a) := by
  have h := eval_select_lit v[0] v[1] v[2] v[3] a[0] a[1] a[2] a[3] b[0] b[1] b[2] b[3] c
  rwa [← vec4_eta v, ← vec4_eta a, ← vec4_eta b] at h

-- `v.Select(v, b, c)`: the receiver is also the first argument.
#guard runElementAt p224Prog "P224Element.Select" [g2, g3] [0, 0, 1] [.i64 0] == some (p224SelectznzRefWith p224CmovznzU64Ref (0 : Int64).toUInt64 g3 g2)
#guard runElementAt p224Prog "P224Element.Select" [g2, g3] [0, 0, 1] [.i64 1] == some (p224SelectznzRefWith p224CmovznzU64Ref (1 : Int64).toUInt64 g3 g2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl eval_select_alias_lit : ∀ (v0 v1 v2 v3 b0 b1 b2 b3 : UInt64) (c : Int64),
    runElementAt p224Prog "P224Element.Select" [#v[v0, v1, v2, v3], #v[b0, b1, b2, b3]]
        [0, 0, 1] [.i64 c]
      = some (p224SelectznzRefWith p224CmovznzU64Ref c.toUInt64
          #v[b0, b1, b2, b3] #v[v0, v1, v2, v3])

theorem eval_select_alias (v b : Vector UInt64 4) (c : Int64) :
    runElementAt p224Prog "P224Element.Select" [v, b] [0, 0, 1] [.i64 c]
      = some (p224SelectznzRefWith p224CmovznzU64Ref c.toUInt64 b v) := by
  have h := eval_select_alias_lit v[0] v[1] v[2] v[3] b[0] b[1] b[2] b[3] c
  rwa [← vec4_eta v, ← vec4_eta b] at h

end Go.Gate.P224Eval
