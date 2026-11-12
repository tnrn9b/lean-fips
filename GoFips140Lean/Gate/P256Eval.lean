import GoFips140Lean.Go.KernelRfl
import GoFips140Lean.Phase1.NistecFiatProg
import GoFips140Lean.Phase1.P256Ref
import GoFips140Lean.Gate.P256Rows

/-! # The P-256 Element methods through the evaluator are the references

Each method of `P256Element` (crypto/internal/fips140/nistec/fiat/p256.go at
go1.24.7), run by the evaluator from the P-256 program `p256Prog`
(GoFips140Lean/Phase1/NistecFiatProg.lean), returns the generated shallow
reference of GoFips140Lean/Phase1/P256Ref.lean applied to its operands, for
every limb vector:

* `e.Add(a, b)`, `e.Sub(a, b)`, `e.Mul(a, b)`, `e.Square(a)`: the receiver
  becomes `p256AddRefWith … a b`, and so on;
* `v.Select(a, b, c)`, which is `p256Selectznz(&v.x, p256Uint1(c), &b.x,
  &a.x)`: the receiver becomes `p256SelectznzRefWith … c.toUInt64 b a`. The
  equality holds for every `c`; the restriction to `c ∈ {0, 1}` is needed
  only to read the result as a choice between `a` and `b`.

Each is also stated for the aliased call, where the receiver is an operand:
`e.Mul(e, e)`, `e.Add(e, t)`, `e.Sub(e, t)`, `e.Square(e)` and
`v.Select(v, b, c)`. These hold because each fiat function reads all its
inputs before its first write to the output.

The right-hand sides use fiat's own masked move `p256CmovznzU64Ref`, which
is what the evaluator runs; GoFips140Lean/Gate/P256Rows.lean carries each to
the form with `cmov` (`p256MulRefWith_cmov` and the others).

## How they are checked

Each `_lit` theorem is a definitional equality over limb literals
`#v[x0, x1, x2, x3]` with the limbs universally quantified. It is added by
`kernel_rfl` (Go/KernelRfl.lean), so the kernel alone checks it; the
elaborator's unifier never sees the evaluator's term. The literals are
needed: with a variable `e : Vector UInt64 4` the harness's `e.toList` does
not reduce, so the two sides are not definitionally equal. The vector form
of each then follows by `vec4_eta`, which rewrites a vector into the literal
of its own limbs. -/

namespace Go.Gate.P256Eval

open Go.Phase1.NistecFiat Go.Phase1.P256Ref Go.Gate.P256Rows

/-- Concrete operands for the guards. `g3` is p + 1, above p. -/
private def g1 : Vector UInt64 4 := #v[1, 2, 3, 4]
private def g2 : Vector UInt64 4 := #v[0xfffffffffffffff0, 0xfffffffe, 0x123456789abcdef0, 0xffffffff00000000]
private def g3 : Vector UInt64 4 := #v[0x0, 0xffffffff, 0x0, 0xffffffff00000001]

/-! ## `Mul` -/

#guard runElement p256Prog "P256Element.Mul" g1 [g2, g3] == some (p256MulRefWith p256CmovznzU64Ref g2 g3)
#guard runElement p256Prog "P256Element.Mul" g3 [g3, g2] == some (p256MulRefWith p256CmovznzU64Ref g3 g2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl eval_mul_lit : ∀ e0 e1 e2 e3 a0 a1 a2 a3 b0 b1 b2 b3 : UInt64,
    runElement p256Prog "P256Element.Mul" #v[e0, e1, e2, e3] [#v[a0, a1, a2, a3], #v[b0, b1, b2, b3]]
      = some (p256MulRefWith p256CmovznzU64Ref #v[a0, a1, a2, a3] #v[b0, b1, b2, b3])

theorem eval_mul (e a b : Vector UInt64 4) :
    runElement p256Prog "P256Element.Mul" e [a, b] = some (p256MulRefWith p256CmovznzU64Ref a b) := by
  have h := eval_mul_lit e[0] e[1] e[2] e[3] a[0] a[1] a[2] a[3] b[0] b[1] b[2] b[3]
  rwa [← vec4_eta e, ← vec4_eta a, ← vec4_eta b] at h

#guard runElementAt p256Prog "P256Element.Mul" [g2] [0, 0, 0] == some (p256MulRefWith p256CmovznzU64Ref g2 g2)
#guard runElementAt p256Prog "P256Element.Mul" [g3] [0, 0, 0] == some (p256MulRefWith p256CmovznzU64Ref g3 g3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl eval_mul_alias_lit : ∀ e0 e1 e2 e3 : UInt64,
    runElementAt p256Prog "P256Element.Mul" [#v[e0, e1, e2, e3]] [0, 0, 0]
      = some (p256MulRefWith p256CmovznzU64Ref #v[e0, e1, e2, e3] #v[e0, e1, e2, e3])

theorem eval_mul_alias (e : Vector UInt64 4) :
    runElementAt p256Prog "P256Element.Mul" [e] [0, 0, 0]
      = some (p256MulRefWith p256CmovznzU64Ref e e) := by
  have h := eval_mul_alias_lit e[0] e[1] e[2] e[3]
  rwa [← vec4_eta e] at h

/-! ## `Square` -/

#guard runElement p256Prog "P256Element.Square" g1 [g2] == some (p256SquareRefWith p256CmovznzU64Ref g2)
#guard runElement p256Prog "P256Element.Square" g2 [g3] == some (p256SquareRefWith p256CmovznzU64Ref g3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl eval_square_lit : ∀ e0 e1 e2 e3 a0 a1 a2 a3 : UInt64,
    runElement p256Prog "P256Element.Square" #v[e0, e1, e2, e3] [#v[a0, a1, a2, a3]]
      = some (p256SquareRefWith p256CmovznzU64Ref #v[a0, a1, a2, a3])

theorem eval_square (e a : Vector UInt64 4) :
    runElement p256Prog "P256Element.Square" e [a]
      = some (p256SquareRefWith p256CmovznzU64Ref a) := by
  have h := eval_square_lit e[0] e[1] e[2] e[3] a[0] a[1] a[2] a[3]
  rwa [← vec4_eta e, ← vec4_eta a] at h

#guard runElementAt p256Prog "P256Element.Square" [g2] [0, 0] == some (p256SquareRefWith p256CmovznzU64Ref g2)
#guard runElementAt p256Prog "P256Element.Square" [g3] [0, 0] == some (p256SquareRefWith p256CmovznzU64Ref g3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl eval_square_alias_lit : ∀ e0 e1 e2 e3 : UInt64,
    runElementAt p256Prog "P256Element.Square" [#v[e0, e1, e2, e3]] [0, 0]
      = some (p256SquareRefWith p256CmovznzU64Ref #v[e0, e1, e2, e3])

theorem eval_square_alias (e : Vector UInt64 4) :
    runElementAt p256Prog "P256Element.Square" [e] [0, 0]
      = some (p256SquareRefWith p256CmovznzU64Ref e) := by
  have h := eval_square_alias_lit e[0] e[1] e[2] e[3]
  rwa [← vec4_eta e] at h

/-! ## `Add` -/

#guard runElement p256Prog "P256Element.Add" g1 [g2, g3] == some (p256AddRefWith p256CmovznzU64Ref g2 g3)
#guard runElement p256Prog "P256Element.Add" g3 [g3, g2] == some (p256AddRefWith p256CmovznzU64Ref g3 g2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl eval_add_lit : ∀ e0 e1 e2 e3 a0 a1 a2 a3 b0 b1 b2 b3 : UInt64,
    runElement p256Prog "P256Element.Add" #v[e0, e1, e2, e3] [#v[a0, a1, a2, a3], #v[b0, b1, b2, b3]]
      = some (p256AddRefWith p256CmovznzU64Ref #v[a0, a1, a2, a3] #v[b0, b1, b2, b3])

theorem eval_add (e a b : Vector UInt64 4) :
    runElement p256Prog "P256Element.Add" e [a, b] = some (p256AddRefWith p256CmovznzU64Ref a b) := by
  have h := eval_add_lit e[0] e[1] e[2] e[3] a[0] a[1] a[2] a[3] b[0] b[1] b[2] b[3]
  rwa [← vec4_eta e, ← vec4_eta a, ← vec4_eta b] at h

#guard runElementAt p256Prog "P256Element.Add" [g2, g3] [0, 0, 1] == some (p256AddRefWith p256CmovznzU64Ref g2 g3)
#guard runElementAt p256Prog "P256Element.Add" [g3, g1] [0, 0, 1] == some (p256AddRefWith p256CmovznzU64Ref g3 g1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl eval_add_alias_lit : ∀ e0 e1 e2 e3 t0 t1 t2 t3 : UInt64,
    runElementAt p256Prog "P256Element.Add" [#v[e0, e1, e2, e3], #v[t0, t1, t2, t3]] [0, 0, 1]
      = some (p256AddRefWith p256CmovznzU64Ref #v[e0, e1, e2, e3] #v[t0, t1, t2, t3])

theorem eval_add_alias (e t : Vector UInt64 4) :
    runElementAt p256Prog "P256Element.Add" [e, t] [0, 0, 1]
      = some (p256AddRefWith p256CmovznzU64Ref e t) := by
  have h := eval_add_alias_lit e[0] e[1] e[2] e[3] t[0] t[1] t[2] t[3]
  rwa [← vec4_eta e, ← vec4_eta t] at h

/-! ## `Sub` -/

#guard runElement p256Prog "P256Element.Sub" g1 [g2, g3] == some (p256SubRefWith p256CmovznzU64Ref g2 g3)
#guard runElement p256Prog "P256Element.Sub" g3 [g3, g2] == some (p256SubRefWith p256CmovznzU64Ref g3 g2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl eval_sub_lit : ∀ e0 e1 e2 e3 a0 a1 a2 a3 b0 b1 b2 b3 : UInt64,
    runElement p256Prog "P256Element.Sub" #v[e0, e1, e2, e3] [#v[a0, a1, a2, a3], #v[b0, b1, b2, b3]]
      = some (p256SubRefWith p256CmovznzU64Ref #v[a0, a1, a2, a3] #v[b0, b1, b2, b3])

theorem eval_sub (e a b : Vector UInt64 4) :
    runElement p256Prog "P256Element.Sub" e [a, b] = some (p256SubRefWith p256CmovznzU64Ref a b) := by
  have h := eval_sub_lit e[0] e[1] e[2] e[3] a[0] a[1] a[2] a[3] b[0] b[1] b[2] b[3]
  rwa [← vec4_eta e, ← vec4_eta a, ← vec4_eta b] at h

#guard runElementAt p256Prog "P256Element.Sub" [g2, g3] [0, 0, 1] == some (p256SubRefWith p256CmovznzU64Ref g2 g3)
#guard runElementAt p256Prog "P256Element.Sub" [g3, g1] [0, 0, 1] == some (p256SubRefWith p256CmovznzU64Ref g3 g1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl eval_sub_alias_lit : ∀ e0 e1 e2 e3 t0 t1 t2 t3 : UInt64,
    runElementAt p256Prog "P256Element.Sub" [#v[e0, e1, e2, e3], #v[t0, t1, t2, t3]] [0, 0, 1]
      = some (p256SubRefWith p256CmovznzU64Ref #v[e0, e1, e2, e3] #v[t0, t1, t2, t3])

theorem eval_sub_alias (e t : Vector UInt64 4) :
    runElementAt p256Prog "P256Element.Sub" [e, t] [0, 0, 1]
      = some (p256SubRefWith p256CmovznzU64Ref e t) := by
  have h := eval_sub_alias_lit e[0] e[1] e[2] e[3] t[0] t[1] t[2] t[3]
  rwa [← vec4_eta e, ← vec4_eta t] at h

/-! ## `Select`

  `v.Select(a, b, c)` passes `b` as fiat's first input and `a` as its second,
  so the receiver becomes `b` when `c = 0` and `a` when `c = 1`. -/

#guard runElement p256Prog "P256Element.Select" g1 [g2, g3] [.i64 0] == some (p256SelectznzRefWith p256CmovznzU64Ref (0 : Int64).toUInt64 g3 g2)
#guard runElement p256Prog "P256Element.Select" g1 [g2, g3] [.i64 1] == some (p256SelectznzRefWith p256CmovznzU64Ref (1 : Int64).toUInt64 g3 g2)
#guard runElement p256Prog "P256Element.Select" g1 [g2, g3] [.i64 2] == some (p256SelectznzRefWith p256CmovznzU64Ref (2 : Int64).toUInt64 g3 g2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl eval_select_lit : ∀ (v0 v1 v2 v3 a0 a1 a2 a3 b0 b1 b2 b3 : UInt64) (c : Int64),
    runElement p256Prog "P256Element.Select" #v[v0, v1, v2, v3]
        [#v[a0, a1, a2, a3], #v[b0, b1, b2, b3]] [.i64 c]
      = some (p256SelectznzRefWith p256CmovznzU64Ref c.toUInt64
          #v[b0, b1, b2, b3] #v[a0, a1, a2, a3])

theorem eval_select (v a b : Vector UInt64 4) (c : Int64) :
    runElement p256Prog "P256Element.Select" v [a, b] [.i64 c]
      = some (p256SelectznzRefWith p256CmovznzU64Ref c.toUInt64 b a) := by
  have h := eval_select_lit v[0] v[1] v[2] v[3] a[0] a[1] a[2] a[3] b[0] b[1] b[2] b[3] c
  rwa [← vec4_eta v, ← vec4_eta a, ← vec4_eta b] at h

-- `v.Select(v, b, c)`: the receiver is also the first argument.
#guard runElementAt p256Prog "P256Element.Select" [g2, g3] [0, 0, 1] [.i64 0] == some (p256SelectznzRefWith p256CmovznzU64Ref (0 : Int64).toUInt64 g3 g2)
#guard runElementAt p256Prog "P256Element.Select" [g2, g3] [0, 0, 1] [.i64 1] == some (p256SelectznzRefWith p256CmovznzU64Ref (1 : Int64).toUInt64 g3 g2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl eval_select_alias_lit : ∀ (v0 v1 v2 v3 b0 b1 b2 b3 : UInt64) (c : Int64),
    runElementAt p256Prog "P256Element.Select" [#v[v0, v1, v2, v3], #v[b0, b1, b2, b3]]
        [0, 0, 1] [.i64 c]
      = some (p256SelectznzRefWith p256CmovznzU64Ref c.toUInt64
          #v[b0, b1, b2, b3] #v[v0, v1, v2, v3])

theorem eval_select_alias (v b : Vector UInt64 4) (c : Int64) :
    runElementAt p256Prog "P256Element.Select" [v, b] [0, 0, 1] [.i64 c]
      = some (p256SelectznzRefWith p256CmovznzU64Ref c.toUInt64 b v) := by
  have h := eval_select_alias_lit v[0] v[1] v[2] v[3] b[0] b[1] b[2] b[3] c
  rwa [← vec4_eta v, ← vec4_eta b] at h

end Go.Gate.P256Eval
