import GoFips140Lean.Go.KernelRfl
import GoFips140Lean.Phase1.NistecFiatProg
import GoFips140Lean.Phase1.P521Ref
import GoFips140Lean.Gate.P521Rows
import GoFips140Lean.Gate.P521BodySplit
import GoFips140Lean.Compose.Calls

/-! # The P-521 Element methods through the evaluator are the references

Each method of `P521Element` (crypto/internal/fips140/nistec/fiat/p521.go
at go1.24.7), run by the evaluator from the P-521 program `p521Prog`
(GoFips140Lean/Phase1/NistecFiatProg.lean), returns the generated shallow
reference of GoFips140Lean/Phase1/P521Ref.lean applied to its operands, for
every limb vector. The statements are those of
GoFips140Lean/Gate/P384Eval.lean at nine limbs.

`Add`, `Sub` and `Select` are proved as for the other curves (see
GoFips140Lean/Gate/P256Eval.lean): a `kernel_rfl` over limb literals, then
`vec9_eta`; the right-hand sides use fiat's masked move `p521CmovznzU64Ref`.

`Mul` and `Square` are not one `kernel_rfl`: each calls a fiat function of
1510 statements, too large to check whole. They are composed instead:

* `mulBody` / `squareBody`: the callee's body from any state whose
  environment binds only the parameters. It is the row pieces of
  GoFips140Lean/Gate/P521MulRows.lean in order (`p521MulFn_eq`,
  GoFips140Lean/Gate/P521BodySplit.lean), chained by `chainStep`, and then
  the tail (`tailAny`). The pieces' names are kept apart by their numbers
  (`rowOk`): fiat numbers its locals in order, and each piece declares the
  names of one interval.
* `mulStub` / `squareStub`: a call into `p521Mul` or `p521Square` answered
  by reading the operands and writing `F a b` at the receiver.
  `fieldStubs_sound` shows, from the body theorems, that with fiat's
  reference as `F` the answer is the call's outcome, for any pointers
  outside the callee's frame, equal or not.
* `mulWrap_lit` and its kin: the method's run, with the stub in place of the
  body, for every `F` and every limb literal. These `kernel_rfl` checks
  reduce the two-statement method and the call frame, not the callee.

Before each `kernel_rfl` a `#guard` runs the same equation on two concrete
operand sets, one of them with limbs near the top of the word (so that carries
and the final subtraction are exercised) and one of them above p. The
`eval_*` theorems of `Mul` and `Square` are preceded by the guards of
GoFips140Lean/Gate/P384Eval.lean at nine limbs, which run the evaluator on the
whole body. -/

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


/-! # `Mul` and `Square`, composed from the row pieces -/

namespace Go.Gate.P521Eval

open Go Go.Compose Go.Arith Go.Phase1.NistecFiat Go.Phase1.NistecFiat.Src Go.Gate.P521Rows
  Go.Gate.P521MulRows Go.Gate.P521BodySplit
open Go.Phase1.P521Ref (p521CmovznzU64Ref p521MulRefWith p521SquareRefWith)

/-! ## The accumulator a row leaves, by the names that hold it -/

/-- The names of an accumulator's ten words. -/
structure AccNames where
  l0 : String
  l1 : String
  l2 : String
  l3 : String
  l4 : String
  l5 : String
  l6 : String
  l7 : String
  l8 : String
  h : String

def AccNames.list (n : AccNames) : List String :=
  [n.l0, n.l1, n.l2, n.l3, n.l4, n.l5, n.l6, n.l7, n.l8, n.h]

/-- The accumulator held by the names `n`, if each holds a word. -/
def accOut (n : AccNames) (env : List (String × GoValue)) : Option (Acc 9) := do
  let l0 ← u64At env n.l0
  let l1 ← u64At env n.l1
  let l2 ← u64At env n.l2
  let l3 ← u64At env n.l3
  let l4 ← u64At env n.l4
  let l5 ← u64At env n.l5
  let l6 ← u64At env n.l6
  let l7 ← u64At env n.l7
  let l8 ← u64At env n.l8
  let h ← u64At env n.h
  some ⟨#v[l0, l1, l2, l3, l4, l5, l6, l7, l8], h⟩

/-- Reads of the names `n`, each with its word of `acc`. -/
def accReads (n : AccNames) (acc : Acc 9) : List (GoExpr × GoValue) :=
  [(.var n.l0, .u64 acc.lo[0]), (.var n.l1, .u64 acc.lo[1]), (.var n.l2, .u64 acc.lo[2]),
   (.var n.l3, .u64 acc.lo[3]), (.var n.l4, .u64 acc.lo[4]), (.var n.l5, .u64 acc.lo[5]),
   (.var n.l6, .u64 acc.lo[6]), (.var n.l7, .u64 acc.lo[7]), (.var n.l8, .u64 acc.lo[8]),
   (.var n.h, .u64 acc.hi)]

theorem accOut_spec {n : AccNames} {env : List (String × GoValue)} {acc : Acc 9}
    (h : accOut n env = some acc) :
    ∀ q ∈ accReads n acc, ∃ y, y ∈ n.list ∧ q.1 = .var y ∧ env.lookup y = some q.2 := by
  unfold accOut at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨w0, h0, w1, h1, w2, h2, w3, h3, w4, h4, w5, h5, w6, h6, w7, h7, w8, h8, w9, h9, rfl⟩ := h
  intro q hq
  simp only [accReads, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨n.l0, by simp [AccNames.list], rfl, u64At_lookup h0⟩
  · exact ⟨n.l1, by simp [AccNames.list], rfl, u64At_lookup h1⟩
  · exact ⟨n.l2, by simp [AccNames.list], rfl, u64At_lookup h2⟩
  · exact ⟨n.l3, by simp [AccNames.list], rfl, u64At_lookup h3⟩
  · exact ⟨n.l4, by simp [AccNames.list], rfl, u64At_lookup h4⟩
  · exact ⟨n.l5, by simp [AccNames.list], rfl, u64At_lookup h5⟩
  · exact ⟨n.l6, by simp [AccNames.list], rfl, u64At_lookup h6⟩
  · exact ⟨n.l7, by simp [AccNames.list], rfl, u64At_lookup h7⟩
  · exact ⟨n.l8, by simp [AccNames.list], rfl, u64At_lookup h8⟩
  · exact ⟨n.h, by simp [AccNames.list], rfl, u64At_lookup h9⟩

theorem u64At_append_of_some {ext env : List (String × GoValue)} {y : String} {w : UInt64}
    (h : u64At ext y = some w) : u64At (ext ++ env) y = some w := by
  have := u64At_lookup h
  simp [u64At, lookup_append_some (B := env) this]

/-- The accumulator read in bindings is read the same with more behind them. -/
theorem accOut_append {n : AccNames} {ext env : List (String × GoValue)} {acc : Acc 9}
    (h : accOut n ext = some acc) : accOut n (ext ++ env) = some acc := by
  unfold accOut at h ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨w0, h0, w1, h1, w2, h2, w3, h3, w4, h4, w5, h5, w6, h6, w7, h7, w8, h8, w9, h9, rfl⟩ := h
  simp only [Option.bind_eq_bind, u64At_append_of_some h0, u64At_append_of_some h1,
    u64At_append_of_some h2, u64At_append_of_some h3, u64At_append_of_some h4,
    u64At_append_of_some h5, u64At_append_of_some h6, u64At_append_of_some h7,
    u64At_append_of_some h8, u64At_append_of_some h9, Option.bind_some]

/-! ## A row's reads, and a row from any state -/

/-- `p[k]`, as lowered: the word `(*p)[k]`. -/
abbrev ld (p : String) (k : Nat) : GoExpr := .load (.idx (.deref (.var p)) (.lit k))

/-- The nine words read through `p`, with the limbs `b`. -/
def ldReads (p : String) (b : Vector UInt64 9) : List (GoExpr × GoValue) :=
  [(ld p 0, .u64 b[0]), (ld p 1, .u64 b[1]), (ld p 2, .u64 b[2]), (ld p 3, .u64 b[3]),
   (ld p 4, .u64 b[4]), (ld p 5, .u64 b[5]), (ld p 6, .u64 b[6]), (ld p 7, .u64 b[7]),
   (ld p 8, .u64 b[8])]

/-- A Montgomery row's reads: its limb `x`, the accumulator `n` and the
    other operand through `p`. -/
def rowReads (x : String) (n : AccNames) (p : String) (ai : UInt64) (acc : Acc 9)
    (b : Vector UInt64 9) : List (GoExpr × GoValue) :=
  (.var x, .u64 ai) :: (accReads n acc ++ ldReads p b)

/-- The statement of a row piece from any state (`P521MulRows.mulRow1`, …),
    with its names: the statements `S` declare `D`, read the limb `x`, the
    accumulator `nIn` and the operand through `p`, and leave the accumulator
    `nOut`. -/
def RowSpec (S : List GoStmt) (D : List String) (x : String) (nIn nOut : AccNames) (p : String) :
    Prop :=
  ∀ (st : State) (calls : Calls) (ai : UInt64) (acc : Acc 9) (b : Vector UInt64 9),
    (∀ y ∈ D, st.env.lookup y = none) →
    (∀ ext, KeysIn D ext → ∀ q ∈ rowReads x nIn p ai acc b,
      evalExpr (extEnv st ext) q.1 = some q.2) →
    ∃ ext, KeysIn D ext ∧ evalStmtList st S calls = .ok (extEnv st ext, .fallthrough) ∧
      accOut nOut ext = some (montRow Curves.p521.p Curves.p521.m' acc ai b)


/-! ## Names kept apart, by their numbers

  fiat names its locals `x1`, `x2`, …, in order, and each row piece declares
  the names in one interval (row 0: `x1` to `x99`; row 1: `x100` to `x210`;
  …; the tail's final subtraction: `x988` to `x1007`). So two pieces' names
  are apart because their numbers are, and each piece is checked once
  against its interval rather than against every name before it. -/

/-- The number in a name `x<digits>`, and 0 for any other name. -/
def nameNum (y : String) : Nat :=
  match y.toList with
  | 'x' :: ds => ds.foldl (fun n c => n * 10 + (c.toNat - 48)) 0
  | _ => 0

/-- The parameters of `p521Mul` (`p521Square` has the first two). -/
def params3 : List String := ["out1", "arg1", "arg2"]

/-- The limbs of `arg1` that row 0 loads for the later rows. -/
def loads : List String := ["x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8"]

#guard params3.all (fun y => nameNum y == 0)

theorem params_num : params3.all (fun y => nameNum y == 0) = true := by
  decide +kernel

theorem params_num' : ∀ y ∈ params3, nameNum y = 0 := by
  have := params_num
  simp only [List.all_eq_true, beq_iff_eq] at this
  exact this

/-- Every name of `D` has its number in `[lo, hi)`. -/
def rangeOk (D : List String) (lo hi : Nat) : Bool :=
  D.all (fun y => lo ≤ nameNum y && nameNum y < hi)

theorem rangeOk_spec {D : List String} {lo hi : Nat} (h : rangeOk D lo hi = true) :
    ∀ y ∈ D, lo ≤ nameNum y ∧ nameNum y < hi := by
  simpa [rangeOk] using h

/-- What a row piece needs of its names: its names `D` are numbered in
    `[lo, hi)`, above every parameter (numbered 0); its limb `x` is a load;
    the accumulator `n` it reads, and the loads, are numbered below `lo`;
    it reads through a parameter `p`. -/
def rowOk (D : List String) (lo hi : Nat) (x : String) (n : AccNames) (p : String) : Bool :=
  0 < lo && lo ≤ hi && rangeOk D lo hi && loads.contains x &&
    n.list.all (fun y => nameNum y < lo) && params3.contains p &&
    loads.all (fun y => nameNum y < lo)

theorem rowOk_spec {D : List String} {lo hi : Nat} {x : String} {n : AccNames} {p : String}
    (h : rowOk D lo hi x n p = true) :
    0 < lo ∧ lo ≤ hi ∧ (∀ y ∈ D, lo ≤ nameNum y ∧ nameNum y < hi) ∧ x ∈ loads ∧
      (∀ y ∈ n.list, nameNum y < lo) ∧ p ∈ params3 ∧ (∀ y ∈ loads, nameNum y < lo) := by
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, h2, rangeOk_spec h3, by simpa using h4, by simpa using h5, by simpa using h6,
    by simpa using h7⟩

theorem lookup_none_of_lt {E : List (String × GoValue)} {lo : Nat} {y : String}
    (h : ∀ q ∈ E, nameNum q.1 < lo) (hy : lo ≤ nameNum y) : E.lookup y = none := by
  apply lookup_eq_none_of_not_mem
  intro hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
  have := h q hq
  omega

theorem lookup_chain {ext E env : List (String × GoValue)} {D : List String} {y : String}
    {w : GoValue} (hk : KeysIn D ext) (hy : y ∉ D) (h : E.lookup y = some w) :
    ((ext ++ E) ++ env).lookup y = some w := by
  rw [List.append_assoc, lookup_append_of_none_left _ _ _ (lookup_none_of_keysIn hk hy)]
  exact lookup_append_some h

/-! ## The chain of rows -/

/-- What the chain of rows keeps: the bindings `E` put so far are of names
    numbered below `lo`, bind no parameter, and hold the loads as row 0 left
    them (`ext0`). -/
def ChainInv (lo : Nat) (E ext0 : List (String × GoValue)) : Prop :=
  (∀ q ∈ E, nameNum q.1 < lo) ∧ (∀ y ∈ params3, E.lookup y = none) ∧
    (∀ y ∈ loads, E.lookup y = ext0.lookup y)

/-- **One row of the chain.** From the state `σ` with the bindings `E` of
    the rows before in front, a row piece runs and puts its own bindings in
    front of them, and the chain's invariant holds again, one interval on. -/
theorem chainStep {S : List GoStmt} {D : List String} {x : String} {nIn nOut : AccNames}
    {p : String} (hrow : RowSpec S D x nIn nOut p) {lo hi : Nat}
    (hok : rowOk D lo hi x nIn p = true) (σ : State) (calls : Calls)
    (hσ : ∀ y, y ∉ params3 → σ.env.lookup y = none)
    (E ext0 : List (String × GoValue)) (hinv : ChainInv lo E ext0)
    (ai : UInt64) (acc : Acc 9) (b : Vector UInt64 9)
    (hx : ext0.lookup x = some (.u64 ai)) (hacc : accOut nIn E = some acc)
    (hb : ∀ E', E'.lookup p = none → ∀ q ∈ ldReads p b, evalExpr (extEnv σ E') q.1 = some q.2) :
    ∃ ext, ChainInv hi (ext ++ E) ext0 ∧
      evalStmtList (extEnv σ E) S calls = .ok (extEnv σ (ext ++ E), .fallthrough) ∧
      accOut nOut (ext ++ E) = some (montRow Curves.p521.p Curves.p521.m' acc ai b) := by
  obtain ⟨hlo, hlohi, hD, hxL, hnD, hpP, hLD⟩ := rowOk_spec hok
  obtain ⟨hE, hpar, hload⟩ := hinv
  have notD : ∀ y, nameNum y < lo → y ∉ D := fun y hy hm => by
    have := (hD y hm).1
    omega
  have parD : ∀ y ∈ params3, y ∉ D := fun y hy => notD y (by rw [params_num' y hy]; exact hlo)
  have hfresh : ∀ y ∈ D, (extEnv σ E).env.lookup y = none := by
    intro y hy
    simp only [extEnv]
    rw [lookup_append_of_none_left _ _ _ (lookup_none_of_lt hE (hD y hy).1)]
    exact hσ y (fun hm => parD y hm hy)
  have hR : ∀ ext, KeysIn D ext → ∀ q ∈ rowReads x nIn p ai acc b,
      evalExpr (extEnv (extEnv σ E) ext) q.1 = some q.2 := by
    intro ext hk q hq
    rw [extEnv_extEnv]
    simp only [rowReads, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hq | hq
    · simp only [evalExpr, extEnv]
      exact lookup_chain hk (notD x (hLD x hxL)) ((hload x hxL).trans hx)
    · obtain ⟨y, hyn, hq1, hyl⟩ := accOut_spec hacc q hq
      rw [hq1]
      simp only [evalExpr, extEnv]
      exact lookup_chain hk (notD y (hnD y hyn)) hyl
    · refine hb (ext ++ E) ?_ q hq
      rw [lookup_append_of_none_left _ _ _ (lookup_none_of_keysIn hk (parD p hpP))]
      exact hpar p hpP
  obtain ⟨ext, hk, hrun, hout⟩ := hrow (extEnv σ E) calls ai acc b hfresh hR
  refine ⟨ext, ⟨?_, ?_, ?_⟩, by rw [hrun, extEnv_extEnv], accOut_append hout⟩
  · intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact (hD _ (hk q h)).2
    · exact Nat.lt_of_lt_of_le (hE q h) hlohi
  · intro y hy
    rw [lookup_append_of_none_left _ _ _ (lookup_none_of_keysIn hk (parD y hy))]
    exact hpar y hy
  · intro y hy
    rw [lookup_append_of_none_left _ _ _ (lookup_none_of_keysIn hk (notD y (hLD y hy)))]
    exact hload y hy

/-! ## The rows' names -/

def accN0 : AccNames := ⟨"x82", "x84", "x86", "x88", "x90", "x92", "x94", "x96", "x98", "x99"⟩
def accN1 : AccNames := ⟨"x192", "x194", "x196", "x198", "x200", "x202", "x204", "x206", "x208", "x210"⟩
def accN2 : AccNames := ⟨"x303", "x305", "x307", "x309", "x311", "x313", "x315", "x317", "x319", "x321"⟩
def accN3 : AccNames := ⟨"x414", "x416", "x418", "x420", "x422", "x424", "x426", "x428", "x430", "x432"⟩
def accN4 : AccNames := ⟨"x525", "x527", "x529", "x531", "x533", "x535", "x537", "x539", "x541", "x543"⟩
def accN5 : AccNames := ⟨"x636", "x638", "x640", "x642", "x644", "x646", "x648", "x650", "x652", "x654"⟩
def accN6 : AccNames := ⟨"x747", "x749", "x751", "x753", "x755", "x757", "x759", "x761", "x763", "x765"⟩
def accN7 : AccNames := ⟨"x858", "x860", "x862", "x864", "x866", "x868", "x870", "x872", "x874", "x876"⟩
def accN8 : AccNames := ⟨"x969", "x971", "x973", "x975", "x977", "x979", "x981", "x983", "x985", "x987"⟩

theorem mulRow1_spec : RowSpec p521MulRow1 row1Decls "x1" accN0 accN1 "arg2" := mulRow1
theorem mulRow2_spec : RowSpec p521MulRow2 row2Decls "x2" accN1 accN2 "arg2" := mulRow2
theorem mulRow3_spec : RowSpec p521MulRow3 row3Decls "x3" accN2 accN3 "arg2" := mulRow3
theorem mulRow4_spec : RowSpec p521MulRow4 row4Decls "x4" accN3 accN4 "arg2" := mulRow4
theorem mulRow5_spec : RowSpec p521MulRow5 row5Decls "x5" accN4 accN5 "arg2" := mulRow5
theorem mulRow6_spec : RowSpec p521MulRow6 row6Decls "x6" accN5 accN6 "arg2" := mulRow6
theorem mulRow7_spec : RowSpec p521MulRow7 row7Decls "x7" accN6 accN7 "arg2" := mulRow7
theorem mulRow8_spec : RowSpec p521MulRow8 row8Decls "x8" accN7 accN8 "arg2" := mulRow8

theorem squareRow1_spec : RowSpec p521SquareRow1 sqRow1Decls "x1" accN0 accN1 "arg1" := squareRow1
theorem squareRow2_spec : RowSpec p521SquareRow2 sqRow2Decls "x2" accN1 accN2 "arg1" := squareRow2
theorem squareRow3_spec : RowSpec p521SquareRow3 sqRow3Decls "x3" accN2 accN3 "arg1" := squareRow3
theorem squareRow4_spec : RowSpec p521SquareRow4 sqRow4Decls "x4" accN3 accN4 "arg1" := squareRow4
theorem squareRow5_spec : RowSpec p521SquareRow5 sqRow5Decls "x5" accN4 accN5 "arg1" := squareRow5
theorem squareRow6_spec : RowSpec p521SquareRow6 sqRow6Decls "x6" accN5 accN6 "arg1" := squareRow6
theorem squareRow7_spec : RowSpec p521SquareRow7 sqRow7Decls "x7" accN6 accN7 "arg1" := squareRow7
theorem squareRow8_spec : RowSpec p521SquareRow8 sqRow8Decls "x8" accN7 accN8 "arg1" := squareRow8

/-! ## The intervals, checked -/

#guard rangeOk row0Decls 1 100
theorem row0_range : rangeOk row0Decls 1 100 = true := by decide +kernel
#guard rowOk row1Decls 100 211 "x1" accN0 "arg2"
theorem mulRow1_ok : rowOk row1Decls 100 211 "x1" accN0 "arg2" = true := by decide +kernel
#guard rowOk row2Decls 211 322 "x2" accN1 "arg2"
theorem mulRow2_ok : rowOk row2Decls 211 322 "x2" accN1 "arg2" = true := by decide +kernel
#guard rowOk row3Decls 322 433 "x3" accN2 "arg2"
theorem mulRow3_ok : rowOk row3Decls 322 433 "x3" accN2 "arg2" = true := by decide +kernel
#guard rowOk row4Decls 433 544 "x4" accN3 "arg2"
theorem mulRow4_ok : rowOk row4Decls 433 544 "x4" accN3 "arg2" = true := by decide +kernel
#guard rowOk row5Decls 544 655 "x5" accN4 "arg2"
theorem mulRow5_ok : rowOk row5Decls 544 655 "x5" accN4 "arg2" = true := by decide +kernel
#guard rowOk row6Decls 655 766 "x6" accN5 "arg2"
theorem mulRow6_ok : rowOk row6Decls 655 766 "x6" accN5 "arg2" = true := by decide +kernel
#guard rowOk row7Decls 766 877 "x7" accN6 "arg2"
theorem mulRow7_ok : rowOk row7Decls 766 877 "x7" accN6 "arg2" = true := by decide +kernel
#guard rowOk row8Decls 877 988 "x8" accN7 "arg2"
theorem mulRow8_ok : rowOk row8Decls 877 988 "x8" accN7 "arg2" = true := by decide +kernel

#guard rangeOk sqRow0Decls 1 100
theorem sqRow0_range : rangeOk sqRow0Decls 1 100 = true := by decide +kernel
#guard rowOk sqRow1Decls 100 211 "x1" accN0 "arg1"
theorem squareRow1_ok : rowOk sqRow1Decls 100 211 "x1" accN0 "arg1" = true := by decide +kernel
#guard rowOk sqRow2Decls 211 322 "x2" accN1 "arg1"
theorem squareRow2_ok : rowOk sqRow2Decls 211 322 "x2" accN1 "arg1" = true := by decide +kernel
#guard rowOk sqRow3Decls 322 433 "x3" accN2 "arg1"
theorem squareRow3_ok : rowOk sqRow3Decls 322 433 "x3" accN2 "arg1" = true := by decide +kernel
#guard rowOk sqRow4Decls 433 544 "x4" accN3 "arg1"
theorem squareRow4_ok : rowOk sqRow4Decls 433 544 "x4" accN3 "arg1" = true := by decide +kernel
#guard rowOk sqRow5Decls 544 655 "x5" accN4 "arg1"
theorem squareRow5_ok : rowOk sqRow5Decls 544 655 "x5" accN4 "arg1" = true := by decide +kernel
#guard rowOk sqRow6Decls 655 766 "x6" accN5 "arg1"
theorem squareRow6_ok : rowOk sqRow6Decls 655 766 "x6" accN5 "arg1" = true := by decide +kernel
#guard rowOk sqRow7Decls 766 877 "x7" accN6 "arg1"
theorem squareRow7_ok : rowOk sqRow7Decls 766 877 "x7" accN6 "arg1" = true := by decide +kernel
#guard rowOk sqRow8Decls 877 988 "x8" accN7 "arg1"
theorem squareRow8_ok : rowOk sqRow8Decls 877 988 "x8" accN7 "arg1" = true := by decide +kernel

#guard rangeOk tailSubDecls 988 1008 && accN8.list.all (fun y => nameNum y < 988)
theorem tail_ok : (rangeOk tailSubDecls 988 1008 && accN8.list.all (fun y => nameNum y < 988)) = true := by
  decide +kernel

/-! ## Row 0 and the tail in the chain -/

theorem not_param {y : String} (hy : 0 < nameNum y) : y ∉ params3 := fun hm => by
  rw [params_num' y hm] at hy
  exact Nat.lt_irrefl 0 hy

/-- Row 0's result, read as the accumulator `accN0` and the loads. -/
theorem row0Out_parts {env : List (String × GoValue)} {r : Acc 9} {w : Vector UInt64 8}
    (h : row0Out env = some (r, w)) :
    accOut accN0 env = some r ∧ env.lookup "x1" = some (.u64 w[0]) ∧
      env.lookup "x2" = some (.u64 w[1]) ∧ env.lookup "x3" = some (.u64 w[2]) ∧
      env.lookup "x4" = some (.u64 w[3]) ∧ env.lookup "x5" = some (.u64 w[4]) ∧
      env.lookup "x6" = some (.u64 w[5]) ∧ env.lookup "x7" = some (.u64 w[6]) ∧
      env.lookup "x8" = some (.u64 w[7]) := by
  unfold row0Out at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨w0, h0, w1, h1, w2, h2, w3, h3, w4, h4, w5, h5, w6, h6, w7, h7, w8, h8, w9, h9,
    v1, g1, v2, g2, v3, g3, v4, g4, v5, g5, v6, g6, v7, g7, v8, g8, rfl, rfl⟩ := h
  refine ⟨?_, u64At_lookup g1, u64At_lookup g2, u64At_lookup g3, u64At_lookup g4,
    u64At_lookup g5, u64At_lookup g6, u64At_lookup g7, u64At_lookup g8⟩
  simp only [accOut, accN0, Option.bind_eq_bind, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    Option.bind_some]

/-- `p521Square`'s row 0 result, likewise. -/
theorem sqRow0Out_parts {env : List (String × GoValue)} {r : Acc 9} {w : Vector UInt64 8}
    (h : sqRow0Out env = some (r, w)) :
    accOut accN0 env = some r ∧ env.lookup "x1" = some (.u64 w[0]) ∧
      env.lookup "x2" = some (.u64 w[1]) ∧ env.lookup "x3" = some (.u64 w[2]) ∧
      env.lookup "x4" = some (.u64 w[3]) ∧ env.lookup "x5" = some (.u64 w[4]) ∧
      env.lookup "x6" = some (.u64 w[5]) ∧ env.lookup "x7" = some (.u64 w[6]) ∧
      env.lookup "x8" = some (.u64 w[7]) :=
  row0Out_parts h

/-- **The tail in the chain**: after the nine rows, whose accumulator `accN8`
    holds `acc`, the tail writes fiat's final subtraction at `L`. -/
theorem tailStep (σ : State) (prog : Program) (n : Nat)
    (hprog : prog.lookup "p521CmovznzU64" = some p521CmovznzU64Fn)
    (hσ : ∀ y, y ∉ params3 → σ.env.lookup y = none)
    (E ext0 : List (String × GoValue)) (hinv : ChainInv 988 E ext0)
    (acc : Acc 9) (hacc : accOut accN8 E = some acc) (L : Loc)
    (hout : σ.env.lookup "out1" = some L.toValue) (hL : notCur σ L) :
    ∃ ext, evalStmtList (extEnv σ E) p521MulTail (callWith prog (n + 1)) =
      okOr (writeWords (extEnv σ (ext ++ E)) L
        (Go.Phase1.P521Ref.p521MulTail p521CmovznzU64Ref acc).toList 0) := by
  have hok := tail_ok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  have hD := rangeOk_spec hok.1
  have hN := hok.2
  obtain ⟨hE, hpar, -⟩ := hinv
  have hfresh : ∀ y ∈ tailSubDecls, (extEnv σ E).env.lookup y = none := by
    intro y hy
    simp only [extEnv]
    rw [lookup_append_of_none_left _ _ _ (lookup_none_of_lt hE (hD y hy).1)]
    exact hσ y (not_param (by have := (hD y hy).1; omega))
  have hR : ∀ ext, KeysIn tailSubDecls ext → ∀ q ∈ tailSubReads acc,
      evalExpr (extEnv (extEnv σ E) ext) q.1 = some q.2 := by
    intro ext hk q hq
    rw [extEnv_extEnv]
    obtain ⟨y, hyn, hq1, hyl⟩ := accOut_spec hacc q hq
    rw [hq1]
    simp only [evalExpr, extEnv]
    refine lookup_chain hk (fun hm => ?_) hyl
    have h1 := (hD y hm).1
    have h2 := hN y hyn
    omega
  have hout' : (extEnv σ E).env.lookup "out1" = some L.toValue := by
    simp only [extEnv]
    rw [lookup_append_of_none_left _ _ _ (hpar "out1" (by simp [params3]))]
    exact hout
  obtain ⟨ext, -, hrun⟩ := tailAny (extEnv σ E) prog n hprog acc L hfresh hR hout' hL
  exact ⟨ext, by rw [hrun, extEnv_extEnv]⟩

/-! ## The whole bodies, from any state -/

/-- The nine limbs of a vector, as a list. -/
def words9 (v : Vector UInt64 9) : List UInt64 := [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8]]

theorem toList_words9 (v : Vector UInt64 9) : v.toList = words9 v := by
  rw [vec9_eta v]
  rfl

/-- **`p521Mul`'s body from any state.** From a state whose environment binds
    nothing but the parameters, in which nine words of `a` are read through
    `arg1` and nine of `b` through `arg2` (whatever bindings of other names
    stand in front), and `out1` points at `L`, outside the current frame,
    the body runs with any program that maps `p521CmovznzU64` to fiat's
    function and any fuel above zero. It writes fiat's product at `L`'s nine
    indices (`writeWords`) and puts bindings of its locals in front of the
    environment; nothing else changes. `L` may be where `arg1` or `arg2`
    points: the reads are all made before the first write. -/
theorem mulBody (σ : State) (prog : Program) (n : Nat)
    (hprog : prog.lookup "p521CmovznzU64" = some p521CmovznzU64Fn)
    (a b : Vector UInt64 9) (L : Loc)
    (hσ : ∀ y, y ∉ params3 → σ.env.lookup y = none)
    (ha : ∀ E, E.lookup "arg1" = none → ∀ q ∈ ldReads "arg1" a,
      evalExpr (extEnv σ E) q.1 = some q.2)
    (hb : ∀ E, E.lookup "arg2" = none → ∀ q ∈ ldReads "arg2" b,
      evalExpr (extEnv σ E) q.1 = some q.2)
    (hout : σ.env.lookup "out1" = some L.toValue) (hL : notCur σ L) :
    ∃ E, evalStmtList σ (p521MulRow0 ++ p521MulRow1 ++ p521MulRow2 ++ p521MulRow3 ++
        p521MulRow4 ++ p521MulRow5 ++ p521MulRow6 ++ p521MulRow7 ++ p521MulRow8 ++ p521MulTail)
        (callWith prog (n + 1)) =
      okOr (writeWords (extEnv σ E) L
        (words9 (p521MulRefWith p521CmovznzU64Ref a b)) 0) := by
  have hD0 := rangeOk_spec row0_range
  have hfresh0 : ∀ y ∈ row0Decls, σ.env.lookup y = none := fun y hy =>
    hσ y (not_param (by have := (hD0 y hy).1; omega))
  have hR0 : ∀ ext, KeysIn row0Decls ext → ∀ q ∈ row0Reads a b,
      evalExpr (extEnv σ ext) q.1 = some q.2 := by
    intro ext hk q hq
    have hq' : q ∈ ldReads "arg1" a ++ ldReads "arg2" b := hq
    rcases List.mem_append.mp hq' with h | h
    · exact ha ext (lookup_none_of_keysIn hk (fun hm =>
        not_param (y := "arg1") (by have := (hD0 _ hm).1; omega) (by simp [params3]))) q h
    · exact hb ext (lookup_none_of_keysIn hk (fun hm =>
        not_param (y := "arg2") (by have := (hD0 _ hm).1; omega) (by simp [params3]))) q h
  obtain ⟨e0, hk0, hrun0, hout0⟩ := mulRow0 σ (callWith prog (n + 1)) a b hfresh0 hR0
  obtain ⟨hacc0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8⟩ := row0Out_parts hout0
  have hinv0 : ChainInv 100 e0 e0 :=
    ⟨fun q hq => (hD0 q.1 (hk0 q hq)).2,
     fun y hy => lookup_none_of_keysIn hk0 (fun hm =>
       not_param (by have := (hD0 y hm).1; omega) hy),
     fun _ _ => rfl⟩
  obtain ⟨e1, hinv1, hrun1, hacc1⟩ :=
    chainStep mulRow1_spec mulRow1_ok σ (callWith prog (n + 1)) hσ e0 e0 hinv0 a[1] _ b hx1 hacc0 hb
  obtain ⟨e2, hinv2, hrun2, hacc2⟩ :=
    chainStep mulRow2_spec mulRow2_ok σ (callWith prog (n + 1)) hσ _ e0 hinv1 a[2] _ b hx2 hacc1 hb
  obtain ⟨e3, hinv3, hrun3, hacc3⟩ :=
    chainStep mulRow3_spec mulRow3_ok σ (callWith prog (n + 1)) hσ _ e0 hinv2 a[3] _ b hx3 hacc2 hb
  obtain ⟨e4, hinv4, hrun4, hacc4⟩ :=
    chainStep mulRow4_spec mulRow4_ok σ (callWith prog (n + 1)) hσ _ e0 hinv3 a[4] _ b hx4 hacc3 hb
  obtain ⟨e5, hinv5, hrun5, hacc5⟩ :=
    chainStep mulRow5_spec mulRow5_ok σ (callWith prog (n + 1)) hσ _ e0 hinv4 a[5] _ b hx5 hacc4 hb
  obtain ⟨e6, hinv6, hrun6, hacc6⟩ :=
    chainStep mulRow6_spec mulRow6_ok σ (callWith prog (n + 1)) hσ _ e0 hinv5 a[6] _ b hx6 hacc5 hb
  obtain ⟨e7, hinv7, hrun7, hacc7⟩ :=
    chainStep mulRow7_spec mulRow7_ok σ (callWith prog (n + 1)) hσ _ e0 hinv6 a[7] _ b hx7 hacc6 hb
  obtain ⟨e8, hinv8, hrun8, hacc8⟩ :=
    chainStep mulRow8_spec mulRow8_ok σ (callWith prog (n + 1)) hσ _ e0 hinv7 a[8] _ b hx8 hacc7 hb
  obtain ⟨eT, hrunT⟩ := tailStep σ prog n hprog hσ _ e0 hinv8 _ hacc8 L hout hL
  refine ⟨eT ++ (e8 ++ (e7 ++ (e6 ++ (e5 ++ (e4 ++ (e3 ++ (e2 ++ (e1 ++ e0)))))))), ?_⟩
  simp only [List.append_assoc]
  rw [evalStmtList_append _ _ _ _ _ hrun0, evalStmtList_append _ _ _ _ _ hrun1,
    evalStmtList_append _ _ _ _ _ hrun2, evalStmtList_append _ _ _ _ _ hrun3,
    evalStmtList_append _ _ _ _ _ hrun4, evalStmtList_append _ _ _ _ _ hrun5,
    evalStmtList_append _ _ _ _ _ hrun6, evalStmtList_append _ _ _ _ _ hrun7,
    evalStmtList_append _ _ _ _ _ hrun8, hrunT, toList_words9]
  have h0 : ∀ a b, Go.Phase1.P521Ref.p521MulRow0 a b =
      montRow (n := 9) Curves.p521.p Curves.p521.m' ⟨zeroV 9, 0⟩ a[0] b := row0_eq
  have h1 : ∀ acc ai b, Go.Phase1.P521Ref.p521MulRow acc ai b =
      montRow (n := 9) Curves.p521.p Curves.p521.m' acc ai b := row_eq
  simp only [p521MulRefWith, h0, h1]
  rfl

/-- **`p521Square`'s body from any state**: as `mulBody`, with both operands
    read through `arg1`. -/
theorem squareBody (σ : State) (prog : Program) (n : Nat)
    (hprog : prog.lookup "p521CmovznzU64" = some p521CmovznzU64Fn)
    (a : Vector UInt64 9) (L : Loc)
    (hσ : ∀ y, y ∉ params3 → σ.env.lookup y = none)
    (ha : ∀ E, E.lookup "arg1" = none → ∀ q ∈ ldReads "arg1" a,
      evalExpr (extEnv σ E) q.1 = some q.2)
    (hout : σ.env.lookup "out1" = some L.toValue) (hL : notCur σ L) :
    ∃ E, evalStmtList σ (p521SquareRow0 ++ p521SquareRow1 ++ p521SquareRow2 ++ p521SquareRow3 ++
        p521SquareRow4 ++ p521SquareRow5 ++ p521SquareRow6 ++ p521SquareRow7 ++ p521SquareRow8 ++
        p521SquareTail) (callWith prog (n + 1)) =
      okOr (writeWords (extEnv σ E) L
        (words9 (p521SquareRefWith p521CmovznzU64Ref a)) 0) := by
  have hD0 := rangeOk_spec sqRow0_range
  have hfresh0 : ∀ y ∈ sqRow0Decls, σ.env.lookup y = none := fun y hy =>
    hσ y (not_param (by have := (hD0 y hy).1; omega))
  have hR0 : ∀ ext, KeysIn sqRow0Decls ext → ∀ q ∈ sqRow0Reads a,
      evalExpr (extEnv σ ext) q.1 = some q.2 := by
    intro ext hk q hq
    exact ha ext (lookup_none_of_keysIn hk (fun hm =>
        not_param (y := "arg1") (by have := (hD0 _ hm).1; omega) (by simp [params3]))) q hq
  obtain ⟨e0, hk0, hrun0, hout0⟩ := squareRow0 σ (callWith prog (n + 1)) a hfresh0 hR0
  obtain ⟨hacc0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8⟩ := sqRow0Out_parts hout0
  have hinv0 : ChainInv 100 e0 e0 :=
    ⟨fun q hq => (hD0 q.1 (hk0 q hq)).2,
     fun y hy => lookup_none_of_keysIn hk0 (fun hm =>
       not_param (by have := (hD0 y hm).1; omega) hy),
     fun _ _ => rfl⟩
  obtain ⟨e1, hinv1, hrun1, hacc1⟩ :=
    chainStep squareRow1_spec squareRow1_ok σ (callWith prog (n + 1)) hσ e0 e0 hinv0 a[1] _ a hx1 hacc0 ha
  obtain ⟨e2, hinv2, hrun2, hacc2⟩ :=
    chainStep squareRow2_spec squareRow2_ok σ (callWith prog (n + 1)) hσ _ e0 hinv1 a[2] _ a hx2 hacc1 ha
  obtain ⟨e3, hinv3, hrun3, hacc3⟩ :=
    chainStep squareRow3_spec squareRow3_ok σ (callWith prog (n + 1)) hσ _ e0 hinv2 a[3] _ a hx3 hacc2 ha
  obtain ⟨e4, hinv4, hrun4, hacc4⟩ :=
    chainStep squareRow4_spec squareRow4_ok σ (callWith prog (n + 1)) hσ _ e0 hinv3 a[4] _ a hx4 hacc3 ha
  obtain ⟨e5, hinv5, hrun5, hacc5⟩ :=
    chainStep squareRow5_spec squareRow5_ok σ (callWith prog (n + 1)) hσ _ e0 hinv4 a[5] _ a hx5 hacc4 ha
  obtain ⟨e6, hinv6, hrun6, hacc6⟩ :=
    chainStep squareRow6_spec squareRow6_ok σ (callWith prog (n + 1)) hσ _ e0 hinv5 a[6] _ a hx6 hacc5 ha
  obtain ⟨e7, hinv7, hrun7, hacc7⟩ :=
    chainStep squareRow7_spec squareRow7_ok σ (callWith prog (n + 1)) hσ _ e0 hinv6 a[7] _ a hx7 hacc6 ha
  obtain ⟨e8, hinv8, hrun8, hacc8⟩ :=
    chainStep squareRow8_spec squareRow8_ok σ (callWith prog (n + 1)) hσ _ e0 hinv7 a[8] _ a hx8 hacc7 ha
  obtain ⟨eT, hrunT⟩ := tailStep σ prog n hprog hσ _ e0 hinv8 _ hacc8 L hout hL
  refine ⟨eT ++ (e8 ++ (e7 ++ (e6 ++ (e5 ++ (e4 ++ (e3 ++ (e2 ++ (e1 ++ e0)))))))), ?_⟩
  rw [squareTail_eq_mul]
  simp only [List.append_assoc]
  rw [evalStmtList_append _ _ _ _ _ hrun0, evalStmtList_append _ _ _ _ _ hrun1,
    evalStmtList_append _ _ _ _ _ hrun2, evalStmtList_append _ _ _ _ _ hrun3,
    evalStmtList_append _ _ _ _ _ hrun4, evalStmtList_append _ _ _ _ _ hrun5,
    evalStmtList_append _ _ _ _ _ hrun6, evalStmtList_append _ _ _ _ _ hrun7,
    evalStmtList_append _ _ _ _ _ hrun8, hrunT, toList_words9]
  have h0 : ∀ a b, Go.Phase1.P521Ref.p521MulRow0 a b =
      montRow (n := 9) Curves.p521.p Curves.p521.m' ⟨zeroV 9, 0⟩ a[0] b := row0_eq
  have h1 : ∀ acc ai b, Go.Phase1.P521Ref.p521MulRow acc ai b =
      montRow (n := 9) Curves.p521.p Curves.p521.m' acc ai b := row_eq
  simp only [p521SquareRefWith, h0, h1]
  rfl

/-! ## The calls into `p521Mul` and `p521Square`

  A call is answered by a stub (GoFips140Lean/Compose/Calls.lean) that
  reads the operands, writes `F a b` at the receiver and returns as
  `invoke` does. With `F` fiat's reference, the answer is the call's
  outcome (`mulStub_sound`, from `mulBody`), so the method's run can be
  checked with the stub in place of the 1510 statements. -/

/-- The location a pointer value names. -/
def locOf : GoValue → Option Loc
  | .ptr p => some (.frame p)
  | .hptr c path => some (.heap c path)
  | _ => none

theorem locOf_toValue {v : GoValue} {L : Loc} (h : locOf v = some L) : L.toValue = v := by
  cases v <;> simp [locOf] at h <;> subst h <;> rfl

/-- `notCur`, as a test. -/
def notCurB (σ : State) : Loc → Bool
  | .frame p => p.frame != σ.frames.length
  | .heap _ _ => true

theorem notCur_of_notCurB {σ : State} {L : Loc} (h : notCurB σ L = true) : notCur σ L := by
  cases L <;> simp_all [notCurB, notCur]

/-- The word a read gave, if it gave one. -/
def u64Of : Option GoValue → Option UInt64
  | some (.u64 w) => some w
  | _ => none

theorem u64Of_eq {o : Option GoValue} {w : UInt64} (h : u64Of o = some w) : o = some (.u64 w) := by
  unfold u64Of at h
  split at h <;> simp_all

/-- The nine words at `L`'s indices 0 to 8. -/
def read9 (σ : State) (L : Loc) : Option (Vector UInt64 9) := do
  let w0 ← u64Of (readLoc σ (L.push (.idx 0)))
  let w1 ← u64Of (readLoc σ (L.push (.idx 1)))
  let w2 ← u64Of (readLoc σ (L.push (.idx 2)))
  let w3 ← u64Of (readLoc σ (L.push (.idx 3)))
  let w4 ← u64Of (readLoc σ (L.push (.idx 4)))
  let w5 ← u64Of (readLoc σ (L.push (.idx 5)))
  let w6 ← u64Of (readLoc σ (L.push (.idx 6)))
  let w7 ← u64Of (readLoc σ (L.push (.idx 7)))
  let w8 ← u64Of (readLoc σ (L.push (.idx 8)))
  some #v[w0, w1, w2, w3, w4, w5, w6, w7, w8]

theorem evalExpr_ld {σ : State} {p : String} {L : Loc} (hp : σ.env.lookup p = some L.toValue)
    (k : Nat) (hk : k < 2 ^ 64) : evalExpr σ (ld p k) = readLoc σ (L.push (.idx k)) := by
  cases L <;> simp [evalExpr, resolvePlace, hp, Loc.toValue, natOperand, litLike, hk]

/-- The nine words `read9` finds at `L`, read through `p`, which points at
    `L`, whatever bindings of other names stand in front. -/
theorem ldReads_of_read9 {σ : State} {p : String} {L : Loc} {a : Vector UInt64 9}
    (h : read9 σ L = some a) (hp : σ.env.lookup p = some L.toValue) (hL : notCur σ L) :
    ∀ E, E.lookup p = none → ∀ q ∈ ldReads p a, evalExpr (extEnv σ E) q.1 = some q.2 := by
  unfold read9 at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨w0, h0, w1, h1, w2, h2, w3, h3, w4, h4, w5, h5, w6, h6, w7, h7, w8, h8, rfl⟩ := h
  intro E hE
  have hpp : ∀ q : Ptr, σ.env.lookup p = some (.ptr q) → q.frame = σ.frames.length →
      E.lookup q.var = none := by
    intro q hq hf
    rw [hp] at hq
    cases L with
    | frame p' =>
      simp only [Loc.toValue, Option.some.injEq, GoValue.ptr.injEq] at hq
      subst hq
      exact absurd hf hL
    | heap c path => simp [Loc.toValue] at hq
  have hrd : ∀ k, k < 2 ^ 64 → evalExpr (extEnv σ E) (ld p k) = readLoc σ (L.push (.idx k)) :=
    fun k hk => by rw [evalExpr_load_extEnv σ E p k hE hpp, evalExpr_ld hp k hk]
  intro q hq
  simp only [ldReads, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hrd 0 (by omega)).trans (u64Of_eq h0)
  · exact (hrd 1 (by omega)).trans (u64Of_eq h1)
  · exact (hrd 2 (by omega)).trans (u64Of_eq h2)
  · exact (hrd 3 (by omega)).trans (u64Of_eq h3)
  · exact (hrd 4 (by omega)).trans (u64Of_eq h4)
  · exact (hrd 5 (by omega)).trans (u64Of_eq h5)
  · exact (hrd 6 (by omega)).trans (u64Of_eq h6)
  · exact (hrd 7 (by omega)).trans (u64Of_eq h7)
  · exact (hrd 8 (by omega)).trans (u64Of_eq h8)

/-- A write outside the current frame commutes with bindings in front. -/
theorem writeLoc_extEnv (s : State) (E : List (String × GoValue)) (L : Loc) (v : GoValue)
    (hL : notCur s L) : writeLoc (extEnv s E) L v = (writeLoc s L v).map (extEnv · E) := by
  cases L with
  | frame p =>
    have h1 : p.frame ≠ s.frames.length := hL
    simp only [writeLoc, writePtr, extEnv, h1, ite_false]
    cases nth? s.frames p.frame with
    | none => rfl
    | some fr =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases updVar fr p.var (fun w => writePath w p.path v) with
      | none => rfl
      | some fr' =>
        simp only [Option.bind_some]
        cases setNth? s.frames p.frame fr' <;> rfl
  | heap c path =>
    simp only [writeLoc, extEnv]
    cases nth? s.heap c with
    | none => rfl
    | some w =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases writePath w path v with
      | none => rfl
      | some w' =>
        simp only [Option.bind_some]
        cases setNth? s.heap c w' <;> rfl

theorem writeWords_extEnv (L : Loc) (E : List (String × GoValue)) :
    ∀ (ws : List UInt64) (k : Nat) (s : State), notCur s L →
      writeWords (extEnv s E) L ws k = (writeWords s L ws k).map (extEnv · E)
  | [], _, _, _ => rfl
  | w :: ws, k, s, hL => by
    simp only [writeWords]
    rw [writeLoc_extEnv s E _ _ (notCur_push _ hL)]
    cases hw : writeLoc s (L.push (.idx k)) (.u64 w) with
    | none => rfl
    | some s' =>
      simp only [Option.map_some, Option.bind_some]
      exact writeWords_extEnv L E ws (k + 1) s' (notCur_of_flen (writeLoc_flen hw) hL)

/-- The callee's state on entry, as `invoke` makes it. -/
def entry (st : State) (env : List (String × GoValue)) : State :=
  { st with env := env, frames := st.frames ++ [st.env] }

/-- The outcome of a call whose body ended in `r`, as `invoke` returns it. -/
def finish (r : Option State) : Except GoPanic (Option GoValue × State) :=
  match r with
  | none => .error .typeError
  | some σ1 =>
    match unsnoc? σ1.frames with
    | none => .error .typeError
    | some (frames, callerEnv) => .ok (none, { σ1 with env := callerEnv, frames := frames })

/-- The stub for `p521Mul(out1, arg1, arg2)`: with fuel above zero, three
    pointers, none into the callee's frame, and nine words at each operand,
    the receiver gets the words of `F a b`. -/
def mulStub (F : Vector UInt64 9 → Vector UInt64 9 → Vector UInt64 9) : Stub :=
  fun fuel args st =>
    match fuel, args with
    | _ + 1, [o, x, y] =>
      match locOf o, locOf x, locOf y with
      | some Lo, some La, some Lb =>
        if notCurB (entry st [("out1", o), ("arg1", x), ("arg2", y)]) Lo &&
            notCurB (entry st [("out1", o), ("arg1", x), ("arg2", y)]) La &&
            notCurB (entry st [("out1", o), ("arg1", x), ("arg2", y)]) Lb then
          match read9 (entry st [("out1", o), ("arg1", x), ("arg2", y)]) La,
              read9 (entry st [("out1", o), ("arg1", x), ("arg2", y)]) Lb with
          | some a, some b =>
            some (finish (writeWords (entry st [("out1", o), ("arg1", x), ("arg2", y)]) Lo
              (words9 (F a b)) 0))
          | _, _ => none
        else none
      | _, _, _ => none
    | _, _ => none

/-- The stub for `p521Square(out1, arg1)`. -/
def squareStub (F : Vector UInt64 9 → Vector UInt64 9) : Stub :=
  fun fuel args st =>
    match fuel, args with
    | _ + 1, [o, x] =>
      match locOf o, locOf x with
      | some Lo, some La =>
        if notCurB (entry st [("out1", o), ("arg1", x)]) Lo &&
            notCurB (entry st [("out1", o), ("arg1", x)]) La then
          match read9 (entry st [("out1", o), ("arg1", x)]) La with
          | some a =>
            some (finish (writeWords (entry st [("out1", o), ("arg1", x)]) Lo (words9 (F a)) 0))
          | none => none
        else none
      | _, _ => none
    | _, _ => none

theorem distinct_eq : ∀ l : List String, Lower.distinct l = allDistinct l
  | [] => rfl
  | x :: xs => by simp only [Lower.distinct, allDistinct, distinct_eq xs]

theorem p521Prog_mul : p521Prog.lookup "p521Mul" = some p521MulFn := rfl
theorem p521Prog_square : p521Prog.lookup "p521Square" = some p521SquareFn := rfl
theorem p521Prog_cmov : p521Prog.lookup "p521CmovznzU64" = some p521CmovznzU64Fn := rfl

theorem mulCall (prog : Program) (hmul : prog.lookup "p521Mul" = some p521MulFn)
    (hcmov : prog.lookup "p521CmovznzU64" = some p521CmovznzU64Fn) (m : Nat) (o x y : GoValue)
    (st : State) (Lo La Lb : Loc) (hLo : locOf o = some Lo) (hLa : locOf x = some La)
    (hLb : locOf y = some Lb)
    (hnc : (notCurB (entry st [("out1", o), ("arg1", x), ("arg2", y)]) Lo &&
      notCurB (entry st [("out1", o), ("arg1", x), ("arg2", y)]) La &&
      notCurB (entry st [("out1", o), ("arg1", x), ("arg2", y)]) Lb) = true)
    (a b : Vector UInt64 9) (ha : read9 (entry st [("out1", o), ("arg1", x), ("arg2", y)]) La = some a)
    (hb : read9 (entry st [("out1", o), ("arg1", x), ("arg2", y)]) Lb = some b) :
    finish (writeWords (entry st [("out1", o), ("arg1", x), ("arg2", y)]) Lo
        (words9 (p521MulRefWith p521CmovznzU64Ref a b)) 0) =
      invoke prog (callWith prog (m + 1)) "p521Mul" [o, x, y] st := by
  simp only [Bool.and_eq_true] at hnc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hnc
  have hσ : ∀ y', y' ∉ params3 →
      (entry st [("out1", o), ("arg1", x), ("arg2", y)]).env.lookup y' = none := by
    intro y' hy
    simp only [params3, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hy
    have e1 : (y' == "out1") = false := beq_eq_false_iff_ne.mpr hy.1
    have e2 : (y' == "arg1") = false := beq_eq_false_iff_ne.mpr hy.2.1
    have e3 : (y' == "arg2") = false := beq_eq_false_iff_ne.mpr hy.2.2
    simp only [entry, List.lookup, e1, e2, e3]
  have hA := ldReads_of_read9 ha (p := "arg1") (by simp [entry, List.lookup, locOf_toValue hLa])
    (notCur_of_notCurB h2)
  have hB := ldReads_of_read9 hb (p := "arg2") (by simp [entry, List.lookup, locOf_toValue hLb])
    (notCur_of_notCurB h3)
  have hout : (entry st [("out1", o), ("arg1", x), ("arg2", y)]).env.lookup "out1" = some Lo.toValue := by
    simp [entry, locOf_toValue hLo]
  obtain ⟨E, hrun⟩ := mulBody _ prog m hcmov a b Lo hσ hA hB hout (notCur_of_notCurB h1)
  have hsh := (Bool.and_eq_true _ _).mp p521Mul_shadow
  rw [distinct_eq] at hsh
  rw [p521MulFn_eq] at hmul
  simp only [invoke, hmul, reqVal, bind, Except.bind, hsh.1, hsh.2, Bool.not_true, Bool.or_false,
    Bool.false_eq_true, ite_false]
  have hbp : bindParams (List.map Prod.fst p521MulPs) [o, x, y] =
      some [("out1", o), ("arg1", x), ("arg2", y)] := rfl
  have hw' := writeWords_extEnv Lo E (words9 (p521MulRefWith p521CmovznzU64Ref a b)) 0
    _ (notCur_of_notCurB h1)
  rw [hw'] at hrun
  simp only [entry] at hrun ⊢
  simp only [hbp, evalStmts, hrun]
  cases hw : writeWords { st with env := [("out1", o), ("arg1", x), ("arg2", y)], frames := st.frames ++ [st.env] } Lo (words9 (p521MulRefWith p521CmovznzU64Ref a b)) 0 with
  | none => rfl
  | some σ1 =>
    simp only [Option.map_some, okOr, finish]
    cases hu : unsnoc? σ1.frames with
    | none => simp [extEnv, hu, bind, Except.bind]
    | some fc => simp [extEnv, hu, bind, Except.bind]

theorem mulStub_sound (prog : Program) (hmul : prog.lookup "p521Mul" = some p521MulFn)
    (hcmov : prog.lookup "p521CmovznzU64" = some p521CmovznzU64Fn) (n : Nat) (args : List GoValue)
    (st : State) (r : Except GoPanic (Option GoValue × State))
    (h : mulStub (p521MulRefWith p521CmovznzU64Ref) n args st = some r) :
    r = invoke prog (callWith prog n) "p521Mul" args st := by
  unfold mulStub at h
  split at h
  · split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq] at h
          subst h
          exact mulCall prog hmul hcmov _ _ _ _ st _ _ _ (by assumption) (by assumption)
            (by assumption) (by assumption) _ _ (by assumption) (by assumption)
        · simp at h
      · simp at h
    · simp at h
  · simp at h

theorem squareCall (prog : Program) (hsq : prog.lookup "p521Square" = some p521SquareFn)
    (hcmov : prog.lookup "p521CmovznzU64" = some p521CmovznzU64Fn) (m : Nat) (o x : GoValue)
    (st : State) (Lo La : Loc) (hLo : locOf o = some Lo) (hLa : locOf x = some La)
    (hnc : (notCurB (entry st [("out1", o), ("arg1", x)]) Lo &&
      notCurB (entry st [("out1", o), ("arg1", x)]) La) = true)
    (a : Vector UInt64 9) (ha : read9 (entry st [("out1", o), ("arg1", x)]) La = some a) :
    finish (writeWords (entry st [("out1", o), ("arg1", x)]) Lo
        (words9 (p521SquareRefWith p521CmovznzU64Ref a)) 0) =
      invoke prog (callWith prog (m + 1)) "p521Square" [o, x] st := by
  simp only [Bool.and_eq_true] at hnc
  obtain ⟨h1, h2⟩ := hnc
  have hσ : ∀ y', y' ∉ params3 →
      (entry st [("out1", o), ("arg1", x)]).env.lookup y' = none := by
    intro y' hy
    simp only [params3, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hy
    have e1 : (y' == "out1") = false := beq_eq_false_iff_ne.mpr hy.1
    have e2 : (y' == "arg1") = false := beq_eq_false_iff_ne.mpr hy.2.1
    simp only [entry, List.lookup, e1, e2]
  have hA := ldReads_of_read9 ha (p := "arg1") (by simp [entry, List.lookup, locOf_toValue hLa])
    (notCur_of_notCurB h2)
  have hout : (entry st [("out1", o), ("arg1", x)]).env.lookup "out1" = some Lo.toValue := by
    simp [entry, locOf_toValue hLo]
  obtain ⟨E, hrun⟩ := squareBody _ prog m hcmov a Lo hσ hA hout (notCur_of_notCurB h1)
  have hsh := (Bool.and_eq_true _ _).mp p521Square_shadow
  rw [distinct_eq] at hsh
  rw [p521SquareFn_eq] at hsq
  simp only [invoke, hsq, reqVal, bind, Except.bind, hsh.1, hsh.2, Bool.not_true, Bool.or_false,
    Bool.false_eq_true, ite_false]
  have hbp : bindParams (List.map Prod.fst p521SquarePs) [o, x] =
      some [("out1", o), ("arg1", x)] := rfl
  have hw' := writeWords_extEnv Lo E (words9 (p521SquareRefWith p521CmovznzU64Ref a)) 0
    _ (notCur_of_notCurB h1)
  rw [hw'] at hrun
  simp only [entry] at hrun ⊢
  simp only [hbp, evalStmts, hrun]
  cases hw : writeWords { st with env := [("out1", o), ("arg1", x)], frames := st.frames ++ [st.env] } Lo (words9 (p521SquareRefWith p521CmovznzU64Ref a)) 0 with
  | none => rfl
  | some σ1 =>
    simp only [Option.map_some, okOr, finish]
    cases hu : unsnoc? σ1.frames with
    | none => simp [extEnv, hu, bind, Except.bind]
    | some fc => simp [extEnv, hu, bind, Except.bind]

theorem squareStub_sound (prog : Program) (hsq : prog.lookup "p521Square" = some p521SquareFn)
    (hcmov : prog.lookup "p521CmovznzU64" = some p521CmovznzU64Fn) (n : Nat) (args : List GoValue)
    (st : State) (r : Except GoPanic (Option GoValue × State))
    (h : squareStub (p521SquareRefWith p521CmovznzU64Ref) n args st = some r) :
    r = invoke prog (callWith prog n) "p521Square" args st := by
  unfold squareStub at h
  split at h
  · split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq] at h
          subst h
          exact squareCall prog hsq hcmov _ _ _ st _ _ (by assumption) (by assumption)
            (by assumption) _ (by assumption)
        · simp at h
      · simp at h
    · simp at h
  · simp at h

/-! ## The methods, with the stubs -/

/-- The stubs for fiat's multiply and square. -/
def fieldStubs : List (String × Stub) :=
  [("p521Mul", mulStub (p521MulRefWith p521CmovznzU64Ref)),
   ("p521Square", squareStub (p521SquareRefWith p521CmovznzU64Ref))]

/-- The stubs answer as any program that holds fiat's three functions runs
    the bodies. -/
theorem fieldStubs_sound_of (prog : Program) (hmul : prog.lookup "p521Mul" = some p521MulFn)
    (hsq : prog.lookup "p521Square" = some p521SquareFn)
    (hcmov : prog.lookup "p521CmovznzU64" = some p521CmovznzU64Fn) :
    StubSound prog fieldStubs := by
  intro f s hs n args st r hr
  by_cases hm : f = "p521Mul"
  · subst hm
    simp only [fieldStubs, List.lookup, beq_self_eq_true, Option.some.injEq] at hs
    subst hs
    exact mulStub_sound prog hmul hcmov n args st r hr
  · by_cases hq : f = "p521Square"
    · subst hq
      simp [fieldStubs, List.lookup] at hs
      subst hs
      exact squareStub_sound prog hsq hcmov n args st r hr
    · have e1 : (f == "p521Mul") = false := beq_eq_false_iff_ne.mpr hm
      have e2 : (f == "p521Square") = false := beq_eq_false_iff_ne.mpr hq
      simp [fieldStubs, List.lookup, e1, e2] at hs

/-- The stubs answer as `p521Prog` runs the bodies. -/
theorem fieldStubs_sound : StubSound p521Prog fieldStubs :=
  fieldStubs_sound_of p521Prog p521Prog_mul p521Prog_square p521Prog_cmov

/-- `runElementAt`, with the calls of the method's body given. -/
def runAtS (prog : Program) (calls : Calls) (method : String) (vals : List (Vector UInt64 9))
    (refs : List Nat) (extra : List GoValue := []) : Option (Vector UInt64 9) :=
  match refs with
  | [] => none
  | r :: _ =>
    if vals.length > 4 then none
    else
      let st : State := { env := harnessEnv 0 vals, store := { arrays := fun _ => #[] } }
      let args := refs.map (fun i => GoValue.ptr ⟨0, operandVar i, []⟩) ++ extra
      match invoke prog calls method args st with
      | .ok (some (.ptr ⟨0, x, []⟩), st') =>
          if x = operandVar r then (st'.env.lookup x).bind (limbsOf? 9) else none
      | _ => none

theorem runElementAt_eq (prog : Program) (method : String) (vals : List (Vector UInt64 9))
    (refs : List Nat) (extra : List GoValue) :
    runElementAt prog method vals refs extra = runAtS prog (callWith prog 3) method vals refs extra :=
  rfl

/-- A vector, limb by limb. -/
def vec9 (v : Vector UInt64 9) : Vector UInt64 9 := #v[v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8]]

theorem vec9_eq (v : Vector UInt64 9) : vec9 v = v := (vec9_eta v).symm

/-! The method's run with its callee answered by the stub, for every `F` and
    every limb literal: the receiver ends as `F` of the operands. Each check
    reduces the method's two statements, the call frame and the stub, not the
    callee's body; `F` stays a variable. The guards run it with fiat's
    reference as `F` and, once per check, with another `F`, whose result
    differs from the body's, so a stub that declined would fail a guard. -/

#guard runAtS p521Prog (stubbed p521Prog fieldStubs 3) "P521Element.Mul" [g1, g2, g3] [0, 1, 2]
  == some (vec9 (p521MulRefWith p521CmovznzU64Ref g2 g3))

#guard runAtS p521Prog (stubbed p521Prog fieldStubs 3) "P521Element.Mul" [g3, g3, g2] [0, 1, 2]
  == some (vec9 (p521MulRefWith p521CmovznzU64Ref g3 g2))

-- With an `F` other than the reference, the result is that `F`'s, so the stub answered.
#guard runAtS p521Prog (stubbed p521Prog
    [("p521Mul", mulStub (fun a _ => a)), ("p521Square", squareStub (p521SquareRefWith p521CmovznzU64Ref))] 3)
    "P521Element.Mul" [g1, g2, g3] [0, 1, 2]
  == some (vec9 g2)

kernel_rfl mulWrap_lit : ∀ (F : Vector UInt64 9 → Vector UInt64 9 → Vector UInt64 9)
    (e0 e1 e2 e3 e4 e5 e6 e7 e8 a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : UInt64),
    runAtS p521Prog (stubbed p521Prog
        [("p521Mul", mulStub F), ("p521Square", squareStub (p521SquareRefWith p521CmovznzU64Ref))] 3)
      "P521Element.Mul" [#v[e0, e1, e2, e3, e4, e5, e6, e7, e8], #v[a0, a1, a2, a3, a4, a5, a6, a7, a8],
        #v[b0, b1, b2, b3, b4, b5, b6, b7, b8]] [0, 1, 2]
      = some (vec9 (F #v[a0, a1, a2, a3, a4, a5, a6, a7, a8] #v[b0, b1, b2, b3, b4, b5, b6, b7, b8]))

#guard runAtS p521Prog (stubbed p521Prog fieldStubs 3) "P521Element.Mul" [g2] [0, 0, 0]
  == some (vec9 (p521MulRefWith p521CmovznzU64Ref g2 g2))

#guard runAtS p521Prog (stubbed p521Prog fieldStubs 3) "P521Element.Mul" [g3] [0, 0, 0]
  == some (vec9 (p521MulRefWith p521CmovznzU64Ref g3 g3))

-- With an `F` other than the reference, the result is that `F`'s, so the stub answered.
#guard runAtS p521Prog (stubbed p521Prog
    [("p521Mul", mulStub (fun _ b => b)), ("p521Square", squareStub (p521SquareRefWith p521CmovznzU64Ref))] 3)
    "P521Element.Mul" [g3] [0, 0, 0]
  == some (vec9 g3)

kernel_rfl mulWrapAlias_lit : ∀ (F : Vector UInt64 9 → Vector UInt64 9 → Vector UInt64 9)
    (e0 e1 e2 e3 e4 e5 e6 e7 e8 : UInt64),
    runAtS p521Prog (stubbed p521Prog
        [("p521Mul", mulStub F), ("p521Square", squareStub (p521SquareRefWith p521CmovznzU64Ref))] 3)
      "P521Element.Mul" [#v[e0, e1, e2, e3, e4, e5, e6, e7, e8]] [0, 0, 0]
      = some (vec9 (F #v[e0, e1, e2, e3, e4, e5, e6, e7, e8] #v[e0, e1, e2, e3, e4, e5, e6, e7, e8]))

#guard runAtS p521Prog (stubbed p521Prog fieldStubs 3) "P521Element.Square" [g1, g2] [0, 1]
  == some (vec9 (p521SquareRefWith p521CmovznzU64Ref g2))

#guard runAtS p521Prog (stubbed p521Prog fieldStubs 3) "P521Element.Square" [g2, g3] [0, 1]
  == some (vec9 (p521SquareRefWith p521CmovznzU64Ref g3))

-- With an `F` other than the reference, the result is that `F`'s, so the stub answered.
#guard runAtS p521Prog (stubbed p521Prog
    [("p521Mul", mulStub (p521MulRefWith p521CmovznzU64Ref)), ("p521Square", squareStub (fun a => a))] 3)
    "P521Element.Square" [g1, g2] [0, 1]
  == some (vec9 g2)

kernel_rfl squareWrap_lit : ∀ (F : Vector UInt64 9 → Vector UInt64 9)
    (e0 e1 e2 e3 e4 e5 e6 e7 e8 a0 a1 a2 a3 a4 a5 a6 a7 a8 : UInt64),
    runAtS p521Prog (stubbed p521Prog
        [("p521Mul", mulStub (p521MulRefWith p521CmovznzU64Ref)), ("p521Square", squareStub F)] 3)
      "P521Element.Square" [#v[e0, e1, e2, e3, e4, e5, e6, e7, e8], #v[a0, a1, a2, a3, a4, a5, a6, a7, a8]] [0, 1]
      = some (vec9 (F #v[a0, a1, a2, a3, a4, a5, a6, a7, a8]))

#guard runAtS p521Prog (stubbed p521Prog fieldStubs 3) "P521Element.Square" [g3] [0, 0]
  == some (vec9 (p521SquareRefWith p521CmovznzU64Ref g3))

#guard runAtS p521Prog (stubbed p521Prog fieldStubs 3) "P521Element.Square" [g2] [0, 0]
  == some (vec9 (p521SquareRefWith p521CmovznzU64Ref g2))

-- With an `F` other than the reference, the result is that `F`'s, so the stub answered.
#guard runAtS p521Prog (stubbed p521Prog
    [("p521Mul", mulStub (p521MulRefWith p521CmovznzU64Ref)), ("p521Square", squareStub (fun a => a))] 3)
    "P521Element.Square" [g2] [0, 0]
  == some (vec9 g2)

kernel_rfl squareWrapAlias_lit : ∀ (F : Vector UInt64 9 → Vector UInt64 9)
    (e0 e1 e2 e3 e4 e5 e6 e7 e8 : UInt64),
    runAtS p521Prog (stubbed p521Prog
        [("p521Mul", mulStub (p521MulRefWith p521CmovznzU64Ref)), ("p521Square", squareStub F)] 3)
      "P521Element.Square" [#v[e0, e1, e2, e3, e4, e5, e6, e7, e8]] [0, 0]
      = some (vec9 (F #v[e0, e1, e2, e3, e4, e5, e6, e7, e8]))

theorem runElement_eq3 (prog : Program) (m : String) (e a b : Vector UInt64 9) :
    runElement prog m e [a, b] = runAtS prog (callWith prog 3) m [e, a, b] [0, 1, 2] :=
  rfl

theorem runElement_eq2 (prog : Program) (m : String) (e a : Vector UInt64 9) :
    runElement prog m e [a] = runAtS prog (callWith prog 3) m [e, a] [0, 1] :=
  rfl

/-! ## `Mul` -/

#guard runElement p521Prog "P521Element.Mul" g1 [g2, g3] == some (p521MulRefWith p521CmovznzU64Ref g2 g3)
#guard runElement p521Prog "P521Element.Mul" g3 [g3, g2] == some (p521MulRefWith p521CmovznzU64Ref g3 g2)

theorem eval_mul_lit : ∀ e0 e1 e2 e3 e4 e5 e6 e7 e8 a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : UInt64,
    runElement p521Prog "P521Element.Mul" #v[e0, e1, e2, e3, e4, e5, e6, e7, e8] [#v[a0, a1, a2, a3, a4, a5, a6, a7, a8], #v[b0, b1, b2, b3, b4, b5, b6, b7, b8]]
      = some (p521MulRefWith p521CmovznzU64Ref #v[a0, a1, a2, a3, a4, a5, a6, a7, a8] #v[b0, b1, b2, b3, b4, b5, b6, b7, b8]) := by
  intro e0 e1 e2 e3 e4 e5 e6 e7 e8 a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8
  rw [runElement_eq3, ← stubbed_eq fieldStubs_sound 3]
  have h := mulWrap_lit (p521MulRefWith p521CmovznzU64Ref) e0 e1 e2 e3 e4 e5 e6 e7 e8
    a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8
  rw [vec9_eq] at h
  exact h

theorem eval_mul (e a b : Vector UInt64 9) :
    runElement p521Prog "P521Element.Mul" e [a, b] = some (p521MulRefWith p521CmovznzU64Ref a b) := by
  have h := eval_mul_lit e[0] e[1] e[2] e[3] e[4] e[5] e[6] e[7] e[8] a[0] a[1] a[2] a[3] a[4] a[5] a[6] a[7] a[8] b[0] b[1] b[2] b[3] b[4] b[5] b[6] b[7] b[8]
  rwa [← vec9_eta e, ← vec9_eta a, ← vec9_eta b] at h

#guard runElementAt p521Prog "P521Element.Mul" [g2] [0, 0, 0] == some (p521MulRefWith p521CmovznzU64Ref g2 g2)
#guard runElementAt p521Prog "P521Element.Mul" [g3] [0, 0, 0] == some (p521MulRefWith p521CmovznzU64Ref g3 g3)

theorem eval_mul_alias_lit : ∀ e0 e1 e2 e3 e4 e5 e6 e7 e8 : UInt64,
    runElementAt p521Prog "P521Element.Mul" [#v[e0, e1, e2, e3, e4, e5, e6, e7, e8]] [0, 0, 0]
      = some (p521MulRefWith p521CmovznzU64Ref #v[e0, e1, e2, e3, e4, e5, e6, e7, e8] #v[e0, e1, e2, e3, e4, e5, e6, e7, e8]) := by
  intro e0 e1 e2 e3 e4 e5 e6 e7 e8
  rw [runElementAt_eq, ← stubbed_eq fieldStubs_sound 3]
  have h := mulWrapAlias_lit (p521MulRefWith p521CmovznzU64Ref) e0 e1 e2 e3 e4 e5 e6 e7 e8
  rw [vec9_eq] at h
  exact h

theorem eval_mul_alias (e : Vector UInt64 9) :
    runElementAt p521Prog "P521Element.Mul" [e] [0, 0, 0]
      = some (p521MulRefWith p521CmovznzU64Ref e e) := by
  have h := eval_mul_alias_lit e[0] e[1] e[2] e[3] e[4] e[5] e[6] e[7] e[8]
  rwa [← vec9_eta e] at h

/-! ## `Square` -/

#guard runElement p521Prog "P521Element.Square" g1 [g2] == some (p521SquareRefWith p521CmovznzU64Ref g2)
#guard runElement p521Prog "P521Element.Square" g2 [g3] == some (p521SquareRefWith p521CmovznzU64Ref g3)

theorem eval_square_lit : ∀ e0 e1 e2 e3 e4 e5 e6 e7 e8 a0 a1 a2 a3 a4 a5 a6 a7 a8 : UInt64,
    runElement p521Prog "P521Element.Square" #v[e0, e1, e2, e3, e4, e5, e6, e7, e8] [#v[a0, a1, a2, a3, a4, a5, a6, a7, a8]]
      = some (p521SquareRefWith p521CmovznzU64Ref #v[a0, a1, a2, a3, a4, a5, a6, a7, a8]) := by
  intro e0 e1 e2 e3 e4 e5 e6 e7 e8 a0 a1 a2 a3 a4 a5 a6 a7 a8
  rw [runElement_eq2, ← stubbed_eq fieldStubs_sound 3]
  have h := squareWrap_lit (p521SquareRefWith p521CmovznzU64Ref) e0 e1 e2 e3 e4 e5 e6 e7 e8
    a0 a1 a2 a3 a4 a5 a6 a7 a8
  rw [vec9_eq] at h
  exact h

theorem eval_square (e a : Vector UInt64 9) :
    runElement p521Prog "P521Element.Square" e [a]
      = some (p521SquareRefWith p521CmovznzU64Ref a) := by
  have h := eval_square_lit e[0] e[1] e[2] e[3] e[4] e[5] e[6] e[7] e[8] a[0] a[1] a[2] a[3] a[4] a[5] a[6] a[7] a[8]
  rwa [← vec9_eta e, ← vec9_eta a] at h

#guard runElementAt p521Prog "P521Element.Square" [g2] [0, 0] == some (p521SquareRefWith p521CmovznzU64Ref g2)
#guard runElementAt p521Prog "P521Element.Square" [g3] [0, 0] == some (p521SquareRefWith p521CmovznzU64Ref g3)

theorem eval_square_alias_lit : ∀ e0 e1 e2 e3 e4 e5 e6 e7 e8 : UInt64,
    runElementAt p521Prog "P521Element.Square" [#v[e0, e1, e2, e3, e4, e5, e6, e7, e8]] [0, 0]
      = some (p521SquareRefWith p521CmovznzU64Ref #v[e0, e1, e2, e3, e4, e5, e6, e7, e8]) := by
  intro e0 e1 e2 e3 e4 e5 e6 e7 e8
  rw [runElementAt_eq, ← stubbed_eq fieldStubs_sound 3]
  have h := squareWrapAlias_lit (p521SquareRefWith p521CmovznzU64Ref) e0 e1 e2 e3 e4 e5 e6 e7 e8
  rw [vec9_eq] at h
  exact h

theorem eval_square_alias (e : Vector UInt64 9) :
    runElementAt p521Prog "P521Element.Square" [e] [0, 0]
      = some (p521SquareRefWith p521CmovznzU64Ref e) := by
  have h := eval_square_alias_lit e[0] e[1] e[2] e[3] e[4] e[5] e[6] e[7] e[8]
  rwa [← vec9_eta e] at h

end Go.Gate.P521Eval
