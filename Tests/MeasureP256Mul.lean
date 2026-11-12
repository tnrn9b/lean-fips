import GoFips140Lean.Go.KernelRfl
import GoFips140Lean.Go.Program
import GoFips140Lean.Phase1.NistecFiatProg
import GoFips140Lean.Phase1.P256Ref
import GoFips140Lean.Arith.Curves
import GoFips140Lean.Gate.P256Rows
import GoFips140Lean.Gate.P256Eval

/-! # Measuring evaluation of fiat's `p256Mul`

Runs the evaluator on fiat's `p256Mul` (p256_fiat64.go lines 88-374), which
calls `p256CmovznzU64` with a pointer to its own locals, and compares the
result with Montgomery multiplication on concrete inputs and with the
generated shallow reference `p256MulRef` on symbolic inputs. The bodies run
are `p256MulFn` and `p256CmovznzU64Fn`, the whole-function translations of
the Go source, taken from the P-256 program `p256Prog`
(GoFips140Lean/Phase1/NistecFiatProg.lean). The timings and the decision
they support are recorded in NOTES.md.

## How the symbolic theorem is checked

`p256Mul_eval` is a definitional equality: the evaluator, run on two
arbitrary limb vectors, reduces to the reference. It is added by
`kernel_rfl` (Go/KernelRfl.lean), which elaborates the statement, builds
the proof `fun a b => Eq.refl lhs` and hands it to the kernel. The kernel
alone checks that `lhs` and the right-hand side are definitionally equal;
nothing is
assumed and no native code runs. The elaborator's own `rfl`, which tries the
same definitional equality with its unifier before the kernel sees it, does
not finish: on the first 14 statements of the body it passed 8 GB in 34 s
and was stopped (NOTES.md).

## The library form

`p256Mul_eval` calls the fiat function `p256Mul` directly and is kept here
as the measurement it records. The library states the same equality one
level up, for the method `P256Element.Mul` as Go code in the package calls
it, distinct and aliased: `eval_mul` and `eval_mul_alias` in
GoFips140Lean/Gate/P256Eval.lean, beside the other four methods. Each kernel
check there takes about 3.5 s for `Mul` and `Square` and under 0.6 s for the
others. `p256ElementMul_symbolic` below is the method's counterpart of
`p256Mul_symbolic`, obtained from `eval_mul`.

## What is independent of what

The two sides of `p256Mul_eval` are translated independently. The left
side runs `p256MulFn`, which `Go.lowerFn` translates from the parsed surface
tree of `p256MulSrc` and its signature. The right side, `p256MulRef`, is
emitted by tools/shallow-go.py from the same `p256MulSrc` text by a separate
translator. Both read that one text, which tools/normalize-go.py keeps
current against the sha256-pinned p256_fiat64.go, so a mistake in it would
reach both; the known answers in Tests/FiatKAT.lean, computed by the Go code
itself, do not share that dependence, and neither does `p256Mul_concrete`,
against the independently written `montMul`. -/

open Go Go.Arith Go.Phase1.NistecFiat Go.Phase1.P256Ref Go.Gate.P256Rows

namespace Tests.MeasureP256Mul

/-- The caller's frame: the output and the two inputs as `[4]uint64` locals. -/
def initSt (a b : Vector UInt64 4) : State :=
  { env := [ ("out", .arr [.u64 0, .u64 0, .u64 0, .u64 0])
           , ("a", .arr [.u64 a[0], .u64 a[1], .u64 a[2], .u64 a[3]])
           , ("b", .arr [.u64 b[0], .u64 b[1], .u64 b[2], .u64 b[3]]) ]
  , store := { arrays := fun _ => #[] } }

/-- `p256Mul(&out, &a, &b)`: pointers into the caller's frame, number 0. -/
def mulArgs : List GoValue := [.ptr ⟨0, "out", []⟩, .ptr ⟨0, "a", []⟩, .ptr ⟨0, "b", []⟩]

/-- The caller's `out` after the call, as limbs, or `none` if the call did
    not finish normally or `out` is not four `uint64`s. -/
def outArray (r : Except GoPanic (Option GoValue × State)) : Option (Vector UInt64 4) :=
  match r with
  | .ok (_, st) =>
      match st.env.lookup "out" with
      | some (.arr [.u64 x0, .u64 x1, .u64 x2, .u64 x3]) => some #v[x0, x1, x2, x3]
      | _ => none
  | .error _ => none

/-- Run `p256Mul(&out, &a, &b)` from the P-256 program, with fuel 4 (it calls
    one level down). -/
def runMul (a b : Vector UInt64 4) : Except GoPanic (Option GoValue × State) :=
  runProg p256Prog 4 "p256Mul" mulArgs (initSt a b)

/-! ## Concrete inputs

  `R mod p` (the Montgomery form of 1), `p - 1`, and two values with the top
  limb set, all reduced mod p. The expected value is the generic `montMul`
  at the P-256 instance of Arith/Curves.lean, whose `m'` is 1. -/

def rModP : Vector UInt64 4 := #v[0x1, 0xffffffff00000000, 0xffffffffffffffff, 0xfffffffe]
def pMinus1 : Vector UInt64 4 :=
  #v[0xfffffffffffffffe, 0xffffffff, 0x0, 0xffffffff00000001]
def opB : Vector UInt64 4 :=
  #v[0x0123456789abcdef, 0xfedcba9876543210, 0x8000000000000000, 0x7fffffffffffffff]
def opC : Vector UInt64 4 :=
  #v[0xdeadbeefdeadbeef, 0x0, 0xffffffffffffffff, 0xfffffffe00000000]

#guard decide (Arith.val rModP = 2 ^ 256 % Arith.val Curves.p256.p)
/-- `R mod p` is `2^256 mod p`, and `p - 1` is what it says. -/
example : Arith.val rModP = 2 ^ 256 % Arith.val Curves.p256.p := by decide
#guard decide (Arith.val pMinus1 = Arith.val Curves.p256.p - 1)
example : Arith.val pMinus1 = Arith.val Curves.p256.p - 1 := by decide

def mm (a b : Vector UInt64 4) : Vector UInt64 4 :=
  montMul Curves.p256.p Curves.p256.m' a b

-- Checked by evaluation before the kernel is asked.
#guard outArray (runMul rModP rModP) == some (mm rModP rModP)
#guard outArray (runMul pMinus1 pMinus1) == some (mm pMinus1 pMinus1)
#guard outArray (runMul opB opC) == some (mm opB opC)
#guard outArray (runMul rModP opB) == some (mm rModP opB)

set_option maxRecDepth 100000 in
#guard decide (outArray (runMul rModP rModP) = some (mm rModP rModP)
    ∧ outArray (runMul pMinus1 pMinus1) = some (mm pMinus1 pMinus1)
    ∧ outArray (runMul opB opC) = some (mm opB opC)
    ∧ outArray (runMul rModP opB) = some (mm rModP opB))
set_option maxRecDepth 100000 in
/-- `p256Mul` through the evaluator agrees with the generic `montMul` on four
    concrete operand pairs, checked by the kernel. -/
theorem p256Mul_concrete :
    outArray (runMul rModP rModP) = some (mm rModP rModP)
    ∧ outArray (runMul pMinus1 pMinus1) = some (mm pMinus1 pMinus1)
    ∧ outArray (runMul opB opC) = some (mm opB opC)
    ∧ outArray (runMul rModP opB) = some (mm rModP opB) := by
  decide +kernel

/-! ## Symbolic inputs -/

/- `p256Mul` through the evaluator, on any inputs, IS the generated shallow
   reference with fiat's own masked conditional move: a definitional
   equality, checked by the kernel. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl p256Mul_eval : ∀ a b : Vector UInt64 4,
    outArray (runMul a b) = some (p256MulRefWith p256CmovznzU64Ref a b)

/-- **`p256Mul` through the evaluator, on any inputs, is `p256MulRef`.**
    fiat's masked move is carried to `cmov` by `p256MulRefWith_cmov`
    (GoFips140Lean/Gate/P256Rows.lean). -/
theorem p256Mul_symbolic (a b : Vector UInt64 4) :
    outArray (runMul a b) = some (p256MulRef a b) :=
  (p256Mul_eval a b).trans (congrArg some (p256MulRefWith_cmov a b))

/-- **`e.Mul(a, b)` through the evaluator, on any inputs, sets `e` to
    `p256MulRef a b`**: the library's `eval_mul` (Gate/P256Eval.lean) with
    fiat's masked move carried to `cmov`. -/
theorem p256ElementMul_symbolic (e a b : Vector UInt64 4) :
    Go.Phase1.NistecFiat.runElement p256Prog "P256Element.Mul" e [a, b]
      = some (p256MulRef a b) :=
  (Go.Gate.P256Eval.eval_mul e a b).trans (congrArg some (p256MulRefWith_cmov a b))

end Tests.MeasureP256Mul
