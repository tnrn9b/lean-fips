import GoFips140Lean.Go.KernelRfl
import GoFips140Lean.Go.Program
import GoFips140Lean.Phase1.NistecFiatProg
import GoFips140Lean.Phase1.P256MulRef
import GoFips140Lean.Arith.Curves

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

open Go Go.Arith Go.Phase1.NistecFiat Go.Phase1.NistecFiat.Ref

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

/-- `R mod p` is `2^256 mod p`, and `p - 1` is what it says. -/
example : Arith.val rModP = 2 ^ 256 % Arith.val Curves.p256.p := by decide
example : Arith.val pMinus1 = Arith.val Curves.p256.p - 1 := by decide

def mm (a b : Vector UInt64 4) : Vector UInt64 4 :=
  montMul Curves.p256.p Curves.p256.m' a b

-- Checked by evaluation before the kernel is asked.
#guard outArray (runMul rModP rModP) == some (mm rModP rModP)
#guard outArray (runMul pMinus1 pMinus1) == some (mm pMinus1 pMinus1)
#guard outArray (runMul opB opC) == some (mm opB opC)
#guard outArray (runMul rModP opB) == some (mm rModP opB)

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

/-- `0xffffffffffffffff &&& z = z`. -/
theorem allOnes_and (z : UInt64) : (0xffffffffffffffff : UInt64) &&& z = z := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_and]
  rw [show (0xffffffffffffffff : UInt64).toBitVec = BitVec.allOnes 64 by decide]
  exact BitVec.allOnes_and

/-- fiat's masked conditional move is the generic `cmov` for a condition of 0
    or 1. -/
theorem p256CmovznzU64Ref_eq_cmov {c : UInt64} (hc : c.toNat ≤ 1) (x y : UInt64) :
    p256CmovznzU64Ref c x y = cmov c x y := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h | h
  · rw [uint64_eq_zero_of_toNat_eq_zero h]
    simp [p256CmovznzU64Ref, cmov]
  · rw [uint64_eq_one_of_toNat_eq_one h]
    have h1 : ~~~(0xffffffffffffffff : UInt64) = 0 := by decide
    simp [p256CmovznzU64Ref, cmov, h1, allOnes_and]

/-- The tail of `p256Mul` gives the same result with any two conditional
    moves that agree on a condition of 0 or 1: every move's condition is the
    borrow of the final `Sub64`, which is 0 or 1 whatever its inputs. -/
theorem p256MulTail_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (x173 x181 x174 x165 x176 x167 x178 x169 x180 x171 : UInt64) :
    p256MulTail f x173 x181 x174 x165 x176 x167 x178 x169 x180 x171
      = p256MulTail g x173 x181 x174 x165 x176 x167 x178 x169 x180 x171 := by
  unfold p256MulTail
  have hc := sub64_borrow_le (a := x173) (b := 0) (c := x181)
  revert hc
  cases sub64 x173 0 x181 with
  | mk d c =>
    intro hc
    show #v[f c x174 x165, f c x176 x167, f c x178 x169, f c x180 x171]
      = #v[g c x174 x165, g c x176 x167, g c x178 x169, g c x180 x171]
    rw [hfg c hc, hfg c hc, hfg c hc, hfg c hc]

/-- The whole reference, likewise. The head is never unfolded. -/
theorem p256MulRefWith_congr (f g : UInt64 → UInt64 → UInt64 → UInt64)
    (hfg : ∀ c : UInt64, c.toNat ≤ 1 → ∀ x y, f c x y = g c x y)
    (a b : Vector UInt64 4) :
    p256MulRefWith f a b = p256MulRefWith g a b := by
  unfold p256MulRefWith
  cases p256MulHead a b with
  | mk x173 r =>
    obtain ⟨x181, x174, x165, x176, x167, x178, x169, x180, x171⟩ := r
    exact p256MulTail_congr f g hfg _ _ _ _ _ _ _ _ _ _

/-- The reference with fiat's masked move is `p256MulRef`. -/
theorem p256MulRefWith_cmov (a b : Vector UInt64 4) :
    p256MulRefWith p256CmovznzU64Ref a b = p256MulRef a b :=
  p256MulRefWith_congr _ _ (fun _ hc x y => p256CmovznzU64Ref_eq_cmov hc x y) a b

/-- **`p256Mul` through the evaluator, on any inputs, is `p256MulRef`.** -/
theorem p256Mul_symbolic (a b : Vector UInt64 4) :
    outArray (runMul a b) = some (p256MulRef a b) :=
  (p256Mul_eval a b).trans (congrArg some (p256MulRefWith_cmov a b))

end Tests.MeasureP256Mul
