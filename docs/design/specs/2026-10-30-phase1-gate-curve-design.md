# Phase 1, piece 5: the P-256 gate

Date: 2026-10-30
Status: design approved, not yet implemented.

## Why

Phase 1's gate is one fiat curve's Element `Add`, `Sub`, `Mul`, `Square` and
`Select`, together with the generated code beneath them, proved against
arithmetic modulo p.

Two earlier pieces supply the ingredients:
- Piece 4 proved the generic algorithms: `montMul`, `montSquare`, `modAdd`,
  `modSub` and `modSelect`, with their correctness theorems and a per-row
  contract.
- Piece 2a gave the lowered Go a meaning. `runElement p256Prog …` evaluates
  each method in the kernel, and `p256Mul` reduces symbolically in about
  1 s.

This piece connects the two halves for P-256.

## Decisions

- **The gate curve is P-256.** Its symbolic runs are cheap in the kernel.
  P-384 and P-521 cost far more and come later.
- **Statements are layered.** The first layer is a lemma: the Go run equals
  piece 4's function. The second layer is a corollary: piece 4's arithmetic
  fact holds for inputs below p.
- **The `montMul` equality is proved by matching rows.** Each row of fiat's
  unrolled `p256Mul` is proved equal to `montRow` at n = 4. Two alternatives
  were rejected:
  - proving fiat's value directly and deriving equality from a uniqueness
    lemma, which is kept as the fallback for a row that will not match;
  - normalising the whole body with `simp`.

## Constraints

- Every proof is kernel-checked. Native tactics are not used, and
  `ALLOW_NATIVE` stays empty.
- The trust base does not grow. It is the seven pinned files and the three
  declared `bits` stand-ins. The gate already reports every theorem that
  rests on the stand-ins.
- Each kernel check stays under 60 s and 16 GB. Every Lean run during
  development goes through the memory watchdog.
- The scope is functional correctness only.

## Design

### Layout

All gate theorems live in the library, under `GoFips140Lean/Gate/`, so that
later work can import them.

1. **Shallow references.** `GoFips140Lean/Phase1/P256Ref.lean` is generated.
   `tools/shallow-go.py` is extended from `p256Mul` to every fiat function
   the five methods reach: `p256Add`, `p256Sub`, `p256Mul`, `p256Square`,
   `p256Selectznz` and `p256CmovznzU64`.
   - For `Mul` and `Square`, it emits the body split into fiat's four rows
     and the final subtraction. A row begins at the first `bits.Mul64` on
     the next limb of `arg1`, and the final subtraction begins at the first
     `bits.Sub64`.
   - The script refuses a body that does not split into exactly four rows
     and a tail.
   - `--check` keeps the file current.
   - `P256MulRef.lean` is folded into this file.
2. **Go to reference.** `GoFips140Lean/Gate/P256Eval.lean` has two
   `kernel_rfl` theorems per method:
   - `runElement p256Prog "P256Element.M" … = some (reference …)`, for all
     limb vectors;
   - an aliased form, in which the receiver is also the first operand
     (`e.Mul(e, e)`, `e.Add(e, t)`). Callers write this, and fiat writes its
     output only after reading every input limb, so the reference is
     unchanged. That property is checked for each function before
     the aliased theorem is stated.

   These replace the measurement theorems in the test library.
3. **Rows.** `GoFips140Lean/Gate/P256Rows.lean` proves each fiat row
   limb-for-limb equal to `montRow` at n = 4 with m' = 1. The proofs use
   piece 4's lemmas for fiat's elided operations:
   - multiplication by 1;
   - multiplication by P-256's zero limb;
   - the shortened carry chain;
   - row 0's missing accumulate.

   Fiat's final subtraction is proved equal to the tail of `montMul`.
4. **Gate theorems.** `GoFips140Lean/Gate/P256.lean` holds two layers.
   - **Equality layer:** `p256MulRef a b = montMul p 1 a b`, and likewise for
     `montSquare`, `modAdd`, `modSub` and `modSelect`. Chained with the
     evaluator theorems, these give "the Go run equals piece 4" for each
     method, for both the distinct and the aliased form.
   - **Corollaries:** piece 4's arithmetic fact for each method, for inputs
     below p.
     - `Mul`: r < p and r·R ≡ a·b (mod p).
     - `Square`: likewise with a = b.
     - `Add` and `Sub`: the sum and difference mod p.
     - `Select`: takes `cond ∈ {0, 1}` as a hypothesis, which is the
       contract Go documents for the method.

### Risk and fallback

The one unknown is whether every fiat row matches `montRow` limb for limb.
The first task proves row 0 and the final subtraction before anything else,
because they carry the most elisions.

If a row will not match, that row falls back to a value proof plus a
uniqueness lemma: two values below p that agree mod p are equal, because p is
odd and R is a power of 2. The `montMul` equality still holds. The fallback
is recorded as a dated amendment to this design.

## Testing

- **Concrete spot-checks first.** Before its proof is written, every equality
  is checked with a `#guard` on a few operands from the existing Go-generated
  vectors.
- **Mutation.** A deliberately wrong row lemma, for example one with the wrong
  prime limb, must fail. The result and how to repeat it are recorded in
  NOTES.
- **Cost.** NOTES records the time and peak memory of each kernel check.
- **Gate.** Every new theorem is listed in `THEOREMS`. Each footprint stays
  within `propext`, `Classical.choice` and `Quot.sound`.

## Exit criteria

- For each of the five methods, a library theorem (distinct and aliased)
  states that the Go run equals piece 4's function.
- Each method has its arithmetic corollary.
- Each method reproduces a Go-generated vector through its theorem, which
  shows the statement is not vacuous.
- `lake build` is warning-free. `lake test`, the axiom gate and the oracle
  checks pass.
- NOTES has a section, "The P-256 gate", stating three things: what is
  proved; what it rests on (the evaluator, the Prelude and the three `bits`
  stand-ins); and what is not proved.

## Out of scope

- P-224, P-384 and P-521.
- The other Element methods: `One`, `Equal`, `Set`, `Bytes`, `SetBytes` and
  `Invert`.
- Deriving `math/bits` from source, which is piece 3.
- `ConstantTimeCompare` and the rest of the language, which is piece 2b.
- Constant-time behaviour.
