# Phase 1, piece 4: generic Montgomery and modular arithmetic

Date: 2026-10-30
Status: design approved, not yet implemented.

## Why

Phase 1's gate is one fiat curve's Add, Sub, Mul, Square and Select, with the
generated code beneath them, proved against arithmetic modulo p. Decision 3 of
the Phase 0 design settles how: prove word-by-word Montgomery multiplication
once, for any number of limbs, and show each curve's unrolled fiat function
is an instance of it.

This piece proves the generic algorithms. Piece 5 connects the fiat code to
them. The piece depends on no Go syntax tree or semantics, so it runs
alongside piece 2.

## What fiat emits

In `p256_fiat64.go` (go1.24.7), `p256Mul` runs one row per limb of `a`:

- multiply `b` by the limb with `bits.Mul64`;
- accumulate with `bits.Add64` carry chains;
- compute the reduction factor `m`;
- add `m·p`;
- drop the low limb.

After the last row it subtracts `p` once and uses `cmovznz` to pick the
reduced or unreduced result.

The code is a partly evaluated instance of the algorithm. For P-256 it skips
the multiply by the prime's zero limb, which also shortens a carry chain. It
uses `m = acc₀` directly because `m' = 1`, and it folds the top carry into a
plain `+`. A generic algorithm and fiat's code therefore agree on what each
row computes, but not line for line. The design gives piece 5 two ways to
connect them: the whole algorithm, or one row at a time.

## Constraints

- Lean 4.35.0 and Mathlib-free, so there is no `ZMod`. Correctness is stated
  without inverses, as `r < P` and `r·R ≡ a·b (mod P)`.
- Every proof is kernel-checked. `ALLOW_NATIVE` stays empty, even though
  Decision 2 allows native tactics for listed theorems; nothing here needs
  them.
- `Go/Prelude.lean` and `Go/Semantics.lean` are untouched, so their pins do
  not move.
- Functional correctness only.

## Design

### Layout

A new folder, `GoFips140Lean/Arith/`, imports nothing from `GoFips140Lean/Go/`
and contains four files.

- **`Word.lean`.** The word operations, with the results Go's `math/bits`
  functions return:
  - `mul64 : UInt64 → UInt64 → UInt64 × UInt64`, returning `(hi, lo)`;
  - `add64 : UInt64 → UInt64 → UInt64 → UInt64 × UInt64`, returning
    `(sum, carry)`;
  - `sub64 : UInt64 → UInt64 → UInt64 → UInt64 × UInt64`, returning
    `(diff, borrow)`;
  - `cmov`, a select on a condition bit.

  Each has a `toNat` specification, for example
  `hi.toNat * 2^64 + lo.toNat = a.toNat * b.toNat`, and
  `sum.toNat + carry.toNat * 2^64 = a.toNat + b.toNat + c.toNat` for a carry
  in `c ≤ 1`. Piece 3 proves the `bits` functions derived from go1.24.7
  source equal these.

- **`Limbs.lean`.** Limb vectors are `Vector UInt64 n`, read little-endian by
  `val : Vector UInt64 n → Nat`. The file holds the generic carry-chain
  lemmas:
  - an n-limb add with a carry chain gives `val a + val b` modulo `2^(64n)`,
    with the final carry as the overflow;
  - subtraction does the same with a borrow;
  - a limb-wise select gives one argument or the other.

- **`Montgomery.lean`.** The word-by-word Montgomery algorithm in fiat's order.
  - Each row multiplies `b` by one limb of `a`, accumulates with carries,
    computes `m = acc₀ · m'`, adds `m·p` and drops the low limb.
  - A final subtract of `p` with a borrow, then a select, follow the last row.
  - The row contract states what one row does to the value of the
    accumulator. The main theorem is proved by induction over the rows.

- **`ModArith.lean`.** Generic modular `add`, `sub` and `select` in fiat's order:
  - `add`: carry-chain add, subtract `p`, then select on the borrow.
  - `sub`: borrow-chain subtract, then add `p` masked by the borrow.

  Before implementing, check the operation order of `add` and `sub` against
  `p256Add`/`p256Sub` and the other curves.

### Main theorems

Write `R = 2^(64n)` and `P = val p`.

- **`montMul_correct`.** If
  - `P` is odd,
  - `P < R`,
  - `(m' · p₀ + 1) % 2^64 = 0`,
  - `val a < P`, and
  - `val b < P`,

  then the result `r` satisfies `val r < P` and
  `val r * R % P = val a * val b % P`.
- **`montSquare_correct`.** The corollary with `b = a`. fiat's `Square` runs
  the same row sequence.
- **`modAdd_correct`.** If `val a < P` and `val b < P`, then
  `val r = (val a + val b) % P`.
- **`modSub_correct`.** If `val a < P` and `val b < P`, then
  `val r = (val a + P - val b) % P`.
- **`select_correct`.**
- **The row contract**, exported as its own theorem, so piece 5 can match
  fiat's unrolled rows one at a time where fiat has skipped zero limbs.

Any further side condition the proofs turn out to need, such as a bound
relating `2P` to `R`, is added to the hypotheses and recorded. It must hold
for all four curves.

### Curve instances

For each of P-224, P-256, P-384 and P-521 there are three things.

1. **The constants.** The prime's limbs and `m'`, taken from the pinned fiat
   files (`reference/go1.24.7/nistec/fiat/*_fiat64.go`), where they appear as
   literals in each `Mul`. They are not written from memory.
2. **Instance checks, by `decide` in the kernel.** `P` is odd, `P < R`,
   `m'·p₀ ≡ −1 (mod 2^64)`, any further side condition from above holds, and
   `P` equals the curve's published prime.
3. **Per-curve theorems** for mul, square, add, sub and select, each a one-line
   consequence of the generic theorem.

## Testing

- **Known-answer checks.** For each curve, `#guard`s evaluate `montMul`, add
  and sub on fixed inputs and compare them with the number formulas
  (`a·b·R⁻¹ mod P` computed with `Nat`). The inputs are 0, 1, `P−1` and values
  with carries in every limb. These are checks, not proofs.
- **Word-operation edge cases.** `#guard`s on the extremes:
  `0xffffffffffffffff · 0xffffffffffffffff`, a carry in, a borrow in, and a
  borrow out.
- **A planted error, recorded in NOTES.** In a scratch copy, a wrong `m'`
  makes the instance check fail. This is recorded but not committed.

## Trusted surface and gate

The theorem list grows by exactly the new theorems, each listed in the gate by
name. `ALLOW_NATIVE` stays empty, the declared count stays 1, and the pins do
not move. The gate's module check covers the new modules.

## Exit criteria

1. The generic theorems are proved for every `n`, kernel-checked, and listed
   in the gate.
2. All four curves' instance checks and per-curve theorems are proved.
3. The known-answer checks pass.
4. `ALLOW_NATIVE` is empty, the declared count is 1, and both pins are
   unmoved.
5. `lake build` is warning-free, and `lake test` and the gate pass.
6. `NOTES.md` explains the layers and how piece 5 uses the row contract.

## Out of scope

- Connecting any fiat function to these definitions (piece 5).
- Proving the derived `bits` functions equal the word operations (piece 3).
- `FromMontgomery`, `ToMontgomery`, `ToBytes`, `FromBytes` and `Invert`
  (Phase 2).
- The 2^255 − 19 field, the Edwards scalar field and ML-KEM's field.
- Constant-time properties.
