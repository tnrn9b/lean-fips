# Phase 1, piece 3: math/bits from source

Date: 2026-10-31
Status: design approved, not yet implemented.

## Why

Three facts are declared rather than proved, and the P-256 gate rests on
them. `bits.Mul64`, `bits.Add64` and `bits.Sub64` are built into the
evaluator as piece 4's `mul64`, `add64` and `sub64`. Every evaluator theorem
over fiat code reaches them, and the axiom gate reports this as
`GATE-DECLARED-VIA`.

This piece replaces that trust with proof. It pins Go's own `math/bits`
source, lowers the three functions like any other Go, and proves that running
them gives the built-ins' results for every input. The declared count falls
from 4 to 1. The one that remains is Phase 0's `XORBytes`.

## Decisions

- **Scope: only the three built-ins.** The rest of `math/bits` that the
  Phase 1 set uses (`Add`, `Sub`, `Len`, `TrailingZeros`, `Div`) and all of
  `byteorder` need slices, appends, tables or panics. The evaluator gains
  those with the rest of the language.
- **Go's formulas become the definitions.** For a carry-in above 1, Go's
  `Add64` and `Sub64` give different results from piece 4's current `add64`
  and `sub64`. Go documents that case as undefined, and fiat never triggers
  it. Piece 4's `add64` and `sub64` are redefined as Go's exact bit formulas,
  so the source theorems hold for every input. Piece 4's specs keep their
  carry ≤ 1 hypothesis.
- **The source is proved equal to the built-in; the built-in stays.** The
  evaluator keeps running `bits.F(…)` as a built-in tuple statement. Making
  it call the lowered source instead would change the pinned semantics and
  turn the 150-plus `bits` calls in `p256Mul` into real calls. That would
  multiply kernel cost and reopen every gate proof.

## Constraints

- Every proof is kernel-checked. Native tactics are not used, and
  `ALLOW_NATIVE` stays empty.
- `Go/Lower.lean` and `Go/Bits.lean` are re-pinned once each. The other five
  pinned files do not change.
- No existing theorem statement changes. Proofs may be repaired.
- Each kernel check stays under 60 s and 16 GB, and every Lean run during
  development goes through the memory watchdog.
- Functional correctness only.

## Design

1. **Pinned source.** `reference/go1.24.7/math/bits/bits.go` joins the
   manifest, pinned by its sha256. `tools/normalize-go.py` emits the bodies
   and signatures of `Add64`, `Sub64` and `Mul64` into a generated
   `GoFips140Lean/Phase1/BitsSrc.lean`, and the AST oracle checks them
   against `go/parser`. The rest of the file is pinned but not lowered.
2. **Lowering additions.**
   - Named results (`(sum, carryOut uint64)`) lower to zero-initialised
     locals at the start of the body, and a bare `return` lowers to a plain
     return.
   - A local `const` whose value is a constant expression over literals and
     earlier constants (`const mask32 = 1<<32 - 1`) is folded at lowering to
     an untyped literal, which is substituted at each use. Any other constant
     is refused by name.
3. **Redefinition in piece 4.** In `GoFips140Lean/Arith/Word.lean`:
   - `add64 x y c` gives `s := x + y + c` and the carry
     `((x &&& y) ||| ((x ||| y) &&& ~~~s)) >>> 63`;
   - `sub64 x y b` gives `d := x - y - b` and the borrow
     `((~~~x &&& y) ||| (~~~(x ^^^ y) &&& d)) >>> 63`.

   Their specs (`add64_spec`, `sub64_spec`, `add64_carry_le`,
   `sub64_borrow_le` and the elision lemmas) keep their statements, with
   proofs redone where needed. The evaluator's built-ins in `Bits.lean` still
   point at these functions, so every evaluator and gate kernel check keeps
   both of its sides.
4. **Source equals built-in.** `GoFips140Lean/Gate/Bits.lean` states one
   theorem per function, for all 64-bit inputs: running the lowered source
   leaves its result variables equal to the built-in's pair.
   - `Add64` and `Sub64` are proved by `kernel_rfl`.
   - `Mul64` gets an arithmetic proof over the 32-bit halves, against
     `mul64`'s `Nat` product.
5. **Gate.**
   - The three built-ins lose their declared marker, so `DECLARED_COUNT`
     becomes 1.
   - `Bits.lean`'s docstrings point at the three source theorems, and the
     file is re-pinned.
   - The gate's `GATE-DECLARED-VIA` report no longer names any fiat or P-256
     theorem.

## Risk

The first task makes the redefinition and rebuilds everything that depends on
it: piece 4's proofs, the evaluator theorems and the P-256 gate. Kernel checks
whose two sides both use `add64` and `sub64` should be unaffected. The
exposure is in proofs that unfold the old definitions, or that use lemmas
proved that way.

If a repair cannot be kept local, work stops and the issue is reported before
anything is built on top.

## Testing

- **Known answers from Go.** `Add64`, `Sub64` and `Mul64` are run by
  go1.24.7, with the sha256 guard of the existing generators. The cases
  include 0, 2⁶⁴−1, and carry 0, 1, 2 and 3, because the theorems now claim
  agreement with Go on every input.
- **Concrete checks first.** Each kernel proof is preceded by a `#guard` on
  concrete values.
- **Mutation.** Changing `mask32` by one in a scratch copy of the pinned
  `Mul64` text must make the `Mul64` theorem fail. The result is recorded in
  NOTES.
- **Oracle.** The AST oracle covers the three new bodies and signatures, so
  its function count rises by three.

## Exit criteria

- The three source theorems are proved in the library, for all inputs.
- `DECLARED_COUNT` is 1.
- `GATE-DECLARED-VIA` names no fiat or P-256 theorem.
- Every earlier theorem still proves.
- `lake build` is warning-free. `lake test`, the axiom gate and the oracle
  checks pass.
- NOTES records three things: the trust base is now the evaluator and the
  Prelude alone; how the redefinition was checked; and the mutation result.

## Out of scope

- The rest of `math/bits`.
- All of `byteorder`.
- Calls that return several values in the evaluator.

## Amendment 1 (2026-10-31): one helper lemma gains a hypothesis

`sub64_zero_borrow` states the borrow of `sub64 c 0 b` with no bound on the
borrow-in `b`. Under Go's formula it is false for `b` above 1: with `c = 0`
and `b = 2^64 - 1`, Go's borrow is 0. The lemma gains `b.toNat ≤ 1`, which is
the domain the old statement was ever used on. Its two callers, in
`montMul_correct` and `modAdd_correct`, pass a borrow that is already known
to be at most 1. No other theorem statement changes, and none of the
correctness theorems or gate theorems change.
