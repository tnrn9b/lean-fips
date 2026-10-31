# Phase 1: the edwards25519 field and scalar

Date: 2026-10-31
Status: design approved, not yet implemented.

## Why

The evaluator gives meaning to the P-256 fiat code, and the P-256 gate is
proved. Of the 323 functions in the Phase 1 set, 228 are still refused by
lowering. The work to cover the rest of the language is split by package
cluster. Each cluster has its own design, plan and merge, and the evaluator
grows only as far as that cluster needs. This first cluster is the
edwards25519 field (`Element`) and scalar (`Scalar`).

## Scope

The 46 Phase 1 functions in these files:

- `edwards25519/field/fe.go` (19)
- `fe_amd64_noasm.go` (2)
- `fe_arm64_noasm.go` (1)
- `fe_generic.go` (6)
- `edwards25519/scalar.go` (8)
- `scalar_fiat.go` (10)

Any function those 46 reach is lowered too, so that the program tables are
closed under calls. One example is `Pow22523`, which `SqrtRatio` calls.

## What the code needs

The field and scalar code uses these constructs:

- `new(Element)` and `new(Scalar)`, with the pointer stored in a local
  (`rr := new(Element).Multiply(…)`).
- Calls that return a pointer, nested inside other calls
  (`v.Select(new(Element).Negate(u), u, u.IsNegative())`).
- Package-level variables read through pointers (`feZero`, `feOne`,
  `sqrtM1`).
- Functions and methods that return values (`mask64Bits`, `mul64`, which
  returns a `uint128`, and `return v.Multiply(…)`).
- Struct literals (`uint128{lo, hi}`).
- Multiple assignment from calls.
- `var` declarations with several names or initial values.
- Loops whose bodies make calls (`Invert` and `Pow22523` square up to 99
  times in a loop).

The evaluator's pointers are relative to a frame and are never stored. That
restriction is what made them provably faithful, but it cannot express `new`.

## Design

### The heap

The evaluator keeps its frames and gains one heap that is never popped.

- **State.** `State` gains `heap : List GoValue`, defaulting to empty, and
  `GoValue` gains `hptr (cell : Nat) (path : List Step)`.
- **Unchanged parts.** Frame pointers (`Ptr`) and their uses are unchanged.
  That includes the `runElement` harness and every P-256 gate kernel check.
- **`new(T)`.** It appends a zero value of `T` to the heap and returns an
  `hptr` to it.
- **Access.** Reads and writes through an `hptr` follow its path inside its
  cell.
- **Pointer rules.** An `hptr` may be stored, returned and passed freely.
  The existing rules still apply to frame pointers: no stored frame
  pointers, frame pointers returned only into a lower frame, and an
  addressed name declared at most once.

**Soundness.** A heap cell is never freed, and no frame pointer can be
stored. So a stored or returned pointer always names a live location, as Go
guarantees for escaping values.

### Package variables

A program gains a table of package-level variables. Each starts in its own
heap cell, initialised from its declaration. In this scope every declaration
is a struct literal of constants. A use of a global name resolves to its
cell.

### Calls that return values

- **Results.** The call machinery returns the callee's result value together
  with the state. A new statement, `callTo (lhs : Option GoPlace) f args`,
  assigns that result.
- **Lifting.** Lowering lifts each call out of an expression into a fresh
  temporary. Lifting goes strictly left to right, which keeps `evalExpr`
  pure and matches Go's rule that calls are evaluated in lexical
  left-to-right order. Temporaries take names Go cannot spell, so they never
  clash with a user's names.
- **`return f(…)`.** This becomes a lifted call followed by a return of the
  temporary.
- **Several results.** A multiple assignment from a call that returns
  several results goes through the same lifting.

### Smaller additions

- Struct literals with positional or keyed fields.
- `var x, y T` declarations, and `var` declarations with initial values.
- Loops whose bodies make calls. These are allowed when the bound is a
  literal and the loop counter is never addressed. This replaces the
  earlier blanket refusal. The loop-safety analysis is updated to match, and
  each refusal is named.

### Pinned files

`Go/Value.lean`, `Semantics.lean`, `Program.lean`, `Analysis.lean` and
`Lower.lean` change, and each is re-pinned once. `Prelude.lean` and
`Bits.lean` do not change.

### Programs

`tools/normalize-go.py` emits whole functions for the 46 functions and their
callees. It also emits each package's type and variable declarations. Two
program tables are built from these: `edFieldProg` and `edScalarProg`.

## Risk

The first task lands only the core evaluator change: the heap, `hptr`, and
calls that return values. It then re-checks everything already built on the
evaluator:

- the evaluator tests;
- the `math/bits` source theorems;
- the whole P-256 gate.

Their statements must not change, and every kernel check must stay under
60 s and 16 GB. If a check slows materially or breaks beyond a local repair,
work stops and the issue is reported before anything is built on top.

## Testing

- **Known answers from Go.** A generator runs inside the real
  `edwards25519/field` and `edwards25519` packages, guarded by the sha256 of
  the pinned files.
  - Field: Add, Subtract, Negate, Multiply, Square, Mult32, Invert,
    Pow22523, SqrtRatio, Absolute, Select, Swap, Equal, IsNegative and
    carryPropagate.
  - Scalar: Add, Subtract, Negate, Multiply, MultiplyAdd, Set, Equal and the
    fiat helpers.
  - Inputs: 0, 1, p−1 and l−1, values with the top limb set, fixed
    pseudo-random values, and aliased calls such as `v.Multiply(v, v)`.
- **Heap behaviour.**
  - `new` gives distinct cells.
  - A heap pointer outlives its creating call.
  - Package variables are shared across calls.
  - Frame pointers are still refused where they were before.
- **Lowering.**
  - A `_lower_eq` theorem for each new construct.
  - A test that lifted calls keep left-to-right order, using two calls with
    visible side effects.
  - A named, tested refusal for every unsupported form.
- **Mutation.** Changing a constant in the pinned field code must make a
  known-answer check fail. The result is recorded in NOTES.
- **Oracles.** The AST oracle covers the new functions and declarations.

## Exit criteria

- All 46 functions (42 after Amendment 2) lower without refusals, evaluate to Go's known answers,
  and leave `tools/refusals.tsv`.
- Every earlier theorem keeps its statement and proves within the limits.
- `lake build` is warning-free. `lake test`, the axiom gate and the oracle
  checks pass.
- NOTES records the heap model and its soundness argument, the lifting rule,
  the known-answer provenance and the mutation result.

## Out of scope

- edwards25519 points and lookup tables.
- `SetBytes`, `Bytes` and other functions that use slices.
- Panics.
- Every other package.

## Amendment 1 (2026-10-31): a call result may bind a frame pointer to a fresh local

`callTo` into a name that is not yet bound declares it. That binding may hold
a frame pointer returned by the callee. This is what lets
`return v.Multiply(…)` lower to a lifted call followed by a return of the
temporary. The rule that frame pointers are never stored has this one
exception, and it stays sound for four reasons:

- **Frame order.** The caller's return check refuses a pointer into its own
  frame, and the callee's return check already bounds the pointer to a frame
  at or below the caller. So the temporary always points strictly below its
  own frame, and its frame dies first.
- **No escape.** Every route to the heap or a global goes through the
  stored-pointer check.
- **No upward return.** Returning the temporary meets the return check
  again.
- **No shadowing.** The binding happens only when the name is unbound, and
  the address-shadowing check counts it as a declaration.

Allowing an `hptr` to overwrite another pointer location compares pointer
kinds, not pointee types. That is sound for well-typed Go input.

## Amendment 2 (2026-10-31): four field functions that need slices are deferred

`Element.Equal`, `Element.IsNegative`, `Element.Absolute` and
`Element.SqrtRatio` leave this cluster's scope, which becomes 42 functions.
The out-of-scope list already excludes slices and other packages, and these
four reach both:

- **`Bytes` and `bytes`.** `Equal` and `IsNegative` call `Bytes`, which calls
  `bytes`. The body of `bytes` uses `range` loops, `break`, slice expressions
  (`buf[:]`, `out[:]`), `/` and `%`, and a call into `byteorder`
  (`LEPutUint64`). None of these is in the fragment.
- **`subtle.ConstantTimeCompare`.** `Equal` returns the result of this call
  into another package, on two byte slices.
- **Through calls.** `Absolute` calls `IsNegative`. `SqrtRatio` calls `Equal`
  and `Absolute`.

The four keep their rows in `tools/refusals.tsv`, with the construct the
statement-level `Go.lower` reports (the reason for the deferral is the slices
and cross-package calls above). A later cluster that adds slices and
calls into other packages brings them in, together with `Bytes`, `bytes` and
`SetBytes`. The known answers for Equal, IsNegative, Absolute and SqrtRatio
move with them.

`Pow22523` stays whole, outside the Phase 1 set, although none of the 42
calls it: it is the callee of the deferred `SqrtRatio`, its known answers
exercise loops that make calls (from a nonzero start, up to 99 times), and
the cluster that restores `SqrtRatio` needs it again.
