# Fixed slices, errors and calls between packages

Date: 2026-10-31

## Goal

Extend the Go embedding with fixed slices (no `append`), `range`, `break`,
unsigned `/` and `%`, tuple swaps, pointer conversions between identical
array types, an `error` value, and programs made of several packages. With
these, translate a further 21 Phase 1 functions and their callees whole from
the pinned go1.24.7 source, and remove the `ConstantTimeCompare` rewrite.

Claims keep their existing form: when the evaluator returns a value, it is
the value Go's source semantics gives.

## Targets

| Package | Phase 1 functions | Callees brought in |
|---|---|---|
| edwards25519/field | `Element.Equal`, `IsNegative`, `Absolute`, `SqrtRatio` | `Bytes`, `bytes`, `byteorder.LEPutUint64` |
| nistec/fiat (p224, p256, p384, p521) | `<C>InvertEndianness`, `<C>Element.Equal`, `One`, `Set` | `Bytes`, `bytes`, and the fiat `<c>ToBytes` / `<c>FromMontgomery` helpers they call |
| subtle | `ConstantTimeCompare` | none |
| internal/byteorder | none in the Phase 1 set | only the functions the targets call |

That is 4 + 16 + 1 = 21 Phase 1 functions. `ConstantTimeCompare` is now
translated from source. The `inline-call` rewrite and the hand-written
bridge are removed, and `constantTimeCompare_spec` is reproved against the
derived function with its statement unchanged.

`internal/byteorder` is pinned under `reference/go1.24.7/` with its sha256,
like `math/bits`, and only the functions the targets call are translated.

Out of scope:
- `append`, and `make` with a non-constant length;
- `alias.InexactOverlap` (pointer comparison);
- `SetBytes` and the other byte decoders, which are not in the Phase 1 set;
- the hashes, bigmod, mlkem and nistec points;
- signed `/` and `%` (now in scope; see Amendment 1);
- labelled `break`, `continue` and `goto`;
- interfaces other than `error`.

## Slices

A slice is a new value form, `slice cell path off len cap`. It is a view of
an array that lives in heap cell `cell` at `path`, starting at element `off`.

**Heap promotion.** Lowering marks every local array that is sliced, or
whose address reaches a slice expression. The evaluator allocates a marked
array in a fresh heap cell where it is declared, and its name is bound to
that cell. So in `Bytes`:

```go
var out [32]byte
return v.bytes(&out)   // &out is a heap pointer
```

`bytes` returns `out[:]`, a slice of a heap cell, which stays valid after
`Bytes` returns. This mirrors what Go's escape analysis does. Unmarked
locals, frame pointers and their rules are unchanged. No existing program
slices, so its evaluation is identical.

**Operations:**
- `s[i]` read and write. The index is checked against `len`.
- `s[a:b]`, `s[:b]`, `s[a:]` and `arr[:]`, with `0 ≤ a ≤ b ≤ cap` (Go's rule).
- `len(s)` and `cap(s)`.
- `copy(dst, src)`. It copies `min(len dst, len src)` elements as if through
  a temporary, so overlapping slices behave as Go specifies, and returns the
  count.
- `make([]T, k)` with a constant `k`, giving a fresh zeroed heap cell.
- Indexing and slicing through a pointer to an array: `p[i]` and `p[:]`
  where `p` is `*[N]T`.

**Panics.** An out-of-range index or slice bound, and any other run-time
fault, makes the evaluator stop with no result. No target recovers from a
panic, so claims stay of the form "if it returns, it returns what Go
returns".

## Errors

`error` is a value: either nil or `err msg` with a constant string.

- `errors.New(s)` is accepted only when `s` is a constant string.
- `e == nil` and `e != nil` are the only operations on an error.
- An error may be returned, stored in a local, or passed.

None of the 21 targets returns an error. The model is added now because
the next targets (the byte decoders) need it straight away, and it changes
the same trusted files.

## Other additions

- **Unsigned `/` and `%`.** Division by zero stops evaluation, as a panic.
  Lowering refuses signed operands.
- **`break`.** It leaves the innermost enclosing `for` or `range` loop.
  Lowering refuses a `break` outside a loop, and any label.
- **Tuple assignment** `a, b = e1, e2` with index or name targets. Both
  right-hand sides, and every index expression on the left, are evaluated
  before either write, left to right, as Go specifies.
- **Pointer conversions** `(*T)(p)`, where `T` and the pointee of `p` have
  identical underlying array types. The pointer value is unchanged.
- **`range`.** Two forms are allowed: `for i, x := range a` over an array or
  slice, and `for i := range s`. The operand is evaluated once and its length
  fixed before the first iteration. Ranging over an array copies the array,
  as Go does. The loop variables are fresh names the body may not take the
  address of.
- **Loop bounds.** A three-clause loop's bound may be any expression over
  names that the body never assigns and never takes the address of, for
  example `len(v)/2`. The existing literal-bound rule still applies to loops
  that make calls whose arguments could reach those names through a pointer.
- **Programs made of several packages.** Functions keep their
  package-qualified names (`subtle.ConstantTimeCompare`,
  `byteorder.LEPutUint64`). A program is the union of the packages it uses,
  each with its own type table and globals. A call into another package
  resolves by its qualified name.

## Trusted core

| File | Change |
|---|---|
| `Go/Value.lean` | Slice and error values |
| `Go/Semantics.lean` | Index and slice reads and writes, `len`/`cap`/`copy`/`make`, `range`, `break`, tuple assignment, `/` and `%`, the conversion, heap promotion at declaration |
| `Go/Program.lean` | Programs made of several packages |
| `Go/Analysis.lean` | The loop-bound rule and the heap-promotion marking check |
| `Go/Lower.lean` | Lowering of the new forms |

Each file is re-pinned once, in the same commit as its change, with a
history line in `tools/check-axioms.sh`. `Prelude.lean` and `Bits.lean` do
not change.

## Soundness argument

1. **No dangling slices.** A slice can only be built from a heap cell, and
   heap cells are never freed. A slice of an unmarked frame array is never
   produced: if marking missed an array, the slicing step finds a frame
   pointer and stops evaluation instead.
2. **No out-of-view writes.** Every read and write through a slice checks
   `off + i < off + len ≤ array length`. Capacity matters only for re-slicing,
   which checks `b ≤ cap`. Nothing grows a slice.
3. **Aliasing is real.** Two slices of the same cell read and write the same
   elements. `copy` behaves correctly when its operands overlap.
4. **Loops terminate within the fuel model and run the same number of times
   as in Go.** A `range` length is fixed at entry, and a three-clause bound
   depends only on names the body cannot change.
5. **`break` is structured.** It leaves the innermost loop only, and the
   evaluator treats a `break` outside a loop as a fault. Lowering never emits
   one.
6. **Errors are first-order values** with no methods. Their only observable
   property is nil-ness.

## Testing

- **Known answers from Go**, generated from the pinned sources after a
  sha256 check, with `-tags purego`:
  - field `Equal`, `IsNegative`, `Absolute` and `SqrtRatio` (both results);
  - `Bytes` for edwards25519 and the four fiat curves;
  - `InvertEndianness` at lengths 0, 1, 2, 31 and 32;
  - fiat `Equal`, `One` and `Set`;
  - `ConstantTimeCompare` with equal slices, unequal slices, different
    lengths and empty slices;
  - aliasing cases: `copy` onto itself and onto overlapping halves, and
    `InvertEndianness` in place.
- **Proof tests in Lean** for slice aliasing, heap promotion, `copy`
  overlap, `range` copy semantics, `break`, and tuple-assignment order.
- **Refusal tests:**
  - out-of-range access stops with no result;
  - lowering refuses `break` outside a loop, signed `/` and `%`, a loop
    bound the body assigns, a non-constant `make` length, and `append`.
- **Mutations:** each must make a known-answer check fail:
  - a slice bound off by one;
  - tuple assignment evaluated write-first;
  - `byteorder.LEPutUint64` with its bytes reversed.
- **No regressions:**
  - no existing theorem statement changes;
  - `constantTimeCompare_spec` rests on the derived function;
  - the recorded kernel times (`p256Mul_eval`, `eval_mul_lit`,
    `add64_source`) and the P-256 known-answer heartbeat limit stay within
    budget.

## Order of work

1. Slice and error values, heap promotion, `range`, `break`, `/`, `%`,
   tuple assignment and the conversion in the evaluator, with proof tests.
2. Lowering for the new forms, the loop-bound rule and programs made of
   several packages, with refusal tests and an evaluation-order test.
3. Pin `byteorder`. Translate the 21 targets and their callees whole.
   Remove the `ConstantTimeCompare` rewrite and reprove its spec.
4. Known answers from Go, mutations and NOTES.

## Exit criteria

- The 21 targets and their callees lower with no refusal, checked by the
  kernel.
- Every known answer and mutation check passes.
- `lake build` (no warnings), `lake test`, `tools/check-axioms.sh` (declared
  count 1), `normalize-go.py --check`, `--check-scope` and `--selftest`,
  `shallow-go.py --check`, and the oracle checks `asts` and `mutation-asts`
  all pass.
- The `ConstantTimeCompare` rewrite and its hand-written bridge are gone.

## Amendment 1 (2026-10-31): the evaluator change reaches Analysis and Lower, and the store slice stays

**Analysis and Lower are re-pinned twice.** The new forms are new
constructors of `GoExpr`, `GoPlace` and `GoStmt`. Every walk over those
types in `Go/Analysis.lean` is a total match, written that way so that a new
constructor forces a decision. `Go/Semantics.lean` imports Analysis, so the
evaluator cannot be built until each walk has a sound arm for each new form.
`Go/Lower.lean` has total matches too (`stmtReads`, `stable` and the place
walks). So the evaluator change also gives Analysis its arms for the new
forms. Each arm over-approximates what the form reads, writes, assigns,
addresses or declares. The same change gives Lower minimal arms that lower
nothing new: they read every operand and are never stable. Both files are
re-pinned with that change, and again with the lowering change. This replaces
the statement above that each trusted file is re-pinned once.

**The store-backed byte slice stays beside the heap slice.** The value
`sl`, a byte slice over `State.store`, is kept unchanged, together with
everything that uses it. `ConstantTimeCompare`, `ConstantTimeCopy` and the
aliasing proofs are stated over it today, and their evaluation and theorems
must not change. The heap slice `hslice cell path off len cap` is a second
value beside it, used by every new form. When `ConstantTimeCompare` is
translated from source, it uses the heap slice.

**Correction.** "No existing program slices" above should read: no existing
program uses the new heap slice. Existing programs do use the store slice
`sl`, and their evaluation is unchanged.

**Conditional `break`.** The fragment has no block `if`, so `if c { break }`
(as in `Element.bytes`) is its own statement, `brkIf c`. It evaluates `c`
once. If `c` is true it leaves the innermost loop exactly as `break` does.
If `c` is false, execution carries on. Outside any loop, only a true `c` is
a fault, as `break` is there; a false `c` carries on there too. Lowering
emits it only inside a loop. It reads `c` and writes nothing.

**Pointer conversions and linking, made precise.** The pointer conversion is
accepted only between pointers to arrays of identical type, as the section
above says. Linking refuses any qualified function name that it would
define twice, not only two packages with one name.

**Signed `/` and `%` are in scope.** `Element.bytes` divides a signed `int`
(`bitsOffset/8`, `bitsOffset%8`), so the evaluator gives `/` and `%` Go's
rules at every signed type it has (`int32`, and `int` as `int64`), as well
as the unsigned ones. The quotient truncates toward zero. `x % y` has the
sign of `x`, and `x == (x/y)*y + x%y`. `MinInt / -1` is `MinInt` and
`MinInt % -1` is 0, and neither panics. Division or remainder by zero stops
evaluation. These are the rules Prelude assumption (A5) already states and
was probed against; Prelude does not change. The "Unsigned `/` and `%`"
entry above and the refusal of signed operands in lowering no longer
apply.

## Amendment 2 (2026-11-01): how the targets were linked and pinned, `int(b)`, and the re-pins

Translating the targets changed four things the sections above state.
NOTES.md ("Linked functions" and "Fixed slices, errors and calls between
packages") has the detail.

**byteorder.** `internal/byteorder/byteorder.go` is pinned under
`reference/go1.24.7/` with its sha256, and only `LEPutUint64` is translated.
The field's fe.go imports `crypto/internal/fips140deps/byteorder` instead, a
forwarding package whose `LEPutUint64` is one call of `internal/byteorder`'s.
It is not pinned: it is recorded as skipped, with its sha256, in
`reference/go1.24.7/README.md`, and the field's `byteorder.LEPutUint64`
resolves to `internal/byteorder`'s function. Two packages named `byteorder`
would collide in linking.

**Names, and the manifest `link` key.** The section "Programs made of
several packages" says functions keep package-qualified names. That holds
for `subtle` and `byteorder`, which are linked under their names
(`subtle.ConstantTimeCompare`, `byteorder.LEPutUint64`). The fiat and field
functions keep their unqualified names: qualifying them would change the
programs that `p256Mul_eval`, `eval_mul_lit` and `ed25519_kat_kernel` rest
on. The targets are translated through a new manifest key, `link`, in a
section of their own per module, and each linked program is the existing
unqualified table, the new functions and the qualified packages, as one flat
`Program`. Two guards on every linked program stand in for qualification:
every key is distinct, and no fiat or field type name is the name of a
linked package (a method call is keyed by its receiver's type name).

**`int(b)` of a byte, and Prelude.** The field's `IsNegative` converts a
`uint8` to `int`. That needed a twelfth conversion, `u8_to_int` (zero
extension), in Prelude's (A4) and in `Semantics.convVal`. So, contrary to
"Trusted core" and Amendment 1, `Prelude.lean` did change, once. `Bits.lean`
did not.

**The re-pins.** This replaces the statements above about how often each
trusted file is re-pinned. Each re-pin is in the commit of its change, with
a history line in `tools/check-axioms.sh`:

- `Value.lean` once (the slice and error values).
- `Semantics.lean` four times: the slice forms, errors, `break`, `range`,
  two-target assignment, `copy`, heap declarations, unsigned `/` and `%`
  and the pointer conversion; the conditional break, with the pointer
  conversion narrowed to arrays; signed `/` and `%`; `int(b)` of a byte.
- `Program.lean` twice: programs of several packages; the refusal of a
  qualified function name defined twice.
- `Analysis.lean` three times: arms for the new forms; arms for the
  conditional break; the loop-bound rule and the heap-promotion marking.
- `Lower.lean` five times: minimal arms for the new forms; an arm for the
  conditional break; the lowering of the new forms; the element read of a
  single call's result and named pointer or slice results left undeclared
  in a program; every named result checked so none can shadow a package
  variable.
- `Prelude.lean` once: `u8_to_int`.
