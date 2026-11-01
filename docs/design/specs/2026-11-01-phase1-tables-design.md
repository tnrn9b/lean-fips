# edwards25519 lookup tables and int8

Date: 2026-11-01

## Goal

Add Go's `int8` to the embedding, and translate the six `tables.go`
functions in the Phase 1 set whole from the pinned go1.24.7 source, linked
into the existing edwards25519 point set.

Claims keep their existing form: when the evaluator returns a value, it is
the value Go's source semantics gives.

## Targets

From `reference/go1.24.7/edwards25519/tables.go`:

| Receiver | Functions |
|---|---|
| `projLookupTable` | `FromP3` |
| `affineLookupTable` | `FromP3` |
| `nafLookupTable5` | `FromP3`, `SelectInto` |
| `nafLookupTable8` | `FromP3`, `SelectInto` |

The four table types are emitted with the point types.

Out of scope:
- `projLookupTable.SelectInto` and `affineLookupTable.SelectInto`, which
  are not in the Phase 1 set;
- `scalarmult.go`, which is not pinned;
- native proof tactics: proofs stay kernel-only.

## int8

- `GoType.int8` and the value form `GoValue.i8 (v : Int8)`.
- Literals and untyped constants become `int8` where Go types them so; a
  constant that does not fit is refused, as Go's compiler refuses it.
- `+ - * & | ^ &^` wrap modulo 2^8.
- `/` and `%` truncate toward zero; `-128 / -1 = -128` and
  `-128 % -1 = 0`; division by zero panics.
- `<<` and `>>` with an unsigned count; `>>` is arithmetic.
- `== != < <= > >=`.
- Conversions both ways between `int8` and every existing integer type,
  with Go's truncation and sign extension.
- An `int8` index is converted to `int` and bounds-checked; a negative or
  too-large index panics.

Each rule is checked at −128, −1, 0, 1 and 127 against a Go probe.

## Lowering

- Method calls on an element of an array field
  (`v.points[i+1].FromP3(…)`), and `&v.points[i]` as an argument: `hptr`
  with a field step then an index step. The index is evaluated once, before
  the call, and bounds-checked.
- Nested call chains
  (`v.points[i+1].FromP3(tmpP3.fromP1xP1(tmpP1xP1.Add(q, &v.points[i])))`)
  use the existing call lifting, innermost first, as Go evaluates them.
- `tmpP3`, `tmpP1xP1` and `q2` have methods called on them and are
  heap-promoted by the existing per-package rule.
- The loops `i < 7` and `i < 63` use the existing counted-loop rule; the
  body writes `v.points[i+1]` through the receiver and changes neither the
  bound nor `i`.
- `*dest = v.points[x/2]` is the existing whole-struct copy through a
  pointer, with an `int8` index.

Lower and Analysis change only if the scan in the first task shows a form
above is not yet lowered.

## Linking

The six methods and four types join the linked edwards25519 point set; no
new manifest key. The distinct-key and no-type-equals-package guards cover
the new names.

## Trusted core

Value (the `int8` type and value), Prelude (the `int8` operations) and
Semantics (their rules) are re-pinned once each. Lower and Analysis are
re-pinned once each if the scan requires it. Program and Bits do not
change. Each re-pin goes in the same commit as the change, with a history
line.

## Cost

`nafLookupTable8.FromP3` performs 63 additions and 64 affine conversions,
each running `Element.Invert`; `affineLookupTable.FromP3` performs 8.
Known answers for these use few vectors, with times measured. Nothing that
runs `Invert` enters the kernel subset; the existing check that the subset
holds on the program without `Invert` enforces this.

## Soundness argument

The new obligations, each covered by a test and by review:
- every `int8` operation and conversion matches Go at the edges, including
  wraparound, `-128 / -1`, and arithmetic `>>`;
- an untyped constant is never silently truncated to `int8`;
- an `int8` index is bounds-checked after conversion, so a negative index
  panics rather than wrapping;
- in the nested chains, the index `i+1` and the inner calls are evaluated
  in Go's order, and the receiver element is the one Go writes;
- the temporaries with methods called on them are on the heap.

## Testing

- **int8 guards**: every operation and conversion at −128, −1, 0, 1, 127,
  including `-128 / -1`, `-128 % -1`, `x >> 7` for negative `x`,
  `int8(200)` from a wider type, `uint8(int8(-1))`, and a negative `int8`
  index; expected values from a Go probe.
- **Lowering**: a `_lower_eq` theorem for `nafLookupTable5.SelectInto` and
  for one `FromP3` loop body; an order test for the nested chain;
  promotion tests for `tmpP3`, `tmpP1xP1`, `q2`; a refusal test for an
  `int8` constant that does not fit.
- **Known answers** from the pinned go1.24.7 sources (`-tags purego`):
  each table's `FromP3` from the identity, the generator and a small
  multiple, every entry compared; `SelectInto` for every valid odd `x`
  (1–15 for the 5-bit table, 1–127 for the 8-bit table), plus a negative
  `x` and an out-of-range `x`, which panic. Harnesses keep points on the
  heap, count a panic only with a control call that returns, and check
  operands Go leaves unchanged. A kernel subset excludes every target that
  runs `Invert`.
- **Planted bugs**, added to `tools/points-mutations.sh`: `x/2` replaced by
  `x>>1`; `nafLookupTable5.FromP3` adding `q` instead of `q2`; `int8`
  division rounding down; one fewer iteration in `nafLookupTable8.FromP3`.

## Order of work

1. `int8` in the evaluator (Value, Prelude, Semantics) with the Go probe and
   guards; scan the six targets with the package lowering and record what
   is refused.
2. Any lowering the scan shows missing (re-pinning Lower and Analysis once
   each if so); the six targets and four types translated whole into the
   linked set; their `refusals.tsv` rows removed.
3. Known answers, planted bugs, NOTES.

## Exit criteria

- All six targets lower with no refusal, each with a kernel-checked
  lowering-success proof, and each new construct with a `_lower_eq`
  theorem.
- The `int8` rules match Go at every tested edge.
- Known answers from Go pass for every target, and the kernel subset
  passes.
- Every planted bug is caught by the script.
- Every existing theorem keeps its statement.
- The axiom footprint and the declared count are unchanged; all gates pass;
  proofs are kernel-only.
- NOTES lists the re-pins and any over-refusals.
