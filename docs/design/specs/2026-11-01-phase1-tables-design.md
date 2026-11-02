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

## Amendment 1 (2026-11-01): the design as built

Where this section and the text above differ, this section holds. NOTES.md
("The edwards25519 lookup tables") has the detail.

**Order of work.** Four steps, not three:
1. the front end: the six heads and the four table types reach lowering,
   `int8` parses into the surface tree, and the scan records what lowering
   refuses; no trusted file changed;
2. `int8` in the evaluator with the Go probe and guards, and the lowering
   the scan showed missing, in one commit;
3. the six functions and four types translated whole into the linked set,
   their `refusals.tsv` rows removed; no trusted file changed;
4. known answers, planted bugs, NOTES and this amendment; no trusted file
   changed.

**Trusted core.** `Value.lean`, `Prelude.lean`, `Semantics.lean` and
`Lower.lean` were re-pinned once each, all in the commit of step 2, with a
history line each in tools/check-axioms.sh. `Lower.lean` needed `int8` as a
basic type and a value read of an element of a field or of an element
(`v.points[x/2]`). `Analysis.lean` did not change, nor did `Program.lean`
or `Bits.lean`.

**Constants that do not fit.** In place of "a constant that does not fit is
refused, as Go's compiler refuses it": a constant out of range for `int8`
is refused where lowering types it (`var y int8 = 200`, `return 200`, a
struct field, a call argument); elsewhere (`int8(200)`, `x + 200` with
`x int8`) lowering keeps the constant and the evaluator stops when it
reaches it, so no wrapped value is ever given. A constant in code that
never runs is not refused, though Go's compiler would refuse the program.
`int8(-128)` written with a unary minus under the conversion is refused (an
untyped constant under unary minus has no type here), an over-refusal
shared with every signed type.

**The evaluation order of a call statement.** Go fixes the order of the
calls in a statement, not when the other operands are evaluated relative to
them. An operand read beside a call is accepted only when every order Go
permits gives the same result, by the existing order check of the lowering.
A method call with a pointer receiver on `&a.f[e]` reads only the index
variables and the base pointer when the receiver is evaluated, never the
element's contents; it is refused when a call among its arguments can write
the index variables or the base pointer, or when the receiver operand reads
a cell itself. The nested `FromP3` chains are accepted under this rule. A
value read through a pointer beside any call is refused even when the call
can change nothing, an over-refusal no target has.

**Bounds of a taken address.** In place of "the index is evaluated once,
before the call, and bounds-checked": the index of `&v.points[i]` or of
the receiver `v.points[i+1]` is evaluated once, before the call, and its
bound is checked when the element is read or written through the pointer,
not when the address is formed. Every target reads or writes through each
such pointer, so each run stops where Go panics. Since then the evaluator
also checks the location when the address is taken (`&p` reads it and
gives no result if it does not exist), so an address formed out of range
stops the run even if it is never used.

**Fuel.** A table's `FromP3` is eight calls deep with the harness's call,
one deeper than any point function, so the point program's fuel
`edPointFuel` went from eight to nine (eight plus a spare level, as seven
plus one was before). No theorem statement changed.

**Known answers.** In a file of their own, Tests/TablesKAT.lean, generated
by tools/gen-tables-kat.sh in the style of the points' generator, with
tables.go added to its version guard: 99 vectors. An index out of range in
`SelectInto` is a Go run-time panic, which the evaluator gives as
`.typeError`, not `.msg`; it counts when the run stops for any reason but
lack of fuel and a control call with an index in range returns. For
`nafLookupTable8` the x one past the last odd value, 128, is not an `int8`;
x = -128, -3 and -2 are its out-of-range vectors.

**Kernel subset.** Both `SelectInto` methods only, ten vectors in
`tables_kat_kernel`. `projLookupTable.FromP3` and `nafLookupTable5.FromP3`
run no `Invert` but are left out: one vector of either took 39.1 s and
11.5 GB, and 45.2 s and 13.1 GB, in the kernel, over the 30 s and 8 GB
bound. They and the two `FromP3` methods that invert are `#guard` only.

**Planted bugs.** "`int8` division rounding down" is replaced by "the
store of `SelectInto` dropped (`dest` left unchanged)": for division by 2,
rounding down is `x>>1`, which is already a planted bug (caught by the
x = -1 vector). The four, all caught by tools/points-mutations.sh, are `x/2`
replaced by `x>>1` in `nafLookupTable5.SelectInto`, `nafLookupTable5.FromP3`
adding `q` instead of `q2`, the store of `nafLookupTable8.SelectInto`
dropped, and one fewer iteration in `nafLookupTable8.FromP3`; `x>>1` is
also planted in `nafLookupTable8.SelectInto`, so each table's x = -1
vector catches it.

**The link files' rewrites.** tables.go has no rewrite but is read by
go-oracle with the point file's, in the one `#link` entry; the normalizer
checks that those rewrites change nothing in it, including declarations in
a `type ( … )` group, and `oracle-check.sh mutation-asts` plants a change
in the table file's declarations that go-oracle must refuse.
