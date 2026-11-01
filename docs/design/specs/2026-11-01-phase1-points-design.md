# edwards25519 points

Date: 2026-11-01

## Goal

Translate the 25 edwards25519 point functions in the Phase 1 set, and the
`checkInitialized` helper they call, whole from the pinned go1.24.7 source.
Extend the embedding with what they need: calls whose result is discarded,
nested struct places, whole-struct copy through pointers, `new(T)` and `T{}`
for struct types, heap promotion of struct locals, struct equality, `panic`,
and the variadic call to `checkInitialized`.

Claims keep their existing form: when the evaluator returns a value, it is
the value Go's source semantics gives.

## Targets

From `reference/go1.24.7/edwards25519/edwards25519.go`:

| Receiver | Functions |
|---|---|
| none | `NewIdentityPoint`, `NewGeneratorPoint` |
| `Point` | `Set`, `Add`, `Subtract`, `Negate`, `Equal`, `fromP1xP1`, `fromP2` |
| `projP1xP1` | `Add`, `Sub`, `AddAffine`, `SubAffine`, `Double` |
| `projP2` | `Zero`, `FromP1xP1`, `FromP3` |
| `projCached` | `Zero`, `FromP3`, `Select`, `CondNeg` |
| `affineCached` | `Zero`, `FromP3`, `Select`, `CondNeg` |

That is 2 + 7 + 5 + 3 + 4 + 4 = 25 Phase 1 functions. `checkInitialized` is
brought in as a callee of `Add`, `Subtract`, `Negate` and `Equal`.

The field functions the targets call must already be whole: `Multiply`,
`Square`, `Add`, `Subtract`, `Negate`, `Set`, `Select`, `Swap`, `Equal`,
`Invert`, `Zero` and `One`. The first task confirms this for each; a missing
one is brought in as a callee.

Out of scope:
- `tables.go` (`int8`, arrays of structs, the lookup-table loops), which is
  the next sub-piece;
- `Point.Bytes`, `Point.bytes`, `Point.SetBytes` and field `SetBytes`, which
  belong with the decoders;
- `scalarmult.go`, which is not pinned;
- algebraic theorems about the point formulas or the group law.

## Linking

The point methods form a linked set beside the field functions, unqualified,
as the fiat and field functions are (the `link` manifest key). Methods are
keyed by receiver type (`Point.Add`, `projP1xP1.Add`, `Element.Add`), so a
call such as `v.X.Multiply(&p.X, &p.T)` resolves to `Element.Multiply` from
the receiver's type. `subtle` stays a named package. The linked set carries
the existing guards: every key is distinct, and no type name equals a linked
package name. The scalar program, the ed25519 harness and
`ed25519_kat_kernel` do not change.

## Package variables

`edwards25519.go` sets four package variables at load time:

| Variable | Go initializer | In the embedding |
|---|---|---|
| `d` | `new(field.Element).SetBytes(<32 bytes>)` | limbs generated from Go; checked |
| `d2` | `new(field.Element).Add(d, d)` | translated and evaluated |
| `identity` | `new(Point).SetBytes(<32 bytes>)` | limbs generated from Go; checked |
| `generator` | `new(Point).SetBytes(<32 bytes>)` | limbs generated from Go; checked |

A generator script reads the limbs from the pinned go1.24.7 sources
(`-tags purego`) and writes them as Lean literals. The 32-byte encodings in
the checks are copied from the pinned file by the normalizer, never typed by
hand. Lean checks, with translated functions only:
- `Element.Bytes(d)` equals the source bytes of `d`;
- `identity` has coordinates (0, 1, 1, 0), and its encoding equals the
  source bytes;
- the encoding of `generator` equals the source bytes. The encoding is y/z
  with the sign bit of x/z set in the top bit, computed with the translated
  `Invert`, `Multiply`, `Bytes` and `IsNegative`.

A valid point has exactly one encoding, so these checks pin the values. The
remaining trust is that Go's `SetBytes` returns the element or point whose
encoding is its input, which is the round trip Go's own tests check. NOTES
records this assumption.

## Lowering

- **Calls whose result is discarded**, in a linked set, including the chain
  `new(projCached).FromP3(q)`. Call lifting keeps left-to-right order.
- **Nested places**: `&p.x`, `v.X` as a receiver, `&v.YplusX`. These lower
  to `hptr` with a longer path; no new value form.
- **Whole-struct copy through pointers**: `*v = *u` lowers to `store` of a
  dereferenced place. The evaluator's `copyVal` gives Go's value semantics.
- **`new(T)` and `T{}`** for struct types: `newObj` and the zero value of
  `T`.
- **Heap promotion of struct locals**: `Analysis.heapArrays` is extended to
  every local struct or array whose address is taken or on which a
  pointer-receiver method is called (`var invZ field.Element;
  invZ.Invert(&p.z)`). Such a local is declared with `varDeclHeap`.
- **The variadic call** `checkInitialized(p, q)` lowers to a fresh heap
  array `[p, q]` and a slice of it, as Go does. Other variadic calls are
  refused.

## Evaluator

- **Equality on structs and arrays** whose fields are comparable, field by
  field (`p.x == (field.Element{})`). Comparing a value that is not
  comparable is a fault, not false.
- **`panic(msg)`** stops evaluation with no result, like the existing
  panics.
- **A slice literal of constant length**, for the variadic call. Range over
  a slice of pointers is expected to work already; the first task confirms
  it.

## Normalizer

`var a, b, c T` is split into one declaration per name, recorded like the
existing `var x = e` rewrite.

## Trusted core

Expected re-pins: Semantics (equality, `panic`, slice literal), Lower and
Analysis (the lowering above). Value, Program, Prelude and Bits are not
expected to change; if one must, an amendment gives the reason. Each re-pin
goes in the same commit as the change, with a history line.

## Soundness argument

A lowering is accepted only if every read happens where Go reads it and
every write lands where Go writes it. The new forms add these obligations,
each covered by a test and by review:
- a struct local that has a method called on it, or its address taken, is
  on the heap, so a pointer to it sees every later write;
- `*v = *u` copies the value; afterwards the two share no storage, and
  `v == u` leaves the value unchanged;
- equality is defined only on comparable types;
- `checkInitialized`'s arguments are evaluated left to right before the
  call, and the slice is fresh;
- a field method whose argument aliases its receiver
  (`v.YplusX.Multiply(&v.YplusX, &invZ)`) reads its inputs as the field
  translation already does.

## Testing

- **Evaluator guards**: struct equality (zero struct, one differing limb,
  nested struct); `panic` stops evaluation; `*v = *u` with `v` and `u` equal
  and distinct; heap promotion of a struct local with a method call; the
  `checkInitialized` slice.
- **Lowering**: a `_lower_eq` theorem (`decide +kernel`) per target;
  refusal tests for a missed promotion, equality on a non-comparable type,
  and a variadic call other than `checkInitialized`.
- **Package variables**: the checks above as `#guard`s and one kernel
  theorem.
- **Known answers**: `tools/gen-points-kat.sh` generates `Tests/PointsKAT.lean`
  from the pinned go1.24.7 sources (`-tags purego`). Every target is
  covered, with the identity, the generator and small multiples of it, a
  point added to itself and to its negation, every receiver aliased with an
  argument (`v.Add(v, v)` and the like), `Select` and `CondNeg` with
  conditions 0 and 1, `Equal` on the same point in different
  representations, and uninitialized points, where `checkInitialized`
  panics. Harnesses run the real linked program; a panic counts only with a
  control call that returns; operands Go leaves unchanged are checked
  unchanged. A subset is re-checked by the kernel, sized to stay within the
  heartbeat and memory limits.
- **Planted bugs**, scripted in the repository and each caught: `ZZ2`
  doubled in the wrong place in `projP1xP1.Add`; the sign flip in `Sub`
  dropped; a shallow `*v = *u`; `checkInitialized` testing only `x`.

## Order of work

1. Scan the 26 functions with the package lowering and record what is
   refused; the evaluator additions (struct equality, `panic`, slice
   literal) with guards; re-pin Semantics.
2. The lowering (nested places, whole-struct copy, `new` and `T{}`, heap
   promotion of structs, the variadic call); re-pin Lower and Analysis.
3. The 25 targets and `checkInitialized` translated whole, the linked set
   and its guards, the package-variable generator and checks; remove their
   `refusals.tsv` rows.
4. Known answers, scripted planted bugs, and the NOTES section.

## Exit criteria

- All 25 targets and `checkInitialized` lower with no refusal, each with a
  `_lower_eq` theorem.
- The package variables are checked as above.
- Known answers from Go pass for every target, and the kernel subset
  passes.
- Every planted bug is caught by the script.
- Every existing theorem keeps its statement.
- The axiom footprint and the declared count are unchanged.
- All gates pass.
- NOTES lists the re-pins, the package-variable assumption and any
  over-refusals.
