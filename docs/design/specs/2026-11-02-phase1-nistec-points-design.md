# nistec points

Date: 2026-11-02

## Goal

Translate the nistec point arithmetic for P-224, P-256, P-384 and P-521
whole from the pinned go1.24.7 sources (`-tags purego`), with the helpers it
calls. Extend the embedding with what it needs: points whose fields are
pointers, keyed struct literals, and calls inside a literal.

Claims keep their existing form: when the evaluator returns a value, it is
the value Go's source semantics gives.

## Targets

From `reference/go1.24.7/nistec/`:

| File | Functions |
|---|---|
| `p256.go` | `NewP256Point`, `p256Polynomial`, `p256Sqrt`; `P256Point.Set`, `.Add`, `.Double`, `.Select`, `.Negate`; `p256AffinePoint.Projective`, `.Negate`; `P256Point.AddAffine` |
| `p224.go` | `NewP224Point`, `p224Polynomial`; `P224Point.Set`, `.Add`, `.Double`, `.Select` |
| `p384.go` | `NewP384Point`, `p384Polynomial`, `p384Sqrt`; `P384Point.Set`, `.Add`, `.Double`, `.Select` |
| `p521.go` | `NewP521Point`, `p521Polynomial`, `p521Sqrt`; `P521Point.Set`, `.Add`, `.Double`, `.Select` |

That is 11 + 6 + 7 + 7 = 31 targets. They call these helpers, which are
translated whole as callees: `p256Square`, `p384SqrtCandidate`,
`p521SqrtCandidate`, and `p224B`, `p256B`, `p384B`, `p521B` (see "The curve
constant b"). The fiat field functions they call are already whole.

Deferred, with the reason:
- the four `SetGenerator` methods, which call the field `SetBytes` (an error
  result);
- `boothW5` and `boothW6`, which return two results;
- `p224Sqrt`, which calls `p224SqrtCandidate` in `p224_sqrt.go`, a file that
  is not pinned.

These seven go with the errors and two-result piece. Also out of scope:
`SetBytes`, `Bytes`, `BytesX`, `BytesCompressed`, the `p256OrdElement`
methods, the lookup tables, `ScalarMult`, `ScalarBaseMult`, the embedded
P-256 generator table, and algebraic theorems about the formulas.

## Representation

`P256Point` holds its coordinates as values: `x, y, z fiat.P256Element`.
`P224Point`, `P384Point` and `P521Point` hold pointers:
`x, y, z *fiat.P384Element`. In the second form a coordinate is a heap cell
reached through the field, and `NewP384Point` allocates three distinct cells.
No new value form is needed: a struct value already holds any `GoValue`,
including `hptr`.

## Linking

Each curve is one linked program, unqualified, made of that curve's point
functions and its whole fiat field (`P256Element.Mul` and the rest, with the
`p256*` fiat functions). Methods are keyed by receiver type, so
`t0.Mul(&p1.x, &p2.x)` resolves to `P256Element.Mul`. `subtle` stays a named
package. The existing guards carry over: every key is distinct, no type name
equals a package name, and the program and its signature table come from one
list. Separate programs per curve keep each kernel check small.

## The curve constant b

Every `Add`, `Double`, `AddAffine` and `Polynomial` calls `pNNNB()`, whose
body is a `sync.Once` closure that calls the field `SetBytes` on a literal of
28, 32, 48 or 66 bytes. It is modelled as a checked package variable, as
`d` was in edwards25519:

- A generator script reads each `_pNNNB` from the pinned sources
  (`-tags purego`) and writes its limbs as Lean literals.
- `pNNNB()`'s body is replaced by `return _pNNNB`: one recorded rewrite per
  curve, with the needle matched exactly once.
- `_pNNNB` is a pointer to a heap cell set up when the program loads.
- A `#guard` and one kernel theorem per curve check that the translated
  `Bytes(_pNNNB)` equals the source literal. The normalizer copies the
  literal from the pinned file; it is never typed by hand.

A field element has exactly one canonical encoding, so the check pins the
value. The remaining trust is that Go's field `SetBytes` returns the element
whose encoding is its input, and that the `sync.Once` cannot be observed:
`SetBytes` has no side effect and no target writes through `_pNNNB`. NOTES
records this assumption.

## Lowering

What follows is expected from reading the source. The first task scans the
targets with the real lowering and records the actual refusals.

- **Pointer fields.** A field holding a heap pointer is passed, or used as a
  receiver, as that pointer: `p.x.Set(q.x)`, `x3.Mul(p1.x, p2.x)`. It is
  never copied as a value.
- **Keyed struct literals.** Omitted fields get their zero value
  (`&P256Point{x: p.x, y: p.y}` leaves `z` zero). Copied fields are copies
  and share no storage with their source.
- **Calls inside a literal.** `&P384Point{x: new(E), y: new(E).One(),
  z: new(E)}`: Go evaluates the calls left to right, so they are lifted in
  that order before the literal is built. Each `new` is a fresh cell.
- **Returning a method's result**: `return y2.Add(y2, p256B())`.
- **A named `bool` result** with explicit `return true` and `return false`.
- **Loops with a parameter as bound** and method calls in the body
  (`p256Square`). The current loop rule admits these, since the bound is
  never address-taken; the scan confirms it.

## Evaluator

No new construct is expected. The first task confirms this. If the scan
finds one missing, an amendment says what and why before any trusted file
changes.

## Normalizer

- `t0, t1 := new(E), new(E)` is split into one definition per name,
  recorded like the existing `var` split.
- The four `pNNNB()` body rewrites above.

## Trusted core

Expected re-pins: Lower and Analysis (pointer fields, keyed literals, calls
lifted from a literal). Semantics, Value, Program, Prelude and Bits are not
expected to change; if one must, an amendment gives the reason first. Each
re-pin goes in the same commit as the change, with a history line.

## Soundness argument

A lowering is accepted only if every read happens where Go reads it and
every write lands where Go writes it. The new forms add these obligations,
each covered by a test and by review:
- each `new(E)` in a literal is a fresh cell, so a pointer-field point never
  aliases its own coordinates;
- a pointer field is passed as the pointer, never copied as a value;
- a keyed literal's omitted fields are zero, and its copied fields are
  copies;
- calls in a literal run left to right, before the literal is built;
- `pNNNB()` returns the same pointer every time, and no target writes
  through it. A guard confirms b is unchanged after every operation in the
  known-answer runs.

## Testing

- **Evaluator and lowering guards**:
  - `NewP384Point` gives three distinct cells; a write through `p.x` leaves
    `p.z` unchanged;
  - a keyed literal with an omitted field has the zero value there, and its
    copied fields share no storage with their source;
  - calls inside a literal run left to right;
  - a named `bool` result returns correctly on both paths.
- **Lowering**: a `_lower_eq` theorem (`decide +kernel`) per target and
  helper. Refusal tests for a pointer field used where its pointee's value is
  needed, a literal naming a field not in the type, and a two-result return.
- **Package variables**: the checks above.
- **Known answers**: `tools/gen-nistec-kat.sh` generates
  `Tests/NistecKAT.lean` from the pinned go1.24.7 sources (`-tags purego`),
  per curve. Inputs are given as limbs from Go, since `SetGenerator` is
  deferred. Every target is covered:
  - the point at infinity, the generator and small multiples of it, a point
    added to itself and to its negation;
  - every receiver aliased with an argument (`q.Add(q, q)`, `q.Double(q)`,
    `q.AddAffine(q, a, 0)`);
  - `AddAffine` with `infinity` 0 and 1, `Select` and `Negate` with
    conditions 0 and 1, `Negate` on both receiver types;
  - `Polynomial` at the generator's x, where it equals y²;
  - `Sqrt` of a square (root and `true`), of a non-square (`false`, `e`
    unchanged), of zero, and with `e` aliased to `x`.

  Harnesses run the real linked program; operands Go leaves unchanged are
  checked unchanged.
- **Kernel subset**: P-256 `Add`, `Double`, `AddAffine`, `Select`, `Negate`
  and `Projective` at a few vectors each; one `Add` and one `Double` each for
  P-224, P-384 and P-521 if they fit the heartbeat and memory limits
  (Amendment 3 records that the P-384 and P-521 Add and Double are `#guard`
  only), measured one at a time under the watchdog. `Sqrt` (253 to 519 squarings)
  and anything over budget stay `#guard`-only, and NOTES gives the measured
  costs.
- **Planted bugs**, scripted in the repository and each caught:
  1. two terms swapped in P-256 `Add`;
  2. `AddAffine`'s `Select` arguments reversed;
  3. an off-by-one in `p256Square`'s loop;
  4. `Projective` leaving `z` zero;
  5. `NewP384Point` sharing one cell for `x` and `z`;
  6. a wrong byte in a `_pNNNB` limb literal, caught by the package-variable
     check;
  7. `p521Sqrt` skipping the square check.

## Order of work

1. Scan the 31 targets and their helpers with the real lowering and record
   what is refused. Add the normalizer rewrites (the define split, the four
   `pNNNB` bodies). No trusted file changes.
2. The lowering (pointer fields, keyed literals, calls lifted from a
   literal), with its guards and refusal tests. Re-pin Lower and Analysis.
3. The targets translated whole into four linked programs with their
   guards; the `_pNNNB` generator and checks; remove the targets'
   `refusals.tsv` rows.
4. Known answers, the kernel subset, the planted-bug script and the NOTES
   section.

## Exit criteria

- All 31 targets and their helpers lower with no refusal, each with a
  `_lower_eq` theorem.
- `_pNNNB` is checked for all four curves.
- Known answers from Go pass for every target, and the kernel subset
  passes.
- Every planted bug is caught by the script.
- Every existing theorem keeps its statement.
- The axiom footprint and the declared count are unchanged; proofs stay
  kernel-only.
- All gates pass.
- NOTES lists the re-pins, the b assumption, the seven deferred functions,
  and what stays out of the kernel with its measured cost.

## Amendment 1 (2026-11-02): bool, and what the scan found

Where this section and the text above differ, this section holds.

**The scan.** With the front end in place, 33 of the 38 functions (31
targets and 7 helpers) lower with no change to the lowering. Pointer fields and calls
inside a literal already lower. Five are refused:
- `p256Sqrt`, `p384Sqrt` and `p521Sqrt`: their named result
  `(isSquare bool)` needs a `bool` type, and `return true` and
  `return false` need boolean literals;
- `p256AffinePoint.Projective`: the keyed literal
  `&P256Point{x: p.x, y: p.y}` leaves out `z`;
- `p256Square`: the loop `for i := 1; i < n; i++` starts at a constant other
  than 0 and has a parameter as bound.

**`bool`.** `GoType.bool` and the literals `true` and `false` are added.
Booleans are already values (`GoValue.bool`). `Go.zeroVal` gains
`.bool ↦ false`, and `evalExpr` gains an arm for the literal. This changes
`Semantics.lean`, which is re-pinned once, in the same commit as the
lowering changes. `Syntax.lean` is not pinned. `Value.lean`, `Program.lean`,
`Prelude.lean` and `Bits.lean` still do not change. Guards: the zero value
of a named `bool` result is `false`; `return true` and `return false` give
those values; a `bool` used in arithmetic or converted to an integer type is
refused, as Go's type checker refuses it.
The errors piece needs `bool` too (`SetBytes` calls `!p256Sqrt(y, y)`).

**Expected re-pins**, replacing the list in "Trusted core": Semantics
(`bool`), Lower and Analysis (omitted fields in a keyed literal, the loop
from a nonzero constant to a parameter bound, `bool` results).

**The loop.** `for i := 1; i < n; i++` with `n` a parameter runs `n - 1`
times when `n ≥ 1` and zero times otherwise, as in Go. Guards cover
`n = 0`, `n = 1` and `n = 2`, and a negative `n`.

**The name `p256Square`.** nistec's helper `p256Square(e, x, n)` and fiat's
`p256Square(out1, arg1)` are different functions in different Go packages,
but share one key in an unqualified link set. The P-256 program resolves
the clash with a recorded rename of nistec's helper, applied to its
declaration and every call site in nistec, with the reason given in
the manifest. A linked program whose keys are not distinct is refused when
it is built, not only by a test guard.

## Amendment 2 (2026-11-02): points of pointers, and Lower's other checks

Where this section and the text above differ, this section holds.
Amendment 1 is left as it was written.

**The scan, corrected.** Amendment 1 says that pointer fields and calls
inside a literal already lower. They lowered, but `NewP224Point`,
`NewP384Point` and `NewP521Point` did not evaluate. Their literal
`&PNNNPoint{x: new(E), y: new(E).One(), z: new(E)}` lowered to
`new(PNNNPoint)` followed by three stores, and the evaluator refuses
`new` of a struct with a pointer in it: `zeroVal` of a pointer is `none`,
since `nil` is not modelled. So eight of the 38 functions needed a
lowering change, not five. After the changes below, and with `p256Square`
renamed, a rescan accepts all 38 on every curve, both with the curve's
`Element` methods alone and with the whole fiat field. Every link set's
keys are distinct.

**The encoding.** For a struct with a pointer or a slice in it, `&T{…}`
is built whole. Every field must be given, since a field left out would
be `nil` and is refused. The lowering emits:

    %c := sliceLit T [T{…}]      // a fresh cell holding the one struct
    %t := &%c[0]                 // the literal's value

The value is the heap pointer `hptr c [idx 0]`, where `c` is the new cell.
The fields' values are computed left to right before the cell is made, as
in Go. This is a change to Lower only. Semantics changes only for `bool`.
For a struct with no pointer or slice in it, `&T{…}` is still `new(T)`
followed by a store of each field it names.

**Soundness obligation for the encoding.** The encoding must give Go's
results. The argument:

- The cell is fresh on every evaluation, inside a loop too. `sliceLit`
  always appends a new cell at the end of the heap. `%c` is a temporary
  that Go cannot spell, and no later statement reads it. It is never moved
  to the heap: the root of a slice element is no local. So nothing but the
  returned pointer reaches the cell, which is Go's `&T{…}`.
- Reads and writes through the pointer go where they go for `hptr c []`.
  `*p` resolves to the location `c, [idx 0]` and a field adds itself to
  the path. A pointer-field point's coordinates live in their own `new`
  cells, and no target rewrites the point's pointer fields.
- Aliasing is preserved. In `p.Add(p, q)`, `q.Add(q, q)` or
  `q.AddAffine(q, a, 0)`, the aliased arguments are the same pointer
  value, so reads of `p.x` and writes through `q.x` reach the same
  coordinate cells, as in Go.
- No target compares the pointer, offsets it or indexes it. Go cannot
  index or slice a `*struct`, and the evaluator converts only pointers to
  arrays. Distinct calls give distinct cells, so a comparison would still
  be right.
- `&PNNNPoint{…}` occurs only in `NewP224Point`, `NewP384Point` and
  `NewP521Point`. `NewP256Point`'s point holds values, so it takes the
  `new` path.

The guards are `newP384Point_lower_eq` (Tests/Lower.lean) and the lowered
and run `NewPP` and `WriteX` (Tests/Heap.lean). The latter check three
distinct coordinate cells, with x and z zero, y one, and a write through
`p.x` that leaves `p.y` and `p.z` unchanged.

**Harness requirement.** A point pointer is `hptr c [idx 0]`, not
`hptr c []`. A harness reads the point it names through the path
(`readPath` on cell `c`), never as `heap[c]`.

**Lower's other new checks**, in the same re-pin:

- **Pointer depth at field places, in a program.** A field's value or
  address (`p.x`, `&p.x`) that is passed as an argument, assigned, given
  to `var x T = e` or returned is refused when its type has a different
  number of leading pointers than the type wanted (`argsPtrOk`,
  `valuePtrOk`). Examples are `&p.x` where a `*E` is wanted and `p.x`
  where an `E` is wanted, with `x *E`.
- **`bool`.** It is a type, and `true` and `false`, when not shadowed, are
  its constants. In a program, arithmetic, bitwise operators and ordering
  on a name declared `bool`, or on a `bool` constant, are refused, and so
  is converting one to an integer type. These checks cover such names and
  constants only. A claim still holds for any source Go accepts, since Go
  refuses the rest.
- **Keyed literals.** Fields may be left out, and each one left out is its
  zero value. The keys must be fields of the struct, each named once, in
  declaration order. This refuses some literals Go accepts (keys in
  another order); the nistec literals are in declaration order.
- **Duplicate keys.** A signature table with two functions of one key is
  refused when it is built (`sigTable`). A program's package and its
  signature table come from one list, so a linked set whose names meet is
  refused before any function is lowered. The key's name and receiver type
  are compared, not the appended key.
- **The loop.** `for i := k; i < b; i++` with `k ≠ 0` and `b` not a
  constant counts `min(b, b - k)`, as Amendment 1 requires.

**Expected re-pins**, replacing the list in Amendment 1: Semantics
(`bool`), Analysis (arms for the `bool` literal), and Lower (everything
above, Amendment 1's items included).

## Amendment 3 (2026-11-02): the known answers and the kernel subset as built

Where this section and the text above differ, this section holds.
Amendments 1 and 2 are left as they were written.

**The kernel subset.** Each candidate vector was measured alone in the
kernel first. P-521's `Add` and `Double` do not fit: `Double` was stopped
unfinished at 150 s and 14.9 GB, and `Add` was stopped by the 16 GB
watchdog after 54 s. P-384's fit the limit but not the aim: alone, `Add`
took 36.1 s at 10.9 GB and `Double` 41.9 s at 12.4 GB, and in a theorem
of its own each (40.6 s at 10.9 GB, 46.1 s at 12.5 GB) they made
Tests/NistecKAT.lean a 12.6 GB process. CI's `lake test` builds the test
modules in parallel on a 16 GB runner, and P-384 `Double` had the least
margin of any kernel check, so both stay `#guard` only, with P-521's, as
"Testing" allows. Of the P-224 and P-256 `Add`, `Double` and `AddAffine`
vectors (12 to 14 s each alone), two fit in one check. The subset is five
theorems, `nistec_kat_p224_kernel` (one `Add`, one `Double`),
`nistec_kat_p256_add_kernel`, `_double_`, `_add_affine_` and `_small_`,
and their conjunction `nistec_kat_kernel`, seventeen vectors in all, each
theorem under 23 s and 7.6 GB. NOTES.md gives every measured cost.

**What the kernel subset may not run.** The program check excludes, beside
`Sqrt`, `SqrtCandidate` and `p256Square` (`nistecP256Square`), any
inversion and any table `FromP3`; no linked program holds either, and a
guard lists the keys taken out of each.

**The wrong byte in b** (planted bug 6) is planted in `_p256B`.
