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
  P-224, P-384 and P-521 if they fit the heartbeat and memory limits,
  measured one at a time under the watchdog. `Sqrt` (253 to 519 squarings)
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
