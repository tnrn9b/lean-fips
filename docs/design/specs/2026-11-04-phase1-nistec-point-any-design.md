# Phase 1: nistec point calls from any state

Date: 2026-11-04
Status: design approved, not yet implemented.

## Why

The nistec point theorems (`add_correct`, `double_correct`, `select_correct`,
P-256's `addAffine_correct`, `negate_correct`, `projective_correct`, and the
affine-addition corollaries in Gate/Group.lean) are stated on the
known-answer harness's heap layout: operand cells first, then for P-224,
P-384 and P-521 the coordinate cells, then `_pNNNB`, fuel `nistecFuel`.
Nothing says what a point function does when called from another state, for
example from inside scalar multiplication, with other frames below it, its
points inside table entries or locals, and other globals bound.

The field layer solved the same problem with stubs: `pNNNElemStubs_sound`
says the program with each Element method stubbed equals the real program,
from any state, through the relocation of Compose/Reloc.lean. This piece
does the same for the point functions, so a later proof of scalar
multiplication can treat each point call as one step.

## Decisions

1. **Interface: point stubs, as for the field.** Per curve,
   `pNNNPointStubs : List (String × Stub)` and
   `pNNNPointStubs_sound : StubSound pNNNProg pNNNPointStubs`
   (`Stub`, `StubSound`, `stubbed` from Compose/Calls.lean).
2. **Scope: the 15 functions with formula theorems.** `Add`, `Double` and
   `Select` on P-224, P-256, P-384 and P-521, and P-256's
   `P256Point.AddAffine`, `P256Point.Negate` and
   `p256AffinePoint.Projective` (the functions `addAffine_correct`,
   `negate_correct` and `projective_correct` are about).
3. **Approach: extend relocation to the point code.** A canonical run from
   the harness layout is carried to any state by a relocation that also maps
   cells the run allocates. The existing canonical runs are reused; the
   generic simulation is proved once per layout (coordinates inline for
   P-256, coordinate pointers for P-224/384/521).
4. **Core Lean only, kernel-only proofs.** No Mathlib, no `bv_decide`, no
   `native_decide`, no axioms, `ALLOW_NATIVE` empty; every `decide`,
   `decide +kernel` and `kernel_rfl` preceded by a concrete `#guard` of the
   same claim.
5. **Budget.** Each kernel check under 4 GB and 60 s; modules built one at a
   time under the watchdog (20 min; 45 min for the axiom gate).

## When a stub answers

A stub for function `f` answers a call `f n args st` only when all hold, and
otherwise declines (`none`), so the real body runs:

- every pointer argument is a heap pointer `hptr c q` to a point value (for
  P-224/384/521, a point whose three coordinate pointers go to three
  pairwise distinct cells);
- the aliasing pattern among the arguments is one the existing theorems
  cover: all distinct, receiver = first operand, receiver = second operand,
  or all the same (per function, exactly the patterns with an existing
  `*_run` theorem);
- the locations the call reads or writes (the points, their coordinate
  cells, and the b cell) are pairwise equal-or-disjoint as the pattern says,
  and the b cell is disjoint from every point and coordinate cell;
- `st`'s globals bind `_pNNNB` to `hptr cb []` and cell `cb` holds limbs
  whose decoding is the curve's b, below p;
- the fuel `n` is at least what the canonical run uses;
- for `Select`, `Negate` and `AddAffine`, the condition argument is 0 or 1;
- every operand's limbs are below p (the hypothesis of the formula
  theorems).

The answer is the real run's result: the receiver pointer returned, the
receiver's cells set to the limb-level result the formula theorems already
name (`addL`, `doubleL`, `selP`, …), every other location unchanged, and the
heap extended by the cells the canonical run allocated, moved.

## Relocation with allocation

The canonical state has n heap cells: the operand point cells, the
coordinate cells (pointer layout), and the b cell; its caller frame is
empty and its globals bind only `_pNNNB`.

- **Roots.** Canonical cell i < n lands at a real root `(c, q)`: a cell and
  a path into it, so a point may sit inside an array or struct. Roots are
  pairwise disjoint.
- **Fresh cells.** Canonical cell n + k, made by `new` during the run, lands
  at real cell L₀ + k, where L₀ is the real heap's length at the call. The
  relation between canonical and real states adds: the real heap is the
  starting heap with the canonical cells put at their roots, followed by the
  canonical fresh cells, moved.
- **Globals.** The real globals bind `_pNNNB` to the moved canonical value
  and may bind anything else. A kernel check per curve confirms the point
  bodies read no package variable other than `_pNNNB`.
- **Frames.** Canonical frame k is real frame k + shift, shift the number of
  frames below the call, as in Compose/Reloc.lean.
- **Forms.** `fragPt` extends `fragE`/`fragS` with `new`, address-of a field
  reached through a pointer, calls whose result is a pointer (assigned or
  discarded), reading a package variable, and returning the receiver. A
  kernel check confirms every one of the 15 lowered bodies, and every
  function they call that is not stubbed, passes `fragPt`.

## Files

| File | Holds |
|---|---|
| `Compose/RelocAlloc.lean` | the extended relocation and relation, `fragPt`, the simulation lemmas (`evalStmts_simA`, `callWith_simA`, `invoke_topA`) |
| `Compose/PointStub.lean` | the generic stub builder and its soundness lemma, once per layout |
| `Gate/P224PointAny.lean` … `Gate/P521PointAny.lean` | each curve's canonical runs over free globals, its stubs, `pNNNPointStubs_sound` |

## Testing

- `#guard`s, per curve and per aliasing pattern, that the stubbed and the
  real program agree on concrete states unlike the harness: frames below the
  call, unrelated heap cells before and after the points, a point inside an
  array cell, coordinate cells scattered through the heap (pointer layout),
  extra globals.
- Decline guards: the stub returns `none` when the receiver aliases the b
  cell, when two points partly overlap, when a `Select` condition is 2, and
  when `_pNNNB` is unbound.
- Planted bugs in tools/formula-mutations.sh, each under a 6 GB cap and
  failing at its `#guard` before any false check: the fresh-cell base off by
  one; a stub answering `Add` with the doubling result; a stub that skips
  the disjointness check.
- The full gate: `SERIAL_BUILD=1 tools/check-axioms.sh`, every generator
  `--check`, `lake test`.

## Risks

- **Canonical runs over free globals.** Today's point runs start from the
  harness's fixed package variables. The canonical runs here must allow any
  other globals. If restating them costs too much in the kernel, the
  fallback is to let the relocation carry the globals as well. The first
  task measures one P-256 `Add` canonical run this way before anything is
  built on it.
- **Simulation size.** The point code's forms are a superset of the field
  code's; the simulation proof for `fragPt` is the largest new proof. The
  field's `fragE`/`fragS` lemmas are the starting point.

## Out of scope

Scalar multiplication; the table lookups (`p256Table`, `SelectInto`);
`Invert`, `Sqrt`, `SetBytes`, `Bytes`; associativity.
