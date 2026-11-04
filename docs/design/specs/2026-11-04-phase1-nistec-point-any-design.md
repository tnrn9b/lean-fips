# Phase 1: nistec point calls from any state

Date: 2026-11-04
Status: implemented on branch feat/point-any, with the amendments at the
end of this document.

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

## Amendments (2026-11-04, after implementation)

Each item records where the implementation departs from, or makes precise,
the design above. No statement proved before this piece changed, except
`add_canon` on this branch (item 8).

1. **Canonical globals.** The canonical globals are `(bname, bcell) :: g`
   with `g` free, not "any globals with `g.lookup bname = some bcell`". The
   kernel cannot reduce `List.lookup` on a free list, and a lookup
   hypothesis cannot be used by a definitional check, so the lookup-based
   form is not kernel-reducible. The relation of Compose/RelocAlloc.lean
   (`RelA`) relates canonical globals `(bname, cb) :: G` to the real
   globals `G`, and requires `G.lookup bname` to be the whole real cell that
   canonical cell `cb` is moved to: the real globals must bind `_pNNNB` to
   the moved b pointer, and may bind anything else (a second, shadowed
   binding of `_pNNNB` included). This replaces `Rel`'s equality of globals
   for this layer. The check that the point bodies read no other package
   variable is the fragment check: `fragPt` admits `global x` only for
   `x = bname`, and only as a whole right-hand side, so a nested read of any
   package variable is refused.
2. **The cells a call makes are stated exactly.** The design let the
   canonical runs leave the made cells existential. They do not: each
   canonical theorem states the final heap whole, the made cells' count and
   contents included, through a function per body (`addCells`,
   `doubleCells`, `addAffineCells`, `negateCells`; the generic
   `rcbAddCells` and `rcbDoubleCells` for the pointer layout), checked by
   the same kernel check as the rest of the heap. The stub returns those
   cells. The alternative, a stub that ran the body to find them, would make
   every use of a stub as costly as the real run.
3. **`pointStub`'s signature.** It is
   `pointStub (n : Nat) (bL : Vector UInt64 n) (ltp : Vector UInt64 n → Bool)
   (lay : Layout) (sh : PointShape) (F : List Nat → List (APt n) → Int64 →
   PtOut n) (bName : String) (fuel : Nat) : Stub`: the limb count, b's limbs
   (the b-cell check) and the limb check (operands below p) come before the
   layout, the shape, the result function, b's package variable and the
   canonical fuel. `F` returns the receiver's new value, the returned
   pointer (the receiver's or a made cell's) and the made cells.
4. **Four more fragment forms.** Beyond the field's `fragE`/`fragS`, the
   point bodies use, and `fragPt` admits: `callTo (some (var x)) f args` (a
   call whose pointer result goes to a local); `newObj` as a call argument
   (the receiver of `new(E).Op(…)`); `define x (newObj t)`; and
   `define x (global _pNNNB)` (in `pNNNB()`). `callTo none` is admitted too;
   no point body uses it. Calls are keyed on the callee's name in both
   forms.
5. **The fragment check is split per function.** The literal-list check of
   every function the point code reaches (`fragPtProg`) peaked at 3.76 GB
   for P-256 and 3.64 GB for P-224 as one `kernel_rfl`, near the 4 GB line.
   `FragPtProg.of_parts` (Compose/PointStub.lean) assembles `FragPtProg`
   from per-part checks; P-224, P-384 and P-521 use five parts (points,
   Element and b; `Mul`; `Add` and `Sub`; `Square`; `Selectznz` and
   `CmovznzU64`). P-256 keeps its single check (3.76 GB).
6. **P-384 and P-521 `Mul`/`Square` fragment facts come from the field
   layer.** A direct check of `p384Mul` or `p384Square`, one function per
   part, peaked at 5.5 GB: the cost is lowering the 694-statement body in
   the kernel. Instead, `fragPtA_of_fragE`, `fragPt_of_fragS` and
   `fragPtSub_of_fragS` (Compose/PointStub.lean), proved theorems, derive
   those parts from the field layer's existing kernel-checked facts
   (`P384Any.p384_frag_mul`/`_square`, and `P521Any.p521_frag_mul`/`_square`,
   which were checked on P-521's body pieces). Nothing is trusted that was
   not already checked.
7. **Reloc.lean's lemmas are generalised over the relation.** The
   expression and statement lemmas of Compose/Reloc.lean are stated for any
   relation with five properties (`RelOps`) and a generic call hypothesis
   (`CallsSimG`), so RelocAlloc reuses them for `RelA`. The original names
   are kept as corollaries; no statement changed.
8. **`add_canon` is stated on `callWith`.** The first canonical run
   (P-256 `Add`) was stated on `stubbed … p256ElemStubs` with existential
   made cells. It is now stated on `callWith p256Prog (m + 3)`, the real
   program, with the made cells exact (item 2); the two forms are equivalent
   by `stubbed_eq`, and nothing else used the first.
9. **Smaller points.** The canonical fuel is 3 on every curve. The
   condition "limbs are below p" is checked by the stub (`ltp`) on the
   operands at the positions the shape marks (`sh.lt`: operands 1 and 2 for
   Add, Select and AddAffine, operand 1 for Double, operand 0 for Negate and
   Projective), as the design lists, although the canonical runs themselves
   hold for any limbs: the limb-level results decode to the formulas only
   below p, so a call with an operand not below p is declined.
   Tests/Compose.lean, not a file listed above, holds the guards of the
   relocation of an allocating run; the fresh-cell planted bug is planted
   there. The three planted bugs have no second check: what catches each
   is its failing guards, and the script requires that every error the run
   reports be one of them, and that the run ended as a normal Lean failure
   (not killed by the memory cap or a watchdog).
