# Phase 1: P-521's field multiply split by rows, and P-521's points

Date: 2026-11-03
Status: implemented, with the amendments at the end, which bring the
design's text to what was built. NOTES ("The P-521 field multiply, split by
rows" and "The P-521 points, at the level of formulas") records what was
proved and what each check cost.

## Why

The nistec formulas piece proved Go's `Add`, `Double` and `Select` on P-224,
P-256 and P-384 against the complete formulas of Renes, Costello and Batina,
and P-256's `AddAffine` as well. It left P-521 out (Amendment 1 of
docs/design/specs/2026-11-03-phase1-nistec-formulas-design.md). The
evaluator checks of P-521's `Mul` and `Square` were refused on cost, and
without them P-521 has no field stubs and so no point theorems. The refusal
rests on an extrapolation, 38–58 s and about 11–16 GB per check; no P-521
`Mul` check was run.

This piece splits those checks by rows, so that each check is small, and then
finishes P-521 as the other curves were finished: the field gate, the
any-state field stubs, and the point theorems.

## Scope

In:

* Generic evaluator lemmas for running straight-line statement lists in
  sequence and in an arbitrary surrounding environment.
* P-521 `Mul` and `Square` evaluator checks, distinct and aliased, built from
  one check per Montgomery row plus one for the tail.
* P-521's `Mul`/`Square` gate theorems, its 22 canonical runs,
  `p521ElemStubs_sound`, and the fragment check.
* P-521 point theorems for `Add`, `Double` and `Select`, including the
  aliased calls go1.24.7 makes (`p.Add(p, t)`, `p.Double(p)` and the table
  lookup's `p.Select(table[i-1], p, cond)`).

Out: the group law, scalar multiplication, and everything that runs `Invert`
or `Sqrt`.

## Budget

Every new check stays under 4 GB of peak memory and within the design's 60 s,
so no new module joins `HEAVY_LIB` and a parallel CI build is not made worse.
Each check is measured under the watchdog, one job at a time, before it is
committed. The 16 GB hard limit and the 20-minute watchdog limit are
unchanged.

## Design

### Layer 1: generic evaluator lemmas (`GoFips140Lean/Compose/Seq.lean`)

Nothing here names a curve.

* `straightLine : List GoStmt → Bool`, decidable: no `return`, no `break`, no
  loop, no call. A row block is shown to satisfy it by `decide`.
* `evalStmtList_append`: if `evalStmtList st s₁ calls = .ok (st₁, .fallthrough)`
  then `evalStmtList st (s₁ ++ s₂) calls = evalStmtList st₁ s₂ calls`. This
  follows from the definition in GoFips140Lean/Go/Semantics.lean: a
  fallthrough continues with the rest of the list.
* A frame lemma: a straight-line block whose reads are a given set of names
  and whose writes are fresh declarations produces the same new bindings in
  any environment that agrees on those reads, and leaves the rest of the
  environment as it was.

### Layer 2: P-521 row pieces (`GoFips140Lean/Gate/P521MulRows.lean`)

* `tools/gen-p521-rows.py` cuts `p521Mul`'s and `p521Square`'s bodies at the
  row boundaries GoFips140Lean/Gate/P521Rows.lean already uses, and emits the
  row blocks and the boundary statements between GENERATED markers. Its
  `--check` mode compares against the lowered program, which
  `tools/shallow-go.py --check` already pins to the Go source.
* For each row k, one `kernel_rfl`: the row's block, run from an environment
  holding fresh variables for the nine limbs of `arg2`, the row's limb of
  `arg1` and the ten-word accumulator, adds bindings equal to `montRow`
  applied to those variables. Dead locals of earlier rows never enter the
  term; the frame lemma carries them. The tail is one more piece.
* Chaining the pieces with layer 1 gives the callee body's result. The method
  wrapper and the call into `p521Mul` stay as they are, so `eval_mul_lit`,
  `eval_square_lit` and their aliased forms have P-384's statements at nine
  limbs.

### Layer 3: the P-521 field and point layers

Following P-384: `mul_run` and `square_run` with their `_alias` and
`_correct` forms in `Gate/P521.lean`; `Gate/P521Any.lean` with the 22
canonical runs emitted by `tools/gen-elem-any.py` and `p521ElemStubs_sound`
from `Gate/ElemAny.lean`; and `Gate/P521Points.lean` with the point theorems
over the pointer-point harness of `Gate/PtrPoints.lean`. `Spec/Decode.lean`
gains `c521.fieldOk`.

The P-521 stub has the conditions of the other curves: pointer arguments are
heap pointers to Elements, any two are equal or disjoint, fuel is at least 2,
and the `Select` condition is 0 or 1. When they do not hold, the real body
runs. Nothing new is trusted.

## Failure handling

1. **Spike gate.** The first task proves the layer-1 lemmas and one row
   piece and measures that piece. If the frame lemma cannot be stated over the
   evaluator's environment, or one row costs more than 4 GB, work stops there
   and the measurements are reported before anything else is built.
2. **A later piece over budget.** If the tail or a canonical run does not fit,
   it is split further (for example, the tail's final subtraction on its own).
3. **No weakened statements.** If a statement cannot be reached within
   budget, it is refused openly in an amendment with measured numbers, as
   Amendment 1 did.

## Testing

* Each `kernel_rfl` is preceded by a `#guard` running the same equation on
  two concrete operand sets, one with limbs near the top of the word and one
  above p.
* `tools/gen-formula-kat.py`: the 24 P-521 known answers for `Add`, `Double`
  and `Select` now also stand behind theorems about Go's P-521 calls.
* `tools/formula-mutations.sh` gains P-521 cases: one operation swapped in one
  row of the shallow reference, an off-by-one in the generator's row cut, and
  P-521's b changed. Each must fail inside the named declaration and on the
  vectors.
* CI runs `gen-p521-rows.py --check` and `gen-elem-any.py --check`.
* Every new theorem is listed in `tools/check-axioms.sh`; no `bv_decide`, no
  `native_decide`, and `ALLOW_NATIVE` stays empty.
* NOTES records each new module's time and peak, and the totals of a full
  serial gate from an empty cache (`SERIAL_BUILD=1`).

## Documentation

NOTES gains "The P-521 field multiply, split by rows" and "The P-521 points,
at the level of formulas"; its "not proved" list drops P-521. The formulas
design gains an amendment pointing here, which replaces Amendment 1's refusal
with the measured outcome.

## Amendments (2026-11-03)

These amend the design above to match what was built. None weakens a
statement: the theorems named under Scope are proved with the statements
given there.

1. **The frame lemma's reads are expressions.** Layer 1's frame lemma
   (`straightLine_frame`) takes the expressions a block reads, each with
   its value, rather than a set of names: a row reads the words of `arg2`
   through a pointer, and that pointer is a frame pointer in the small
   state of the row check and a heap pointer in the canonical runs, so a
   set of names cannot say what is read. The block runs alike in any state
   in which those expressions evaluate to those values and its declared
   names are unbound.
2. **The tail is a separate piece, proved directly.** The tail holds nine
   calls of `p521CmovznzU64` and nine stores through `out1`, so it is not
   straight-line and the frame lemma does not cover it. It is its own piece,
   proved from any state: `tailAny` (and `squareTailAny`) runs the final
   subtraction as a block under the frame lemma, then each masked move by a
   lemma proved once for any state, program and fuel, then the stores to
   any location outside the current frame. `out1` may coincide with an
   operand.
3. **The body split is staged.** Reducing the whole body's translation in
   one `decide` passed 8 GB, so the split is checked in stages: the
   `seq_split` tactic reassociates the parsed body into its ten pieces by a
   propositional proof the kernel checks; one `kernel_rfl` per piece
   checks that piece's translation, from a literal scope; and the generic
   `fstmts_chain` and `lowerFn_of` (Compose/LowerSplit.lean) join them into
   the function's translation (Gate/P521BodySplit.lean).
4. **`p521MulBody` is `bodyOf p521MulFn`.** Stated as the projection
   `p521MulFn.body`, any check relating it to the pieces by definitional
   unfolding reduces the whole translation (3.6 GB before it was stopped).
   `bodyOf` is a plain definition, which the kernel unfolds first; the body
   is related to the pieces only by rewriting with `p521MulFn_eq`.
5. **What `gen-p521-rows.py --check` compares against.** The generator reads
   the normalized source text of the two functions (`p521MulSrc`, `p521SquareSrc` in
   GoFips140Lean/Phase1/NistecFiatSrc.lean), cuts it at the row boundaries,
   checks the cut against the shape fiat generates, and `--check` fails if
   the emitted blocks differ from what it writes from that source. The tie
   between the source and the lowered program is the kernel's: each piece's
   lowering `kernel_rfl` and the split above.
6. **The `Mul`/`Square` `_lit` theorems and canonical runs are composed.**
   They are theorems, not single `kernel_rfl`s. A `kernel_rfl` covers the
   method wrapper and the call frame with the callee answered by a stub,
   for every result function; the stubs (`mulStub`, `squareStub`) are proved
   sound from the body theorems (`mulBody`, `squareBody`), and `stubbed_eq`
   turns that soundness into an equality with the real calls. The canonical
   runs are stated directly at the linked program's heap pointers, with any
   store and globals; no relocation step was needed.
7. **Row names are kept apart by number intervals.** fiat numbers its locals
   in order, and each piece declares one interval of numbers; that two
   pieces' names differ is checked by the intervals (`rowOk`, `rangeOk`),
   one small `decide` per piece. Comparing each row's names with every
   earlier name took 7.36 GB.
8. **The budget is per check.** The 60 s of the design applies to each
   check, not to each module. Every check is under 4 GB and 60 s on its
   own (no row, tail, lowering or wrapper check exceeds 3.4 s of kernel
   time and 2.33 GB), but a module holds many checks:
   Gate/P521MulRows.lean takes about 99 s
   (103 s in the serial build from empty) and about 3.1 GB as a module, and
   Gate/P521BodySplit.lean 76 to 96 s and 2.6 GB. Both stay below the
   4 GB line, so neither joins `HEAVY_LIB`.
9. **The second check of each P-521 planted bug.** For the swapped row
   operation, the vectors are the 16 P-521 `Mul` and `Square` known answers
   of Tests/FiatKAT.lean, run on the shallow reference with the bug; the
   point vectors do not read that reference. For the moved row cut, no
   known answer reads the generated pieces, so the second check is the
   generator: `--check` refuses the block with the moved cut, and the
   generator with its cut moved refuses the source. For P-521's b, the point
   vectors, as for P-256's. The builds for all three P-521 bugs (and for
   P-256's changed b) run `lake env lean -M 6000`, a 6 GB memory cap, on
   the module's file cut off after the expected declaration, or before it
   when it is a `kernel_rfl` or a `by decide` behind its guard, since
   Lean goes on elaborating after a failing `#guard` and would otherwise
   hand a later `kernel_rfl` or `decide` a false claim.
