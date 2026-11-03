# Phase 1: P-521's field multiply split by rows, and P-521's points

Date: 2026-11-03
Status: design approved, not yet implemented.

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
