# Phase 1: the nistec point formulas, proved

Date: 2026-11-03
Status: implemented, with three amendments: the any-state route (the
amendment of 2026-11-03 under Decision 4), Amendment 1 (P-521's `Mul`
and `Square` refused, and P-521 dropped from the point step), and
Amendment 2, which replaces Amendment 1's refusal with the measured
outcome of the row-by-row split: P-521's `Mul`, `Square` and points are
proved. NOTES ("The nistec point formulas") records what was proved.

## Why

The nistec points piece put every point function of the four curves through
the evaluator. Each lowered tree is pinned to the source, 157 known answers
come from Go, and 17 of them are checked in the kernel. That is evidence by
testing. Nothing yet says what `Add` or `Double` computes.

This piece proves it at the level of formulas. For inputs whose coordinates
are below p, each point function's result, decoded out of the Montgomery
domain, is the published complete-formula algorithm applied to the decoded
inputs. A later piece proves those algorithms against the group law. The two
pieces are split so that this one stays in core Lean and in the evaluator's
own terms.

It also extends the P-256 gate to P-224, P-384 and P-521. All four fiat files
are generated from one template (`word_by_word_montgomery`), and
GoFips140Lean/Arith/Curves.lean already states the generic arithmetic for all
four primes. Only the link from Go to it is missing for the other three.

## Decisions

1. **Statement level: formulas now, group law later.** The target of every
   point theorem is an algorithm from Renes, Costello and Batina, "Complete
   addition formulas for prime order elliptic curves" (eprint 2015/1060),
   §A.2, the a = −3 forms that Go's comments cite: Algorithm 4 for `Add`,
   Algorithm 6 for `Double`, and Algorithm 5 for `AddAffine`.
2. **Functions covered.** `Add`, `Double` and `Select` on all four curves,
   and P-256's `AddAffine`, `Projective` and `Negate`. Out of scope: the group
   law, scalar multiplication, `Bytes`, `SetBytes` and everything else that
   runs Invert or Sqrt, and the seven refused functions (four
   `SetGenerator`, `boothW5`, `boothW6`, `p224Sqrt`).
3. **Composition by patched calls.** `evalStmts` takes its `Calls` as an
   argument, and `runProg` answers calls with `callWith prog n`. This piece
   defines `stubbed prog n`. For a fiat Element method whose arguments have
   the expected shape (pointers to cells holding the curve's limbs), it
   answers with a Lean function: read the operands, compute `montMul`,
   `montSquare`, `modAdd`, `modSub` or `modSelect`, and write the receiver.
   For every other call, and for a call of any other shape, it falls back to
   `callWith prog n`.
   - The piece proves `stubbed prog n = callWith prog n` by function
     extensionality. On the fallback branch the equality is immediate. On the
     stubbed branch it is the statement that the fiat method, run from any
     state with those pointers, writes the generic result.
   - Rewriting the real calls into the patched ones lets each point function
     be evaluated symbolically in the kernel with each field operation as one
     step, about 30 per function.
   - No trusted file changes and no general theory about the evaluator is
     added. Everything is in new files outside the trusted base.
   - Rejected: evaluating each point function whole with the fiat bodies
     inline, which is over the kernel budget for P-384 and P-521; and
     generated shallow references for the point functions, which still need
     this composition step.
4. **The any-state version is the risk, and a spike settles it first.** The
   gate proves each fiat method from the state its harness builds. Decision
   3 needs it from any state: an arbitrary heap and frames, with the receiver
   and operands at arbitrary cells. In the kernel this means evaluating the
   fiat body over a heap that is a variable, which may not reduce. Task 1
   tries two routes on P-256 `Element.Mul`: proving the any-state version
   directly, or proving it from a lemma that a call reading and writing only
   through its pointer arguments leaves the rest of the state unchanged.
   - If neither works, the piece stops after Task 1. The fallback is to
     evaluate each P-256 point function whole and to redesign the
     multi-curve part in an amendment approved before work continues.
   - **Amendment, 2026-11-03.** The direct route fails for a truly
     arbitrary state. The lemma route works, but it needed general theory
     about the evaluator, against Decision 3's "no general theory".
     - GoFips140Lean/Compose/Paths.lean holds a path algebra.
     - GoFips140Lean/Compose/Reloc.lean holds a forward simulation. A fiat
       call from any state is the call from a small canonical state that
       holds only its operands, with every location moved into place.
     - The simulation covers only the statements and expressions the fiat
       code uses (`fragS`, `fragE`, `fragP`). A `kernel_rfl` checks that
       each curve's field functions stay within them.
     - Both files are outside the trusted base; no trusted file changes.

     A stub answers only under these conditions:
     - every pointer argument is a heap pointer to an Element;
     - any two of the pointers name the same location or disjoint ones;
     - the fuel leaves two levels below the call;
     - for `Select`, the condition is 0 or 1.

     In any other case it declines, and the call runs the method's body
     (correct, but not one step). A frame pointer among the arguments is
     declined.
5. **The specification is transcribed from the paper, not from Go.** The
   algorithms are straight-line programs over a small integers-mod-p type,
   parametric in p and b. Each is also proved equal to the paper's
   closed-form polynomials for X₃, Y₃ and Z₃, so that a transcription slip
   has to be matched by the same slip in the closed form to go unnoticed.
   The closed forms are also where the group-law piece starts.
6. **Polynomial identities by `grind`.** The closed-form equalities are
   proved over `Int` with the ring solver in core Lean's `grind`, then
   reduced mod p. `grind` produces ordinary kernel-checked proofs and is not
   a native tactic. Task 1 confirms that it handles identities of this size;
   if it does not, they are proved by hand, step by step.

## Constraints

- Lean 4.35.0, core only. Mathlib stays out.
- Every proof is checked by the kernel. No `bv_decide`, no `native_decide`,
  and `ALLOW_NATIVE` stays empty.
- The seven trusted files (Prelude, Semantics, Program, Bits, Value,
  Analysis, Lower) do not change. A re-pin would need an amendment approved
  before it is made.
- Every new theorem is listed in tools/check-axioms.sh. Every generated file
  has a `--check` mode.
- A concrete `#eval` or `#guard` runs before each `kernel_rfl` or `decide`.
  Element.Invert, a table's FromP3 and any Sqrt are never run under
  `decide +kernel`.
- Each kernel check is measured alone under the watchdog and stays inside
  60 s and 16 GB, aiming for 8 GB. NOTES records the figures.
- A new test module that peaks at 4 GB or more joins the one-at-a-time list
  in tools/build-heavy.sh.

## Design

### The field layer for P-224, P-384 and P-521

This repeats the P-256 gate (GoFips140Lean/Gate/P256*.lean) for each curve.

1. **Shallow references.** tools/shallow-go.py emits P224Ref, P384Ref and
   P521Ref beside P256Ref, behind the same `--check`. Each covers the
   curve's `Mul`, `Square`, `Add`, `Sub`, `Selectznz` and `CmovznzU64`. The
   script's structural checks carry over: every Montgomery row after the
   first is the same statements up to renaming of variables, and `Square` is
   `Mul` with its inputs equal.
2. **Row equalities.** `Gate/P224Rows.lean` and its counterparts: each row is
   `montRow` at the curve's limb count (4, 6 or 9), and `Add` and `Sub` are
   `modAdd` and `modSub`.
3. **Evaluator equalities.** `Gate/P224Eval.lean` and its counterparts: each
   Element method, run from the harness state, equals its shallow reference,
   checked by `kernel_rfl` over limb literals.
4. **Gate theorems.** `Gate/P224.lean` and its counterparts, with P-256's two
   layers: `_run` equalities with the generic functions for every limb
   vector, aliased calls included, and `_correct` corollaries for inputs
   below p.
5. **The any-state version** of Decision 4, for each curve.

P-521's symbolic `Mul` is the check most at risk of the budget, at roughly
five times P-256's work. If it goes over, each row is checked as its own
theorem. If it still does not fit, P-521's field layer, and with it P-521's
point theorems, is refused openly with the measured numbers rather than
weakened.

### The specification

- `Spec/Fp.lean`: `Fp p`, a natural number below p with `+`, `−` and `*`
  mod p.
- `Spec/RCB.lean`: Algorithms 4, 5 and 6 of eprint 2015/1060 §A.2 over
  `Fp p`, parametric in p and b, each with its closed-form equality.
- Each curve's b is written from SP 800-186 (FIPS 186-5 defers to it for the curves).
- **Decoding.** `dec x = val(x) · R⁻¹ mod p`, with R = 2^(64·limbs) and each
  curve's R⁻¹ mod p checked by `decide`. Montgomery multiplication then reads
  as `dec (montMul a b) = dec a * dec b`.
- A theorem per curve: the decoded package constant b (`_p224B`, `_p256B`,
  `_p384B`, `_p521B`, already pinned by the package-variable checks) equals
  the SP 800-186 b.

### The point theorems

Each assumes inputs whose coordinates are below p. Each concludes that the
run succeeds, that every output coordinate is below p, and that the decoded
outputs are:

| Function | Decoded result |
|---|---|
| `Add(p1, p2)` | Algorithm 4 applied to the decoded inputs |
| `Double(p)` | Algorithm 6 applied to the decoded input |
| `Select(p1, p2, cond)`, cond ∈ {0, 1} | p1 if cond = 1, p2 if cond = 0 |
| `Negate(cond)` (P-256), cond ∈ {0, 1} | y negated if cond = 1, unchanged if cond = 0 |
| `Projective()` (P-256) | (x, y, 1) |
| `AddAffine(p1, p2, inf)` (P-256), inf ∈ {0, 1} | p1 if inf = 1, Algorithm 5 if inf = 0 |

Points are read through their paths: by value for P-256, and through the
pointer fields (slice cells, per Amendment 2 of the nistec points design)
for the other curves. The aliased calls scalar multiplication makes, such as
`p.Add(p, t)` and `p.Double(p)`, are stated as well; `q.Add(q, q)`, which Go
does not make, may be stated as an extra.

## Testing

- **Agreement with Go.** The decoded specification, run on all 157 existing
  known-answer vectors, gives Go's outputs, as a `#guard`. This catches a
  specification that is consistent with the code but wrong.
- **Planted bugs**, scripted in the repository: one operation swapped in
  each algorithm, a changed b, and a flipped `Select` condition. Each must
  make a proof or a guard fail.
- tools/check-axioms.sh passes with the new theorems listed.
- NOTES gains a section on what is proved, under which hypotheses, what is
  out of scope, and the measured costs. The status block at the top is
  updated.

## Tasks

1. **Spike** on P-256 `Element.Mul`: the any-state version, `stubbed` and its
   equality with `callWith`, and `grind` on one closed-form identity. The
   result decides whether the piece continues as designed.
2. **The P-256 points**: `Fp`, decoding, the specification with its closed
   forms, and the theorems for `Add`, `Double`, `Select`, `Negate`,
   `Projective` and `AddAffine`.
3. **The P-384 field layer**: references, rows, evaluator equalities, gate
   theorems, any-state version.
4. **The P-224 and P-521 field layers**, P-521 last.
5. **The P-224, P-384 and P-521 points**: `Add`, `Double` and `Select`.
6. **Agreement with the known answers, planted bugs, NOTES and the status
   block.**

## Exit criteria

- Every theorem in the table above, for every curve where the function
  exists, or an open refusal with measured numbers for P-521 (amended for
  P-521: see Amendment 1).
- The field gate theorems for P-224, P-384 and P-521.
- All checks listed under Testing pass, inside the kernel budget.

## Amendment 1 (2026-11-03): P-521's Mul and Square are refused, and P-521 leaves the points

This amendment refuses P-521's `Mul` and `Square` and drops P-521 from the
point step. It departs from the route that "The field layer for P-224,
P-384 and P-521" sets out: that route measures the P-521 `Mul` check, splits
it row by row if it goes over, and refuses with measured numbers only if
the split does not fit either. Here no P-521 `Mul` or `Square` check was run
and no row split was tried.

**Built.** `Gate/P521Rows.lean` in full: fiat's `p521Mul` and `p521Square`
references are `montMul` and `montSquare` at `m' = 1`, and Add, Sub and
Select are the generic functions, for every limb vector. `Gate/P521Eval.lean`
and `Gate/P521.lean` for `Add`, `Sub` and `Select` (distinct and aliased,
`_run` and `_correct`). `c521` in `Spec/Curve.lean`, with `b_ok`.

**Refused.** The evaluator checks of P-521 `Mul` and `Square`, and so the
`Mul` and `Square` gate theorems, the canonical runs, the fragment check and
`p521ElemStubs_sound`.

**Grounds.** The budget under Constraints is 60 s and 16 GB per check,
aiming for 8 GB. The measured `Mul` check is 2.70 GB and 4.3 s at four limbs
(P-224) and 5.73 GB and 15.5 to 15.8 s at six (P-384). Extrapolated to nine
limbs, the peak depends on the model fitted to those two points: about 11.3
to 11.8 GB for a linear fit in the number of fiat's locals or a power law on
the whole-process peak, and 14.1 to 15.6 GB for power laws in the locals or
the limb count on the memory above the import; 38 to 58 s, the top close to
the 60 s budget. The band, about 11 to 16 GB, is above the 8 GB aim, and its
top reaches the 16 GB hard limit. A standard 16 GB CI runner, where lake
builds modules side by side, could not run such a check reliably. No P-521
`Mul` or `Square` check was launched, deliberately, to keep the development
machine safe: the branch's working rule was not to start a check predicted
above 12 GB (a rule of the branch, not of this design), and the local
watchdog stops everything at 16 GB. Only a measured run would place the
check within the band. NOTES ("The P-521 field layer") has the figures and
the fits.

**The row-by-row split** was not tried. It would need a sequencing lemma
through the evaluator (statement lists, carried through the call harness and
the callee's frame) and explicit evaluator states at the row boundaries,
quantified over the locals' values. None of that exists.

**Consequence for the points and the exit criteria.** The point theorems for
P-521 are dropped from this piece: without field stubs for `Mul` and
`Square` they cannot be checked with each field call as one step. The point
step covers P-224 and P-384. For P-521, the exit criterion "an open refusal
with measured numbers" is met by this refusal, whose numbers are measured at
four and six limbs and extrapolated to nine, not measured at nine. The
criterion "the field gate theorems for P-224, P-384 and P-521" is met for
P-224 and P-384, and for P-521's `Add`, `Sub` and `Select`; the rest is this
refusal.

## Amendment 2 (2026-11-03): P-521's Mul and Square split by rows, and P-521's points

This amendment replaces Amendment 1's refusal with the measured outcome of
the route that "The field layer for P-224, P-384 and P-521" sets out: the
P-521 `Mul` check split row by row. The design of the split is
docs/design/specs/2026-11-03-phase1-p521-split-design.md; NOTES ("The P-521
field multiply, split by rows" and "The P-521 points, at the level of
formulas") has the figures.

**Built.** Everything Amendment 1 refused, with the statements this design
gives the other curves at nine limbs:

- the evaluator checks of P-521 `Mul` and `Square`, distinct and aliased
  (`eval_mul_lit`, `eval_square_lit` and their forms, Gate/P521Eval.lean),
  and the `Mul` and `Square` gate theorems (`mul_run`, `square_run` and their
  `_alias` and `_correct` forms, Gate/P521.lean);
- the 22 canonical runs, the fragment check and `p521ElemStubs_sound`
  (Gate/P521Any.lean), and `c521.fieldOk` (Spec/Decode.lean);
- the point theorems for P-521's `Add`, `Double` and `Select`, including the
  aliased calls go1.24.7 makes, with the extras `add_alias` and
  `add_alias_right` (Gate/P521Points.lean).

**How.** Each callee body, 1510 statements, is checked as nine row pieces
and a tail. Each row is a `kernel_rfl` from a small state, carried to any
state by a frame lemma over the evaluator (Compose/Seq.lean); the tail is
proved directly from any state. The body is shown to be exactly those
pieces by a kernel-checked split of its translation. The `_lit` theorems and
the canonical `Mul` and `Square` runs are composed: a `kernel_rfl` covers the
method and the call frame with the callee answered by a stub, for every
result function, and the stub is proved sound from the body theorems. No
check reduces a whole body.

**Measured.** Every check is under the design's budget and the 4 GB line of
tools/build-heavy.sh: no row, tail, lowering or wrapper check exceeds
3.4 s of kernel time or 2.33 GB on its own. The direct checks Amendment 1 extrapolated
were not needed; two whole-body steps that were tried on the way are
recorded as over budget (reducing the whole body's translation passed 8 GB,
and comparing every row's names with all earlier names took 7.36 GB), and
both were replaced by the pieces. The modules are long, not heavy:
Gate/P521MulRows.lean takes about 99 s (103 s in the serial build from
empty) and peaks at about 3.1 GB as a module, and Gate/P521BodySplit.lean
76 to 96 s at 2.6 GB; nothing joins
`HEAVY_LIB`.

**Consequence for the exit criteria.** "Every theorem in the table above,
for every curve where the function exists" is met for P-521 as for the
other curves, and so is "the field gate theorems for P-224, P-384 and
P-521". Amendment 1 stays as the record of the refusal and its grounds;
its extrapolation was not tested, since no whole `Mul` check was run.
