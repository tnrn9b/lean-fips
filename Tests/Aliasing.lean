/-
  Tests/Aliasing.lean — REVIEW FOCUS ITEM 5.

  "Exact aliasing. `XORBytes` permits `dst` exactly overlapping `x` but panics
  on inexact overlap; `ConstantTimeCopy` with `x` and `y` aliased must be
  distinguishable from the non-aliased case."

  ## EVERY THEOREM THIS FILE EXERCISES LIVES IN THE LIBRARY, NOT HERE

  `tools/check-axioms.sh` builds its check file with `import GoFips140Lean`
  alone, and `Tests` is a separate `lean_lib`. So a theorem declared in this
  directory has its axiom footprint checked by NOBODY. Every lemma carrying
  real content is therefore in `GoFips140Lean/Fips140/SubtleDerived.lean` or
  `GoFips140Lean/Fips140/Subtle.lean` and listed in the gate's THEOREMS array;
  this file holds `#guard`s that RUN them, plus `example`s that re-check the
  stated numbers by computation.

  That split is deliberate and it is the second time this project has had to
  make it: Task 10's fix round moved four theorems out of `Tests/` for exactly
  this reason, and the note above `no_total_f_accBody` records why.

  ## WHAT IS PINNED HERE AND WHAT IS NOT, STATED PLAINLY

  **`ConstantTimeCopy` aliasing: FULLY exercised.** The store model makes
  aliasing expressible, so each of the three cases is a running computation:

  | case | guard below |
  |---|---|
  | exact overlap, `v ∈ {0,1}` | `copyAliasSelf` identity |
  | exact overlap, `v ∉ {0,1}` | `copyAliasSelf` identity (undefined for distinct slices!) |
  | inexact forward | `copyAliasShift` |
  | inexact BACKWARD | `copyAliasBackward` — the CASCADE, and the two models disagree |
  | non-aliased, same inputs | `copyDerived` — the distinguishing case |

  **`XORBytes` aliasing: PRECONDITION only, NOT panic behaviour.** The body is
  outside the fragment four times over — function calls, slice expressions,
  address-of and `||` all have no constructor, and the normalizer refuses the
  body outright over its `// arch-specific` comment. All four were measured;
  the assessment is in `SubtleDerived.lean`'s `XORBytes` section and the
  measurements with their exact error text are in the task report. So what this
  file can run is `XORBytes.Pre` — the documented "overlap exactly or not at
  all" rule as a decidable predicate — and NOT a parse of the Go body panicking.

  The difference matters: `xorBytes_alias_pre` says the CONTRACT accepts exact
  overlap and rejects inexact overlap. It does not say the implementation
  panics, because the implementation is `alias.InexactOverlap` plus assembly,
  and neither is modelled. Calling the guard anything stronger would be the
  silent weakening this task was told not to commit.

  ## THE UNTESTED-CASE DISCIPLINE

  `Legacy.constantTimeCopy`'s FAITHFULNESS CAVEAT used to end "Callers in this
  module never alias; that obligation is discharged outside Lean." That
  sentence has since been replaced at the definition by a pointer to the
  measurement below.

  **The old sentence was a statement about test coverage, not a guarantee** —
  the exact shape of Task 6's error, which enumerated how a body could change
  a slice HEADER and concluded about the bound's VALUE. So no such caveat is
  relied on anywhere below. Instead the case it waved away is PINNED:
  `copy_alias_backward_cascades` is a running counter-example that the `Array`
  model and the store model give different answers on aliased input, and this
  file executes it.

  The one argument of that shape still in play is about `ConstantTimeCompare`,
  and it has been replaced by a decidable property of the body rather than a
  claim about callers: `GoStmt.writesStoreList cmpList = false`, so no
  execution of the compare body writes any backing array and no two slice
  headers can interact through the store. `compare_writes_no_store` checks it,
  with `cpyList`'s `true` alongside so the check is not vacuous.

  ## SCOPE

  Functional correctness only. Nothing here says anything about timing.
-/
import GoFips140Lean
import Tests.Lower

open Go
open Go.Fips140.Subtle
open Go.Fips140.Subtle.Src
open Go.Fips140.Subtle.Derived

namespace Tests.Aliasing

/-! ## 0. `containsRejectList = false` on every body used below

  **The guard is opt-in and buys nothing unasserted**, so it is asserted here
  even though this file parses NO NEW GO TEXT: every aliasing claim below runs
  `copyAst` or `compareAst`, the same parses Task 9 produced, and
  `Tests/Derived.lean` already asserts this for all six. Re-asserting on the
  two this file actually executes means a regression that let a `.reject` node
  into either parse would fail HERE too, rather than only in a file a reader of
  this one has no reason to open.

  `XORBytes` has no entry because there is NO PARSE of it — see section 5 and
  the assessment in `SubtleDerived.lean`. That absence is the point, not an
  omission. -/

#guard Go.containsRejectList copyAst = false
#guard Go.containsRejectList compareAst = false
-- And on the restated forms the aliasing proofs are actually stated against,
-- which `copyAst_eq` and `compareAst_eq` pin to the parses above:
#guard Go.containsRejectList cpyList = false
#guard Go.containsRejectList cmpList = false
-- Not vacuous: the checker does find a `.reject` when one is present.
#guard Go.containsRejectList (GoTest.ls (fromExternal go "a + b = c")) = true

/-! ## 1. `ConstantTimeCopy` with `x` and `y` EXACTLY ALIASED

  Both slice headers are `⟨0, 0, n⟩` over one backing array, so a write
  through `x` is visible through `y`. The result is the identity.

  `copy_alias_self` is the general theorem (every `v`, every array, under the
  `2 ^ 63` size bound). These guards run it at concrete data. -/

-- The identity, at the two DEFINED values of `v`.
#guard copyAliasSelf 1 #[1, 2, 3] == some #[1, 2, 3]
#guard copyAliasSelf 0 #[1, 2, 3] == some #[1, 2, 3]

-- And at `v` OUTSIDE `{0, 1}`, where the NON-aliased function is undefined.
-- This is the asymmetry `copy_alias_self`'s missing `v` hypothesis records.
#guard copyAliasSelf 7 #[1, 2, 3] == some #[1, 2, 3]
#guard copyAliasSelf 2 #[1, 2, 3] == some #[1, 2, 3]

-- The empty slice: zero iterations, Review Focus 4's case for this function.
#guard copyAliasSelf 1 #[] == some #[]

/-- The library theorem `copy_alias_self_undefined_v`, re-stated here so this
    file FAILS if it is weakened. It is in the axiom gate's THEOREMS list, as
    is the general `copy_alias_self`; no `example` in this file consumes the
    general `copy_alias_self`, nor `constantTimeLessOrEq_spec`,
    `constantTimeCompare_spec` or `constantTimeCopy_spec` — those rely on the
    gate alone. -/
example : copyAliasSelf 7 #[1, 2, 3] = some #[1, 2, 3] :=
  (copy_alias_self_undefined_v).1

/-! ## 2. ALIASED IS DISTINGUISHABLE FROM NON-ALIASED

  Review Focus 5's literal requirement. Same `v`, same lengths, same initial
  contents of `x`; the ONLY difference is whether `y`'s backing array is `x`'s.

  Non-aliased at `v = 1` returns `y`. Aliased at `v = 1` returns `x`
  unchanged. Different answers, so the model SEES the aliasing — which is the
  thing the `Array`-level model could not do. -/

#guard copyDerived 1 #[1, 2, 3] #[9, 9, 9] == some #[9, 9, 9]
#guard copyAliasSelf 1 #[1, 2, 3] == some #[1, 2, 3]
#guard copyDerived 1 #[1, 2, 3] #[9, 9, 9] != copyAliasSelf 1 #[1, 2, 3]

example : copyDerived 1 #[1, 2, 3] #[9, 9, 9] ≠ copyAliasSelf 1 #[1, 2, 3] :=
  (copy_alias_distinguishable).2.2

/-! ## 3. INEXACT OVERLAP — the case the `Array` model cannot even STATE

  Two slices over base 0 at DIFFERENT offsets. `alias.InexactOverlap` is what
  detects this and `XORBytes` is what panics on it; `ConstantTimeCopy` neither
  detects nor documents it, so the model is the only thing that can say what
  happens.

  ### 3a. FORWARD overlap: the models AGREE, BY LUCK

  `x = a[0..3)`, `y = a[1..4)`. Iteration `i` writes `a[i]` and reads
  `a[i+1]`, so every read is of a cell no earlier write has touched. The store
  model and a simultaneous `Array` reading coincide.

  **This case is therefore NOT evidence that the models agree**, and it is
  pinned to make that explicit rather than to reassure. -/

#guard copyAliasShift 1 #[1, 2, 3, 4] 3 == some #[2, 3, 4, 4]

/-! ### 3b. BACKWARD overlap: THE CASCADE, and the models DISAGREE

  `x = a[1..4)`, `y = a[0..3)`, `a = #[1,2,3,4]`, `v = 1`. Iteration `i`
  writes `a[1+i]`, which is iteration `i+1`'s read of `a[i+1]`. So:

      i=0:  a[1] := a[0] = 1   ->  #[1,1,3,4]
      i=1:  a[2] := a[1] = 1   ->  #[1,1,1,4]   (reads the NEW a[1])
      i=2:  a[3] := a[2] = 1   ->  #[1,1,1,1]

  The store model gives `#[1,1,1,1]`. The `Array` model, handed the same two
  slices as VALUES (`x = #[2,3,4]`, `y = #[1,2,3]`), gives `#[1,2,3]` for the
  new `x` — i.e. `#[1,1,2,3]` for the array — because each write takes its
  value from the ORIGINAL `y`.

  **The two models give different answers, and the store model's is Go's.**
  Go's `x[i] = …` is a sequential write into shared memory and the next read
  sees it.

  This is what discharges `Legacy.constantTimeCopy`'s FAITHFULNESS CAVEAT as a
  MEASURED disagreement rather than an unexamined assumption. It is the
  untested case the "callers never alias" argument leaves open, and it now
  RUNS. -/

#guard copyAliasBackward 1 #[1, 2, 3, 4] 3 == some #[1, 1, 1, 1]
-- What the `Array` model says on the same two slices, read out as values:
#guard Legacy.constantTimeCopy 1 #[2, 3, 4] #[1, 2, 3] rfl == #[1, 2, 3]
-- So the store model is NOT the simultaneous reading:
#guard copyAliasBackward 1 #[1, 2, 3, 4] 3 != some #[1, 1, 2, 3]

example : copyAliasBackward 1 #[1, 2, 3, 4] 3 ≠ some #[1, 1, 2, 3] :=
  (copy_alias_backward_cascades).2.2

/-! ## 4. `ConstantTimeCompare` cannot observe aliasing — a DECIDABLE fact

  Not "no caller aliases compare's arguments", which would be a claim about
  coverage. `GoStmt.writesStoreList cmpList = false`: the compare body
  contains no `assignIdx`, so no execution of it writes any backing array, so
  no two slice headers can interact through the store. True for every caller.

  `cpyList`'s `true` is checked alongside so the first guard is not a vacuous
  property of `writesStoreList` itself. -/

#guard GoStmt.writesStoreList cmpList == false
#guard GoStmt.writesStoreList cpyList == true

-- The observable consequence: a slice compared with ITSELF through one
-- backing array answers 1, exactly as two equal arrays in distinct bases do.
#guard valOf (runFn compareAst compareParams
  [.sl ⟨0, 0, 3⟩, .sl ⟨0, 0, 3⟩] (oneStore #[1, 2, 3])) == some (.i64 1)
#guard compareDerived #[1, 2, 3] #[1, 2, 3] == some (.i64 1)

example : GoStmt.writesStoreList cmpList = false := (compare_writes_no_store).1

/-! ## 5. `XORBytes`: THE ALIASING PRECONDITION, AND NOTHING STRONGER

  **What this section does NOT do: parse `XORBytes`' body or run it.** The body
  is outside the fragment four times over, each measured:

  1. the normalizer's `check_fragment_safe` REFUSES it over `// arch-specific`
     — correctly: running `mechanical` anyway puts the `;` inside the comment;
  2. `GoExpr` has no CALL constructor, so neither `alias.InexactOverlap(…)`
     nor `xorBytes(…)` parses;
  3. no SLICE-EXPRESSION (`dst[:n]`) and no ADDRESS-OF (`&dst[0]`) constructor;
  4. `||` is not in the fragment — the grammar's `or` is Go's bitwise `|`.

  Separately, `ifPanic`'s rule matches the ONE message `constant_time.go`
  panics with as fixed atoms, so neither of `XORBytes`' two messages could
  parse even if calls existed.

  So what runs here is the CONTRACT: `XORBytes.Pre`, the doc comment's "dst
  and x or y may overlap exactly or not at all", as a predicate over
  `SliceRef`. Exact overlap satisfies it; inexact overlap does not, and that
  is where the Go source panics.

  `xorBytes_alias_pre` is named `_pre` and not `_panics` for exactly this
  reason. -/

-- EXACT overlap is PERMITTED: `dst` and `x` are the same slice.
example : XORBytes.Pre ⟨0, 0, 4⟩ ⟨0, 0, 4⟩ ⟨1, 0, 4⟩ := (xorBytes_alias_pre).1

-- INEXACT overlap is NOT: `dst = a[0..4)`, `x = a[1..5)`, same base,
-- different offset, intervals meeting. This is where Go panics with
-- "subtle.XORBytes: invalid overlap".
example : ¬ XORBytes.Pre ⟨0, 0, 4⟩ ⟨0, 1, 4⟩ ⟨1, 0, 4⟩ := (xorBytes_alias_pre).2

-- NO overlap at all is permitted too (three distinct bases) — the other half
-- of "exactly or not at all".
#guard decide (XORBytes.ExactOverlap ⟨0, 0, 4⟩ ⟨0, 0, 4⟩) == true
#guard decide (XORBytes.ExactOverlap ⟨0, 0, 4⟩ ⟨0, 1, 4⟩) == false
#guard decide (XORBytes.ExactOverlap ⟨0, 0, 4⟩ ⟨1, 0, 4⟩) == false

-- The length rule `n = min(len x, len y)`, which IS in the fragment.
#guard XORBytes.n ⟨0, 0, 3⟩ ⟨0, 0, 5⟩ == 3
#guard XORBytes.n ⟨0, 0, 5⟩ ⟨0, 0, 3⟩ == 3
-- Review Focus 4's empty case: `n = 0`, and the Go body returns 0 at once.
#guard XORBytes.n ⟨0, 0, 0⟩ ⟨0, 0, 5⟩ == 0

-- The short-`dst` guard, as a predicate: `n = 3` exceeds `dst.len = 2`.
#guard decide (XORBytes.ShortDst ⟨0, 0, 2⟩ ⟨1, 0, 3⟩ ⟨2, 0, 4⟩) == true
#guard decide (XORBytes.ShortDst ⟨0, 0, 4⟩ ⟨1, 0, 3⟩ ⟨2, 0, 4⟩) == false

-- `XORBytes.result` is DECLARED, not derived — see the assessment. Pinned so
-- a later edit that changed the declared behaviour would be visible.
#guard XORBytes.result #[1, 2, 3] #[0xFF, 0xFF, 0xFF] #[0, 1, 2] 3
  == #[0xFF, 0xFE, 0xFD]
-- Past `n` the destination is untouched: only index 0 is written.
#guard XORBytes.result #[1, 2, 3] #[0xFF, 0xFF, 0xFF] #[0, 1, 2] 1
  == #[0xFF, 2, 3]

/-! ## 6. The two `Fips140/Subtle.lean` specs this task added that have
     ALIASING content, re-run

  `constantTimeCopy_alias_self` is the `Array`-level shadow of
  `copy_alias_self`: at a single `Array` VALUE the function is the identity for
  every `v`. It is the most the `Array` model can say, and the point of running
  it here is the CONTRAST with section 1 — there "aliased" means one backing
  array, here it can only mean two equal values. -/

#guard Legacy.constantTimeCopy 7 #[1, 2, 3] #[1, 2, 3] rfl == #[1, 2, 3]
#guard Legacy.constantTimeCopy 7 #[1, 2, 3] #[9, 9, 9] rfl == #[9, 11, 11]

example (v : int) (a : slice byte) : constantTimeCopy v a a rfl = a :=
  constantTimeCopy_alias_self v a

-- And the refutation of the brief's unconstrained Copy statement, which is why
-- `constantTimeCopy_spec` carries `v = 0 ∨ v = 1`.
example : constantTimeCopy 7 #[1, 2, 3] #[9, 9, 9] rfl = #[9, 11, 11] :=
  (constantTimeCopy_undefined_v).1

-- And `LessOrEq`'s domain hypothesis, likewise: outside it the function
-- disagrees with `≤`.
example : constantTimeLessOrEq (-2147483648) 0 = 0 :=
  (constantTimeLessOrEq_outside_domain).1

end Tests.Aliasing
