#!/usr/bin/env bash
# Axiom gate.
#
# POLICY (Decision 2). Native tactics (`bv_decide`, `native_decide`) are
# allowed for a theorem that is listed by name in ALLOW_NATIVE below, and for
# no other. `bv_decide` is not axiom-free: it discharges its SAT certificate
# via nativeEqTrue, which mints a per-theorem `..._native.bv_decide.ax_*` axiom
# and moves the LRAT check out of the kernel into compiled code. `native_decide`
# is the same trade by another route. A theorem carrying such an axiom rests on
# Lean's compiler as well as its kernel, so it is checked by less than it looks
# like; that is why each one must be named. ALLOW_NATIVE is empty in Phase 0.
#
# This script prints the axiom footprint of every named theorem in the project
# and fails if anything outside the allowed set appears: a footprint may hold
# propext, Classical.choice and Quot.sound, plus the native axiom of a theorem
# named in ALLOW_NATIVE. Adding to ALLOW_NATIVE has to be a deliberate edit,
# a deliberate edit, rather than something that drifts in unnoticed.
#
# Three further checks stand beside the footprints. ALLOW_AXIOMS makes the check
# positive: a footprint may contain propext, Classical.choice and Quot.sound and
# nothing else (bar a listed native axiom), so a hand-declared `axiom` fails by
# name. TRUSTED_SHA256 pins the eight files where the Go-to-Lean correspondence is
# trusted (among them Go/Prelude.lean and Go/Semantics.lean), so a change to any is a
# recorded, deliberate act and not something that drifts. And the [declared]
# check counts the definitions marked `GOFIPS: declared` (a body written by hand
# from documented behaviour, not derived from Go source) against DECLARED_COUNT
# and fails if any theorem's statement names one: a theorem about a declared
# definition would look like evidence about the Go code and is not. The one
# exception is a (theorem, declared constant) pair listed in
# ALLOW_DECLARED_USE: a statement that deliberately exposes a declared body.
# It is empty today. Each listed pair must still occur (a stale pair fails),
# and adding one has to be a deliberate edit, as with ALLOW_NATIVE.
#
# TIME AND MEMORY (measured with SERIAL_BUILD=1, one build job at a time,
# 2838 library and 118 Tests theorems).
#   built tree  797 s (13 min 17 s), peak 1.5 GB.
#   cold tree   4155 s (69 min 15 s) from an empty .lake/build, peak 9.7 GB
#               (the heaviest single module; see build-heavy.sh).
# The watchdog's default for this script is 2700 s (45 min), which a cold run
# exceeds; run a cold tree with WD_SECS=7200. On a built tree the default is
# ample. After a change that rebuilds many modules, expect a time between the
# two figures, and run the script again on the built tree for the verdict.
#
# TWO LISTS, TWO CHECK FILES, ONE VERDICT.
#   THEOREMS       the library (`import GoFips140Lean`).
#   TEST_THEOREMS  the theorems declared under `Tests/` (a separate lean_lib,
#                  which the library check file cannot see).
# They are kept apart so the output says which is which; see the comment on
# TEST_THEOREMS for why the Tests half exists at all.
#
# A LIST IS NOT A GATE UNLESS IT IS COMPLETE. Each check file also enumerates
# the named theorems actually present in the elaborated environment and the
# script fails if the set differs from the list in either direction. Without
# that, a theorem nobody remembered to list is ungated and the script still
# prints PASS — which is how 32 library theorems and ten `Tests/` ones went
# unchecked for eleven changes.
#
# The enumeration sees the modules REACHABLE from `GoFips140Lean.lean`, because
# the library check file is `import GoFips140Lean`. A library module that
# nothing in that closure imports (but, say, a `Tests/` file does) would be
# built and elaborated yet invisible to the enumeration, so the library half
# ALSO compares `find GoFips140Lean -name '*.lean'` with the modules the
# environment actually loaded, and fails on any file on disk that is not in the
# closure. The fix for such a failure is to import the module from
# `GoFips140Lean.lean`.
#
# WHAT THE GATE DOES NOT COVER. `DSLean` is a third lean_lib and the gate never
# enumerates it. That is sound TODAY only because DSLean declares no named
# theorem at all — it is elaboration machinery, and `grep -rE '^\s*(theorem|
# lemma)\s' DSLean/` returns nothing. It is a latent hole, not a live one: the
# first theorem added to DSLean is ungated and the gate still prints PASS.
# Whoever adds it must extend this script with a third list and check file, the
# same shape as the Tests half. The same applies to any new [[lean_lib]] — the
# module check covers the GoFips140Lean/ subtree only, which is a real bound,
# though adding a library root is a visible, deliberate lakefile edit.
#
# Written for bash (3.2+, so macOS's /bin/bash works) rather than zsh, because
# CI runs it on ubuntu-latest, which does not ship zsh.
#
# Usage:  tools/check-axioms.sh
set -u
# Fixed collation. The gate lists are sorted with LC_ALL=C and compared with
# `comm`, which honours LC_COLLATE: in a UTF-8 locale `Go.Idioms.*` and
# `Go.foldl_*` swap order, `comm` complains the input is unsorted, and the
# failure message can then name the wrong theorem.
export LC_ALL=C
cd "$(dirname "$0")/.." || exit 1
export PATH="$HOME/.elan/bin:$PATH"

# Theorems permitted to depend on a native axiom (`bv_decide`, `native_decide`).
# Such a theorem rests on Lean's compiler as well as its kernel.
ALLOW_NATIVE=(
  # empty in Phase 0: every theorem is kernel-checked. Adding an entry here
  # means accepting a native axiom for that theorem and must be a deliberate,
  # deliberate change.
)

# The number of definitions whose docstring contains `GOFIPS: declared`. Today
# that is `Go.Phase2.XorBytes.xorBytesFn` (`subtle.XORBytes`; `XORBytes.result`
# is the reference it is checked against) and `Go.Phase2.Indicator.recordApprovedFn`
# (`fips140.RecordApproved`, a no-op on the functional state: it sets only the
# FIPS service indicator, which the runtime keeps per goroutine). The three
# `math/bits` built-ins in Go/Bits.lean (`bitsMul64`, `bitsAdd64`, `bitsSub64`)
# are no longer declared: Gate/Bits.lean proves the lowered Go source equal to
# them. Changing the number is a deliberate act.
DECLARED_COUNT=2

# The (theorem, declared constant) pairs whose STATEMENT may name a declared
# definition, as "Theorem.name Declared.name". Every other statement that
# names one fails the [declared] check, and a listed pair that no longer occurs
# (the theorem is gone, or no longer names the constant) fails as stale.
# Adding a pair means letting a theorem expose a hand-written body, and must be
# a deliberate change -- as with ALLOW_NATIVE.
# Empty: no statement names a declared definition. Theorems that rest on
# `fips140.RecordApproved` carry it as the hypothesis
# `Go.Gate.Indicator.IndicatorNoop` or discharge it through
# `Go.Gate.Sha512Hash.recordApproved_eq`: `lookup_recordApproved` identifies
# the linked entry with the empty function (kernel-checked),
# `indicatorNoop_of_lookup` runs the empty function, `recordApproved_eq` joins
# them. The GATE-DECLARED-VIA list over-approximates
# there; Tests/SHA512Indicator.lean pins which proofs use the declared body.
# Adding a pair remains a deliberate change.
ALLOW_DECLARED_USE=( )

# The ONLY axioms any theorem footprint may contain. This is an ALLOWLIST, and
# it is enforced positively in `scan_axioms`: every name in every
# `#print axioms` footprint must be one of these three (or a per-theorem native
# axiom whose theorem ALLOW_NATIVE names). Without it the gate is a denylist
# -- it refuses `sorryAx` and the native axioms and nothing else -- and a
# hand-declared `axiom sboxIsCorrect : ...` used in a theorem would pass.
#   propext, Quot.sound   what Lean's own `simp`/`rfl`/`decide` infrastructure
#                         uses; unavoidable in practice and standard.
#   Classical.choice      likewise (case-splitting on decidable-by-classical
#                         props, `omega`, the `Nat`/`BitVec` library).
# Anything else is a postulate the kernel cannot check. Adding a name here means
# accepting an unchecked assumption into every theorem's footprint, and must be
# a deliberate change -- as with ALLOW_NATIVE.
ALLOW_AXIOMS=(propext Classical.choice Quot.sound)

THEOREMS=(
  "Go.Fips140.Subtle.constantTimeByteEq_spec"
  "Go.Fips140.Subtle.constantTimeByteEq_self"
  "Go.Fips140.Subtle.constantTimeByteEq_ne"
  "Go.Fips140.Subtle.constantTimeEq_spec"
  "Go.Fips140.Subtle.constantTimeEq_self"
  "Go.Fips140.Subtle.constantTimeEq_ne"
  "Go.Fips140.Subtle.constantTimeSelect_one"
  "Go.Fips140.Subtle.constantTimeSelect_zero"
  "Go.Fips140.Subtle.KAT.byteEq_kat"
  "Go.Fips140.Subtle.KAT.eq_kat"
  "Go.Fips140.Subtle.KAT.select_kat"
  "Go.Fips140.Subtle.KAT.lessOrEq_kat"
  "Go.Fips140.Subtle.KAT.compare_kat"
  "Go.Fips140.Subtle.KAT.copy_kat"
  # Phase 1: the translation from the surface tree. `Go.lower` is on
  # the derivation path (each `<prefix>Ast` is `Go.lowered <prefix>Surface _`),
  # so these five pin its effect on every function proved today: each says the
  # parsed surface tree lowers to exactly the evaluated tree the grammar
  # produced before it was retargeted. In Fips140/SubtleLower.lean; `rfl`.
  "Go.Fips140.Subtle.Src.select_lower_eq"
  "Go.Fips140.Subtle.Src.byteEq_lower_eq"
  "Go.Fips140.Subtle.Src.eq_lower_eq"
  "Go.Fips140.Subtle.Src.copy_lower_eq"
  "Go.Fips140.Subtle.Src.lessOrEq_lower_eq"
  # the bridge theorems: the derived definitions agree with the
  # hand-written transliterations now in Go.Fips140.Subtle.Legacy. These are
  # the evidence that derivation reproduces the hand-checked, KAT-tested
  # embedding, so they belong in the gate alongside the specs and the KAT.
  #
  # The four scalar ones close by `rfl`. The two loop ones take an induction
  # and so carry `Classical.choice` as well, from `omega` and from the
  # `dite`/`ite` lemmas — standard, kernel-checked, and not a native axiom.
  "Go.Fips140.Subtle.Derived.byteEq_derived_eq"
  "Go.Fips140.Subtle.Derived.eq_derived_eq"
  "Go.Fips140.Subtle.Derived.select_derived_eq"
  "Go.Fips140.Subtle.Derived.lessOrEq_derived_eq"
  "Go.Fips140.Subtle.Derived.compare_derived_eq"
  "Go.Fips140.Subtle.Derived.compare_derived_eq_of_size"
  "Go.Fips140.Subtle.Derived.compare_derived_eq_of_ne"
  "Go.Fips140.Subtle.Derived.copy_derived_eq"
  "Go.Fips140.Subtle.Derived.copy_panics_of_ne"
  # The exact-AST assertions, in theorem form. These replace a
  # `toExternal` round-trip as the check that the derived ASTs are exactly the
  # expected ones; see Tests/Derived.lean.
  "Go.Fips140.Subtle.Derived.copyAst_eq"
  # the loop-to-fold theorem — spec SUCCESS CRITERION 3. The headline is
  # `forCount_eq_foldl`; `iterate_eq_foldl` is the induction it rests on and is
  # listed separately because it is the axiom-free core (the loop really is a
  # fold, with nothing assumed about the step), while the two `forCount` forms
  # pick up `Classical.choice` from the `ite`/`dite` lemmas on the way out.
  # `forCount_pure_eq_foldl` is the plain-`List.foldl` reading, for the
  # return-free bodies where it holds.
  "Go.iterate_eq_foldl"
  "Go.iterate_eq_foldl_range"
  "Go.forCount_iterate"
  "Go.forCount_eq_foldl"
  "Go.iterate_pure_eq_foldl"
  "Go.forCount_pure_eq_foldl"
  # `loopBound bv = some n` already IMPLIES `n < 2 ^ 63`, so
  # `forCount_eq_foldl` carrying no arithmetic hypothesis is redundancy rather
  # than luck. In the gate because it is the justification for an absent
  # hypothesis, which is exactly the kind of claim that should be checked.
  "Go.loopBound_lt"
  # the plain-`foldl` reading's hypothesis used to be
  # unsatisfiable for every real body. These are the two impossibility proofs
  # and the REAL instance that replaced the vacuous one, so a regression to the
  # `∀ s` form would show up here. They live in `Fips140/SubtleDerived.lean`
  # and not in `Tests/` because, when they were written, this gate could not see
  # `Tests/` (it now can; see TEST_THEOREMS).
  "Go.Fips140.Subtle.Derived.no_total_f_accBody"
  "Go.Fips140.Subtle.Derived.no_total_f_cpyBody"
  "Go.Fips140.Subtle.Derived.accT_accEnv"
  "Go.Fips140.Subtle.Derived.accT_pure"
  "Go.Fips140.Subtle.Derived.compare_pure_fold"
  # the re-pointing: the differential KAT, stated against the DERIVED
  # definitions rather than only against the transliterations in `Legacy`. This
  # is what makes the derived route the one the project's Go-agreement evidence
  # is attached to. The four scalar ones `decide` the evaluator over the parsed
  # Go AST directly; the two loop ones chain their bridge with the KAT, because
  # `decide` over the loop evaluator does not finish at acceptable cost.
  "Go.Fips140.Subtle.Derived.byteEq_derived_kat"
  "Go.Fips140.Subtle.Derived.eq_derived_kat"
  "Go.Fips140.Subtle.Derived.select_derived_kat"
  "Go.Fips140.Subtle.Derived.lessOrEq_derived_kat"
  "Go.Fips140.Subtle.Derived.cmpVec_bounded"
  "Go.Fips140.Subtle.Derived.cpyVec_ok"
  "Go.Fips140.Subtle.Derived.compare_derived_kat"
  "Go.Fips140.Subtle.Derived.copy_derived_kat"
  # ---------------------------------------------------------------------------
  # The remaining three specs, plus aliasing over the store model.
  #
  # EVERY ENTRY BELOW IS A LIBRARY THEOREM AND NOT A `Tests/` ONE. That was
  # forced when it was written: the library check file imports `GoFips140Lean`
  # alone and `Tests` is a separate lean_lib, so a theorem declared under
  # `Tests/` had its axiom footprint checked by nobody. Four theorems
  # were moved out of `Tests/` for exactly this reason; these were put
  # in the library to begin with, and `Tests/Aliasing.lean` only RUNS them.
  # TEST_THEOREMS later closed the hole itself (TEST_THEOREMS below), so the placement is
  # no longer forced; it stays because these are results, not test scaffolding.
  #
  # The two width-31/mask idiom lemmas. `sub_one_shiftRight_31` is the signed
  # sign-bit read `ConstantTimeLessOrEq` turns on; `mask_recombine` is the
  # 2^16-case `decide` that makes exact aliasing the identity. Both are
  # kernel-checked with no native axiom, which is the thing this gate exists to
  # confirm, and `mask_recombine` especially — it is the kind of goal
  # `bv_decide` would be reached for.
  "Go.Idioms.sub_one_shiftRight_31"
  "Go.Idioms.byte_not_sub_one"
  "Go.Idioms.mask_recombine"
  "Go.Idioms.and_all_ones"
  "Go.Idioms.and_zero_mask"
  # The specs this group owns: LessOrEq (over scalar `int`), Compare and Copy
  # (over `Array UInt8`; Copy with its `v = 0` and `v = 1` corollaries).
  # XORBytes has none, on purpose.
  "Go.Fips140.Subtle.constantTimeLessOrEq_spec"
  "Go.Fips140.Subtle.constantTimeCompare_spec"
  "Go.Fips140.Subtle.constantTimeCopy_spec"
  "Go.Fips140.Subtle.constantTimeCopy_one"
  "Go.Fips140.Subtle.constantTimeCopy_zero"
  # Their supporting lemmas, in the gate because each carries real content: the
  # fold induction and the zipWith/equality bridge are where the `Compare`
  # proof's work is, and a native axiom sneaking into either would otherwise be
  # invisible.
  "Go.Fips140.Subtle.foldl_or_eq_zero"
  "Go.Fips140.Subtle.zipxor_zero_iff"
  # The NECESSITY witnesses. These are the theorems that make the hypotheses on
  # the specs above load-bearing rather than decorative, and they are in the
  # gate because a later edit that dropped a hypothesis would have to contradict
  # one of them:
  #   * `constantTimeLessOrEq_outside_domain` — le(MinInt32, 0) = 0 while
  #     MinInt32 ≤ 0, so the domain hypothesis cannot be dropped;
  #   * `constantTimeCopy_undefined_v` — at v = 7 the result is neither x nor y,
  #     so the unconstrained Copy statement is FALSE and the
  #     `v = 0 ∨ v = 1` hypothesis is forced.
  "Go.Fips140.Subtle.constantTimeLessOrEq_corners"
  "Go.Fips140.Subtle.constantTimeLessOrEq_outside_domain"
  "Go.Fips140.Subtle.constantTimeCompare_empty"
  "Go.Fips140.Subtle.constantTimeCompare_ne_size"
  "Go.Fips140.Subtle.constantTimeCopy_undefined_v"
  "Go.Fips140.Subtle.constantTimeCopy_empty"
  # aliasing at the `Array` level — the most that model can say, and the
  # foil for the store-model versions below.
  "Go.Fips140.Subtle.constantTimeCopy_alias_self"
  "Go.Fips140.Subtle.constantTimeCopy_alias_distinguishable"
  # aliasing OVER THE STORE MODEL — this group's real content, and the
  # reason `SliceRef` + `Store` exists. `copy_alias_self` is the general
  # theorem (exact overlap is the identity, for EVERY v, with no
  # `v = 0 ∨ v = 1`); the rest are the step and induction it rests on, and the
  # three computed cases.
  "Go.Fips140.Subtle.Derived.ym_eq_not_xm"
  "Go.Fips140.Subtle.Derived.aliasRhs_eq"
  "Go.Fips140.Subtle.Derived.aliasStep_eq"
  "Go.Fips140.Subtle.Derived.iterate_alias"
  "Go.Fips140.Subtle.Derived.copyAliasSelf_eq_evalStmts"
  "Go.Fips140.Subtle.Derived.alias_guard"
  "Go.Fips140.Subtle.Derived.alias_xmask"
  "Go.Fips140.Subtle.Derived.alias_ymask"
  "Go.Fips140.Subtle.Derived.alias_loop"
  "Go.Fips140.Subtle.Derived.copy_alias_self"
  "Go.Fips140.Subtle.Derived.copy_alias_self_undefined_v"
  "Go.Fips140.Subtle.Derived.copy_alias_distinguishable"
  # `copy_alias_backward_cascades` IS THE COUNTER-EXAMPLE: the store model
  # gives #[1,1,1,1] where the Array model gives #[1,1,2,3], so the two
  # genuinely disagree on aliased input and `Legacy.constantTimeCopy`'s
  # FAITHFULNESS CAVEAT is discharged as a MEASURED disagreement rather than
  # carried as an assumption. The forward case is pinned alongside precisely
  # because the models agree there BY LUCK, which is why it is not evidence.
  "Go.Fips140.Subtle.Derived.copy_alias_shift_forward"
  "Go.Fips140.Subtle.Derived.copy_alias_backward_cascades"
  # Compare on one heap slice passed twice answers as on two equal arrays,
  # computed (`compare_alias_heap`).
  "Go.Fips140.Subtle.Derived.compare_alias_heap"
  # `XORBytes`: the aliasing PRECONDITION and the length rule. There is no
  # derived definition and no panic theorem, because the body is outside the
  # fragment four times over (measured; see the assessment in
  # SubtleDerived.lean). `xorBytes_alias_pre` is named `_pre` and not `_panics`
  # for that reason, and `Go.Phase2.XorBytes.xorBytesFn` is DECLARED, marked
  # `-- GOFIPS`, with no theorem about it (`XORBytes.result` is the reference it
  # is checked against). `xorBytes_pre_stronger_than_body` pins the one known
  # fidelity gap: `Pre` is stronger than the body's truncated-header guard.
  "Go.Fips140.Subtle.Derived.xorBytes_alias_pre"
  "Go.Fips140.Subtle.Derived.xorBytes_pre_stronger_than_body"
  "Go.Fips140.Subtle.Derived.xorBytes_empty"
  "Go.Fips140.Subtle.Derived.xorBytes_short_dst"
  # ---------------------------------------------------------------------------
  # The library theorems this list was MISSING.
  #
  # Found by ENUMERATING the library's theorem set from the elaborated
  # environment rather than by reading this list: 117 named theorems exist
  # under GoFips140Lean/ and only 85 were listed, so 32 were ungated while the
  # gate printed PASS. They are supporting lemmas, but "supporting" is not a
  # reason for their axiom footprint to go unchecked — `iterate_cpy`,
  # `loop_eq` and `cpy_loop` are induction proofs of exactly the kind that pick
  # up `Classical.choice`, and a native axiom in any of them would be invisible.
  #
  # The enumeration is now PART OF THE GATE (see "completeness" below), so the
  # next unlisted theorem fails the gate instead of passing it (for every module
  # reachable from the root; the module check covers the rest). Grouped by the
  # file that declares them.
  #
  # Go/Loop.lean: the absorbing accumulators of the fold — a panic, a
  # `return` and a `break` each absorb the rest of the fold, which is what
  # makes `stepFold`'s short-circuit match `iterate`'s early exit.
  "Go.foldl_stepFold_error"
  "Go.foldl_stepFold_returned"
  "Go.foldl_stepFold_broke"
  # Go/Idioms.lean: the UInt64 borrow idiom (`(u - 1) >> 63` decides `u = 0`
  # for a 32-bit-range `u`, the shape `ConstantTimeEq` uses; the `UInt64`
  # counterpart of `sub_one_shiftRight_31`), and the injectivity of
  # `Int32.toUInt32` that `Subtle.lean`'s Eq spec rewrites with.
  "Go.Idioms.sub_one_shiftRight_63"
  "Go.Idioms.int32_toUInt32_inj"
  # Fips140/SubtleDerived.lean: the `Compare` bridge's building blocks —
  # the length guard, the loop step and its iteration, and the evaluator
  # equalities the two bridge theorems are assembled from.
  "Go.Fips140.Subtle.Derived.count_i"
  "Go.Fips140.Subtle.Derived.guard_eq"
  "Go.Fips140.Subtle.Derived.guard_ne"
  "Go.Fips140.Subtle.Derived.stmts_fallthrough"
  "Go.Fips140.Subtle.Derived.stmts_panic"
  "Go.Fips140.Subtle.Derived.list_cons"
  "Go.Fips140.Subtle.Derived.accStep_eq"
  "Go.Fips140.Subtle.Derived.iterate_acc"
  "Go.Fips140.Subtle.Derived.foldFrom_succ"
  "Go.Fips140.Subtle.Derived.foldFrom_eq_window"
  # `ConstantTimeCompare` translated from source by `lowerProgFn`, linked as
  # the package `subtle` with `ConstantTimeByteEq`: the translations pinned
  # (`kernel_rfl`), the run reduced to the body, and the body walked over
  # heap slices, the loop by induction.
  "Go.Fips140.Subtle.Derived.compareFn_eq"
  "Go.Fips140.Subtle.Derived.byteEqFn_eq"
  "Go.Fips140.Subtle.Derived.subtleProg_eq"
  "Go.Fips140.Subtle.Derived.subtleProg_eq'"
  "Go.Fips140.Subtle.Derived.lookup_cmp"
  "Go.Fips140.Subtle.Derived.compareDerived_runCompare"
  "Go.Fips140.Subtle.Derived.runCompare_of_body"
  "Go.Fips140.Subtle.Derived.runCompare_eq"
  "Go.Fips140.Subtle.Derived.compare_derived_spec"
  "Go.Fips140.Subtle.Derived.compare_alias_heap_eq"
  "Go.Fips140.Subtle.Derived.compare_same"
  "Go.Fips140.Subtle.Derived.list_cons_c"
  "Go.Fips140.Subtle.Derived.stmts_fallthrough_c"
  "Go.Fips140.Subtle.Derived.nth?_map_u8"
  "Go.Fips140.Subtle.Derived.len_hsl"
  "Go.Fips140.Subtle.Derived.hguard_eq"
  "Go.Fips140.Subtle.Derived.hguard_ne"
  "Go.Fips140.Subtle.Derived.hvardecl"
  "Go.Fips140.Subtle.Derived.readCell"
  "Go.Fips140.Subtle.Derived.hidx_x"
  "Go.Fips140.Subtle.Derived.hidx_y"
  "Go.Fips140.Subtle.Derived.hStep_eq"
  "Go.Fips140.Subtle.Derived.hIterate"
  "Go.Fips140.Subtle.Derived.hloop"
  "Go.Fips140.Subtle.Derived.hcall"
  "Go.Fips140.Subtle.Derived.hret"
  # ... and the `Copy` bridge's: the mask polarity, the per-iteration right-hand
  # side and step, the loop and its iteration, and the partial-copy window.
  "Go.Fips140.Subtle.Derived.mask_polarity"
  "Go.Fips140.Subtle.Derived.cpy_guard"
  "Go.Fips140.Subtle.Derived.cpy_xmask"
  "Go.Fips140.Subtle.Derived.cpy_ymask"
  "Go.Fips140.Subtle.Derived.cpyRhs_eq"
  "Go.Fips140.Subtle.Derived.cpyStep_eq"
  "Go.Fips140.Subtle.Derived.foldl_cpy"
  "Go.Fips140.Subtle.Derived.cpy_loop"
  "Go.Fips140.Subtle.Derived.partialCopy_size"
  "Go.Fips140.Subtle.Derived.partialCopy_get?"
  "Go.Fips140.Subtle.Derived.partialCopy_succ"
  "Go.Fips140.Subtle.Derived.legacyCopy_get?"
  "Go.Fips140.Subtle.Derived.copyDerived_eq_evalStmts"
  # Phase 1: the 64-bit word operations and their `toNat`
  # specifications (Arith/Word.lean).
  "Go.Arith.mul64_spec"
  "Go.Arith.add64_spec"
  "Go.Arith.add64_carry_le"
  "Go.Arith.sub64_spec"
  "Go.Arith.sub64_borrow_le"
  "Go.Arith.sub64_zero_borrow"
  "Go.Arith.mul64_hi_le"
  "Go.Arith.mul64_one"
  "Go.Arith.mul64_zero"
  "Go.Arith.add64_zero_left_noCarry"
  "Go.Arith.add64_zero_right_of_lt"
  "Go.Arith.uint64_eq_zero_of_toNat_eq_zero"
  "Go.Arith.uint64_eq_one_of_toNat_eq_one"
  "Go.Arith.cmov_zero"
  "Go.Arith.cmov_one"
  # `add64` and `sub64` are Go's bit formulas; these read their carry and
  # borrow, for a carry-in of at most 1, as the bit carried out of the sum.
  "Go.Arith.shiftRight_63_toNat"
  "Go.Arith.and_div_two_pow_mod_two"
  "Go.Arith.or_div_two_pow_mod_two"
  "Go.Arith.xor_div_two_pow_mod_two"
  "Go.Arith.add64_carry_toNat"
  "Go.Arith.sub64_borrow_eq"
  # Phase 1: limb vectors and carry chains (Arith/Limbs.lean).
  "Go.Arith.vhead_vcons"
  "Go.Arith.vtail_vcons"
  "Go.Arith.vcons_vhead_vtail"
  "Go.Arith.val_zero"
  "Go.Arith.val_succ"
  "Go.Arith.val_vcons"
  "Go.Arith.val_lt"
  "Go.Arith.addChain_carry_le"
  "Go.Arith.addChain_spec"
  "Go.Arith.subChain_borrow_le"
  "Go.Arith.subChain_spec"
  "Go.Arith.selectV_zero"
  "Go.Arith.selectV_one"
  "Go.Arith.maskV_zero"
  "Go.Arith.maskV_ones"
  "Go.Arith.vhead_vsnoc"
  "Go.Arith.vtail_vsnoc"
  "Go.Arith.val_vsnoc"
  "Go.Arith.val_zeroV"
  "Go.Arith.vhead_addChain"
  # Phase 1: generic modular add, sub and select
  # (Arith/ModArith.lean).
  "Go.Arith.modSelect_correct"
  "Go.Arith.modAdd_correct"
  "Go.Arith.modSub_correct"
  # Phase 1: word-by-word Montgomery multiplication and its row
  # contract (Arith/Montgomery.lean).
  "Go.Arith.mul_pow64_left"
  "Go.Arith.mul_pow64_right"
  "Go.Arith.mulAcc_spec"
  "Go.Arith.mulRow_spec"
  "Go.Arith.vhead_mulRow"
  "Go.Arith.rowAdd_spec"
  "Go.Arith.montRowM_toNat"
  "Go.Arith.mont_low_zero"
  "Go.Arith.montRow_val"
  "Go.Arith.montRow_contract"
  "Go.Arith.montLoop_spec"
  "Go.Arith.montMul_correct"
  "Go.Arith.montSquare_correct"
  # Phase 1: the four curve instances (Arith/Curves.lean).
  "Go.Arith.Curves.p224.p_eq"
  "Go.Arith.Curves.p224.odd"
  "Go.Arith.Curves.p224.pos"
  "Go.Arith.Curves.p224.lt_R"
  "Go.Arith.Curves.p224.limbs_pos"
  "Go.Arith.Curves.p224.m'_inv"
  "Go.Arith.Curves.p224.mul_correct"
  "Go.Arith.Curves.p224.square_correct"
  "Go.Arith.Curves.p224.add_correct"
  "Go.Arith.Curves.p224.sub_correct"
  "Go.Arith.Curves.p224.select_correct"
  "Go.Arith.Curves.p256.p_eq"
  "Go.Arith.Curves.p256.odd"
  "Go.Arith.Curves.p256.pos"
  "Go.Arith.Curves.p256.lt_R"
  "Go.Arith.Curves.p256.limbs_pos"
  "Go.Arith.Curves.p256.m'_inv"
  "Go.Arith.Curves.p256.mul_correct"
  "Go.Arith.Curves.p256.square_correct"
  "Go.Arith.Curves.p256.add_correct"
  "Go.Arith.Curves.p256.sub_correct"
  "Go.Arith.Curves.p256.select_correct"
  "Go.Arith.Curves.p384.p_eq"
  "Go.Arith.Curves.p384.odd"
  "Go.Arith.Curves.p384.pos"
  "Go.Arith.Curves.p384.lt_R"
  "Go.Arith.Curves.p384.limbs_pos"
  "Go.Arith.Curves.p384.m'_inv"
  "Go.Arith.Curves.p384.mul_correct"
  "Go.Arith.Curves.p384.square_correct"
  "Go.Arith.Curves.p384.add_correct"
  "Go.Arith.Curves.p384.sub_correct"
  "Go.Arith.Curves.p384.select_correct"
  "Go.Arith.Curves.p521.p_eq"
  "Go.Arith.Curves.p521.odd"
  "Go.Arith.Curves.p521.pos"
  "Go.Arith.Curves.p521.lt_R"
  "Go.Arith.Curves.p521.limbs_pos"
  "Go.Arith.Curves.p521.m'_inv"
  "Go.Arith.Curves.p521.mul_correct"
  "Go.Arith.Curves.p521.square_correct"
  "Go.Arith.Curves.p521.add_correct"
  "Go.Arith.Curves.p521.sub_correct"
  "Go.Arith.Curves.p521.select_correct"
  # Phase 1 gate: fiat's P-256 rows and final subtraction equal the generic
  # Montgomery rows and tail (Gate/P256Rows.lean).
  "Go.Gate.P256Rows.vec4_eta"
  "Go.Gate.P256Rows.vhead_lit1"
  "Go.Gate.P256Rows.vhead_lit2"
  "Go.Gate.P256Rows.vhead_lit3"
  "Go.Gate.P256Rows.vhead_lit4"
  "Go.Gate.P256Rows.vhead_lit5"
  "Go.Gate.P256Rows.vtail_lit1"
  "Go.Gate.P256Rows.vtail_lit2"
  "Go.Gate.P256Rows.vtail_lit3"
  "Go.Gate.P256Rows.vtail_lit4"
  "Go.Gate.P256Rows.vtail_lit5"
  "Go.Gate.P256Rows.vcons_lit0"
  "Go.Gate.P256Rows.vcons_lit1"
  "Go.Gate.P256Rows.vcons_lit2"
  "Go.Gate.P256Rows.vcons_lit3"
  "Go.Gate.P256Rows.vcons_lit4"
  "Go.Gate.P256Rows.getElem_lit4_0"
  "Go.Gate.P256Rows.getElem_lit4_1"
  "Go.Gate.P256Rows.getElem_lit4_2"
  "Go.Gate.P256Rows.getElem_lit4_3"
  "Go.Gate.P256Rows.zeroV_four"
  "Go.Gate.P256Rows.mul64_one_snd"
  "Go.Gate.P256Rows.mulRow_p256"
  "Go.Gate.P256Rows.row0_eq"
  "Go.Gate.P256Rows.tail_eq"
  "Go.Gate.P256Rows.row_eq"
  "Go.Gate.P256Rows.allOnes_and"
  "Go.Gate.P256Rows.p256CmovznzU64Ref_eq_cmov"
  "Go.Gate.P256Rows.p256MulTail_congr"
  "Go.Gate.P256Rows.p256MulRefWith_congr"
  "Go.Gate.P256Rows.p256MulRefWith_cmov"
  "Go.Gate.P256Rows.mul_eq"
  "Go.Gate.P256Rows.m'_eq_one"
  "Go.Gate.P256Rows.square_eq_mul"
  "Go.Gate.P256Rows.square_eq"
  "Go.Gate.P256Rows.zero_and_u64"
  "Go.Gate.P256Rows.add_eq"
  "Go.Gate.P256Rows.and_comm_p1"
  "Go.Gate.P256Rows.and_comm_p3"
  "Go.Gate.P256Rows.sub_core"
  "Go.Gate.P256Rows.sub_eq"
  "Go.Gate.P256Rows.selectznz_eq"
  "Go.Gate.P256Rows.addTail_congr"
  "Go.Gate.P256Rows.p256AddRefWith_eq_tail"
  "Go.Gate.P256Rows.p256AddRefWith_congr"
  "Go.Gate.P256Rows.add_refWith_cmov"
  "Go.Gate.P256Rows.subTail_congr"
  "Go.Gate.P256Rows.p256SubRefWith_eq_tail"
  "Go.Gate.P256Rows.p256SubRefWith_congr"
  "Go.Gate.P256Rows.sub_refWith_cmov"
  "Go.Gate.P256Rows.square_refWith_cmov"
  "Go.Gate.P256Rows.selectznz_refWith_cmov"
  # The P-256 Element methods through the evaluator equal the generated
  # references (Gate/P256Eval.lean): each `_lit` form by `kernel_rfl` over
  # limb literals, and the vector form from it by `vec4_eta`.
  "Go.Gate.P256Eval.eval_mul_lit"
  "Go.Gate.P256Eval.eval_mul"
  "Go.Gate.P256Eval.eval_mul_alias_lit"
  "Go.Gate.P256Eval.eval_mul_alias"
  "Go.Gate.P256Eval.eval_square_lit"
  "Go.Gate.P256Eval.eval_square"
  "Go.Gate.P256Eval.eval_square_alias_lit"
  "Go.Gate.P256Eval.eval_square_alias"
  "Go.Gate.P256Eval.eval_add_lit"
  "Go.Gate.P256Eval.eval_add"
  "Go.Gate.P256Eval.eval_add_alias_lit"
  "Go.Gate.P256Eval.eval_add_alias"
  "Go.Gate.P256Eval.eval_sub_lit"
  "Go.Gate.P256Eval.eval_sub"
  "Go.Gate.P256Eval.eval_sub_alias_lit"
  "Go.Gate.P256Eval.eval_sub_alias"
  "Go.Gate.P256Eval.eval_select_lit"
  "Go.Gate.P256Eval.eval_select"
  "Go.Gate.P256Eval.eval_select_alias_lit"
  "Go.Gate.P256Eval.eval_select_alias"
  # The P-256 gate (Gate/P256.lean): each Element method run by the
  # evaluator is the generic arithmetic (`_run`), and with operands below p
  # it has the stated value (`_correct`).
  "Go.Gate.P256.mul_run"
  "Go.Gate.P256.mul_run_alias"
  "Go.Gate.P256.square_run"
  "Go.Gate.P256.square_run_alias"
  "Go.Gate.P256.add_run"
  "Go.Gate.P256.add_run_alias"
  "Go.Gate.P256.sub_run"
  "Go.Gate.P256.sub_run_alias"
  "Go.Gate.P256.select_run"
  "Go.Gate.P256.select_run_alias"
  "Go.Gate.P256.mul_correct"
  "Go.Gate.P256.mul_correct_alias"
  "Go.Gate.P256.square_correct"
  "Go.Gate.P256.square_correct_alias"
  "Go.Gate.P256.add_correct"
  "Go.Gate.P256.add_correct_alias"
  "Go.Gate.P256.sub_correct"
  "Go.Gate.P256.sub_correct_alias"
  "Go.Gate.P256.select_correct"
  "Go.Gate.P256.select_correct_alias"
  # math/bits from source (Gate/Bits.lean): Add64, Sub64 and Mul64, lowered
  # from the pinned bits.go and run by the evaluator, give the built-ins'
  # results for every input. The first statements name Go.Arith.add64, sub64
  # and mul64; the bits*_source forms name the built-ins in Go/Bits.lean.
  "Go.Gate.Bits.add64_resultNames"
  "Go.Gate.Bits.sub64_resultNames"
  "Go.Gate.Bits.mul64_resultNames"
  "Go.Gate.Bits.add64_source"
  "Go.Gate.Bits.sub64_source"
  "Go.Gate.Bits.mul64_run"
  "Go.Gate.Bits.toNat_and_mask32"
  "Go.Gate.Bits.toNat_shiftRight_32"
  "Go.Gate.Bits.toNat_mul_of_lt"
  "Go.Gate.Bits.toNat_add_of_lt"
  "Go.Gate.Bits.mul_split_32"
  "Go.Gate.Bits.mul_halves_le"
  "Go.Gate.Bits.mul64Hi_toNat"
  "Go.Gate.Bits.mul_eq_mul64_lo"
  "Go.Gate.Bits.mul64Hi_eq_mul64_hi"
  "Go.Gate.Bits.mul64_source"
  "Go.Gate.Bits.bitsAdd64_source"
  "Go.Gate.Bits.bitsSub64_source"
  "Go.Gate.Bits.bitsMul64_source"
  # The calls SHA-512 makes outside its package (Gate/Sha512Deps.lean):
  # bits.RotateLeft64 and byteorder.BEPutUint64, lowered from the pinned
  # sources and run by the evaluator as link functions (no built-in).
  # RotateLeft64 gives Go's formula (`rotateLeft64Go`) for every word and
  # count. BEPutUint64 writes the eight big-endian bytes of every word into
  # an eight-byte array of any contents (slice a[0:8]), and into a[1..9) of
  # a ten-byte array of any contents (slice a[1:10]) leaving a[0] and a[9]
  # unchanged; the lengths and offsets are fixed, the bytes arbitrary. A
  # caller calling RotateLeft64 as a value with negative constant counts,
  # and BEPutUint64 and the declared RecordApproved, lowers to the pinned
  # trees.
  "Go.Gate.Sha512Deps.rotateLeft64_source"
  "Go.Gate.Sha512Deps.bePutUint64_source"
  "Go.Gate.Sha512Deps.bePutUint64_window"
  "Go.Gate.Sha512Deps.sigma1_lower_eq"
  "Go.Gate.Sha512Deps.put_lower_eq"
  # The lowering forms the SHA-512 hashing path needs (Gate/Sha512Lower.lean),
  # each in a miniature package translated from Go text: an element read of
  # a package table, the same read after a call (accepted by the order
  # check), a counted loop from 2 whose body reads its counter, and a `:=`
  # array that is sliced, moved to the heap.
  "Go.Gate.Sha512Lower.get_lower_eq"
  "Go.Gate.Sha512Lower.mix_lower_eq"
  "Go.Gate.Sha512Lower.sumFrom_lower_eq"
  "Go.Gate.Sha512Lower.use_lower_eq"
  # The SHA-512 word functions (Gate/Sha512Words.lean): the evaluator's
  # bits.RotateLeft64(x, -n) is FIPS 180-4's ROTR n x for every word at each
  # of the ten counts the block uses (one lemma for every count whose closed
  # facts hold), and the block's Σ0, Σ1, σ0, σ1, Ch and Maj expressions are
  # the reference's (Spec/SHA512.lean).
  "Go.Gate.Sha512Words.rotR_of_countOk"
  "Go.Gate.Sha512Words.rotR_eq_ROTR_1"
  "Go.Gate.Sha512Words.rotR_eq_ROTR_8"
  "Go.Gate.Sha512Words.rotR_eq_ROTR_14"
  "Go.Gate.Sha512Words.rotR_eq_ROTR_18"
  "Go.Gate.Sha512Words.rotR_eq_ROTR_19"
  "Go.Gate.Sha512Words.rotR_eq_ROTR_28"
  "Go.Gate.Sha512Words.rotR_eq_ROTR_34"
  "Go.Gate.Sha512Words.rotR_eq_ROTR_39"
  "Go.Gate.Sha512Words.rotR_eq_ROTR_41"
  "Go.Gate.Sha512Words.rotR_eq_ROTR_61"
  "Go.Gate.Sha512Words.bigSigma1_go"
  "Go.Gate.Sha512Words.bigSigma0_go"
  "Go.Gate.Sha512Words.sigma1_go"
  "Go.Gate.Sha512Words.sigma0_go"
  "Go.Gate.Sha512Words.ch_go"
  "Go.Gate.Sha512Words.maj_go"
  # Loops with calls and loop fuel (Compose/LoopFold.lean): a counted loop
  # under any `calls` and loop fuel is `iterate` of its step and, for a pure
  # step, a fold; a condition loop is `iterCond` and, given a measure that the
  # step lowers by one, the step applied `μ st` times when `μ st ≤ fuel` and
  # `.outOfFuel` when `fuel < μ st`; the countdown loop is an instance of both.
  "Go.Compose.loopStepC_default"
  "Go.Compose.forCount_iterate_calls"
  "Go.Compose.forCount_pure_eq_foldl_calls"
  "Go.Compose.forCond_iterCond"
  "Go.Compose.repeat_succ_inner"
  "Go.Compose.iterCond_zero"
  "Go.Compose.iterCond_succ"
  "Go.Compose.iterCond_false"
  "Go.Compose.iterCond_pure_eq"
  "Go.Compose.iterCond_pure_outOfFuel"
  "Go.Compose.forCond_pure_eq"
  "Go.Compose.cd_cond"
  "Go.Compose.cd_step"
  "Go.Compose.countdown_fold"
  "Go.Compose.countdown_outOfFuel"
  # A condition loop that ends by `break` (Compose/LoopBreak.lean): with the
  # condition always true, `μ st + 1` units of fuel run the loop to the
  # breaking step after `μ st` pure steps, and `μ st` units or fewer run out;
  # the list holding the loop carries on after it; a counted loop with an
  # invariant indexed by the iteration number; the condition loops (ending by
  # their condition or by `break`) and the counted loop through an invariant
  # indexed by the iteration number, each step known to exist; the instances
  # on a test loop (namespace BreakTest).
  "Go.Compose.iterCond_break_eq"
  "Go.Compose.iterCond_break_outOfFuel"
  "Go.Compose.forCond_break_eq"
  "Go.Compose.evalStmtList_loop_broke"
  "Go.Compose.iterate_pure_eq_foldl_idx"
  "Go.Compose.forCount_pure_eq_foldl_calls_idx"
  "Go.Compose.iterCond_pure_idx"
  "Go.Compose.iterCond_break_idx"
  "Go.Compose.forCond_pure_idx"
  "Go.Compose.forCond_break_idx"
  "Go.Compose.iterate_exists_idx"
  "Go.Compose.forCount_exists_idx"
  "Go.Compose.BreakTest.br_cond"
  "Go.Compose.BreakTest.br_step"
  "Go.Compose.BreakTest.br_brk"
  "Go.Compose.BreakTest.brLoop_eq"
  "Go.Compose.BreakTest.brLoop_outOfFuel"
  "Go.Compose.BreakTest.brLoop_list"
  "Go.Compose.BreakTest.brLoop_idx"
  "Go.Compose.BreakTest.countdown_idx"
  # Statements over a symbolic state (Compose/Slices.lean): heap slices, struct
  # fields through a heap pointer, writeRange as a splice, copy, append onto an
  # empty slice, stores, storeN of a whole field array, branches, calls, returns
  # and statement lists, each with the loop fuel a parameter; invoke of a body
  # that leaves the frames as it found them.
  "Go.Compose.toInt_ofNat_of_lt"
  "Go.Compose.litLike_of_eval"
  "Go.Compose.natOperand_i64"
  "Go.Compose.natOperand_u64"
  "Go.Compose.nth?_eq_getElem?"
  "Go.Compose.drop_eq_nth?_cons"
  "Go.Compose.setNth?_take_succ"
  "Go.Compose.setNth?_drop_succ"
  "Go.Compose.sameKindList_length"
  "Go.Compose.modP_congr_at"
  "Go.Compose.readRange_eq"
  "Go.Compose.readRange_inv"
  "Go.Compose.writeRange_splice"
  "Go.Compose.evalExpr_len_hslice"
  "Go.Compose.evalExpr_index_hslice_nat"
  "Go.Compose.evalExpr_index_hslice"
  "Go.Compose.evalExpr_slice_hslice"
  "Go.Compose.evalExpr_slice_field"
  "Go.Compose.evalExpr_slice_deref"
  "Go.Compose.evalExpr_load_field"
  "Go.Compose.evalExpr_load_field_idx"
  "Go.Compose.evalExpr_load_deref"
  "Go.Compose.evalRhs_of_evalExpr"
  "Go.Compose.evalRhsArgs_of_evalArgs"
  "Go.Compose.writeLoc_field"
  "Go.Compose.writeLoc_cell"
  "Go.Compose.writeLoc_cell_idx"
  "Go.Compose.varDecl_val_eq"
  "Go.Compose.define_val_eq"
  "Go.Compose.define_newObj_eq"
  "Go.Compose.assign_eq"
  "Go.Compose.compound_eq"
  "Go.Compose.varDeclHeap_eq"
  "Go.Compose.store_eq"
  "Go.Compose.store_field_eq"
  "Go.Compose.store_deref_eq"
  "Go.Compose.store_deref_idx_eq"
  "Go.Compose.resolvePlaces_field_idx"
  "Go.Compose.writeLocs_range"
  "Go.Compose.storeN_fields_eq"
  "Go.Compose.writeResult_fresh"
  "Go.Compose.writeResult_loc"
  "Go.Compose.copyTo_eq"
  "Go.Compose.appendSpread_empty_eq"
  "Go.Compose.ifElse_true"
  "Go.Compose.ifElse_false"
  "Go.Compose.ifPanic_false"
  "Go.Compose.ifPanic_true"
  "Go.Compose.call_eq"
  "Go.Compose.callTo_fresh_eq"
  "Go.Compose.ret_eq"
  "Go.Compose.evalStmtList_cons"
  "Go.Compose.evalStmtList_append_fuel"
  "Go.Compose.unsnoc?_append_singleton"
  "Go.Compose.invoke_eq"
  "Go.Compose.callWith_succ"
  "Go.Compose.resolvePlace_sliceIdx"
  "Go.Compose.writeLoc_heap_path"
  "Go.Compose.store_sliceIdx_eq"
  "Go.Compose.writeRange_cons"
  "Go.Compose.scopeOut_self"
  "Go.Compose.scopeOut_append"
  "Go.Compose.scopeOut_cons"
  "Go.Compose.envSet_length"
  "Go.Compose.evalStmts_of_returned"
  "Go.Compose.evalStmts_of_fallthrough"
  "Go.Compose.copyTo_none_eq"
  "Go.Compose.copyTo_some_eq"
  # Statement lemmas over a state in normal form (Compose/StateForm.lean): the
  # state as `mkSt env store frames heap globals`, and each statement lemma
  # restated to start from and return a `mkSt`, so that a chain of them keeps
  # the goal flat; a package variable bound by `define`; a binary operation on
  # two non-constant operands or a constant right operand; an element of a
  # package table through a heap pointer; `nth?` of a mapped list; an `int`
  # sum as a count.
  "Go.Compose.mkSt_eta"
  "Go.Compose.define_global_eq"
  "Go.Compose.define_global_S"
  "Go.Compose.define_val_S"
  "Go.Compose.assign_S"
  "Go.Compose.compound_S"
  "Go.Compose.varDecl_S"
  "Go.Compose.store_S"
  "Go.Compose.storeN_S"
  "Go.Compose.call_S"
  "Go.Compose.callTo_fresh_S"
  "Go.Compose.ifElse_true_S"
  "Go.Compose.ifElse_false_S"
  "Go.Compose.ret_S"
  "Go.Compose.define_newObj_S"
  "Go.Compose.invoke_S"
  "Go.Compose.evalExpr_bin_plain"
  "Go.Compose.evalExpr_bin_litr"
  "Go.Compose.evalExpr_load_deref_idx"
  "Go.Compose.nth?_map_getD"
  "Go.Compose.countOf_i64_add"
  # Struct fields read through a heap pointer at any path (the struct found by
  # `readPath` of the heap at `.idx cd :: q`), heap ranges across a change of
  # state, and the `int` facts for operands below 64 (a table checked in four
  # kernel checks of sixteen rows).
  "Go.Compose.readLoc_heap_eq"
  "Go.Compose.readPath_cell_append"
  "Go.Compose.readLoc_at"
  "Go.Compose.evalExpr_load_field_at"
  "Go.Compose.evalExpr_load_field_idx_at"
  "Go.Compose.evalExpr_slice_field_at"
  "Go.Compose.evalExpr_addr_fld2_at"
  "Go.Compose.readRange_of_heap_eq"
  "Go.Compose.readRange_cell"
  "Go.Compose.readRange_sub"
  "Go.Compose.i64_small_r0"
  "Go.Compose.i64_small_r16"
  "Go.Compose.i64_small_r32"
  "Go.Compose.i64_small_r48"
  "Go.Compose.i64SmallB_of"
  "Go.Compose.i64_small"
  "Go.Compose.i64_small_count"
  "Go.Compose.i64_small_bound"
  # byteorder.BEPutUint64 at any offset and length (Gate/Sha512Put.lean): the
  # translation pinned as a literal and found under its qualified name in the
  # hashing path's program; on any heap slice of eight bytes or more of a byte
  # array, from any state, the call returns nothing and changes only that
  # array, where the eight big-endian bytes of the word replace bytes
  # off..off+7; on a shorter slice the bounds check stops it. The new heap
  # exists whenever the array can be read, and the splice keeps its length.
  "Go.Gate.Sha512Put.bePutUint64Fn_eq"
  "Go.Gate.Sha512Put.put_lookup_raw"
  "Go.Gate.Sha512Put.put_lookup"
  "Go.Gate.Sha512Put.put_distinct"
  "Go.Gate.Sha512Put.bind_eq_some_inv"
  "Go.Gate.Sha512Put.writeLoc_heap_env"
  "Go.Gate.Sha512Put.sameKindList_u8"
  "Go.Gate.Sha512Put.evalExpr_byte_shr"
  "Go.Gate.Sha512Put.evalExpr_byte_v"
  "Go.Gate.Sha512Put.put_store"
  "Go.Gate.Sha512Put.putStores_run"
  "Go.Gate.Sha512Put.invoke_error"
  "Go.Gate.Sha512Put.nth_seven"
  "Go.Gate.Sha512Put.bePutUint64_any"
  "Go.Gate.Sha512Put.bePutUint64_short"
  "Go.Gate.Sha512Put.modP_heap_of_read"
  "Go.Gate.Sha512Put.beBytes_length"
  "Go.Gate.Sha512Put.splice_length"
  "Go.Gate.Sha512Put.bePutUint64_any'"
  # The hashing path's lowered bodies pinned as statement lists
  # (Gate/Sha512Body.lean): each translation equal to its literal, each found
  # under its key in the program, and the harness's start state holding only
  # the round constants.
  "Go.Gate.Sha512Body.blockGenericFn_eq"
  "Go.Gate.Sha512Body.blockFn_eq"
  "Go.Gate.Sha512Body.digestWriteFn_eq"
  "Go.Gate.Sha512Body.digestCheckSumFn_eq"
  "Go.Gate.Sha512Body.digestSumFn_eq"
  "Go.Gate.Sha512Body.digestResetFn_eq"
  "Go.Gate.Sha512Body.newFn_eq"
  "Go.Gate.Sha512Body.new384Fn_eq"
  "Go.Gate.Sha512Body.new512_224Fn_eq"
  "Go.Gate.Sha512Body.new512_256Fn_eq"
  "Go.Gate.Sha512Body.lookup_blockGeneric"
  "Go.Gate.Sha512Body.lookup_block"
  "Go.Gate.Sha512Body.lookup_write"
  "Go.Gate.Sha512Body.lookup_checkSum"
  "Go.Gate.Sha512Body.lookup_sum"
  "Go.Gate.Sha512Body.lookup_reset"
  "Go.Gate.Sha512Body.lookup_new"
  "Go.Gate.Sha512Body.lookup_new384"
  "Go.Gate.Sha512Body.lookup_new512_224"
  "Go.Gate.Sha512Body.lookup_new512_256"
  "Go.Gate.Sha512Body.lookup_rotateLeft64"
  # SHA-512's schedule and rounds over free words (Gate/Sha512Kernel.lean): the
  # rotation stub sound, the schedule loop and the rounds checked by the kernel
  # at three and at five frames below (generated by tools/gen-sha512-kernel.py),
  # and the Go-shaped references carried to FIPS 180-4.
  "Go.Gate.Sha512Kernel.rotFn_eq"
  "Go.Gate.Sha512Kernel.rot_distinct"
  "Go.Gate.Sha512Kernel.rot_body"
  "Go.Gate.Sha512Kernel.rotStub_sound"
  "Go.Gate.Sha512Kernel.rotCalls_eq"
  "Go.Gate.Sha512Kernel.sched_loop_d3"
  "Go.Gate.Sha512Kernel.rounds_part_d3"
  "Go.Gate.Sha512Kernel.sched_loop_d5"
  "Go.Gate.Sha512Kernel.rounds_part_d5"
  "Go.Gate.Sha512Kernel.roundRef_eq"
  "Go.Gate.Sha512Kernel.schedFromRef_length"
  "Go.Gate.Sha512Kernel.specSteps_succ"
  "Go.Gate.Sha512Kernel.specSteps_length"
  "Go.Gate.Sha512Kernel.sched_agree"
  "Go.Gate.Sha512Kernel.schedFromRef_eq_schedule"
  "Go.Gate.Sha512Kernel.foldl_zip_range"
  "Go.Gate.Sha512Kernel.midRef_eq_compress"
  "Go.Gate.Sha512Body.startState_eq"
  # SHA-512 on one block (Gate/Sha512Block.lean): the message load over a
  # symbolic heap slice, the schedule and rounds at any eighty words and either
  # depth, one block as the condition loop's iteration, and blockGeneric on one
  # 128-byte block from any state equal to FIPS 180-4's compression.
  "Go.Gate.Sha512Block.evalExpr_i64_lit"
  "Go.Gate.Sha512Block.evalExpr_bin_lit"
  "Go.Gate.Sha512Block.evalExpr_add_lit"
  "Go.Gate.Sha512Block.evalExpr_mul8"
  "Go.Gate.Sha512Block.evalExpr_conv_of"
  "Go.Gate.Sha512Block.evalExpr_or_u64"
  "Go.Gate.Sha512Block.evalExpr_shl_u64"
  "Go.Gate.Sha512Block.readRange_length"
  "Go.Gate.Sha512Block.evalExpr_byte"
  "Go.Gate.Sha512Block.readRange_heap"
  "Go.Gate.Sha512Block.setNth?_eq_set"
  "Go.Gate.Sha512Block.loadBody_eq"
  "Go.Gate.Sha512Block.loopStepC_ok"
  "Go.Gate.Sha512Block.condStep_ok"
  "Go.Gate.Sha512Block.load_step"
  "Go.Gate.Sha512Block.list80"
  "Go.Gate.Sha512Block.frames35"
  "Go.Gate.Sha512Block.sched_any"
  "Go.Gate.Sha512Block.rounds_any"
  "Go.Gate.Sha512Block.loadSets_getElem?"
  "Go.Gate.Sha512Block.loadSets_parse"
  "Go.Gate.Sha512Block.load_safe"
  "Go.Gate.Sha512Block.load_bound"
  "Go.Gate.Sha512Block.load_count"
  "Go.Gate.Sha512Block.load_iter"
  "Go.Gate.Sha512Block.load_loop"
  "Go.Gate.Sha512Block.reslice_eq"
  "Go.Gate.Sha512Block.condStep_abc"
  "Go.Gate.Sha512Block.blockIter_run"
  "Go.Gate.Sha512Block.blockIter_eq"
  "Go.Gate.Sha512Block.blockGeneric_distinct"
  "Go.Gate.Sha512Block.define_hk"
  "Go.Gate.Sha512Block.defines_eq"
  "Go.Gate.Sha512Block.condOf_len_ge"
  "Go.Gate.Sha512Block.blockGeneric_one"
  # SHA-512 on many blocks (Gate/Sha512Block.lean): the condition loop folds
  # the compression over the 128-byte blocks under its loop fuel, and block is
  # its one call to blockGeneric.
  "Go.Gate.Sha512Block.blockGeneric_of_loop"
  "Go.Gate.Sha512Block.readRange_split"
  "Go.Gate.Sha512Block.chunks_cons"
  "Go.Gate.Sha512Block.absorb_cons"
  "Go.Gate.Sha512Block.parseBlock_take"
  "Go.Gate.Sha512Block.absorb_one"
  "Go.Gate.Sha512Block.blocks_loop"
  "Go.Gate.Sha512Block.blockGeneric_many"
  "Go.Gate.Sha512Block.block_distinct"
  "Go.Gate.Sha512Block.block_eq"
  "Go.Gate.Sha512Block.block_heap"
  "Go.Gate.Sha512Write.block_many"
  "Go.Gate.Sha512Write.digestValue_eq"
  "Go.Gate.Sha512Write.writeBody_eq"
  "Go.Gate.Sha512Write.pre_eq"
  "Go.Gate.Sha512Write.nth?_of_setNth?"
  "Go.Gate.Sha512Write.nth?_of_setNth?_ne"
  "Go.Gate.Sha512Write.setNth?_trans"
  "Go.Gate.Sha512Write.readRange_cell"
  "Go.Gate.Sha512Write.sameKindList_u8"
  "Go.Gate.Sha512Write.writeRange_x"
  "Go.Gate.Sha512Write.lookup_d"
  "Go.Gate.Sha512Write.fill3_eq"
  "Go.Gate.Sha512Write.binVal_gt_i64"
  "Go.Gate.Sha512Write.binVal_ge_i64"
  "Go.Gate.Sha512Write.binVal_eq_i64"
  "Go.Gate.Sha512Write.evalExpr_nx"
  "Go.Gate.Sha512Write.evalExpr_nx_cmp"
  "Go.Gate.Sha512Write.call_block"
  "Go.Gate.Sha512Write.fillX_length"
  "Go.Gate.Sha512Write.wSt_frames"
  "Go.Gate.Sha512Write.reslice_p"
  "Go.Gate.Sha512Write.front_full"
  "Go.Gate.Sha512Write.front_part"
  "Go.Gate.Sha512Write.front_zero"
  "Go.Gate.Sha512Write.andNot127"
  "Go.Gate.Sha512Write.andNot_int"
  "Go.Gate.Sha512Write.absorb_nil"
  "Go.Gate.Sha512Write.evalExpr_lenp_cmp"
  "Go.Gate.Sha512Write.blocks_eq"
  "Go.Gate.Sha512Write.rest_pos"
  "Go.Gate.Sha512Write.rest_zero"
  "Go.Gate.Sha512Write.wRet_eq"
  "Go.Gate.Sha512Write.evalStmtList_ret"
  "Go.Gate.Sha512Write.tail_eq"
  "Go.Gate.Sha512Write.absorb_append"
  "Go.Gate.Sha512Write.stream_tail"
  "Go.Gate.Sha512Write.stream_part"
  "Go.Gate.Sha512Write.stream_full"
  "Go.Gate.Sha512Write.write_distinct"
  "Go.Gate.Sha512Write.write_run"
  "Go.Gate.Sha512Write.write_streaming"
  # The service indicator as a hypothesis (Gate/Indicator.lean).
  "Go.Gate.Indicator.indicatorNoop_of_lookup"
  # SHA-384/512 checkSum and Sum (Gate/Sha512Hash.lean): the padding, the
  # digest bytes, checkSum and Sum as the FIPS 180-4 hash, the constructors.
  "Go.Gate.Sha512Hash.pad_arith"
  "Go.Gate.Sha512Hash.padT_bounds"
  "Go.Gate.Sha512Hash.shr_ofNat_toUInt8"
  "Go.Gate.Sha512Hash.lenBytes_eq"
  "Go.Gate.Sha512Hash.padlen_eq"
  "Go.Gate.Sha512Hash.varsBytes_eq"
  "Go.Gate.Sha512Hash.nth?_snoc_lt"
  "Go.Gate.Sha512Hash.nth?_snoc_len"
  "Go.Gate.Sha512Hash.setNth?_snoc"
  "Go.Gate.Sha512Hash.modP_heap_other"
  "Go.Gate.Sha512Hash.readPath_cell"
  "Go.Gate.Sha512Hash.readPath_of_cell"
  "Go.Gate.Sha512Hash.ptrsBelow_u8"
  "Go.Gate.Sha512Hash.u64_mod128"
  "Go.Gate.Sha512Hash.u64_sub"
  "Go.Gate.Sha512Hash.u64_shl3"
  "Go.Gate.Sha512Hash.checkSumBody_eq"
  "Go.Gate.Sha512Hash.evalExpr_bin_lit_u64"
  "Go.Gate.Sha512Hash.evalExpr_lit_bin_u64"
  "Go.Gate.Sha512Hash.evalExpr_len_mod"
  "Go.Gate.Sha512Hash.cs_t"
  "Go.Gate.Sha512Hash.cs_front"
  "Go.Gate.Sha512Hash.B1_take"
  "Go.Gate.Sha512Hash.pad_split"
  "Go.Gate.Sha512Hash.pad_length_mod"
  "Go.Gate.Sha512Hash.stream_pad"
  "Go.Gate.Sha512Hash.cs_mid"
  "Go.Gate.Sha512Hash.flatMap_beBytes_length"
  "Go.Gate.Sha512Hash.dBytes_length"
  "Go.Gate.Sha512Hash.dBytes_snoc"
  "Go.Gate.Sha512Hash.digest_h"
  "Go.Gate.Sha512Hash.put_step"
  "Go.Gate.Sha512Hash.puts_run"
  "Go.Gate.Sha512Hash.size_cond"
  "Go.Gate.Sha512Hash.dBytes_all"
  "Go.Gate.Sha512Hash.dBytes_six"
  "Go.Gate.Sha512Hash.cs_tail"
  "Go.Gate.Sha512Hash.checkSum_distinct"
  "Go.Gate.Sha512Hash.checkSum_eq"
  "Go.Gate.Sha512Hash.lookup_recordApproved"
  "Go.Gate.Sha512Hash.sum_distinct"
  "Go.Gate.Sha512Hash.recordApproved_eq"
  "Go.Gate.Sha512Hash.any_hasPtr_u8"
  "Go.Gate.Sha512Hash.all_sameKind_u8"
  "Go.Gate.Sha512Hash.appendKindOk_u8"
  "Go.Gate.Sha512Hash.sliceBytes_cell"
  "Go.Gate.Sha512Hash.varsBytes_length"
  "Go.Gate.Sha512Hash.digestBytes_length"
  "Go.Gate.Sha512Hash.digestBytes_take"
  "Go.Gate.Sha512Hash.sum_eq_of"
  "Go.Gate.Sha512Hash.sum_eq"
  "Go.Gate.Sha512Hash.shaNew_sha384"
  "Go.Gate.Sha512Hash.shaNew_sha512"
  "Go.Gate.Sha512Hash.shaNew_sha512_224"
  "Go.Gate.Sha512Hash.shaNew_sha512_256"
  "Go.Gate.Sha512Hash.shaNew_eq"
  # SHA-384/512 from the harness (Gate/Sha512Hash.lean): New, any split of
  # the message into writes, then Sum, is the FIPS 180-4 hash.
  "Go.Gate.Sha512Hash.shaSum_of"
  "Go.Gate.Sha512Hash.shaWrite_of"
  "Go.Gate.Sha512Hash.steps_hash"
  "Go.Gate.Sha512Hash.sha_hash"
  "Go.Gate.Sha512Hash.sha384_hash"
  "Go.Gate.Sha512Hash.sha512_hash"
  "Go.Gate.Sha512Hash.sha512_224_hash"
  "Go.Gate.Sha512Hash.sha512_256_hash"
  # SHA-384/512 Reset, Size and BlockSize from any state (Gate/Sha512Reset.lean)
  "Go.Gate.Sha512Reset.digestSizeFn_eq"
  "Go.Gate.Sha512Reset.digestBlockSizeFn_eq"
  "Go.Gate.Sha512Reset.lookup_size"
  "Go.Gate.Sha512Reset.lookup_blockSize"
  "Go.Gate.Sha512Reset.reset_distinct"
  "Go.Gate.Sha512Reset.size_distinct"
  "Go.Gate.Sha512Reset.blockSize_distinct"
  "Go.Gate.Sha512Reset.digestValue_eq_W"
  "Go.Gate.Sha512Reset.nth?_map_u64"
  "Go.Gate.Sha512Reset.setNth?_map_u64"
  "Go.Gate.Sha512Reset.store_field_idx_eq"
  "Go.Gate.Sha512Reset.storeH_step"
  "Go.Gate.Sha512Reset.storesH_run"
  "Go.Gate.Sha512Reset.setH_storesH"
  "Go.Gate.Sha512Reset.applyH_ivNat"
  "Go.Gate.Sha512Reset.reset_size_test"
  "Go.Gate.Sha512Reset.reset_ifT"
  "Go.Gate.Sha512Reset.reset_ifF"
  "Go.Gate.Sha512Reset.reset_single_eq"
  "Go.Gate.Sha512Reset.branch_run"
  "Go.Gate.Sha512Reset.zero_run"
  "Go.Gate.Sha512Reset.chain_run"
  "Go.Gate.Sha512Reset.reset_eq"
  "Go.Gate.Sha512Reset.reset_streaming"
  "Go.Gate.Sha512Reset.size_eq"
  "Go.Gate.Sha512Reset.blockSize_eq"
  # SHA-384/512, any sequence of Write, Sum and Reset (Gate/Sha512Steps.lean)
  "Go.Gate.Sha512Steps.stepsOK_witness"
  "Go.Gate.Sha512Steps.shaReset_of"
  "Go.Gate.Sha512Steps.step_write"
  "Go.Gate.Sha512Steps.step_sum"
  "Go.Gate.Sha512Steps.step_reset"
  "Go.Gate.Sha512Steps.steps_ref"
  "Go.Gate.Sha512Steps.sha_steps_of"
  "Go.Gate.Sha512Steps.sha_steps"
  "Go.Gate.Sha512Steps.sha384_steps"
  "Go.Gate.Sha512Steps.sha512_steps"
  "Go.Gate.Sha512Steps.sha512_224_steps"
  "Go.Gate.Sha512Steps.sha512_256_steps"
  "Go.Gate.Sha512Steps.refSteps_writes"
  "Go.Gate.Sha512Steps.stepsOK_writes"
  "Go.Gate.Sha512Steps.sha_sum_twice"
  "Go.Gate.Sha512Steps.sha_write_after_sum"
  "Go.Gate.Sha512Steps.sha_reset"
  # Patched calls (Compose/Calls.lean): `stubbed` is `callWith` for sound stubs,
  # at every fuel. Paths, relocation and the fiat fragment (Compose/Paths.lean,
  # Compose/Reloc.lean): a fiat call from any state is the call from a small
  # canonical state, moved into place. The P-256 Element methods from any state
  # (Gate/P256Any.lean): canonical runs by kernel_rfl, the fragment check, and
  # the stubs' soundness for the field and point programs.
  "Go.Compose.FragProg.of_check"
  "Go.Compose.Rel.blen"
  "Go.Compose.Rel.disj"
  "Go.Compose.Rel.env"
  "Go.Compose.Rel.flen"
  "Go.Compose.Rel.frameEnv"
  "Go.Compose.Rel.frames"
  "Go.Compose.Rel.globals"
  "Go.Compose.Rel.heap"
  "Go.Compose.Rel.hlen"
  "Go.Compose.Rel.root"
  "Go.Compose.Rel.store"
  "Go.Compose.Rel.withEnv"
  "Go.Compose.Reloc.cell_hptr"
  "Go.Compose.applyIntOp_notRef"
  "Go.Compose.binVal_isRef"
  "Go.Compose.binVal_mapV"
  "Go.Compose.binVal_notRef"
  "Go.Compose.bin_sim"
  "Go.Compose.bindParams_map"
  "Go.Compose.bnotVal_mapV"
  "Go.Compose.bnotVal_notRef"
  "Go.Compose.callWith_congr"
  "Go.Compose.callWith_sim"
  "Go.Compose.coerceLitToType_notRef"
  "Go.Compose.coerceLit_mapV"
  "Go.Compose.coerceLit_notRef"
  "Go.Compose.convVal_mapV"
  "Go.Compose.convVal_notRef"
  "Go.Compose.disj_append"
  "Go.Compose.disj_symm"
  "Go.Compose.eqOp_arith"
  "Go.Compose.evalArgs_sim"
  "Go.Compose.evalExpr_sim"
  "Go.Compose.evalRhs_frag"
  "Go.Compose.evalStmtList_congr"
  "Go.Compose.evalStmtList_sim"
  "Go.Compose.evalStmt_congr"
  "Go.Compose.evalStmt_sim"
  "Go.Compose.evalStmts_sim"
  "Go.Compose.exists_concat"
  "Go.Compose.hasPtr_mapV"
  "Go.Compose.invoke_sim"
  "Go.Compose.invoke_top"
  "Go.Compose.isRef_mapV"
  "Go.Compose.loc_push"
  "Go.Compose.loc_toValue"
  "Go.Compose.lookup_append_none"
  "Go.Compose.lookup_append_some"
  "Go.Compose.lookup_mapFs"
  "Go.Compose.lookup_setField?"
  "Go.Compose.mapV_of_not_isRef"
  "Go.Compose.mapV_replicate_u64"
  "Go.Compose.mapVs_length"
  "Go.Compose.modP_append"
  "Go.Compose.modP_arr_of"
  "Go.Compose.modP_cons"
  "Go.Compose.modP_diamond"
  "Go.Compose.modP_modP"
  "Go.Compose.modP_of_read"
  "Go.Compose.modP_self"
  "Go.Compose.modP_strct_of"
  "Go.Compose.natOperand_lit"
  "Go.Compose.nth?_append_right"
  "Go.Compose.nth?_lt"
  "Go.Compose.nth?_map"
  "Go.Compose.nth?_mapVs"
  "Go.Compose.nth?_of_lt"
  "Go.Compose.nth?_setNth?"
  "Go.Compose.ptrsBelowFields_mapV"
  "Go.Compose.ptrsBelowList_mapV"
  "Go.Compose.ptrsBelow_mapV"
  "Go.Compose.putAll_comm"
  "Go.Compose.putAll_cons"
  "Go.Compose.putAll_mod"
  "Go.Compose.putAll_read"
  "Go.Compose.putAll_read_other"
  "Go.Compose.putAll_self"
  "Go.Compose.pwDisj_cons"
  "Go.Compose.readLoc_sim"
  "Go.Compose.readPath_append"
  "Go.Compose.readPath_arr"
  "Go.Compose.readPath_cons"
  "Go.Compose.readPath_mapV"
  "Go.Compose.readPath_modP"
  "Go.Compose.readPath_modP_disj"
  "Go.Compose.readPath_strct"
  "Go.Compose.reqNoPtr_mapV"
  "Go.Compose.reqRet_mapV"
  "Go.Compose.resolvePlace_sim"
  "Go.Compose.resolveTargets_sim"
  "Go.Compose.sameKindFields_mapV"
  "Go.Compose.sameKindList_mapV"
  "Go.Compose.sameKind_mapV"
  "Go.Compose.setField?_diamond"
  "Go.Compose.setField?_mapFs"
  "Go.Compose.setField?_of_lookup"
  "Go.Compose.setField?_self"
  "Go.Compose.setField?_setField?"
  "Go.Compose.setNth?_append_right"
  "Go.Compose.setNth?_diamond"
  "Go.Compose.setNth?_length"
  "Go.Compose.setNth?_map"
  "Go.Compose.setNth?_mapVs"
  "Go.Compose.setNth?_of_nth?"
  "Go.Compose.setNth?_self"
  "Go.Compose.setNth?_setNth?"
  "Go.Compose.stubbed_eq"
  "Go.Compose.stubLookup_append_some"
  "Go.Compose.StubSound.append"
  "Go.Compose.u64Args_sim"
  "Go.Compose.unsnoc?_concat"
  "Go.Compose.updVar_mapFs"
  "Go.Compose.writeLoc_flen"
  "Go.Compose.writeLoc_heap"
  "Go.Compose.writeLoc_sim"
  "Go.Compose.writePath_eq_modP"
  "Go.Compose.writePath_mapV"
  "Go.Compose.writeTarget_sim"
  # The relation-generic simulation (Compose/Reloc.lean, `RelOps`): the
  # expression and statement lemmas for any relation with its five facts.
  "Go.Compose.Rel.ops"
  "Go.Compose.RelOps.env"
  "Go.Compose.RelOps.flen"
  "Go.Compose.RelOps.read"
  "Go.Compose.RelOps.write"
  "Go.Compose.RelOps.withEnv"
  "Go.Compose.evalExpr_simG"
  "Go.Compose.resolvePlace_simG"
  "Go.Compose.reqRet_mapVG"
  "Go.Compose.evalArgs_simG"
  "Go.Compose.u64Args_simG"
  "Go.Compose.resolveTargets_simG"
  "Go.Compose.writeTarget_simG"
  "Go.Compose.evalStmt_simG"
  # Relocation of runs that allocate heap cells and read one package
  # variable (Compose/RelocAlloc.lean): `RelA`, the point fragment `fragPt`,
  # the heap only growing, and the forward simulation up to `invoke_topA`.
  "Go.Compose.nth?_take"
  "Go.Compose.nth?_drop"
  "Go.Compose.nth?_append_left"
  "Go.Compose.setNth?_append_left"
  "Go.Compose.setNth?_take"
  "Go.Compose.setNth?_drop_lt"
  "Go.Compose.setNth?_take_ge"
  "Go.Compose.setNth?_drop"
  "Go.Compose.mapVs_eq_map"
  "Go.Compose.modP_arr_idx"
  "Go.Compose.modP_arr_append"
  "Go.Compose.modP_arr_append_right"
  "Go.Compose.putAll_arr_length"
  "Go.Compose.Reloc.paths_take_idx"
  "Go.Compose.mapV_zeroVal"
  "Go.Compose.mapFs_zeroFields"
  "Go.Compose.freshRoots_length"
  "Go.Compose.nth?_freshRoots"
  "Go.Compose.RelocA.ofRoots_fresh"
  "Go.Compose.RelA.heap'"
  "Go.Compose.RelA.flen"
  "Go.Compose.RelA.frameEnv"
  "Go.Compose.RelA.cell"
  "Go.Compose.readLoc_simA"
  "Go.Compose.writeLoc_simA"
  "Go.Compose.RelA.ops"
  "Go.Compose.fragPtA_cases"
  "Go.Compose.fragPt_cases"
  "Go.Compose.FragPtProg.of_check"
  "Go.Compose.writeLoc_hlen"
  "Go.Compose.evalRhs_fragPtA"
  "Go.Compose.evalRhs_mono"
  "Go.Compose.evalRhsArgs_mono"
  "Go.Compose.writeResult_hlen"
  "Go.Compose.writeTarget_hlen"
  "Go.Compose.evalStmt_callTo_inv"
  "Go.Compose.evalStmt_callTo_of"
  "Go.Compose.define_mono"
  "Go.Compose.evalStmt_mono"
  "Go.Compose.evalStmtList_mono"
  "Go.Compose.evalStmts_mono"
  "Go.Compose.invoke_mono"
  "Go.Compose.callWith_mono"
  "Go.Compose.evalRhs_simA"
  "Go.Compose.evalRhsArgs_simA"
  "Go.Compose.writeResult_simG"
  "Go.Compose.evalStmt_simA"
  "Go.Compose.evalStmtList_simA"
  "Go.Compose.evalStmts_simA"
  "Go.Compose.invoke_simA"
  "Go.Compose.callWith_simA"
  "Go.Compose.invoke_topA"
  "Go.Compose.RelA.env"
  "Go.Compose.RelA.frames"
  "Go.Compose.RelA.blen"
  "Go.Compose.RelA.nle"
  "Go.Compose.RelA.cap"
  "Go.Compose.RelA.fresh"
  "Go.Compose.RelA.base"
  "Go.Compose.RelA.heap"
  "Go.Compose.RelA.disj"
  "Go.Compose.RelA.store"
  "Go.Compose.RelA.globals"
  "Go.Compose.RelA.bglob"
  # Point stubs answered from a canonical run (Compose/PointStub.lean): the
  # stub's decoding and checks, the receiver writes, and `pointStub_sound`.
  "Go.Compose.optBind_some"
  "Go.Compose.mapM_u64_eq"
  "Go.Compose.limbsOf?_elem"
  "Go.Compose.readEl_eq"
  "Go.Compose.mapVs_u64s"
  "Go.Compose.mapV_elemVal"
  "Go.Compose.mapV_aptVal"
  "Go.Compose.mapV_fcellVal"
  "Go.Compose.mapVs_id"
  "Go.Compose.mapVs_fcells"
  "Go.Compose.mapVs_aptVals"
  "Go.Compose.mapVs_coordCells"
  "Go.Compose.mapVs_app"
  "Go.Compose.Reads.length"
  "Go.Compose.Reads.append"
  "Go.Compose.Reads.read"
  "Go.Compose.Reads.put"
  "Go.Compose.Pairs.mono"
  "Go.Compose.Pairs.snoc"
  "Go.Compose.idxOf?_nth"
  "Go.Compose.normGo_pairs"
  "Go.Compose.normRoots_pairs"
  "Go.Compose.pairs_mapV"
  "Go.Compose.ptrArgs_eq"
  "Go.Compose.splitArgs_eq"
  "Go.Compose.condArgs_mapV"
  "Go.Compose.decPt_eq"
  "Go.Compose.ptrsOf_eq"
  "Go.Compose.decPtr_eq"
  "Go.Compose.readOps_inline"
  "Go.Compose.readOps_ptrs"
  "Go.Compose.PtrDec.lengths"
  "Go.Compose.PtrDec.reads"
  "Go.Compose.mapVs_pcells"
  "Go.Compose.PtrDec.triples"
  "Go.Compose.putAll_len"
  "Go.Compose.putAll_modArr"
  "Go.Compose.putAll_write3"
  "Go.Compose.core_sound"
  "Go.Compose.retVal_eq"
  "Go.Compose.finish_sound"
  "Go.Compose.pointAnswer_sound"
  "Go.Compose.pointStub_sound"
  "Go.Compose.stubSound_of_each"
  # What the curves' point stubs share (Compose/PointStub.lean): the
  # fragment check assembled from checks of its parts, and operand lists of
  # a given length.
  "Go.Compose.fragPtSub_flatten"
  "Go.Compose.FragPtProg.of_parts"
  # A part of the fragment check from the field layer's check of the same
  # body.
  "Go.Compose.fragPtA_of_fragE"
  "Go.Compose.fragPt_of_fragS"
  "Go.Compose.fragPtSub_of_fragS"
  "Go.Compose.aptList1"
  "Go.Compose.aptList2"
  "Go.Compose.aptList3"
  "Go.Gate.P256Any.BinCanon.ab"
  "Go.Gate.P256Any.BinCanon.all"
  "Go.Gate.P256Any.BinCanon.distinct"
  "Go.Gate.P256Any.BinCanon.ea"
  "Go.Gate.P256Any.BinCanon.eb"
  "Go.Gate.P256Any.addK"
  "Go.Gate.P256Any.canon_add_ab"
  "Go.Gate.P256Any.canon_add_ab_lit"
  "Go.Gate.P256Any.canon_add_all"
  "Go.Gate.P256Any.canon_add_all_lit"
  "Go.Gate.P256Any.canon_add_distinct"
  "Go.Gate.P256Any.canon_add_distinct_lit"
  "Go.Gate.P256Any.canon_add_ea"
  "Go.Gate.P256Any.canon_add_ea_lit"
  "Go.Gate.P256Any.canon_add_eb"
  "Go.Gate.P256Any.canon_add_eb_lit"
  "Go.Gate.P256Any.canon_mul_ab"
  "Go.Gate.P256Any.canon_mul_ab_lit"
  "Go.Gate.P256Any.canon_mul_all"
  "Go.Gate.P256Any.canon_mul_all_lit"
  "Go.Gate.P256Any.canon_mul_distinct"
  "Go.Gate.P256Any.canon_mul_distinct_lit"
  "Go.Gate.P256Any.canon_mul_ea"
  "Go.Gate.P256Any.canon_mul_ea_lit"
  "Go.Gate.P256Any.canon_mul_eb"
  "Go.Gate.P256Any.canon_mul_eb_lit"
  "Go.Gate.P256Any.canon_select_ab"
  "Go.Gate.P256Any.canon_select_ab_lit"
  "Go.Gate.P256Any.canon_select_all"
  "Go.Gate.P256Any.canon_select_all_lit"
  "Go.Gate.P256Any.canon_select_distinct"
  "Go.Gate.P256Any.canon_select_distinct_lit"
  "Go.Gate.P256Any.canon_select_ea"
  "Go.Gate.P256Any.canon_select_ea_lit"
  "Go.Gate.P256Any.canon_select_eb"
  "Go.Gate.P256Any.canon_select_eb_lit"
  "Go.Gate.P256Any.canon_square_distinct"
  "Go.Gate.P256Any.canon_square_distinct_lit"
  "Go.Gate.P256Any.canon_square_ea"
  "Go.Gate.P256Any.canon_square_ea_lit"
  "Go.Gate.P256Any.canon_sub_ab"
  "Go.Gate.P256Any.canon_sub_ab_lit"
  "Go.Gate.P256Any.canon_sub_all"
  "Go.Gate.P256Any.canon_sub_all_lit"
  "Go.Gate.P256Any.canon_sub_distinct"
  "Go.Gate.P256Any.canon_sub_distinct_lit"
  "Go.Gate.P256Any.canon_sub_ea"
  "Go.Gate.P256Any.canon_sub_ea_lit"
  "Go.Gate.P256Any.canon_sub_eb"
  "Go.Gate.P256Any.canon_sub_eb_lit"
  "Go.Gate.P256Any.mulK"
  "Go.Gate.P256Any.p256ElemStubs_sound"
  "Go.Gate.P256Any.p256ElemStubs_sound_link"
  "Go.Gate.P256Any.p256PointFns_lookup_none_eq"
  "Go.Gate.P256Any.p256Prog_lookup"
  "Go.Gate.P256Any.p256_fragProg"
  "Go.Gate.P256Any.p256_fragProg_eq"
  "Go.Gate.P256Any.selectK"
  "Go.Gate.P256Any.subK"
  # The nistec point formulas (Spec/Fp.lean, Spec/RCB.lean, Spec/Curve.lean):
  # Algorithms 4, 5 and 6 of eprint 2015/1060 with their closed forms by
  # grind, the maps that carry an invariant and a decoding through them, and
  # decoding out of the Montgomery domain for P-256. The P-256 point functions
  # (Gate/P256Points.lean): one kernel_rfl per function with the field
  # operations abstract, the harness lemmas, and the decoded theorems.
  "Go.Gate.P256Points.addAffine0_lit"
  "Go.Gate.P256Points.addAffine1_lit"
  "Go.Gate.P256Points.addAffine_alias"
  "Go.Gate.P256Points.addAffine_alias0_lit"
  "Go.Gate.P256Points.addAffine_alias1_lit"
  "Go.Gate.P256Points.addAffine_alias_obs"
  "Go.Gate.P256Points.addAffine_alias_run"
  "Go.Gate.P256Points.addAffine_correct"
  "Go.Gate.P256Points.addAffine_obs"
  "Go.Gate.P256Points.addAffine_run"
  "Go.Gate.P256Points.addL_dec"
  "Go.Gate.P256Points.addMixedL_dec"
  "Go.Gate.P256Points.add_alias"
  "Go.Gate.P256Points.add_alias_left"
  "Go.Gate.P256Points.add_alias_left_lit"
  "Go.Gate.P256Points.add_alias_left_obs"
  "Go.Gate.P256Points.add_alias_left_run"
  "Go.Gate.P256Points.add_alias_lit"
  "Go.Gate.P256Points.add_alias_obs"
  "Go.Gate.P256Points.add_alias_run"
  "Go.Gate.P256Points.add_correct"
  "Go.Gate.P256Points.add_lit"
  "Go.Gate.P256Points.add_obs"
  "Go.Gate.P256Points.add_run"
  "Go.Gate.P256Points.dec_sub"
  "Go.Gate.P256Points.doubleL_dec"
  "Go.Gate.P256Points.double_alias"
  "Go.Gate.P256Points.double_alias_lit"
  "Go.Gate.P256Points.double_alias_obs"
  "Go.Gate.P256Points.double_alias_run"
  "Go.Gate.P256Points.double_correct"
  "Go.Gate.P256Points.double_lit"
  "Go.Gate.P256Points.double_obs"
  "Go.Gate.P256Points.double_run"
  "Go.Gate.P256Points.eta1_eq"
  "Go.Gate.P256Points.eta2_eq"
  "Go.Gate.P256Points.eta4_eq"
  "Go.Gate.P256Points.etaA_eq"
  "Go.Gate.P256Points.etaP_eq"
  "Go.Gate.P256Points.lt_sub"
  "Go.Gate.P256Points.nCall_of_obs"
  "Go.Gate.P256Points.nFresh_of_obs"
  "Go.Gate.P256Points.negPF_one"
  "Go.Gate.P256Points.negPF_zero"
  "Go.Gate.P256Points.negate0_lit"
  "Go.Gate.P256Points.negate1_lit"
  "Go.Gate.P256Points.negate_correct"
  "Go.Gate.P256Points.negate_obs"
  "Go.Gate.P256Points.negate_run"
  "Go.Gate.P256Points.p256ElemStubs_eq"
  "Go.Gate.P256Points.p256Vars_length"
  "Go.Gate.P256Points.p256Vars_vals"
  "Go.Gate.P256Points.projective_correct"
  "Go.Gate.P256Points.projective_lit"
  "Go.Gate.P256Points.projective_obs"
  "Go.Gate.P256Points.projective_run"
  "Go.Gate.P256Points.ptrsKept_self"
  "Go.Gate.P256Points.runNistec_eq_S"
  "Go.Gate.P256Points.runProg_eq_S"
  "Go.Gate.P256Points.selP_one"
  "Go.Gate.P256Points.selP_zero"
  "Go.Gate.P256Points.select0_lit"
  "Go.Gate.P256Points.select1_lit"
  "Go.Gate.P256Points.select_correct"
  "Go.Gate.P256Points.select_obs"
  "Go.Gate.P256Points.select_run"
  "Go.Gate.P256Points.take_drop_one"
  "Go.Gate.P256Points.take_of_take"
  "Go.Gate.P256Points.viewOf_affV"
  "Go.Gate.P256Points.viewOf_ptPs"
  "Go.Gate.P256Points.viewOf_ptV"
  "Go.Spec.Curve.dec_of_add"
  "Go.Spec.Curve.dec_of_mont"
  "Go.Spec.Curve.dec_of_sub"
  "Go.Spec.Curve.instNeZeroNatP"
  "Go.Spec.Curve.pos"
  "Go.Spec.Fp.zero_sub"
  "Go.Spec.c256.bLimbs_lt"
  "Go.Spec.c256.b_lt"
  "Go.Spec.c256.b_ok"
  "Go.Spec.c256.dec_modAdd"
  "Go.Spec.c256.dec_modSub"
  "Go.Spec.c256.dec_montMul"
  "Go.Spec.c256.dec_montSquare"
  "Go.Spec.c256.dec_one"
  "Go.Spec.c256.dec_zero"
  "Go.Spec.c256.oneLimbs_lt"
  "Go.Spec.c256.p_eq"
  "Go.Spec.c256.pv_eq"
  "Go.Spec.c256.rInv_ok"
  "Go.Spec.c256.val_p"
  "Go.Spec.c256.zeroLimbs_lt"
  "Go.Spec.rcbAddMixedWith_hom"
  "Go.Spec.rcbAddMixedWith_map"
  "Go.Spec.rcbAddMixed_closed"
  "Go.Spec.rcbAddWith_hom"
  "Go.Spec.rcbAddWith_map"
  "Go.Spec.rcbAdd_closed"
  "Go.Spec.rcbDoubleWith_hom"
  "Go.Spec.rcbDoubleWith_map"
  "Go.Spec.rcbDouble_closed"
  # Complete addition against chord and tangent (Spec/RCBGroup.lean): the
  # chord, tangent and P + (−P) identities on affine curve points modulo the
  # curve equations, by grind, and the output triple's non-vanishing when
  # there are no zero divisors and the cubic has no root.
  "Go.Spec.Fp.exists_mul_eq_one"
  "Go.Spec.affine_triple_ne_zero"
  "Go.Spec.chord_x"
  "Go.Spec.chord_y"
  "Go.Spec.chord_z_ne_zero"
  "Go.Spec.chord_z_sq"
  "Go.Spec.cubic_hom_ne_zero"
  "Go.Spec.neg_case"
  "Go.Spec.neg_case_y_ne_zero"
  "Go.Spec.neg_y_sq"
  "Go.Spec.tangent_x"
  "Go.Spec.tangent_y"
  "Go.Spec.tangent_z"
  # The generic theorems (Spec/RCBGroup.lean): for a prime p > 3 and b whose
  # cubic has no root, Algorithms 4, 6 and 5 map points of the curve to points
  # of the curve that represent the chord-and-tangent sum; the scaling
  # helpers, the identity cases, doubling and mixed addition as instances of
  # addition, and the ring steps by grind in their own lemmas.
  "Go.Spec.Proj.coords_eq"
  "Go.Spec.Proj.eq_smul_affine"
  "Go.Spec.ProjOnCurve.of_onCurve"
  "Go.Spec.ProjOnCurve.smul"
  "Go.Spec.ProjOnCurve.y_ne_zero"
  "Go.Spec.chord_onCurve"
  "Go.Spec.coord_x_of_cleared"
  "Go.Spec.coord_y_of_cleared"
  "Go.Spec.curve_eq_inf"
  "Go.Spec.curve_eq_one"
  "Go.Spec.curve_eq_smul"
  "Go.Spec.eight_cube"
  "Go.Spec.mul_inv_of_one"
  "Go.Spec.mul_mul_inv_cancel"
  "Go.Spec.rcbAddMixed_aff"
  "Go.Spec.rcbAddMixed_eq_rcbAdd"
  "Go.Spec.rcbAddMixed_onCurve"
  "Go.Spec.rcbAddMixed_smul"
  "Go.Spec.rcbAdd_aff"
  "Go.Spec.rcbAdd_affine"
  "Go.Spec.rcbAdd_inf_left"
  "Go.Spec.rcbAdd_inf_right"
  "Go.Spec.rcbAdd_onCurve"
  "Go.Spec.rcbAdd_smul"
  "Go.Spec.rcbAdd_spec"
  "Go.Spec.rcbDouble_aff"
  "Go.Spec.rcbDouble_eq_rcbAdd"
  "Go.Spec.rcbDouble_onCurve"
  "Go.Spec.rcbDouble_smul"
  "Go.Spec.same_x_y_sq"
  "Go.Spec.tangent_onCurve"
  "Go.Spec.toAff_mk_one"
  # Primes, Fermat and inverses mod p (Spec/Prime.lean): Euclid's lemma from
  # Nat.gcd, no zero divisors in Fp p, Fermat by the permutation route over
  # list products, and the inverse a ^ (p - 2).
  "Go.Spec.IsPrime.dvd_mul"
  "Go.Spec.IsPrime.neZero"
  "Go.Spec.Fp.eq_one_of_mul_eq_self"
  "Go.Spec.Fp.list_prod_eq_of_subset"
  "Go.Spec.Fp.list_prod_erase"
  "Go.Spec.Fp.list_prod_map_mul"
  "Go.Spec.Fp.list_prod_ne_zero"
  "Go.Spec.Fp.mul_eq_zero"
  "Go.Spec.Fp.mul_inv"
  "Go.Spec.Fp.one_ne_zero"
  "Go.Spec.Fp.pow_card"
  "Go.Spec.Fp.pow_card_sub_one"
  "Go.Spec.Fp.three_ne_zero"
  "Go.Spec.Fp.two_ne_zero"
  # Pocklington primality certificates (Spec/Pocklington.lean): powMod by
  # square-and-multiply, trial division below 2^16, Fermat carried from Fp r
  # to Nat, a^gcd(x, y) = 1 along Euclid, Pocklington's theorem without
  # valuations, the mutual soundness of checkPrime, and 2^61 - 1 checked by
  # decide +kernel.
  "Go.Spec.Fp.val_pow_ofNat"
  "Go.Spec.certM61_check"
  "Go.Spec.checkFactors_sound"
  "Go.Spec.checkPrime_sound"
  "Go.Spec.checkSmall_sound"
  "Go.Spec.coprime_factorProd"
  "Go.Spec.exists_prime_dvd"
  "Go.Spec.isPrime_mersenne61"
  "Go.Spec.isPrime_of_factors_large"
  "Go.Spec.isPrime_of_no_small_dvd"
  "Go.Spec.pocklington"
  "Go.Spec.powModAux_eq"
  "Go.Spec.powMod_eq"
  "Go.Spec.pow_gcd_mod_eq_one"
  "Go.Spec.pow_mod_one_of_dvd"
  "Go.Spec.pow_sub_one_mod"
  "Go.Spec.trialAux_sound"
  # No-root certificates (Spec/NoRoot.lean): the Nat-to-Fp p casts through
  # + * % and negation, evaluation at a root of x^3 - 3x + b respecting the
  # residue product and power, the certificate identity A*f + B*h = c
  # evaluated at a root, the soundness of checkNoRoot, and two examples
  # (p = 11 and p = 2^61 - 1) checked by decide +kernel.
  "Go.Spec.Fp.ofNat_add"
  "Go.Spec.Fp.ofNat_eq_of_mod"
  "Go.Spec.Fp.ofNat_mod"
  "Go.Spec.Fp.ofNat_mul"
  "Go.Spec.Fp.ofNat_ne_zero"
  "Go.Spec.Fp.ofNat_one"
  "Go.Spec.Fp.ofNat_sub_mod"
  "Go.Spec.Fp.ofNat_three"
  "Go.Spec.Fp.ofNat_val"
  "Go.Spec.Fp.ofNat_zero"
  "Go.Spec.Fp.pow_two_mul"
  "Go.Spec.Quad.eval_mul"
  "Go.Spec.Quad.eval_one"
  "Go.Spec.Quad.eval_pow"
  "Go.Spec.Quad.eval_powAux"
  "Go.Spec.Quad.mul_identity"
  "Go.Spec.cert11_check"
  "Go.Spec.certM61b6_check"
  "Go.Spec.checkNoRoot_sound"
  "Go.Spec.noRoot_11_1"
  "Go.Spec.noRoot_eval"
  "Go.Spec.noRoot_mersenne61_6"
  "Go.Spec.prime11_check"
  # The facts about each NIST curve agreement with affine addition needs (Gate/Group.lean):
  # p is prime, p > 3, and x^3 - 3x + b has no root mod p, each from a
  # certificate of Generated/Certs.lean (tools/gen-certs.py) checked by
  # decide +kernel.
  "Go.Gate.Group.c224_noRoot"
  "Go.Gate.Group.c224_p_gt_three"
  "Go.Gate.Group.c224_prime"
  "Go.Gate.Group.c256_noRoot"
  "Go.Gate.Group.c256_p_gt_three"
  "Go.Gate.Group.c256_prime"
  "Go.Gate.Group.c384_noRoot"
  "Go.Gate.Group.c384_p_gt_three"
  "Go.Gate.Group.c384_prime"
  "Go.Gate.Group.c521_noRoot"
  "Go.Gate.Group.c521_p_gt_three"
  "Go.Gate.Group.c521_prime"
  # The nistec point functions on points of the curve (Gate/Group.lean): the
  # result of Add, Double and P-256's AddAffine is on the curve and its affine
  # image is the chord-and-tangent sum of the inputs' affine images.
  "Go.Gate.Group.p224_add_aff"
  "Go.Gate.Group.p224_double_aff"
  "Go.Gate.Group.p256_addAffine_aff"
  "Go.Gate.Group.p256_add_aff"
  "Go.Gate.Group.p256_double_aff"
  "Go.Gate.Group.p384_add_aff"
  "Go.Gate.Group.p384_double_aff"
  "Go.Gate.Group.p521_add_aff"
  "Go.Gate.Group.p521_double_aff"
  # Short Weierstrass curves with a = -3 (Spec/Weierstrass.lean): scaling a
  # projective point does not change its affine image, the only point at
  # infinity on the curve is (0 : Y : 0), and Z != 0 maps onto the affine
  # curve; each ring step by grind in its own lemma.
  "Go.Spec.ProjOnCurve.toAff_onCurve"
  "Go.Spec.ProjOnCurve.z_eq_zero"
  "Go.Spec.cube_of_z_zero"
  "Go.Spec.onCurve_of_inv"
  "Go.Spec.scale_inv_eq"
  "Go.Spec.toAff_smul"
  # The P-384 field layer. The any-state theory shared by every curve
  # (Gate/ElemAny.lean): the stubs' soundness from a curve's canonical runs.
  # fiat's P-384 rows are the generic Montgomery rows (Gate/P384Rows.lean); the
  # P-384 Element methods through the evaluator (Gate/P384Eval.lean, kernel_rfl
  # over six-limb literals) and as the generic arithmetic (Gate/P384.lean); the
  # P-384 Element methods from any state (Gate/P384Any.lean: the fragment check
  # and the canonical runs by kernel_rfl, the stubs' soundness for the field and
  # point programs); and the curve record c384 (Spec/Curve.lean).
  "Go.Gate.ElemAny.BinCanon.ab"
  "Go.Gate.ElemAny.BinCanon.all"
  "Go.Gate.ElemAny.BinCanon.distinct"
  "Go.Gate.ElemAny.BinCanon.ea"
  "Go.Gate.ElemAny.BinCanon.eb"
  "Go.Gate.ElemAny.UnCanon.distinct"
  "Go.Gate.ElemAny.UnCanon.ea"
  "Go.Gate.ElemAny.bin_sound"
  "Go.Gate.ElemAny.bind_some_inv"
  "Go.Gate.ElemAny.canon_sound"
  "Go.Gate.ElemAny.elemStubs_keys"
  "Go.Gate.ElemAny.elemStubs_sound"
  "Go.Gate.ElemAny.fragProg_eq_all"
  "Go.Gate.ElemAny.fuel_two"
  "Go.Gate.ElemAny.limbsOf?_eq"
  "Go.Gate.ElemAny.mapM_u64"
  "Go.Gate.ElemAny.mapV_elementValue"
  "Go.Gate.ElemAny.mapVs_elementValues"
  "Go.Gate.ElemAny.mapVs_u64"
  "Go.Gate.ElemAny.readElem_eq"
  "Go.Gate.ElemAny.readsAll_read"
  "Go.Gate.ElemAny.rootsOk2"
  "Go.Gate.ElemAny.rootsOk3"
  "Go.Gate.ElemAny.sound_of_canon"
  "Go.Gate.ElemAny.stub2_parts"
  "Go.Gate.ElemAny.stub2_sound"
  "Go.Gate.ElemAny.stub3_parts"
  "Go.Gate.ElemAny.stub3_sound"
  "Go.Gate.ElemAny.stubSelect_sound"
  "Go.Gate.ElemAny.stubSound_transfer"
  "Go.Gate.ElemAny.un_sound"
  "Go.Gate.P384.add_correct"
  "Go.Gate.P384.add_correct_alias"
  "Go.Gate.P384.add_run"
  "Go.Gate.P384.add_run_alias"
  "Go.Gate.P384.mul_correct"
  "Go.Gate.P384.mul_correct_alias"
  "Go.Gate.P384.mul_run"
  "Go.Gate.P384.mul_run_alias"
  "Go.Gate.P384.select_correct"
  "Go.Gate.P384.select_correct_alias"
  "Go.Gate.P384.select_run"
  "Go.Gate.P384.select_run_alias"
  "Go.Gate.P384.square_correct"
  "Go.Gate.P384.square_correct_alias"
  "Go.Gate.P384.square_run"
  "Go.Gate.P384.square_run_alias"
  "Go.Gate.P384.sub_correct"
  "Go.Gate.P384.sub_correct_alias"
  "Go.Gate.P384.sub_run"
  "Go.Gate.P384.sub_run_alias"
  "Go.Gate.P384Any.addK"
  "Go.Gate.P384Any.canon_add_ab"
  "Go.Gate.P384Any.canon_add_ab_lit"
  "Go.Gate.P384Any.canon_add_all"
  "Go.Gate.P384Any.canon_add_all_lit"
  "Go.Gate.P384Any.canon_add_distinct"
  "Go.Gate.P384Any.canon_add_distinct_lit"
  "Go.Gate.P384Any.canon_add_ea"
  "Go.Gate.P384Any.canon_add_ea_lit"
  "Go.Gate.P384Any.canon_add_eb"
  "Go.Gate.P384Any.canon_add_eb_lit"
  "Go.Gate.P384Any.canon_mul_ab"
  "Go.Gate.P384Any.canon_mul_ab_lit"
  "Go.Gate.P384Any.canon_mul_all"
  "Go.Gate.P384Any.canon_mul_all_lit"
  "Go.Gate.P384Any.canon_mul_distinct"
  "Go.Gate.P384Any.canon_mul_distinct_lit"
  "Go.Gate.P384Any.canon_mul_ea"
  "Go.Gate.P384Any.canon_mul_ea_lit"
  "Go.Gate.P384Any.canon_mul_eb"
  "Go.Gate.P384Any.canon_mul_eb_lit"
  "Go.Gate.P384Any.canon_select_ab"
  "Go.Gate.P384Any.canon_select_ab_lit"
  "Go.Gate.P384Any.canon_select_all"
  "Go.Gate.P384Any.canon_select_all_lit"
  "Go.Gate.P384Any.canon_select_distinct"
  "Go.Gate.P384Any.canon_select_distinct_lit"
  "Go.Gate.P384Any.canon_select_ea"
  "Go.Gate.P384Any.canon_select_ea_lit"
  "Go.Gate.P384Any.canon_select_eb"
  "Go.Gate.P384Any.canon_select_eb_lit"
  "Go.Gate.P384Any.canon_square_distinct"
  "Go.Gate.P384Any.canon_square_distinct_lit"
  "Go.Gate.P384Any.canon_square_ea"
  "Go.Gate.P384Any.canon_square_ea_lit"
  "Go.Gate.P384Any.canon_sub_ab"
  "Go.Gate.P384Any.canon_sub_ab_lit"
  "Go.Gate.P384Any.canon_sub_all"
  "Go.Gate.P384Any.canon_sub_all_lit"
  "Go.Gate.P384Any.canon_sub_distinct"
  "Go.Gate.P384Any.canon_sub_distinct_lit"
  "Go.Gate.P384Any.canon_sub_ea"
  "Go.Gate.P384Any.canon_sub_ea_lit"
  "Go.Gate.P384Any.canon_sub_eb"
  "Go.Gate.P384Any.canon_sub_eb_lit"
  "Go.Gate.P384Any.mulK"
  "Go.Gate.P384Any.p384ElemStubs_sound"
  "Go.Gate.P384Any.p384ElemStubs_sound_link"
  "Go.Gate.P384Any.p384PointFns_lookup_none_eq"
  "Go.Gate.P384Any.p384Prog_lookup"
  "Go.Gate.P384Any.p384_fragProg"
  "Go.Gate.P384Any.p384_fragProg_eq"
  "Go.Gate.P384Any.p384_frag_mul"
  "Go.Gate.P384Any.p384_frag_rest"
  "Go.Gate.P384Any.p384_frag_square"
  "Go.Gate.P384Any.selectK"
  "Go.Gate.P384Any.squareK"
  "Go.Gate.P384Any.subK"
  "Go.Gate.P384Eval.eval_add"
  "Go.Gate.P384Eval.eval_add_alias"
  "Go.Gate.P384Eval.eval_add_alias_lit"
  "Go.Gate.P384Eval.eval_add_lit"
  "Go.Gate.P384Eval.eval_mul"
  "Go.Gate.P384Eval.eval_mul_alias"
  "Go.Gate.P384Eval.eval_mul_alias_lit"
  "Go.Gate.P384Eval.eval_mul_lit"
  "Go.Gate.P384Eval.eval_select"
  "Go.Gate.P384Eval.eval_select_alias"
  "Go.Gate.P384Eval.eval_select_alias_lit"
  "Go.Gate.P384Eval.eval_select_lit"
  "Go.Gate.P384Eval.eval_square"
  "Go.Gate.P384Eval.eval_square_alias"
  "Go.Gate.P384Eval.eval_square_alias_lit"
  "Go.Gate.P384Eval.eval_square_lit"
  "Go.Gate.P384Eval.eval_sub"
  "Go.Gate.P384Eval.eval_sub_alias"
  "Go.Gate.P384Eval.eval_sub_alias_lit"
  "Go.Gate.P384Eval.eval_sub_lit"
  "Go.Gate.P384Rows.addTail_congr"
  "Go.Gate.P384Rows.add_eq"
  "Go.Gate.P384Rows.add_refWith_cmov"
  "Go.Gate.P384Rows.getElem_lit6_0"
  "Go.Gate.P384Rows.getElem_lit6_1"
  "Go.Gate.P384Rows.getElem_lit6_2"
  "Go.Gate.P384Rows.getElem_lit6_3"
  "Go.Gate.P384Rows.getElem_lit6_4"
  "Go.Gate.P384Rows.getElem_lit6_5"
  "Go.Gate.P384Rows.mul_eq"
  "Go.Gate.P384Rows.p384AddRefWith_congr"
  "Go.Gate.P384Rows.p384AddRefWith_eq_tail"
  "Go.Gate.P384Rows.p384CmovznzU64Ref_eq_cmov"
  "Go.Gate.P384Rows.p384MulRefWith_cmov"
  "Go.Gate.P384Rows.p384MulRefWith_congr"
  "Go.Gate.P384Rows.p384MulTail_congr"
  "Go.Gate.P384Rows.p384SubRefWith_congr"
  "Go.Gate.P384Rows.p384SubRefWith_eq_tail"
  "Go.Gate.P384Rows.row0_eq"
  "Go.Gate.P384Rows.row_eq"
  "Go.Gate.P384Rows.selectznz_eq"
  "Go.Gate.P384Rows.selectznz_refWith_cmov"
  "Go.Gate.P384Rows.square_eq"
  "Go.Gate.P384Rows.square_eq_mul"
  "Go.Gate.P384Rows.square_refWith_cmov"
  "Go.Gate.P384Rows.subTail_congr"
  "Go.Gate.P384Rows.sub_core"
  "Go.Gate.P384Rows.sub_eq"
  "Go.Gate.P384Rows.sub_refWith_cmov"
  "Go.Gate.P384Rows.tail_eq"
  "Go.Gate.P384Rows.vcons_lit5"
  "Go.Gate.P384Rows.vcons_lit6"
  "Go.Gate.P384Rows.vec6_eta"
  "Go.Gate.P384Rows.vhead_lit6"
  "Go.Gate.P384Rows.vhead_lit7"
  "Go.Gate.P384Rows.vtail_lit6"
  "Go.Gate.P384Rows.vtail_lit7"
  "Go.Gate.P384Rows.zeroV_six"
  "Go.Spec.c384.bLimbs_lt"
  "Go.Spec.c384.b_lt"
  "Go.Spec.c384.b_ok"
  "Go.Spec.c384.dec_modAdd"
  "Go.Spec.c384.dec_modSub"
  "Go.Spec.c384.dec_montMul"
  "Go.Spec.c384.dec_montSquare"
  "Go.Spec.c384.dec_one"
  "Go.Spec.c384.dec_zero"
  "Go.Spec.c384.oneLimbs_lt"
  "Go.Spec.c384.p_eq"
  "Go.Spec.c384.pv_eq"
  "Go.Spec.c384.rInv_ok"
  "Go.Spec.c384.val_p"
  "Go.Spec.c384.zeroLimbs_lt"
  # The P-224 field layer, as the P-384 one: fiat's P-224 rows are the generic
  # Montgomery rows (Gate/P224Rows.lean); the P-224 Element methods through
  # the evaluator (Gate/P224Eval.lean, kernel_rfl over four-limb literals) and
  # as the generic arithmetic (Gate/P224.lean); the P-224 Element methods from
  # any state (Gate/P224Any.lean: the fragment check and the canonical runs by
  # kernel_rfl, the stubs' soundness for the field and point programs); and
  # the curve record c224 (Spec/Curve.lean).
  "Go.Gate.P224.add_correct"
  "Go.Gate.P224.add_correct_alias"
  "Go.Gate.P224.add_run"
  "Go.Gate.P224.add_run_alias"
  "Go.Gate.P224.mul_correct"
  "Go.Gate.P224.mul_correct_alias"
  "Go.Gate.P224.mul_run"
  "Go.Gate.P224.mul_run_alias"
  "Go.Gate.P224.select_correct"
  "Go.Gate.P224.select_correct_alias"
  "Go.Gate.P224.select_run"
  "Go.Gate.P224.select_run_alias"
  "Go.Gate.P224.square_correct"
  "Go.Gate.P224.square_correct_alias"
  "Go.Gate.P224.square_run"
  "Go.Gate.P224.square_run_alias"
  "Go.Gate.P224.sub_correct"
  "Go.Gate.P224.sub_correct_alias"
  "Go.Gate.P224.sub_run"
  "Go.Gate.P224.sub_run_alias"
  "Go.Gate.P224Any.addK"
  "Go.Gate.P224Any.canon_add_ab"
  "Go.Gate.P224Any.canon_add_ab_lit"
  "Go.Gate.P224Any.canon_add_all"
  "Go.Gate.P224Any.canon_add_all_lit"
  "Go.Gate.P224Any.canon_add_distinct"
  "Go.Gate.P224Any.canon_add_distinct_lit"
  "Go.Gate.P224Any.canon_add_ea"
  "Go.Gate.P224Any.canon_add_ea_lit"
  "Go.Gate.P224Any.canon_add_eb"
  "Go.Gate.P224Any.canon_add_eb_lit"
  "Go.Gate.P224Any.canon_mul_ab"
  "Go.Gate.P224Any.canon_mul_ab_lit"
  "Go.Gate.P224Any.canon_mul_all"
  "Go.Gate.P224Any.canon_mul_all_lit"
  "Go.Gate.P224Any.canon_mul_distinct"
  "Go.Gate.P224Any.canon_mul_distinct_lit"
  "Go.Gate.P224Any.canon_mul_ea"
  "Go.Gate.P224Any.canon_mul_ea_lit"
  "Go.Gate.P224Any.canon_mul_eb"
  "Go.Gate.P224Any.canon_mul_eb_lit"
  "Go.Gate.P224Any.canon_select_ab"
  "Go.Gate.P224Any.canon_select_ab_lit"
  "Go.Gate.P224Any.canon_select_all"
  "Go.Gate.P224Any.canon_select_all_lit"
  "Go.Gate.P224Any.canon_select_distinct"
  "Go.Gate.P224Any.canon_select_distinct_lit"
  "Go.Gate.P224Any.canon_select_ea"
  "Go.Gate.P224Any.canon_select_ea_lit"
  "Go.Gate.P224Any.canon_select_eb"
  "Go.Gate.P224Any.canon_select_eb_lit"
  "Go.Gate.P224Any.canon_square_distinct"
  "Go.Gate.P224Any.canon_square_distinct_lit"
  "Go.Gate.P224Any.canon_square_ea"
  "Go.Gate.P224Any.canon_square_ea_lit"
  "Go.Gate.P224Any.canon_sub_ab"
  "Go.Gate.P224Any.canon_sub_ab_lit"
  "Go.Gate.P224Any.canon_sub_all"
  "Go.Gate.P224Any.canon_sub_all_lit"
  "Go.Gate.P224Any.canon_sub_distinct"
  "Go.Gate.P224Any.canon_sub_distinct_lit"
  "Go.Gate.P224Any.canon_sub_ea"
  "Go.Gate.P224Any.canon_sub_ea_lit"
  "Go.Gate.P224Any.canon_sub_eb"
  "Go.Gate.P224Any.canon_sub_eb_lit"
  "Go.Gate.P224Any.mulK"
  "Go.Gate.P224Any.p224ElemStubs_sound"
  "Go.Gate.P224Any.p224ElemStubs_sound_link"
  "Go.Gate.P224Any.p224PointFns_lookup_none_eq"
  "Go.Gate.P224Any.p224Prog_lookup"
  "Go.Gate.P224Any.p224_fragProg"
  "Go.Gate.P224Any.p224_fragProg_eq"
  "Go.Gate.P224Any.selectK"
  "Go.Gate.P224Any.squareK"
  "Go.Gate.P224Any.subK"
  "Go.Gate.P224Eval.eval_add"
  "Go.Gate.P224Eval.eval_add_alias"
  "Go.Gate.P224Eval.eval_add_alias_lit"
  "Go.Gate.P224Eval.eval_add_lit"
  "Go.Gate.P224Eval.eval_mul"
  "Go.Gate.P224Eval.eval_mul_alias"
  "Go.Gate.P224Eval.eval_mul_alias_lit"
  "Go.Gate.P224Eval.eval_mul_lit"
  "Go.Gate.P224Eval.eval_select"
  "Go.Gate.P224Eval.eval_select_alias"
  "Go.Gate.P224Eval.eval_select_alias_lit"
  "Go.Gate.P224Eval.eval_select_lit"
  "Go.Gate.P224Eval.eval_square"
  "Go.Gate.P224Eval.eval_square_alias"
  "Go.Gate.P224Eval.eval_square_alias_lit"
  "Go.Gate.P224Eval.eval_square_lit"
  "Go.Gate.P224Eval.eval_sub"
  "Go.Gate.P224Eval.eval_sub_alias"
  "Go.Gate.P224Eval.eval_sub_alias_lit"
  "Go.Gate.P224Eval.eval_sub_lit"
  "Go.Gate.P224Rows.addTail_congr"
  "Go.Gate.P224Rows.add_eq"
  "Go.Gate.P224Rows.add_refWith_cmov"
  "Go.Gate.P224Rows.mul_eq"
  "Go.Gate.P224Rows.p224AddRefWith_congr"
  "Go.Gate.P224Rows.p224AddRefWith_eq_tail"
  "Go.Gate.P224Rows.p224CmovznzU64Ref_eq_cmov"
  "Go.Gate.P224Rows.p224MulRefWith_cmov"
  "Go.Gate.P224Rows.p224MulRefWith_congr"
  "Go.Gate.P224Rows.p224MulTail_congr"
  "Go.Gate.P224Rows.p224SubRefWith_congr"
  "Go.Gate.P224Rows.p224SubRefWith_eq_tail"
  "Go.Gate.P224Rows.row0_eq"
  "Go.Gate.P224Rows.row_eq"
  "Go.Gate.P224Rows.selectznz_eq"
  "Go.Gate.P224Rows.selectznz_refWith_cmov"
  "Go.Gate.P224Rows.square_eq"
  "Go.Gate.P224Rows.square_eq_mul"
  "Go.Gate.P224Rows.square_refWith_cmov"
  "Go.Gate.P224Rows.subTail_congr"
  "Go.Gate.P224Rows.sub_core"
  "Go.Gate.P224Rows.sub_eq"
  "Go.Gate.P224Rows.sub_refWith_cmov"
  "Go.Gate.P224Rows.tail_eq"
  "Go.Spec.c224.bLimbs_lt"
  "Go.Spec.c224.b_lt"
  "Go.Spec.c224.b_ok"
  "Go.Spec.c224.dec_modAdd"
  "Go.Spec.c224.dec_modSub"
  "Go.Spec.c224.dec_montMul"
  "Go.Spec.c224.dec_montSquare"
  "Go.Spec.c224.dec_one"
  "Go.Spec.c224.dec_zero"
  "Go.Spec.c224.oneLimbs_lt"
  "Go.Spec.c224.p_eq"
  "Go.Spec.c224.pv_eq"
  "Go.Spec.c224.rInv_ok"
  "Go.Spec.c224.val_p"
  "Go.Spec.c224.zeroLimbs_lt"
  # The P-521 field layer: fiat's P-521 rows are the generic Montgomery
  # rows, Mul and Square included (Gate/P521Rows.lean); Add, Sub and Select
  # through the evaluator (Gate/P521Eval.lean, kernel_rfl over nine-limb
  # literals); Mul and Square through the evaluator, composed from the row
  # pieces and the tail (Gate/P521Eval.lean: the bodies from any state, the
  # calls answered by stubs shown sound from them, and kernel_rfl over the
  # method and the call frame only); all five as the generic arithmetic
  # (Gate/P521.lean); and the curve record c521 (Spec/Curve.lean).
  "Go.Gate.P521.add_correct"
  "Go.Gate.P521.add_correct_alias"
  "Go.Gate.P521.add_run"
  "Go.Gate.P521.add_run_alias"
  "Go.Gate.P521.mul_correct"
  "Go.Gate.P521.mul_correct_alias"
  "Go.Gate.P521.mul_run"
  "Go.Gate.P521.mul_run_alias"
  "Go.Gate.P521.select_correct"
  "Go.Gate.P521.select_correct_alias"
  "Go.Gate.P521.select_run"
  "Go.Gate.P521.select_run_alias"
  "Go.Gate.P521.square_correct"
  "Go.Gate.P521.square_correct_alias"
  "Go.Gate.P521.square_run"
  "Go.Gate.P521.square_run_alias"
  "Go.Gate.P521.sub_correct"
  "Go.Gate.P521.sub_correct_alias"
  "Go.Gate.P521.sub_run"
  "Go.Gate.P521.sub_run_alias"
  "Go.Gate.P521Eval.accOut_append"
  "Go.Gate.P521Eval.accOut_spec"
  "Go.Gate.P521Eval.chainStep"
  "Go.Gate.P521Eval.distinct_eq"
  "Go.Gate.P521Eval.evalExpr_ld"
  "Go.Gate.P521Eval.eval_add"
  "Go.Gate.P521Eval.eval_add_alias"
  "Go.Gate.P521Eval.eval_add_alias_lit"
  "Go.Gate.P521Eval.eval_add_lit"
  "Go.Gate.P521Eval.eval_mul"
  "Go.Gate.P521Eval.eval_mul_alias"
  "Go.Gate.P521Eval.eval_mul_alias_lit"
  "Go.Gate.P521Eval.eval_mul_lit"
  "Go.Gate.P521Eval.eval_select"
  "Go.Gate.P521Eval.eval_select_alias"
  "Go.Gate.P521Eval.eval_select_alias_lit"
  "Go.Gate.P521Eval.eval_select_lit"
  "Go.Gate.P521Eval.eval_square"
  "Go.Gate.P521Eval.eval_square_alias"
  "Go.Gate.P521Eval.eval_square_alias_lit"
  "Go.Gate.P521Eval.eval_square_lit"
  "Go.Gate.P521Eval.eval_sub"
  "Go.Gate.P521Eval.eval_sub_alias"
  "Go.Gate.P521Eval.eval_sub_alias_lit"
  "Go.Gate.P521Eval.eval_sub_lit"
  "Go.Gate.P521Eval.fieldStubs_sound"
  "Go.Gate.P521Eval.fieldStubs_sound_of"
  "Go.Gate.P521Eval.ldReads_of_read9"
  "Go.Gate.P521Eval.locOf_toValue"
  "Go.Gate.P521Eval.lookup_chain"
  "Go.Gate.P521Eval.lookup_none_of_lt"
  "Go.Gate.P521Eval.mulBody"
  "Go.Gate.P521Eval.mulCall"
  "Go.Gate.P521Eval.mulRow1_ok"
  "Go.Gate.P521Eval.mulRow1_spec"
  "Go.Gate.P521Eval.mulRow2_ok"
  "Go.Gate.P521Eval.mulRow2_spec"
  "Go.Gate.P521Eval.mulRow3_ok"
  "Go.Gate.P521Eval.mulRow3_spec"
  "Go.Gate.P521Eval.mulRow4_ok"
  "Go.Gate.P521Eval.mulRow4_spec"
  "Go.Gate.P521Eval.mulRow5_ok"
  "Go.Gate.P521Eval.mulRow5_spec"
  "Go.Gate.P521Eval.mulRow6_ok"
  "Go.Gate.P521Eval.mulRow6_spec"
  "Go.Gate.P521Eval.mulRow7_ok"
  "Go.Gate.P521Eval.mulRow7_spec"
  "Go.Gate.P521Eval.mulRow8_ok"
  "Go.Gate.P521Eval.mulRow8_spec"
  "Go.Gate.P521Eval.mulStub_sound"
  "Go.Gate.P521Eval.mulWrapAlias_lit"
  "Go.Gate.P521Eval.mulWrap_lit"
  "Go.Gate.P521Eval.notCur_of_notCurB"
  "Go.Gate.P521Eval.not_param"
  "Go.Gate.P521Eval.p521Prog_cmov"
  "Go.Gate.P521Eval.p521Prog_mul"
  "Go.Gate.P521Eval.p521Prog_square"
  "Go.Gate.P521Eval.params_num"
  "Go.Gate.P521Eval.params_num'"
  "Go.Gate.P521Eval.rangeOk_spec"
  "Go.Gate.P521Eval.row0Out_parts"
  "Go.Gate.P521Eval.row0_range"
  "Go.Gate.P521Eval.rowOk_spec"
  "Go.Gate.P521Eval.runElementAt_eq"
  "Go.Gate.P521Eval.runElement_eq2"
  "Go.Gate.P521Eval.runElement_eq3"
  "Go.Gate.P521Eval.sqRow0Out_parts"
  "Go.Gate.P521Eval.sqRow0_range"
  "Go.Gate.P521Eval.squareBody"
  "Go.Gate.P521Eval.squareCall"
  "Go.Gate.P521Eval.squareRow1_ok"
  "Go.Gate.P521Eval.squareRow1_spec"
  "Go.Gate.P521Eval.squareRow2_ok"
  "Go.Gate.P521Eval.squareRow2_spec"
  "Go.Gate.P521Eval.squareRow3_ok"
  "Go.Gate.P521Eval.squareRow3_spec"
  "Go.Gate.P521Eval.squareRow4_ok"
  "Go.Gate.P521Eval.squareRow4_spec"
  "Go.Gate.P521Eval.squareRow5_ok"
  "Go.Gate.P521Eval.squareRow5_spec"
  "Go.Gate.P521Eval.squareRow6_ok"
  "Go.Gate.P521Eval.squareRow6_spec"
  "Go.Gate.P521Eval.squareRow7_ok"
  "Go.Gate.P521Eval.squareRow7_spec"
  "Go.Gate.P521Eval.squareRow8_ok"
  "Go.Gate.P521Eval.squareRow8_spec"
  "Go.Gate.P521Eval.squareStub_sound"
  "Go.Gate.P521Eval.squareWrapAlias_lit"
  "Go.Gate.P521Eval.squareWrap_lit"
  "Go.Gate.P521Eval.tailStep"
  "Go.Gate.P521Eval.tail_ok"
  "Go.Gate.P521Eval.toList_words9"
  "Go.Gate.P521Eval.u64At_append_of_some"
  "Go.Gate.P521Eval.u64Of_eq"
  "Go.Gate.P521Eval.vec9_eq"
  "Go.Gate.P521Eval.writeLoc_extEnv"
  "Go.Gate.P521Eval.writeWords_extEnv"
  "Go.Gate.P521Rows.addTail_congr"
  "Go.Gate.P521Rows.add_eq"
  "Go.Gate.P521Rows.add_refWith_cmov"
  "Go.Gate.P521Rows.getElem_lit9_0"
  "Go.Gate.P521Rows.getElem_lit9_1"
  "Go.Gate.P521Rows.getElem_lit9_2"
  "Go.Gate.P521Rows.getElem_lit9_3"
  "Go.Gate.P521Rows.getElem_lit9_4"
  "Go.Gate.P521Rows.getElem_lit9_5"
  "Go.Gate.P521Rows.getElem_lit9_6"
  "Go.Gate.P521Rows.getElem_lit9_7"
  "Go.Gate.P521Rows.getElem_lit9_8"
  "Go.Gate.P521Rows.mul_eq"
  "Go.Gate.P521Rows.p521AddRefWith_congr"
  "Go.Gate.P521Rows.p521AddRefWith_eq_tail"
  "Go.Gate.P521Rows.p521CmovznzU64Ref_eq_cmov"
  "Go.Gate.P521Rows.p521MulRefWith_cmov"
  "Go.Gate.P521Rows.p521MulRefWith_congr"
  "Go.Gate.P521Rows.p521MulTail_congr"
  "Go.Gate.P521Rows.p521SubRefWith_congr"
  "Go.Gate.P521Rows.p521SubRefWith_eq_tail"
  "Go.Gate.P521Rows.row0_eq"
  "Go.Gate.P521Rows.row_eq"
  "Go.Gate.P521Rows.selectznz_eq"
  "Go.Gate.P521Rows.selectznz_refWith_cmov"
  "Go.Gate.P521Rows.square_eq"
  "Go.Gate.P521Rows.square_eq_mul"
  "Go.Gate.P521Rows.square_refWith_cmov"
  "Go.Gate.P521Rows.subTail_congr"
  "Go.Gate.P521Rows.sub_core"
  "Go.Gate.P521Rows.sub_eq"
  "Go.Gate.P521Rows.sub_refWith_cmov"
  "Go.Gate.P521Rows.tail_eq"
  "Go.Gate.P521Rows.vcons_lit7"
  "Go.Gate.P521Rows.vcons_lit8"
  "Go.Gate.P521Rows.vcons_lit9"
  "Go.Gate.P521Rows.vec9_eta"
  "Go.Gate.P521Rows.vhead_lit10"
  "Go.Gate.P521Rows.vhead_lit8"
  "Go.Gate.P521Rows.vhead_lit9"
  "Go.Gate.P521Rows.vtail_lit10"
  "Go.Gate.P521Rows.vtail_lit8"
  "Go.Gate.P521Rows.vtail_lit9"
  "Go.Gate.P521Rows.zeroV_nine"
  "Go.Spec.c521.bLimbs_lt"
  "Go.Spec.c521.b_lt"
  "Go.Spec.c521.b_ok"
  "Go.Spec.c521.dec_modAdd"
  "Go.Spec.c521.dec_modSub"
  "Go.Spec.c521.dec_montMul"
  "Go.Spec.c521.dec_montSquare"
  "Go.Spec.c521.dec_one"
  "Go.Spec.c521.dec_zero"
  "Go.Spec.c521.oneLimbs_lt"
  "Go.Spec.c521.p_eq"
  "Go.Spec.c521.pv_eq"
  "Go.Spec.c521.rInv_ok"
  "Go.Spec.c521.val_p"
  "Go.Spec.c521.zeroLimbs_lt"
  # Straight-line statement lists (Compose/Seq.lean): two lists in sequence,
  # and the frame lemma, a block of fresh declarations run from any state
  # that agrees on the expressions it reads (words read through pointers
  # included). A long function's translation one piece at a time
  # (Compose/LowerSplit.lean). P-521's Mul and Square bodies, row by row
  # (Gate/P521MulRows.lean): each row by kernel_rfl from a small state,
  # then from any state by the frame lemma, as montRow at P-521; the tail
  # (the final subtraction, the masked moves and the stores) proved
  # directly from any state (tailAny, squareTailAny); and each body is
  # exactly those pieces (Gate/P521BodySplit.lean).
  "Go.Compose.blockOver_straightLine"
  "Go.Compose.define_eq"
  "Go.Compose.evalExpr_load_extEnv"
  "Go.Compose.evalExpr_over"
  "Go.Compose.evalExpr_var_extEnv"
  "Go.Compose.evalRhs_of_exprOver"
  "Go.Compose.evalStmtList_append"
  "Go.Compose.evalStmtList_over"
  "Go.Compose.evalStmt_over"
  "Go.Compose.extEnv_nil"
  "Go.Compose.fstmts_chain"
  "Go.Compose.keysIn_cons"
  "Go.Compose.keysIn_of_map_eq"
  "Go.Compose.leafKey_eq_some"
  "Go.Compose.leafKey_inj"
  "Go.Compose.lookup_append_of_none_left"
  "Go.Compose.lookup_append_of_none_right"
  "Go.Compose.lookup_eq_none_of_not_mem"
  "Go.Compose.lookup_none_of_keysIn"
  "Go.Compose.lowerFnOrEmpty_of"
  "Go.Compose.lowerFn_of"
  "Go.Compose.mem_of_readIn"
  "Go.Compose.seq_append_left"
  "Go.Compose.stmtOver_straight"
  "Go.Compose.straightLine_frame"
  "Go.Compose.tgtEnv_append"
  "Go.Compose.tgtEnv_keys"
  "Go.Compose.tgt_resolve_write"
  "Go.Compose.tuple_eq"
  "Go.Compose.u64Args_congr"
  "Go.Compose.updVar_append"
  "Go.Compose.updVar_eq_none"
  "Go.Compose.updVar_keys"
  "Go.Compose.varDecl_eq"
  "Go.Gate.P521BodySplit.mulLow0"
  "Go.Gate.P521BodySplit.mulLow1"
  "Go.Gate.P521BodySplit.mulLow2"
  "Go.Gate.P521BodySplit.mulLow3"
  "Go.Gate.P521BodySplit.mulLow4"
  "Go.Gate.P521BodySplit.mulLow5"
  "Go.Gate.P521BodySplit.mulLow6"
  "Go.Gate.P521BodySplit.mulLow7"
  "Go.Gate.P521BodySplit.mulLow8"
  "Go.Gate.P521BodySplit.mulLow9"
  "Go.Gate.P521BodySplit.p521MulFn_def"
  "Go.Gate.P521BodySplit.p521MulFn_eq"
  "Go.Gate.P521BodySplit.p521MulSurface_split"
  "Go.Gate.P521BodySplit.p521Mul_body_split"
  "Go.Gate.P521BodySplit.p521Mul_fstmts"
  "Go.Gate.P521BodySplit.p521Mul_lowerFn"
  "Go.Gate.P521BodySplit.p521Mul_params"
  "Go.Gate.P521BodySplit.p521Mul_promote"
  "Go.Gate.P521BodySplit.p521Mul_shadow"
  "Go.Gate.P521BodySplit.p521SquareFn_def"
  "Go.Gate.P521BodySplit.p521SquareFn_eq"
  "Go.Gate.P521BodySplit.p521SquareSurface_split"
  "Go.Gate.P521BodySplit.p521Square_body_split"
  "Go.Gate.P521BodySplit.p521Square_fstmts"
  "Go.Gate.P521BodySplit.p521Square_lowerFn"
  "Go.Gate.P521BodySplit.p521Square_params"
  "Go.Gate.P521BodySplit.p521Square_promote"
  "Go.Gate.P521BodySplit.p521Square_shadow"
  "Go.Gate.P521BodySplit.squareLow0"
  "Go.Gate.P521BodySplit.squareLow1"
  "Go.Gate.P521BodySplit.squareLow2"
  "Go.Gate.P521BodySplit.squareLow3"
  "Go.Gate.P521BodySplit.squareLow4"
  "Go.Gate.P521BodySplit.squareLow5"
  "Go.Gate.P521BodySplit.squareLow6"
  "Go.Gate.P521BodySplit.squareLow7"
  "Go.Gate.P521BodySplit.squareLow8"
  "Go.Gate.P521BodySplit.squareLow9"
  "Go.Gate.P521MulRows.cmovFn_eq"
  "Go.Gate.P521MulRows.cmov_pair"
  "Go.Gate.P521MulRows.extEnv_env"
  "Go.Gate.P521MulRows.extEnv_extEnv"
  "Go.Gate.P521MulRows.mulRow0"
  "Go.Gate.P521MulRows.mulRow0_lit"
  "Go.Gate.P521MulRows.mulRow1"
  "Go.Gate.P521MulRows.mulRow1_lit"
  "Go.Gate.P521MulRows.mulRow2"
  "Go.Gate.P521MulRows.mulRow2_lit"
  "Go.Gate.P521MulRows.mulRow3"
  "Go.Gate.P521MulRows.mulRow3_lit"
  "Go.Gate.P521MulRows.mulRow4"
  "Go.Gate.P521MulRows.mulRow4_lit"
  "Go.Gate.P521MulRows.mulRow5"
  "Go.Gate.P521MulRows.mulRow5_lit"
  "Go.Gate.P521MulRows.mulRow6"
  "Go.Gate.P521MulRows.mulRow6_lit"
  "Go.Gate.P521MulRows.mulRow7"
  "Go.Gate.P521MulRows.mulRow7_lit"
  "Go.Gate.P521MulRows.mulRow8"
  "Go.Gate.P521MulRows.mulRow8_lit"
  "Go.Gate.P521MulRows.notCur_of_flen"
  "Go.Gate.P521MulRows.notCur_push"
  "Go.Gate.P521MulRows.out1_not_tailSubDecls"
  "Go.Gate.P521MulRows.row0Decls_fresh_small"
  "Go.Gate.P521MulRows.row0Out_append"
  "Go.Gate.P521MulRows.row0Out_names"
  "Go.Gate.P521MulRows.row0Reads_fst"
  "Go.Gate.P521MulRows.row0State_reads"
  "Go.Gate.P521MulRows.row0_blockOver"
  "Go.Gate.P521MulRows.row1Decls_fresh_small"
  "Go.Gate.P521MulRows.row1Out_append"
  "Go.Gate.P521MulRows.row1Out_names"
  "Go.Gate.P521MulRows.row1Reads_fst"
  "Go.Gate.P521MulRows.row1State_reads"
  "Go.Gate.P521MulRows.row1_blockOver"
  "Go.Gate.P521MulRows.row2Decls_fresh_small"
  "Go.Gate.P521MulRows.row2Out_append"
  "Go.Gate.P521MulRows.row2Out_names"
  "Go.Gate.P521MulRows.row2Reads_fst"
  "Go.Gate.P521MulRows.row2State_reads"
  "Go.Gate.P521MulRows.row2_blockOver"
  "Go.Gate.P521MulRows.row3Decls_fresh_small"
  "Go.Gate.P521MulRows.row3Out_append"
  "Go.Gate.P521MulRows.row3Out_names"
  "Go.Gate.P521MulRows.row3Reads_fst"
  "Go.Gate.P521MulRows.row3State_reads"
  "Go.Gate.P521MulRows.row3_blockOver"
  "Go.Gate.P521MulRows.row4Decls_fresh_small"
  "Go.Gate.P521MulRows.row4Out_append"
  "Go.Gate.P521MulRows.row4Out_names"
  "Go.Gate.P521MulRows.row4Reads_fst"
  "Go.Gate.P521MulRows.row4State_reads"
  "Go.Gate.P521MulRows.row4_blockOver"
  "Go.Gate.P521MulRows.row5Decls_fresh_small"
  "Go.Gate.P521MulRows.row5Out_append"
  "Go.Gate.P521MulRows.row5Out_names"
  "Go.Gate.P521MulRows.row5Reads_fst"
  "Go.Gate.P521MulRows.row5State_reads"
  "Go.Gate.P521MulRows.row5_blockOver"
  "Go.Gate.P521MulRows.row6Decls_fresh_small"
  "Go.Gate.P521MulRows.row6Out_append"
  "Go.Gate.P521MulRows.row6Out_names"
  "Go.Gate.P521MulRows.row6Reads_fst"
  "Go.Gate.P521MulRows.row6State_reads"
  "Go.Gate.P521MulRows.row6_blockOver"
  "Go.Gate.P521MulRows.row7Decls_fresh_small"
  "Go.Gate.P521MulRows.row7Out_append"
  "Go.Gate.P521MulRows.row7Out_names"
  "Go.Gate.P521MulRows.row7Reads_fst"
  "Go.Gate.P521MulRows.row7State_reads"
  "Go.Gate.P521MulRows.row7_blockOver"
  "Go.Gate.P521MulRows.row8Decls_fresh_small"
  "Go.Gate.P521MulRows.row8Out_append"
  "Go.Gate.P521MulRows.row8Out_names"
  "Go.Gate.P521MulRows.row8Reads_fst"
  "Go.Gate.P521MulRows.row8State_reads"
  "Go.Gate.P521MulRows.row8_blockOver"
  "Go.Gate.P521MulRows.sqRow0Decls_fresh_small"
  "Go.Gate.P521MulRows.sqRow0Out_append"
  "Go.Gate.P521MulRows.sqRow0Out_names"
  "Go.Gate.P521MulRows.sqRow0Reads_fst"
  "Go.Gate.P521MulRows.sqRow0State_reads"
  "Go.Gate.P521MulRows.sqRow0_blockOver"
  "Go.Gate.P521MulRows.sqRow1Decls_fresh_small"
  "Go.Gate.P521MulRows.sqRow1Out_append"
  "Go.Gate.P521MulRows.sqRow1Out_names"
  "Go.Gate.P521MulRows.sqRow1Reads_fst"
  "Go.Gate.P521MulRows.sqRow1State_reads"
  "Go.Gate.P521MulRows.sqRow1_blockOver"
  "Go.Gate.P521MulRows.sqRow2Decls_fresh_small"
  "Go.Gate.P521MulRows.sqRow2Out_append"
  "Go.Gate.P521MulRows.sqRow2Out_names"
  "Go.Gate.P521MulRows.sqRow2Reads_fst"
  "Go.Gate.P521MulRows.sqRow2State_reads"
  "Go.Gate.P521MulRows.sqRow2_blockOver"
  "Go.Gate.P521MulRows.sqRow3Decls_fresh_small"
  "Go.Gate.P521MulRows.sqRow3Out_append"
  "Go.Gate.P521MulRows.sqRow3Out_names"
  "Go.Gate.P521MulRows.sqRow3Reads_fst"
  "Go.Gate.P521MulRows.sqRow3State_reads"
  "Go.Gate.P521MulRows.sqRow3_blockOver"
  "Go.Gate.P521MulRows.sqRow4Decls_fresh_small"
  "Go.Gate.P521MulRows.sqRow4Out_append"
  "Go.Gate.P521MulRows.sqRow4Out_names"
  "Go.Gate.P521MulRows.sqRow4Reads_fst"
  "Go.Gate.P521MulRows.sqRow4State_reads"
  "Go.Gate.P521MulRows.sqRow4_blockOver"
  "Go.Gate.P521MulRows.sqRow5Decls_fresh_small"
  "Go.Gate.P521MulRows.sqRow5Out_append"
  "Go.Gate.P521MulRows.sqRow5Out_names"
  "Go.Gate.P521MulRows.sqRow5Reads_fst"
  "Go.Gate.P521MulRows.sqRow5State_reads"
  "Go.Gate.P521MulRows.sqRow5_blockOver"
  "Go.Gate.P521MulRows.sqRow6Decls_fresh_small"
  "Go.Gate.P521MulRows.sqRow6Out_append"
  "Go.Gate.P521MulRows.sqRow6Out_names"
  "Go.Gate.P521MulRows.sqRow6Reads_fst"
  "Go.Gate.P521MulRows.sqRow6State_reads"
  "Go.Gate.P521MulRows.sqRow6_blockOver"
  "Go.Gate.P521MulRows.sqRow7Decls_fresh_small"
  "Go.Gate.P521MulRows.sqRow7Out_append"
  "Go.Gate.P521MulRows.sqRow7Out_names"
  "Go.Gate.P521MulRows.sqRow7Reads_fst"
  "Go.Gate.P521MulRows.sqRow7State_reads"
  "Go.Gate.P521MulRows.sqRow7_blockOver"
  "Go.Gate.P521MulRows.sqRow8Decls_fresh_small"
  "Go.Gate.P521MulRows.sqRow8Out_append"
  "Go.Gate.P521MulRows.sqRow8Out_names"
  "Go.Gate.P521MulRows.sqRow8Reads_fst"
  "Go.Gate.P521MulRows.sqRow8State_reads"
  "Go.Gate.P521MulRows.sqRow8_blockOver"
  "Go.Gate.P521MulRows.squareRow0"
  "Go.Gate.P521MulRows.squareRow0_lit"
  "Go.Gate.P521MulRows.squareRow1"
  "Go.Gate.P521MulRows.squareRow1_lit"
  "Go.Gate.P521MulRows.squareRow2"
  "Go.Gate.P521MulRows.squareRow2_lit"
  "Go.Gate.P521MulRows.squareRow3"
  "Go.Gate.P521MulRows.squareRow3_lit"
  "Go.Gate.P521MulRows.squareRow4"
  "Go.Gate.P521MulRows.squareRow4_lit"
  "Go.Gate.P521MulRows.squareRow5"
  "Go.Gate.P521MulRows.squareRow5_lit"
  "Go.Gate.P521MulRows.squareRow6"
  "Go.Gate.P521MulRows.squareRow6_lit"
  "Go.Gate.P521MulRows.squareRow7"
  "Go.Gate.P521MulRows.squareRow7_lit"
  "Go.Gate.P521MulRows.squareRow8"
  "Go.Gate.P521MulRows.squareRow8_lit"
  "Go.Gate.P521MulRows.squareTailAny"
  "Go.Gate.P521MulRows.squareTail_eq_mul"
  "Go.Gate.P521MulRows.stores_run"
  "Go.Gate.P521MulRows.tailAny"
  "Go.Gate.P521MulRows.tailRef_eq"
  "Go.Gate.P521MulRows.tailSub"
  "Go.Gate.P521MulRows.tailSubDecls_fresh_small"
  "Go.Gate.P521MulRows.tailSubOut_append"
  "Go.Gate.P521MulRows.tailSubOut_names"
  "Go.Gate.P521MulRows.tailSubOut_spec"
  "Go.Gate.P521MulRows.tailSubReads_fst"
  "Go.Gate.P521MulRows.tailSubState_reads"
  "Go.Gate.P521MulRows.tailSub_blockOver"
  "Go.Gate.P521MulRows.tailSub_lit"
  "Go.Gate.P521MulRows.tailWords_eq"
  "Go.Gate.P521MulRows.tail_decls"
  "Go.Gate.P521MulRows.tail_move_ne0"
  "Go.Gate.P521MulRows.tail_move_ne1"
  "Go.Gate.P521MulRows.tail_move_ne2"
  "Go.Gate.P521MulRows.tail_move_ne3"
  "Go.Gate.P521MulRows.tail_move_ne4"
  "Go.Gate.P521MulRows.tail_move_ne5"
  "Go.Gate.P521MulRows.tail_move_ne6"
  "Go.Gate.P521MulRows.tail_move_ne7"
  "Go.Gate.P521MulRows.tail_move_ne8"
  "Go.Gate.P521MulRows.tail_parts"
  "Go.Gate.P521MulRows.u64At_lookup"
  "Go.Gate.P521MulRows.writeLoc_env"
  # The P-521 Element methods from any state (Gate/P521Any.lean): the fragment
  # check, with p521Mul and p521Square checked on their pieces; the canonical
  # runs, Add, Sub and Select by kernel_rfl over nine-limb literals and Mul and
  # Square composed (kernel_rfl over the method with the fiat callee answered
  # by a stub, for every result function, and the stub sound for the linked
  # program by the body theorems); the stubs' soundness for the field and
  # point programs.
  "Go.Gate.P521Any.addK"
  "Go.Gate.P521Any.canon_add_ab"
  "Go.Gate.P521Any.canon_add_ab_lit"
  "Go.Gate.P521Any.canon_add_all"
  "Go.Gate.P521Any.canon_add_all_lit"
  "Go.Gate.P521Any.canon_add_distinct"
  "Go.Gate.P521Any.canon_add_distinct_lit"
  "Go.Gate.P521Any.canon_add_ea"
  "Go.Gate.P521Any.canon_add_ea_lit"
  "Go.Gate.P521Any.canon_add_eb"
  "Go.Gate.P521Any.canon_add_eb_lit"
  "Go.Gate.P521Any.canon_mul_ab"
  "Go.Gate.P521Any.canon_mul_ab_lit"
  "Go.Gate.P521Any.canon_mul_ab_wrap"
  "Go.Gate.P521Any.canon_mul_all"
  "Go.Gate.P521Any.canon_mul_all_lit"
  "Go.Gate.P521Any.canon_mul_all_wrap"
  "Go.Gate.P521Any.canon_mul_distinct"
  "Go.Gate.P521Any.canon_mul_distinct_lit"
  "Go.Gate.P521Any.canon_mul_distinct_wrap"
  "Go.Gate.P521Any.canon_mul_ea"
  "Go.Gate.P521Any.canon_mul_ea_lit"
  "Go.Gate.P521Any.canon_mul_ea_wrap"
  "Go.Gate.P521Any.canon_mul_eb"
  "Go.Gate.P521Any.canon_mul_eb_lit"
  "Go.Gate.P521Any.canon_mul_eb_wrap"
  "Go.Gate.P521Any.canon_select_ab"
  "Go.Gate.P521Any.canon_select_ab_lit"
  "Go.Gate.P521Any.canon_select_all"
  "Go.Gate.P521Any.canon_select_all_lit"
  "Go.Gate.P521Any.canon_select_distinct"
  "Go.Gate.P521Any.canon_select_distinct_lit"
  "Go.Gate.P521Any.canon_select_ea"
  "Go.Gate.P521Any.canon_select_ea_lit"
  "Go.Gate.P521Any.canon_select_eb"
  "Go.Gate.P521Any.canon_select_eb_lit"
  "Go.Gate.P521Any.canon_square_distinct"
  "Go.Gate.P521Any.canon_square_distinct_lit"
  "Go.Gate.P521Any.canon_square_distinct_wrap"
  "Go.Gate.P521Any.canon_square_ea"
  "Go.Gate.P521Any.canon_square_ea_lit"
  "Go.Gate.P521Any.canon_square_ea_wrap"
  "Go.Gate.P521Any.canon_sub_ab"
  "Go.Gate.P521Any.canon_sub_ab_lit"
  "Go.Gate.P521Any.canon_sub_all"
  "Go.Gate.P521Any.canon_sub_all_lit"
  "Go.Gate.P521Any.canon_sub_distinct"
  "Go.Gate.P521Any.canon_sub_distinct_lit"
  "Go.Gate.P521Any.canon_sub_ea"
  "Go.Gate.P521Any.canon_sub_ea_lit"
  "Go.Gate.P521Any.canon_sub_eb"
  "Go.Gate.P521Any.canon_sub_eb_lit"
  "Go.Gate.P521Any.fieldStubs_sound_link"
  "Go.Gate.P521Any.mulK"
  "Go.Gate.P521Any.mulPieces_frag"
  "Go.Gate.P521Any.p521ElemStubs_sound"
  "Go.Gate.P521Any.p521ElemStubs_sound_link"
  "Go.Gate.P521Any.p521LinkProg_cmov"
  "Go.Gate.P521Any.p521LinkProg_mul"
  "Go.Gate.P521Any.p521LinkProg_square"
  "Go.Gate.P521Any.p521PointFns_lookup_none_eq"
  "Go.Gate.P521Any.p521Prog_lookup"
  "Go.Gate.P521Any.p521_fragProg"
  "Go.Gate.P521Any.p521_fragProg_eq"
  "Go.Gate.P521Any.p521_frag_mul"
  "Go.Gate.P521Any.p521_frag_rest"
  "Go.Gate.P521Any.p521_frag_square"
  "Go.Gate.P521Any.selectK"
  "Go.Gate.P521Any.squareK"
  "Go.Gate.P521Any.squarePieces_frag"
  "Go.Gate.P521Any.subK"
  # The P-224 and P-384 point functions (Gate/P224Points.lean,
  # Gate/P384Points.lean): one kernel_rfl per function with the field
  # operations abstract, run on points of pointers; the harness lemmas for
  # points of pointers (Gate/PtrPoints.lean) and the curve-independent runs
  # (Gate/PointRun.lean); P-256's aliased Select; and decoding of the algorithms
  # on limbs for any curve, with each curve's field operations (Spec/Decode.lean).
  "Go.Gate.P224Points.addL_dec"
  "Go.Gate.P224Points.add_alias"
  "Go.Gate.P224Points.add_alias_left"
  "Go.Gate.P224Points.add_alias_left_lit"
  "Go.Gate.P224Points.add_alias_left_obs"
  "Go.Gate.P224Points.add_alias_left_run"
  "Go.Gate.P224Points.add_alias_lit"
  "Go.Gate.P224Points.add_alias_obs"
  "Go.Gate.P224Points.add_alias_run"
  "Go.Gate.P224Points.add_correct"
  "Go.Gate.P224Points.add_lit"
  "Go.Gate.P224Points.add_obs"
  "Go.Gate.P224Points.add_run"
  "Go.Gate.P224Points.doubleL_dec"
  "Go.Gate.P224Points.double_alias"
  "Go.Gate.P224Points.double_alias_lit"
  "Go.Gate.P224Points.double_alias_obs"
  "Go.Gate.P224Points.double_alias_run"
  "Go.Gate.P224Points.double_correct"
  "Go.Gate.P224Points.double_lit"
  "Go.Gate.P224Points.double_obs"
  "Go.Gate.P224Points.double_run"
  "Go.Gate.P224Points.eta1_eq"
  "Go.Gate.P224Points.eta2_eq"
  "Go.Gate.P224Points.eta4_eq"
  "Go.Gate.P224Points.etaP_eq"
  "Go.Gate.P224Points.p224ElemStubs_eq"
  "Go.Gate.P224Points.p224Vars_vals"
  "Go.Gate.P224Points.select0_lit"
  "Go.Gate.P224Points.select1_lit"
  "Go.Gate.P224Points.select_correct"
  "Go.Gate.P224Points.select_obs"
  "Go.Gate.P224Points.select_run"
  "Go.Gate.P384Points.addL_dec"
  "Go.Gate.P384Points.add_alias"
  "Go.Gate.P384Points.add_alias_left"
  "Go.Gate.P384Points.add_alias_left_lit"
  "Go.Gate.P384Points.add_alias_left_obs"
  "Go.Gate.P384Points.add_alias_left_run"
  "Go.Gate.P384Points.add_alias_lit"
  "Go.Gate.P384Points.add_alias_obs"
  "Go.Gate.P384Points.add_alias_run"
  "Go.Gate.P384Points.add_correct"
  "Go.Gate.P384Points.add_lit"
  "Go.Gate.P384Points.add_obs"
  "Go.Gate.P384Points.add_run"
  "Go.Gate.P384Points.doubleL_dec"
  "Go.Gate.P384Points.double_alias"
  "Go.Gate.P384Points.double_alias_lit"
  "Go.Gate.P384Points.double_alias_obs"
  "Go.Gate.P384Points.double_alias_run"
  "Go.Gate.P384Points.double_correct"
  "Go.Gate.P384Points.double_lit"
  "Go.Gate.P384Points.double_obs"
  "Go.Gate.P384Points.double_run"
  "Go.Gate.P384Points.eta1_eq"
  "Go.Gate.P384Points.eta2_eq"
  "Go.Gate.P384Points.eta6_eq"
  "Go.Gate.P384Points.etaP_eq"
  "Go.Gate.P384Points.p384ElemStubs_eq"
  "Go.Gate.P384Points.p384Vars_vals"
  "Go.Gate.P384Points.select0_lit"
  "Go.Gate.P384Points.select1_lit"
  "Go.Gate.P384Points.select_correct"
  "Go.Gate.P384Points.select_obs"
  "Go.Gate.P384Points.select_run"
  "Go.Gate.PtrPoints.layoutOps_lay"
  "Go.Gate.PtrPoints.nCallP_of_obs"
  "Go.Gate.PtrPoints.ptrLayout_map"
  "Go.Gate.PtrPoints.ptrsKept_of_take"
  "Go.Spec.Curve.FieldOk.add"
  "Go.Spec.Curve.FieldOk.mul"
  "Go.Spec.Curve.FieldOk.sq"
  "Go.Spec.Curve.FieldOk.sub"
  "Go.Spec.Curve.addMixedWith_dec"
  "Go.Spec.Curve.addWith_dec"
  "Go.Spec.Curve.doubleWith_dec"
  "Go.Spec.c224.fieldOk"
  "Go.Spec.c256.fieldOk"
  "Go.Spec.c384.fieldOk"
  "Go.Spec.c521.fieldOk"
  "Go.Gate.P224Points.add_alias_right"
  "Go.Gate.P224Points.add_alias_right_lit"
  "Go.Gate.P224Points.add_alias_right_obs"
  "Go.Gate.P224Points.add_alias_right_run"
  "Go.Gate.P224Points.select_alias"
  "Go.Gate.P224Points.select_alias0_lit"
  "Go.Gate.P224Points.select_alias1_lit"
  "Go.Gate.P224Points.select_alias_obs"
  "Go.Gate.P224Points.select_alias_run"
  "Go.Gate.P256Points.select_alias"
  "Go.Gate.P256Points.select_alias0_lit"
  "Go.Gate.P256Points.select_alias1_lit"
  "Go.Gate.P256Points.select_alias_obs"
  "Go.Gate.P256Points.select_alias_run"
  "Go.Gate.P256Points.viewOf_ptP"
  "Go.Gate.P384Points.add_alias_right"
  "Go.Gate.P384Points.add_alias_right_lit"
  "Go.Gate.P384Points.add_alias_right_obs"
  "Go.Gate.P384Points.add_alias_right_run"
  "Go.Gate.P384Points.select_alias"
  "Go.Gate.P384Points.select_alias0_lit"
  "Go.Gate.P384Points.select_alias1_lit"
  "Go.Gate.P384Points.select_alias_obs"
  "Go.Gate.P384Points.select_alias_run"
  # The P-521 point functions (Gate/P521Points.lean), as P-384's: one
  # kernel_rfl per function with the field operations abstract.
  "Go.Gate.P521Points.addL_dec"
  "Go.Gate.P521Points.add_alias"
  "Go.Gate.P521Points.add_alias_left"
  "Go.Gate.P521Points.add_alias_left_lit"
  "Go.Gate.P521Points.add_alias_left_obs"
  "Go.Gate.P521Points.add_alias_left_run"
  "Go.Gate.P521Points.add_alias_lit"
  "Go.Gate.P521Points.add_alias_obs"
  "Go.Gate.P521Points.add_alias_right"
  "Go.Gate.P521Points.add_alias_right_lit"
  "Go.Gate.P521Points.add_alias_right_obs"
  "Go.Gate.P521Points.add_alias_right_run"
  "Go.Gate.P521Points.add_alias_run"
  "Go.Gate.P521Points.add_correct"
  "Go.Gate.P521Points.add_lit"
  "Go.Gate.P521Points.add_obs"
  "Go.Gate.P521Points.add_run"
  "Go.Gate.P521Points.doubleL_dec"
  "Go.Gate.P521Points.double_alias"
  "Go.Gate.P521Points.double_alias_lit"
  "Go.Gate.P521Points.double_alias_obs"
  "Go.Gate.P521Points.double_alias_run"
  "Go.Gate.P521Points.double_correct"
  "Go.Gate.P521Points.double_lit"
  "Go.Gate.P521Points.double_obs"
  "Go.Gate.P521Points.double_run"
  "Go.Gate.P521Points.eta1_eq"
  "Go.Gate.P521Points.eta2_eq"
  "Go.Gate.P521Points.eta9_eq"
  "Go.Gate.P521Points.etaP_eq"
  "Go.Gate.P521Points.p521ElemStubs_eq"
  "Go.Gate.P521Points.p521Vars_vals"
  "Go.Gate.P521Points.select0_lit"
  "Go.Gate.P521Points.select1_lit"
  "Go.Gate.P521Points.select_alias"
  "Go.Gate.P521Points.select_alias0_lit"
  "Go.Gate.P521Points.select_alias1_lit"
  "Go.Gate.P521Points.select_alias_obs"
  "Go.Gate.P521Points.select_alias_run"
  "Go.Gate.P521Points.select_correct"
  "Go.Gate.P521Points.select_obs"
  "Go.Gate.P521Points.select_run"
  "Go.Gate.PointRun.runNistec_eq_S"
  "Go.Gate.PointRun.runProg_eq_S"
  "Go.Gate.PointRun.selP_one"
  "Go.Gate.PointRun.selP_zero"
  # The P-256 point functions from any state (Gate/P256PointAny.lean): the
  # fragment check on the literal callee list, the canonical runs over a free
  # store and free globals with the cells each run makes (kernel_rfl with the
  # field operations abstract, then the program's run), each function's
  # PointCanon, and the soundness of the six P-256 point stubs.
  "Go.Gate.P256PointAny.p256_fragPtProg_eq"
  "Go.Gate.P256PointAny.p256_fragPtProg"
  "Go.Gate.P256PointAny.add_canon"
  "Go.Gate.P256PointAny.add_canon_lit"
  "Go.Gate.P256PointAny.add_alias_canon"
  "Go.Gate.P256PointAny.add_alias_canon_lit"
  "Go.Gate.P256PointAny.add_alias_left_canon"
  "Go.Gate.P256PointAny.add_alias_left_canon_lit"
  "Go.Gate.P256PointAny.double_canon"
  "Go.Gate.P256PointAny.double_canon_lit"
  "Go.Gate.P256PointAny.double_alias_canon"
  "Go.Gate.P256PointAny.double_alias_canon_lit"
  "Go.Gate.P256PointAny.select_canon"
  "Go.Gate.P256PointAny.select0_canon_lit"
  "Go.Gate.P256PointAny.select1_canon_lit"
  "Go.Gate.P256PointAny.select_alias_canon"
  "Go.Gate.P256PointAny.select_alias0_canon_lit"
  "Go.Gate.P256PointAny.select_alias1_canon_lit"
  "Go.Gate.P256PointAny.negate_canon"
  "Go.Gate.P256PointAny.negate0_canon_lit"
  "Go.Gate.P256PointAny.negate1_canon_lit"
  "Go.Gate.P256PointAny.projective_canon"
  "Go.Gate.P256PointAny.projective_canon_lit"
  "Go.Gate.P256PointAny.addAffine_canon"
  "Go.Gate.P256PointAny.addAffine0_canon_lit"
  "Go.Gate.P256PointAny.addAffine1_canon_lit"
  "Go.Gate.P256PointAny.addAffine_alias_canon"
  "Go.Gate.P256PointAny.addAffine_alias0_canon_lit"
  "Go.Gate.P256PointAny.addAffine_alias1_canon_lit"
  "Go.Gate.P256PointAny.ops1"
  "Go.Gate.P256PointAny.ops2"
  "Go.Gate.P256PointAny.ops3"
  "Go.Gate.P256PointAny.pcAdd"
  "Go.Gate.P256PointAny.pcDouble"
  "Go.Gate.P256PointAny.pcSelect"
  "Go.Gate.P256PointAny.pcAddAffine"
  "Go.Gate.P256PointAny.pcNegate"
  "Go.Gate.P256PointAny.pcProjective"
  "Go.Gate.P256PointAny.p256PointStubs_sound"
  "Go.Gate.P256PointAny.p256AllStubs_sound"
  # The P-224 point functions from any state (Gate/P224PointAny.lean): the
  # fragment check on the literal callee list in five parts, the canonical
  # runs over a free store and free globals with the cells each run makes
  # (kernel_rfl with the field operations abstract, then the program's run),
  # each function's PointCanon, and the soundness of the three P-224 point
  # stubs.
  "Go.Gate.P224PointAny.p224_fragPt_points"
  "Go.Gate.P224PointAny.p224_fragPt_mul"
  "Go.Gate.P224PointAny.p224_fragPt_addSub"
  "Go.Gate.P224PointAny.p224_fragPt_square"
  "Go.Gate.P224PointAny.p224_fragPt_select"
  "Go.Gate.P224PointAny.p224_fragPtProg"
  "Go.Gate.P224PointAny.add_canon_lit"
  "Go.Gate.P224PointAny.add_canon"
  "Go.Gate.P224PointAny.add_alias_canon_lit"
  "Go.Gate.P224PointAny.add_alias_canon"
  "Go.Gate.P224PointAny.add_alias_left_canon_lit"
  "Go.Gate.P224PointAny.add_alias_left_canon"
  "Go.Gate.P224PointAny.add_alias_right_canon_lit"
  "Go.Gate.P224PointAny.add_alias_right_canon"
  "Go.Gate.P224PointAny.double_canon_lit"
  "Go.Gate.P224PointAny.double_canon"
  "Go.Gate.P224PointAny.double_alias_canon_lit"
  "Go.Gate.P224PointAny.double_alias_canon"
  "Go.Gate.P224PointAny.select0_canon_lit"
  "Go.Gate.P224PointAny.select1_canon_lit"
  "Go.Gate.P224PointAny.select_canon"
  "Go.Gate.P224PointAny.select_alias0_canon_lit"
  "Go.Gate.P224PointAny.select_alias1_canon_lit"
  "Go.Gate.P224PointAny.select_alias_canon"
  "Go.Gate.P224PointAny.pcAdd"
  "Go.Gate.P224PointAny.pcDouble"
  "Go.Gate.P224PointAny.pcSelect"
  "Go.Gate.P224PointAny.p224PointStubs_sound"
  "Go.Gate.P224PointAny.p224AllStubs_sound"
  # The P-384 point functions from any state (Gate/P384PointAny.lean): the
  # fragment check in five parts (three kernel checks, the fiat multiply and
  # square from the field layer's check of their bodies), the canonical runs
  # over a free store and free globals with the cells each run makes, each
  # function's PointCanon, and the soundness of the three P-384 point stubs.
  "Go.Gate.P384PointAny.p384_fragPt_points"
  "Go.Gate.P384PointAny.fragOne_body"
  "Go.Gate.P384PointAny.p384_fragPt_mul"
  "Go.Gate.P384PointAny.p384_fragPt_addSub"
  "Go.Gate.P384PointAny.p384_fragPt_square"
  "Go.Gate.P384PointAny.p384_fragPt_select"
  "Go.Gate.P384PointAny.p384_fragPtProg"
  "Go.Gate.P384PointAny.add_canon_lit"
  "Go.Gate.P384PointAny.add_canon"
  "Go.Gate.P384PointAny.add_alias_canon_lit"
  "Go.Gate.P384PointAny.add_alias_canon"
  "Go.Gate.P384PointAny.add_alias_left_canon_lit"
  "Go.Gate.P384PointAny.add_alias_left_canon"
  "Go.Gate.P384PointAny.add_alias_right_canon_lit"
  "Go.Gate.P384PointAny.add_alias_right_canon"
  "Go.Gate.P384PointAny.double_canon_lit"
  "Go.Gate.P384PointAny.double_canon"
  "Go.Gate.P384PointAny.double_alias_canon_lit"
  "Go.Gate.P384PointAny.double_alias_canon"
  "Go.Gate.P384PointAny.select0_canon_lit"
  "Go.Gate.P384PointAny.select1_canon_lit"
  "Go.Gate.P384PointAny.select_canon"
  "Go.Gate.P384PointAny.select_alias0_canon_lit"
  "Go.Gate.P384PointAny.select_alias1_canon_lit"
  "Go.Gate.P384PointAny.select_alias_canon"
  "Go.Gate.P384PointAny.pcAdd"
  "Go.Gate.P384PointAny.pcDouble"
  "Go.Gate.P384PointAny.pcSelect"
  "Go.Gate.P384PointAny.p384PointStubs_sound"
  "Go.Gate.P384PointAny.p384AllStubs_sound"
  # The P-521 point functions from any state (Gate/P521PointAny.lean): the
  # fragment check in five parts (three kernel checks, the fiat multiply and
  # square from the field layer's check of their bodies), the canonical runs
  # over a free store and free globals with the cells each run makes, each
  # function's PointCanon, and the soundness of the three P-521 point stubs.
  "Go.Gate.P521PointAny.p521_fragPt_points"
  "Go.Gate.P521PointAny.fragOne_body"
  "Go.Gate.P521PointAny.p521_fragPt_mul"
  "Go.Gate.P521PointAny.p521_fragPt_addSub"
  "Go.Gate.P521PointAny.p521_fragPt_square"
  "Go.Gate.P521PointAny.p521_fragPt_select"
  "Go.Gate.P521PointAny.p521_fragPtProg"
  "Go.Gate.P521PointAny.add_canon_lit"
  "Go.Gate.P521PointAny.add_canon"
  "Go.Gate.P521PointAny.add_alias_canon_lit"
  "Go.Gate.P521PointAny.add_alias_canon"
  "Go.Gate.P521PointAny.add_alias_left_canon_lit"
  "Go.Gate.P521PointAny.add_alias_left_canon"
  "Go.Gate.P521PointAny.add_alias_right_canon_lit"
  "Go.Gate.P521PointAny.add_alias_right_canon"
  "Go.Gate.P521PointAny.double_canon_lit"
  "Go.Gate.P521PointAny.double_canon"
  "Go.Gate.P521PointAny.double_alias_canon_lit"
  "Go.Gate.P521PointAny.double_alias_canon"
  "Go.Gate.P521PointAny.select0_canon_lit"
  "Go.Gate.P521PointAny.select1_canon_lit"
  "Go.Gate.P521PointAny.select_canon"
  "Go.Gate.P521PointAny.select_alias0_canon_lit"
  "Go.Gate.P521PointAny.select_alias1_canon_lit"
  "Go.Gate.P521PointAny.select_alias_canon"
  "Go.Gate.P521PointAny.pcAdd"
  "Go.Gate.P521PointAny.pcDouble"
  "Go.Gate.P521PointAny.pcSelect"
  "Go.Gate.P521PointAny.p521PointStubs_sound"
  "Go.Gate.P521PointAny.p521AllStubs_sound"
  # The comma joins' append (Go/StmtBuilders.lean) is `List.append`: the
  # `@[csimp]` lemma by which compiled code calls `List.append` in its place.
  "Go.Surface.appendK_eq_append"
  # The AES reference (Spec/AESSbox.lean): the S-box and its inverse undo each other.
  "Go.Spec.AES.invSbox_sbox_all"
  "Go.Spec.AES.sbox_invSbox_all"
  "Go.Spec.AES.byte_mem_range256"
  "Go.Spec.AES.invSbox_sbox"
  "Go.Spec.AES.sbox_invSbox"
  # The AES reference's inverse (Spec/AESInv.lean): the Equivalent Inverse Cipher is
  # InvCipher, and InvCipher undoes Cipher.
  "Go.Spec.AES.byte_topBit_all"
  "Go.Spec.AES.byte_topBit"
  "Go.Spec.AES.xor_and_0x80"
  "Go.Spec.AES.xtime_xor"
  "Go.Spec.AES.repeat_xtime_xor"
  "Go.Spec.AES.gmulFold_xor"
  "Go.Spec.AES.gmul_xor"
  "Go.Spec.AES.Word.xor_xor_cancel"
  "Go.Spec.AES.addRoundKey_cancel"
  "Go.Spec.AES.invSubBytes_subBytes"
  "Go.Spec.AES.invShiftRows_shiftRows"
  "Go.Spec.AES.invSubBytes_invShiftRows"
  "Go.Spec.AES.invMix_d0_all"
  "Go.Spec.AES.invMix_d1_all"
  "Go.Spec.AES.invMix_d2_all"
  "Go.Spec.AES.invMix_d3_all"
  "Go.Spec.AES.invMix_d0"
  "Go.Spec.AES.invMix_d1"
  "Go.Spec.AES.invMix_d2"
  "Go.Spec.AES.invMix_d3"
  "Go.Spec.AES.invMix_row"
  "Go.Spec.AES.invMixColumn_mixColumn"
  "Go.Spec.AES.invMixColumns_mixColumns"
  "Go.Spec.AES.invMixColumn_xor"
  "Go.Spec.AES.invMixColumns_addRoundKey"
  "Go.Spec.AES.ofBytes_toBytes"
  "Go.Spec.AES.toBytes_ofBytes"
  "Go.Spec.AES.invMixColumn_zero"
  "Go.Spec.AES.getD_dwOf"
  "Go.Spec.AES.roundKey_dwOf"
  "Go.Spec.AES.aes_foldl_congr_mem"
  "Go.Spec.AES.eqInvCipher_dwOf"
  "Go.Spec.AES.decryptEIC_eq"
  "Go.Spec.AES.invRounds_encRounds"
  "Go.Spec.AES.invCipher_cipher"
  # The GCM reference's field (Spec/GCMField.lean): Algorithm 1 in closed form, linear
  # in X; doubling linear; four doublings a shift and the sixteen reduction values;
  # the product four bits at a time.
  "Go.Spec.GCM.bxor_zero"
  "Go.Spec.GCM.bzero_xor"
  "Go.Spec.GCM.bxor_self"
  "Go.Spec.GCM.bgetLsbD_zero"
  "Go.Spec.GCM.vstep_xor"
  "Go.Spec.GCM.dblN_succ"
  "Go.Spec.GCM.dblN_xor"
  "Go.Spec.GCM.dblN_add"
  "Go.Spec.GCM.dblN_zero"
  "Go.Spec.GCM.xorSum_succ"
  "Go.Spec.GCM.xorSum_add"
  "Go.Spec.GCM.xorSum_split"
  "Go.Spec.GCM.xorSum_congr"
  "Go.Spec.GCM.xorSum_eq_zero"
  "Go.Spec.GCM.xorSum_xor"
  "Go.Spec.GCM.dblN_xorSum"
  "Go.Spec.GCM.foldl_cond_eq_xorSum"
  "Go.Spec.GCM.mul_fold"
  "Go.Spec.GCM.mul_closed"
  "Go.Spec.GCM.mul_eq_xorSum"
  "Go.Spec.GCM.mul_xor_left"
  "Go.Spec.GCM.mul_zero_left"
  "Go.Spec.GCM.nibPoly_getMsbD"
  "Go.Spec.GCM.mul_nib"
  "Go.Spec.GCM.lowBits_of_and15"
  "Go.Spec.GCM.vstep_of_lsb"
  "Go.Spec.GCM.ushiftRight_ushiftRight_add"
  "Go.Spec.GCM.vstep_shr"
  "Go.Spec.GCM.dbl4_shift"
  "Go.Spec.GCM.dbl4_nib"
  "Go.Spec.GCM.mul_shr4"
  "Go.Spec.GCM.shiftLeft_low_clear"
  "Go.Spec.GCM.horner_step"
  "Go.Spec.GCM.horner_inv"
  "Go.Spec.GCM.mul_horner"
  # GCTR is its own inverse, so GCM-AD opens what GCM-AE sealed (Spec/GCMField.lean).
  "Go.Spec.GCM.ctrStream_succ"
  "Go.Spec.GCM.ctrStream_length"
  "Go.Spec.GCM.gctr_fold"
  "Go.Spec.GCM.gctr_eq"
  "Go.Spec.GCM.gctr_length"
  "Go.Spec.GCM.zipWith_xor_xor"
  "Go.Spec.GCM.gctr_gctr"
  "Go.Spec.GCM.ofBlock_len"
  "Go.Spec.GCM.gcmAD_gcmAE"
  "Go.Spec.AES.decrypt_encrypt"
  # The AES tables (Gate/AesTables.lean): Go's S-boxes, te/td tables and powx against the reference.
  "Go.Gate.AesTables.powxL_length"
  "Go.Gate.AesTables.sbox0L_length"
  "Go.Gate.AesTables.sbox1L_length"
  "Go.Gate.AesTables.te0L_length"
  "Go.Gate.AesTables.te1L_length"
  "Go.Gate.AesTables.te2L_length"
  "Go.Gate.AesTables.te3L_length"
  "Go.Gate.AesTables.td0L_length"
  "Go.Gate.AesTables.td1L_length"
  "Go.Gate.AesTables.td2L_length"
  "Go.Gate.AesTables.td3L_length"
  "Go.Gate.AesTables.sbox0n_all"
  "Go.Gate.AesTables.sbox1n_all"
  "Go.Gate.AesTables.sbox0n_eq"
  "Go.Gate.AesTables.sbox1n_eq"
  "Go.Gate.AesTables.te0_all"
  "Go.Gate.AesTables.te1_all"
  "Go.Gate.AesTables.te2_all"
  "Go.Gate.AesTables.te3_all"
  "Go.Gate.AesTables.te0w_tab"
  "Go.Gate.AesTables.te1w_tab"
  "Go.Gate.AesTables.te2w_tab"
  "Go.Gate.AesTables.te3w_tab"
  "Go.Gate.AesTables.te0w_eq"
  "Go.Gate.AesTables.te1w_eq"
  "Go.Gate.AesTables.te2w_eq"
  "Go.Gate.AesTables.te3w_eq"
  "Go.Gate.AesTables.td0_all"
  "Go.Gate.AesTables.td1_all"
  "Go.Gate.AesTables.td2_all"
  "Go.Gate.AesTables.td3_all"
  "Go.Gate.AesTables.td0w_tab"
  "Go.Gate.AesTables.td1w_tab"
  "Go.Gate.AesTables.td2w_tab"
  "Go.Gate.AesTables.td3w_tab"
  "Go.Gate.AesTables.td0w_eq"
  "Go.Gate.AesTables.td1w_eq"
  "Go.Gate.AesTables.td2w_eq"
  "Go.Gate.AesTables.td3w_eq"
  "Go.Gate.AesTables.powxn_rcon_all"
  "Go.Gate.AesTables.powxn_rcon"
  # The AES bodies, lookups, start state and table invariant (Gate/AesBody.lean).
  "Go.Gate.AesBody.newFn_eq"
  "Go.Gate.AesBody.newOutlinedFn_eq"
  "Go.Gate.AesBody.newBlockFn_eq"
  "Go.Gate.AesBody.newBlockExpandedFn_eq"
  "Go.Gate.AesBody.expandKeyGenericFn_eq"
  "Go.Gate.AesBody.subwFn_eq"
  "Go.Gate.AesBody.rotwFn_eq"
  "Go.Gate.AesBody.blockExpandedRoundKeysSizeFn_eq"
  "Go.Gate.AesBody.encryptBlockFn_eq"
  "Go.Gate.AesBody.decryptBlockFn_eq"
  "Go.Gate.AesBody.encryptBlockGenericFn_eq"
  "Go.Gate.AesBody.decryptBlockGenericFn_eq"
  "Go.Gate.AesBody.checkGenericIsExpectedFn_eq"
  "Go.Gate.AesBody.encryptBlockInternalFn_eq"
  "Go.Gate.AesBody.blockBlockSizeFn_eq"
  "Go.Gate.AesBody.byteorderBEUint32Fn_eq"
  "Go.Gate.AesBody.byteorderBEPutUint32Fn_eq"
  "Go.Gate.AesBody.lookup_new_raw"
  "Go.Gate.AesBody.lookup_new"
  "Go.Gate.AesBody.lookup_newOutlined_raw"
  "Go.Gate.AesBody.lookup_newOutlined"
  "Go.Gate.AesBody.lookup_newBlock_raw"
  "Go.Gate.AesBody.lookup_newBlock"
  "Go.Gate.AesBody.lookup_newBlockExpanded_raw"
  "Go.Gate.AesBody.lookup_newBlockExpanded"
  "Go.Gate.AesBody.lookup_expandKeyGeneric_raw"
  "Go.Gate.AesBody.lookup_expandKeyGeneric"
  "Go.Gate.AesBody.lookup_subw_raw"
  "Go.Gate.AesBody.lookup_subw"
  "Go.Gate.AesBody.lookup_rotw_raw"
  "Go.Gate.AesBody.lookup_rotw"
  "Go.Gate.AesBody.lookup_roundKeysSize_raw"
  "Go.Gate.AesBody.lookup_roundKeysSize"
  "Go.Gate.AesBody.lookup_encryptBlock_raw"
  "Go.Gate.AesBody.lookup_encryptBlock"
  "Go.Gate.AesBody.lookup_decryptBlock_raw"
  "Go.Gate.AesBody.lookup_decryptBlock"
  "Go.Gate.AesBody.lookup_encryptBlockGeneric_raw"
  "Go.Gate.AesBody.lookup_encryptBlockGeneric"
  "Go.Gate.AesBody.lookup_decryptBlockGeneric_raw"
  "Go.Gate.AesBody.lookup_decryptBlockGeneric"
  "Go.Gate.AesBody.lookup_checkGenericIsExpected_raw"
  "Go.Gate.AesBody.lookup_checkGenericIsExpected"
  "Go.Gate.AesBody.lookup_encryptBlockInternal_raw"
  "Go.Gate.AesBody.lookup_encryptBlockInternal"
  "Go.Gate.AesBody.lookup_blockSize_raw"
  "Go.Gate.AesBody.lookup_blockSize"
  "Go.Gate.AesBody.lookup_beUint32_raw"
  "Go.Gate.AesBody.lookup_beUint32"
  "Go.Gate.AesBody.lookup_bePutUint32_raw"
  "Go.Gate.AesBody.lookup_bePutUint32"
  "Go.Gate.AesBody.new_distinct"
  "Go.Gate.AesBody.newOutlined_distinct"
  "Go.Gate.AesBody.newBlock_distinct"
  "Go.Gate.AesBody.newBlockExpanded_distinct"
  "Go.Gate.AesBody.expandKeyGeneric_distinct"
  "Go.Gate.AesBody.subw_distinct"
  "Go.Gate.AesBody.rotw_distinct"
  "Go.Gate.AesBody.roundKeysSize_distinct"
  "Go.Gate.AesBody.encryptBlock_distinct"
  "Go.Gate.AesBody.decryptBlock_distinct"
  "Go.Gate.AesBody.encryptBlockGeneric_distinct"
  "Go.Gate.AesBody.decryptBlockGeneric_distinct"
  "Go.Gate.AesBody.encryptBlockInternal_distinct"
  "Go.Gate.AesBody.blockSize_distinct"
  "Go.Gate.AesBody.beUint32_distinct"
  "Go.Gate.AesBody.bePutUint32_distinct"
  "Go.Gate.AesBody.encLoop_safe"
  "Go.Gate.AesBody.decLoop_safe"
  "Go.Gate.AesBody.expInner_safe"
  "Go.Gate.AesBody.startState_eq"
  "Go.Gate.AesBody.startState_eq_cells"
  "Go.Gate.AesBody.tablesOK_canon"
  "Go.Gate.AesBody.TablesOK.lookup"
  "Go.Gate.AesBody.TablesOK.cell"
  "Go.Gate.AesBody.TablesOK.length_le"
  "Go.Gate.AesBody.TablesOK.append"
  "Go.Gate.AesBody.TablesOK.of_take"
  "Go.Gate.AesBody.setNth?_take"
  "Go.Gate.AesBody.modP_heap_take"
  "Go.Gate.AesBody.tablesOK_start"
  # The AES word algebra (Gate/AesWords.lean): byte packing, Go's table rounds and
  # ciphers in word form against FIPS 197.
  "Go.Gate.AesWords.aesW_all_bytes"
  "Go.Gate.AesWords.aesW_masks_all"
  "Go.Gate.AesWords.aesW_shr24_all"
  "Go.Gate.AesWords.aesW_shr16_all"
  "Go.Gate.AesWords.aesW_shr8_all"
  "Go.Gate.AesWords.aesW_shr0_all"
  "Go.Gate.AesWords.aesW_masks"
  "Go.Gate.AesWords.aesW_shr24"
  "Go.Gate.AesWords.aesW_shr16"
  "Go.Gate.AesWords.aesW_shr8"
  "Go.Gate.AesWords.aesW_shr0"
  "Go.Gate.AesWords.and_zero_of_masks"
  "Go.Gate.AesWords.getLsbD_and_zero"
  "Go.Gate.AesWords.or4_eq_xor4"
  "Go.Gate.AesWords.packW_eq_xor"
  "Go.Gate.AesWords.xor_left_comm32"
  "Go.Gate.AesWords.or_left_comm32"
  "Go.Gate.AesWords.packW_mk"
  "Go.Gate.AesWords.shl_xor8"
  "Go.Gate.AesWords.pack_xor"
  "Go.Gate.AesWords.byte0_pack"
  "Go.Gate.AesWords.byte1_pack"
  "Go.Gate.AesWords.byte2_pack"
  "Go.Gate.AesWords.byte3_pack"
  "Go.Gate.AesWords.toNat_and255"
  "Go.Gate.AesWords.shr24_lt"
  "Go.Gate.AesWords.idx0_pack"
  "Go.Gate.AesWords.idx1_pack"
  "Go.Gate.AesWords.idx2_pack"
  "Go.Gate.AesWords.idx3_pack"
  "Go.Gate.AesWords.be32_pack"
  "Go.Gate.AesWords.beBytes32_pack"
  "Go.Gate.AesWords.encQ_pack"
  "Go.Gate.AesWords.decQ_pack"
  "Go.Gate.AesWords.lastQ_pack"
  "Go.Gate.AesWords.loadSt_spec"
  "Go.Gate.AesWords.storeSt_spec"
  "Go.Gate.AesWords.xor4_spec"
  "Go.Gate.AesWords.encRound_spec"
  "Go.Gate.AesWords.encLast_spec"
  "Go.Gate.AesWords.decRound_spec"
  "Go.Gate.AesWords.decLast_spec"
  "Go.Gate.AesWords.getD_pack"
  "Go.Gate.AesWords.keyAt_pack"
  "Go.Gate.AesWords.length_flatMap_range4"
  "Go.Gate.AesWords.getElem?_flatMap_range4"
  "Go.Gate.AesWords.length_revKeys"
  "Go.Gate.AesWords.revKeys_getD"
  "Go.Gate.AesWords.keyAt_revKeys"
  "Go.Gate.AesWords.foldl_enc"
  "Go.Gate.AesWords.foldl_dec"
  "Go.Gate.AesWords.encRef_spec"
  "Go.Gate.AesWords.decRef_spec"
  # The calls of the AES block code from any state (Gate/AesDeps.lean): the
  # zero block, checkGenericIsExpected, byteorder.BEUint32 and BEPutUint32,
  # subw (with the tables in place), rotw and roundKeysSize; the stores to
  # the expanded block's enc, dec and rounds at a path, and what the heap
  # holds after them.
  "Go.Gate.AesDeps.zeroVal_block"
  "Go.Gate.AesDeps.evalExpr_conv_nonlit"
  "Go.Gate.AesDeps.evalExpr_shl_lit"
  "Go.Gate.AesDeps.evalExpr_or_nonlit"
  "Go.Gate.AesDeps.coerceLit_i64"
  "Go.Gate.AesDeps.setNth?_map_set"
  "Go.Gate.AesDeps.readRange_len"
  "Go.Gate.AesDeps.writeLoc_heap_modP"
  "Go.Gate.AesDeps.sbox0_read"
  "Go.Gate.AesDeps.modP_bx_enc"
  "Go.Gate.AesDeps.modP_bx_dec"
  "Go.Gate.AesDeps.modP_bx_rounds"
  "Go.Gate.AesDeps.evalExpr_byte_shr32"
  "Go.Gate.AesDeps.evalExpr_byte_v32"
  "Go.Gate.AesDeps.put4_run"
  "Go.Gate.AesDeps.subw_body"
  "Go.Gate.AesDeps.checkGeneric_call"
  "Go.Gate.AesDeps.beUint32_call"
  "Go.Gate.AesDeps.beUint32_short"
  "Go.Gate.AesDeps.bePutUint32_call"
  "Go.Gate.AesDeps.subw_call"
  "Go.Gate.AesDeps.rotw_call"
  "Go.Gate.AesDeps.roundKeysSize_call"
  "Go.Gate.AesDeps.modP_block_after"
  "Go.Gate.AesDeps.modP_const_trans"
  "Go.Gate.AesDeps.store_enc_at"
  "Go.Gate.AesDeps.store_dec_at"
  "Go.Gate.AesDeps.store_rounds_at"
  # The AES rounds over a symbolic state (Gate/AesRound.lean): a middle round, the first part
  # and the last part of each block cipher, over free tables and over TablesOK.
  "Go.Gate.AesRound.cipherEnv_rEnv"
  "Go.Gate.AesRound.rd_idx_shr8"
  "Go.Gate.AesRound.rd_idx_u8var"
  "Go.Gate.AesRound.rd_tab"
  "Go.Gate.AesRound.rd_idx_shr24"
  "Go.Gate.AesRound.rd_idx_and_shr"
  "Go.Gate.AesRound.rd_idx_and"
  "Go.Gate.AesRound.rd_and255_lt"
  "Go.Gate.AesRound.rd_tab8"
  "Go.Gate.AesRound.rd_xk"
  "Go.Gate.AesRound.rd_xk_lit"
  "Go.Gate.AesRound.rd_xor"
  "Go.Gate.AesRound.rd_k_add"
  "Go.Gate.AesRound.rd_bytes_word"
  "Go.Gate.AesRound.rd_conv_int_lit"
  "Go.Gate.AesRound.rd_index_u8"
  "Go.Gate.AesRound.rd_args_slice"
  "Go.Gate.AesRound.rd_args_put"
  "Go.Gate.AesRound.rd_be32_at"
  "Go.Gate.AesRound.tablesOK_te"
  "Go.Gate.AesRound.tablesOK_td"
  "Go.Gate.AesRound.tablesOK_sbox"
  "Go.Gate.AesRound.rd_range_of_path"
  "Go.Gate.AesRound.bx_enc_range"
  "Go.Gate.AesRound.bx_dec_range"
  "Go.Gate.AesRound.rd_bx_slice_enc"
  "Go.Gate.AesRound.rd_bx_slice_dec"
  "Go.Gate.AesRound.rd_splice_step"
  "Go.Gate.AesRound.rd_splice4"
  "Go.Gate.AesRound.loopStepC_mkSt"
  "Go.Gate.AesRound.encRound_free"
  "Go.Gate.AesRound.decRound_free"
  "Go.Gate.AesRound.encTail_free"
  "Go.Gate.AesRound.decTail_free"
  "Go.Gate.AesRound.encPre_eq"
  "Go.Gate.AesRound.decPre_eq"
  "Go.Gate.AesRound.encRound_step"
  "Go.Gate.AesRound.decRound_step"
  "Go.Gate.AesRound.encTail_eq"
  "Go.Gate.AesRound.decTail_eq"
  # The AES middle-round loops as folds (Gate/AesLoops.lean): the loop bound
  # read from the expanded block, and the two loops over a symbolic state.
  "Go.Gate.AesLoops.encRounds_succ"
  "Go.Gate.AesLoops.decRounds_succ"
  "Go.Gate.AesLoops.rounds_sub1"
  "Go.Gate.AesLoops.cipherEnv_c"
  "Go.Gate.AesLoops.encLoop_eq"
  "Go.Gate.AesLoops.decLoop_eq"
  # The AES key expansion (Gate/AesExpand.lean): each of expandKeyGeneric's
  # three loops, one iteration at a time and as a whole through an invariant
  # indexed by the iteration number, and the function from any state.
  "Go.Gate.AesExpand.expLoop1_def"
  "Go.Gate.AesExpand.getD_drop"
  "Go.Gate.AesExpand.foldl_len"
  "Go.Gate.AesExpand.foldl_range_succ"
  "Go.Gate.AesExpand.condOf_of"
  "Go.Gate.AesExpand.condStep_mkSt"
  "Go.Gate.AesExpand.loopStepC_mkSt'"
  "Go.Gate.AesExpand.ev_i64_bin"
  "Go.Gate.AesExpand.ev_i64_litr"
  "Go.Gate.AesExpand.ev_i64_litl"
  "Go.Gate.AesExpand.bx_after"
  "Go.Gate.AesExpand.exp1_step"
  "Go.Gate.AesExpand.encStep_eq"
  "Go.Gate.AesExpand.expLoop2Body_def"
  "Go.Gate.AesExpand.rd_enc_at"
  "Go.Gate.AesExpand.ifElse_nil_true"
  "Go.Gate.AesExpand.ifElse_nil_false"
  "Go.Gate.AesExpand.evalStmtList_cons_broke"
  "Go.Gate.AesExpand.exp2_if"
  "Go.Gate.AesExpand.exp2_step"
  "Go.Gate.AesExpand.exp2_brk"
  "Go.Gate.AesExpand.expInner_def"
  "Go.Gate.AesExpand.exp3_mix"
  "Go.Gate.AesExpand.exp3_inner"
  "Go.Gate.AesExpand.exp3_step"
  "Go.Gate.AesExpand.expLoop1_eq"
  "Go.Gate.AesExpand.expLoop2_eq"
  "Go.Gate.AesExpand.expLoop3_eq"
  "Go.Gate.AesExpand.expandKeyGeneric_eq"
  # The AES key schedules (Gate/AesSchedule.lean): the word lemmas under packW
  # (SubWord, RotWord, Rcon, InvMixColumns), enc is FIPS 197's KeyExpansion and
  # dec the Equivalent Inverse Cipher's round keys, last set first.
  "Go.Gate.AesSchedule.rotwP_all"
  "Go.Gate.AesSchedule.rotw_bytes"
  "Go.Gate.AesSchedule.ite_t"
  "Go.Gate.AesSchedule.ite_f"
  "Go.Gate.AesSchedule.zero_toUInt32"
  "Go.Gate.AesSchedule.set_append_cons"
  "Go.Gate.AesSchedule.take_succ_getD"
  "Go.Gate.AesSchedule.getD_map_pack"
  "Go.Gate.AesSchedule.subwRef_pack"
  "Go.Gate.AesSchedule.shl8_pack"
  "Go.Gate.AesSchedule.shr24_pack"
  "Go.Gate.AesSchedule.rotwRef_pack"
  "Go.Gate.AesSchedule.rcon_pack"
  "Go.Gate.AesSchedule.invMixRef_pack"
  "Go.Gate.AesSchedule.repeat_keyStep_length"
  "Go.Gate.AesSchedule.keyExpansion_length"
  "Go.Gate.AesSchedule.loadKeyRef_aux"
  "Go.Gate.AesSchedule.loadKeyRef_pack"
  "Go.Gate.AesSchedule.encTw_pack"
  "Go.Gate.AesSchedule.encStep_pack"
  "Go.Gate.AesSchedule.expandEnc_aux"
  "Go.Gate.AesSchedule.expandEncRef_spec"
  "Go.Gate.AesSchedule.foldl_set_run"
  "Go.Gate.AesSchedule.decWord_pack"
  "Go.Gate.AesSchedule.expandDec_aux"
  "Go.Gate.AesSchedule.expandDecRef_spec"
  "Go.Gate.AesSchedule.expandDecRef_fips"
  "Go.Gate.AesSchedule.expandKeyGeneric_fips"
  # AES encryption (Gate/AesCipher.lean): encryptBlockGeneric, encryptBlock and
  # EncryptBlockInternal write encRef (the table form of FIPS 197's Cipher) to
  # the destination from any state, and encryptBlock writes Cipher itself.
  "Go.Gate.AesCipher.encryptBlockGeneric_eq"
  "Go.Gate.AesCipher.encryptBlock_eq"
  "Go.Gate.AesCipher.encryptBlockInternal_eq"
  "Go.Gate.AesCipher.encryptBlock_cipher"
  "Go.Gate.AesCipher.encryptBlockInternal_cipher"
  # What a call leaves for the next one, and the bounds stops: a source or a
  # destination shorter than sixteen bytes stops with the index error.
  "Go.Gate.AesCipher.encryptBlock_frame"
  "Go.Gate.AesCipher.evalStmts_error"
  "Go.Gate.AesCipher.evalStmtList_cons_error"
  "Go.Gate.AesCipher.evalStmt_call_error"
  "Go.Gate.AesCipher.encryptBlockGeneric_short_src"
  "Go.Gate.AesCipher.encTail_short_free"
  "Go.Gate.AesCipher.encTail_short"
  "Go.Gate.AesCipher.encryptBlockGeneric_short_dst"
  "Go.Gate.AesCipher.encryptBlock_short_src"
  "Go.Gate.AesCipher.encryptBlock_short_dst"
  "Go.Gate.AesCipher.encryptBlockInternal_short_src"
  "Go.Gate.AesCipher.encryptBlockInternal_short_dst"
  # AES decryption (Gate/AesCipher.lean): decryptBlockGeneric and decryptBlock
  # write decRef (the table form of the Equivalent Inverse Cipher) from any
  # state, and FIPS 197's InvCipher for the Equivalent Inverse Cipher's round
  # keys; the frame after a call and the bounds stops, as for encryption.
  "Go.Gate.AesCipher.decryptBlockGeneric_eq"
  "Go.Gate.AesCipher.decryptBlock_eq"
  "Go.Gate.AesCipher.decRef_invCipher"
  "Go.Gate.AesCipher.decryptBlockGeneric_invCipher"
  "Go.Gate.AesCipher.decryptBlock_invCipher"
  "Go.Gate.AesCipher.decryptBlock_frame"
  "Go.Gate.AesCipher.decryptBlockGeneric_short_src"
  "Go.Gate.AesCipher.decTail_short_free"
  "Go.Gate.AesCipher.decTail_short"
  "Go.Gate.AesCipher.decryptBlockGeneric_short_dst"
  "Go.Gate.AesCipher.decryptBlock_short_src"
  "Go.Gate.AesCipher.decryptBlock_short_dst"
  # AES New (Gate/AesNew.lean): from any state holding the tables, New on a
  # key of 16, 24 or 32 bytes appends the expanded block and returns it; any
  # other length returns KeySizeError and leaves the zero block it allocated.
  "Go.Gate.AesNew.evalStmtList_cons_returned"
  "Go.Gate.AesNew.binVal_eq_i64"
  "Go.Gate.AesNew.modP_last_block"
  "Go.Gate.AesNew.eq_len_lit"
  "Go.Gate.AesNew.nbx_switch"
  "Go.Gate.AesNew.nout_switch"
  "Go.Gate.AesNew.newBlockExpanded_eq"
  "Go.Gate.AesNew.newBlock_eq"
  "Go.Gate.AesNew.newOutlined_eq"
  "Go.Gate.AesNew.newOutlined_badKey"
  "Go.Gate.AesNew.new_ok"
  "Go.Gate.AesNew.new_badKey"
  # AES from the harness (Gate/AesHarness.lean): New's block holds FIPS 197's
  # KeyExpansion and the Equivalent Inverse Cipher's schedule; encryptBlock,
  # EncryptBlockInternal and decryptBlock compute Cipher and InvCipher;
  # Decrypt (Encrypt x) = x; a bad key length; short sources; BlockSize.
  "Go.Gate.AesHarness.runProg_aesFuel"
  "Go.Gate.AesHarness.option_some_bind"
  "Go.Gate.AesHarness.tableCells_length"
  "Go.Gate.AesHarness.mapM_u32"
  "Go.Gate.AesHarness.mapM_u8"
  "Go.Gate.AesHarness.sliceBytes?_cell"
  "Go.Gate.AesHarness.readRange_cell_all"
  "Go.Gate.AesHarness.nth?_of_modP"
  "Go.Gate.AesHarness.keyedSt_length"
  "Go.Gate.AesHarness.keyedSt_block"
  "Go.Gate.AesHarness.keyedSt_after"
  "Go.Gate.AesHarness.keyedSt_tables"
  "Go.Gate.AesHarness.nkOf_cases"
  "Go.Gate.AesHarness.zeros60_drop"
  "Go.Gate.AesHarness.expandEncRef_zeros"
  "Go.Gate.AesHarness.expandDecRef_zeros"
  "Go.Gate.AesHarness.keyExpansion_len"
  "Go.Gate.AesHarness.encWords_length"
  "Go.Gate.AesHarness.decWords_length"
  "Go.Gate.AesHarness.aesCrypt_of"
  "Go.Gate.AesHarness.aesCrypt_err"
  "Go.Gate.AesHarness.toBytes_length"
  "Go.Gate.AesHarness.encrypt_length"
  "Go.Gate.AesHarness.decrypt_length"
  "Go.Gate.AesHarness.crypt_block"
  "Go.Gate.AesHarness.crypt_dst"
  "Go.Gate.AesHarness.crypt_src"
  "Go.Gate.AesHarness.crypt_out"
  "Go.Gate.AesHarness.aesNew_ok"
  "Go.Gate.AesHarness.aesRoundKeys_ok"
  "Go.Gate.AesHarness.aesEncrypt_ok"
  "Go.Gate.AesHarness.aesEncryptInternal_ok"
  "Go.Gate.AesHarness.aesDecrypt_ok"
  "Go.Gate.AesHarness.aesNew_encrypt"
  "Go.Gate.AesHarness.aesNew_decrypt"
  "Go.Gate.AesHarness.aesNew_encryptInternal"
  "Go.Gate.AesHarness.aesNew_roundTrip"
  "Go.Gate.AesHarness.aes_roundTrip"
  "Go.Gate.AesHarness.aesNew_bad"
  "Go.Gate.AesHarness.aesEncrypt_short"
  "Go.Gate.AesHarness.aesEncryptInternal_short"
  "Go.Gate.AesHarness.aesDecrypt_short"
  "Go.Gate.AesHarness.aes_encrypt_decrypt_seq"
  "Go.Gate.AesHarness.aesBlockSize_ok"
  "Go.Phase2.GCM.gcm_readOnlyLinked"
  # Program extension (Compose/ProgExt.lean): a statement runs alike under two
  # `Calls` that agree on the names it calls, at any loop fuel; programs that
  # agree on the lookups of a closed set of names have equal `callWith` there.
  "Go.Compose.evalStmt_congr_calls"
  "Go.Compose.evalStmtList_congr_calls"
  "Go.Compose.evalStmts_congr_calls"
  "Go.Compose.ProgClosed.of_check"
  "Go.Compose.callWith_ext"
  "Go.Compose.invoke_ext"
  "Go.Compose.ProgClosed.lookup_append"
  "Go.Compose.invoke_append"
  # GCM bodies (Gate/GcmBody.lean): the literal bodies pinned to the lowering,
  # the lookups of `gcmProg`, its closure on its names, the block cipher's
  # theorem in `gcmProg`, the start state and the invariant `GcmOK`.
  "Go.Gate.GcmBody.gcmNewFn_eq"
  "Go.Gate.GcmBody.newGCMFn_eq"
  "Go.Gate.GcmBody.gCMNonceSizeFn_eq"
  "Go.Gate.GcmBody.gCMOverheadFn_eq"
  "Go.Gate.GcmBody.sealFn_eq"
  "Go.Gate.GcmBody.gcmOpenFn_eq"
  "Go.Gate.GcmBody.sealGenericFn_eq"
  "Go.Gate.GcmBody.openGenericFn_eq"
  "Go.Gate.GcmBody.deriveCounterGenericFn_eq"
  "Go.Gate.GcmBody.gcmCounterCryptGenericFn_eq"
  "Go.Gate.GcmBody.gcmInc32Fn_eq"
  "Go.Gate.GcmBody.gcmAuthGenericFn_eq"
  "Go.Gate.GcmBody.gcmCheckGenericIsExpectedFn_eq"
  "Go.Gate.GcmBody.initGCMFn_eq"
  "Go.Gate.GcmBody.ghashFn_eq"
  "Go.Gate.GcmBody.reverseBitsFn_eq"
  "Go.Gate.GcmBody.ghashAddFn_eq"
  "Go.Gate.GcmBody.ghashDoubleFn_eq"
  "Go.Gate.GcmBody.ghashMulFn_eq"
  "Go.Gate.GcmBody.updateBlocksFn_eq"
  "Go.Gate.GcmBody.ghashUpdateFn_eq"
  "Go.Gate.GcmBody.compareFn_eq"
  "Go.Gate.GcmBody.byteEqFn_eq"
  "Go.Gate.GcmBody.byteorderBEUint64Fn_eq"
  "Go.Gate.GcmBody.byteorderBEPutUint64Fn_eq"
  "Go.Gate.GcmBody.lookup_gcmNew_raw"
  "Go.Gate.GcmBody.lookup_gcmNew"
  "Go.Gate.GcmBody.lookup_newGCM_raw"
  "Go.Gate.GcmBody.lookup_newGCM"
  "Go.Gate.GcmBody.lookup_nonceSize_raw"
  "Go.Gate.GcmBody.lookup_nonceSize"
  "Go.Gate.GcmBody.lookup_overhead_raw"
  "Go.Gate.GcmBody.lookup_overhead"
  "Go.Gate.GcmBody.lookup_gcmSeal_raw"
  "Go.Gate.GcmBody.lookup_gcmSeal"
  "Go.Gate.GcmBody.lookup_gcmOpen_raw"
  "Go.Gate.GcmBody.lookup_gcmOpen"
  "Go.Gate.GcmBody.lookup_sealGeneric_raw"
  "Go.Gate.GcmBody.lookup_sealGeneric"
  "Go.Gate.GcmBody.lookup_openGeneric_raw"
  "Go.Gate.GcmBody.lookup_openGeneric"
  "Go.Gate.GcmBody.lookup_deriveCounterGeneric_raw"
  "Go.Gate.GcmBody.lookup_deriveCounterGeneric"
  "Go.Gate.GcmBody.lookup_gcmCounterCryptGeneric_raw"
  "Go.Gate.GcmBody.lookup_gcmCounterCryptGeneric"
  "Go.Gate.GcmBody.lookup_gcmInc32_raw"
  "Go.Gate.GcmBody.lookup_gcmInc32"
  "Go.Gate.GcmBody.lookup_gcmAuthGeneric_raw"
  "Go.Gate.GcmBody.lookup_gcmAuthGeneric"
  "Go.Gate.GcmBody.lookup_gcmCheckGenericIsExpected_raw"
  "Go.Gate.GcmBody.lookup_gcmCheckGenericIsExpected"
  "Go.Gate.GcmBody.lookup_initGCM_raw"
  "Go.Gate.GcmBody.lookup_initGCM"
  "Go.Gate.GcmBody.lookup_ghash_raw"
  "Go.Gate.GcmBody.lookup_ghash"
  "Go.Gate.GcmBody.lookup_reverseBits_raw"
  "Go.Gate.GcmBody.lookup_reverseBits"
  "Go.Gate.GcmBody.lookup_ghashAdd_raw"
  "Go.Gate.GcmBody.lookup_ghashAdd"
  "Go.Gate.GcmBody.lookup_ghashDouble_raw"
  "Go.Gate.GcmBody.lookup_ghashDouble"
  "Go.Gate.GcmBody.lookup_ghashMul_raw"
  "Go.Gate.GcmBody.lookup_ghashMul"
  "Go.Gate.GcmBody.lookup_updateBlocks_raw"
  "Go.Gate.GcmBody.lookup_updateBlocks"
  "Go.Gate.GcmBody.lookup_ghashUpdate_raw"
  "Go.Gate.GcmBody.lookup_ghashUpdate"
  "Go.Gate.GcmBody.lookup_xorBytes"
  "Go.Gate.GcmBody.lookup_compare_raw"
  "Go.Gate.GcmBody.lookup_compare"
  "Go.Gate.GcmBody.lookup_byteEq_raw"
  "Go.Gate.GcmBody.lookup_byteEq"
  "Go.Gate.GcmBody.lookup_beUint64_raw"
  "Go.Gate.GcmBody.lookup_beUint64"
  "Go.Gate.GcmBody.lookup_bePutUint64_raw"
  "Go.Gate.GcmBody.lookup_bePutUint64"
  "Go.Gate.GcmBody.gcmNew_distinct"
  "Go.Gate.GcmBody.newGCM_distinct"
  "Go.Gate.GcmBody.nonceSize_distinct"
  "Go.Gate.GcmBody.overhead_distinct"
  "Go.Gate.GcmBody.gcmSeal_distinct"
  "Go.Gate.GcmBody.gcmOpen_distinct"
  "Go.Gate.GcmBody.sealGeneric_distinct"
  "Go.Gate.GcmBody.openGeneric_distinct"
  "Go.Gate.GcmBody.deriveCounterGeneric_distinct"
  "Go.Gate.GcmBody.gcmCounterCryptGeneric_distinct"
  "Go.Gate.GcmBody.gcmInc32_distinct"
  "Go.Gate.GcmBody.gcmAuthGeneric_distinct"
  "Go.Gate.GcmBody.gcmCheckGenericIsExpected_distinct"
  "Go.Gate.GcmBody.initGCM_distinct"
  "Go.Gate.GcmBody.ghash_distinct"
  "Go.Gate.GcmBody.reverseBits_distinct"
  "Go.Gate.GcmBody.ghashAdd_distinct"
  "Go.Gate.GcmBody.ghashDouble_distinct"
  "Go.Gate.GcmBody.ghashMul_distinct"
  "Go.Gate.GcmBody.updateBlocks_distinct"
  "Go.Gate.GcmBody.ghashUpdate_distinct"
  "Go.Gate.GcmBody.xorBytes_distinct"
  "Go.Gate.GcmBody.compare_distinct"
  "Go.Gate.GcmBody.byteEq_distinct"
  "Go.Gate.GcmBody.beUint64_distinct"
  "Go.Gate.GcmBody.bePutUint64_distinct"
  "Go.Gate.GcmBody.mulOuter_safe"
  "Go.Gate.GcmBody.xorLoop_safe"
  "Go.Gate.GcmBody.compareLoop_safe"
  "Go.Gate.GcmBody.aesNames_eq"
  "Go.Gate.GcmBody.c_new"
  "Go.Gate.GcmBody.c_newOutlined"
  "Go.Gate.GcmBody.c_newBlock"
  "Go.Gate.GcmBody.c_newBlockExpanded"
  "Go.Gate.GcmBody.c_expand"
  "Go.Gate.GcmBody.c_subw"
  "Go.Gate.GcmBody.c_rotw"
  "Go.Gate.GcmBody.c_rks"
  "Go.Gate.GcmBody.c_encryptBlock"
  "Go.Gate.GcmBody.c_decryptBlock"
  "Go.Gate.GcmBody.c_enc"
  "Go.Gate.GcmBody.c_dec"
  "Go.Gate.GcmBody.c_check"
  "Go.Gate.GcmBody.c_internal"
  "Go.Gate.GcmBody.c_blockSize"
  "Go.Gate.GcmBody.c_beUint32"
  "Go.Gate.GcmBody.c_bePutUint32"
  "Go.Gate.GcmBody.aesProg_closed"
  "Go.Gate.GcmBody.gcm_lookup_aes"
  "Go.Gate.GcmBody.gcm_aes_callWith"
  "Go.Gate.GcmBody.gcmProg_names"
  "Go.Gate.GcmBody.all_contains_append"
  "Go.Gate.GcmBody.c_gcmNew"
  "Go.Gate.GcmBody.c_newGCM"
  "Go.Gate.GcmBody.c_nonceSize"
  "Go.Gate.GcmBody.c_overhead"
  "Go.Gate.GcmBody.c_gcmSeal"
  "Go.Gate.GcmBody.c_gcmOpen"
  "Go.Gate.GcmBody.c_sealGeneric"
  "Go.Gate.GcmBody.c_openGeneric"
  "Go.Gate.GcmBody.c_deriveCounter"
  "Go.Gate.GcmBody.c_counterCrypt"
  "Go.Gate.GcmBody.c_inc32"
  "Go.Gate.GcmBody.c_auth"
  "Go.Gate.GcmBody.c_empty"
  "Go.Gate.GcmBody.c_ghash"
  "Go.Gate.GcmBody.c_reverseBits"
  "Go.Gate.GcmBody.c_ghashAdd"
  "Go.Gate.GcmBody.c_ghashDouble"
  "Go.Gate.GcmBody.c_ghashMul"
  "Go.Gate.GcmBody.c_updateBlocks"
  "Go.Gate.GcmBody.c_ghashUpdate"
  "Go.Gate.GcmBody.c_xorBytes"
  "Go.Gate.GcmBody.c_compare"
  "Go.Gate.GcmBody.c_byteEq"
  "Go.Gate.GcmBody.c_beUint64"
  "Go.Gate.GcmBody.c_bePutUint64"
  "Go.Gate.GcmBody.gcmProg_closed"
  "Go.Gate.GcmBody.eBI_name"
  "Go.Gate.GcmBody.encryptBlockInternal_gcmProg"
  "Go.Gate.GcmBody.readPath_cipher"
  "Go.Gate.GcmBody.encryptBlockInternal_gcm"
  "Go.Gate.GcmBody.ofBytes_take"
  "Go.Gate.GcmBody.cipher_take"
  "Go.Gate.GcmBody.encryptBlockInternal_inPlace"
  "Go.Gate.GcmBody.gcmStartState_eq"
  "Go.Gate.GcmBody.gcmGlobalIdx_tables"
  "Go.Gate.GcmBody.gcmGlobalIdx_errOpen"
  "Go.Gate.GcmBody.gcmGlobalIdx_red"
  "Go.Gate.GcmBody.tableCells_length"
  "Go.Gate.GcmBody.gcmOK_cells"
  "Go.Gate.GcmBody.gcmOK_start"
  "Go.Gate.GcmBody.GcmOK.tables"
  "Go.Gate.GcmBody.GcmOK.of_take"
  "Go.Gate.GcmBody.GcmOK.append"
  "Go.Gate.GcmBody.GcmOK.write"
  "Go.Gate.GcmBody.Grows.refl"
  "Go.Gate.GcmBody.Grows.trans"
  "Go.Gate.GcmBody.Grows.append"
  # Frame pointers and the range loop (Compose/FramePtr.lean): loads and
  # stores through a pointer into a caller's frame, a call whose callee
  # changes the frames below it, and the range loop over a slice of slices.
  "Go.Compose.ptrLoc_toValue"
  "Go.Compose.resolvePlace_deref_var"
  "Go.Compose.resolvePlace_fld"
  "Go.Compose.readLoc_push"
  "Go.Compose.readLoc_frame_below"
  "Go.Compose.writeLoc_frame_below"
  "Go.Compose.readLoc_frame_cur"
  "Go.Compose.writeLoc_frame_cur"
  "Go.Compose.rd_local_fld"
  "Go.Compose.store_local_fld_S"
  "Go.Compose.rd_shr_lit"
  "Go.Compose.rd_shl_lit"
  "Go.Compose.updVar_append_cons"
  "Go.Compose.invoke_F"
  "Go.Compose.invoke_SF"
  "Go.Compose.call_SF"
  "Go.Compose.callTo_fresh_SF"
  "Go.Compose.evalExpr_load_fld_ptr"
  "Go.Compose.store_fld_ptr"
  "Go.Compose.store_deref_ptr"
  "Go.Compose.evalStmtList_nil"
  "Go.Compose.evalStmtList_cons_ret"
  "Go.Compose.forRange_iterate"
  "Go.Compose.forRange_hslice_eq"
  "Go.Compose.rangeStep_hslice"
  "Go.Compose.forRange_hslice_idx"
  "Go.Compose.FramePtrTest.inner_distinct"
  "Go.Compose.FramePtrTest.outer_distinct"
  "Go.Compose.FramePtrTest.acc_distinct"
  "Go.Compose.FramePtrTest.inner_call"
  "Go.Compose.FramePtrTest.outer_call"
  "Go.Compose.FramePtrTest.acc_call"
  "Go.Compose.FramePtrTest.loop_iter"
  "Go.Compose.FramePtrTest.loop_general"
  # GHASH's field functions (Gate/GcmField.lean): doubling, addition and the
  # four-bit multiplication against the standard's, and their calls from any state.
  "Go.Gate.GcmField.feBlock_xor"
  "Go.Gate.GcmField.sh4"
  "Go.Gate.GcmField.sh60"
  "Go.Gate.GcmField.t15"
  "Go.Gate.GcmField.b15"
  "Go.Gate.GcmField.feBlock_shr4"
  "Go.Gate.GcmField.feBlock_and15"
  "Go.Gate.GcmField.split15"
  "Go.Gate.GcmField.clear15_and"
  "Go.Gate.GcmField.clear15_shr"
  "Go.Gate.GcmField.redTable_redVal"
  "Go.Gate.GcmField.nib_low"
  "Go.Gate.GcmField.nib_high"
  "Go.Gate.GcmField.R_eq"
  "Go.Gate.GcmField.and1_eq"
  "Go.Gate.GcmField.sh1"
  "Go.Gate.GcmField.sh63"
  "Go.Gate.GcmField.dbl_bits"
  "Go.Gate.GcmField.dblRef_spec"
  "Go.Gate.GcmField.and15_lt"
  "Go.Gate.GcmField.and15_toNat"
  "Go.Gate.GcmField.nibStep_spec"
  "Go.Gate.GcmField.nibRep_word"
  "Go.Gate.GcmField.nibbleAt_lt"
  "Go.Gate.GcmField.nibRep_fold"
  "Go.Gate.GcmField.nibbleAt_low"
  "Go.Gate.GcmField.nibbleAt_high"
  "Go.Gate.GcmField.feBlock_zero"
  "Go.Gate.GcmField.mulRef_spec"
  "Go.Gate.GcmField.readLoc_caller"
  "Go.Gate.GcmField.writeLoc_caller"
  "Go.Gate.GcmField.lt1"
  "Go.Gate.GcmField.lt2"
  "Go.Gate.GcmField.lt4"
  "Go.Gate.GcmField.lt48"
  "Go.Gate.GcmField.lt60"
  "Go.Gate.GcmField.lt63"
  "Go.Gate.GcmField.rb_rev"
  "Go.Gate.GcmField.reverseBits_call"
  "Go.Gate.GcmField.evalExpr_strctLit"
  "Go.Gate.GcmField.rd_fe_ptr"
  "Go.Gate.GcmField.ghashAdd_call"
  "Go.Gate.GcmField.ghashDouble_call"
  "Go.Gate.GcmField.evalExpr_load_deref_idx_at"
  "Go.Gate.GcmField.mulInner_body"
  "Go.Gate.GcmField.j_lt"
  "Go.Gate.GcmField.mulInner_loop"
  "Go.Gate.GcmField.fuel16"
  "Go.Gate.GcmField.mulOuter_step"
  "Go.Gate.GcmField.ghashMul_call"
  "Go.Gate.GcmField.beUint64_call"
  "Go.Gate.GcmField.bePutUint64_call"
  # GHASH (Gate/GcmGhash.lean): updateBlocks, ghashUpdate, the product table and
  # ghash from any state, against SP 800-38D's Algorithm 2.
  "Go.Gate.GcmGhash.smod4"
  "Go.Gate.GcmGhash.i64_shr4_shl4"
  "Go.Gate.GcmGhash.i64_lt"
  "Go.Gate.GcmGhash.i64_beq"
  "Go.Gate.GcmGhash.range16"
  "Go.Gate.GcmGhash.toBlock_congr"
  "Go.Gate.GcmGhash.toBlock_take"
  "Go.Gate.GcmGhash.tb_step"
  "Go.Gate.GcmGhash.tb_toNat"
  "Go.Gate.GcmGhash.orShl"
  "Go.Gate.GcmGhash.u8shl"
  "Go.Gate.GcmGhash.be64_toNat"
  "Go.Gate.GcmGhash.feBlock_toNat"
  "Go.Gate.GcmGhash.getD_drop8"
  "Go.Gate.GcmGhash.feBlock_be"
  "Go.Gate.GcmGhash.ofBlock_fe"
  "Go.Gate.GcmGhash.ghashFrom_zero"
  "Go.Gate.GcmGhash.blocksOf_cons"
  "Go.Gate.GcmGhash.blocksOf_short"
  "Go.Gate.GcmGhash.ghashFrom_short"
  "Go.Gate.GcmGhash.ghashFrom_cons"
  "Go.Gate.GcmGhash.ghashFrom_append"
  "Go.Gate.GcmGhash.zpad_len"
  "Go.Gate.GcmGhash.zpad_of_mod"
  "Go.Gate.GcmGhash.zpad_split"
  "Go.Gate.GcmGhash.zpad_tail"
  "Go.Gate.GcmGhash.ghashFrom_zpad"
  "Go.Gate.GcmGhash.wleaf_some"
  "Go.Gate.GcmGhash.writePath_read"
  "Go.Gate.GcmGhash.writePath_exists"
  "Go.Gate.GcmGhash.writePath_twice"
  "Go.Gate.GcmGhash.writePath_self"
  "Go.Gate.GcmGhash.feVal_kind"
  "Go.Gate.GcmGhash.writePath_low"
  "Go.Gate.GcmGhash.writePath_high"
  "Go.Gate.GcmGhash.lookup_cons_ne"
  "Go.Gate.GcmGhash.lookup_mid"
  "Go.Gate.GcmGhash.updVar_mid"
  "Go.Gate.GcmGhash.updVar_inv"
  "Go.Gate.GcmGhash.updVar_of_lookup"
  "Go.Gate.GcmGhash.writeLoc_read"
  "Go.Gate.GcmGhash.writeLoc_twice"
  "Go.Gate.GcmGhash.writeLoc_self"
  "Go.Gate.GcmGhash.writeLoc_exists"
  "Go.Gate.GcmGhash.updVar_congr_at"
  "Go.Gate.GcmGhash.writeLoc_push_fe"
  "Go.Gate.GcmGhash.writeLoc_low"
  "Go.Gate.GcmGhash.writeLoc_high"
  "Go.Gate.GcmGhash.readLoc_app"
  "Go.Gate.GcmGhash.writeLoc_app"
  "Go.Gate.GcmGhash.writeLoc_keeps"
  "Go.Gate.GcmGhash.wr_eq"
  "Go.Gate.GcmGhash.wr_y"
  "Go.Gate.GcmGhash.wr_read"
  "Go.Gate.GcmGhash.wr_wr"
  "Go.Gate.GcmGhash.wr_mk"
  "Go.Gate.GcmGhash.wr_frames"
  "Go.Gate.GcmGhash.wr_cell"
  "Go.Gate.GcmGhash.wr_len"
  "Go.Gate.GcmGhash.cv_read"
  "Go.Gate.GcmGhash.cv_write"
  "Go.Gate.GcmGhash.cv_low"
  "Go.Gate.GcmGhash.cv_high"
  "Go.Gate.GcmGhash.cv_y"
  "Go.Gate.GcmGhash.ysafe_ne"
  "Go.Gate.GcmGhash.take_of_nth"
  "Go.Gate.GcmGhash.wr_gcm"
  "Go.Gate.GcmGhash.feBlock_inj"
  "Go.Gate.GcmGhash.binVal_gt0"
  "Go.Gate.GcmGhash.readPath_cell_eq"
  "Go.Gate.GcmGhash.ub_body"
  "Go.Gate.GcmGhash.ghashFrom_nil"
  "Go.Gate.GcmGhash.updateBlocks_call"
  "Go.Gate.GcmGhash.feBlock_feOf"
  "Go.Gate.GcmGhash.binVal_ne"
  "Go.Gate.GcmGhash.readLoc_heap_lt"
  "Go.Gate.GcmGhash.ghashUpdate_call"
  "Go.Gate.GcmGhash.tab_entries"
  "Go.Gate.GcmGhash.feBlock_fx"
  "Go.Gate.GcmGhash.range4"
  "Go.Gate.GcmGhash.tabList_ok"
  "Go.Gate.GcmGhash.tableRef_ok"
  "Go.Gate.GcmGhash.rev4_lt"
  "Go.Gate.GcmGhash.setNth?_eq_set"
  "Go.Gate.GcmGhash.readLoc_tab"
  "Go.Gate.GcmGhash.writeLoc_tab"
  "Go.Gate.GcmGhash.tabK_seven"
  "Go.Gate.GcmGhash.tabK_len"
  "Go.Gate.GcmGhash.resolve_tab"
  "Go.Gate.GcmGhash.tbl_div"
  "Go.Gate.GcmGhash.tbl_add1"
  "Go.Gate.GcmGhash.tbl_add2"
  "Go.Gate.GcmGhash.tbl_lt"
  "Go.Gate.GcmGhash.evalArgs1"
  "Go.Gate.GcmGhash.ev_i_lit"
  "Go.Gate.GcmGhash.ev_addr_var"
  "Go.Gate.GcmGhash.getD_set_self"
  "Go.Gate.GcmGhash.tbl_body"
  "Go.Gate.GcmGhash.tabK_succ"
  "Go.Gate.GcmGhash.fuel7"
  "Go.Gate.GcmGhash.ghashTable_eq"
  "Go.Gate.GcmGhash.be64Of_take8"
  "Go.Gate.GcmGhash.evalExpr_slice_ptr"
  "Go.Gate.GcmGhash.natOperand_lit"
  "Go.Gate.GcmGhash.readRange_cell_lt"
  "Go.Gate.GcmGhash.ghash_pre"
  "Go.Gate.GcmGhash.grows_nth"
  "Go.Gate.GcmGhash.grows_gcm"
  "Go.Gate.GcmGhash.flatten_zpad_len"
  "Go.Gate.GcmGhash.take_succ_flatten"
  "Go.Gate.GcmGhash.ghash_range"
  "Go.Gate.GcmGhash.modP_cells_append"
  "Go.Gate.GcmGhash.grows_split"
  "Go.Gate.GcmGhash.ghash_post"
  "Go.Gate.GcmGhash.ghash_call"
  # Counter mode (Gate/GcmCtr.lean): the XORBytes contract and its discharge for gcmProg,
  # gcmInc32 and gcmCounterCryptGeneric from any state, against SP 800-38D's GCTR.
  "Go.Gate.GcmCtr.xorOk_iff"
  "Go.Gate.GcmCtr.writeLoc_heap_with"
  "Go.Gate.GcmCtr.writeRange_append"
  "Go.Gate.GcmCtr.wr_prefix"
  "Go.Gate.GcmCtr.splice_get"
  "Go.Gate.GcmCtr.readPath_idx1"
  "Go.Gate.GcmCtr.xor_read"
  "Go.Gate.GcmCtr.nth_of_take_drop"
  "Go.Gate.GcmCtr.take_sub"
  "Go.Gate.GcmCtr.readPath_of_range"
  "Go.Gate.GcmCtr.ev_index"
  "Go.Gate.GcmCtr.ev_min2_len"
  "Go.Gate.GcmCtr.loopBound_ofNat"
  "Go.Gate.GcmCtr.ifReturn_true_S"
  "Go.Gate.GcmCtr.ifReturn_false_S"
  "Go.Gate.GcmCtr.binVal_i64"
  "Go.Gate.GcmCtr.ev_eq0"
  "Go.Gate.GcmCtr.ev_gt_len"
  "Go.Gate.GcmCtr.ev_conv_int0"
  "Go.Gate.GcmCtr.zip_take_succ"
  "Go.Gate.GcmCtr.xorBytesSpec_of_lookup"
  "Go.Gate.GcmCtr.xorBytesSpec_gcm"
  "Go.Gate.GcmCtr.u8shl32"
  "Go.Gate.GcmCtr.be32_toNat"
  "Go.Gate.GcmCtr.inc32_bytes"
  "Go.Gate.GcmCtr.list16"
  "Go.Gate.GcmCtr.ofBlock_toBlock"
  "Go.Gate.GcmCtr.beU32_name"
  "Go.Gate.GcmCtr.bePutU32_name"
  "Go.Gate.GcmCtr.gcmInc32_call"
  "Go.Gate.GcmCtr.gctr_gpre"
  "Go.Gate.GcmCtr.gpre_succ"
  "Go.Gate.GcmCtr.gpre_fst"
  "Go.Gate.GcmCtr.gpre_len"
  "Go.Gate.GcmCtr.zip_take16"
  "Go.Gate.GcmCtr.cipher_len"
  "Go.Gate.GcmCtr.window_eq"
  "Go.Gate.GcmCtr.splice_next"
  "Go.Gate.GcmCtr.splice_len"
  "Go.Gate.GcmCtr.modP_len"
  "Go.Gate.GcmCtr.modP_arr"
  "Go.Gate.GcmCtr.rd_app"
  "Go.Gate.GcmCtr.nth_last"
  "Go.Gate.GcmCtr.modP_last"
  "Go.Gate.GcmCtr.disj_cells"
  "Go.Gate.GcmCtr.rd_chain"
  "Go.Gate.GcmCtr.rd_ctr"
  "Go.Gate.GcmCtr.rd_out"
  "Go.Gate.GcmCtr.chain_ctr"
  "Go.Gate.GcmCtr.chain_out"
  "Go.Gate.GcmCtr.readRange_of_path"
  "Go.Gate.GcmCtr.ctr_enc"
  "Go.Gate.GcmCtr.ctr_inc"
  "Go.Gate.GcmCtr.ctr_xor"
  "Go.Gate.GcmCtr.be64_beBytes"
  "Go.Gate.GcmCtr.toBlock_ofBlock"
  "Go.Gate.GcmCtr.ofBlock_length"
  "Go.Gate.GcmCtr.src_window"
  "Go.Gate.GcmCtr.ctr_step"
  "Go.Gate.GcmCtr.ev_src_ge16"
  "Go.Gate.GcmCtr.ev_src_gt0"
  "Go.Gate.GcmCtr.fuel_ctr"
  "Go.Gate.GcmCtr.gcmCounterCrypt_call"
  # J0 and the tag (Gate/GcmAuth.lean): deriveCounterGeneric and gcmAuthGeneric from any
  # state against SP 800-38D, and ConstantTimeCompare over heap slices.
  "Go.Gate.GcmAuth.byteEq_val"
  "Go.Gate.GcmAuth.byteEq_expr"
  "Go.Gate.GcmAuth.byteEq_call"
  "Go.Gate.GcmAuth.orAcc_succ"
  "Go.Gate.GcmAuth.orAcc_zero"
  "Go.Gate.GcmAuth.orAcc_eq"
  "Go.Gate.GcmAuth.rd_slice_elem"
  "Go.Gate.GcmAuth.constantTimeCompare_call"
  "Go.Gate.GcmAuth.beBytes_be64"
  "Go.Gate.GcmAuth.ofBlock_xor"
  "Go.Gate.GcmAuth.zip_ofBlock_toBlock"
  "Go.Gate.GcmAuth.define_makeSlice_S"
  "Go.Gate.GcmAuth.callTo_none_eq"
  "Go.Gate.GcmAuth.evalRhs_sliceLit_slices"
  "Go.Gate.GcmAuth.evalElems_two"
  "Go.Gate.GcmAuth.evalElems_three"
  "Go.Gate.GcmAuth.ev_len_eq"
  "Go.Gate.GcmAuth.binVal_u64"
  "Go.Gate.GcmAuth.ev_bits"
  "Go.Gate.GcmAuth.cell_lt"
  "Go.Gate.GcmAuth.rd_app2"
  "Go.Gate.GcmAuth.rr_app"
  "Go.Gate.GcmAuth.conv_byte1"
  "Go.Gate.GcmAuth.j0_96"
  "Go.Gate.GcmAuth.lenBlock_nonce"
  "Go.Gate.GcmAuth.be64_len"
  "Go.Gate.GcmAuth.zpad16"
  "Go.Gate.GcmAuth.j0_other"
  "Go.Gate.GcmAuth.deriveCounterBody_eq"
  "Go.Gate.GcmAuth.deriveCounter_call"
  "Go.Gate.GcmAuth.checkGeneric_S"
  "Go.Gate.GcmAuth.ev_addr_deref"
  "Go.Gate.GcmAuth.lenBlock_auth"
  "Go.Gate.GcmAuth.auth_flatten"
  "Go.Gate.GcmAuth.nth_mid"
  "Go.Gate.GcmAuth.gcmAuth_call"
  # Seal and open (Gate/GcmSeal.lean): sealGeneric and openGeneric on a keyed GCM from
  # any state against SP 800-38D's GCM-AE and GCM-AD, and the harness's gcmSeal and gcmOpen.
  "Go.Gate.GcmSeal.gctr_len"
  "Go.Gate.GcmSeal.gctr_one"
  "Go.Gate.GcmSeal.zip_zeros"
  "Go.Gate.GcmSeal.gctr_zeros"
  "Go.Gate.GcmSeal.tag_eq"
  "Go.Gate.GcmSeal.modP_at"
  "Go.Gate.GcmSeal.nth_at"
  "Go.Gate.GcmSeal.rp_at"
  "Go.Gate.GcmSeal.modP_keep"
  "Go.Gate.GcmSeal.inplace_val"
  "Go.Gate.GcmSeal.ev_cipher"
  "Go.Gate.GcmSeal.ev_tagSize"
  "Go.Gate.GcmSeal.pre_S"
  "Go.Gate.GcmSeal.xorOk_of_overlap"
  "Go.Gate.GcmSeal.rr_keep"
  "Go.Gate.GcmSeal.window_C"
  "Go.Gate.GcmSeal.copy_val"
  "Go.Gate.GcmSeal.sealGenericBody_eq"
  "Go.Gate.GcmSeal.gcmAE_snd"
  "Go.Gate.GcmSeal.sup_ts"
  "Go.Gate.GcmSeal.sealGeneric_eq"
  "Go.Gate.GcmSeal.gcmSeal_eq"
  "Go.Gate.GcmSeal.openGenericBody_eq"
  "Go.Gate.GcmSeal.i64_ofNat_sub"
  "Go.Gate.GcmSeal.ev_len_sub"
  "Go.Gate.GcmSeal.ev_ne1"
  "Go.Gate.GcmSeal.gcmAD_eq"
  "Go.Gate.GcmSeal.open_mid"
  "Go.Gate.GcmSeal.openGeneric_ok"
  "Go.Gate.GcmSeal.openGeneric_fail"
  "Go.Gate.GcmSeal.gcmOpen_of"
  "Go.Gate.GcmSeal.gcmOpen_ok"
  "Go.Gate.GcmSeal.gcmOpen_fail"
  # The harness (Gate/GcmHarness.lean): the constructor, and seal and open from the state it
  # leaves, against SP 800-38D; the open of the seal is the plaintext.
  "Go.Gate.GcmHarness.ev_tag"
  "Go.Gate.GcmHarness.ev_le0"
  "Go.Gate.GcmHarness.ev_ne16"
  "Go.Gate.GcmHarness.toInt_toNat"
  "Go.Gate.GcmHarness.nonceSize_call"
  "Go.Gate.GcmHarness.overhead_call"
  "Go.Gate.GcmHarness.blockSize_name"
  "Go.Gate.GcmHarness.new_name"
  "Go.Gate.GcmHarness.blockSize_call"
  "Go.Gate.GcmHarness.initGCM_call"
  "Go.Gate.GcmHarness.zeroVal_gcm"
  "Go.Gate.GcmHarness.sameKindList_u32"
  "Go.Gate.GcmHarness.ptrsBelow_u32"
  "Go.Gate.GcmHarness.block_hasPtr"
  "Go.Gate.GcmHarness.block_sameKind"
  "Go.Gate.GcmHarness.setNth_snoc"
  "Go.Gate.GcmHarness.store_gfld"
  "Go.Gate.GcmHarness.newGCM_ok"
  "Go.Gate.GcmHarness.newGCM_badTag"
  "Go.Gate.GcmHarness.newGCM_badNonce"
  "Go.Gate.GcmHarness.gcmNew_of"
  "Go.Gate.GcmHarness.gcmCells_length"
  "Go.Gate.GcmHarness.runProg_gcmFuel"
  "Go.Gate.GcmHarness.harness_new"
  "Go.Gate.GcmHarness.gcmNew_gcm"
  "Go.Gate.GcmHarness.gcmNew_err"
  "Go.Gate.GcmHarness.keyBlkSt_14"
  "Go.Gate.GcmHarness.keyBlkSt_length"
  "Go.Gate.GcmHarness.gcmNew_ok"
  "Go.Gate.GcmHarness.gcmNew_badTag"
  "Go.Gate.GcmHarness.gcmNew_badNonce"
  "Go.Gate.GcmHarness.gcmNew_badKey"
  "Go.Gate.GcmHarness.keyed_length"
  "Go.Gate.GcmHarness.keyed_nth"
  "Go.Gate.GcmHarness.keyed_g"
  "Go.Gate.GcmHarness.keyed_after"
  "Go.Gate.GcmHarness.keyed_ok"
  "Go.Gate.GcmHarness.gcmNonceSize_eq"
  "Go.Gate.GcmHarness.gcmOverhead_eq"
  "Go.Gate.GcmHarness.grows_nth"
  "Go.Gate.GcmHarness.sliceBytes_heap"
  "Go.Gate.GcmHarness.cipher_len"
  "Go.Gate.GcmHarness.ae_len"
  "Go.Gate.GcmHarness.win_take"
  "Go.Gate.GcmHarness.gcmEncrypt_eq"
  "Go.Gate.GcmHarness.gcmSeal_ok"
  "Go.Gate.GcmHarness.ad_len"
  "Go.Gate.GcmHarness.gcmDecrypt_eq"
  "Go.Gate.GcmHarness.gcmOpen_ok'"
  "Go.Gate.GcmHarness.gcmOpen_fail'"
  "Go.Gate.GcmHarness.gcm_roundTrip"
)

# ---------------------------------------------------------------------------
# THE `Tests/` THEOREMS. Held to the same standard, in a SEPARATE list on
# purpose, so that this script's output says plainly which footprints are
# library and which are tests.
#
# WHY THIS LIST EXISTS (the hole it closes). The library check file below
# imports `GoFips140Lean` alone, and `Tests` is a separate `lean_lib`, so no
# theorem declared under `Tests/` had its axiom footprint checked by anything.
# Two earlier changes each worked AROUND that by moving lemmas into the library,
# which kept the library clean but left the hole open: `Tests/Loop.lean`
# declares ten named theorems, three of which carry real content, and for
# eleven changes nothing looked at them.
#
# The decision was to close it two ways, and both are needed:
#   1. CHECK today's ten: this list is `#print axioms`'d from a second check
#      file that imports the Tests modules, against the same rules as the
#      library (no sorryAx; a native axiom only for a theorem named in ALLOW_NATIVE).
#   2. CLOSE it against recurrence: the Tests check file also ENUMERATES every
#      named theorem in the elaborated `Tests.*` modules and fails if one is
#      missing from this list. Half 1 alone would check today's ten and
#      silently miss the eleventh; half 2 alone would police declarations and
#      check nothing.
# Banning named theorems under `Tests/` was considered and rejected: three of
# these carry real content and `Tests/Loop.lean` is their right home.
#
# `example`, `#guard` and `#guard_msgs` are the intended idiom under `Tests/`
# and are not theorems, so they need no entry here.
TEST_THEOREMS=(
  "Tests.Loop.loopStep_accBody"
  "Tests.Loop.loopStep_cpyBody"
  "Tests.Loop.compare_loop_is_fold"
  "Tests.Loop.ret_loop_is_fold"
  "Tests.Loop.pan_loop_is_fold"
  "Tests.Loop.empty_loop_is_fold"
  "Tests.Loop.no_pure_f_for_compare"
  "Tests.Loop.no_pure_f_for_copy"
  "Tests.Loop.compare_pure_fold_x3"
  "Tests.Loop.bound_lt_instance"
  # Phase 1: fiat's `p256Mul` through the evaluator. Concrete
  # agreement with `montMul`, the symbolic definitional equality with the
  # generated reference (`kernel_rfl`, a kernel-only check), and its
  # corollary with `cmov` (the lemmas for that are in Gate/P256Rows.lean).
  "Tests.MeasureP256Mul.p256Mul_concrete"
  "Tests.MeasureP256Mul.p256Mul_eval"
  "Tests.MeasureP256Mul.p256Mul_symbolic"
  # The method `P256Element.Mul` with `cmov`, from the library's `eval_mul`.
  "Tests.MeasureP256Mul.p256ElementMul_symbolic"
  # The positive case of `kernel_rfl`'s own test (Tests/KernelRfl.lean).
  "Tests.KernelRfl.two_eq"
  # `Go.lowerFn`, `Go.typeTable` and `Go.sigTable` on small surface trees, one
  # theorem per rule of the whole-function translation (Tests/Lower.lean); `rfl`
  # (`decide +kernel` for `constFold_lower_eq`).
  "Tests.Lower.typeTable_lower_eq"
  "Tests.Lower.conv_lower_eq"
  "Tests.Lower.ptrIndex_lower_eq"
  "Tests.Lower.deref_lower_eq"
  "Tests.Lower.literal_lower_eq"
  "Tests.Lower.addrField_lower_eq"
  "Tests.Lower.ptrConv_lower_eq"
  "Tests.Lower.tuple_lower_eq"
  "Tests.Lower.call_lower_eq"
  "Tests.Lower.method_lower_eq"
  "Tests.Lower.sigTable_lower_eq"
  "Tests.Lower.localArray_lower_eq"
  "Tests.Lower.slice_lower_eq"
  "Tests.Lower.localStruct_lower_eq"
  "Tests.Lower.ptrConvType_lower_eq"
  "Tests.Lower.retConst_lower_eq"
  "Tests.Lower.compound_lower_eq"
  # Named results as zero-initialised locals, and a folded local constant.
  "Tests.Lower.namedResults_lower_eq"
  "Tests.Lower.constFold_lower_eq"
  # `Go.lowerProgFn` and `Go.pkgOf` in a miniature field package: lifted
  # calls, allocation, package names, struct literals, `var` forms, several
  # results and loops whose bodies make calls; `decide +kernel` (`rfl` for
  # `pkgOf`).
  "Tests.Lower.Prog.pkgOf_lower_eq"
  "Tests.Lower.Prog.liftedCall_lower_eq"
  "Tests.Lower.Prog.liftOrder_lower_eq"
  "Tests.Lower.Prog.new_lower_eq"
  "Tests.Lower.Prog.addrLit_lower_eq"
  "Tests.Lower.Prog.addrLitCall_lower_eq"
  "Tests.Lower.Prog.pkgNames_lower_eq"
  "Tests.Lower.Prog.structLit_lower_eq"
  "Tests.Lower.Prog.varForms_lower_eq"
  "Tests.Lower.Prog.namedResults_prog_lower_eq"
  "Tests.Lower.Prog.results_prog_lower_eq"
  "Tests.Lower.Prog.multiAssign_lower_eq"
  "Tests.Lower.Prog.loopCalls_lower_eq"
  # `Go.lowerProgFn` on fixed slices in a miniature package that calls into
  # two others through a package table: a sliced local array on the heap,
  # `Bytes`' `out` on the heap, the body of `bytes` (a range over an array
  # literal, a nested range with `break`, `/` and `%`), a swap in a loop
  # bounded by `len(v)/2`, and `subtle.ConstantTimeCompare` by its qualified
  # name; `decide +kernel`.
  "Tests.Lower.Slices.sliceLocal_lower_eq"
  "Tests.Lower.Slices.heapBytes_lower_eq"
  "Tests.Lower.Slices.bytes_lower_eq"
  "Tests.Lower.Slices.swap_lower_eq"
  "Tests.Lower.Slices.qualCall_lower_eq"
  # `Go.lowerProgFn` on the edwards25519 point functions, from their source
  # bodies: a method called on a field (`projP2.FromP3`), struct locals on
  # the heap (`projP1xP1.Double`), `invZ` on the heap beside a package
  # variable (`affineCached.FromP3`), and `tmp := Point{}` with a method
  # called on it; `decide +kernel`.
  "Tests.Lower.Points.projP2FromP3_lower_eq"
  "Tests.Lower.Points.projP1xP1Double_lower_eq"
  "Tests.Lower.Points.affineCachedFromP3_lower_eq"
  "Tests.Lower.Points.tmpPoint_lower_eq"
  # `Go.lowerProgFn` on the edwards25519 lookup tables, from their source
  # bodies: `nafLookupTable5.SelectInto` (a whole-struct copy through a
  # pointer with an `int8` index) and `projLookupTable.FromP3` (the nested
  # call chain on elements of an array field); `decide +kernel`.
  "Tests.Lower.Tables.nafLookupTable5SelectInto_lower_eq"
  "Tests.Lower.Tables.projLookupTableFromP3_lower_eq"
  # `Go.lowerProgFn` on three nistec point functions, from their source
  # bodies: `NewP384Point` (three fresh cells, calls lifted from a literal
  # left to right, a point of pointers built whole), `P384Point.Set`
  # (pointer fields passed as the pointers) and `p256AffinePoint.Projective`
  # (a keyed literal that leaves `z` out); `decide +kernel`.
  "Tests.Lower.Nistec.newP384Point_lower_eq"
  "Tests.Lower.Nistec.p384PointSet_lower_eq"
  "Tests.Lower.Nistec.p256AffinePointProjective_lower_eq"
  # Every nistec point function and helper, lowered from its source body with
  # the library's link tables, pinned against its tree (Tests/NistecLower.lean,
  # generated by tools/gen-nistec-lower.sh); `decide +kernel`.
  "Tests.NistecLower.newP224Point_lower_eq"
  "Tests.NistecLower.p224PointSet_lower_eq"
  "Tests.NistecLower.p224B_lower_eq"
  "Tests.NistecLower.p224Polynomial_lower_eq"
  "Tests.NistecLower.p224PointAdd_lower_eq"
  "Tests.NistecLower.p224PointDouble_lower_eq"
  "Tests.NistecLower.p224PointSelect_lower_eq"
  "Tests.NistecLower.newP256Point_lower_eq"
  "Tests.NistecLower.p256PointSet_lower_eq"
  "Tests.NistecLower.p256B_lower_eq"
  "Tests.NistecLower.p256Polynomial_lower_eq"
  "Tests.NistecLower.p256PointAdd_lower_eq"
  "Tests.NistecLower.p256PointDouble_lower_eq"
  "Tests.NistecLower.p256AffinePointProjective_lower_eq"
  "Tests.NistecLower.p256PointAddAffine_lower_eq"
  "Tests.NistecLower.p256PointSelect_lower_eq"
  "Tests.NistecLower.p256PointNegate_lower_eq"
  "Tests.NistecLower.p256AffinePointNegate_lower_eq"
  "Tests.NistecLower.p256Sqrt_lower_eq"
  "Tests.NistecLower.nistecP256Square_lower_eq"
  "Tests.NistecLower.newP384Point_lower_eq"
  "Tests.NistecLower.p384PointSet_lower_eq"
  "Tests.NistecLower.p384B_lower_eq"
  "Tests.NistecLower.p384Polynomial_lower_eq"
  "Tests.NistecLower.p384PointAdd_lower_eq"
  "Tests.NistecLower.p384PointDouble_lower_eq"
  "Tests.NistecLower.p384PointSelect_lower_eq"
  "Tests.NistecLower.p384Sqrt_lower_eq"
  "Tests.NistecLower.p384SqrtCandidate_lower_eq"
  "Tests.NistecLower.newP521Point_lower_eq"
  "Tests.NistecLower.p521PointSet_lower_eq"
  "Tests.NistecLower.p521B_lower_eq"
  "Tests.NistecLower.p521Polynomial_lower_eq"
  "Tests.NistecLower.p521PointAdd_lower_eq"
  "Tests.NistecLower.p521PointDouble_lower_eq"
  "Tests.NistecLower.p521PointSelect_lower_eq"
  "Tests.NistecLower.p521Sqrt_lower_eq"
  "Tests.NistecLower.p521SqrtCandidate_lower_eq"
  # The P-256 known answers from Go, checked by the kernel through the
  # evaluator (Tests/FiatKAT.lean, generated by tools/gen-fiat-kat.sh);
  # `decide +kernel`.
  "Tests.FiatKAT.p256_kat_kernel"
  # Nine of the edwards25519 field and scalar known answers from Go, checked
  # by the kernel through the evaluator (Tests/Ed25519KAT.lean, generated by
  # tools/gen-ed25519-kat.sh); `decide +kernel`.
  "Tests.Ed25519KAT.ed25519_kat_kernel"
  # Fifteen of the known answers from Go for the functions on byte slices
  # (field, fiat, byteorder, subtle and `copy`), checked by the kernel through
  # the evaluator (Tests/SlicesKAT.lean, generated by tools/gen-slices-kat.sh);
  # `decide +kernel`.
  "Tests.SlicesKAT.slices_kat_kernel"
  # The edwards25519 package variables `d`, `d2`, `identity` and `generator`
  # (limbs from Go, `d2` evaluated), checked by the kernel against the bytes
  # of their initialisers with translated functions (Tests/PointVars.lean);
  # `decide +kernel`.
  "Tests.PointVars.point_vars_kernel"
  # Twenty-four of the edwards25519 point known answers from Go, checked by
  # the kernel through the evaluator (Tests/PointsKAT.lean, generated by
  # tools/gen-points-kat.sh); none runs `Element.Invert`; `decide +kernel`.
  "Tests.PointsKAT.points_kat_kernel"
  # Ten of the edwards25519 lookup-table known answers from Go (`SelectInto`
  # of both NAF tables), checked by the kernel through the evaluator
  # (Tests/TablesKAT.lean, generated by tools/gen-tables-kat.sh); none runs
  # `Element.Invert`; `decide +kernel`.
  "Tests.TablesKAT.tables_kat_kernel"
  # The nistec curve constants `_p224B`, `_p256B`, `_p384B` and `_p521B`
  # (limbs from Go), checked by the kernel against the bytes of their
  # `SetBytes` with translated functions, one theorem per curve and their
  # conjunction (Tests/NistecVars.lean); `decide +kernel`.
  "Tests.NistecVars.nistec_vars_p224_kernel"
  "Tests.NistecVars.nistec_vars_p256_kernel"
  "Tests.NistecVars.nistec_vars_p384_kernel"
  "Tests.NistecVars.nistec_vars_p521_kernel"
  "Tests.NistecVars.nistec_vars_kernel"
  # Seventeen of the nistec point known answers from Go (P-256 Add, Double,
  # AddAffine, Select, Negate and Projective; one Add and one Double for
  # P-224), checked by the kernel through the evaluator in five theorems and
  # their conjunction (Tests/NistecKAT.lean, generated by
  # tools/gen-nistec-kat.sh); none runs a square root, an inversion or a
  # `FromP3`; `decide +kernel`.
  "Tests.NistecKAT.nistec_kat_p224_kernel"
  "Tests.NistecKAT.nistec_kat_p256_add_kernel"
  "Tests.NistecKAT.nistec_kat_p256_double_kernel"
  "Tests.NistecKAT.nistec_kat_p256_add_affine_kernel"
  "Tests.NistecKAT.nistec_kat_p256_small_kernel"
  "Tests.NistecKAT.nistec_kat_kernel"
  # `grind` on the closed form of the Z coordinate of complete addition
  # (Algorithm 4 of eprint 2015/1060), over Int and over Fin p for P-256.
  "Tests.Compose.alg4Z_fin"
  "Tests.Compose.alg4Z_int"
)

# ---------------------------------------------------------------------------
# COMPLETENESS. A theorem absent from the lists above is UNGATED and the gate
# would still print PASS — that is how 32 library theorems and ten `Tests/`
# ones went unchecked. So each check file also prints every named theorem the
# elaborated environment contains for its modules, and the lists are compared
# against that set in BOTH directions below.
#
# The enumeration reads the environment, not the source text, so it does not
# depend on how a theorem is spelled (`theorem`, `lemma`, attributes,
# `private`). It keeps constants that are theorems, come from the module
# prefix, have a source declaration range (which excludes compiler-generated
# proofs such as `_proof_n` and `sizeOf_spec`), and are not internal names.
# A `private` theorem is reported as such and fails the gate: `#print axioms`
# cannot be pointed at it by a name this list could hold, so it must be made
# public or turned into an `example`.
emit_enum() { # $1 = module prefix, $2 = line tag
  cat <<EOF
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for (n, ci) in env.constants.map₁.toList do
    if let .thmInfo _ := ci then
      if let some i := env.getModuleIdxFor? n then
        let m := env.header.moduleNames[i.toNat]!
        if (\`$1).isPrefixOf m then
          let priv := isPrivateName n
          let u := (privateToUserName? n).getD n
          if (← findDeclarationRanges? n).isSome && !u.isInternal then
            IO.println s!"$2{if priv then "-PRIVATE" else ""} {u}"
EOF
}

# The [declared] data, as Lean text. $1 = module prefix of the THEOREMS to scan,
# $2 = line tag for the (theorem, declared constant) pairs, $3 = "defs" to also
# print the declared definitions themselves (done once, from the library, so the
# count is single-sourced). The declared set is always read from the
# `GoFips140Lean` modules; it is the same set in every check file. Constants
# without a source declaration range (compiler-generated, such as the
# equation lemmas `f.eq_1` that `@[simp]` creates and that can inherit the
# docstring) are skipped, the same filter `emit_enum` uses.
emit_declared() {
  cat <<EOF
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut decl : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? n then
      if (\`GoFips140Lean).isPrefixOf env.header.moduleNames[i.toNat]! then
        if (← findDeclarationRanges? n).isSome && !n.isInternal then
          if let some d ← findDocString? env n then
            if (d.splitOn "GOFIPS: declared").length > 1 then
              decl := decl.push n
EOF
  if [[ "${3:-}" == defs ]]; then
    cat <<EOF
  for n in decl do
    IO.println s!"GATE-DECLARED {n}"
EOF
  fi
  cat <<EOF
  for (n, ci) in env.constants.map₁.toList do
    if let .thmInfo _ := ci then
      if let some i := env.getModuleIdxFor? n then
        if (\`$1).isPrefixOf env.header.moduleNames[i.toNat]! then
          if (← findDeclarationRanges? n).isSome && !n.isInternal then
            for c in ci.type.getUsedConstants do
              if decl.contains c then
                IO.println s!"$2 {(privateToUserName? n).getD n} {c}"
  -- Information, not a failure: the theorems whose statement or proof
  -- reaches a declared definition through the constants it uses,
  -- transitively (types and values). The closure is computed once per
  -- constant and cached in reach; the walk is an explicit stack, so a
  -- deep dependency chain cannot overflow.
  let deps := fun (c : Name) => match env.find? c with
    | some ci => ci.type.getUsedConstants ++ ((ci.value?.map Expr.getUsedConstants).getD #[])
    | none => #[]
  let mut reach : NameMap Bool := {}
  for d in decl do
    reach := reach.insert d true
  for (n, ci) in env.constants.map₁.toList do
    if let .thmInfo _ := ci then
      if let some i := env.getModuleIdxFor? n then
        if (\`$1).isPrefixOf env.header.moduleNames[i.toNat]! then
          if (← findDeclarationRanges? n).isSome && !n.isInternal then
            let mut stack : Array (Name × Bool) := #[(n, false)]
            while stack.size > 0 do
              let (c, expanded) := stack.back!
              stack := stack.pop
              if reach.contains c then continue
              let ds := deps c
              if expanded then
                reach := reach.insert c (ds.any fun d => (reach.find? d).getD false)
              else
                stack := stack.push (c, true)
                for d in ds do
                  if !reach.contains d then stack := stack.push (d, false)
            if (reach.find? n).getD false then
              IO.println s!"${2%-USE}-VIA {(privateToUserName? n).getD n}"
EOF
}

# ---------------------------------------------------------------------------
# The machinery.

# Is $1 an element of the remaining arguments?
in_list() { local w="$1"; shift; local x; for x in "$@"; do [[ "$x" == "$w" ]] && return 0; done; return 1; }

# Sorted, DEDUPLICATED copy of the arguments, one per line. Deduplicated so a
# name listed twice cannot be mistaken for a stale entry.
sorted() { printf '%s\n' "$@" | LC_ALL=C sort -u; }

rc=0
fail() { echo "axiom gate: FAIL — $*"; rc=1; }

# An axiom footprint is acceptable iff it has no `sorryAx` and no native axiom
# except where ALLOW_NATIVE says so. Native axioms are the per-theorem
# `<thm>._native.bv_decide.ax_*` and `<thm>._native.native_decide.ax_*` (measured:
# on this toolchain `native_decide` mints the latter, not `Lean.ofReduceBool`),
# plus `Lean.ofReduceBool`/`Lean.trustCompiler` as older toolchains spelled it.
# ALLOW_NATIVE does NOT cover those two: it is keyed by theorem name and the
# per-theorem `_native.*` axioms carry that name, whereas these are global
# axioms with no theorem in them. They are refused unconditionally; on this
# toolchain `native_decide` mints `_native.native_decide.ax_*`, so a theorem that
# legitimately uses it is listed in ALLOW_NATIVE and never reaches this branch.
# $1 = label, $2 = output.
scan_axioms() {
  local label="$1" out="$2" ax thm
  if echo "$out" | grep -q "sorryAx"; then
    fail "[$label] sorryAx present"
  fi
  if echo "$out" | grep -qE "Lean\.(ofReduceBool|trustCompiler)"; then
    fail "[$label] Lean.ofReduceBool / Lean.trustCompiler present. ALLOW_NATIVE does not cover this: it names theorems with per-theorem _native.* axioms (what native_decide mints on this toolchain), not these global ones"
  fi
  while read -r ax; do
    [[ -z "$ax" ]] && continue
    thm="${ax%%._native*}"
    if ! in_list "$thm" ${ALLOW_NATIVE[@]+"${ALLOW_NATIVE[@]}"}; then
      fail "[$label] $thm carries a native axiom ($ax) and is not in ALLOW_NATIVE"
    fi
  done < <(echo "$out" | tr ',' '\n' | grep -o "[A-Za-z0-9_.?']*\._native\.[A-Za-z_]*\.ax[A-Za-z0-9_]*")

  # The positive check. The three checks above each name something to refuse;
  # this one names what to ACCEPT. Parse every `'T' depends on axioms: [a, b]`
  # footprint and fail on any axiom outside ALLOW_AXIOMS. The names the checks
  # above already reported (sorryAx, the Lean.* native pair, and a per-theorem
  # `._native.` axiom) are skipped here so each problem is reported once, with
  # the better message.
  local line names a arr
  while IFS= read -r line; do
    [[ "$line" == *" depends on axioms: ["* ]] || continue
    thm="${line%%\' depends on axioms*}"; thm="${thm#\'}"
    names="${line#*axioms: \[}"; names="${names%\]*}"
    IFS=',' read -r -a arr <<< "$names"
    for a in ${arr[@]+"${arr[@]}"}; do
      a="${a#"${a%%[![:space:]]*}"}"; a="${a%"${a##*[![:space:]]}"}"
      [[ -z "$a" ]] && continue
      case "$a" in
        sorryAx|Lean.ofReduceBool|Lean.trustCompiler|*._native.*) continue ;;
      esac
      if ! in_list "$a" "${ALLOW_AXIOMS[@]}"; then
        fail "[$label] $thm depends on axiom '$a', which is not in ALLOW_AXIOMS (${ALLOW_AXIOMS[*]})"
      fi
    done
  done < <(echo "$out")
}

# Compare a gate list against the enumerated theorem set, both directions.
# $1 = label, $2 = enumeration tag, $3 = elaboration output; the rest = list.
check_complete() {
  local label="$1" tag="$2" out="$3"; shift 3
  local found listed missing stale priv
  found="$(echo "$out" | sed -n "s/^${tag} //p" | LC_ALL=C sort -u)"
  listed="$(sorted "$@")"
  priv="$(echo "$out" | sed -n "s/^${tag}-PRIVATE //p")"
  if [[ -n "$priv" ]]; then
    fail "[$label] private theorem(s) cannot be gated by name: $(echo $priv)"
  fi
  missing="$(comm -23 <(echo "$found") <(echo "$listed"))"
  stale="$(comm -13 <(echo "$found") <(echo "$listed"))"
  if [[ -n "$missing" ]]; then
    fail "[$label] theorem(s) exist but are NOT in the gate list (ungated):"
    echo "$missing" | sed 's/^/    /'
  fi
  if [[ -n "$stale" ]]; then
    fail "[$label] gate list names something that is not a named theorem here:"
    echo "$stale" | sed 's/^/    /'
  fi
  # A second signal that does not depend on `comm` or on collation at all:
  # the COUNTS must agree.
  local nfound nlisted
  nfound="$(echo "$found" | grep -c .)"
  nlisted="$(echo "$listed" | grep -c .)"
  if [[ "$nfound" != "$nlisted" ]]; then
    fail "[$label] count mismatch: $nfound theorems in the environment, $nlisted distinct names in the list"
  fi
  echo "axiom gate: [$label] completeness: $nfound theorems in the environment, $nlisted in the list"
}

# Every library module on disk must be one the library check file actually
# loaded (see the header). $1 = the elaboration output.
check_modules() {
  local out="$1" ondisk loaded orphans
  ondisk="$( { echo GoFips140Lean; find GoFips140Lean -name '*.lean' | sed 's|\.lean$||; s|/|.|g'; } | LC_ALL=C sort -u)"
  loaded="$(echo "$out" | sed -n 's/^GATE-LIB-MODULE //p' | LC_ALL=C sort -u)"
  orphans="$(comm -23 <(echo "$ondisk") <(echo "$loaded"))"
  if [[ -n "$orphans" ]]; then
    fail "[library] module(s) on disk but NOT reachable from GoFips140Lean.lean, so their theorems are invisible to the enumeration (import them there):"
    echo "$orphans" | sed 's/^/    /'
  fi
  echo "axiom gate: [library] modules: $(echo "$ondisk" | grep -c .) on disk, $(echo "$loaded" | grep -c .) loaded"
}

# The [declared] check. A declared definition (docstring contains
# `GOFIPS: declared`) is a body written by hand from documented behaviour, not
# derived from Go source. Two things are checked: their number equals
# DECLARED_COUNT, so a new one is a deliberate edit; and no theorem's statement
# mentions one, since a theorem about it unfolds a hand-written body and says
# nothing about the Go code. The count is read once, from the library check
# file ($1). The "names one" half covers library theorems ($1) and `Tests/`
# theorems ($2), and reads the statement only: a wrapper definition around a
# declared constant would hide it.
#
# NOT CHECKED, AND NOT CLAIMED: that no theorem DEPENDS on a declared
# definition. Until `math/bits` is derived from source, every evaluator
# theorem over a body containing a tuple assignment (`x, y = bits.F(...)`)
# rests on the three stand-ins, because the evaluator's `tuple` case calls
# them. So the check also REPORTS, as information and never as a failure,
# every theorem whose statement or proof reaches a declared definition
# through its used constants, transitively (GATE-DECLARED-VIA lines, from a
# cached closure over `getUsedConstants`). Those theorems are true of the
# stand-ins as written; they say something about Go only as far as the
# stand-ins match Go's documented `math/bits`. The closure is over constants,
# not over evaluation: any theorem that mentions the statement evaluator
# reaches the stand-ins through its `tuple` case, so the list over-
# approximates, and includes theorems over bodies with no tuple at all (the
# Phase 0 `subtle` ones, for instance). It adds a few minutes to the gate.
check_declared() {
  local lib="$1" tst="$2" decl uses via n allowed found unlisted stale
  decl="$(echo "$lib" | sed -n 's/^GATE-DECLARED //p' | LC_ALL=C sort -u)"
  uses="$( { echo "$lib" | sed -n 's/^GATE-DECLARED-USE //p'; echo "$tst" | sed -n 's/^GATE-TEST-DECLARED-USE //p'; } | grep . | LC_ALL=C sort -u)"
  via="$( { echo "$lib" | sed -n 's/^GATE-DECLARED-VIA //p'; echo "$tst" | sed -n 's/^GATE-TEST-DECLARED-VIA //p'; } | grep . | LC_ALL=C sort -u)"
  if [[ -n "$via" ]]; then
    echo "axiom gate: [declared] information: $(echo "$via" | grep -c .) theorem(s) rest on a declared definition through the constants they use (GATE-DECLARED-VIA):"
    echo "$via" | sed 's/^/    GATE-DECLARED-VIA /'
  else
    echo "axiom gate: [declared] information: no theorem reaches a declared definition through the constants it uses"
  fi
  n="$(echo "$decl" | grep -c .)"
  if [[ "$n" != "$DECLARED_COUNT" ]]; then
    fail "[declared] $n declared definition(s), expected DECLARED_COUNT=$DECLARED_COUNT:"
    echo "$decl" | sed 's/^/    /'
  fi
  # Pairs listed in ALLOW_DECLARED_USE are accepted; any other is a failure,
  # and a listed pair that was not found is stale.
  found="$uses"
  allowed="$(for x in ${ALLOW_DECLARED_USE[@]+"${ALLOW_DECLARED_USE[@]}"}; do echo "$x"; done | grep . | LC_ALL=C sort -u)"
  unlisted="$(comm -23 <(echo "$found") <(echo "$allowed") | grep .)"
  stale="$(comm -13 <(echo "$found") <(echo "$allowed") | grep .)"
  if [[ -n "$unlisted" ]]; then
    fail "[declared] theorem(s) name a declared definition in their statement:"
    echo "$unlisted" | sed 's/^\([^ ]*\) \(.*\)$/    theorem \1 names declared definition \2/'
  fi
  if [[ -n "$stale" ]]; then
    fail "[declared] stale ALLOW_DECLARED_USE pair(s), not found in any statement:"
    echo "$stale" | sed 's/^/    /'
  fi
  if [[ "$n" == "$DECLARED_COUNT" && -z "$unlisted" && -z "$stale" ]]; then
    echo "axiom gate: [declared] $n declared definition(s); no theorem STATEMENT names one except the $(echo "$allowed" | grep -c .) pair(s) in ALLOW_DECLARED_USE (theorems that rest on them are listed above)"
  fi
}

# ---------------------------------------------------------------------------
# THE TRUSTED SURFACE IS PINNED. `Go/Prelude.lean` (the types, the conversions
# and assumptions A1-A5) and `Go/Semantics.lean` (the operator records, the
# shift rules, `andNot`, `min2Val` and `convVal`'s identities; see its header)
# are where the Go-to-Lean correspondence is TRUSTED rather than proved, and
# the meaning of a program also rests on `Go/Value.lean` (values, the store
# and frames), `Go/Bits.lean` (the `math/bits` built-ins),
# `Go/Analysis.lean` (the static checks the evaluator applies),
# `Go/Program.lean` (calls and fuel), `Go/Lower.lean` (the translation
# from the parsed surface tree, which every derived body goes through) and
# `Go/Syntax.lean` (the evaluated expressions and statements, whose
# docstrings say what each form stands for in Go). A
# change to any of them can change what every theorem in the project means without
# touching a single proof, and a freeze that is only a convention was broken
# once already on this branch: `349babf` was a SOUNDNESS fix to `forCount`'s
# bound guard, made to `Semantics.lean` after it was described as frozen.
#
# So the freeze is a ceremony, not a habit: the sha256 of each file is recorded
# here, and any edit -- a comment included -- fails the gate until the new sha
# is recorded in the same commit. A docstring-only change still costs
# one line here; that is the price of the file being unable to move silently.
#
#   Prelude.lean    272af724... 2026-11-11: a twenty-fourth conversion,
#                   `u16_to_u64` (Go `uint64(x)` of a `uint16`, zero
#                   extension), for AES-GCM's GHASH
#                   (`uint64(ghashReductionTable[msw]) << 48`), the only
#                   conversion from `uint16`; the `uint16` alias was
#                   already there. The header's probe provenance says
#                   check8 was run on go1.24.7 darwin/arm64 only. Probed
#                   by tools/goprobe-shift check8 (0, 0x1c20, 0xe100,
#                   0xffff, alone and shifted left by 48) on go1.24.7
#                   darwin/arm64; Tests/Prelude.lean pins its values.
#                   Before that:
#   Prelude.lean    178a97bc... 2026-11-06: comment only. The header's
#                   probe provenance is stated probe by probe: check5 and
#                   check6 were run on go1.24.13 darwin/arm64 (and in the
#                   whole-program run on go1.24.7 darwin/arm64), never on
#                   go1.24.7 linux/amd64 as the header had said. Before
#                   that:
#   Prelude.lean    7bfb7e58... 2026-11-05: a twenty-third conversion,
#                   `u32_to_u8` (Go `uint8(x)` and `byte(x)` of a `uint32`,
#                   the low byte), for the AES block cipher's rounds and
#                   byteorder.BEPutUint32; the header's probe provenance
#                   says check7 was run on go1.24.7 darwin/arm64 only.
#                   Probed by tools/goprobe-shift check7 (0, 0x100,
#                   0x00102030, 0xa1b2c3d4, 0xffffffff, alone and shifted
#                   right by 8, 16, 24) on go1.24.7 darwin/arm64;
#                   Tests/Prelude.lean pins its values. Before that:
#   Prelude.lean    33786b9f... 2026-11-01: `int8` (the alias) and ten
#                   conversions to and from it, `i8_to_u8`, `i8_to_u32`,
#                   `i8_to_u64`, `i8_to_i32`, `i8_to_int`, `u8_to_i8`,
#                   `u32_to_i8`, `u64_to_i8`, `i32_to_i8` and `int_to_i8`
#                   (twenty-two in all), for the edwards25519 lookup tables;
#                   (A5) lists `int8`. Probed by tools/goprobe-shift check6
#                   on go1.24.13 darwin/arm64; Tests/Int8.lean pins every
#                   line. Before that:
#   Prelude.lean    1272f0f5... 2026-10-31: a twelfth conversion,
#                   `u8_to_int` (Go `int(b)` of a byte, zero extension),
#                   for the edwards25519 field's `IsNegative`; probed by
#                   tools/goprobe-shift check5 (0, 1, 127, 128, 255) on
#                   go1.24.13 darwin/arm64. Before that:
#   Prelude.lean    0e0228dd... 2026-10-30: comment-only change (a garbled
#                   sentence about tools/goprobe-shift in (A4) reworded).
#                   Before that:
#   Prelude.lean    79ca4f45... 2026-10-30: comment-only change (wording in the
#                   header and docstrings; no code or statement touched).
#                   Before that:
#   Prelude.lean    ae65b8c8... 2026-10-30: the header's probe provenance
#                   restated (every case now run on go1.24.7 linux/amd64).
#                   It was 7db9f8b9... before that, when three conversions
#                   were added under
#                   (A4) for the nistec fiat code, `int_to_u64`, `u64_to_u8`
#                   and `u8_to_u64`, each probed by tools/goprobe-shift's
#                   check4 (go1.24.7 linux/amd64 and go1.24.13
#                   darwin/arm64). Before that:
#   Prelude.lean    1ee57def... Phase 0, in two commits that are one
#                   unfreeze: added the uint, uint16 and bool aliases and
#                   assumption A5 (`/` and `%`), corrected the probe citation
#                   and the aliasing/heap note (278ee307...), then listed A5's
#                   types explicitly, backed A1 with printed sizes and reworded
#                   the `slice` docstring. It was d6b5dcfa..., unmodified since
#                   it was first added (8122ee2), before that.
#   Semantics.lean  fa331aeb... 2026-11-11: `uint16` and `||`, for AES-GCM.
#                   A `uint16` is read and widened and nothing else:
#                   `convVal .uint64 (.u16 x)` is Prelude's `u16_to_u64`
#                   (the comments count twenty-four conversions);
#                   `zeroVal .uint16` is `.u16 0`; a constant at `uint16`
#                   is `.u16 k` for `k < 2^16` and refused otherwise
#                   (`coerceLit`, `coerceLitToType`); `sameKind` and
#                   `ptrsBelow` take `.u16`. Every operator, comparison,
#                   shift, count, unary operator, `min` and other
#                   conversion refuses it (explicit `none` arms in
#                   `countOf`, `shlVal`, `shrVal`, `bnotVal`, `negVal`; the
#                   last cases elsewhere). `binVal .or` on two bools is
#                   `||`, both operands evaluated, as `.and` is `&&`.
#                   Probed by tools/goprobe-shift check8 and
#                   tools/goprobe-control's orTable on go1.24.7
#                   darwin/arm64; Tests/SemanticsExpr.lean pins both. No
#                   existing case changes. Before that:
#   Semantics.lean  f1d99fc1... 2026-11-11: comment only: wording about how the work was
#                   organised replaced by what it means; no code, statement
#                   or message changed. Before that:
#   Semantics.lean  7c4f385a... 2026-11-06: `ptrsBelow` of an `errVal` is its
#                   payload's, so no answer rests on the payload being an
#                   integer. Comment-only otherwise. Before that:
#   Semantics.lean  d8afc8ee... 2026-11-06: the nil pointer and an error of a
#                   declared integer type. `evalExpr` of `nilPtr` is the
#                   value `nilPtr`, and of `errOf t e` the value `errVal t v`
#                   for `e`'s integer value `v` (anything else refused);
#                   `resolvePlace` of a dereference of `nilPtr` is `none`,
#                   so a read or a store through it stops the run (Go's
#                   nil-dereference panic). `binVal` compares an `errVal`
#                   with the nil error only (never equal; any other
#                   comparison refused) and `eqComparable` the nil pointer
#                   with itself (equal) and with a pointer to a location
#                   (not equal). `sameKind` counts the nil pointer a pointer
#                   and `errVal` an error; `ptrsBelow` passes both. Every
#                   other value match refuses the two. Probed by
#                   tools/goprobe-nil on go1.24.7 darwin/arm64;
#                   Tests/SemanticsStmt.lean and Tests/Lower.lean pin it. No
#                   existing case changes. Before that:
#   Semantics.lean  9f6674cc... 2026-11-05: `convVal` gains `.byte, .u32`
#                   and `.uint8, .u32`, Prelude's `u32_to_u8` (the low
#                   byte); the comments count twenty-three conversions.
#                   Tests/SemanticsExpr.lean pins it at check7's values,
#                   with and without a shift, and re-pins the two guards
#                   that held `uint8(uint32)` to `none`. No other case
#                   changes. Before that:
#   Semantics.lean  88881300... 2026-11-05: comment-only. The loop-fuel
#                   note says a `forCond` nested in a counted loop can run
#                   out of fuel; the `append` note lists every source of an
#                   empty array. No definition changes. Before that:
#   Semantics.lean  d5d278b9... 2026-11-04: the n-way definition `defineN`
#                   refuses when any of its names is already bound in the
#                   environment (Go's `:=` assigns a same-block name and
#                   shadows an outer one, and the environment does not
#                   record blocks); its comment no longer claims that
#                   `addrShadowFree` covers the difference, which a slice of
#                   a heap-declared local shows it does not. `appendTo` with
#                   any element over an empty array (`make([]T, 0)`) is
#                   refused, since nothing ties the element to the slice's
#                   element type; `appendSpread` there is unchanged.
#                   Before that:
#   Semantics.lean  524d872f... 2026-11-04: a grown slice's capacity is
#                   UNKNOWN, and depending on it is refused. `appendVal`
#                   puts a grown array in its fresh cell under the reserved
#                   field `grownField` ("%grown") and gives `hslice cell
#                   [.fld grownField] 0 n n`; for a slice on that path
#                   (`grownPath`) `cap` is a lower bound only. `cap` of it
#                   is refused, and an append to it that does not fit in the
#                   bound (gc might write in place or grow). Slicing beyond
#                   the bound was already refused by `b <= cap`. Slices that
#                   did not grow are unchanged. The header's "append"
#                   subsection says this instead of "aliasing may differ".
#                   Before that:
#   Semantics.lean  7fa69a26... 2026-11-04: `append`, as two statements
#                   (`appendTo lhs s xs`, the elements listed;
#                   `appendSpread lhs s src`, `append(s, src...)`), with the
#                   spec's meaning on heap slices (`appendVal`): within
#                   capacity, written in place after `len` and the length
#                   extended; beyond it, a fresh heap cell holding the old
#                   elements then the new, its capacity exactly its length.
#                   Values read before any write; each of the element kind,
#                   no frame pointer; a bare constant element takes the
#                   element type. The header records the shape and where
#                   aliasing after a growth differs from gc's growth policy
#                   (`cap` of a grown slice, and later appends onto it). The
#                   n-way assignment `storeN` and definition `defineN`: every
#                   place resolved and value evaluated before any write or
#                   binding; equal non-empty lengths, distinct names. Also the
#                   "Termination" note: a called function's loops get the
#                   default loop fuel, not the caller's. Every existing arm is
#                   unchanged. Before that:
#   Semantics.lean  3f10de86... 2026-11-04: the general `if c { t } else
#                   { e }` (`ifElse`: the condition a `bool`, one branch
#                   run as a block, cut back by `scopeOut`) and the
#                   condition loop `for c { body }` (`forCond`: the
#                   condition re-tested before each iteration, each
#                   iteration a block, `break` leaving it as `isLoop` now
#                   says). The loop runs under LOOP FUEL (`iterCond`): one
#                   unit per iteration, and with the condition true and
#                   none left, `GoPanic.outOfFuel`, never a value. The fuel
#                   is a new last parameter `fuel` of `evalStmt`,
#                   `evalStmtList` and `evalStmts`, defaulting to
#                   `defaultLoopFuel` (2^32), passed unchanged into nested
#                   lists and read by `forCond` alone; the header's
#                   "Termination" section records the choice. Every other
#                   arm is unchanged but for the extra pattern; `forCount`
#                   and `forRange` pass the fuel to their bodies. Before
#                   that:
#   Semantics.lean  605fcca5... 2026-11-02: `bool` for the nistec square
#                   roots' named result: `zeroVal .bool` is `false`, and
#                   `evalExpr` gives the new literal `boolLit b` the value
#                   `.bool b`; `coerceLitToType .bool` is `none`, as Go
#                   gives an integer constant no `bool` value. `GoValue`
#                   already held booleans, and no operator or conversion
#                   changes: `binVal` and `convVal` refuse a `bool` where
#                   Go does. Only results that were refusals change; the
#                   header lists the new decision. Before that:
#   Semantics.lean  5bb795e0... 2026-11-02: `&p` checks that the location
#                   exists: `evalExpr`'s `.addr` arm reads it (`readLoc`)
#                   and gives no result if the read fails, so `&a[len]`
#                   stops where Go panics even when the pointer is never
#                   used. Only results that were not Go's become refusals;
#                   every other result is unchanged. `resolvePlace`'s
#                   docstring corrected to match. Before that:
#   Semantics.lean  f610373b... 2026-11-01: `int8`: the operator record
#                   `i8Ops`, its literal bound (`coerceLit`, `n < 2 ^ 7`),
#                   shift count, shifts (arithmetic `>>`, saturating at 8),
#                   unary `^` and `-`, `==` and the ordered comparisons,
#                   `min`, `sameKind`, its zero value, the identity
#                   `int8(x)` and Prelude's ten new conversions in
#                   `convVal`. Each arm only adds `.i8`/`.int8` cases that
#                   were refusals; every other result is unchanged. Three
#                   stale docstrings corrected (the loop rule, `sameKind`,
#                   the equality note on errors). Before that:
#   Semantics.lean  5b5d6b77... 2026-11-01: `==` and `!=` on arrays,
#                   structs and pointers (`eqComparable`: element by
#                   element, field by field, pointers by location), refused
#                   on a value that is not comparable (a slice, an error, or
#                   an aggregate holding one); `&&` as `.and` on two bools,
#                   both operands evaluated; the slice literal `sliceLit`,
#                   evaluated only as a whole right-hand side into a fresh
#                   heap cell, refusing a frame pointer, mixed kinds and no
#                   elements. Every result that was a value is unchanged.
#                   Before that:
#   Semantics.lean  fced3f63... 2026-10-31: `convVal` applies Prelude's
#                   `u8_to_int` to `int(b)` and `int64(b)` of a byte (the
#                   docs count twelve rules). Before that:
#   Semantics.lean  d8d6c2e5... 2026-10-31: signed `/` and `%` in the `int32`
#                   and `int64` records, with Go's rules as (A5) states
#                   them (truncation toward zero, the remainder with the
#                   dividend's sign, `MinInt / -1 = MinInt`); a zero divisor
#                   is still refused. Before that:
#   Semantics.lean  d5b91844... 2026-10-31: the conditional break `brkIf c`
#                   (`broke` when `c` is true); the pointer conversion
#                   accepts only pointers to arrays. Before that:
#   Semantics.lean  d3d738ca... 2026-10-31: heap slices (`hslice`): index,
#                   `len`, `cap`, slicing a heap pointer or slice with
#                   Go's bound checks (a frame pointer is refused), the
#                   `sliceIdx` place, `copy` reading before writing, and
#                   `make` as a whole right-hand side; errors compared
#                   with nil only; unsigned `/` and `%` (A5), a zero
#                   divisor refused; the pointer conversion; `break` as
#                   `Flow.broke`, absorbed by the list holding the loop;
#                   `forRange`, `store2` and `varDeclHeap`. The store
#                   slice `sl` is unchanged. Before that:
#   Semantics.lean  e2fe846f... 2026-10-31: the heap and calls that return
#                   values. Places resolve to a `Loc` (a frame location or
#                   a heap cell and path); `reqNoPtr` refuses frame pointers
#                   only, so a heap pointer may be stored; `newObj` and
#                   `global` are evaluated only as a whole right-hand side
#                   (`evalRhs`) and refused by `evalExpr` elsewhere;
#                   `strctLit` evaluates its fields; `Calls` returns the
#                   callee's value with the state; the new `callTo` writes
#                   it (`writeResult`). Before that:
#   Semantics.lean  d2a2d8bf... 2026-10-30: comment-only change (the header
#                   names the whole trusted surface; `addrShadowFree` is
#                   described as a defensive check). Before that:
#   Semantics.lean  0d3b6618... 2026-10-30: comment-only change (wording in
#                   comments and docstrings; no code or statement touched).
#                   Before that:
#   Semantics.lean  c77b4e99... 2026-10-30: `convVal` uses Prelude's three
#                   new conversions (and its docs count eleven rules). Before
#                   that:
#   Semantics.lean  c8054abe... Phase 1: arrays and one-field
#                   structs as values, frame-relative pointers and locations,
#                   tuple assignment from the declared `math/bits` stand-ins,
#                   and call statements through a `Calls` parameter, with
#                   pointers refused where they could outlive their name
#                   (no stored pointer, no dangling return). It was
#                   360ad512... before that, behaviourally identical to 349babf
#                   (5172b56f...) apart from header/docstring text.
#   Value.lean      58a084a5... 2026-11-11: `GoValue.u16` (a `uint16`), last,
#                   so every earlier constructor keeps its index, with its
#                   `eqDec` arm. Before that:
#   Value.lean      29004af7... 2026-11-11: comment only: wording about how the work was
#                   organised replaced by what it means; no code, statement
#                   or message changed. Before that:
#   Value.lean      0357ee03... 2026-11-06: `GoValue.nilPtr` (Go's nil
#                   pointer) and `GoValue.errVal t v` (an error whose dynamic
#                   type is the declared integer type `t` and whose value is
#                   `v`), after `err`, with their arms of the hand-written
#                   `DecidableEq`; probed by tools/goprobe-nil on go1.24.7
#                   darwin/arm64. Before that:
#   Value.lean      f7d8f01b... 2026-11-01: `GoValue.i8` (an `int8`), with
#                   its arm of the hand-written `DecidableEq`. Before that:
#   Value.lean      fc7ce3db... 2026-10-31: `GoValue.hslice` (a slice of a
#                   heap cell's array) and `GoValue.err` (an `error`, `none`
#                   being nil). Before that:
#   Value.lean      10daabc7... 2026-10-31: `GoValue.hptr` (a heap cell and
#                   a path), and `State.heap` and `State.globals`, both
#                   defaulting to empty. Before that:
#   Value.lean      27d2028e... 2026-10-30: first pinned; values, the store,
#                   frames and frame-relative pointers, as they stand.
#   Syntax.lean     3f4259d2... 2026-11-11: `GoType.uint16`, last, so every
#                   earlier constructor keeps its index, with its `eqDec`
#                   arm; `GoBinOp`'s docstring says `or` on two bools is
#                   `||`. Before that:
#   Syntax.lean     5b017c0a... 2026-11-06: first pinned, as it stands: the
#                   evaluated tree, with `GoExpr.nilPtr` and `GoExpr.errOf`,
#                   whose docstrings say what they stand for in Go.
#   Bits.lean       e771142a... 2026-10-31: the three `math/bits` built-ins are
#                   no longer marked declared; the docstrings point at the
#                   theorems that equate them with the lowered Go source.
#                   Before that:
#   Bits.lean       be487415... 2026-10-30: first pinned; the three declared
#                   `math/bits` stand-ins, as they stand.
#   Analysis.lean   a2597ab6... 2026-11-11: comment only: the "Read-only
#                   bodies" note says the two orders agree on the values
#                   and state of runs that complete, and that when both the
#                   read and the call can stop the run, the call's stop is
#                   the one reported. Before that:
#   Analysis.lean   c612faa0... 2026-11-11: `GoStmt.readOnly` and
#                   `readOnlyList`, new, at the end: a statement writes
#                   nothing its caller can see when it holds no `store`,
#                   `store2` or `storeN` to a place through a pointer or a
#                   heap slice (`GoPlace.indirect`), no `assignIdx`,
#                   `copyTo`, `appendTo` or `appendSpread`, no `call`,
#                   `callTo` or `tuple`, and no `varDeclHeap`, recursing
#                   into loops and branches. For lowering's read-only
#                   callees. No existing definition changes. Before that:
#   Analysis.lean   8987c40f... 2026-11-11: comment only: wording about how the work was
#                   organised replaced by what it means; no code, statement
#                   or message changed. Before that:
#   Analysis.lean   5344529c... 2026-11-06: arms for the expressions `nilPtr`
#                   (reads nothing) and `errOf` (reads its operand) in
#                   `vars`, `readsStore`, `addrRoots` and `slicedRoots`. No
#                   existing arm changes. Before that:
#   Analysis.lean   db7f045c... 2026-11-05: `writesStore` of a `storeN` whose
#                   targets are all bare variables is `false`: it rebinds
#                   those names in the current frame, which `assigned`
#                   counts, and writes no location (as `assign`); with any
#                   other target it is still a store write. `GoPlace.isVar`
#                   is new. So a counted loop bounded by a field may end its
#                   body in `s0, s1, s2, s3 = t0, t1, t2, t3`. Before that:
#   Analysis.lean   3a139c08... 2026-11-05: comment-only. `addrShadowFree`'s
#                   docstring says lowering's heap move of a sliced `:=`
#                   array relies on it. No definition changes. Before that:
#   Analysis.lean   6a053ac9... 2026-11-04: arms for `appendTo`,
#                   `appendSpread`, `storeN` and `defineN` in `assigned` (the
#                   left-hand side's or each target's root), `writesStore`
#                   (append and `storeN` write), `writesIndirect` (append,
#                   and `storeN` through an indirect target), `addrRoots`,
#                   `declared` (an append to a plain local, `defineN`'s
#                   names) and `heapArrays`. `loopBoundSafe` is unchanged.
#                   Before that:
#   Analysis.lean   77688a09... 2026-11-04: arms for `ifElse` and `forCond`
#                   in `assigned`, `writesStore`, `writesIndirect`,
#                   `addrRoots`, `declared` and `heapArrays`: each walks
#                   both branches, or the loop body, and the condition
#                   where it reads addresses. `loopBoundSafe` is unchanged,
#                   and sees through the new forms by these walks. Before
#                   that:
#   Analysis.lean   7758c897... 2026-11-02: arms for `boolLit` (`true` and
#                   `false` read no local and no location, take no address
#                   and slice nothing). `loopBoundSafe` is unchanged.
#                   Before that:
#   Analysis.lean   587caccb... 2026-11-01: arms for `sliceLit` (it reads
#                   its elements, takes their addresses and slices, and is
#                   counted as a store read, as it allocates); `heapArrays`
#                   names the root of every address a statement takes, in
#                   conditions, place operands and loop operands too, not
#                   only in call arguments and written values.
#                   `loopBoundSafe` is unchanged. Before that:
#   Analysis.lean   aa47809d... 2026-10-31: `loopBoundSafe` also admits a
#                   body that calls or writes through a pointer when the
#                   bound reads no location and only names whose address
#                   the body never takes (`len(v)/2` over a body writing
#                   elements of `v`); `heapArrays` names the local arrays
#                   that are sliced, or whose address a call receives or a
#                   value holds. Before that:
#   Analysis.lean   b14969ef... 2026-10-31: arms for `brkIf`: it reads its
#                   condition (`addrRoots`) and assigns, writes and
#                   declares nothing. Before that:
#   Analysis.lean   3da03e76... 2026-10-31: an arm for each new syntax form,
#                   forced by the exhaustive matches, each over-
#                   approximating: `forRange` walks its body and counts its
#                   variables as declared and assigned; `store2` counts
#                   both targets; a write to a heap slice element, `copy`
#                   and `varDeclHeap` are store writes and indirect writes;
#                   slicing, the pointer conversion and `make` read the
#                   store; `varDeclHeap` declares its name. `loopBoundSafe`
#                   is unchanged. Before that:
#   Analysis.lean   94d24485... 2026-10-31: `loopBoundSafe` admits a loop
#                   body that calls or writes through a pointer when the
#                   bound is a constant (`GoExpr.isLitBound`) and the body
#                   never takes the counter's address. Before that:
#   Analysis.lean   f0c313fe... 2026-10-31: an arm for each new syntax form,
#                   forced by the exhaustive matches: `newObj`, `global` and
#                   `strctLit` in the expression walks, and `callTo` counted
#                   as a call (a store write and an indirect write, so a
#                   loop body containing one is still refused) and, with a
#                   plain local on the left, as a declaration. Before that:
#   Analysis.lean   fe5976cb... 2026-10-30: first pinned, after a comment-only
#                   change (`addrShadowFree` described as defensive).
#   Program.lean    ca549286... 2026-11-04: a package variable's
#                   initialiser may be the slice literal `sliceLit t es`,
#                   which stands for the array literal of a package table
#                   (`var x = [N]T{…}`): the cell holds the array of the
#                   elements' values (`initVal`, with `evalElems`), each of
#                   `t`'s kind, `t` with a zero value and the literal not
#                   empty, so `global x` points at the array. Before, such
#                   an initialiser was refused (`evalExpr` gives a slice
#                   literal no value); every other initialiser is evaluated
#                   as before, and `runProg` is unchanged. Before that:
#   Program.lean    2f813864... 2026-10-31: `runPkgs` also refuses a
#                   qualified function name that linking defines twice.
#                   Before that:
#   Program.lean    5f781537... 2026-10-31: programs made of several
#                   packages: `GoPackage`, and `linkFuncs`, `linkGlobals`
#                   and `runPkgs`, which qualify each name with its package.
#                   `runProg` and `runProgWith` are unchanged. Before that:
#   Program.lean    469ecc05... 2026-10-31: `callWith` passes the callee's
#                   value back; `runProgWith` allocates package variables in
#                   the heap and then runs `runProg`, which is unchanged.
#                   Before that:
#   Program.lean    5badda73... 2026-10-30: first pinned, after a comment-only
#                   change (`invoke`'s docstring on `addrShadowFree`).
#   Lower.lean      6ce46920... 2026-11-11: `Lower.readOnlyLinked pk prog`,
#                   new: each name `Pkg.readOnly` lists is linked by
#                   `prog` (`prog.lookup`, the body `invoke` runs) to a body
#                   `Analysis.readOnly` accepts, a name not linked failing;
#                   `Pkg.readOnly`'s docstring says the rule is sound only
#                   for a program where it holds. `callsOnly` lists every
#                   statement form instead of ending in `_`, with the same
#                   value on each. Docstrings say the two orders agree on
#                   the values and state of runs that complete, and that
#                   when both the read and the call can stop the run, the
#                   call's stop is the one reported. No translation and no
#                   refusal changes. Before that:
#   Lower.lean      77a5a03f... 2026-11-11: read-only callees, for
#                   `y.low ^= byteorder.BEUint64(blocks)`. `Pkg.readOnly`
#                   (default empty) lists functions by the name a body
#                   calls them, each with its lowered body, set by
#                   `Pkg.withReadOnly`; `Analysis.readOnly` of a `GoFunc` is
#                   `GoStmt.readOnlyList` of its body. `lowerFnCore` first
#                   refuses (construct `readOnly`, the callee named by
#                   `notReadOnly`) when a listed body is not read-only.
#                   `Scope.late` keeps each statement's late reads
#                   (`lateReads`, unchanged) with the lowered statements
#                   they came from (`fstmts`; `lateGroup` in
#                   `Scope.lateThree` and `guardedRet`), and the order check
#                   (`lateOk`) passes a group whose calls, in blocks and
#                   loops too (`callsOnlyList`), are all of listed names
#                   (`readOnlyCalls`, false when none is listed); every
#                   other read is checked as before. With
#                   `Pkg.readOnly` empty every translation, and the order
#                   check's refusal text, is unchanged. Before that:
#   Lower.lean      bf732c5d... 2026-11-11: the lowering forms of AES-GCM's
#                   core. A package variable `var x = []T{c…}` of constants
#                   (`T` an integer type or `uint16`, each constant below
#                   2^16 typed `conv uint16`) is a package table of its
#                   length (`pkgTable`), as `[N]T{…}` is; `var x =
#                   errors.New("m")` is a package variable of type `error`
#                   whose cell holds `errNew m` (`pkgVar`), read through its
#                   cell (`global x`, then a load: `lift`, `rhs`;
#                   `keepWhole` and `argExpr` never pass its address). A
#                   guarded return whose values need a lift lowers to
#                   `ifElse c (lifts ++ [ret …]) []` (`guardedRet`), where
#                   it was refused (Tests/Lower.lean's guard re-pinned). In
#                   `a[i] = v` and `a[i] op= v` (`assignOne`,
#                   `compoundAt`) the calls of the index `i` are lifted
#                   before the value's (`liftIndexCall`); a target whose
#                   index holds no call is translated as before. `t := a[i]`
#                   gives `t` the element type `S` when `a` is `[N]S`,
#                   `*[N]S` or `[]S` and `S` a struct (`rhs`'s
#                   `indexElem?`). `nilCmp` refuses `x == nil` for a
#                   `uint16` `x`; `varType`'s docstring names `uint16`;
#                   `isCallStmt` moved earlier. Every other refusal pinned
#                   before keeps its text, and every derived function
#                   lowers to the same tree. Before that:
#   Lower.lean      ea9c722d... 2026-11-11: `uint16` and `||`, for AES-GCM.
#                   `uint16` is a basic type (`basicType?`, `stypeOf`,
#                   `zeroLit`), so a parameter, local or table of it
#                   resolves, and, as a type name, it may not name a local
#                   (`nameOk`); no conversion to it is lowered (`expr` keeps
#                   its old refusal text, "call of uint16 (want len, min or
#                   a conversion)", which the mlkem guards pin; `namedConv`
#                   refuses with "conversion to uint16 (a uint16 is only
#                   read and widened to uint64)"). `isIntType` and `litFits`
#                   are unchanged. In a whole function `||` is `.or`
#                   (`fBinOp?`), admitted on bools beside `==`, `!=` and `&&`
#                   (the refusal text for other operators is unchanged), and
#                   `lift` refuses a call, `new(T)` or package variable in
#                   its right operand, as for `&&`. `lower` and `binOp?` are
#                   unchanged and still refuse `||`. Every function lowered
#                   before lowers to the same tree. Before that:
#   Lower.lean      4df8e998... 2026-11-06: every package-level declaration
#                   named like one of go1.24.7's predeclared identifiers is
#                   refused by name (`predeclaredIdent`, `declNameOk`): the
#                   22 type names, `true`, `false`, `iota`, `nil`, and the
#                   builtins `append`, `cap`, `clear`, `close`, `complex`,
#                   `copy`, `delete`, `imag`, `len`, `make`, `max`, `min`,
#                   `new`, `panic`, `print`, `println`, `real`, `recover`.
#                   A plain function so named is refused in `sigKey`, which
#                   every table of a package's functions goes through
#                   (`sigTableOf`, `resultTableOf`, `variadicOf`,
#                   `extTableOf`); a constant or variable in
#                   `pkgDeclsFrom`; a type in `typeTableFrom` (the 22 type
#                   names keep their earlier refusal). A method may carry
#                   such a name: it shadows nothing. Go lets a package
#                   shadow a predeclared identifier, and lowering reads
#                   `min(a, b)`, `uint8(n)`, `len`, `make` as the builtin or
#                   conversion without consulting the package. The spread
#                   `append(s, xs...)` onto a slice whose element type
#                   lowering does not know is refused (`appendParts`), as
#                   the one-by-one form is, so now every argument and every
#                   appended element or source is checked against a type
#                   lowering has, or the call or `append` is refused. Every
#                   derived tree is unchanged. Before that:
#   Lower.lean      cac619da... 2026-11-06: a call of a function whose
#                   signature is not in the signature table is refused,
#                   whatever its arguments (`checkArgs`; a method's already
#                   was, by `methodKey`), and so is an `append` to a slice
#                   whose element type lowering does not know
#                   (`appendParts`). `nonErrorArg`, `nonErrorType` and
#                   `builtinScalar` are gone: no argument's translation
#                   tells it apart from a typed error, since `(*T)(p)`
#                   lowers to the bare `p`. A type declared under one of
#                   Go's predeclared type names (`bool`, `byte`, `rune`,
#                   `string`, `error`, `int`, `int8`..`int64`, `uint`,
#                   `uint8`..`uint64`, `uintptr`, `float32`, `float64`,
#                   `complex64`, `complex128`, `any`, `comparable`) is
#                   refused by name when the type table is built
#                   (`typeTableFrom`, `predeclaredTypeName`), since
#                   `resolve` and `resolveDecl` read such a name as the
#                   predeclared type. With the earlier entries: every place
#                   that gives a value the type `error`, a returned result
#                   included (`retSlot`), accepts only the nil error,
#                   `errors.New`, a returned `errOf`, or a name or place
#                   lowering knows to be an `error`; and every argument and
#                   every element appended one by one is checked against a
#                   type lowering has, or the call or `append` is refused
#                   (the spread `append(s, xs...)` onto a slice of unknown
#                   element type still passed, unchecked: Go requires `xs`
#                   to be assignable to `s`'s type, so no new value entered
#                   an `error` that way). A package function, constant or
#                   variable named like a predeclared identifier (`func
#                   min`) was still accepted, and a call of it read as the
#                   builtin. Every derived tree is unchanged. Before that:
#   Lower.lean      2864ca05... 2026-11-06: `nonErrorArg` clears only a bool (a
#                   comparison, `true`, `false`), `len`, `cap`, and a
#                   PARAMETER, or a slice expression of one, whose type as
#                   the signature writes it is a predeclared non-error type,
#                   an array or slice of one, or a pointer to one of those
#                   (`nonErrorType`, `builtinScalar`). No local is cleared,
#                   since a local's scope type may be rebuilt from a
#                   resolved type, and no declared type is, even over a
#                   predeclared one. But a pointer conversion `(*T)(p)` is
#                   lowered to the bare `p` (`ptrConv`), so `(*E)(p)`, `p` a
#                   `*int` parameter, was cleared though `*E` may implement
#                   `error`: a call whose signature is not in the signature
#                   table, and an `append` to a slice of unknown element
#                   type, could still take a typed error that way. And a
#                   type declared under a predeclared name (`type int8 int`)
#                   was accepted, and the name read as the predeclared
#                   type. Every derived tree is unchanged. Before that:
#   Lower.lean      f82f169f... 2026-11-06: the routes into an `error` that
#                   `errOk` did not cover are checked: tuple `=` and a `:=`
#                   redeclaring a block name from a call with several
#                   results (`unpackAssign`, `unpackDefine`), a variadic
#                   call's trailing arguments one by one (`argsErrOk`),
#                   `append` elements of a known element type, and the
#                   elements of an array literal ranged over
#                   (`rangeOperand`). A call whose signature is not in the
#                   signature table, and an `append` to a slice whose
#                   element type lowering does not know, admit only the
#                   arguments or elements `nonErrorArg` clears; but
#                   `nonErrorArg` read a name's type from the scope, which
#                   for a range value, a `:=` from a call or a slice, and a
#                   table temporary is rebuilt from the resolved type and
#                   reads a declared `E` as `int`, and it cleared any slice
#                   expression; so a value of a declared type with an
#                   `Error` method could still pass there. `nil == nil` and
#                   `nil != nil` are refused (`nilCmp`). Every derived tree
#                   is unchanged. Before that:
#   Lower.lean      a38b587d... 2026-11-06: `errOk` refuses, where a value is
#                   given the type `error`, anything but the nil error,
#                   `errors.New`, or a name or place lowering knows to be an
#                   `error`, at these places: a call argument of this
#                   package when its signature is known, of another
#                   package, a typed `var`, `=` to a name, field or element
#                   (one, two or more targets), a `:=` redeclaring a block
#                   name from values, and a struct field, keyed or
#                   positional. It did not cover a call whose signature is
#                   unknown, tuple `=` and `:=` from a call with several
#                   results, variadic trailing arguments, `append` elements
#                   or the elements of an array literal ranged over.
#                   `p == nil` and `p != nil`, `p` known to be a pointer,
#                   compare against `nilPtr` (`nilCmp`); `nil` against a
#                   value known to be an integer or a `bool` is refused.
#                   Every derived tree is unchanged. Before that:
#   Lower.lean      1242d782... 2026-11-06: each returned result is checked
#                   against its result type (`retSlot`, in `retValues`,
#                   `retOne` and a guarded return): `nil` where a pointer is
#                   wanted is `nilPtr`, and `T(e)`, `T` a declared type over
#                   an integer type `u`, where an `error` is wanted is
#                   `errOf "T" (conv u e)`. Both were accepted before as
#                   values Go does not have (the nil error, a plain
#                   integer). Any other value in an `error` slot must be an
#                   error form or a name known to be an `error`, and a name
#                   known to be an `error` is refused in any other slot.
#                   `typedLit` refuses `nil` and the error forms wherever a
#                   type other than `error` is given, and a form that is not
#                   an error's (a conversion, an operator, a bool, an
#                   address, an allocation) wherever an `error` is;
#                   `defaultLit` keeps the six places that only give an
#                   untyped constant Go's default type (`x := e`, `var x =
#                   e`, `_ = e`) as they were; `callArgs` gives a call's
#                   `nil` arguments their parameter types. Arms for the two
#                   new expressions in `eraseRes`, `stable` and `promoteE`.
#                   Every derived tree is unchanged. Before that:
#   Lower.lean      db5b2ff2... 2026-11-06: the promoted-field search refuses
#                   an embedded field whose type is not declared as a struct
#                   type written out (`type A B`, `type A = B`, a non-struct
#                   or undeclared type), where it skipped it: skipping could
#                   take a deeper field where Go takes the shallower one
#                   through it (`promoteStep`). The three-clause loop's
#                   assembly, shared by `forThree` and a counted loop with a
#                   lifted bound, is one pair of helpers (`threeCond`,
#                   `threeFinish`); the trees are unchanged. Before that:
#   Lower.lean      bd925b8b... 2026-11-05: for crypto/internal/fips140/aes.
#                   Promoted fields: a selector, `&x.f` or a target `x.f` not
#                   found among the struct's own fields is resolved through
#                   its embedded fields (a field named by its own named
#                   type) at the shallowest depth, the place spelled out one
#                   direct selection per step; two candidates at that depth
#                   are refused (`promoted?`, `selPath`, `selField`,
#                   `promotedSel`). The new surface form `forThree` (the
#                   three-clause loop that is not the counted loop) is
#                   refused by `stmt` and translated by `fstmt` as a block
#                   holding the init and a condition loop whose body ends in
#                   the post statement (`x++` as `x += 1`); a condition that
#                   needs lifting is lifted to the top of the loop body
#                   behind `if c {} else { break }`, as is a counted loop's
#                   bound that needs lifting; a body that declares a name the
#                   post statement reads, and a loop that takes the address
#                   of a name its init declares, are refused (`threeLoop`,
#                   `postStmt`, `compoundVar`, `lateThree`). `return f(…)`
#                   of a call with several results, in a function with the
#                   same result types, through a temporary holding the
#                   struct of results (`retOne`). Before that:
#   Lower.lean      85a4e2db... 2026-11-05: comment-only. `stmtReads`' notes
#                   say which new forms lowering emits (`defineN` never);
#                   `splitDef`'s docstring says its rewrite relies on
#                   `addrShadowFree`; `pkgTable`'s docstring rewrapped. No
#                   definition changes. Before that:
#   Lower.lean      4b6c0881... 2026-11-05: `pkgTable` refuses a package
#                   table of length 0 (`var x = [0]T{}`, or `[...]T{}`),
#                   which `allocGlobals` would refuse at load time; no
#                   other table and no other function changes. Before
#                   that:
#   Lower.lean      cf298834... 2026-11-04: the forms of the SHA-512
#                   hashing path. A package variable `var x = [N]T{…}`,
#                   `T` an integer type with exactly `N` unkeyed constant
#                   elements, is a package table (`Pkg.tables`,
#                   `pkgTable`; its initialiser the slice literal of the
#                   elements); its one lowered use is the element read
#                   `x[i]` (`liftTable`: a temporary takes the cell, a
#                   second the element), `&x[i]` is refused by name and
#                   every other use falls to the existing refusals, and no
#                   name may shadow a table (`nameOk`). The order check lets
#                   such an element read through after a call, checking its
#                   index (`tabElemOk`, `tabPtrs`). `for i := k; i < b;
#                   i++` with `k ≠ 0` and a body that reads `i` counts a
#                   fresh temporary from 0 and starts each iteration with
#                   `i := t + k` (`fromLoop`); a body that assigns `i` is
#                   refused (Tests/Lower.lean's guard that pinned the old
#                   refusal of such a loop now pins its translation). In a
#                   program a `:=` local of array type of the body's own
#                   block (`arrLocals`, from the scope's locals) that is
#                   sliced or whose address is passed or stored is
#                   declared `var x T; x = e` first (`splitDefs`,
#                   `splitHeapDefs`, `heapBody`), so it moves to the heap as
#                   a `var` array does. Each changes only what was refused
#                   before (a table declaration, a counter-reading `forFrom`)
#                   or a program body with such a `:=` array; a derived-tree
#                   fingerprint over every library `GoFunc` and `List
#                   GoStmt` constant before and after shows every function
#                   that lowered before lowers to the same tree. Before
#                   that:
#   Lower.lean      bf715b1f... 2026-11-04: an untyped constant argument
#                   is typed from the callee's parameter when it is
#                   negated too: `-n` (`neg (lit n)`) is `neg (conv T (lit
#                   n))` for a signed `T` that `n` fits, `-0` is that at
#                   any integer type, and any other negative constant is
#                   refused, as is a signed type's least value (which Go
#                   accepts, refused rather than written another way)
#                   (`typedArg`, used by `typedArgs`; `callArgs` checks
#                   `isConstArg`). In a package whose package table holds
#                   `bits`, a call `bits.F(…)` used as a value is a call
#                   into that package, lifted like any other (`lift` looks
#                   up the package table first; `needsLift`); the tuple
#                   assignment `x, y = bits.F(…)` is unchanged, and with no
#                   `bits` in the table the refusal is as before. No
#                   pinned source passes a negative constant argument
#                   except sha512's `bits.RotateLeft64(v1, -19)`, so every
#                   function that lowered before lowers to the same tree.
#                   Before that:
#   Lower.lean      a5252bde... 2026-11-04: a sliced field or element
#                   carries its element type: `slicedElem?` reads it from
#                   the operand's place (`placeType?`, `exprType?`), and
#                   `sliceElem?` falls back to it, so `sliceOk`, `copy` and
#                   `append` check `d.x[:]` as they check a sliced name. A
#                   sliced field or element whose element type is not known
#                   is refused. `l = copy(…)` is refused when the type of
#                   `l` is not known (before, only when it was known and
#                   not `int`). The refusal detail of `append` used as a
#                   value names the translated forms. The header's
#                   `sliceOk` bullet says which slices are checked. Every
#                   function that lowered before lowers to the same tree.
#                   Before that:
#   Lower.lean      af6f2f69... 2026-11-04: the general `if`, `switch`, the
#                   condition loop, n-way assignment and `append` lowered.
#                   `lowerProgFn`/`lowerFn`: any `if` block but `if c {
#                   break }` (still `brkIf`), with or without `else`, is
#                   `ifElse`, the condition's calls lifted first; `for c`
#                   is `forCond`, nothing lifted from its condition (a
#                   condition that would need it is refused); `switch` is
#                   an `ifElse` chain, cases in order, `default` last, clause
#                   bodies outside any loop (a `break` there refused), a case
#                   expression needing a lift refused, no case clause or two
#                   `default`s refused; `panic("msg")` is `ifPanic` on
#                   `true`; three or more targets are `storeN`; in a
#                   program `x = append(…)`, `x := append(…)` (into a fresh
#                   temporary, then declared) and `return append(…)` are
#                   `appendTo`/`appendSpread`; `l = copy(…)` is `copyTo`
#                   into `l`; a field or element is an assignment target
#                   (`target` follows `splace`) and is sliced
#                   (`d.x[n:]`); a bare `return` with a named result
#                   redeclared is refused. `lower` refuses each new surface
#                   form by name. The `x := e`, `l = e`, `return e` and
#                   multi-name arms moved, unchanged, into functions of their
#                   own (`defineOne`, `defineRest`, `assignOne`,
#                   `assignRest`, `retOne`) so that `fstmt` stays as cheap to
#                   unfold as before. Every function that lowered before
#                   lowers to the same tree; every previously accepted text
#                   has the tree it had. Before that:
#   Lower.lean      e0c54d7f... 2026-11-04: arms for the new evaluated
#                   forms `appendTo`, `appendSpread`, `storeN` and `defineN`:
#                   `stmtReads` lists every place by its address and every
#                   operand, and `promoteS` promotes through them. No new
#                   form is lowered (`append` is still refused); every
#                   function lowers to the same tree. Before that:
#   Lower.lean      561d6012... 2026-11-04: arms for the new evaluated
#                   forms `ifElse` and `forCond`: `stmtReads` lists the
#                   condition, `stmtMentions` walks the condition and the
#                   branches or body, `promoteS` promotes through them, and
#                   `arrayDecls` and `structDecls` look inside them. No new
#                   form is lowered; every function lowers to the same tree.
#                   Before that:
#   Lower.lean      46bbf8fc... 2026-11-02: for the nistec points. `bool` is
#                   a type (`resolve`, `typeName?`, `stypeOf`, `zeroLit`),
#                   `true` and `false` not shadowed are `boolLit`, and in a
#                   program arithmetic on a `bool` name or constant and its
#                   conversion are refused (`Scope.bools`, `isBoolE`). A
#                   keyed struct literal may leave fields out, its keys in
#                   declaration order: each is its zero value, and `&T{…}`
#                   stores only the fields named (`arrangeKeyed`,
#                   `zeroFill`, `fkeyedVals`). `&T{…}` for a struct with a
#                   pointer in it, which `new` cannot make, is built whole
#                   in a fresh one-element slice cell and is the address of
#                   that element. `for i := k; i < b; i++` with `k ≠ 0` and
#                   `b` not a constant counts `min(b, b - k)`, Go's count
#                   for every `b`. In a program a field's value or address
#                   passed, assigned or returned with a different number of
#                   pointers in front of its type than wanted is refused
#                   (`argsPtrOk`, `valuePtrOk`). `sigTable` refuses two
#                   functions with one key (`Lower.firstDup`, which
#                   compares `Lower.keyParts`).
#                   Every function lowered before lowers to the same tree.
#                   Before that:
#   Lower.lean      1eee8b2f... 2026-11-01: for the edwards25519 lookup
#                   tables. `int8` is a basic type (`basicType?`,
#                   `isIntType`, `litFits` with `n < 2 ^ 7`, `stypeOf`,
#                   `zeroLit`); a value read of an element of a field or
#                   of an element (`v.points[x/2]`) is a load of the place
#                   `splace` gives the operand, then the element, as
#                   `splace` takes an index. The order check is unchanged:
#                   a method call on `a.f[e]` is accepted only when no call
#                   among its arguments can change what the receiver reads
#                   (`stable`). Every function lowered before lowers to the
#                   same tree. Before that:
#   Lower.lean      facb452e... 2026-11-01: for the edwards25519 points.
#                   Places followed through the package's type declarations
#                   as written (`Pkg.decls`, `splace`): a field of a field
#                   or of an element and its address, and a method called on
#                   one, keyed by the field's declared type, which must
#                   resolve to the type table's. `T{}` is the zero value and
#                   `x := T{}` is `var x T`. `==` refused on a type holding
#                   a slice; `&&`, with no call lifted out of its right
#                   operand; a blank range key as a fresh temporary. A call
#                   of a variadic function (`Pkg.variadic`, from
#                   `SSig.variadic`) passes its trailing arguments as one
#                   slice literal; any other call of a package function must
#                   have one argument per parameter; another package's
#                   variadic function has no package-table entry. In a
#                   package that asks for it (`Pkg.heapStructs`), struct
#                   locals whose address is taken are declared on the heap,
#                   and a local whose address is taken but which cannot be
#                   moved there is refused. Every function lowered before
#                   lowers to the same tree. Before that:
#   Lower.lean      29dbffb9... 2026-10-31: every named result, declared or
#                   not, is checked by `nameOk`, so none can shadow a package
#                   constant or variable (before, an undeclared pointer
#                   result named like a package variable was read as that
#                   variable); a body that names an undeclared pointer or
#                   slice result anywhere, a bare `return` included, is
#                   refused. Before that:
#   Lower.lean      b963c0ec... 2026-10-31: two changes the edwards25519
#                   field's `IsNegative` and `SqrtRatio` need. The order
#                   check leaves out an element read `t[i]` of the result
#                   `t` of a statement's only call when no call follows it
#                   (`int(v.Bytes()[0] & 1)`), since Go reads it after the
#                   call too; its index is still checked (`afterCallReads`).
#                   In a program, a named result of pointer or slice type
#                   is not declared (`declaredResults`): its zero value is
#                   `nil`, which no value models, so a body naming it is
#                   refused and a bare `return` stops evaluation. Before
#                   that:
#   Lower.lean      0eaf2526... 2026-10-31: `lowerFn` and `lowerProgFn`
#                   translate slice expressions, `len` of an array, `cap`,
#                   `make([]T, k)` with a constant `k`, `copy`, `range` over
#                   an array, a slice or an array literal, `break` and
#                   `if c { break }` inside a loop, two-target assignment
#                   (`store2`), `a, b := e1, e2`, `/` and `%`, `errors.New`
#                   of a constant string and `nil`; in a program, slice
#                   element writes are heap-slice stores and `_ = e` is
#                   evaluated. Sliced local arrays, and those whose address
#                   a call receives, are declared on the heap. Calls `p.F`
#                   resolve through a package table, and a named package
#                   calls its own functions by their qualified names. A
#                   slice never goes where another element type is wanted.
#                   The loop check follows `loopBoundSafe`. `lower` is
#                   unchanged and refuses the new surface forms by name.
#                   Before that:
#   Lower.lean      a73af639... 2026-10-31: a `stmtReads` arm for `brkIf`
#                   (its condition). No new form is lowered. Before that:
#   Lower.lean      e183d2d6... 2026-10-31: minimal arms for the new syntax
#                   forms in `stmtReads`, `stmtMentions`, `stable` and the
#                   place walks: every operand read, never stable. No new
#                   form is lowered. Before that:
#   Lower.lean      d56e593f... 2026-10-31: the order check also covers the
#                   reads a statement makes before its first lifted call
#                   (the fields of an `&T{…}` built ahead of a call in a
#                   later operand, which gc reads after it), and `lowerFn`,
#                   which knows no package, lifts nothing. Before that:
#   Lower.lean      e025cbf9... 2026-10-31: `lowerProgFn`, with a package
#                   (`Pkg`, from `pkgOf`), lifts calls used as values,
#                   `new(T)`, `&T{…}` and package variables into fresh
#                   temporaries, left to right and innermost first, and
#                   refuses an operand read after a lifted call that a call
#                   could change; several results are one struct (`%r0`, …).
#                   `lowerFn` and `lowerProgFn` both translate field reads
#                   and writes, `*p` as a value, value receivers, struct
#                   literals, `var` with several names or a value, typed
#                   constants, constant folding of two untyped operands, and
#                   counted loops (from a constant start too) under the
#                   evaluator's bound check. The new surface forms `varInit`,
#                   `typedConst` and `forFrom` have arms in `stmt`. Before
#                   that:
#   Lower.lean      37d8b290... 2026-10-31: named results become locals
#                   declared at the start of the body (`resultNames` names
#                   them) and a bare `return` is `retVoid`; a `return e` with
#                   named results is refused. A local `const x = e` is folded
#                   in Go's untyped integer arithmetic and each use becomes
#                   `lit k`; the new `SStmt.constDecl` has an arm in `stmt`
#                   and `fstmt`. Before that:
#   Lower.lean      379dc654... 2026-10-30: first pinned, after a comment-only
#                   change (one clause on `addrShadowFree`).
#
# Format: "<sha256>  <path>", exactly `sha256sum` output.
TRUSTED_SHA256=(
  "272af72490cebefef19b19ded3447508feb1e73daf80d07b9a31059c85ffd175  GoFips140Lean/Go/Prelude.lean"
  "fa331aeb53eeea5511ac4a38856880b263fdbbd1623cf505f6dd1a9ea9f487ba  GoFips140Lean/Go/Semantics.lean"
  "58a084a503b714dd57fa7d722432e779018009f912d9bf581226debf6865f456  GoFips140Lean/Go/Value.lean"
  "e771142a327d26636aae5c8b63ae4c00732b19677a4f32a03806a385d970eae2  GoFips140Lean/Go/Bits.lean"
  "a2597ab6db4afd08b9b158bcc93c6ef439ed5d8298d199462ddc33f431755e66  GoFips140Lean/Go/Analysis.lean"
  "ca549286f3adc88bcf2b2b2912c993736522515b381cbb1c46135e7ea39064ac  GoFips140Lean/Go/Program.lean"
  "6ce46920ba8df69054aa2992a6d3c49190465db37e8d53445ed515f0d011f184  GoFips140Lean/Go/Lower.lean"
  "3f4259d20ab8fefa8ab2ddcd681911726de122046b5d04c09f5ebf691ff3868d  GoFips140Lean/Go/Syntax.lean"
)

# sha256 of a file, with whichever tool this platform has (macOS ships
# `shasum`, ubuntu-latest ships both).
sha256_of() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -d' ' -f1
  else shasum -a 256 "$1" | cut -d' ' -f1; fi
}

check_trusted() {
  local entry want path have
  for entry in "${TRUSTED_SHA256[@]}"; do
    want="${entry%%  *}"; path="${entry#*  }"
    if [[ ! -f "$path" ]]; then
      fail "[trusted] $path is missing"
      continue
    fi
    have="$(sha256_of "$path")"
    if [[ "$have" != "$want" ]]; then
      fail "[trusted] $path has sha256 $have, recorded $want.
    $path is part of the TRUSTED SURFACE. Changing it is a deliberate
    act: it can change what every theorem means without touching a proof.
    If the change is intended, record the new sha256 in TRUSTED_SHA256 in
    tools/check-axioms.sh in the same commit, and say in the commit message what
    changed and why."
    fi
  done
  echo "axiom gate: [trusted] ${#TRUSTED_SHA256[@]} trusted files checked against their recorded sha256"
}
check_trusted

# ---------------------------------------------------------------------------
# KERNEL CHECKING CANNOT BE SWITCHED OFF. Every footprint above means
# something only if the kernel checked the proof. Lean has an option that
# skips the kernel (`debug.skipKernelTC`) and a function that adds a
# declaration without checking it (`addDeclWithoutChecking`); either would
# let a false theorem through with a clean footprint. So the gate fails on
# any occurrence of either name in the Lean sources or the lakefile, and on
# `addDecl` (which a hand-written command could misuse, for instance by
# passing a bypass option) anywhere except APPROVED_ADDDECL, the file that
# defines `kernel_rfl`. The same rule covers the lower-level entry points
# that also add a declaration to the environment: `addDeclCore`,
# `addDeclAux` and `Environment.add`. Each pattern matches the token however
# it is qualified (`addDecl`, `Lean.addDecl`, `env.addDecl`), as long as no
# identifier character follows it, so `addDeclarationRanges...` is not
# caught. `Environment.add` is matched only when written with its namespace;
# a call through dot notation on an environment value (`env.add ci`) is not
# distinguishable textually from other `.add`s and is not caught. Comments
# count: the check is textual, deliberately.
APPROVED_ADDDECL="GoFips140Lean/Go/KernelRfl.lean"
check_kernel_bypass() {
  local srcs hits bad=0
  srcs="$( { find GoFips140Lean Tests DSLean -name '*.lean'; ls ./*.lean lakefile.toml 2>/dev/null; } | sed 's|^\./||' | LC_ALL=C sort -u)"
  hits="$(echo "$srcs" | xargs grep -nE '(skipKernelTC|addDeclWithoutChecking)' 2>/dev/null)"
  if [[ -n "$hits" ]]; then
    bad=1
    fail "[kernel] a kernel-check bypass is named in the sources:"
    echo "$hits" | sed 's/^/    /'
  fi
  hits="$(echo "$srcs" | grep -vxF "$APPROVED_ADDDECL" | xargs grep -nE '(addDecl|addDeclCore|addDeclAux|Environment\.add)([^A-Za-z0-9_]|$)' 2>/dev/null)"
  if [[ -n "$hits" ]]; then
    bad=1
    fail "[kernel] addDecl, addDeclCore, addDeclAux or Environment.add is named outside $APPROVED_ADDDECL:"
    echo "$hits" | sed 's/^/    /'
  fi
  (( bad == 0 )) && echo "axiom gate: [kernel] no kernel-check bypass; addDecl (and addDeclCore, addDeclAux, Environment.add) only in $APPROVED_ADDDECL"
}
check_kernel_bypass

mkdir -p .build

# The check files are generated from the lists above, so the lists are the only
# thing to edit. They are elaborated against the BUILT modules, so build first:
# a gate that imported stale .oleans would check a theorem set that no longer
# exists. (A no-op when everything is current.)
#
# The memory-heavy modules are built one at a time first, by
# tools/build-heavy.sh (see its header for the list and the figures). The
# parallel `lake build GoFips140Lean Tests` then finds each of them built and
# runs only the lighter modules side by side. Started from a stale build
# without this step, that parallel build overlapped several heavy modules and
# passed 16 GB. With SERIAL_BUILD=1 in the environment, tools/build-heavy.sh
# also builds every other module one at a time, and the parallel build below
# finds nothing left to do: the way to run this gate from a cold build on a
# machine with many cores and 16 GB (see tools/build-heavy.sh).
echo "axiom gate: building the heavy modules one at a time"
heavy_out="$(tools/build-heavy.sh 2>&1)" || {
  echo "axiom gate: FAILED to build the heavy modules"; echo "$heavy_out"; exit 1
}
echo "axiom gate: building GoFips140Lean and Tests"
build_out="$(lake build GoFips140Lean Tests 2>&1)" || {
  echo "axiom gate: FAILED to build"; echo "$build_out"; exit 1
}

# --- Check file 1: the LIBRARY. Imports GoFips140Lean alone. ----------------
{
  echo "import GoFips140Lean"
  for t in "${THEOREMS[@]}"; do echo "#print axioms $t"; done
  emit_enum GoFips140Lean GATE-LIB-THM
  cat <<'EOF'
open Lean in
#eval show CoreM Unit from do
  for m in (← getEnv).header.moduleNames do
    if (`GoFips140Lean).isPrefixOf m then
      IO.println s!"GATE-LIB-MODULE {m}"
EOF
  emit_declared GoFips140Lean GATE-DECLARED-USE defs
} > .build/AxiomCheck.lean

echo
echo "axiom gate: === LIBRARY theorems (GoFips140Lean): checking ${#THEOREMS[@]} ==="
lib_out="$(lake env lean .build/AxiomCheck.lean 2>&1)" || {
  echo "axiom gate: FAILED to elaborate the library check file"; echo "$lib_out"; exit 1
}
echo "$lib_out" | grep -v '^GATE-LIB-THM\|^GATE-LIB-MODULE\|^GATE-DECLARED'
scan_axioms library "$lib_out"
check_modules "$lib_out"
check_complete library GATE-LIB-THM "$lib_out" "${THEOREMS[@]}"

# --- Check file 2: the TESTS. One check file PER MODULE under Tests/. -------
# The test files are independent scripts, not a library: several declare the
# same helper names (`tStore` is defined in more than one), so importing them
# together fails with "environment already contains". Each module is therefore
# elaborated in its own `lean` run, and the results are unioned.
#
# The module list comes from the directory, so a new Tests/ file is covered the
# moment it exists and cannot be forgotten here.
#
# `#gate_axioms` is `#print axioms` that SKIPS a name this module does not
# contain, so the whole TEST_THEOREMS list can be offered to every module and
# each name is printed by the one that declares it. A name that no module
# prints is caught below.
echo
echo "axiom gate: === TESTS theorems (Tests/): checking ${#TEST_THEOREMS[@]} ==="
test_out=""
while read -r mod; do
  {
    echo "import $mod"
    echo "import Lean"
    cat <<'EOF'
open Lean Elab Command in
elab "#gate_axioms " ids:ident* : command => do
  for id in ids do
    if (← getEnv).contains id.getId then
      elabCommand (← `(#print axioms $id))
EOF
    echo "#gate_axioms ${TEST_THEOREMS[*]}"
    emit_enum Tests GATE-TEST-THM
    emit_declared Tests GATE-TEST-DECLARED-USE
  } > .build/AxiomCheckTests.lean
  o="$(lake env lean .build/AxiomCheckTests.lean 2>&1)" || {
    echo "axiom gate: FAILED to elaborate the Tests check file for $mod"; echo "$o"; exit 1
  }
  test_out="${test_out}${o}"$'\n'
done < <(find Tests -name '*.lean' | LC_ALL=C sort | sed 's|\.lean$||; s|/|.|g')
echo "$test_out" | grep -v '^GATE-TEST-THM\|^GATE-TEST-DECLARED' | grep .
for t in "${TEST_THEOREMS[@]}"; do
  echo "$test_out" | grep -qF "'$t' " || fail "[tests] no module printed an axiom footprint for $t"
done
scan_axioms tests "$test_out"
check_declared "$lib_out" "$test_out"
check_complete tests GATE-TEST-THM "$test_out" "${TEST_THEOREMS[@]}"

echo
if (( rc == 0 )); then
  echo "axiom gate: PASS (${#THEOREMS[@]} library + ${#TEST_THEOREMS[@]} Tests theorems; ALLOW_NATIVE has ${#ALLOW_NATIVE[@]} entries)"
else
  echo "axiom gate: FAIL"
fi
exit $rc
