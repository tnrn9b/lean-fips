# Phase 1 gate curve (P-256): implementation plan

Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** For each P-256 Element method (`Add`, `Sub`, `Mul`, `Square`, `Select`), prove in the library that running the lowered Go equals piece 4's function, and derive piece 4's arithmetic fact as a corollary.

**Architecture:**
1. Generated shallow references (`Phase1/P256Ref.lean`) sit between the evaluator and piece 4.
2. `kernel_rfl` proves that the Go run equals the reference.
3. Ordinary proofs show that the reference equals `montMul`, `montSquare`, `modAdd`, `modSub` and `modSelect`. For `Mul`, this goes row by row against `montRow` at n = 4.

**Tech Stack:** Lean 4.35.0 (Mathlib-free), `tools/shallow-go.py`, `Go/KernelRfl.lean`, and the piece 4 library `GoFips140Lean/Arith/`.

**Spec:** `docs/design/specs/2026-10-30-phase1-gate-curve-design.md`

## Global Constraints

- Proofs are kernel-only. Do not use `native_decide` or `bv_decide`; `ALLOW_NATIVE` stays empty.
- Do not edit the seven pinned trusted files (`Go/Prelude.lean`, `Semantics.lean`, `Program.lean`, `Bits.lean`, `Value.lean`, `Analysis.lean`, `Lower.lean`). `DECLARED_COUNT` stays 4.
- Each kernel check must take under 60 s and 16 GB. Run every `lake` or `lean` command as `nohup /tmp/wd.sh LOG zsh -c '…' &` and poll LOG for `EXIT` or `WATCHDOG`; the script kills the run at 16 GB or 20 min. `#eval` every Bool before you `decide` it.
- Write a `#guard` spot-check on Go-generated operands before writing each equality proof. Take the operands from `Tests/FiatKAT.lean`'s P-256 vectors.
- Every new theorem goes in `THEOREMS` (library) or `TEST_THEOREMS`, and its footprint stays within `propext`, `Classical.choice` and `Quot.sound`.
- Run all of these at the end of every task: `lake build` (warning-free), `lake test`, `bash tools/check-axioms.sh`, `normalize-go.py --check`, `--check-scope tools/phase1-set.tsv`, `shallow-go.py --check`, and `oracle-check.sh asts`.
- Tracked files and commit messages follow the wording rules for files shared with co-workers; no commit trailers.

## Review Focus

1. **Select argument order.** `Select(a, b, cond)` sets `v = a` when `cond = 1` and `v = b` when `cond = 0` (p256.go:124, `p256Selectznz(&v.x, p256Uint1(cond), &b.x, &a.x)`). So the gate equality must be `modSelect cond b a`, not `modSelect cond a b`. Task 3 pins this with a vector for each cond.
2. **Aliased calls.** `e.Mul(e, e)` and `e.Add(e, t)` must give the same result as the distinct form. This holds only if each fiat function reads every input before its first write to `out1`. The generator checks this in Task 1, and Task 4 proves both forms.
3. **Inputs not below p.** The equality theorems have no `< p` hypothesis and must hold for all limb vectors. The corollaries carry `< p`. A spot-check with an operand ≥ p (all limbs `0xffffffffffffffff`) confirms that the equality really is unconditional (Task 3).
4. **`cond` outside {0, 1}.** For `cond = 2`, the evaluator's result and `modSelect` may differ, because fiat's mask mixes the inputs. The `Select` equality takes `cond.toNat ≤ 1` as its hypothesis, and a `#guard` records what `cond = 2` gives (Task 3).
5. **Vacuity.** A theorem about `runElement … = some r` must not hold because both sides are `none`. Task 5 reproduces a Go vector through each theorem's right-hand side.

---

### Task 1: References for the five methods, with rows split out

**Files:**
- Modify: `tools/shallow-go.py`
- Create: `GoFips140Lean/Phase1/P256Ref.lean` (generated)
- Remove: `GoFips140Lean/Phase1/P256MulRef.lean` (its contents move into `P256Ref.lean` under the same names)
- Modify: `Tests/MeasureP256Mul.lean` (imports), `GoFips140Lean.lean`
- Test: `Tests/P256Ref.lean`

**Interfaces (produced, in namespace `Go.Phase1.P256Ref`):**
- `p256CmovznzU64Ref (c x y : UInt64) : UInt64`, kept as it is.
- `p256MulRow0 (a b : Vector UInt64 4) : Acc 4`, the first row from the zero accumulator.
- `p256MulRow (acc : Acc 4) (ai : UInt64) (b : Vector UInt64 4) : Acc 4`, the shape shared by rows 1–3.
- `p256MulTail (cmovznz : UInt64 → UInt64 → UInt64 → UInt64) (r : Acc 4) : Vector UInt64 4`
- `p256MulRef (a b) : Vector UInt64 4 := p256MulTail p256CmovznzU64Ref (p256MulRow (p256MulRow (p256MulRow (p256MulRow0 a b) a[1] b) a[2] b) a[3] b)`, plus `p256MulRefWith` and `p256MulRef` with their current meanings.
- `p256SquareRef (a) : Vector UInt64 4`, generated from `p256Square`'s text in the same shape.
- `p256AddRef (a b)`, `p256SubRef (a b)`, `p256SelectznzRef (c : UInt64) (x y : Vector UInt64 4)`.

The generator emits `p256MulRow` once, from row 1. It checks that rows 2 and 3 are the same statement sequence up to renaming of variables, with the limb index of `arg1` and the input and output accumulator names standing in. If they are not, it refuses.

- [ ] **Step 1: Write the failing spot-checks** in `Tests/P256Ref.lean`, using operands from FiatKAT's P-256 section:
  - `#guard p256MulRef a b = montMul Curves.p256.p 1 a b` for 4 pairs;
  - the same for `p256SquareRef a` against `montSquare Curves.p256.p 1 a`;
  - `p256AddRef` against `modAdd Curves.p256.p`;
  - `p256SubRef` against `modSub Curves.p256.p`;
  - `p256SelectznzRef c x y` against `modSelect c x y` for c ∈ {0, 1};
  - `#guard (p256MulRow0 a b).val`'s low limbs against `(montRow Curves.p256.p 1 ⟨zeroV 4, 0⟩ a[0] b)`, and likewise one step of `p256MulRow`.
- [ ] **Step 2: Run** `lake build Tests.P256Ref` under the watchdog. Expected: FAIL, with unknown identifiers.
- [ ] **Step 3: Extend `shallow-go.py`.**
  - Implement row splitting. A row begins at the first `bits.Mul64` whose first argument is the next `arg1` limb variable. The tail begins at the first `bits.Sub64`.
  - Implement the rows-1–3 shape check, emission for `p256Square`, `p256Add`, `p256Sub` and `p256Selectznz`, and the read-before-write check.
  - The read-before-write check refuses any function in which a store to `out1` precedes a read of `arg1`, `arg2` or `arg3`, or a call's pointer argument is written before that call reads it. Print the result for each function.
  - Keep `--emit` and `--check`. `--check` must cover `P256Ref.lean`.
- [ ] **Step 4: Run** `python3 tools/shallow-go.py --emit`, then build `Tests.P256Ref` under the watchdog. Expected: PASS.
- [ ] **Step 5: Run the global checks.** `Tests/MeasureP256Mul.lean`'s `p256Mul_eval` must still pass against the regenerated `p256MulRef`.
- [ ] **Step 6: Commit** with message `Generated P-256 references for the five methods, with Montgomery rows split out`.

### Task 2: Rows match piece 4

**Files:**
- Create: `GoFips140Lean/Gate/P256Rows.lean`
- Modify: `tools/check-axioms.sh` (THEOREMS), `GoFips140Lean.lean`
- Test: `Tests/P256Rows.lean`

**Interfaces:**
- Consumes: Task 1's `p256MulRow0`, `p256MulRow`, `p256MulTail`; piece 4's `montRow`, `montLoop`, `montMul`, `Acc`, `zeroV`, `vsnoc`; and the elision lemmas in `Arith/Word.lean` (`mul64_one`, `mul64_zero`, `add64_zero_left_noCarry`, `add64_zero_right_of_lt`) and `Arith/Limbs.lean`.
- Produces:
  - `theorem row0_eq (a b : Vector UInt64 4) : p256MulRow0 a b = montRow Curves.p256.p 1 ⟨zeroV 4, 0⟩ a[0] b`
  - `theorem row_eq (acc : Acc 4) (ai : UInt64) (b : Vector UInt64 4) (h : <hypothesis needed for the shortened chain, stated as a bound on acc>) : p256MulRow acc ai b = montRow Curves.p256.p 1 acc ai b`
  - `theorem tail_eq (r : Acc 4) : p256MulTail cmov r = (let t := subChain r.lo Curves.p256.p 0; selectV (sub64 r.hi 0 t.2).2 t.1 r.lo)`
  - `theorem mul_eq (a b) : p256MulRef a b = montMul Curves.p256.p 1 a b`

The shortened chain `x28 := carry + x23` is equal to `add64` only when the sum does not overflow. `row_eq` therefore needs a bound. Derive it inside `mul_eq` from `montRow_contract`'s `< 2p` invariant, or from the high word of `mulRow` (`mul64_hi_le`), whichever is enough. State the hypothesis exactly once, in `row_eq`'s signature.

- [ ] **Step 1: Risk first.** Write `row0_eq` and `tail_eq`, with `#guard` spot-checks on 4 operand pairs before the proofs. Run under the watchdog.
- [ ] **Step 2: Prove `row0_eq` and `tail_eq`.** Run under the watchdog. If either cannot be made limb-for-limb equal, record exactly why, and take the fallback for that row:
  1. prove `p256MulRow`'s `Acc.val` equals `montRow`'s and that it is bounded;
  2. add `theorem acc_unique : val x < P → val y < P → (val x * R) % P = (val y * R) % P → P % 2 = 1 → x = y` (by cancelling factors of 2 modulo an odd P);
  3. add a dated amendment to the spec.
- [ ] **Step 3: Commit** with message `P-256 Montgomery row 0 and the final subtraction match the generic algorithm`.
- [ ] **Step 4:** Write `#guard` spot-checks for `row_eq`, then prove it under the watchdog.
- [ ] **Step 5:** Prove `mul_eq` by unfolding `montMul`/`montLoop` at n = 4, rewriting with `row0_eq`, `row_eq` ×3 (with their bounds) and `tail_eq`, and closing with `p256MulRefWith_cmov`, which was moved from the test file to this file.
- [ ] **Step 6: Mutation.** In a scratch copy, change the limb `0xffffffff00000001` in the reference's row 0 to `0xffffffff00000002` and confirm that `row0_eq` fails. Record this in NOTES under the gate section, which Task 5 writes; until then keep it in your report. Do not commit the scratch copy.
- [ ] **Step 7:** Run the global checks, then commit with message `P-256 Mul equals the generic Montgomery multiplication`.

### Task 3: Square, Add, Sub and Select match piece 4

**Files:**
- Modify: `GoFips140Lean/Gate/P256Rows.lean` (or create `GoFips140Lean/Gate/P256Ops.lean` if `P256Rows.lean` exceeds 400 lines), `tools/check-axioms.sh`
- Test: `Tests/P256Rows.lean`

**Interfaces (produced):**
- `theorem square_eq (a) : p256SquareRef a = montSquare Curves.p256.p 1 a`. First try `p256SquareRef a = p256MulRef a a` by `rfl` (fiat's `p256Square` is `p256Mul` with `arg2 := arg1`); fall back to the row lemmas.
- `theorem add_eq (a b) : p256AddRef a b = modAdd Curves.p256.p a b`
- `theorem sub_eq (a b) : p256SubRef a b = modSub Curves.p256.p a b`
- `theorem selectznz_eq (c) (hc : c.toNat ≤ 1) (x y) : p256SelectznzRef c x y = modSelect c x y`

- [ ] **Step 1:** Write `#guard` spot-checks for each statement. Include an operand ≥ p (all limbs `0xffffffffffffffff`) for `add_eq`, `sub_eq` and `square_eq`. Add a `#guard` recording `p256SelectznzRef 2 x y` for one x, y.
- [ ] **Step 2:** Prove the four theorems under the watchdog. `add_eq` and `sub_eq` follow piece 4's `modAdd`/`modSub` statement order. Use `p256CmovznzU64Ref_eq_cmov` (moved from the test file) for the masks.
- [ ] **Step 3:** Run the global checks, then commit with message `P-256 Square, Add, Sub and Select equal the generic operations`.

### Task 4: Go runs equal the references, in the library

**Files:**
- Create: `GoFips140Lean/Gate/P256Eval.lean`
- Modify:
  - `Tests/MeasureP256Mul.lean`: keep the measurement record and `p256Mul_concrete`; move `p256Mul_eval` to the library form, or have the test file import it.
  - `tools/check-axioms.sh`
  - `GoFips140Lean.lean`
- Test: `Tests/P256Eval.lean`

**Interfaces (produced, all by `kernel_rfl` over all limb vectors):**
- `eval_add (e a b) : runElement p256Prog "P256Element.Add" e [a, b] = some (p256AddRef a b)`
- `eval_sub`, `eval_mul`, `eval_square (e a) : runElement p256Prog "P256Element.Square" e [a] = some (p256SquareRef a)`
- `eval_select (v a b) (c : Int64) : runElement p256Prog "P256Element.Select" v [a, b] [.i64 c] = some (p256SelectznzRef c.toUInt64 b a)`. The final result is unconditional. The `{0, 1}` hypothesis enters only in Task 5.
- Aliased forms via `runElementAt`:
  - `eval_mul_alias (e) : runElementAt p256Prog "P256Element.Mul" [e] [0,0,0] = some (p256MulRef e e)`
  - `eval_add_alias (e t) : runElementAt p256Prog "P256Element.Add" [e, t] [0,0,1] = some (p256AddRef e t)`
  - the same for `Sub` (`[0,0,1]`), `Square` (`[0,0]`) and `Select` (`[0,0,1]`, where `v.Select(v, b, c)` gives `p256SelectznzRef c b v`).

- [ ] **Step 1:** Write `#guard` checks of each statement on 2 Go-generated vectors. Run under the watchdog.
- [ ] **Step 2:** Prove each statement with `kernel_rfl`, one theorem at a time. Record the time and peak memory of each.
- [ ] **Step 3:** Move the test library's `p256Mul_eval` dependency to `eval_mul`, or restate it over `eval_mul`. Keep `p256Mul_concrete`.
- [ ] **Step 4:** Run the global checks, then commit with message `P-256 Element methods: the Go run equals the reference`.

### Task 5: Gate theorems, non-vacuity and NOTES

**Files:**
- Create: `GoFips140Lean/Gate/P256.lean`
- Modify: `NOTES.md`, `tools/check-axioms.sh`, `GoFips140Lean.lean`
- Test: `Tests/P256Gate.lean`

**Interfaces (produced, in namespace `Go.Gate.P256`, with `p := Curves.p256.p` and `R := 2^256`):**
- Equality layer, for every e, a, b, and c with `c.toUInt64.toNat ≤ 1` for Select:
  - `mul_run (e a b) : runElement p256Prog "P256Element.Mul" e [a, b] = some (montMul p 1 a b)`
  - `square_run`, `add_run`, `sub_run`, and `select_run`, which gives `some (modSelect c.toUInt64 b a)`
  - the five `_alias` forms
- Corollaries:
  - `mul_correct (ha : val a < val p) (hb : val b < val p) : ∃ r, runElement … = some r ∧ val r < val p ∧ val r * R % val p = val a * val b % val p`
  - `square_correct`
  - `add_correct`, giving `val r = (val a + val b) % val p`
  - `sub_correct`, giving `val r = (val a + val p - val b) % val p`
  - `select_correct (c = 1 → r = a) ∧ (c = 0 → r = b)`
  - the corresponding aliased corollaries for `Mul` and `Add`

- [ ] **Step 1:** In `Tests/P256Gate.lean`, write the non-vacuity checks. For each method, `#guard` that the right-hand side of each `_run` theorem, evaluated on one FiatKAT P-256 vector's operands, equals that vector's expected limbs. This covers the distinct and aliased forms and both Select conds.
- [ ] **Step 2:** Prove the equality layer by chaining `eval_*` with `mul_eq`, `square_eq`, `add_eq`, `sub_eq` and `selectznz_eq`.
- [ ] **Step 3:** Prove the corollaries from piece 4's `Curves.p256.mul_correct`, `square_correct`, `add_correct`, `sub_correct` and `select_correct`.
- [ ] **Step 4:** Write a NOTES section, "The P-256 gate". It covers:
  - the theorem list;
  - what the theorems rest on: the evaluator and the seven pinned files, the Prelude, and the three `bits` stand-ins. Name the gate's `GATE-DECLARED-VIA` output;
  - what is not proved: other curves, other methods, `bits` from source, and constant time;
  - the row-matching method, and any fallback taken;
  - the mutation result;
  - the cost table from Task 4.

  Write no piece, plan or task numbers.
- [ ] **Step 5:** Run the global checks. Expected: the gate lists every new theorem and declared is 4. Record the clean build time.
- [ ] **Step 6:** Commit with message `The P-256 gate: Element methods proved against the generic arithmetic`.
