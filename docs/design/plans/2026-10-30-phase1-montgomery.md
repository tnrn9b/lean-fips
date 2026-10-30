# Phase 1 piece 4: generic Montgomery and modular arithmetic — implementation plan

Steps use checkbox (`- [ ]`) syntax for tracking. Tasks run in order. Each one ends green and committed.

**Goal:** Prove generic word-level modular add, sub, select and word-by-word Montgomery multiply and square, in fiat's operation order and for any number of 64-bit limbs, then instantiate each for P-224, P-256, P-384 and P-521.

**Architecture:** A new folder, `GoFips140Lean/Arith/`, with no dependency on the Go syntax tree or semantics. It has four layers: word operations with `toNat` specifications, carry-chain lemmas over limb vectors, the algorithms with their theorems (including an exported Montgomery row contract), and the curve instances.

**Tech stack:** Lean 4.35.0. Core library only: `UInt64`, `Nat`, `Vector`, `omega`, `decide`, `simp`.

**Spec:** `docs/design/specs/2026-10-30-phase1-montgomery-design.md`

## Global Constraints

- Lean 4.35.0 and Mathlib-free: no `ZMod`. Correctness is stated without inverses, as `val r < P` and `val r * R % P = …`.
- Every proof is kernel-checked. `ALLOW_NATIVE` stays empty, and no `native_decide` or `bv_decide` is used.
- `Go/Prelude.lean` (sha256 `1ee57defdcc3f0b66956f60720e79ea87ae373acb086610d68f4f0e4d3d035f6`) and `Go/Semantics.lean` (sha256 `360ad512f4f3dcb95d09ff86075c38717eb0dac825d47f8670b2aa69a4720155`) stay unchanged.
- `GoFips140Lean/Arith/` imports nothing from `GoFips140Lean/Go/`.
- Every new theorem is listed by name in `tools/check-axioms.sh`'s `THEOREMS`, and `tools/check-axioms.sh` passes after every task. The declared count stays at 1.
- `lake build` is warning-free (`lake build 2>&1 | grep -i warning` prints nothing), and `lake test` passes.
- Functional correctness only.
- Files are shared with co-workers. Neither files nor commit messages may describe how they were produced, and commits carry no trailers. Stage files explicitly.

## Review Focus

1. **Carry and borrow at the limit.** `add64` with `a = b = 0xffffffffffffffff` and a carry in of 1, and `sub64` with `0 − 0xffffffffffffffff − 1`, must give the exact carry and borrow out. Pinned in Task 1.
2. **Inputs at the edge of the range.** `val a = P − 1` and `val b = P − 1` give correct add, sub and multiply results. `val a = 0` gives 0 from every operation. Pinned by Task 5's known-answer checks.
3. **A carry out of the top limb.** Add when `val a + val b ≥ R` (possible for P-521, where `P` is close to `2^521` but `R = 2^576`, and for any curve with `2P > R`) must still reduce correctly. Task 3's theorem may not assume the sum fits in n limbs. Pinned by a known-answer check near `P − 1` for each curve in Task 5.
4. **One limb.** The generic theorems hold for `n = 1` as well as large `n`. Pinned by a one-limb known-answer check in Task 4.
5. **A wrong `m'`.** A constant that fails `(m' · p₀ + 1) % 2^64 = 0` makes the instance check fail. Pinned in Task 5 as a recorded scratch experiment.

---

### Task 1: Word operations

**Files:**
- Create: `GoFips140Lean/Arith/Word.lean`, `Tests/ArithWord.lean`
- Modify: `GoFips140Lean.lean` (import), `lakefile.toml` (test module, if the test glob does not already pick it up), `tools/check-axioms.sh` (`THEOREMS`)

**Interfaces:**
- Produces, all in `namespace Go.Arith`:
  - `def mul64 (a b : UInt64) : UInt64 × UInt64`. Returns `(hi, lo)`.
  - `def add64 (a b c : UInt64) : UInt64 × UInt64`. Returns `(sum, carryOut)`.
  - `def sub64 (a b c : UInt64) : UInt64 × UInt64`. Returns `(diff, borrowOut)`.
  - `def cmov (c x y : UInt64) : UInt64`. Returns `x` when `c = 0` and `y` otherwise, which is fiat's `cmovznz(out, c, x, y)`.
  - `theorem mul64_spec : (mul64 a b).1.toNat * 2^64 + (mul64 a b).2.toNat = a.toNat * b.toNat`.
  - `theorem add64_spec (h : c.toNat ≤ 1) : (add64 a b c).1.toNat + (add64 a b c).2.toNat * 2^64 = a.toNat + b.toNat + c.toNat`, together with `theorem add64_carry_le : (add64 a b c).2.toNat ≤ 1` when `c.toNat ≤ 1`.
  - `theorem sub64_spec (h : c.toNat ≤ 1) : a.toNat + (sub64 a b c).2.toNat * 2^64 = (sub64 a b c).1.toNat + b.toNat + c.toNat`, together with `theorem sub64_borrow_le : (sub64 a b c).2.toNat ≤ 1` when `c.toNat ≤ 1`.
  - `theorem cmov_zero : cmov 0 x y = x` and `theorem cmov_one : cmov 1 x y = y`.
- The definitions compute the same results as Go's `bits.Mul64`, `bits.Add64` and `bits.Sub64`. Piece 3 proves the derived functions equal them, so each docstring cites the go1.24.7 `math/bits` behaviour it matches.

- [ ] **Step 1: Write the failing tests.** In `Tests/ArithWord.lean`, add `#guard` checks with these exact values:
  - `mul64 0xffffffffffffffff 0xffffffffffffffff = (0xfffffffffffffffe, 1)`
  - `add64 0xffffffffffffffff 0xffffffffffffffff 1 = (0xffffffffffffffff, 1)`
  - `add64 0 0 0 = (0, 0)`
  - `sub64 0 0xffffffffffffffff 1 = (0, 1)`
  - `sub64 5 3 0 = (2, 0)`
  - `cmov 0 7 9 = 7`
  - `cmov 1 7 9 = 9`
- [ ] **Step 2: Run** `lake build Tests.ArithWord`. Expected: FAIL, unknown identifiers.
- [ ] **Step 3: Implement** the definitions in `Word.lean`. Compute through `Nat` (`toNat`, `/ 2^64`, `% 2^64`) or through `UInt64` arithmetic, whichever makes the specifications easier. Prove the specifications in the kernel using `UInt64.toNat` lemmas and `omega`.
- [ ] **Step 4: Verify.** `lake build` is warning-free, `lake test` passes, and `tools/check-axioms.sh` passes with the new theorems listed. Each new theorem's axiom footprint is within propext, Classical.choice and Quot.sound.
- [ ] **Step 5: Commit.** Message: "Arith: 64-bit word operations with toNat specifications".

### Task 2: Limb vectors and carry chains

**Files:**
- Create: `GoFips140Lean/Arith/Limbs.lean`, `Tests/ArithLimbs.lean`
- Modify: `GoFips140Lean.lean`, `tools/check-axioms.sh`

**Interfaces:**
- Consumes the Task 1 word operations and specifications.
- Produces, in `namespace Go.Arith`:
  - `def val : Vector UInt64 n → Nat`, little-endian, so `val v = Σ i, v[i].toNat * 2^(64*i)`.
  - `theorem val_lt : val v < 2^(64*n)`.
  - `def addChain (a b : Vector UInt64 n) (c : UInt64) : Vector UInt64 n × UInt64`, a ripple-carry add.
  - `theorem addChain_spec (h : c.toNat ≤ 1) : val (addChain a b c).1 + (addChain a b c).2.toNat * 2^(64*n) = val a + val b + c.toNat`, with carry out `≤ 1`.
  - `def subChain` and `theorem subChain_spec`, the same with a borrow: `val a + borrow * 2^(64*n) = val diff + val b + c.toNat`.
  - `def selectV (c : UInt64) (x y : Vector UInt64 n) : Vector UInt64 n`, a limb-wise `cmov`, with `theorem selectV_zero` and `theorem selectV_one`.
  - `def maskV (m : UInt64) (v : Vector UInt64 n) : Vector UInt64 n`, a limb-wise `&`, with `theorem maskV_zero : val (maskV 0 v) = 0` and `theorem maskV_ones : val (maskV 0xffffffffffffffff v) = val v`. fiat's `Sub` uses this.
- Recursion is on `n`, through `Vector` cons and tail, or an equivalent that keeps proofs by induction on `n` straightforward. Record the representation choice in the file header.

- [ ] **Step 1: Write the failing tests.** In `Tests/ArithLimbs.lean`, add `#guard`s:
  - `val #v[1, 2] = 1 + 2 * 2^64`.
  - `addChain` of two all-`0xffff…ff` 2-limb vectors with a carry of 1 gives all-`0xffff…ff` with a carry of 1.
  - `subChain` of `0` minus `1` (2 limbs) gives all-`0xffff…ff` with a borrow of 1.
  - `selectV` and `maskV` on small cases.
- [ ] **Step 2: Run** and confirm the build fails.
- [ ] **Step 3: Implement** the definitions and prove the specifications by induction on `n`.
- [ ] **Step 4: Verify** as in Task 1.
- [ ] **Step 5: Commit.** Message: "Arith: limb vectors and carry-chain lemmas".

### Task 3: Generic modular add, sub and select

**Files:**
- Create: `GoFips140Lean/Arith/ModArith.lean`, `Tests/ArithModArith.lean`
- Modify: `GoFips140Lean.lean`, `tools/check-axioms.sh`

**Interfaces:**
- Consumes Tasks 1–2.
- Produces, in `namespace Go.Arith`:
  - `def modAdd (p a b : Vector UInt64 n) : Vector UInt64 n`. This follows fiat's order as read from `reference/go1.24.7/nistec/fiat/p256_fiat64.go` `p256Add`:
    1. `(s, c₁) := addChain a b 0`;
    2. `(t, b₁) := subChain s p 0`;
    3. the borrow from `c₁ − 0 − b₁` gives the condition `b₂`;
    4. the result is `selectV b₂ t s`.
  - `def modSub (p a b : Vector UInt64 n) : Vector UInt64 n`. This follows `p256Sub`:
    1. `(d, b₁) := subChain a b 0`;
    2. `m := cmov b₁ 0 0xffffffffffffffff`;
    3. the result is `(addChain d (maskV m p) 0).1`.
  - `def modSelect := selectV`.
  - `theorem modAdd_correct (hp : 0 < val p) (ha : val a < val p) (hb : val b < val p) : val (modAdd p a b) = (val a + val b) % val p`.
  - `theorem modSub_correct (ha : val a < val p) (hb : val b < val p) : val (modSub p a b) = (val a + val p - val b) % val p`.
  - `theorem modSelect_correct`: the result is `x` when `c = 0` and `y` when `c = 1`.

- [ ] **Step 1: Check the order against all four curves.** Read `p224Add`/`p224Sub`, `p384Add`/`p384Sub` and `p521Add`/`p521Sub` in the pinned fiat files. Confirm each follows the order above, apart from operations fiat elided on constant-zero limbs. If any curve differs in structure, not just by elisions, stop and report it.
- [ ] **Step 2: Write the failing tests.** Add `#guard`s on 2-limb examples with a small odd `p`:
  - `modAdd` where the sum overflows `p`;
  - `modAdd` where the sum overflows `2^128`, using `p` near `2^128`;
  - `modSub` where `a < b`;
  - `modSub` where `a ≥ b`.
- [ ] **Step 3: Run** and confirm the build fails.
- [ ] **Step 4: Implement** the definitions and prove the theorems from the Task 2 specifications. Do not assume `val a + val b < 2^(64n)` (Review Focus 3); the theorem must handle the top carry.
- [ ] **Step 5: Verify** as in Task 1.
- [ ] **Step 6: Commit.** Message: "Arith: generic modular add, sub and select in fiat's order".

### Task 4: Generic word-by-word Montgomery multiplication

**Files:**
- Create: `GoFips140Lean/Arith/Montgomery.lean`, `Tests/ArithMontgomery.lean`
- Modify: `GoFips140Lean.lean`, `tools/check-axioms.sh`

**Interfaces:**
- Consumes Tasks 1–3.
- Produces, in `namespace Go.Arith`:
  - `structure Acc (n : Nat)`, the accumulator: `n` limbs plus a top word, `lo : Vector UInt64 n` and `hi : UInt64`, with `def Acc.val : Acc n → Nat`.
  - `def montRow (p : Vector UInt64 n) (m' : UInt64) (acc : Acc n) (ai : UInt64) (b : Vector UInt64 n) : Acc n`, one row in fiat's order:
    1. multiply `b` by `ai` limb-wise with `mul64` and accumulate with carry chains into `acc`;
    2. `m := (acc₀ * m')`, with the low 64 bits of `mul64`;
    3. add `m·p` with carry chains;
    4. drop the low limb.
  - `theorem montRow_contract (hm : (m'.toNat * p[0].toNat + 1) % 2^64 = 0)`: the value equation `(montRow p m' acc ai b).val * 2^64 = acc.val + ai.toNat * val b + m.toNat * val p`, with `m` as computed, and the bound `(montRow …).val < 2 * val p` given `acc.val < 2 * val p`, `val b < val p` and `val p < 2^(64n)`. This is the exported per-row statement piece 5 matches unrolled rows against.
  - `def montMul (p : Vector UInt64 n) (m' : UInt64) (a b : Vector UInt64 n) : Vector UInt64 n`. It folds `montRow` over the limbs of `a`, starting from a zero accumulator, then performs the final `subChain` of `p` with the top word's borrow and a `selectV`, in `p256Mul`'s tail order.
  - `theorem montMul_correct (hodd : val p % 2 = 1) (hlt : val p < 2^(64*n)) (hm : (m'.toNat * p[0].toNat + 1) % 2^64 = 0) (ha : val a < val p) (hb : val b < val p) : val (montMul p m' a b) < val p ∧ val (montMul p m' a b) * 2^(64*n) % val p = val a * val b % val p`. The hypotheses need `0 < n`; state it, or get it from `val p > 0`.
  - `def montSquare p m' a := montMul p m' a a` and `theorem montSquare_correct`.
- If the proof needs an extra side condition, such as `2 * val p ≤ 2^(64*n) * 2` or a bound on the top word, add it to the hypotheses, name it in the docstring, and confirm in Task 5 that every curve meets it.

- [ ] **Step 1: Read `p256Mul`** (`reference/go1.24.7/nistec/fiat/p256_fiat64.go`) and record the exact per-row order in `Montgomery.lean`'s header:
  - row 0 starts from zero;
  - later rows add into the accumulator;
  - `m` is computed with `mul64`;
  - P-256 elides `m'` because `m' = 1`;
  - zero limbs of `p` are elided;
  - the top word is handled with plain `+`;
  - the tail is a subtract and a select.

  The generic algorithm takes the general form. Elisions are piece 5's concern, and are why the row contract exists.
- [ ] **Step 2: Write the failing tests.** Add `#guard`s:
  - a one-limb example with `p = 0xffffffff00000001` and its `m'`, checking `montMul` against `a * b * R⁻¹ mod p`, where `R⁻¹` is computed in the test from an explicit inverse value (Review Focus 4);
  - a two-limb example with a small odd `p`;
  - `montSquare` equals `montMul a a` on one example.
- [ ] **Step 3: Run** and confirm the build fails.
- [ ] **Step 4: Implement** and prove the row contract first. Then prove `montMul_correct` by induction over the rows, followed by the final reduction from `< 2P` to `< P` using Task 2's `subChain` and `selectV`, then `montSquare_correct`.
- [ ] **Step 5: Verify** as in Task 1. Each theorem's footprint is within the allowlist.
- [ ] **Step 6: Commit.** Message: "Arith: word-by-word Montgomery multiplication with its row contract".

### Task 5: The four curve instances, known-answer checks and notes

**Files:**
- Create: `GoFips140Lean/Arith/Curves.lean`, `Tests/ArithCurves.lean`
- Modify: `GoFips140Lean.lean`, `tools/check-axioms.sh`, `NOTES.md`

**Interfaces:**
- Consumes Tasks 1–4.
- Produces, in `namespace Go.Arith.Curves`, for each `c` in `p224`, `p256`, `p384` and `p521`:
  - `def c.limbs : Nat`: 4, 4, 6 and 9. Confirm these from the fiat files.
  - `def c.p : Vector UInt64 c.limbs`, the prime's limbs as they appear in the fiat file's `Sub64(…, <limb>, …)` lines of `cSub`/`cMul`.
  - `def c.m' : UInt64`, from the first `Mul64(x…, <m'>)` of `cMul`. Where fiat elides it (P-256 and P-521), it is 1. Prove `c.m'` satisfies `hm` rather than trusting the elision.
  - `theorem c.p_eq : val c.p = <the published prime as a Nat literal>`. The four published primes are:
    - P-224: `2^224 − 2^96 + 1`
    - P-256: `2^256 − 2^224 + 2^192 + 2^96 − 1`
    - P-384: `2^384 − 2^128 − 2^96 + 2^32 − 1`
    - P-521: `2^521 − 1`

    State each in that form.
  - `theorem c.odd`, `theorem c.lt_R` and `theorem c.m'_inv`. These are the `hodd`, `hlt` and `hm` instances, by `decide`, plus any extra side condition from Task 4.
  - `theorem c.mul_correct`, `c.square_correct`, `c.add_correct`, `c.sub_correct` and `c.select_correct`, each a one-line application of the generic theorem.

- [ ] **Step 1: Extract the constants** from `reference/go1.24.7/nistec/fiat/{p224,p256,p384,p521}_fiat64.go`. Cite the source line of each in a comment.
- [ ] **Step 2: Write the failing tests.** In `Tests/ArithCurves.lean`, for each curve, add `#guard` known-answer checks for `montMul`, `modAdd` and `modSub` against the number formulas. The inputs are 0, 1, `P − 1`, and a value with every limb `0x8000000000000000` reduced mod `P` (Review Focus 2 and 3). Write `R⁻¹ mod P` as a literal in the test, and check `R * R⁻¹ % P = 1` with `#guard`.
- [ ] **Step 3: Run** and confirm the build fails.
- [ ] **Step 4: Implement** `Curves.lean`. If `decide` is too slow on a 576-bit literal in the kernel, use `Nat.decEq` with `rfl` on reduced forms, or `by norm_num`-free arithmetic that `decide` handles. Do not use `native_decide`. If the kernel cannot check an instance in reasonable time, stop and report it with the measured time.
- [ ] **Step 5: Run the planted error.** In a scratch copy outside the repo, change `p256.m'` to `2` and confirm `p256.m'_inv` fails. Record the output in `NOTES.md`, not as a committed test.
- [ ] **Step 6: Update `NOTES.md`.** Add an "Arithmetic layer" section covering:
  - the four layers;
  - each theorem's statement in words;
  - the row contract, and how piece 5 is expected to use it where fiat elides zero limbs or `m'`;
  - the curve constants' provenance;
  - the planted-error record;
  - the build time of `GoFips140Lean/Arith/`.
- [ ] **Step 7: Verify every exit criterion in the spec.**
  - The gate passes, with the theorem count grown by exactly the new list, `ALLOW_NATIVE` empty, a declared count of 1, and pins unmoved.
  - `lake build` is warning-free.
  - `lake test` passes.
  - `grep -rn "import GoFips140Lean.Go" GoFips140Lean/Arith/` prints nothing.
- [ ] **Step 8: Commit.** Message: "Arith: P-224, P-256, P-384 and P-521 instances".
