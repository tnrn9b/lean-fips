# The nistec point formulas: implementation plan

**Goal:** Prove, for all four NIST curves, that the nistec point functions compute the
Renes–Costello–Batina complete formulas mod p, and extend the P-256 field gate to
P-224, P-384 and P-521.

**Architecture:** A patched `Calls` (`stubbed`) answers fiat Element method calls with
the generic arithmetic and is proved equal to `callWith`; point functions are then
evaluated symbolically with each field operation as one step, decoded out of the
Montgomery domain, and compared with the paper's algorithms over `Fin p`.

**Tech stack:** Lean 4.35.0 core (`kernel_rfl`, `decide`, `omega`, `simp`, `grind`),
the repository's Python generators, Go 1.24.7 for the known-answer files.

**Spec:** docs/design/specs/2026-11-03-phase1-nistec-formulas-design.md

## Global constraints

- Lean 4.35.0, core only; no Mathlib.
- Kernel-only proofs: no `bv_decide`, no `native_decide`, `ALLOW_NATIVE` empty.
- The seven trusted files (GoFips140Lean/Go/{Prelude,Semantics,Program,Bits,Value,Analysis,Lower}.lean) do not change.
- Every new named theorem is listed in tools/check-axioms.sh; every generated file has `--check`.
- A concrete `#eval` or `#guard` runs before each `kernel_rfl` or `decide`. Never run Element.Invert, a table FromP3 or any Sqrt under `decide +kernel`.
- Each kernel check measured alone under `/tmp/wd.sh`: inside 60 s and 16 GB, aiming for 8 GB; figures go in NOTES.
- Every lake or lean command runs as `/tmp/wd.sh LOG zsh -c '…'`, one at a time, never `-j`.
- A test module peaking at 4 GB or more is added to tools/build-heavy.sh (from branch chore/build-memory-and-status; rebase on main once it merges).
- Tracked files and commit messages follow the wording rules for files shared with co-workers; no commit trailers.

## Review focus

1. Aliased calls (`q.Add(q, q)`, `q.Double(q)`, `e.Mul(e, e)` inside a point function): the stub must read all operands before writing the receiver, as fiat does. Task 1 states `stubbed_eq` for aliased cells; Task 2 states `add_alias` and `double_alias`.
2. A cond or infinity flag outside {0, 1}: the theorems must assume `c ≤ 1`, and a `#guard` with c = 2 shows the result is not a choice (Task 2).
3. Inputs not below p: the run equalities hold for every limb vector; only the decoded statements assume `< p`. Task 2 has a `#guard` on an input equal to p.
4. Fuel: a stub must answer only when the fuel left would let the real call finish; below that it falls back. Task 1 proves `stubbed_eq` for every n.
5. A spec slip mirrored in the closed form: Task 6 checks the decoded spec against all 157 Go vectors.

---

### Task 1: Spike — the any-state field method, `stubbed`, and `grind`

**Files:**
- Create: `GoFips140Lean/Compose/Calls.lean`, `GoFips140Lean/Gate/P256Any.lean`, `Tests/Compose.lean`
- Modify: `GoFips140Lean.lean` (imports), `tools/check-axioms.sh`

**Interfaces:**
- Produces, in `Go.Compose`:
  - `abbrev Stub := Nat → List GoValue → State → Option (Except GoPanic (Option GoValue × State))`; `none` means "not this shape or too little fuel: fall back".
  - `def stubbed (prog : Program) (stubs : List (String × Stub)) : Nat → Calls`, with `stubbed prog stubs 0 = callWith prog 0`, and at `n + 1` the stub's answer if it gives one, else `invoke prog (stubbed prog stubs n) f args st`.
  - `def StubSound (prog : Program) (stubs : List (String × Stub)) : Prop`: for every key `f`, fuel `n`, args and state, a stub answer `some r` equals `invoke prog (callWith prog n) f args st`.
  - `theorem stubbed_eq (h : StubSound prog stubs) (n : Nat) : stubbed prog stubs n = callWith prog n`.
- Produces, in `Go.Gate.P256Any`:
  - `def elemStub (p : Vector UInt64 n) (m' : UInt64) (op : ElemOp) : Stub`, with `inductive ElemOp | mul | square | add | sub | select`, reading operands through their pointers with `readPath` and writing the receiver with `writePath`.
  - `def p256ElemStubs : List (String × Stub)` keyed `"P256Element.Mul"` and so on.
  - `theorem p256ElemStubs_sound : StubSound NistecFiat.p256LinkProg p256ElemStubs`.

- [ ] **Step 1: Guards first.** In Tests/Compose.lean, a `#guard` that `invoke p256LinkProg (stubbed p256LinkProg p256ElemStubs fiatFuel) "P256Element.Mul" …` and the same call with `callWith` agree on two concrete states: one built by the harness, and one with extra heap cells before the operands and the receiver at a non-zero frame, aliased (`e.Mul(e, e)`) and unaliased.
- [ ] **Step 2: Prove `stubbed_eq`** by induction on n from `StubSound`.
- [ ] **Step 3: Prove the any-state `Mul`.** Try route (a): `kernel_rfl` with the heap split as `pre ++ [cells] ++ post` and the limbs as literals. If it does not reduce, route (b): a lemma that the fiat method's run reads and writes only the cells its pointer arguments name. Record which route worked, and the kernel time and memory.
- [ ] **Step 4: Extend to Square, Add, Sub, Select** and prove `p256ElemStubs_sound`.
- [ ] **Step 5: `grind` check.** In Tests/Compose.lean, prove one RCB closed-form coordinate identity (Algorithm 4's Z₃) over `Int` with `grind`, and over `Fin p256` if it works there. Record the time.
- [ ] **Step 6: Decision.** Write `.work/sdd/<workspace>/spike.md` with pass or fail for steps 3–5 and the numbers. On fail of step 3 under both routes, stop and report: the piece pauses for a spec amendment.
- [ ] **Step 7:** List the theorems in check-axioms.sh; run it (PASS); commit "nistec formulas: patched calls, and P-256 Element methods from any state".

### Task 2: The P-256 points

**Files:**
- Create: `GoFips140Lean/Spec/Fp.lean`, `GoFips140Lean/Spec/RCB.lean`, `GoFips140Lean/Spec/Curve.lean`, `GoFips140Lean/Gate/P256Points.lean`, `Tests/NistecFormulas.lean`
- Modify: `GoFips140Lean.lean`, `tools/check-axioms.sh`

**Interfaces:**
- Consumes: `stubbed`, `stubbed_eq`, `p256ElemStubs`, `p256ElemStubs_sound` (Task 1); `Nistec.p256Prog`, `nRun`/`nCall`, `c256` (NistecHarness).
- Produces, in `Go.Spec`:
  - `abbrev Fp (p : Nat) := Fin p` (for p > 0).
  - `structure Proj (p : Nat) where x y z : Fp p`.
  - `def rcbAdd (b : Fp p) (P Q : Proj p) : Proj p` (Algorithm 4), `def rcbDouble (b : Fp p) (P : Proj p) : Proj p` (Algorithm 6), `def rcbAddMixed (b : Fp p) (P : Proj p) (Qx Qy : Fp p) : Proj p` (Algorithm 5), each line-for-line from eprint 2015/1060 §A.2 with the paper's step numbers in comments.
  - `theorem rcbAdd_closed`, `rcbDouble_closed`, `rcbAddMixed_closed`: each coordinate equals the paper's closed form.
  - `structure Curve where limbs : Nat; p : Nat; pv : Vector UInt64 limbs; m' : UInt64; rInv : Nat; b : Nat`, with `Curve.dec (c) (x : Vector UInt64 c.limbs) : Fp c.p := val x * c.rInv % c.p`.
  - `def c256 : Curve` (from Arith.Curves.p256 and FIPS 186-5 b = 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b), with `rInv_ok : 2^(64*limbs) * rInv % p = 1` by `decide`, `dec_montMul`, `dec_modAdd`, `dec_modSub`, and `b_ok : dec (p256BLimbs) = b`.
- Produces, in `Go.Gate.P256Points`: `add_correct`, `add_alias`, `double_correct`, `double_alias`, `select_correct`, `negate_correct`, `projective_correct`, `addAffine_correct`, each with coordinates `< p` as hypotheses and concluding the run succeeds, outputs are `< p`, and the decoded result is the table row in the spec.

- [ ] **Step 1: Guards.** In Tests/NistecFormulas.lean: `#guard` that `rcbAdd`, `rcbDouble`, `rcbAddMixed` at P-256, on the decoded inputs of three P-256 Add/Double/AddAffine vectors from Tests/NistecKAT.lean, give the decoded Go outputs; a `#guard` that Select with c = 2 is neither input; a `#guard` that an input coordinate equal to p is not below p, so it does not satisfy the decoded theorem's hypothesis.
- [ ] **Step 2:** Write Spec/Fp.lean, Spec/RCB.lean and the closed-form theorems (method from Task 1 step 5).
- [ ] **Step 3:** Write Spec/Curve.lean with `c256` and its lemmas.
- [ ] **Step 4:** Prove the eight P-256 point theorems: rewrite with `stubbed_eq`, evaluate symbolically, then decode. Measure each kernel check alone.
- [ ] **Step 5:** List the theorems; check-axioms.sh PASS; commit "nistec formulas: the P-256 points".

### Task 3: The P-384 field layer

**Files:**
- Modify: `tools/shallow-go.py` (emit P224Ref, P384Ref, P521Ref behind `--check`), `GoFips140Lean.lean`, `tools/check-axioms.sh`, `.github/workflows/lean_action_ci.yml` only if the generator step changes
- Create: `GoFips140Lean/Phase1/P384Ref.lean` (generated), `GoFips140Lean/Gate/P384Rows.lean`, `GoFips140Lean/Gate/P384Eval.lean`, `GoFips140Lean/Gate/P384.lean`, `GoFips140Lean/Gate/P384Any.lean`

**Interfaces:**
- Consumes: `montRow`, `montMul`, `Curves.p384.*`, `ElemOp`, `elemStub`, `StubSound`.
- Produces: `p384MulRefWith` (and Square, Add, Sub, Selectznz), the `_run` and `_correct` theorems with P-256's names under `Go.Gate.P384`, `p384ElemStubs`, `p384ElemStubs_sound`, and `c384 : Curve` in Spec/Curve.lean (b = 0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef).

- [ ] **Step 1:** Extend shallow-go.py; `--check` passes on all four Ref files; the row-renaming and Square=Mul checks run for each curve.
- [ ] **Step 2:** `#guard` each P384Ref function against `runElement NistecFiat.p384Prog` on two concrete vectors.
- [ ] **Step 3:** Rows, Eval (`kernel_rfl` over 6-limb literals), gate theorems, any-state stubs, mirroring P-256. Measure each check alone; split a row into its own theorem if one check passes 8 GB.
- [ ] **Step 4:** `c384` with `rInv_ok` and `b_ok`.
- [ ] **Step 5:** check-axioms.sh PASS; commit "nistec formulas: the P-384 field".

### Task 4: The P-224 and P-521 field layers

**Files:** as Task 3 for `P224*` and `P521*`; `c224` (b = 0xb4050a850c04b3abf54132565044b0b7d7bfd8ba270b39432355ffb4) and `c521` (b = 0x0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00).

**Interfaces:** Produces `p224ElemStubs`, `p521ElemStubs` with their `_sound` theorems, `c224`, `c521`, and the gate theorems under `Go.Gate.P224`, `Go.Gate.P521`.

- [ ] **Step 1:** P-224 as Task 3 steps 2–4.
- [ ] **Step 2:** P-521 likewise, last. If a check exceeds 60 s or 16 GB after splitting rows, stop P-521: record the numbers in NOTES and in a spec amendment, and drop P-521 from Task 5.
- [ ] **Step 3:** check-axioms.sh PASS; commit "nistec formulas: the P-224 and P-521 fields".

### Task 5: The P-224, P-384 and P-521 points

**Files:** Create `GoFips140Lean/Gate/P224Points.lean`, `P384Points.lean`, `P521Points.lean`; modify `Tests/NistecFormulas.lean`, `GoFips140Lean.lean`, `tools/check-axioms.sh`.

**Interfaces:** Consumes the Task 3–4 stubs and curves and the Task 2 spec. Produces `add_correct`, `add_alias`, `double_correct`, `double_alias`, `select_correct` per curve, reading the points through their pointer-field paths (`derefField`, `viewOf`).

- [ ] **Step 1:** `#guard`s as Task 2 step 1 for each curve.
- [ ] **Step 2:** The five theorems per curve; measure each check alone; add any heavy test module to tools/build-heavy.sh.
- [ ] **Step 3:** check-axioms.sh PASS; commit "nistec formulas: the P-224, P-384 and P-521 points".

### Task 6: Agreement with Go, planted bugs, NOTES

**Files:** Modify `Tests/NistecFormulas.lean`, `NOTES.md`; create `tools/formula-mutations.sh`.

- [ ] **Step 1:** `#guard` over all 157 vectors of Tests/NistecKAT.lean: the decoded spec gives the decoded Go output for every vector whose function is in the spec's table.
- [ ] **Step 2:** tools/formula-mutations.sh, modelled on tools/nistec-mutations.sh: work in a temporary copy, plant each bug, require the build of the affected module or a guard to fail, restore. Bugs: one swapped operation in each of rcbAdd, rcbDouble and rcbAddMixed; a changed b in `c256`; a flipped condition in the Select statement.
- [ ] **Step 3:** NOTES: a "nistec point formulas" section (what is proved, hypotheses, out of scope, the any-state route taken, kernel figures), and the status block updated.
- [ ] **Step 4:** Full serial build, `lake test`, check-axioms.sh, every generator `--check`, both mutation scripts; commit "nistec formulas: agreement with Go, planted bugs and NOTES".
