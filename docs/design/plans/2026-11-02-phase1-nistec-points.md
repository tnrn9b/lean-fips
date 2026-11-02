# nistec points: implementation plan

**Goal:** Translate the 31 nistec point functions for P-224, P-256, P-384 and
P-521 whole, with their helpers, as four linked programs, with the curve
constant b checked and known answers from Go.

**Architecture:**
- The front end (normalizer rewrites, emitted heads) comes first with no
  trusted change, so a scan shows exactly what lowering still refuses.
- One task then makes every trusted change, in Lower and Analysis: pointer
  fields, keyed struct literals, and calls lifted from a literal.
- The targets join one linked program per curve, beside that curve's fiat
  field. `_pNNNB` is generated from Go and checked. Known answers and
  planted bugs follow the points tooling.

**Tech stack:** Lean 4.35.0, Python 3 (tools/normalize-go.py), Go 1.24.13
checked against the pinned go1.24.7 sources.

**Spec:** docs/design/specs/2026-11-02-phase1-nistec-points-design.md

## Global Constraints

- **Proofs:** kernel-only. No `native_decide` or `bv_decide`, and
  `ALLOW_NATIVE` stays empty.
- **Pinned files:**
  - `Semantics.lean`, `Lower.lean` and `Analysis.lean` are re-pinned at
    most once each, all in Task 2 (Semantics only for `bool`, per spec
    Amendment 1).
  - `Value.lean`, `Program.lean`, `Prelude.lean` and `Bits.lean` do not
    change. If one must, stop and report; the change
    needs a spec amendment first.
  - Tasks 1, 3 and 4 change no trusted file.
  - Each re-pin goes in the same commit as its change, with a history line
    in `tools/check-axioms.sh`.
- **Theorems:** no existing theorem statement changes. Proofs may be
  repaired.
- **Kernel budget:**
  - Every kernel check stays under 60 s and 16 GB; new ones aim under 30 s
    and 8 GB.
  - Each task records `p256Mul_eval`, `eval_mul_lit`, `add64_source` (last:
    4.4 s, 4.5 s, 51 ms), `point_vars_kernel` (20.7 s),
    `points_kat_kernel` (22.3 s), `tables_kat_kernel` (1.5 s) and
    `p256_kat_kernel` (24.9 s, 7.67 GB, heartbeat limit 400000).
  - `Element.Invert`, a table `FromP3`, and any `pNNNSqrt` or
    `pNNNSqrtCandidate` never run under `decide +kernel`.
- **Memory safety:**
  - Run every `lake` or `lean` command, including `lake env lean FILE` and
    the mutation scripts, as `/tmp/wd.sh LOG zsh -c '…'`, one job at a time,
    and read LOG for `EXIT` or `WATCHDOG`.
  - Build modules one at a time.
  - `#eval` every Bool before you `decide` it; a concrete `#guard` before
    every `kernel_rfl`.
- **Pinned source:** `reference/go1.24.7/nistec/p{224,256,384,521}.go` and
  `nistec/fiat/`. The Mac's go1.24.13 copies must match the pinned sha256
  before anything is generated; generation uses `-tags purego`; a Go test
  file in a fips140 package uses `if` chains, not a many-case `switch`.
- **Linking:** one unqualified linked program per curve, keyed by receiver
  type, made of the curve's targets, helpers and whole fiat field; `subtle`
  named. Each program's Pkg and SigTable come from one signature list, and
  its type table and `Pkg.decls` from one constant.
- **Deferred, never translated here:** the four `SetGenerator`s, `boothW5`,
  `boothW6`, `p224Sqrt`. Their `refusals.tsv` rows stay.
- **Checks that must pass at the end of every task:**
  - `lake build`, with no warnings, and `lake test`;
  - `bash tools/check-axioms.sh`, with a declared count of 1;
  - `normalize-go.py --check`, `--check-scope tools/phase1-set.tsv` and
    `--selftest`; `shallow-go.py --check`;
  - `oracle-check.sh asts` and `mutation-asts`;
  - every `gen-*-kat.sh --check` and `gen-*-vars.sh --check`, and
    `tools/points-mutations.sh`.
- **Shared text:** tracked files and commit messages are shared with
  co-workers. They follow the wording rules for files
  shared with co-workers, and commits carry no trailers.

## Review Focus

1. **A copied coordinate that aliases its source.**
   - What could break: `Projective` builds `&P256Point{x: p.x, y: p.y}`;
     a later write to the result's `x` must leave `p.x` unchanged.
   - What checks it: Task 2 adds a guard; Task 4 checks the affine operand
     unchanged.
2. **A pointer-field point whose coordinates share a cell.**
   - What could break: `NewP384Point`'s three `new` calls must give three
     cells, and `y` must be One while `x` and `z` stay zero.
   - What checks it: Task 2 guards; planted bug 5.
3. **An aliased receiver.**
   - What could break: `q.Add(q, q)`, `q.Double(q)`, `q.AddAffine(q, a, 0)`
     on pointer-field points, where an early write would corrupt a later
     read.
   - What checks it: Task 4 known answers for every curve.
4. **`p256Square` at the loop's edge.**
   - What could break: `n = 1` runs zero iterations of the loop; `n = 2`
     runs one.
   - What checks it: Task 3 adds two guards calling `p256Square` directly.
5. **b written through.**
   - What could break: a target writing through `_pNNNB` would change
     every later `Add`.
   - What checks it: Task 4's harness compares `_pNNNB` before and after
     every known-answer run.

---

### Task 1: Front end and the scan

**Files:**
- Modify: `tools/normalize-go.py`, `tools/manifest.toml` (the four point
  files' functions, the define-split and `pNNNB` rewrites),
  `tools/go-oracle/main.go` and fixtures, `GoFips140Lean/Go/Grammar.lean`
  or `Syntax.lean` if a form does not parse (`Syntax.lean` is not pinned)
- Test: `Tests/Nistec.lean` (new; parse level)

**Interfaces:**
- Produces: the 31 targets and 7 helpers parse and normalize; the scan
  table of lowering refusals (in the task report, not tracked).

- [ ] **Step 1:** Write parse-level tests: a struct with pointer fields
  (`x, y, z *fiat.P384Element`), `&P256Point{x: p.x, y: p.y}`,
  `&P384Point{x: new(E), y: new(E).One(), z: new(E)}`, a named `bool`
  result, `t0, t1 := new(E), new(E)`, `return _p256B`.
- [ ] **Step 2:** Build the test module. Expected: FAIL where the front end
  lacks a form.
- [ ] **Step 3:** Add the define split (recorded like the `var` split) and
  the four body rewrites `pNNNB()` → `return _pNNNB` (needle matched
  exactly once each). Teach the grammar any missing form, with the
  go-oracle comparing originals. Emit heads and type declarations; do not
  yet emit bodies.
- [ ] **Step 4:** Scan: run `lowerProgFn` on every target and helper in a
  test link set per curve, and record each refusal and its reason in the
  task report. If the scan shows the evaluator lacks a construct, stop and
  report: it needs a spec amendment.
- [ ] **Step 5:** Run the global checks. Commit with the message
  `nistec points reach lowering`.

### Task 2: Lowering for pointer fields and keyed literals

Spec Amendment 1 adds to this task: `GoType.bool` with the literals `true`
and `false` (Semantics re-pin), omitted fields in a keyed literal, the loop
`for i := 1; i < n; i++` with a parameter bound, the recorded rename of
nistec's `p256Square` helper, and refusing a linked program whose keys are
not distinct when it is built. Each gets the guards the amendment lists.

**Files:**
- Modify: `GoFips140Lean/Go/Semantics.lean`, `Lower.lean`, `Analysis.lean`,
  `Syntax.lean`, `tools/normalize-go.py` and `tools/manifest.toml` (the
  rename), `tools/check-axioms.sh` (up to three re-pins)
- Test: `Tests/Lower.lean` (a `Nistec` section), `Tests/Rejection.lean`,
  `Tests/Heap.lean`

**Interfaces:**
- Consumes: Task 1's front end and scan.
- Produces: `lowerProgFn` accepts every form Task 1's scan refused.

- [ ] **Step 1:** Write the guards in `Tests/Heap.lean`:
  - `NewP384Point`-shaped code gives three distinct cells; a write through
    `p.x` leaves `p.z` unchanged; `y` reads One and `x`, `z` zero;
  - a keyed literal with an omitted field has the zero value there;
  - after `pp := &P256Point{x: p.x, y: p.y}`, a write to `pp.x` leaves
    `p.x` unchanged;
  - calls inside a literal run left to right (two calls that write one
    shared cell, read back);
  - a named `bool` result returns `true` and `false` on its two paths.
- [ ] **Step 2:** Write the lowering tests: `_lower_eq` theorems
  (`decide +kernel`) for `NewP384Point`, `p256AffinePoint.Projective` and
  `P384Point.Set` from their real source; in `Tests/Rejection.lean`,
  refusals for a pointer field used where its pointee's value is needed, a
  literal naming a field not in the type, and a two-result return.
- [ ] **Step 3:** Build the test modules. Expected: FAIL.
- [ ] **Step 4:** Implement. Existing lowering output stays byte-identical
  (compare the repr of every library `GoFunc`, `List GoStmt` and `Program`
  constant before and after).
- [ ] **Step 5:** Build the test and gate modules one at a time. Expected:
  PASS. Record the kernel times.
- [ ] **Step 6:** Re-pin each changed trusted file with a history line. Run
  the global checks. Commit with the message
  `Lowering for pointer fields and keyed struct literals`.

### Task 3: The targets whole, the four programs, and b

**Files:**
- Modify: `tools/manifest.toml` (link lists for the four point files),
  `tools/normalize-go.py`, `tools/refusals.tsv` (remove the 31 targets'
  rows)
- Create: `GoFips140Lean/Phase1/NistecSrc.lean` (generated),
  `GoFips140Lean/Phase1/NistecProg.lean`, `tools/gen-nistec-vars.sh`,
  `tools/kat/zz_nistec_vars_gen_test.go`, `Tests/NistecVars.lean`
  (generated limbs and checks)

**Interfaces:**
- Consumes: Task 2's lowering; the fiat field programs in
  `GoFips140Lean/Phase1/NistecFiatProg.lean`.
- Produces: `p224Prog`, `p256Prog`, `p384Prog`, `p521Prog : Program` with
  `_pNNNB` set up at load; `runNistec (prog : Program) (fn : String)
  (args : List GoValue) : Option (State × GoValue)` (or the closest form
  the existing `runPoint` uses; report the name); the theorem
  `nistec_vars_kernel`.

- [ ] **Step 1:** Emit the bodies through the per-curve link sets; extend
  the distinct-key, no-type-equals-package, one-list and one-constant
  guards to the new names.
- [ ] **Step 2:** Write `tools/gen-nistec-vars.sh` (with `--check`) that
  writes each `_pNNNB`'s limbs from Go. In `Tests/NistecVars.lean`: a
  `#guard` per curve that the translated `Bytes(_pNNNB)` equals the source
  literal (28, 32, 48, 66 bytes, copied by the normalizer), and
  `nistec_vars_kernel` covering all four.
- [ ] **Step 3:** Add the `p256Square` guards: `n = 1` gives `x²`, `n = 2`
  gives `x⁴`, against Go values.
- [ ] **Step 4:** Build each module. Expected: PASS, with a kernel-checked
  lowering-success proof for each target and helper.
- [ ] **Step 5:** Remove the 31 targets' `refusals.tsv` rows (the 7
  deferred rows stay); update normalizer selftest pins and list which.
- [ ] **Step 6:** Run the global checks; list `nistec_vars_kernel` in
  `tools/check-axioms.sh`. Record kernel times. Commit with the message
  `nistec points whole, with the curve constant checked`.

### Task 4: Known answers, the kernel subset, planted bugs and NOTES

**Files:**
- Create: `tools/gen-nistec-kat.sh`, `tools/kat/zz_nistec_kat_gen_test.go`,
  `Tests/NistecKAT.lean` (generated), `GoFips140Lean/Phase1/NistecHarness.lean`,
  `tools/nistec-mutations.sh`
- Modify: `tools/check-axioms.sh` (list `nistec_kat_kernel`), `NOTES.md`,
  `docs/design/specs/2026-11-02-phase1-nistec-points-design.md`
  (Amendment 1, only if the build differs from the spec)

**Interfaces:**
- Consumes: the four programs and `runNistec`; the harness rules in
  `PointHarness.lean`.

- [ ] **Step 1:** Generate known answers per curve, inputs as limbs from
  Go, covering the vectors in the spec's Testing section. Measure one
  `p521Sqrt` in the interpreter first and size the `Sqrt` vectors to it.
- [ ] **Step 2:** Harnesses run the real linked program; check that
  operands Go leaves unchanged are unchanged, and that `_pNNNB` is
  unchanged after every run.
- [ ] **Step 3:** Kernel subset `nistec_kat_kernel`: P-256 `Add`,
  `Double`, `AddAffine`, `Select`, `Negate` and `Projective` at a few
  vectors each; one `Add` and one `Double` each for P-224, P-384 and P-521,
  each measured alone first and dropped if over budget. A program check
  confirms no `Sqrt`, `SqrtCandidate` or `p256Square` call is reachable
  from the subset.
- [ ] **Step 4:** Write `tools/nistec-mutations.sh` with the spec's seven
  planted bugs, each caught.
- [ ] **Step 5:** NOTES section: the lowering forms added; the four
  programs; the b assumption; the seven deferred functions; the kernel
  subset and what it excludes, with measured costs; each re-pin with its
  reason; over-refusals. Add Amendment 1 to the spec if anything differs.
- [ ] **Step 6:** Run the global checks (now including
  `gen-nistec-kat.sh --check` and `tools/nistec-mutations.sh`) and rebuild
  every KAT module. Record all kernel times. Check each exit criterion in
  the spec and list it in the report. Commit with the message
  `nistec points: known answers from Go, planted bugs and NOTES`.
