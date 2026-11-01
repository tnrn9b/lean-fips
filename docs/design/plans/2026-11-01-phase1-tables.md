# edwards25519 lookup tables and int8: implementation plan

**Goal:** Add Go's `int8` to the embedding and translate the six
`tables.go` functions in the Phase 1 set whole, linked into the edwards25519
point set, with known answers from Go.

**Architecture:**
- The front end (grammar, normalizer, go-oracle) learns `int8` and the
  table types first, with no trusted change, so a scan shows exactly what
  lowering still refuses.
- One task then makes every trusted change: `int8` in Value, Prelude and
  Semantics, and the lowering of `int8` and of method calls on array-field
  elements in Lower and Analysis.
- The targets join the linked point set; known answers and planted bugs
  extend the points tooling.

This refines the spec's order of work (three steps) into four tasks: the
front end comes first and the trusted changes are made together, so each
trusted file is re-pinned once. The last task records this in a spec
amendment.

**Tech stack:** Lean 4.35.0, Python 3 (tools/normalize-go.py), Go 1.24.13
checked against the pinned go1.24.7 sources.

**Spec:** docs/design/specs/2026-11-01-phase1-tables-design.md

## Global Constraints

- **Proofs:** kernel-only. No `native_decide` or `bv_decide`, and
  `ALLOW_NATIVE` stays empty.
- **Pinned files:**
  - `Go/Value.lean`, `Prelude.lean`, `Semantics.lean`, `Lower.lean` and
    `Analysis.lean` are re-pinned at most once each, all in Task 2.
  - `Program.lean` and `Bits.lean` do not change. If one must, stop and
    report; the change needs a spec amendment.
  - Tasks 1, 3 and 4 change no trusted file.
  - Each re-pin goes in the same commit as its change, with a history line
    in `tools/check-axioms.sh`.
- **Theorems:** no existing theorem statement changes. Proofs may be
  repaired.
- **Kernel budget:**
  - Every existing kernel check stays under 60 s and 16 GB.
  - Each task records `p256Mul_eval`, `eval_mul_lit`, `add64_source`
    (last: 3.92 s, 3.89 s, 46 ms), `point_vars_kernel` (18.9 s, 6.49 GB)
    and `points_kat_kernel` (20.4 s).
  - The `p256_kat_kernel` heartbeat limit stays at 400000 or below.
  - `Element.Invert` never runs under `decide +kernel` (it exceeds 16 GB).
- **Memory safety:**
  - Run every `lake` or `lean` command, including `lake env lean FILE` and
    `tools/points-mutations.sh`, as `/tmp/wd.sh LOG zsh -c '…'`, one job at
    a time, and read LOG for `EXIT` or `WATCHDOG`.
  - Build modules one at a time.
  - `#eval` every Bool before you `decide` it; a concrete `#guard` before
    every `kernel_rfl`.
- **Pinned source:** `reference/go1.24.7/edwards25519/tables.go`. The Mac's
  go1.24.13 copy must match the pinned sha256 before known answers are
  generated; generation uses `-tags purego`; a Go test file in a fips140
  package uses `if` chains, not a many-case `switch`.
- **Linking:** the targets join the unqualified edwards25519 link set
  (`link_with`), keyed by receiver type; the point Pkg and SigTable come from
  one signature list, and the type table and `Pkg.decls` from one constant.
- **Checks that must pass at the end of every task:**
  - `lake build`, with no warnings, and `lake test`;
  - `bash tools/check-axioms.sh`, with a declared count of 1;
  - `normalize-go.py --check`, `--check-scope tools/phase1-set.tsv` and
    `--selftest`; `shallow-go.py --check`;
  - `oracle-check.sh asts` and `mutation-asts`;
  - `gen-slices-kat.sh --check`, `gen-points-vars.sh --check`,
    `gen-points-kat.sh --check`, and `tools/points-mutations.sh`.
- **Shared text:** tracked files and commit messages are shared with
  co-workers. They follow the wording rules for files
  shared with co-workers, and commits carry no trailers.

## Review Focus

1. **An untyped constant silently truncated to `int8`.**
   - What could break: `int8(200)` written as a constant, or `x + 200` with
     `x int8`, must be refused, not wrapped.
   - What checks it: Task 2 adds refusal tests.
2. **A negative `int8` index wrapping instead of panicking.**
   - What could break: `v.points[x/2]` with `x = -1` gives index 0 in Go
     (`-1/2 = 0`), but `x = -3` gives −1, which must panic.
   - What checks it: Task 2 adds guards; Task 4 adds known answers.
3. **`>>` on a negative `int8` treated as logical.**
   - What could break: `x >> 7` for `x = -5` must be −1.
   - What checks it: Task 2 guards against the Go probe.
4. **The receiver element in a nested chain.**
   - What could break: in `v.points[i+1].FromP3(…v.points[i]…)`, the write
     must land in element `i+1`, after the inner calls read element `i`.
   - What checks it: Task 2 adds an order test; Task 4 compares every
     table entry.
5. **A temporary not moved to the heap.**
   - What could break: `tmpP3`, `tmpP1xP1`, `q2` have methods called on
     them; a frame pointer must never escape into a callee.
   - What checks it: Task 2 adds promotion tests.

---

### Task 1: Front end for int8 and the tables, and the scan

**Files:**
- Modify: `GoFips140Lean/Go/Grammar.lean`, `Syntax.lean` (if `GoType.int8`
  must exist for parsing; `Syntax.lean` is not pinned), `Surface.lean` /
  `Sexp.lean` as needed, `tools/normalize-go.py`, `tools/manifest.toml`,
  `tools/go-oracle/main.go` and fixtures
- Test: `Tests/Point.lean` or a new `Tests/Table.lean` (parse level)

**Interfaces:**
- Produces: the six table functions and four table types parse and
  normalize; the scan table of lowering refusals (in the task report, not
  tracked).

- [ ] **Step 1:** Write parse-level tests: `x int8` as a parameter, an
  `int8` literal in a conversion, `[8]projCached` and `[64]affineCached`
  as struct fields, `v.points[i+1].FromP3(…)`, `*dest = v.points[x/2]`.
- [ ] **Step 2:** Build the test module. Expected: FAIL where the front end
  lacks a form.
- [ ] **Step 3:** Teach the grammar and normalizer each missing form, with
  any rewrite recorded and the go-oracle comparing originals. Emit the six
  heads and four type declarations; do not yet emit bodies.
- [ ] **Step 4:** Scan: run `lowerProgFn` on the six targets in a test link
  set built like the point set, and record each refusal and its reason in
  the task report.
- [ ] **Step 5:** Run the global checks. Commit with the message
  `Lookup tables reach lowering: int8 in the front end`.

### Task 2: int8 in the evaluator, and the lowering for tables

**Files:**
- Modify: `GoFips140Lean/Go/Value.lean`, `Prelude.lean`, `Semantics.lean`,
  `Lower.lean`, `Analysis.lean`, `Syntax.lean`, `tools/check-axioms.sh`
  (up to five re-pins), `tools/goprobe-shift/main.go` (or a new probe)
- Test: `Tests/Int8.lean` (new), `Tests/Lower.lean` (a `Tables` section),
  `Tests/Rejection.lean`

**Interfaces:**
- Consumes: Task 1's front end and scan.
- Produces: `GoType.int8`, `GoValue.i8 (v : Int8)`; Prelude operations for
  `int8` (report their names); `lowerProgFn` accepts every form Task 1's
  scan refused for the six targets.

- [ ] **Step 1:** Extend the Go probe to print, for `int8` at −128, −1, 0,
  1, 127: `+ - * & | ^ &^`, `/` and `%` (including `-128 / -1`,
  `-128 % -1`), `<<` and `>>` by 0, 1, 7, 8, comparisons, and conversions
  to and from `uint8`, `uint32`, `uint64`, `int32`, `int64`, `int`
  (including `int8(int(200))` and `uint8(int8(-1))`).
- [ ] **Step 2:** Write `Tests/Int8.lean`: one labelled `#guard` per probe
  line; division by zero stops; an index `x/2` with `x = -3` stops and with
  `x = -1` reads element 0.
- [ ] **Step 3:** Write the lowering tests: `_lower_eq` theorems
  (`decide +kernel`) for `nafLookupTable5.SelectInto` and for the
  `projLookupTable.FromP3` loop body from their real source; an order test
  for the nested chain (element `i` read before element `i+1` written);
  promotion tests for `tmpP3`, `tmpP1xP1`, `q2`; in `Tests/Rejection.lean`,
  refusals for an untyped constant that does not fit `int8` (`int8(200)`,
  `x + 200`).
- [ ] **Step 4:** Build the test modules. Expected: FAIL.
- [ ] **Step 5:** Implement. Extending an operation to `i8` must only turn
  today's refusals into values; no existing result changes. Existing
  lowering output stays byte-identical (hash every library `GoFunc` and
  `List GoStmt` constant before and after).
- [ ] **Step 6:** Build the test and gate modules one at a time. Expected:
  PASS. Record the kernel times.
- [ ] **Step 7:** Re-pin each changed trusted file with a history line. Run
  the global checks. Commit with the message
  `int8, and lowering for the lookup tables`.

### Task 3: The six targets whole

**Files:**
- Modify: `tools/manifest.toml` (the tables file in the edwards25519 link
  set), `tools/normalize-go.py`, `tools/refusals.tsv` (remove 6 rows),
  `GoFips140Lean/Phase1/Edwards25519Src.lean` (generated),
  `GoFips140Lean/Phase1/Edwards25519Prog.lean`

**Interfaces:**
- Consumes: Task 2's lowering.
- Produces: the six methods in the linked point program and the four table
  types in its type table; `runPoint` works on table receivers.

- [ ] **Step 1:** Emit the six bodies through the link set; extend the
  distinct-key and no-type-equals-package guards and the one-list /
  one-constant guards to the new names.
- [ ] **Step 2:** Build each module. Expected: PASS, with a kernel-checked
  lowering-success proof for each target.
- [ ] **Step 3:** Remove the six `refusals.tsv` rows; update normalizer
  selftest pins and list which.
- [ ] **Step 4:** Run the global checks and rebuild `Tests.PointsKAT`,
  `Tests.PointVars`, `Tests.Ed25519KAT`, `Tests.SlicesKAT`. Record kernel
  times. Commit with the message `Lookup tables whole`.

### Task 4: Known answers, planted bugs, NOTES and the spec amendment

**Files:**
- Modify: `tools/gen-points-kat.sh` and
  `tools/kat/zz_points_kat_gen_test.go` (or create a tables generator in
  the same style), `Tests/PointsKAT.lean` (generated) or a new
  `Tests/TablesKAT.lean`, `GoFips140Lean/Phase1/PointHarness.lean`,
  `tools/points-mutations.sh`, `tools/check-axioms.sh` (list a new kernel
  theorem if one is added), `NOTES.md`,
  `docs/design/specs/2026-11-01-phase1-tables-design.md` (Amendment 1)

**Interfaces:**
- Consumes: the linked program, `runPoint`, the harness rules in
  `PointHarness.lean`.

- [ ] **Step 1:** Generate known answers: each table's `FromP3` from the
  identity, the generator and 3·G, every entry compared;
  `nafLookupTable5.SelectInto` for x = 1, 3, …, 15;
  `nafLookupTable8.SelectInto` for x = 1, 3, …, 127; each `SelectInto`
  with x = −1 (Go reads element 0, since −1/2 = 0 — this is what catches
  the `x>>1` and round-down bugs), and with x = −3 and x one past the last
  odd value, which panic.
  Measure `nafLookupTable8.FromP3` in the interpreter on one vector first.
- [ ] **Step 2:** Harnesses keep points and tables on the heap, count a
  panic only with a control call that returns, and check that `q` is
  unchanged by `FromP3` and the table by `SelectInto`.
- [ ] **Step 3:** Kernel subset: `projLookupTable.FromP3`,
  `nafLookupTable5.FromP3` and both `SelectInto` methods, sized under 30 s
  and 8 GB; the existing no-`Invert` program check covers the subset.
- [ ] **Step 4:** Add to `tools/points-mutations.sh`, each caught: `x/2`
  replaced by `x>>1`; `nafLookupTable5.FromP3` adding `q` instead of `q2`;
  `int8` division rounding down (applied to the program's use, not to the
  trusted Prelude); one fewer iteration in `nafLookupTable8.FromP3`.
- [ ] **Step 5:** NOTES section: `int8` and its rules; the lowering forms
  added; the linked set; the kernel subset and what it excludes; every
  re-pin with its reason; over-refusals. Spec Amendment 1: the four-task
  order, and anything that differs from the spec as built.
- [ ] **Step 6:** Run the global checks and rebuild every KAT module.
  Record all kernel times. Check each exit criterion in the spec and list
  it in the report. Commit with the message
  `Lookup tables: known answers from Go, planted bugs and NOTES`.
