# edwards25519 points: implementation plan

**Goal:** Translate the 25 edwards25519 point functions in the Phase 1 set,
and their callee `checkInitialized`, whole from the pinned go1.24.7 source,
with the evaluator and lowering additions they need, the package variables
checked, and known answers from Go.

**Architecture:**
- The evaluator gains struct and array equality, `panic`, and a slice
  literal of constant length. Points are ordinary nested structs on the
  heap; `&p.x` is an `hptr` with a longer path.
- Lowering gains discarded-result calls, nested places, whole-struct copy,
  `new(T)` and `T{}` for structs, heap promotion of struct locals, and the
  variadic call to `checkInitialized`.
- The point methods are a linked set beside the unqualified field
  functions. `d`, `identity` and `generator` are Go-generated literals
  checked in Lean with translated functions; `d2` is evaluated.

**Tech stack:** Lean 4.35.0, Python 3 (tools/normalize-go.py), Go 1.24.13
checked against the pinned go1.24.7 sources (known answers, the oracle and
the package-variable limbs).

**Spec:** docs/design/specs/2026-11-01-phase1-points-design.md

## Global Constraints

- **Proofs:** kernel-only. No `native_decide` or `bv_decide`, and
  `ALLOW_NATIVE` stays empty.
- **Pinned files:**
  - `Go/Semantics.lean` is re-pinned once, in Task 1.
  - `Go/Lower.lean` and `Go/Analysis.lean` are re-pinned once, in Task 2.
  - `Value.lean`, `Program.lean`, `Prelude.lean` and `Bits.lean` do not
    change. If one must, stop and report; the change needs a spec
    amendment.
  - Each re-pin goes in the same commit as its change, with a history line
    in `tools/check-axioms.sh`.
- **Theorems:** no existing theorem statement changes. Proofs may be
  repaired. `ed25519_kat_kernel`, `p256_kat_kernel` and `slices_kat_kernel`
  keep their statements.
- **Kernel budget:**
  - Every existing kernel check stays under 60 s and 16 GB.
  - Each task records the times of `p256Mul_eval`, `eval_mul_lit` and
    `add64_source` (last: 3.96 s, 3.87 s, 43.6 ms).
  - The `p256_kat_kernel` heartbeat limit stays at 400000 or below.
- **Memory safety:**
  - Run every `lake` or `lean` command as `/tmp/wd.sh LOG zsh -c '…'`, one
    job at a time, and read LOG for `EXIT` or `WATCHDOG`.
  - After a change to a core file, build modules one at a time.
  - `#eval` every Bool before you `decide` it.
  - Put a concrete `#guard` before every `kernel_rfl`.
- **Pinned source:** `reference/go1.24.7/edwards25519/`. The Mac's go1.24.13
  copies must match the pinned sha256 before any limbs or known answers are
  generated, and generation uses `-tags purego`. A Go test file placed in a
  fips140 package must not use a `switch` with many cases (the linker
  refuses the jump table); use `if` chains.
- **Linking:** point and field functions are unqualified, keyed by receiver
  type (`Point.Add`, `projP1xP1.Add`, `Element.Add`), through the manifest
  `link` key. `subtle` is a named package. The linked set carries the
  distinct-key and no-type-equals-package guards.
- **Checks that must pass at the end of every task:**
  - `lake build`, with no warnings;
  - `lake test`;
  - `bash tools/check-axioms.sh`, with a declared count of 1;
  - `normalize-go.py --check`, `--check-scope tools/phase1-set.tsv` and
    `--selftest`;
  - `shallow-go.py --check`;
  - `oracle-check.sh asts` and `mutation-asts`;
  - `gen-ed25519-kat.sh --check` and `gen-slices-kat.sh --check`, if they
    exist.
- **Shared text:** tracked files and commit messages are shared with
  co-workers. They follow the wording rules for files
  shared with co-workers, and commits carry no trailers.

## Review Focus

1. **A struct local is not moved to the heap.**
   - What could break: `var invZ field.Element; invZ.Invert(&p.z)` or
     `tmp := Point{}; tmp.Add(…)`. A frame pointer escaping into a callee
     must never be accepted.
   - What checks it: Task 2 adds a lowering test that each such local is
     declared with `varDeclHeap`, and a refusal test for a shape the
     analysis cannot mark.
2. **`*v = *u` shares storage instead of copying.**
   - What could break: after `v.Set(u)`, a write to `u.x` must not change
     `v.x`.
   - What checks it: Task 1 adds an evaluator guard; Task 4 adds a known
     answer and the shallow-copy planted bug.
3. **A receiver aliases an argument.**
   - What could break: `v.Add(v, v)`, `v.fromP1xP1(p)` where `p` overlaps
     `v`, `v.YplusX.Multiply(&v.YplusX, &invZ)`.
   - What checks it: Task 4 adds known answers with every receiver aliased.
4. **Equality on a type that is not comparable.**
   - What could break: `==` on a slice, or on a struct holding one, must be
     a fault, not `false`.
   - What checks it: Task 1 adds a guard; Task 2 adds a refusal test.
5. **`checkInitialized`'s arguments.**
   - What could break: arguments evaluated in the wrong order, or the slice
     shared between calls; an uninitialized point must panic.
   - What checks it: Task 2 adds an order test with two calls as arguments;
     Task 4 adds uninitialized-point known answers.

---

### Task 1: Scan, then equality, panic and slice literals in the evaluator

**Files:**
- Modify: `GoFips140Lean/Go/Semantics.lean`, `Syntax.lean` (and
  `Sexp.lean`, `Surface.lean` or `StmtBuilders.lean` as the new constructors
  require), `tools/check-axioms.sh` (one re-pin)
- Create: `Tests/Point.lean`
- The scan result goes in the task report, not in a tracked file.

**Interfaces (produced):**
- Expression forms: `eqStruct`-style equality on structs and arrays (reuse
  `GoBinOp.eq` if it can be extended without changing existing results),
  `sliceLit (elemType : GoType) (es : List GoExpr)` (a fresh heap array and
  a slice of all of it).
- Statement form: `panic (msg : String)`.
- Report the exact constructor names. Task 2 consumes them.

- [ ] **Step 1:** Scan. Run the package lowering (`lowerProgFn`) on the 25
  targets and `checkInitialized`, with the field functions in the package
  table, and record each refusal and its reason in the task report. Confirm
  that `Multiply`, `Square`, `Add`, `Subtract`, `Negate`, `Set`, `Select`,
  `Swap`, `Equal`, `Invert`, `Zero` and `One` are whole; list any that are
  not (Task 3 brings them in as callees). Confirm whether range over a
  slice of pointers already evaluates. If the scan shows an evaluator
  addition below is unnecessary, drop it and say so.
- [ ] **Step 2:** Write `Tests/Point.lean` with labelled `#guard`s on small
  hand-built programs:
  - two equal `Element`-shaped structs compare equal; one differing limb
    compares unequal; a nested struct (`Point`-shaped) compares field by
    field; a struct compared with its zero value;
  - `==` on a slice value stops with no result;
  - `panic "m"` stops with no result, inside a loop and inside a callee;
  - `*v = *u` with `v` and `u` distinct: a later write to `u.x` leaves
    `v.x` unchanged; with `v = u`: the value is unchanged;
  - `sliceLit` of two heap pointers: `len` is 2, ranging reads both, and
    two evaluations give two distinct cells.
- [ ] **Step 3:** Build `Tests.Point` under the watchdog. Expected: FAIL,
  because the constructors don't exist yet.
- [ ] **Step 4:** Implement in `Semantics.lean`. Equality is defined only
  when both operands are comparable (integers, bools, pointers, and structs
  and arrays of comparable values) and otherwise stops with no result.
  Existing evaluation must not change: run `Tests.Heap`, `Tests.Slice`,
  `Tests.Lower` and the P-256 evaluations.
- [ ] **Step 5:** Build `Tests.Point`, `Tests.Heap`, `Tests.Slice` and the
  gate modules one at a time. Expected: PASS. Record the three kernel times.
- [ ] **Step 6:** Re-pin Semantics with a history line. Run the global
  checks. Commit with the message
  `Evaluator: struct equality, panic and slice literals`.

### Task 2: Lowering for points

**Files:**
- Modify: `GoFips140Lean/Go/Lower.lean`, `Analysis.lean`,
  `tools/normalize-go.py` (the `var a, b T` split), `tools/check-axioms.sh`
  (two re-pins)
- Test: `Tests/Lower.lean` (a `Points` section), `Tests/Rejection.lean`

**Interfaces:**
- Consumes: Task 1's constructors.
- Produces: `lowerProgFn` accepts, inside a linked set:
  - a call statement whose result is discarded, and a chained call on
    `new(T)`;
  - nested places `&a.f.g`, `a.f` as a receiver, `&a.f[i]`;
  - `*p = *q` and `*p = e` for struct values;
  - `new(T)` and `T{}` for struct types;
  - `checkInitialized(e1, …, en)` lowered to `sliceLit` of the arguments.
  `Analysis.heapArrays` (rename only if every caller is updated) marks
  every local struct or array whose address is taken or on which a
  pointer-receiver method is called.

- [ ] **Step 1:** Write the tests in `Tests/Lower.lean`:
  - `_lower_eq` theorems (`decide +kernel`) for `projP2.FromP3`,
    `projP1xP1.Double` and `affineCached.FromP3` built from their real
    source bodies;
  - heap promotion: in `affineCached.FromP3`, `invZ` is declared with
    `varDeclHeap`; in a body `tmp := Point{}; tmp.fromP1xP1(p)`, `tmp` is
    too;
  - order: `checkInitialized(f(), g())` evaluates `f` then `g`, and two
    calls produce two cells;
  - `var a, b, c field.Element` lowers to three declarations.
  In `Tests/Rejection.lean`: `==` on a slice-typed operand is refused; a
  variadic call to a function other than `checkInitialized` is refused; a
  method call on a local whose promotion the analysis cannot establish is
  refused.
- [ ] **Step 2:** Build `Tests.Lower` and `Tests.Rejection`. Expected:
  FAIL.
- [ ] **Step 3:** Implement in `Lower.lean`, `Analysis.lean` and the
  normalizer. Existing lowering output stays byte-identical: rebuild
  `Tests.Lower`'s existing section and the generated modules unchanged.
- [ ] **Step 4:** Build the test modules and gate modules one at a time.
  Expected: PASS. Record the three kernel times.
- [ ] **Step 5:** Re-pin Lower and Analysis with history lines. Run the
  global checks. Commit with the message `Lower: points, struct copies and
  checkInitialized`.

### Task 3: The 25 targets whole, the linked set and the package variables

**Files:**
- Modify: `tools/manifest.toml` (a `link` list for edwards25519.go),
  `tools/normalize-go.py`, `tools/refusals.tsv` (remove 25 rows),
  `tools/go-oracle/main.go` and fixtures if a new form needs printing,
  `GoFips140Lean/Phase1/Edwards25519Src.lean` (generated),
  `GoFips140Lean/Phase1/Edwards25519Prog.lean`
- Create: `tools/gen-points-vars.sh`, `tools/kat/zz_points_vars_gen_test.go`,
  `GoFips140Lean/Phase1/PointVars.lean` (generated limbs),
  `Tests/PointVars.lean`

**Interfaces:**
- Consumes: Task 2's lowering.
- Produces: `edPointProg : Program` (point methods, `checkInitialized`,
  field functions, `subtle`), `edPointGlobals` with `d`, `d2`, `identity`,
  `generator`; `runPoint (fn : String) (args : List GoValue) (heap) :
  Option (GoValue × Heap)` in the style of `runField`.

- [ ] **Step 1:** Emit the 25 targets and `checkInitialized` through a
  `link` list, with any field callee the Task 1 scan found missing. Add the
  distinct-key and no-type-equals-package guards for `edPointProg`.
- [ ] **Step 2:** Write `tools/gen-points-vars.sh`: it runs a Go test
  dropped into the pinned edwards25519 package that prints the limbs of
  `d`, `identity` and `generator`, and writes `PointVars.lean`. It has a
  `--check` mode.
- [ ] **Step 3:** Have the normalizer copy the three 32-byte source
  encodings from the pinned `edwards25519.go` into the generated module.
  Write `Tests/PointVars.lean`:
  - `Element.Bytes(d)` equals the source bytes of `d`;
  - `d2` is the evaluator's result of `new(field.Element).Add(d, d)`;
  - `identity`'s coordinates are (0, 1, 1, 0), and its encoding equals the
    source bytes;
  - `generator`'s encoding (y/z with the sign bit of x/z in bit 255,
    computed with translated `Invert`, `Multiply`, `Bytes`, `IsNegative`)
    equals the source bytes;
  - one kernel theorem `point_vars_kernel` for these four facts.
- [ ] **Step 4:** Build each module, then `Tests.PointVars`. Expected:
  PASS. Remove the 25 `refusals.tsv` rows; update normalizer selftest pins
  and list which.
- [ ] **Step 5:** Run the global checks, and rebuild `Tests.Ed25519KAT` and
  `Tests.SlicesKAT`. Record the three kernel times. Commit with the message
  `edwards25519 points whole, with the package variables checked`.

### Task 4: Known answers, planted bugs and NOTES

**Files:**
- Create: `tools/gen-points-kat.sh`, `tools/kat/zz_points_kat_gen_test.go`,
  `Tests/PointsKAT.lean` (generated), `GoFips140Lean/Phase1/PointHarness.lean`,
  `tools/points-mutations.sh`
- Modify: `tools/check-axioms.sh` (list `points_kat_kernel`), `NOTES.md`,
  `README.md` if it lists the generators

**Interfaces:**
- Consumes: `edPointProg`, `edPointGlobals`, `runPoint`.
- Produces: harnesses that take the program they run (so a mutated program
  can be checked against the same vectors), in the style of
  `SliceHarness.lean`.

- [ ] **Step 1:** Write the generator. Every target is covered, with these
  inputs: the identity, the generator and its multiples 2–8 (computed in
  Go); `p + p` and `p + (−p)`; every receiver aliased with an argument
  (`v.Add(v, v)`, `v.Subtract(v, v)`, `v.Negate(v)`, `v.Set(v)`,
  `v.fromP1xP1(p)` with overlapping storage where Go allows it); `Select`
  and `CondNeg` with conditions 0 and 1; `Equal` on the same point scaled
  by a nonzero `Z`; uninitialized points (zero value) passed to `Add`,
  `Subtract`, `Negate` and `Equal`, where Go panics.
- [ ] **Step 2:** Write the harnesses. A panic counts only if the run stops
  abnormally (not out of fuel) and a control call with initialized operands
  returns. Operands Go leaves unchanged are checked unchanged.
- [ ] **Step 3:** Generate `Tests/PointsKAT.lean` with every vector as a
  `#guard`, and a `points_kat_kernel` theorem over a subset. Measure the
  kernel time and peak memory on 3 vectors first, then scale so it stays
  under 30 s and 8 GB at the default heartbeat limit.
- [ ] **Step 4:** Write `tools/points-mutations.sh`. It applies each planted
  bug to a scratch copy of the generated program, runs the vectors, and
  fails unless every bug is caught:
  - `ZZ2.Add(&ZZ2, &ZZ2)` moved after `v.Z.Add` in `projP1xP1.Add`;
  - `Sub`'s flipped `q.YminusX`/`q.YplusX` restored to `Add`'s order;
  - `*v = *u` replaced by copying only `x` and `y`;
  - `checkInitialized` testing only `p.x`.
- [ ] **Step 5:** NOTES section for this sub-piece: the struct model and
  heap promotion of structs; equality and its comparable-type rule;
  `panic`; the `checkInitialized` slice; the linked set; the package
  variables and the one trust assumption (Go's `SetBytes` round trip); every
  re-pin with its reason; over-refusals found.
- [ ] **Step 6:** Run the global checks, `gen-points-kat.sh --check`,
  `gen-points-vars.sh --check` and `points-mutations.sh`. Rebuild
  `Tests.PointsKAT`, `Tests.Ed25519KAT`, `Tests.SlicesKAT` and
  `Tests.FiatKAT`. Record all kernel times. Check each exit criterion in
  the spec and list it in the report. Commit with the message
  `edwards25519 points: known answers from Go, planted bugs and NOTES`.
