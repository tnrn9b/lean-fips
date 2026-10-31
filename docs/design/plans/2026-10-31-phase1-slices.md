# Fixed slices, errors and calls between packages: implementation plan

**Goal:** Add fixed slices, `range`, `break`, unsigned `/` and `%`, tuple
assignment, pointer conversions, an `error` value and programs made of
several packages to the Go embedding. Then translate 21 more Phase 1
functions whole, and remove the `ConstantTimeCompare` rewrite.

**Architecture:**
- The evaluator gains a slice value: a view into a heap cell. Lowering marks
  any local array that is sliced, so it is allocated on the heap where it is
  declared.
- Lowering gains the new forms and resolves package-qualified calls.
- The normalizer emits the new targets whole, and Go-generated known answers
  check them.

**Tech stack:** Lean 4.35.0, Python 3 (tools/normalize-go.py), Go
1.24.13 checked against the pinned go1.24.7 sources (known answers and the
oracle).

**Spec:** docs/design/specs/2026-10-31-phase1-slices-design.md

## Global Constraints

- **Proofs:** kernel-only. No `native_decide` or `bv_decide`, and
  `ALLOW_NATIVE` stays empty.
- **Pinned files:**
  - `Go/Value.lean`, `Semantics.lean` and `Program.lean` are re-pinned once,
    in Task 1.
  - `Go/Analysis.lean` and `Lower.lean` are re-pinned once, in Task 2.
  - `Prelude.lean` and `Bits.lean` do not change.
  - Each re-pin goes in the same commit as its change, with a history line
    in `tools/check-axioms.sh`.
- **Theorems:** no existing theorem statement changes. Proofs may be repaired.
- **Kernel budget:**
  - Every existing kernel check stays under 60 s and 16 GB.
  - Each task records the times of `p256Mul_eval`, `eval_mul_lit` and
    `add64_source`.
  - The `p256_kat_kernel` heartbeat limit stays at 400000 or below.
- **Memory safety:**
  - Run every `lake` or `lean` command as
    `nohup /tmp/wd.sh LOG zsh -c '…' &`, one job at a time, and poll LOG for
    `EXIT` or `WATCHDOG`.
  - After a change to a core file, build modules one at a time.
  - `#eval` every Bool before you `decide` it.
  - Put a concrete `#guard` before every `kernel_rfl`.
- **Pinned source:** `reference/go1.24.7/`. `internal/byteorder/byteorder.go`
  is added there in Task 3, with its sha256 in the README. The Mac's
  go1.24.13 copies must match the pinned sha256 before any known answers are
  generated.
- **Checks that must pass at the end of every task:**
  - `lake build`, with no warnings;
  - `lake test`;
  - `bash tools/check-axioms.sh`, with a declared count of 1;
  - `normalize-go.py --check`, `--check-scope tools/phase1-set.tsv` and
    `--selftest`;
  - `shallow-go.py --check`;
  - `oracle-check.sh asts` and `mutation-asts`.
- **Shared text:** tracked files and commit messages are shared with
  co-workers. They follow the wording rules for files
  shared with co-workers, and commits carry no trailers.

## Review Focus

1. **Heap promotion misses an array.**
   - What could break: an array whose address is passed to a callee that
     slices it (`v.bytes(&out)` → `out[:]`). The evaluator must find a heap
     pointer, never a frame pointer.
   - What checks it: Task 1 adds a guard that slicing through a frame pointer
     stops evaluation. Task 2 adds a lowering test that `Bytes`' `out` is
     marked.
2. **`copy` with overlapping operands.**
   - What could break: `copy(s[1:], s)` must behave as if it went through a
     temporary.
   - What checks it: Task 1 adds proof tests for forward and backward
     overlap. Task 4 adds a known answer from Go.
3. **Order inside a tuple assignment.**
   - What could break: `v[i], v[len(v)-1-i] = v[len(v)-1-i], v[i]` must read
     both right-hand sides, and both left indices, before either write.
   - What checks it: Task 2 adds an order test. Task 4 adds an in-place
     `InvertEndianness` known answer and a write-first mutation.
4. **Ranging over an array copies it.**
   - What could break: in `for i, x := range arr`, writes to `arr` in the body
     must not change `x` on later iterations.
   - What checks it: Task 1 adds a proof test that writes `arr[i+1]` in the
     body.
5. **Loop bounds over a name changed through a pointer.**
   - What could break: a bound `len(v)/2` is safe only when the body cannot
     re-slice `v`.
   - What checks it: Task 2 adds a refusal test for a body that assigns `v`.

---

### Task 1: Slices, errors and the new statements in the evaluator (risk first)

**Files:**
- Modify: `GoFips140Lean/Go/Value.lean`, `Semantics.lean`, `Program.lean`,
  `Syntax.lean` (and `Sexp.lean`, `Surface.lean` or `StmtBuilders.lean` as
  the new constructors require), `tools/check-axioms.sh` (three re-pins)
- Create: `Tests/Slice.lean`

**Interfaces (produced):**
- `GoValue.slice (cell : Nat) (path : List Nat) (off len cap : Nat)`
- `GoValue.err (msg : Option String)`, where `none` is the nil error
- Expression forms:
  - index on a slice or a pointer to an array;
  - `sliceExpr base lo? hi?`;
  - `len` and `cap` on slices;
  - `errNew (msg : String)`;
  - unsigned `div` and `mod`;
  - `convPtr`.
- Statement forms:
  - `brk`;
  - `rangeLoop (idx : Name) (val : Option Name) (operand) (body)`;
  - `assign2 (t1 t2 : Target) (e1 e2 : Expr)`;
  - `copyStmt`, or `copy` as a value-returning builtin;
  - `makeSlice (k : Nat)`;
  - `declHeapArr (x : Name) (ty)`, a local array allocated on the heap.
- `Program` holds functions under package-qualified names. Each package has
  its own globals. `runProgWith` takes the merged globals.

  Report the exact constructor names you chose. Task 2 consumes them.

- [ ] **Step 1:** Write `Tests/Slice.lean`. Each check below is a labelled
  `#guard` on a small hand-built program:
  - slicing a heap array, writing through the slice, and reading the array
    back;
  - two slices of one cell seeing each other's writes;
  - `copy` forward overlap and `copy` backward overlap, matching Go's
    results (`copy(s[1:], s)` on `[1,2,3,4]` gives `[1,1,2,3]`, and
    `copy(s, s[1:])` gives `[2,3,4,4]`);
  - `copy` returning `min` of the two lengths;
  - an index equal to `len` stopping with no result;
  - `s[a:b]` with `b > cap` stopping with no result;
  - `make([]byte, 3)` being three zeros in a fresh cell;
  - `range` over an array copying it (the body writes `arr[i+1]`; the values
    seen are the originals);
  - `range` over a slice seeing writes made to later elements;
  - `break` leaving only the innermost loop;
  - tuple assignment swapping `v[0], v[1]`;
  - `7 / 2 = 3`, `7 % 2 = 1`, and `x / 0` stopping with no result;
  - `errNew "m"` compared with nil, and the nil error compared with nil;
  - slicing through a frame pointer stopping with no result;
  - a call through a package-qualified name in a two-package program.
- [ ] **Step 2:** Build `Tests.Slice` under the watchdog. Expected: FAIL,
  because the constructors don't exist yet.
- [ ] **Step 3:** Implement the values and semantics. Every slice access
  checks `i < len`, and re-slicing checks `lo ≤ hi ≤ cap`. `copy` reads the
  whole source range before writing. `range` evaluates its operand once.
  Tuple assignment evaluates both left indices and both values, left to
  right, before writing. Existing evaluation must not change: run the
  existing `Tests.Heap`, `Tests.Lower` and the P-256 evaluations.
- [ ] **Step 4:** Build `Tests.Slice`, `Tests.Heap` and the gate modules one
  at a time. Expected: PASS. Record the three kernel times.
- [ ] **Step 5:** Re-pin Value, Semantics and Program in
  `tools/check-axioms.sh`, with history lines. Run the global checks.
  Commit with the message
  `Evaluator: slices, errors, range, break and calls between packages`.

### Task 2: Lowering for slices, the new statements and qualified calls

**Files:**
- Modify: `GoFips140Lean/Go/Lower.lean`, `Analysis.lean`,
  `GoFips140Lean/Go/Grammar.lean` (new Go forms), `tools/check-axioms.sh`
  (two re-pins)
- Test: `Tests/Lower.lean`

**Interfaces:**
- Consumes: the constructors Task 1 reports.
- Produces:
  - `lowerProgFn` accepts slice parameters and results (`[]T`),
    `s[i]`, `s[a:b]`, `len`, `cap`, `copy`, `make([]T, k)` with a constant
    `k`, `for … range`, `break`, `a, b = e1, e2`, unsigned `/` and `%`,
    `(*T)(p)`, `errors.New(<string>)`, `err == nil` and `err != nil`, and
    calls `pkg.F(…)` resolved through a `PkgTable : List (String × SigTable)`.
  - `Analysis.heapArrays : body → List Name`, the locals to allocate on the
    heap. These are arrays that are sliced, or whose address is passed to a
    call or stored.
  - `Analysis.loopBoundSafe` is extended to the spec's rule.

- [ ] **Step 1:** Add `_lower_eq` theorems, proved `by decide +kernel`, for:
  - a function that slices a local array (the local is emitted as a heap
    array declaration);
  - `bytes`-shaped code: a `range` over an array literal, a nested `range`
    with `break`, and `/` and `%`;
  - a swap in a loop with bound `len(v)/2`;
  - a call to `subtle.ConstantTimeCompare` resolved through the package
    table.
- [ ] **Step 2:** Add named refusals:
  - `break` outside a loop;
  - signed `/` and `%`;
  - a loop bound whose name the body assigns;
  - a non-constant `make` length;
  - `append`;
  - a labelled `break`;
  - `errors.New` with a non-constant argument.
- [ ] **Step 3:** Add a run-time order test: in `a[f()], a[g()] = h(), k()`,
  calls with effects on a shared counter happen in the order f, g, h, k.
- [ ] **Step 4:** Implement the lowering and the analysis. Existing
  lowering output must not change. Every existing `_lower_eq` theorem must
  still prove without a statement change.
- [ ] **Step 5:** Build, re-pin Lower and Analysis, and run the global
  checks. Commit with the message
  `Lower: slices, range, break, swaps and calls between packages`.

### Task 3: byteorder, the 21 targets whole, and ConstantTimeCompare from source

**Files:**
- Create:
  - `reference/go1.24.7/internal/byteorder/byteorder.go`, copied from
    go1.24.13 after a sha256 check against go1.24.7, with its sha256 added
    to the reference README;
  - a generated byteorder source module, following the math/bits
    precedent.
- Modify:
  - `tools/manifest.toml`: `whole` lists for field `Equal`, `IsNegative`,
    `Absolute`, `SqrtRatio`, `Bytes` and `bytes`; for each fiat curve
    `InvertEndianness`, `Equal`, `One`, `Set`, `Bytes`, `bytes` and the fiat
    helpers they call; subtle `ConstantTimeCompare`; and the byteorder
    functions used;
  - `tools/normalize-go.py`, the package table and qualified names;
  - `tools/refusals.tsv`, removing the 21 rows;
  - the generated source modules;
  - `GoFips140Lean/Fips140/SubtleDerived.lean`, removing the `inline-call`
    rewrite and the hand-written bridge, and reproving
    `constantTimeCompare_spec` against the derived function.

**Interfaces:**
- Consumes: Task 2's `lowerProgFn`, `PkgTable` and `heapArrays`.
- Produces: `<prefix>Fn` for every target and callee, using the existing
  naming scheme; the program tables; and a byteorder package entry. Report
  every name.

- [ ] **Step 1:** List the 21 targets and their call closure. Record any
  callee outside `tools/phase1-set.tsv`. If one is outside the set, use the
  existing `SCOPE_CALLEES` rule (a whole caller, or a caller with a refusal
  row).
- [ ] **Step 2:** Pin byteorder. The sha256 of the go1.24.13 copy must
  equal the go1.24.7 one. If it doesn't, stop and report.
- [ ] **Step 3:** Emit the functions whole. Each must lower with no
  refusal, checked `by decide +kernel`, or by a labelled `#guard` if a body
  is too large.
- [ ] **Step 4:** Remove the `ConstantTimeCompare` rewrite and bridge.
  Reprove `constantTimeCompare_spec` with its statement unchanged, and check
  that the theorem count in `check-axioms` is consistent.
- [ ] **Step 5:** Remove the 21 rows from `tools/refusals.tsv`. Run
  `--check-scope`, `asts` (expected: a higher count) and `mutation-asts`.
- [ ] **Step 6:** Run the global checks. Commit with the message
  `Whole functions for byte encodings, endianness and ConstantTimeCompare`.

### Task 4: Programs, known answers from Go, mutations and NOTES

**Files:**
- Create:
  - `tools/gen-slices-kat.sh`;
  - generator files under `tools/kat/`;
  - `Tests/SlicesKAT.lean`, generated.
- Modify:
  - `GoFips140Lean/Phase1/Edwards25519Prog.lean`, adding the new field
    functions and the byteorder and subtle packages;
  - the fiat program modules, adding the new functions;
  - `NOTES.md`.

**Interfaces:**
- Consumes: Task 3's names.
- Produces: harnesses `runSliceFn`, or extensions of `runField` and the fiat
  harnesses, that pass byte slices backed by harness heap cells and read
  them back.

- [ ] **Step 1:** Write `gen-slices-kat.sh`.
  - Before generating, check the pinned sha256 of every source file used,
    and build with `-tags purego`.
  - Emit vectors for:
    - field `Equal`, `IsNegative`, `Absolute`, and `SqrtRatio` (both
      results, with the inputs including a square and a non-square);
    - `Bytes`, for edwards25519 and all four fiat curves;
    - fiat `Equal`, `One` and `Set`;
    - `InvertEndianness` at lengths 0, 1, 2, 31 and 32, run in place;
    - `ConstantTimeCompare` on equal, unequal, different-length and empty
      inputs;
    - `copy` onto itself and onto overlapping halves, using a small Go
      driver in the generator.
  - For field elements, use the previous inputs: 0, 1, p−1, a value with the
    top limb set, and four fixed pseudo-random values.
- [ ] **Step 2:** Build the programs and harnesses. Check every vector with
  `#guard`, and check a few cheap ones by kernel if measured below the
  limit. Measure the fuel depth and record it.
- [ ] **Step 3: Mutations.** On scratch copies, do each of these and confirm
  a known-answer guard fails:
  - a slice bound off by one in `bytes`;
  - tuple assignment changed to write first;
  - `LEPutUint64` with its bytes reversed.

  Record the counts. Do not commit the scratch copies.
- [ ] **Step 4:** Write a NOTES section. It covers:
  - the slice model and heap promotion, with the soundness argument;
  - errors;
  - the new statements and their order rules;
  - the loop-bound rule;
  - programs made of several packages;
  - the byteorder pin;
  - the removal of the `ConstantTimeCompare` rewrite;
  - the provenance of the known answers;
  - the mutation results;
  - the three kernel times.

  It contains no piece, plan or task numbers.
- [ ] **Step 5:** Run the global checks. Record the clean build time.
  Commit with the message
  `Programs for byte encodings and ConstantTimeCompare, with known answers from Go`.
