# Phase 1 piece 2a: gate semantics — implementation plan


**Goal:** Give the four nistec fiat files and the 20 Element `Add`/`Sub`/`Mul`/`Square`/`Select` methods a meaning in Lean. Check that meaning against Go, and measure first whether symbolic evaluation of `p256Mul` is fast enough to build piece 5 on.

**Architecture:** `Go/Value.lean`, `Go/Syntax.lean` and `Go/Semantics.lean` are extended in place:
- values gain arrays, one-field structs and pointers;
- the state gains a stack of caller frames;
- statements gain place assignment, tuple assignment from `math/bits`, and calls.

A new `Go/Program.lean` holds a table of lowered functions and a fuel-indexed call function. It plugs into `evalStmt` through a trailing default argument, so no Phase 0 call site changes. `lower` is widened to whole functions. Named types are resolved through a per-package type table: named integer types become their underlying type, identical-underlying pointer conversions are erased, and structs become `GoType.strct`.

**Tech Stack:** Lean 4.35.0 (Mathlib-free), the DSLean `go` grammar, `tools/normalize-go.py`, `tools/go-oracle`, and Go for known-answer generation.

**Spec:** `docs/design/specs/2026-10-30-phase1-semantics-gate-design.md`

## Global Constraints

- Kernel-only proofs. Do not use `native_decide` or `bv_decide`, and leave `ALLOW_NATIVE` empty.
- `Go/Prelude.lean` and its sha256 pin do not change. The `Go/Semantics.lean` pin in `tools/check-axioms.sh` is updated in Task 1, and again only if a later task must change the file. Each update is a reviewed edit.
- `bits.Mul64`, `bits.Add64` and `bits.Sub64` are declared stand-ins bound to `Go.Arith.mul64`, `add64` and `sub64`. Each is marked `-- GOFIPS` and counted by the gate, so `DECLARED_COUNT` goes from 1 to 4.
- Every Phase 0 and piece 1 theorem, test and oracle keeps passing.
- `lake build` is warning-free, and `lake test`, `bash tools/check-axioms.sh`, `tools/oracle-check.sh asts` and `--check-scope` pass at the end of every task.
- Every new theorem is named and listed in `THEOREMS`.
- Generated Lean files are emitted by `tools/normalize-go.py --emit` and checked by `--check`. They are never hand-edited.
- The measurement bar:
  - the symbolic `p256Mul` theorem elaborates in under 60 s under `set_option maxHeartbeats 2000000`;
  - the full `lake build` grows by less than 10 minutes.
- Known-answer values come from Go running the pinned code. Pinning is by the sha256 of each of the eight fiat source files, the same discipline as `tools/gen-kat.sh`. The Mac's go1.24.13 GOROOT has byte-identical copies, so it may generate. If any sha differs, generate with go1.24.7 in the container.
- Tracked files and commit messages are shared with co-workers. They must contain no description of how they were produced, no review or process narration, and no commit trailers.

## Review Focus

1. **Pointer to a caller's local.** `p256CmovznzU64(&x184, …)` writes into the caller's frame. A write through a pointer must land in the frame the pointer names, not the current one. Tested in Task 1 (`ptr_write_caller_frame`).
2. **Array value semantics.** Assigning an array copies it, so a later write through `&a` must not change the copy. Tested in Task 1 (`array_assign_copies`).
3. **Aliased arguments.** Fiat functions are called with `out1` equal to `arg1` (as in `e.Mul(e, e)`). The result must equal Go's for aliased calls. Tested in Task 5 with aliased known answers.
4. **Signature grouping.** `Add(t1, t2 *P256Element)` gives both names one type. A misparse would reorder or mistype parameters silently. Caught by extending the AST oracle to signatures in Task 3.
5. **Running out of fuel.** A recursive or over-deep call must give `outOfFuel`, never `.ok` with a partial store. Tested in Task 1 (`fuel_exhaustion`).

---

### Task 1: Core values, calls, and the `p256Mul` measurement

`p256Mul` calls `p256CmovznzU64` with `&x184` (p256_fiat64.go:88-374), so this task needs calls and pointers to locals as well as arrays.

**Files:**
- Modify:
  - `GoFips140Lean/Go/Value.lean`
  - `GoFips140Lean/Go/Syntax.lean`
  - `GoFips140Lean/Go/Semantics.lean`
  - `tools/check-axioms.sh` (Semantics pin, `DECLARED_COUNT`, THEOREMS)
  - `NOTES.md`
- Create:
  - `GoFips140Lean/Go/Bits.lean`
  - `GoFips140Lean/Go/Program.lean`
  - `tools/shallow-go.py`
  - `GoFips140Lean/Phase1/P256MulRef.lean` (generated)
- Test:
  - `Tests/Program.lean`
  - `Tests/MeasureP256Mul.lean`

**Interfaces (produced):**
- `Value.lean`:
  - `inductive Step | idx (i : Nat) | fld (f : String)`
  - `structure Ptr where frame : Nat; var : String; path : List Step`
  - `GoValue` gains `| arr (es : List GoValue) | strct (fs : List (String × GoValue)) | ptr (p : Ptr)`
  - `State` gains `frames : List (List (String × GoValue)) := []`. Frame `k` counts from the bottom, and the current frame's number is `frames.length`.
  - `GoPanic` gains `| outOfFuel`. Its docstring says it is not a Go panic.
- `Syntax.lean`:
  - `GoType` gains `| array (n : Nat) (t : GoType) | strct (fs : List (String × GoType)) | ptr (t : GoType)`
  - `inductive Builtin | mul64 | add64 | sub64`
  - A new `GoPlace`, mutual with `GoExpr`: `| var (x : String) | idx (p : GoPlace) (i : GoExpr) | fld (p : GoPlace) (f : String) | deref (e : GoExpr)`
  - `GoExpr` gains `| addr (p : GoPlace) | load (p : GoPlace)`
  - `GoStmt` gains:
    - `| store (p : GoPlace) (e : GoExpr)`
    - `| tuple (lhs : List (Option GoPlace)) (b : Builtin) (args : List GoExpr)`, where `none` is `_`
    - `| call (f : String) (args : List GoExpr)`
  - `DecidableEq` is hand-written wherever nesting defeats `deriving`, following `GoStmt.eqDec`.
- `Bits.lean`: `bitsMul64`, `bitsAdd64` and `bitsSub64`, the three declared stand-ins, defined as `Go.Arith.mul64`, `add64` and `sub64`.
- `Semantics.lean`:
  - `abbrev Calls := String → List GoValue → State → Except GoPanic State`
  - `def Calls.none : Calls` returns `.error .typeError`
  - `evalStmt`, `evalStmtList` and `evalStmts` take a trailing `(calls : Calls := Calls.none)` and pass it to every recursive call.
  - `zeroVal` covers `array` and `strct`.
  - `readPlace` and `writePlace` resolve a `GoPlace` to a `Ptr`, then read or update the named frame along the path.
- `Program.lean`:
  - `structure GoFunc where params : List (String × GoType); body : List GoStmt`. A receiver is the first parameter.
  - `abbrev Program := List (String × GoFunc)`. A method is keyed `"P256Element.Add"`.
  - `def callWith (prog : Program) : Nat → Calls` recurses structurally on fuel. A call:
    1. pushes the caller's `env` onto `frames`;
    2. binds the parameters;
    3. runs the body with `callWith prog n`;
    4. pops, keeping the updated caller frames.
  - `def runProg (prog : Program) (fuel : Nat) (f : String) (args : List GoValue) (st : State) : Except GoPanic (Option GoValue × State)`

- [ ] **Step 1: Write the failing tests** in `Tests/Program.lean`. Each is a `#guard` over a small hand-built `Program`:
  - `ptr_write_caller_frame`: `g(&x)` with body `*out = 7` leaves the caller's `x = u64 7`.
  - `array_assign_copies`: `a := [1,2]; b := a; a[0] = 9` leaves `b = arr [u64 1, u64 2]`.
  - `tuple_add64_carry`: `s, c = bits.Add64(2^64-1, 1, 0)` gives `s = 0` and `c = 1`.
  - `tuple_blank`: `_, c = bits.Sub64(0, 1, 0)` gives `c = 1` and binds nothing else.
  - `fuel_exhaustion`: a function that calls itself gives `.error .outOfFuel` at every fuel from 0 to 50.
  - `index_through_ptr`: `x := (*p)[2]` reads element 2 of the caller's array.
- [ ] **Step 2: Run** `lake build Tests.Program`. Expected: FAIL (unknown identifiers).
- [ ] **Step 3: Implement the interfaces above.** Run `lake build` and fix any Phase 0 proof broken by the new constructors. Use local `simp` fixes; do not change any Phase 0 theorem statement.
- [ ] **Step 4: Run** `lake build && lake test`. Expected: PASS, with no warnings. Phase 0 tests are unchanged.
- [ ] **Step 5: Update the gate.**
  - Re-pin the `Semantics.lean` sha256.
  - Mark the three stand-ins as declared, following the `XORBytes.result` precedent. Set `DECLARED_COUNT=4` and add the new theorems.
  - Run `bash tools/check-axioms.sh`. Expected: PASS, declared 4.
- [ ] **Step 6: Commit** with the message `Go: arrays, pointers, bits stand-ins and calls in the evaluator`.
- [ ] **Step 7: Write `tools/shallow-go.py`.** It reads a function's `<prefix>Src` from `GoFips140Lean/Phase1/NistecFiatSrc.lean`. It emits a Lean `def p256MulRef (a b : Vector UInt64 4) : Vector UInt64 4` as a `let` chain over `Go.Arith.mul64`, `add64`, `sub64` and `cmov`, one `let` per Go statement, in source order. The script refuses any statement form it does not know. Also add `--check` mode. Emit `GoFips140Lean/Phase1/P256MulRef.lean`.
- [ ] **Step 8: Write the measurement tests** in `Tests/MeasureP256Mul.lean`. They use a hand-written `p256MulProg : Program` containing the lowered `p256Mul` and `p256CmovznzU64`. The bodies come from `Go.lowered` once Task 4 exists; until then, hand-lower these two bodies in the test file and mark them as test scaffolding.
  - `p256Mul_concrete`: for `a = b = R mod p` and three other operands, `outArray (runProg p256MulProg 4 "p256Mul" … ) = some (Go.Arith.montMul p 1 a b)`, with `p` taken from piece 4's P-256 instance in `GoFips140Lean/Arith/Curves.lean`. Prove it with `by decide`.
  - `p256Mul_symbolic`: `∀ a b : Vector UInt64 4, outArray (runProg …) = some (p256MulRef a b)`. Prove it with `by intro a b; rfl` under `set_option maxHeartbeats 2000000`. If `rfl` fails or exceeds the bar, try `simp only [runProg, callWith, evalStmts, evalStmt, …]` and record both.
- [ ] **Step 9: Measure and record.**
  - Run `lake env lean Tests/MeasureP256Mul.lean` with `/usr/bin/time` for each theorem.
  - Time the full `lake build` before Task 1 (base commit) and after.
  - Add a dated amendment to `NOTES.md` with these headings: the theorem, the time, the heartbeats, the build delta, and the decision ("direct" or "typed layer").
- [ ] **Step 10: Commit** with the message `Measure symbolic evaluation of p256Mul`.

### Task 2: Typed layer (only if Task 1 records "typed layer")

Skip this task, and note the skip in `NOTES.md`, if Task 1 records "direct".

**Files:**
- Modify: `tools/shallow-go.py` (all in-scope fiat functions), `tools/check-axioms.sh`
- Create: `GoFips140Lean/Go/Shallow.lean`, `GoFips140Lean/Phase1/NistecFiatRef.lean` (generated)
- Test: `Tests/Shallow.lean`

**Interfaces:**
- `Shallow.lean` proves one lemma per statement form that `shallow-go.py` emits. Each lemma says that `evalStmt` on that form, in a state whose environment holds the `let`-bound values, gives the state extended by the corresponding `let`. The lemmas are `define_eq`, `tuple_eq`, `call_cmov_eq`, `store_idx_eq` and `varDecl_eq`.
- `NistecFiatRef.lean` holds `<prefix>Ref` for every in-scope fiat function, and an `<prefix>_eval` theorem for each, proved by chaining those lemmas. This replaces `p256Mul_symbolic`.

- [ ] **Step 1:** Write `Tests/Shallow.lean` with `#guard`s, one per lemma form, on concrete states. Run it and expect FAIL.
- [ ] **Step 2:** Implement `Shallow.lean`, and extend `shallow-go.py --emit/--check` to every in-scope fiat function.
- [ ] **Step 3:** Prove `p256Mul_eval`. Expected: it elaborates in under 60 s. Record the time in `NOTES.md`.
- [ ] **Step 4:** Run `lake build && lake test && bash tools/check-axioms.sh`. Expected: PASS.
- [ ] **Step 5:** Commit with the message `Go: generated shallow definitions for the fiat functions`.

### Task 3: Grammar for type declarations, signatures and the package clause

**Files:**
- Modify:
  - `GoFips140Lean/Go/Surface.lean`
  - `GoFips140Lean/Go/Grammar.lean`
  - `tools/normalize-go.py`
  - `tools/go-oracle/main.go`
  - `GoFips140Lean/Phase1/NistecFiatSrc.lean` (regenerated)
- Test: `Tests/GrammarDecl.lean`

**Interfaces (produced):**
- `Surface.lean`:
  - `structure SParam where names : List String; ty : SType`
  - `structure SSig where recv : Option (String × SType); name : String; params : List SParam; results : List SType`
  - `inductive STypeDecl | defn (n : String) (t : SType) | alias (n : String) (t : SType)`, which covers `type p256UntypedFieldElement = [4]uint64`
  - `SType` gains `| strct (fields : List (String × SType))`
- The grammar gains the categories `go_sig`, `go_typedecl` and `go_package`. Any change to local DSLean code is marked `GOFIPS` and numbered after the existing ten.
- `normalize-go.py --emit` additionally writes into `NistecFiatSrc.lean`:
  - per function, `<prefix>SigSrc : String` and `<prefix>Sig : Go.Surface.SSig`;
  - per package, `nistecFiatTypesSrc` and `nistecFiatTypes : List Go.Surface.STypeDecl`, covering every `type` declaration in the eight pinned files;
  - `nistecFiatPackage : String := "fiat"`.

- [ ] **Step 1:** Write failing `#guard`s in `Tests/GrammarDecl.lean`, each giving the exact surface tree:
  - `func (e *P256Element) Add(t1, t2 *P256Element) *P256Element` has one `SParam` with names `["t1","t2"]`;
  - `func p256CmovznzU64(out1 *uint64, arg1 p256Uint1, arg2 uint64, arg3 uint64)`;
  - `type p256Uint1 uint64`;
  - `type p256UntypedFieldElement = [4]uint64`, which is an `alias`;
  - `type P256Element struct { x p256MontgomeryDomainFieldElement }`;
  - `package fiat`.
- [ ] **Step 2:** Run `lake build Tests.GrammarDecl`. Expected: FAIL.
- [ ] **Step 3:** Implement the grammar and the `Surface` types, then extend `normalize-go.py` to emit the declarations.
- [ ] **Step 4:** Extend `go-oracle asts` and `lake exe print-asts` to print every `<prefix>Sig` and the type declarations as s-expressions. Add a mutation case in which swapping two parameter names must make `oracle-check.sh mutation-asts` fail.
- [ ] **Step 5:** Run `tools/normalize-go.py --check`, `tools/oracle-check.sh asts`, `tools/oracle-check.sh mutation-asts`, and `lake build && lake test`. Expected: PASS, with the asts count up by the number of signatures.
- [ ] **Step 6:** Commit with the message `Grammar: type declarations, signatures and the package clause`.

### Task 4: Lowering whole functions

**Files:**
- Modify:
  - `GoFips140Lean/Go/Lower.lean`
  - `tools/normalize-go.py` (emit `<prefix>Fn`)
  - `GoFips140Lean/Phase1/NistecFiatSrc.lean` (regenerated)
  - `tools/refusals.tsv`
  - `tools/check-axioms.sh`
- Test: `Tests/Lower.lean`

**Interfaces:**
- Consumes: Task 1's `GoType`, `GoPlace`, `GoStmt` and `GoFunc`; Task 3's `SSig` and `STypeDecl`.
- Produces:
  - `abbrev TypeTable := List (String × GoType)`
  - `def typeTable : List Surface.STypeDecl → Except Refusal TypeTable`. Named types are resolved to their underlying `GoType`; aliases resolve the same way.
  - `def lowerFn (tt : TypeTable) (sig : Surface.SSig) (body : List Surface.SStmt) : Except Refusal GoFunc`
  - `def loweredFn … (h : (lowerFn tt sig body).isOk = true) : GoFunc`
  - Generated `<prefix>Fn : GoFunc` for every in-scope function, checked `by decide`.
- Lowering rules:
  - A named integer conversion `T(e)` becomes `conv underlying e`.
  - A pointer conversion `(*T)(e)` becomes `e` when the underlying types are equal; otherwise it is a refusal.
  - `x[i]` with `x : *[n]T` becomes `load (idx (deref x) i)`.
  - `&e.x` with `e : *S` becomes `addr (fld (deref e) "x")`.
  - `x, y = bits.F(…)` becomes `tuple`.
  - `f(args)` as a statement becomes `call "f"`, and `r.M(args)` becomes `call "S.M"` with the receiver first.
  - These are refusals, each with its reason: a user call in expression position, a `const` declaration (no in-scope body uses `p256ElementLen` or any other named constant), loops in the new forms, and any type outside `TypeTable`.

- [ ] **Step 1:** Write failing tests in `Tests/Lower.lean`:
  - `_lower_eq` theorems for one instance of each rule above, on small surface trees;
  - one refusal `#guard` for each refusal reason.
- [ ] **Step 2:** Run `lake build Tests.Lower`. Expected: FAIL.
- [ ] **Step 3:** Implement `typeTable`, `lowerFn` and the rules. Extend `normalize-go.py` to emit `<prefix>Fn` for the in-scope rows of `tools/phase1-set.tsv`: every `*_fiat64.go` row and the 20 methods. First compare those rows with `grep '^func' reference/go1.24.7/nistec/fiat/*_fiat64.go`. If the set misses a function in the files, add it to the set and to `NistecFiatSrc.lean` in this task, so that the spec's "every function in the four files" holds. Keep emitting the old `<prefix>Ast` for everything else.
- [ ] **Step 4:** Remove the refusal rows for the in-scope functions from `tools/refusals.tsv`. Run `tools/oracle-check.sh --check-scope`. Expected: PASS, with no in-scope function refused.
- [ ] **Step 5:** Run `normalize-go.py --check`, `lake build && lake test`, `bash tools/check-axioms.sh` and `oracle-check.sh asts`. Expected: PASS.
- [ ] **Step 6:** Commit with the message `Lower: whole functions over a package type table`.

### Task 5: Program tables, known answers and mutation

**Files:**
- Create:
  - `GoFips140Lean/Phase1/NistecFiatProg.lean`
  - `tools/gen-fiat-kat.sh`
  - `tools/kat/zz_fiat_kat_gen_test.go`
  - `Tests/FiatKAT.lean` (generated vectors)
- Modify: `NOTES.md`, `tools/check-axioms.sh`
- Remove: the hand-lowered scaffolding in `Tests/MeasureP256Mul.lean`. It uses `<prefix>Fn` from now on.

**Interfaces:**
- Produces `p224Prog`, `p256Prog`, `p384Prog`, `p521Prog : Program`. Each contains every in-scope fiat function of that curve and its five Element methods.
- Produces `runElement (prog) (method : String) (recv args : List (Vector UInt64 n)) : Option (Vector UInt64 n)`. It builds a harness frame holding one `strct [("x", arr …)]` per operand, calls the method with pointers into that frame, and reads back the receiver's array.

- [ ] **Step 1:** Write `tools/gen-fiat-kat.sh`.
  - Before running, verify the sha256 of the eight files in GOROOT against the pins in `NistecFiatSrc.lean`'s header, and refuse on a mismatch.
  - Compile the generator inside `crypto/internal/fips140/nistec/fiat`, and remove it afterwards, as `gen-kat.sh` does.
  - Per curve, emit 8 vectors per operation for `Add`, `Sub`, `Mul`, `Square` and `Select` (both selector values). The operands cover 0, 1, p−1, R mod p, a value with the top limb set, and three fixed pseudo-random values from seed 1.
  - Also emit aliased calls `e.Mul(e, e)` and `e.Add(e, t)`.
  - Write `Tests/FiatKAT.lean` as `#guard runElement … = some <expected>`.
- [ ] **Step 2:** Run `lake build Tests.FiatKAT`. Expected: FAIL (no `NistecFiatProg`).
- [ ] **Step 3:** Implement `NistecFiatProg.lean`. Use fuel 4: method, then fiat function, then `cmovznz`, plus one spare level.
- [ ] **Step 4:** Run `lake build Tests.FiatKAT`. Expected: PASS.
- [ ] **Step 5: Mutation.** In a scratch copy, change the limb `0xffffffff00000001` in one `p256Mul` statement to `0xffffffff00000002`, regenerate, and confirm that a `Tests/FiatKAT.lean` guard fails. Record the result in `NOTES.md`. Do not commit the scratch copy.
- [ ] **Step 6: ConstantTimeCompare.** Confirm the widened evaluator needs no rewrites. Remove `ConstantTimeCompare`'s fragment rewrites from `normalize-go.py`, so `Fragment = Src` for all six subtle functions, and regenerate `SubtleSrc.lean`. Update the `#guard` in `SubtleSrc.lean` that asserted the deviation, and update `SubtleDerived.lean`'s bridge proof. Then:
  - run `tools/gen-kat.sh`, then `lake test`, and expect the subtle known answers to pass;
  - run `oracle-check.sh asts`, and expect the originals check to compare 324 functions and skip 0.
- [ ] **Step 7: The NOTES section "Gate semantics".** It covers:
  - the value, store and frame model;
  - the call and fuel rules;
  - the type table and erased conversions;
  - the three declared stand-ins;
  - the measurement decision;
  - the KAT provenance (sha-pinned GOROOT);
  - the mutation result.
- [ ] **Step 8:** Run `lake build && lake test`, `bash tools/check-axioms.sh` (expected: declared 4), `normalize-go.py --check`, and `oracle-check.sh asts` and `--check-scope`. Expected: all PASS. Record the full build time.
- [ ] **Step 9:** Commit with the message `Fiat programs, known answers from Go, and the ConstantTimeCompare rewrites removed`.
