# DSLean-Derived Go Embedding Implementation Plan

> Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Replace the hand-written transliteration of `crypto/internal/fips140` functions with Lean definitions derived from the verbatim Go source, so the loop→fold step becomes a proved theorem and out-of-fragment Go is rejected rather than mistranslated.

**Architecture:** DSLean maps Go concrete syntax to a Go AST (`Go/Syntax.lean`) via a declared rule table (`Go/Grammar.lean`). An ordinary Lean operational semantics (`Go/Semantics.lean`) gives that AST meaning over a slice store (`Go/Value.lean`). Each `Fips140/` definition becomes the semantics applied to a parsed function; a bridge theorem shows it equals the current hand-written definition, so existing specs and the KAT carry over unchanged.

**Tech Stack:** Lean 4.35.0, Lake, DSLean (vendored from TWISTED-lean, CC BY 4.0), Qq. Go 1.24.7 for KAT regeneration only.

**Spec:** `docs/design/specs/2026-10-28-dslean-derived-go-embedding-design.md`

## Global Constraints

- Lean toolchain is `leanprover/lean4:v4.35.0`. If `lean-toolchain` is bumped, any pinned dependency rev must be bumped in the same commit.
- `tools/check-axioms.sh` must pass with `ALLOW_NATIVE` **empty** after every task. No `bv_decide` in `GoFips140Lean/`. *(Superseded by Decision 2: native tactics are allowed for theorems listed in `ALLOW_NATIVE`; see Amendment 4 of the design.)*
- No `sorry` in `GoFips140Lean/`.
- Mathlib must not be imported by `GoFips140Lean/` or `DSLean/` after Task 3. A Mathlib-free build is a requirement, not a preference.
- DSLean is CC BY 4.0 (Rowney, Ahuja, Avigad, Welleck, FMCAD 2026; doi:10.5281/zenodo.22145618). `DSLean/LICENSE.md` and the attribution header must be carried verbatim. Local modifications are marked `-- GOFIPS`, mirroring TWISTED's `-- TWISTED` convention.
- Go source text embedded in Lean must be byte-identical to the stdlib file; the sha256 recorded by `tools/gen-kat.sh` is the check.
- These theorems concern functional correctness only. No task may claim anything about timing or constant-time behaviour.

## Review Focus

Input classes the spec implies but which no happy-path test would exercise. Each has a test assigned to the task that owns the code.

1. **Operator precedence.** `^(v-1)&x | (v-1)&y` must associate as Go does. A grammar that parses it as Lean would associate gives a silently wrong model. — Task 7.
2. **Shift count ≥ operand width.** Go defines a shift at or beyond the operand width as yielding zero for unsigned operands; Lean's `>>>` does not agree. Must be modelled or rejected, never silently wrong. — Task 5.
3. **Untyped constants.** `1` takes its type from context in Go. The fragment requires leaf-determined types, so an expression whose type is not determined must fail, not default. — Task 5.
4. **Empty and single-element slices.** A loop bounded by `len(x)` with `x` empty must run zero iterations; `ConstantTimeCompare` of two empty slices returns 1. — Task 6.
5. **Exact aliasing.** `XORBytes` permits `dst` exactly overlapping `x` but panics on inexact overlap; `ConstantTimeCopy` with `x` and `y` aliased must be distinguishable from the non-aliased case. — Task 11.

---

### Task 1: Vendor DSLean and build it on 4.35

**Files:**
- Create: `DSLean/` (copied from `~/TWISTED-lean/lean/DSLean/`), `DSLean.lean`
- Modify: `lakefile.toml`
- Test: `Tests/DSLeanSmoke.lean`

**Interfaces:**
- Produces: a `DSLean` lean_lib; the `external` / `fromExternal` / `toExternal` commands available to later tasks.

- [ ] **Step 1: Copy DSLean and add the lake targets**

Copy `~/TWISTED-lean/lean/DSLean/` and `~/TWISTED-lean/lean/DSLean.lean` verbatim, including `DSLean/LICENSE.md` and the attribution header. Add `[[lean_lib]] name = "DSLean"` and a `Qq` require to `lakefile.toml`. Leave the Mathlib require in place for now; Task 3 removes it.

- [ ] **Step 2: Write the smoke test**

`Tests/DSLeanSmoke.lean` declares a two-rule external category and exercises both directions, modelled on `DSLean/Examples.lean`:

```lean
external smoke where
  "yes" <==> True
  "no"  <==> False

#check fromExternal smoke "yes"
#check toExternal smoke «False»
```

- [ ] **Step 3: Build and run**

Run: `lake build DSLean && lake env lean Tests/DSLeanSmoke.lean`
Expected: builds and both `#check`s elaborate. Any 4.33→4.35 breakage surfaces here; fix inline, marking each change `-- GOFIPS`.

- [ ] **Step 4: Record what the port needed**

Append a short section to `NOTES.md` listing each `-- GOFIPS` change and why. If there were none, say so — that is a useful fact for the next toolchain bump.

- [ ] **Step 5: Commit**

```bash
git add DSLean DSLean.lean lakefile.toml Tests/DSLeanSmoke.lean NOTES.md
git commit -m "Vendor DSLean from TWISTED-lean and port to Lean 4.35"
```

---

### Task 2: Feasibility gate — elaborate into a user-defined inductive

**STOP CONDITION.** Everything downstream depends on this. If it cannot be made to work, stop and report; do not fall back to another approach unilaterally.

**Files:**
- Modify: `DSLean/ExternalToLean/Main.lean:139-143`
- Test: `Tests/InductiveTarget.lean`

**Interfaces:**
- Produces: confidence that `fromExternal cat "..."` yields a term of a user-defined inductive type, which Tasks 7–9 rely on.

- [ ] **Step 1: Write the failing test**

`Tests/InductiveTarget.lean` defines a toy inductive and a grammar targeting it, then checks the parsed value is the expected constructor application — not a `Prop` or a numeral:

```lean
inductive Toy where
  | leaf (n : Nat)
  | node (l r : Toy)
  deriving DecidableEq, Repr

external toy where
  "leaf" n <==> Toy.leaf n
  "(" a "+" b ")" <==> Toy.node a b

#guard (fromExternal toy "(leaf 1 + leaf 2)") = Toy.node (Toy.leaf 1) (Toy.leaf 2)
```

- [ ] **Step 2: Run it**

Run: `lake env lean Tests/InductiveTarget.lean`
Expected: FAIL. The likely cause is that the `fromExternal` elaborator at `Main.lean:139` calls `fromExternal' cat input` without an expected type — see its `-- TODO: how do I make these terms instead?` — so the target type never reaches unification.

- [ ] **Step 3: Pass the expected type through the elaborator**

In the `elab "fromExternal"` definition, obtain the ambient expected type and pass it as `fromExternal'`'s third argument. Mark the change `-- GOFIPS`. Do not change `fromExternal'` itself; it already accepts `expectedType?`.

- [ ] **Step 4: Run it again**

Run: `lake env lean Tests/InductiveTarget.lean`
Expected: PASS.

If it still fails after a reasonable attempt, **stop here** and report what the elaborator does with the expected type. Record the finding in `NOTES.md`. The spec's fallback requires a decision, not an implementation.

- [ ] **Step 5: Commit**

```bash
git add DSLean Tests/InductiveTarget.lean
git commit -m "Pass the expected type through fromExternal so it targets user inductives"
```

---

### Task 3: Trim Mathlib out of DSLean

**Files:**
- Modify: `DSLean/ExternalToLean/Elaboration.lean` (lines 3 and 151), `lakefile.toml`

**Interfaces:**
- Consumes: the vendored DSLean from Task 1.
- Produces: a Mathlib-free build for every target.

- [ ] **Step 1: Remove the real-literal pattern**

`Elaboration.lean:151` is the only Mathlib use: it builds a pattern from `q(1.0 : Real)` for real-number literals. Remove that pattern and the `import Mathlib.Data.Real.Basic` on line 3. The Go fragment has no floating-point or real literals. Mark `-- GOFIPS`.

- [ ] **Step 2: Drop the Mathlib require**

Remove the `[[require]] name = "mathlib"` block from `lakefile.toml` and run `lake update`.

- [ ] **Step 3: Verify nothing imports Mathlib**

Run: `grep -rn "import Mathlib" DSLean/ GoFips140Lean/ Tests/`
Expected: no output.

- [ ] **Step 4: Verify the build**

Run: `lake build 2>&1 | tail -3`
Expected: success with a single-digit job count. Re-run `Tests/DSLeanSmoke.lean` and `Tests/InductiveTarget.lean`; both still pass.

- [ ] **Step 5: Commit**

```bash
git add DSLean lakefile.toml lake-manifest.json
git commit -m "Drop the Mathlib dependency: remove DSLean's real-literal pattern"
```

---

### Task 4: Go AST and values

**Files:**
- Create: `GoFips140Lean/Go/Syntax.lean`, `GoFips140Lean/Go/Value.lean`
- Test: `Tests/Syntax.lean`

**Interfaces:**
- Produces, all in namespace `Go`, all deriving `DecidableEq` and `Repr`:
  - `GoType` : `byte | uint8 | uint32 | uint64 | int32 | int64 | int | slice (t : GoType)`
  - `GoBinOp` : `xor | and | or | andNot | add | sub | mul | shl | shr | eq | ne | lt | le | gt | ge`
  - `GoExpr` : `lit (n : Nat) | var (x : String) | bnot (e : GoExpr) | neg (e : GoExpr) | bin (op : GoBinOp) (l r : GoExpr) | conv (t : GoType) (e : GoExpr) | index (s i : GoExpr) | len (s : GoExpr) | min2 (a b : GoExpr)`
  - `GoStmt` : `varDecl (x : String) (t : GoType) | define (x : String) (e : GoExpr) | assign (x : String) (e : GoExpr) | assignIdx (s i e : GoExpr) | compound (op : GoBinOp) (x : String) (e : GoExpr) | ifReturn (c e : GoExpr) | ifPanic (c : GoExpr) (msg : String) | forCount (i : String) (bound : GoExpr) (body : List GoStmt) | ret (e : GoExpr) | retVoid`
  - `SliceRef` : structure with `base off len : Nat`
  - `GoValue` : `u8 (UInt8) | u32 (UInt32) | u64 (UInt64) | i32 (Int32) | i64 (Int64) | sl (SliceRef) | bool (Bool)`
  - `Store` : structure with `arrays : Nat → Array UInt8`
  - `State` : structure with `env : List (String × GoValue)` and `store : Store`
  - `GoPanic` : `msg (s : String) | typeError`

- [ ] **Step 1: Write the failing test**

`Tests/Syntax.lean` constructs the AST for `int((uint32(x^y) - 1) >> 31)` and asserts `DecidableEq` and `Repr` work on it.

- [ ] **Step 2: Run it**

Run: `lake env lean Tests/Syntax.lean`
Expected: FAIL, unknown identifier `Go.GoExpr`.

- [ ] **Step 3: Define the inductives**

Write `Syntax.lean` and `Value.lean` with the types above. No functions yet.

- [ ] **Step 4: Run it**

Run: `lake env lean Tests/Syntax.lean`
Expected: PASS.

- [ ] **Step 5: Commit**

```bash
git add GoFips140Lean/Go/Syntax.lean GoFips140Lean/Go/Value.lean Tests/Syntax.lean
git commit -m "Add the Go AST and value/store types"
```

---

### Task 5: Expression semantics

**Files:**
- Create: `GoFips140Lean/Go/Semantics.lean`
- Test: `Tests/SemanticsExpr.lean`

**Interfaces:**
- Consumes: Task 4's types; `Go.Prelude`'s conversions (`u8_to_u32`, `i32_to_u32`, `u32_to_u64`, `u32_to_int`, `u64_to_int`, `int_to_i32`, `i32_to_int`, `int_to_byte`).
- Produces: `Go.evalExpr : State → GoExpr → Option GoValue`

Partial by design: `none` means outside the fragment or ill-typed. Types come from leaves and declarations; there is no inference and no defaulting.

- [ ] **Step 1: Write the failing tests**

`Tests/SemanticsExpr.lean` covers a happy case and the two Review Focus items this task owns:

```lean
-- the ConstantTimeByteEq body with x = y = 7 evaluates to 1
#guard evalExpr stEq byteEqBody = some (GoValue.i64 1)

-- Review Focus 2: a shift at or beyond the operand width is not silently wrong
#guard evalExpr st0 (.bin .shr (.conv .uint64 (.lit 1)) (.lit 64)) = some (GoValue.u64 0)

-- Review Focus 3: an untyped constant with no determining context fails
#guard evalExpr st0 (.bin .add (.lit 1) (.lit 1)) = none
```

- [ ] **Step 2: Run them**

Run: `lake env lean Tests/SemanticsExpr.lean`
Expected: FAIL, `evalExpr` not defined.

- [ ] **Step 3: Implement `evalExpr`**

Dispatch on the constructor. A binary op requires both operands to carry the same `GoValue` constructor, else `none`. Conversions use the matching `Prelude` function and are `none` for any pair the prelude does not define. Shifts follow the Go spec: the count is unsigned, and a count at or beyond the operand's width yields zero for unsigned operands — do not reuse Lean's `>>>` for that case.

- [ ] **Step 4: Run them**

Run: `lake env lean Tests/SemanticsExpr.lean`
Expected: PASS.

- [ ] **Step 5: Commit**

```bash
git add GoFips140Lean/Go/Semantics.lean Tests/SemanticsExpr.lean
git commit -m "Add expression semantics for the Go fragment"
```

---

### Task 6: Statement semantics and the counted loop

**Files:**
- Modify: `GoFips140Lean/Go/Semantics.lean`
- Test: `Tests/SemanticsStmt.lean`

**Interfaces:**
- Consumes: `Go.evalExpr`.
- Produces:
  - `Go.evalStmts : State → List GoStmt → Except GoPanic (State × Option GoValue)`
  - `Go.runFn : List GoStmt → List String → List GoValue → Store → Except GoPanic (Option GoValue × Store)` — binds the named parameters to the argument list and runs the body. This is what Task 9 applies to parsed functions.

- [ ] **Step 1: Write the failing tests**

`Tests/SemanticsStmt.lean` covers sequencing, panic, and Review Focus 4:

```lean
-- Review Focus 4: a loop bounded by len of an empty slice runs zero iterations
#guard runFn compareBody ["x", "y"] [emptySlice, emptySlice] store0
  = .ok (some (GoValue.i64 1), store0)

-- ifPanic with a true condition yields an error, not a return value
#guard (runFn copyBody ["v","x","y"] [one, shortSlice, longSlice] store0).isError
```

- [ ] **Step 2: Run them**

Run: `lake env lean Tests/SemanticsStmt.lean`
Expected: FAIL.

- [ ] **Step 3: Implement `evalStmts` and `runFn`**

`forCount i bound body` evaluates `bound` once before the loop, matching Go's `i < len(x)` when `x` is not reassigned in the body. The fragment forbids reassigning the bound slice, which is what makes this sound; state that in the docstring. Recurse on `Nat` fuel equal to the bound so the function is structurally terminating.

- [ ] **Step 4: Run them**

Run: `lake env lean Tests/SemanticsStmt.lean`
Expected: PASS.

- [ ] **Step 5: Commit**

```bash
git add GoFips140Lean/Go/Semantics.lean Tests/SemanticsStmt.lean
git commit -m "Add statement semantics, counted loops and runFn"
```

---

### Task 7: Grammar for expressions

**Files:**
- Create: `GoFips140Lean/Go/Grammar.lean`
- Test: `Tests/GrammarExpr.lean`

**Interfaces:**
- Consumes: Task 4's AST; Task 2's expected-type propagation.
- Produces: the `go` external category, parsing Go expression text into `GoExpr`.

- [ ] **Step 1: Write the failing tests**

`Tests/GrammarExpr.lean` parses the real `ConstantTimeByteEq` body and asserts the exact AST. It also owns Review Focus 1:

```lean
-- Review Focus 1: ^(v-1)&x | (v-1)&y groups as ((^(v-1))&x) | ((v-1)&y)
#guard (fromExternal go "^(v-1)&x | (v-1)&y" : GoExpr)
  = .bin .or (.bin .and (.bnot (.bin .sub (.var "v") (.lit 1))) (.var "x"))
             (.bin .and (.bin .sub (.var "v") (.lit 1)) (.var "y"))
```

- [ ] **Step 2: Run them**

Run: `lake env lean Tests/GrammarExpr.lean`
Expected: FAIL.

- [ ] **Step 3: Declare the expression rules**

Write the `external go where` table for the expression fragment in the spec. Go's binary precedence has five levels — highest `* / % << >> & &^`, then `+ - | ^`, then comparisons, then `&&`, then `||`. Encode it with nested syntax categories rather than relying on declaration order.

- [ ] **Step 4: Run them**

Run: `lake env lean Tests/GrammarExpr.lean`
Expected: PASS.

- [ ] **Step 5: Commit**

```bash
git add GoFips140Lean/Go/Grammar.lean Tests/GrammarExpr.lean
git commit -m "Add the Go expression grammar"
```

---

### Task 8: Grammar for statements, and the rejection corpus

**Files:**
- Modify: `GoFips140Lean/Go/Grammar.lean`
- Test: `Tests/GrammarStmt.lean`, `Tests/Rejection.lean`

**Interfaces:**
- Produces: parsing of the statement fragment into `List GoStmt`.

- [ ] **Step 1: Write the failing tests**

`Tests/GrammarStmt.lean` parses the full body of `ConstantTimeCompare` and asserts the AST. `Tests/Rejection.lean` enforces spec success criterion 2 — each snippet must fail to elaborate:

```lean
-- every one of these must be REJECTED, not mistranslated
#guard_msgs(error) in #check (fromExternal go "go f()" : List GoStmt)
#guard_msgs(error) in #check (fromExternal go "defer f()" : List GoStmt)
#guard_msgs(error) in #check (fromExternal go "for i := range x { }" : List GoStmt)
#guard_msgs(error) in #check (fromExternal go "ch <- v" : List GoStmt)
#guard_msgs(error) in #check (fromExternal go "a, b := f()" : List GoStmt)
```

- [ ] **Step 2: Run them**

Run: `lake env lean Tests/GrammarStmt.lean && lake env lean Tests/Rejection.lean`
Expected: FAIL.

- [ ] **Step 3: Declare the statement rules**

Add the statement fragment from the spec. Do not add a catch-all rule; its absence is what makes the rejection corpus pass.

- [ ] **Step 4: Run them**

Run both files. Expected: PASS.

- [ ] **Step 5: Commit**

```bash
git add GoFips140Lean/Go/Grammar.lean Tests/GrammarStmt.lean Tests/Rejection.lean
git commit -m "Add the Go statement grammar and the out-of-fragment rejection corpus"
```

---

### Task 9: Derive the subtle definitions and bridge to the current ones

**Files:**
- Create: `GoFips140Lean/Fips140/SubtleDerived.lean`
- Modify: `GoFips140Lean.lean`

**Interfaces:**
- Consumes: `Go.runFn`, the `go` category.
- Produces: for each of the seven functions, `<name>Src : String` (verbatim Go), `<name>Ast : List GoStmt`, a derived Lean function, and `<name>_derived_eq` bridging it to the existing hand-written definition in `Subtle.lean`.

- [ ] **Step 1: Write the failing bridge theorem for one function**

```lean
theorem constantTimeByteEq_derived_eq (x y : UInt8) :
    byteEqDerived x y = constantTimeByteEq x y := by decide
```

Start with `ConstantTimeByteEq` alone. `decide` is viable because the domain is 2^16; other functions use `rfl` or `simp [runFn, evalStmts, evalExpr]` as their domains require.

- [ ] **Step 2: Run it**

Run: `lake build`
Expected: FAIL.

- [ ] **Step 3: Add the source strings and derived definitions**

Each `Src` string must be byte-identical to the corresponding function body in `constant_time.go`. Add all seven functions and their bridge theorems.

- [ ] **Step 4: Add the round-trip test** *(NOT DONE; REPLACED by controller ruling. `toExternal` cannot invert the statement rules, so `Tests/RoundTrip.lean` does not exist. The replacement is an exact-AST assertion per function in `Tests/Derived.lean`, the rejection corpus, and the differential KAT. See NOTES.md, "`toExternal` cannot round-trip, and the controller's ruling replaced Step 4", and Amendment 3 in the design spec.)*

`Tests/RoundTrip.lean` checks spec success criterion via the other direction: for each function whose rules are bijective, `toExternal go <parsed AST>` returns the original source string.

```lean
#guard toExternal go byteEqAst = byteEqSrc
```

Rules declared with `==>` rather than `<==>` are not invertible; list any function excluded for that reason in the file header, with the rule that forced it.

- [ ] **Step 5: Verify**

Run: `lake build && lake env lean Tests/RoundTrip.lean && ./tools/check-axioms.sh`
Expected: build passes; round-trip passes; gate passes with an empty allowlist.

- [ ] **Step 6: Commit**

```bash
git add GoFips140Lean/Fips140/SubtleDerived.lean GoFips140Lean.lean Tests/RoundTrip.lean
git commit -m "Derive the subtle definitions from Go source and bridge to the hand-written ones"
```

---

### Task 10: Prove loop→fold, and make the derived definitions authoritative

**Files:**
- Modify: `GoFips140Lean/Go/Semantics.lean`, `GoFips140Lean/Fips140/Subtle.lean`

**Interfaces:**
- Produces: `Go.forCount_eq_foldl` — running `forCount i bound body` equals folding the body's state transformer over `List.range bound`.

- [ ] **Step 1: Write the failing theorem**

State `forCount_eq_foldl`. This is the theorem spec success criterion 3 names.

- [ ] **Step 2: Run it**

Run: `lake build`
Expected: FAIL.

- [ ] **Step 3: Prove it, then re-point the definitions**

Prove by induction on the fuel. Then make the bodies in `Subtle.lean` the derived ones, keeping every existing spec statement textually unchanged — they must still typecheck and still prove.

- [ ] **Step 4: Verify everything still holds**

Run: `lake build && ./tools/check-axioms.sh`
Expected: all existing specs pass, KAT passes, gate passes empty.

- [ ] **Step 5: Re-run the KAT mutation test**

Corrupt one expected value in `SubtleKAT.lean`, confirm the build fails, restore. The KAT must still be live against the derived definitions rather than accidentally vacuous.

- [ ] **Step 6: Commit**

```bash
git add GoFips140Lean
git commit -m "Prove loop-to-fold and make the derived definitions authoritative"
```

---

### Task 11: The remaining specs

**Files:**
- Modify: `GoFips140Lean/Fips140/Subtle.lean`, `GoFips140Lean/Go/Idioms.lean`
- Test: `Tests/Aliasing.lean`

**Interfaces:**
- Consumes: the store model; `Go.Idioms.sub_one_shiftRight_63`.
- Produces: `Go.Idioms.sub_one_shiftRight_31`; specs for `LessOrEq`, `Compare`, `Copy`, `XORBytes`.

- [ ] **Step 1: Write the failing specs**

```lean
theorem constantTimeLessOrEq_spec (x y : int)
    (hx : 0 ≤ x.toInt ∧ x.toInt ≤ 2147483647)
    (hy : 0 ≤ y.toInt ∧ y.toInt ≤ 2147483647) :
    constantTimeLessOrEq x y = (if x.toInt ≤ y.toInt then 1 else 0)

theorem constantTimeCompare_spec (x y : slice byte) :
    constantTimeCompare x y = (if x = y then 1 else 0)

theorem constantTimeCopy_spec (v : int) (x y : slice byte) (h : x.size = y.size) :
    constantTimeCopy v x y h = if v = 1 then y else x
```

plus `xorBytes_spec`. The `LessOrEq` domain hypothesis is load-bearing: outside it the Go function disagrees with `≤`, since `le(MinInt32, 0) = 0`. Do not drop or weaken it.

`Tests/Aliasing.lean` owns Review Focus 5: `ConstantTimeCopy` with `x` and `y` aliased is distinguishable from the non-aliased case, and `XORBytes` accepts exact overlap while panicking on inexact overlap.

- [ ] **Step 2: Run them**

Run: `lake build && lake env lean Tests/Aliasing.lean`
Expected: FAIL.

- [ ] **Step 3: Prove them**

`LessOrEq` needs a width-31 analogue of the borrow idiom — add `sub_one_shiftRight_31` to `Idioms.lean` beside the existing lemma, same proof shape. `Compare` needs the induction that `List.foldl (· ||| ·) 0` over pointwise XORs is zero exactly when the lists agree, then reuses `constantTimeByteEq_spec`. `Copy` and `XORBytes` are statements about the store.

- [ ] **Step 4: Verify**

Run: `lake build && ./tools/check-axioms.sh && lake env lean Tests/Aliasing.lean`
Expected: PASS; gate empty.

- [ ] **Step 5: Commit**

```bash
git add GoFips140Lean Tests/Aliasing.lean
git commit -m "Add specs for LessOrEq, Compare, Copy and XORBytes"
```

---

### Task 12: Extend the gate and CI; update the notes

**Files:**
- Modify: `tools/check-axioms.sh`, `.github/workflows/lean_action_ci.yml`, `NOTES.md`, `.gitignore`

- [ ] **Step 1: Add the new theorems to the gate**

Every theorem from Tasks 9–11 goes in `THEOREMS`. `ALLOW_NATIVE` stays empty.

- [ ] **Step 2: Add the tests and rejection corpus to CI**

The workflow must run `lake build`, every file under `Tests/`, and `tools/check-axioms.sh`. A green CI that never runs the rejection corpus would be misleading.

- [ ] **Step 3: Test the gate's failure path**

Temporarily reintroduce `bv_decide` on a theorem that genuinely reaches the SAT solver — `constantTimeEq_self`, **not** `constantTimeSelect_one`, which `bv_decide` closes by normalization without calling the solver and which therefore stays clean either way. Confirm the gate fails. Restore.

- [ ] **Step 4: Update NOTES.md and .gitignore**

Rewrite the status table for the derived embedding, record what the DSLean port needed, and add `.idea/` to `.gitignore` — it was swept into the first commit.

- [ ] **Step 5: Commit**

```bash
git add tools .github NOTES.md .gitignore
git commit -m "Extend the axiom gate and CI to the derived embedding"
```
