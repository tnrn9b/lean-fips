# nistec point calls from any state: implementation plan

> Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Per curve, stubs for the 15 nistec point functions with formula theorems and `pNNNPointStubs_sound : StubSound pNNNProg pNNNPointStubs`, so a later proof can run programs over points with each point call as one step, from any state.

**Architecture:** Extend Compose/Reloc.lean's relocation with a fresh-cell base and globals (Compose/RelocAlloc.lean), build a generic point-stub builder and soundness lemma per layout (Compose/PointStub.lean), then per curve restate the canonical runs over free globals and apply the builder (Gate/PNNNPointAny.lean), following Gate/ElemAny.lean and Gate/PNNNAny.lean.

**Tech Stack:** Lean 4.35.0 core (no Mathlib), Lake, zsh tools.

**Spec:** docs/design/specs/2026-11-04-phase1-nistec-point-any-design.md

## Global Constraints

- Proofs are kernel-only: no `bv_decide`, no `native_decide`, no new axioms, no `sorry`; `ALLOW_NATIVE` in tools/check-axioms.sh stays empty.
- Every `decide`, `decide +kernel` and `kernel_rfl` is preceded by a concrete `#guard` of the same claim; guards run first.
- Every new kernel check: peak under 4 GB and under 60 s, measured before commit.
- Every `lake`/`lean` run goes through `/tmp/wd.sh LOG zsh -c '…'` (16 GB; 20 min, or 45 min for check-axioms); one job at a time, never `-j`; build modules by name; never the whole library cold; build `Tests` modules one at a time before `lake test`. Never run a deliberately false check without `lake env lean -M 6000`.
- `set_option autoImplicit false` in every new Lean file.
- Never put `Element.Invert`, a table `FromP3`, or any `Sqrt`/`SqrtCandidate` under `decide +kernel`.
- New definitions live in `Go.Compose` (Compose files) or `Go.Gate.PNNNPointAny` (Gate files); existing statements do not change.
- Tracked files and commit messages follow the wording rules for files shared with co-workers; no commit trailers.
- Each new theorem is listed in tools/check-axioms.sh; each new module is imported by `GoFips140Lean.lean`.

## Review Focus

1. A point stored inside an array cell (a table entry), reached by `hptr c [idx k]`: the stub must answer and write the right sub-location — pinned by the array-cell guards in Tasks 4–6.
2. The receiver aliasing the b cell, or two points partly overlapping: the stub must decline — pinned by the decline guards in Tasks 3–6.
3. `_pNNNB` unbound or bound to a cell whose limbs are not b: the stub must decline — pinned by decline guards in Tasks 4–6.
4. Fuel below what the canonical run uses: the stub must decline rather than answer with a result the real run (out of fuel) does not give — pinned by a low-fuel guard in Task 4.
5. A heap that already holds cells after the points when the call is made: fresh cells must land after them — pinned by the "cells after" guards in Tasks 2 and 4–6.

---

### Task 1: Canonical run over free globals, and the forms the point code uses (spike gate)

**Files:**
- Create: `GoFips140Lean/Gate/P256PointAny.lean` (first section only)
- Modify: `GoFips140Lean.lean`, `tools/check-axioms.sh`

**Interfaces:**
- Consumes: `Go.Gate.P256Points` (`add_run`, `addL`, `ptP`, `p256ElemStubs_sound`), Gate/PointRun.lean (`runProgS`, `obs`), Gate/ElemAny.lean (`canon`).
- Produces, in `Go.Gate.P256PointAny`:
  - `def pointForms : List GoStmt → Bool` scratch-level scan used only by a guard (may be replaced by Task 2's `fragPt`): reports each statement and expression form occurring in a lowered body.
  - `theorem add_canon` : for free `q P1 P2 : MPoint 4`, any store `s` and any globals `g` binding `"_p256B"` to the b cell, running `P256Point.Add` with the field stubs from the canonical state (cells `[ptP q, ptP P1, ptP P2, b cell]`, globals `g`) returns the receiver pointer and the cells `[ptP (addL P1 P2), ptP P1, ptP P2, b cell] ++ fresh` for some fresh cells. The implementer fixes the exact form, following `add_run` and Gate/ElemAny.lean's `canon`/`canonIs`, and records it.

- [ ] **Step 1:** `#guard` that lists the forms used by the lowered bodies of all 15 functions (and the non-stubbed functions they call); record the list in the report.
- [ ] **Step 2:** `#guard` a concrete instance of `add_canon` with extra unrelated globals.
- [ ] **Step 3:** Prove `add_canon` with a `kernel_rfl` wrap over free limbs and free globals; record time and peak.
  **Gate:** if `add_canon` cannot be stated with free globals, or peaks at or above 4 GB, stop: write the measurements and the obstacle to the report and report BLOCKED (the spec's fallback, globals carried by the relocation, is then the controller's call).
- [ ] **Step 4:** List names; build alone; commit: `git commit -m "P-256 Add from a canonical state with free globals"`

### Task 2: Relocation with allocation and globals

**Files:**
- Create: `GoFips140Lean/Compose/RelocAlloc.lean`
- Modify: `GoFips140Lean.lean`, `tools/check-axioms.sh`, `Tests/Compose.lean` (guards)

**Interfaces:**
- Consumes: Compose/Reloc.lean (`Reloc`, `mapV`, `Rel`, `fragE`, `fragP`, `fragS`, `evalStmts_sim`, `callWith_sim`, `invoke_top`, `FragProg`, `CallsSim`), Compose/Paths.lean (`putAll`), Task 1's form list.
- Produces, in `Go.Compose`:
  - `structure RelocA extends Reloc where n : Nat; base : Nat` — canonical cell `i ≥ n` lands at real cell `base + (i - n)`.
  - `structure RelA (ρ : RelocA) (B : List (List (String × GoValue))) (H0 : List GoValue) (G : List (String × GoValue)) (sc sr : State) : Prop` — `Rel`'s clauses, with the real heap = `putAll` of the first `n` canonical cells over `H0`, followed by the moved cells from `n` on; `ρ.base = H0.length`; and every global `sc` binds is bound in `sr` to its moved value.
  - `def fragPt (names : List String) : GoStmt → Bool` (with `fragPtE`, `fragPtP` as needed): `fragS`/`fragE`/`fragP` plus the forms Task 1 found (`newObj`, address-of a field through a pointer, calls returning a pointer, package-variable reads, returning the receiver).
  - `theorem evalStmts_simA`, `theorem callWith_simA`, `theorem invoke_topA`: the forward simulation, stated like their Reloc.lean counterparts, for `fragPt` programs.

- [ ] **Step 1:** In Tests/Compose.lean, `#guard`s: a three-statement `fragPt` body with one `new` and one global read, run from a canonical state and from a real state with frames below, cells before the roots and cells after them, related by a concrete `RelocA`: results related and fresh cells at `base`.
- [ ] **Step 2:** Build; expect failure on missing names.
- [ ] **Step 3:** Implement `RelocA`, `RelA`, `fragPt`, and prove the simulation lemmas, reusing Reloc.lean's lemmas for the field forms.
- [ ] **Step 4:** Build alone; record times; list names; commit: `git commit -m "Compose: relocation of runs that allocate and read package variables"`

### Task 3: The generic point stub and its soundness

**Files:**
- Create: `GoFips140Lean/Compose/PointStub.lean`
- Modify: `GoFips140Lean.lean`, `tools/check-axioms.sh`

**Interfaces:**
- Consumes: Task 2; Compose/Calls.lean (`Stub`, `StubSound`, `stubbed`, `stubbed_eq`); Gate/ElemAny.lean's stub pattern (`stub3`, `rootsOk`, `sound_of_canon`).
- Produces, in `Go.Compose`:
  - `inductive Layout | inline | ptrs`
  - `structure PointShape` describing a point function's argument pattern (which arguments are points or affine points, which may alias the receiver, which are conditions), and `def pointStub (L : Layout) (sh : PointShape) (F : …) (bName : String) (fuel : Nat) : Stub` — answers exactly under the spec's "When a stub answers" conditions, else `none`.
  - `theorem pointStub_sound` : if for every canonical input the canonical run (from `canon`, free globals binding `bName`) gives the stub's canonical answer, then `pointStub …` is sound for that function: every answer equals `invoke prog (callWith prog n) f args st`.

- [ ] **Step 1:** `#guard`s on a toy program (a two-field "point" with one fiat-like call) for both layouts: the stub answers on distinct and receiver-aliased arguments, and declines on a partial overlap, on the receiver equal to the b cell, on an unbound b global, and on fuel below the threshold.
- [ ] **Step 2:** Build; expect failure.
- [ ] **Step 3:** Implement and prove from Task 2's `invoke_topA`.
- [ ] **Step 4:** Build alone; list names; commit: `git commit -m "Compose: point stubs answered from a canonical run, sound from any state"`

### Task 4: P-256 point stubs

**Files:**
- Modify: `GoFips140Lean/Gate/P256PointAny.lean`, `tools/check-axioms.sh`

**Interfaces:**
- Consumes: Tasks 1–3; Gate/P256Points.lean (`add_run`, `add_alias_run`, `add_alias_left_run`, `double_run`, `double_alias_run`, `select_run`, `select_alias_run`, `negate_run`, `projective_run`, `addAffine_run`, `addAffine_alias_run`, and their limb functions); `p256ElemStubs_sound`.
- Produces, in `Go.Gate.P256PointAny`: canonical runs over free globals for every pattern above (named `<fn>_<pattern>_canon`), `p256PointStubs : List (String × Stub)` covering `P256Point.Add`, `.Double`, `.Select`, `.AddAffine`, `.Negate`, `p256AffinePoint.Projective`, and `theorem p256PointStubs_sound : StubSound Go.Phase1.Nistec.p256Prog p256PointStubs`.

- [ ] **Step 1:** `#guard`s that `stubbed p256Prog (p256ElemStubs ++ p256PointStubs)` and `callWith p256Prog` agree on concrete states for each function and pattern: frames below the call, cells before and after the points, a point inside an array cell (`hptr c [idx 1]`), extra globals. Decline guards: receiver equal to the b cell, partial overlap, `Select` condition 2, `_p256B` unbound, fuel 1.
- [ ] **Step 2:** Prove the canonical runs (kernel wraps, as Task 1), then `p256PointStubs_sound` from `pointStub_sound`.
- [ ] **Step 3:** Build alone; record per-check times; list names; commit: `git commit -m "P-256 point stubs, sound from any state"`

### Task 5: P-224 point stubs (pointer layout)

**Files:**
- Create: `GoFips140Lean/Gate/P224PointAny.lean`
- Modify: `GoFips140Lean.lean`, `tools/check-axioms.sh`

**Interfaces:**
- Consumes: Tasks 1–3; Gate/P224Points.lean's `*_run` theorems for `Add`, `Double`, `Select` and their alias patterns; `p224ElemStubs_sound`; Gate/PtrPoints.lean (`pcell`, `coords`, `lay`).
- Produces: `p224PointStubs`, `p224PointStubs_sound : StubSound Go.Phase1.Nistec.p224Prog p224PointStubs`, canonical runs `<fn>_<pattern>_canon`.

- [ ] **Step 1:** Guards as Task 4 Step 1 for the three functions, plus coordinate cells scattered through the heap (not adjacent, not in order), and a decline guard where two coordinate pointers of one point are equal.
- [ ] **Step 2:** Prove canonical runs and `p224PointStubs_sound` with `Layout.ptrs`.
- [ ] **Step 3:** Build alone; list names; commit: `git commit -m "P-224 point stubs, sound from any state"`

### Task 6: P-384 and P-521 point stubs

**Files:**
- Create: `GoFips140Lean/Gate/P384PointAny.lean`, `GoFips140Lean/Gate/P521PointAny.lean`
- Modify: `GoFips140Lean.lean`, `tools/check-axioms.sh`

**Interfaces:**
- Consumes: Task 5's pattern; Gate/P384Points.lean and Gate/P521Points.lean `*_run` theorems; `p384ElemStubs_sound`, `p521ElemStubs_sound`.
- Produces: `p384PointStubs`, `p384PointStubs_sound`, `p521PointStubs`, `p521PointStubs_sound`, and their canonical runs.

- [ ] **Step 1:** Guards as Task 5 Step 1 for each curve.
- [ ] **Step 2:** Prove; build each module alone (P-384's existing modules peak near 6 GB on first build; that is pre-existing); list names; commit: `git commit -m "P-384 and P-521 point stubs, sound from any state"`

### Task 7: Planted bugs, documentation, full gate

**Files:**
- Modify: `tools/formula-mutations.sh`, `NOTES.md`, `README.md`, `docs/design/specs/2026-11-04-phase1-nistec-point-any-design.md`

- [ ] **Step 1:** Three planted bugs in tools/formula-mutations.sh, each run with `lake env lean -M 6000` on a scratch copy cut before any false check, each failing at its `#guard`: the fresh-cell base off by one (in a scratch copy of Compose/RelocAlloc.lean or of a guard's `RelocA`), P-256's `Add` stub answering with `doubleL`, and P-384's stub with the disjointness check removed. All existing bugs still caught.
- [ ] **Step 2:** NOTES: a section "nistec point calls from any state" (what the stubs answer, the relocation with allocation, measurements); update Status and "What this does not cover" (the point theorems are no longer only on the harness layout; scalar multiplication still unproved). README status. Spec: status line and amendments for anything that departed from it.
- [ ] **Step 3:** Full gate, module by module from the warm cache: `SERIAL_BUILD=1 tools/check-axioms.sh` passes (45-minute watchdog limit); every generator `--check` CI runs passes; `Tests` modules built one at a time, then `lake test` passes; the mutation script exits 0 under the 6 GB watchdog copy.
- [ ] **Step 4:** Commit: `git commit -m "Point calls from any state: planted bugs, NOTES and spec status"`
