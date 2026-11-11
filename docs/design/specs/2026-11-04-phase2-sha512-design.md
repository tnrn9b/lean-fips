# Phase 2: SHA-384/512, run and proved

Date: 2026-11-04
Status: plans 1 and 2 implemented (plan 1 on feat/sha512, plan 2 on
feat/sha512-proofs), each with the amendments below; the five items they left
open are decided in "Completion: the five open items" at the end, and planned
in docs/design/plans/2026-11-11-phase2-sha512-finish.md.

## Plan 1 status and amendments

Plan 1 is done: the twelve functions of the hashing path are translated
from the pinned go1.24.7 source, linked with `bits.RotateLeft64`,
`byteorder.BEPutUint64` (both translated) and the declared
`fips140.RecordApproved`, and agree with go1.24.7 on 1428 known answers
(Tests/SHA512KAT.lean: every length 0 to 300, empty and block-straddling
writes, `Sum` twice and `Write` after `Sum`, for all four variants). The
evaluator gained `ifElse`, `forCond` (per-loop fuel, 2^32 by default),
`appendTo`/`appendSpread` and `storeN`/`defineN`, each with a go1.24.7
probe (for `defineN`, the fresh-name cases only; with a name already
bound it refuses); lowering gained the forms NOTES.md lists under "The lowering forms
added for it". Planted bugs (tools/sha512-mutations.sh) are each caught.

Amendments to the design as written:

1. **The kernel re-check of the known answers is dropped. No hash is
   kernel-checked in plan 1.** The design's "some checked again by
   `decide +kernel`" (and the plan's re-check of "abc" and a two-block
   message) is not delivered: `decide +kernel` of SHA-384("abc") alone
   measured 4.91 GB peak and 14.3 s, over the 4 GB cap. Two things were
   measured: the evaluator as it is, and a measurement-only variant of the
   lowered `blockGeneric` with each rotation written as inline shifts (the
   saving a rotation built-in could give at most), which still peaks at
   4.19 GB. No rotation built-in was built.
   The cap was not raised. Every hash is checked by `#guard` (evaluation)
   only. Kernel checks of the hashing path move to plan 2, as per-round and
   per-schedule-step lemmas.
2. **No built-in for `RotateLeft64` or `BEPutUint64`.** Decision 3's
   "the evaluator's built-ins proved equal to it" is replaced: both are
   translated link functions called by name, with source theorems
   (`rotateLeft64_source`, `bePutUint64_source`, `bePutUint64_window`)
   instead of built-in-equals-source theorems.
3. **`BEPutUint64` is proved only at fixed shapes**: the slice `a[0:8]` of
   an eight-byte array and the window `a[1:10]` of a ten-byte array, for
   every word and every array contents. A symbolic length and offset are
   deferred to plan 2.
4. **The rotation formula is not yet tied to `BitVec.rotateLeft`.**
   `rotateLeft64_source` gives the source's formula written in Lean
   (`rotateLeft64Go`); relating it to `BitVec.rotateLeft` is deferred to
   plan 2, beside the σ/Σ step lemmas.
5. **`Sum`'s result is to be stated by its elements and length.** `Sum`'s
   append grows a slice, whose capacity the model leaves unknown (its `cap`
   field is a lower bound), so plan 2's theorem 4 states the returned
   slice by its elements and length, not by the slice value.
6. **Nil slices are unmodelled.** The harness calls `Sum` on an empty slice
   of a fresh heap cell, not `Sum(nil)`; theorem 4's `Sum(nil)` is to be
   read that way.
7. **A new trusted rule for package tables.** Go/Program.lean's `initVal`
   stores a package array literal (`var x = [N]T{…}`, integer `T`, exactly
   N unkeyed constants, N > 0) as the array in the variable's cell;
   lowering accepts only the element read `x[i]` of such a table, so it is
   read-only under every translation. There is no Go probe of its own; the
   evidence is a guard on the loaded `_K` and every known answer.
8. **The plan document is not amended line by line for the extra lowering
   forms** the hashing path needed beyond the plan's list (field targets
   and field slicing, `l = copy(…)`, `in` as a parameter name, untyped
   constant arguments typed from the callee's parameter, counted loops from
   a non-zero start, sliced `:=` arrays moved to the heap, constant
   expression array lengths, the DSLean `caseHead`/`elseTail` options).
   NOTES.md records each.
9. **Go's growth policy.** The design's wording is kept as amended during
   plan 1: a grown slice's capacity is unknown, and anything depending on
   it is refused, so no value depends on gc's choice.

## Plan 2 status and amendments

Plan 2 is done: GoFips140Lean/Spec/SHA512.lean is the reference, written
from FIPS 180-4 and checked against the standard's examples and the 1428
known answers; theorems 1 to 4 are proved (`blockGeneric_one`,
`blockGeneric_many`, `write_streaming`, `sha_hash` with `sha384_hash`,
`sha512_hash`, `sha512_224_hash` and `sha512_256_hash`), with plan 1's
deferred items: Go's rotation equal to FIPS 180-4's ROTR (through
`BitVec.rotateRight`) at the ten counts the block uses, `BEPutUint64` at
any offset and length, `Sum` stated by the bytes it returns, and an empty
heap slice for `nil`. The gate passes over 2300 library and 118 `Tests/`
theorems; NOTES.md, "SHA-384/512 proved against FIPS 180-4", has the
architecture and the measurements.

Amendments to the design as written:

1. **Theorem 4's loop fuel is a hypothesis on the pieces.** "Loop fuel
   given by an explicit bound in the message length" is delivered as the
   hypothesis that every `Write` piece has at most 2^39 bytes (2^32 blocks
   of 128), beside `m.length < 2^61`. The loop fuel is a parameter of the
   statement evaluator that a call does not pass on: every callee's
   condition loop gets the default 2^32, so it cannot be made a parameter
   of a theorem about the program, and a single `Write` of more than 2^32
   blocks stops with `outOfFuel`.
2. **The kernel lemmas are stated at the two call depths the hashing path
   uses.** `blockGeneric` is reached with three frames below its own inside
   `Write` (harness, `Write`, `block`) and five inside `Sum` (harness,
   `Sum`, `checkSum`, `Write`, `block`); a frame-array place (`w[i]`)
   resolves by comparing a frame number with the number of frames, which
   the kernel decides only for a literal. So the schedule and round lemmas
   are generated at depths 3 and 5, and theorems 1 and 2 take the caller's
   frames as 2 or 4. A general frame-shift theorem is the way to lift that
   if a later caller needs another depth.
3. **Theorems 1 to 3 assume `_K` heads the globals.** Their hypothesis is
   `st.globals = ("_K", 0) :: g` (with `_K`'s cell at heap index 0), not
   only `lookup "_K" = some 0`: the kernel lemmas cannot reduce a lookup in
   a free list. On the real path the globals are always `[("_K", 0)]`, so
   theorem 4 loses nothing.
4. **Decision 3 is narrowed for the declared `fips140.RecordApproved`.**
   "Named by no theorem statement" becomes "named only by allowlisted
   theorems": exactly one theorem, `lookup_recordApproved` (the program's
   entry for it is the declared `recordApprovedFn`), names it, and that
   pair is listed in tools/check-axioms.sh's new `ALLOW_DECLARED_USE`,
   which fails on an unlisted use and on a stale entry. `Sum` calls
   `RecordApproved`, so `sum_eq` and theorem 4 rest on the declared no-op;
   their docstrings say so.
5. **`block` and one block iteration are stated as the evaluator runs
   them.** `block_eq` is the exact unfolding (`blockGeneric` runs from
   `block`'s frame, one frame deeper, which is then popped), and
   `block_heap` carries a `blockGeneric` result through it. `blockIter_eq`
   is stated over one iteration of the condition loop (`condStep`), since
   running the loop body as a statement list alone leaves the eight
   working variables `a`–`h` bound in the frame.
6. **Theorem 4 covers `New`, the writes, then one trailing `Sum`.** A
   `Write` after `Sum`, or a second `Sum`, is not covered by the theorem
   (the known answers test both).
7. **The planted bugs as built.** σ₀'s ROTR 8 becomes 9; K₁₇ (0-based, the
   eighteenth constant, `0xefbe4786384f25e3`) has its last digit changed;
   the reference's pad writes its zero count as `(239 - len % 128) % 128`
   (it has no literal 112), and the bug makes it 240, one zero too many at
   every length; `Write` keeps one byte too many, planted in sha512.go as
   `d.nx += 1` after `d.nx = copy(d.x[:], p)`. The one-line form
   `d.nx = copy(d.x[:], p) + 1` drove the elaboration of the generated
   source module past 7 GB despite `-M 6000` (stopped only by the 16 GB
   watchdog); NOTES.md records it as a known issue. Since the reference's
   pad bug is not a boundary bug, a ninth bug plants the boundary on the
   Go side: in sha512.go, checkSum's `if len%128 < 112` becomes `< 113`
   (re-normalized as the rotation bug is), caught by the known answers at
   the lengths 112 and 240 (Tests/SHA512KAT.lean); SHA512Prog.lean's own
   guards hash only "abc" and are not run for it.

## Why

The next targets are AES-256-GCM, SHA-384/512 and ML-KEM-1024, in the
order SHA-512, AES, GCM, SHA-3 (ML-KEM hashes with SHA-3 and SHAKE), then
ML-KEM. ML-DSA-87 is deferred: go1.24.7, the version of record, has no
ML-DSA package in `crypto/internal/fips140`.

Each algorithm is taken in two steps: first the real Go code runs in the
evaluator and agrees with go1.24.7's known answers; then it is proved equal
to a reference written from the standard. This piece does both for
SHA-384/512. It also grows the evaluated Go fragment with the forms the
later algorithms need too.

Today all seven Phase 1 functions of `sha512` are refused or syntax-only,
and `blockGeneric` (the compression function) is not pinned at all.

## Decisions

1. **Scope: the hashing path.** `New384`, `New`, `New512_224`,
   `New512_256`, `Reset`, `Size`, `BlockSize`, `Write`, `Sum`, `checkSum`,
   `block`, `blockGeneric`. Out of scope: `MarshalBinary`, `AppendBinary`,
   `UnmarshalBinary`, `consumeUint64`.
2. **Fragment growth: a small core plus lowering.** The evaluator gains
   general `if`/`else`, a condition loop under loop fuel, `copy` and
   `append`, and multi-value assignment; `lower` turns `switch` into an `if`
   chain and named results into locals plus an explicit return.
3. **Calls outside the package.** `bits.RotateLeft64` and
   `byteorder.BEPutUint64` are translated from pinned go1.24.7 source and
   the evaluator's built-ins proved equal to it, as Gate/Bits.lean does for
   `Add64`. `fips140.RecordApproved()` is declared a no-op on the
   functional state (it sets the FIPS service indicator only), counted in
   `DECLARED_COUNT`, and named by no theorem statement.
4. **Two plans.** Plan 1: pinning, fragment growth, translation, known
   answers. Plan 2: the reference and the proofs. Plan 2 starts after plan 1
   is merged.
5. **Rules carried over.** Core Lean only; no `bv_decide`, `native_decide`,
   `sorry` or axioms; `ALLOW_NATIVE` empty; every `decide`, `decide +kernel`
   and `kernel_rfl` preceded by a `#guard` of the same claim; each kernel
   check under 4 GB and 60 s; every change to a trusted file under `Go/`
   re-pinned in tools/check-axioms.sh with a history line.

## Plan 1: running the hashing path

### Pinning

- Fetch go1.24.7's `crypto/internal/fips140/sha512/sha512block.go` and
  `crypto/internal/byteorder/byteorder.go` (and `math/bits/bits.go` if
  `RotateLeft64` is not already in the pinned copy); record each sha256 in
  `reference/go1.24.7/README.md`; add manifest entries.
- Install the go1.24.7 toolchain beside the machine's go1.24.13
  (`golang.org/dl/go1.24.7`) for known answers and the bodies oracle;
  `tools/gen-kat.sh` already refuses any other standard library.

### Evaluator core (trusted)

- `if c { … } else { … }` with any statements in either branch.
- `for c { … }`: a condition loop. Each iteration spends one unit of loop
  fuel; out of fuel, the run stops with no result (never a wrong value).
- `copy(dst, src)` and `append(s, xs…)` on the existing slice model. When
  capacity is exceeded, `append` takes a fresh backing cell. Go's growth
  policy is not modelled: a grown slice's capacity is unknown, and
  anything depending on it (`cap`, an append past the elements the growth
  put there, slicing past them) is refused, never given a value. This is
  documented in Go/Semantics.lean and probed (tools/goprobe-append). Nil
  slices are not modelled; the harness calls `Sum` with an empty heap
  slice (`make([]byte, 0)`), onto which `Sum`'s spread append works.
- Multi-value assignment and definition from a list of expressions,
  evaluated before any is assigned (Go's order). A definition naming a
  name already bound is refused, since Go's `:=` may assign it; lowering
  renames or assigns instead.
- Each primitive is checked against real Go by a probe in the style of
  `tools/goprobe-shift`.

### Grammar and lowering

- DSLean grammar: `if`/`else`, `switch` with `case` lists and `default`,
  condition loops, multi-assignment, `&T{field: v}`, named results with a
  bare `return`.
- `lower`: `switch` to an `if` chain (no `fallthrough`); named results to
  locals and an explicit return.
- The AST oracle compares every new form with `go/parser`; the rejection
  corpus gains the near-misses that stay refused (`fallthrough`, labelled
  `break`, `goto`, a `switch` with an init statement if unused).

### Known answers (from go1.24.7)

SHA-384, SHA-512, SHA-512/224 and SHA-512/256 on: the empty message;
"abc"; every length 0 to 300 bytes; messages written in several pieces;
`Sum` called twice on one digest; messages whose length is 111, 112, 127
and 128 mod 128. Some checked again by `decide +kernel` (dropped: see
amendment 1; no hash is kernel-checked in plan 1).

## Plan 2: proved against FIPS 180-4

### The reference, `Spec/SHA512.lean`

Written from FIPS 180-4 only: Σ₀, Σ₁, σ₀, σ₁, Ch, Maj on `UInt64`
(§4.1.3); the 80 constants K (§4.2.3); initial values for SHA-384,
SHA-512, SHA-512/224, SHA-512/256 (§5.3.4–5.3.6); padding (§5.1.2);
parsing (§5.2.2); hash computation (§6.4.2); as pure functions from
`List UInt8` to the digest bytes. `#guard`s check it against the
standard's worked examples ("abc" and the two-block message) and against
Go's known answers.

### Theorems

1. **One block.** `blockGeneric` on one 128-byte block from any eight state
   words gives the reference compression. Proved by step lemmas (one
   schedule step and one round, each a kernel check over free words) and
   `forCount_eq_foldl` for the two counted loops.
2. **Many blocks.** A loop lemma for condition loops turns the outer loop
   into a fold of the compression over 128-byte chunks, given loop fuel at
   least the number of chunks.
3. **`Write`.** A digest matching the reference streaming model (buffered
   bytes in `x` with `nx < 128`, state words the compression of the full
   blocks so far, `len` the byte count) still matches it on the longer
   message after `Write(p)`.
4. **The hash.** For every message m shorter than 2^61 bytes and every
   split of m into `Write` calls, `New384()`, the writes, then `Sum(nil)`
   return the reference SHA-384 of m; likewise SHA-512, SHA-512/224 and
   SHA-512/256. Stated on the evaluator from the harness's canonical state,
   with loop fuel given by an explicit bound in the message length.

The 2^61 bound is real: Go counts bytes in a `uint64` and shifts left by 3,
so the bit length wraps beyond it. NOTES records it beside the existing
`< 2^63` bounds.

### Planted bugs

Each fails a `#guard` before any false check: a rotation amount in σ₀; one
K constant; padding off by one at the 112-byte boundary; `Write` keeping
one byte too many in its buffer.

## Testing and the gate

Both plans end with the full gate: `SERIAL_BUILD=1 tools/check-axioms.sh`,
every generator `--check`, `lake test` (Tests modules built one at a time
first), the AST and bodies oracles, the tamper test, and the planted-bug
script.

## Risks

- **Trusted-base growth.** Every evaluator addition is a new
  correspondence with Go, checked empirically. Probes and known answers are
  the evidence; NOTES lists each addition with its probe.
- **Loop lemmas.** The condition loop's fold lemma is new; the loop-fuel
  bound in theorem 4 must be explicit and provable.
- **go1.24.7 toolchain.** If it cannot be installed on this machine, known
  answers are generated in a container with go1.24.7 and the vectors
  checked in; the generator's version check stays.

## Out of scope

State marshalling; constant-time behaviour; the assembly implementations;
HMAC and the other users of SHA-512; AES, GCM, SHA-3, ML-KEM (later
pieces); ML-DSA (deferred).

## Completion: the five open items

Date: 2026-11-11. Plan: docs/design/plans/2026-11-11-phase2-sha512-finish.md (the
completion plan). After plans 1 and 2, five items were reported as still open. This
section takes one decision for each, with the options weighed, and states the theorems
the completion plan delivers. Measurements made for it are in the plan's workspace
(`measurements.md`) and are carried into NOTES.md by the plan's last step.

### C1. The declared `RecordApproved` and `ALLOW_DECLARED_USE`

Plan 2's amendment 4 narrowed decision 3 ("named by no theorem statement") to "named
only by allowlisted theorems": `lookup_recordApproved` says the linked program's entry
for `fips140.RecordApproved` is the declared `recordApprovedFn`, and that pair is in
`ALLOW_DECLARED_USE`.

Options:

- *Derive `RecordApproved` from the pinned source.* Not possible without declaring
  something else. Its body (reference/go1.24.7/indicator.go) calls `getIndicator` and
  `setIndicator`, which have no Go body: `//go:linkname` binds them to the runtime,
  which keeps the indicator in the running goroutine. Translating `RecordApproved`
  would replace one declared no-op by two declared runtime stand-ins and an indicator
  cell in every state, and would change what every SHA-512 theorem says about the heap.
- *Keep the pair permanently.* Honest, but not a one-off: the pinned tree calls
  `fips140.RecordApproved()` from GCM (the next piece), SHA-3's SHAKE, HMAC-DRBG,
  ECDSA and PBKDF2, so each later piece would add its own pair and the allowlist would
  grow with the coverage.
- *Restate, with the reliance as an explicit hypothesis.* Chosen.

The decision. A new library module, GoFips140Lean/Gate/Indicator.lean, defines

```lean
def IndicatorNoop (prog : Program) : Prop :=
  ∀ (n : Nat) (S : State), callWith prog (n + 1) "fips140.RecordApproved" [] S = .ok (none, S)
```

(a call of `fips140.RecordApproved` returns nothing and leaves the modelled state as it
was, which is Go's documented behaviour: it sets only the per-goroutine service
indicator, which nothing modelled reads) and proves, once for every program,
`indicatorNoop_of_lookup`: a program whose entry for the name is the empty function
`{ params := [], body := [] }` satisfies it. `lookup_recordApproved` is restated by
value (`sha512Prog.lookup "fips140.RecordApproved" = some { params := [], body := [] }`),
`recordApproved_eq` keeps its statement and is proved from the two, and `sum_eq` gains
a general form `sum_eq_of` that takes `IndicatorNoop sha512Prog` as a hypothesis and
does not use the declared body at all (`sum_eq` becomes `sum_eq_of` applied to
`recordApproved_eq`). The new theorems of C2 come in the same two forms. No theorem
statement names `recordApprovedFn` any more; `ALLOW_DECLARED_USE` is empty (the
mechanism stays, empty, as `ALLOW_NATIVE` does) and decision 3 holds as written.
`DECLARED_COUNT` stays 2.

Plan 2 rejected a statement by value because it would hide the reliance. Here the
reliance is not hidden. The general theorems carry it as a hypothesis in Go's terms.
The gate's information listing (`GATE-DECLARED-VIA`) still names every theorem that
reaches the declared definition through its constants; it over-approximates, since
every theorem about `sha512Prog` reaches the program's entry for `RecordApproved`, the
`_of` forms included. The finer claim, that the `_of` forms' proofs never use the
declared body, is pinned by a check in `Tests/` that walks each proof's constants
through theorems (not through definitions) and fails if it reaches
`lookup_recordApproved`, `recordApproved_eq` or `indicatorNoop_of_lookup`; the same
check confirms that `sum_eq` and `sha_steps` do reach them, so it can fail. The
by-value lemma states exactly what the declared body is. Later pieces state their
theorems with `IndicatorNoop` and discharge it the same way, without an allowlist
pair.

### C2. Any sequence of `Write`, `Sum` and `Reset`

Theorem 4 covers the constructor, the writes, then one `Sum`. Go's `Sum` works on a
copy of the digest (`d0 := new(Digest); *d0 = *d`), so a `Write` after `Sum` and a
second `Sum` are allowed, and `Reset` (in scope, decision 1) returns a digest to its
initial value. `sum_eq` already says that `Sum` changes no cell of the caller's heap,
so the gap is the harness and the induction, plus `Reset` from any state.

The harness gains a step: `Step.reset`, run by `shaReset d st` (`d.Reset()`), so
`shaRun` takes any list of writes, sums and resets. The known answers gain 48
vectors with `Reset` (twelve sequences per variant, listed in the completion plan); the
1428 existing vectors are unchanged.

The reference for a sequence. In GoFips140Lean/Gate/Sha512Steps.lean (not in Spec/: it
is the contract of Go's `hash.Hash` interface, "Sum appends the current hash to b … It
does not change the underlying hash state" and "Reset resets the Hash to its initial
state", with every value taken from the FIPS 180-4 reference):

```lean
def refSteps (a : Spec.SHA512.Alg) : List UInt8 → List Go.Phase2.SHA512.Step → List (List UInt8)
  | _, [] => []
  | msg, .write m :: ss => refSteps a (msg ++ m) ss
  | msg, .sum :: ss => Spec.SHA512.hash a msg :: refSteps a msg ss
  | _, .reset :: ss => refSteps a [] ss
```

and the hypotheses, exactly what the proof needs and no more: a write of at most 2^39
bytes (the loop-fuel bound of theorem 4), and a message shorter than 2^61 bytes at each
`Sum` (Go's `len <<= 3`), the message being everything written since the constructor
or the last `Reset`:

```lean
def StepsOK : Nat → List Go.Phase2.SHA512.Step → Prop
  | _, [] => True
  | n, .write m :: ss => m.length ≤ 2 ^ 39 ∧ StepsOK (n + m.length) ss
  | n, .sum :: ss => n < 2 ^ 61 ∧ StepsOK n ss
  | _, .reset :: ss => StepsOK 0 ss
```

The theorems promised (namespaces as in the plan; `Step` is
`Go.Phase2.SHA512.Step`, not the path step `Go.Step`):

1. `reset_eq` (Gate/Sha512Reset.lean): for every `m`, state `st`, cell `cd`, algorithm
   `a`, words `H`, buffer `xs` and counts `nx len` with
   `nth? st.heap cd = some (digestValue H xs nx len a.size)`:
   `∃ heap', setNth? st.heap cd (digestValue a.iv xs 0 0 a.size) = some heap' ∧
   invoke sha512Prog (callWith sha512Prog m) "Digest.Reset" [.hptr cd []] st
   = .ok (none, { st with heap := heap' })`. From any state and any call depth; the
   buffer is left as it was, as Go leaves it.
2. `size_eq` and `blockSize_eq` (same module): `Digest.Size` returns
   `.i64 (Int64.ofNat size)` and `Digest.BlockSize` returns `.i64 128`, the state
   unchanged, from any state with a digest at `cd`.
3. `steps_ref` (Gate/Sha512Steps.lean), the induction: given `IndicatorNoop sha512Prog`,
   from any state with no frame below the call, `_K` first in the globals and its cell
   first in the heap, and a digest at cell 1 on the streaming model of `pre`:
   `StepsOK pre.length ss → runSteps (.hptr 1 []) st ss = some (refSteps a pre ss)`.
4. `sha_steps_of (hra : IndicatorNoop sha512Prog) (v : Variant) (ss) (hok : StepsOK 0 ss) :
   shaRun v ss = some (refSteps v.alg [] ss)`, and `sha_steps`, the same without `hra`
   (discharged by `recordApproved_eq`); the four variants as corollaries
   `sha384_steps`, `sha512_steps`, `sha512_224_steps`, `sha512_256_steps`.
5. The shapes the reports named, for every variant, from `sha_steps`:
   `sha_sum_twice` (writes, then `Sum` twice: the same hash twice),
   `sha_write_after_sum` (writes `ps`, `Sum`, writes `qs`, `Sum`: the hash of `ps`, then
   the hash of `ps` followed by `qs`), and `sha_reset` (writes `ps`, `Reset`, writes
   `qs`, `Sum`: the hash of `qs` alone).

`sha_hash` and its corollaries keep their statements. The proof shape was measured
before it was promised: Reset's stores over a symbolic digest (a general store into a
field's array element, and any list of such stores by induction) elaborate in about
0.1 s over the import, and `steps_ref` has the shape of the existing `steps_hash` with
one case more for `Sum` (whose invariants `sum_eq` already returns) and one for `Reset`.

### C3. Wording in tracked files

`GoFips140Lean/Go/Value.lean:7` refers to a plan. A search of every tracked file
outside docs/design for wording about plans, tasks, reviews, agents or assistants finds
61 lines in 17 files, among them two more trusted files (`Go/Semantics.lean`, two
comments; `Go/Analysis.lean`, one), NOTES.md (29 lines), README.md (one),
tools/check-axioms.sh (five comment lines) and comments and docstrings in
`Go/Grammar.lean`, `Go/Loop.lean`, `Go/StmtBuilders.lean`, `Fips140/SubtleDerived.lean`
and seven `Tests/` files. Each is reworded to say what it means without the word ("the
design", "a later change", "this check"); no code, statement, guard or compared string
changes. The three trusted files are re-pinned in `TRUSTED_SHA256` with a history line
each ("comment only"). The search is part of the completion plan's final gate.

### C4. The library build from a cold cache

NOTES.md ("Build time") asks whether CI's "Build the library" step still fits on a cold
cache; its limit is now 25 minutes (it was 15 when that was written). Pushing to
GitHub to time the runner is out of scope: it is a side effect on a shared remote, and
the user's to take. The stand-in is local:

- a scratch clone of the branch (after the wording change of C3, which rebuilds
  everything) under the plan's workspace, with `.lake/packages` copied from the main
  repository and no `.lake/build`, so the main repository's cache is never touched;
- the step's own two commands, `tools/build-heavy.sh lib` then `lake build`, with
  `SERIAL_BUILD=1` (the parallel build of the library passes the 16 GB watchdog on the
  12-core Mac, NOTES "Build time"), through the watchdog with a 60-minute limit;
- recorded: the wall time `L`, each module's time from lake's `Built … (Ns)` lines, the
  longest import chain `C` (the sum of the times along it; no parallel build can beat
  it), the slowest modules and the peak.

The runner is estimated as `R = 2 × max(C, L / 4)`: four jobs, each core taken as half
as fast as the Mac's. The factor 2 is an assumption (NOTES has the runner's cores as
"fewer and slower" with no figure) and is written down as one. If `R ≤ 20` minutes (80%
of the limit) nothing changes in CI. If `R > 20` minutes, the completion plan changes
`.github/workflows/lean_action_ci.yml` on the branch: the step's `timeout-minutes` to
the smallest multiple of 5 at least `1.5 × R`, the job's limit raised by the same
amount, with the figures in the comment above the step and in NOTES. The change takes
effect only when the user pushes. Either way the scratch clone's build then warms the
worktree, so the proofs that follow start from a built library.

### C5. Nil slices

The harness calls `Sum` with an empty slice over a fresh empty cell where Go code calls
`Sum(nil)`. Options:

- *Model nil slices.* A change to the trusted `Value` and `Semantics`, re-pinned, and a
  soundness argument across every existing proof, whose statements quantify over
  values that would gain a constructor. Nothing on the hashing path needs it.
- *Refuse nil slices in the translator.* Already the case. Inside translated code no
  nil slice can arise: lowering refuses `nil` where a slice is wanted, a slice `var`
  with no value, a named result of slice type that the body names, and a call of a
  variadic function with no trailing arguments; the evaluator's `zeroVal` refuses a
  slice. Each refusal is by name, and the completion plan pins each one with a
  rejection guard where none exists yet. So no nil reaches evaluated code; nothing is
  approximated there.
- *Keep the harness gap documented, with the equivalence pinned.* Chosen, on top of the
  refusals. The only place a nil slice stands for anything is the harness's argument,
  written by hand. Go's `Sum(in)` returns `append(in, hash[:d.size]...)`; for `in` of
  capacity 0, nil or not, `append` allocates a fresh array and copies the bytes, so the
  result has the same bytes, length and capacity, and is not nil. The evidence is on
  both sides. Go side: the known-answer generator runs every vector three times, with
  `Sum(nil)`, `Sum([]byte{})` and `Sum(make([]byte, 0))`, and refuses to write the
  table unless the three runs agree in bytes, length and capacity and every result is
  non-nil; so the known answers, which the evaluator's `Sum`-on-an-empty-slice matches,
  are Go's `Sum(nil)` and its equivalents at once. Model side: `#guard`s that `Sum` on
  other capacity-0 empty slices (over a non-empty cell at an offset, and over a struct
  field) gives the same bytes as the harness's, with the argument's cell unchanged.

`Go/Value.lean`, `Go/Semantics.lean` and the lowering are not changed for C5.

### What the completion leaves out

State marshalling (`MarshalBinary`, `AppendBinary`, `UnmarshalBinary`), out of scope by
decision 1; the FIPS service indicator itself (C1 makes the reliance explicit, it does
not model the indicator); messages of 2^61 bytes or more at a `Sum`, and single writes
over 2^39 bytes; constant-time behaviour.

### Completion status

Date: 2026-11-11. All five items are delivered on the branch
`feat/sha512-finish`; nothing is pushed.

- **C1.** As decided. GoFips140Lean/Gate/Indicator.lean defines
  `IndicatorNoop` and proves `indicatorNoop_of_lookup`;
  `lookup_recordApproved` is stated by value; `sum_eq_of` is the general
  form and `sum_eq` keeps its statement; `ALLOW_DECLARED_USE` is empty and
  the gate prints `except the 0 pair(s) in ALLOW_DECLARED_USE`;
  `DECLARED_COUNT` is 2. Tests/SHA512Indicator.lean is the finer check. It
  went beyond the section in two ways: a walk that runs out of fuel is an
  error (a first version passed silently), and `recordApprovedFn` is among
  the constants it looks for.
- **C2.** Delivered with the theorems promised, `reset_eq`, `size_eq`,
  `blockSize_eq`, `steps_ref`, `sha_steps_of`, `sha_steps`, the four
  variants' forms and the three shapes, each with the statement the section
  gives. Beyond the list: the cases of the induction are public lemmas
  (`step_write`, `step_sum`, `step_reset`, and `shaReset_of`); Reset's proof
  has its own helpers (`storesH_run`, `branch_run`, `zero_run`, `chain_run`
  and the `reset_`-prefixed `ifElse` and size lemmas); `StepsOK` has a
  decidable instance and `stepsOK_witness` shows it holds for a write, a
  `Sum`, a `Reset` and a `Sum`, so the theorems are not about an empty set
  of sequences. `reset_eq`, `size_eq` and `blockSize_eq` take no indicator
  hypothesis, since `Reset`, `Size` and `BlockSize` do not call
  `RecordApproved`. The 48 reset vectors are in Tests/SHA512KAT.lean
  (`resetVectors`); the generator now also runs every vector with
  `Sum(nil)`, `Sum([]byte{})` and `Sum(make([]byte, 0))`. Two planted bugs
  were added, `reset-nx` and `reset-len`, which, of the known answers, only the reset vectors catch (SHA512Prog.lean's two
  `Reset` guards are not run for them).
- **C3.** The search finds nothing: 61 lines in 17 files before (NOTES.md
  29, among them the line the first count had missed), none after. The three
  trusted files (`Go/Value.lean`, `Go/Semantics.lean`, `Go/Analysis.lean`)
  changed in comments only and are re-pinned with a history line each.
- **C4.** Measured: the library from a cold cache, serial, takes `L` = 1916 s
  (31.9 min), the longest import chain `C` = 561 s (9.3 min), peak 6.40 GB.
  CI's step builds three heavy modules one at a time before `lake build`, so
  its schedule floor is the sum of four phase paths, 203 + 95 + 246 + 362 =
  907 s (15.1 min), not `C`; `R = 2 × max(907, L / 4)` = 1814 s (30.2 min),
  above the 20-minute rule, so the workflow changed: "Build the library"
  `timeout-minutes` 50 and the job's 100 (table in NOTES.md, "Build time").
  The factor 2 is an assumption and the runner is untimed; timing it needs a
  push, which has not been made.
- **C5.** As decided: nil slices are not modelled, the generator pins
  `Sum(nil)` against its equivalents, the model gives the same bytes for other
  capacity-0 empty slices, and no trusted file changed for it. **Departure
  from the section:** two forms of nil are not refused by lowering. `s == nil`
  lowers to a comparison with the nil error, and `new(T)` of a struct with a
  slice field lowers to an allocation; the evaluator refuses both when it
  runs them, so nothing is approximated, but the refusal is at run time. Both
  are pinned (Tests/SemanticsStmt.lean, Tests/Rejection.lean) and recorded in
  NOTES.md as an open follow-up: refusing them at lowering time is a
  possible later change.

Pre-flight amendments that changed the section's text or the work:

- The reword list is 29 lines in NOTES.md and 61 in all (the first count
  missed one line).
- The cold-cache measurement also builds the seven `Tests` modules whose
  comments were reworded, once the worktree is warm.
- Gate/Sha512Hash.lean imports Gate/Indicator.lean.
- The 48 reset vectors are listed in the completion plan, not "below".
- `Reset`'s `if` chain closes the environment after `ifElse` by
  `scopeOut_self`; the `.write` case of the induction bridges
  `pre.length + p.length` and `(pre ++ p).length` by `List.length_append`.
- The second harness guard for `Reset` compares with the harness's own
  fresh-digest `Sum`, not a transcribed digest.
- The carried-change check for the two lines `reset-nx` and `reset-len` delete
  asks for one occurrence fewer, since Sha512Src.lean holds `Reset`'s text
  three times.

Not changed by the completion: `Spec/SHA512.lean`, the other trusted files,
every earlier statement, guard and known answer.
