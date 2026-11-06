# Phase 2: SHA-384/512, run and proved

Date: 2026-11-04
Status: plans 1 and 2 implemented (plan 1 on feat/sha512, plan 2 on
feat/sha512-proofs), each with the amendments below.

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
