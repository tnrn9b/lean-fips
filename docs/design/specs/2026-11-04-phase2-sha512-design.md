# Phase 2: SHA-384/512, run and proved

Date: 2026-11-04
Status: design approved, not yet implemented.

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
and 128 mod 128. Some checked again by `decide +kernel`.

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
