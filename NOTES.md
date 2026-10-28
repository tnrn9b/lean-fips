# Go → Lean shallow embedding: working notes

Target: `go1.24.7` `crypto/internal/fips140/`. Prover: Lean 4.35.0, **core
only** — Mathlib is declared in `lakefile.toml` but no longer imported
anywhere (see "Mathlib" below).

## Status

First vertical slice: `subtle/constant_time.go`. Builds clean (8 jobs, ~53s,
almost all of it the one exhaustive `decide`), no `sorry`, no `bv_decide`,
axiom gate passes with an **empty allowlist**, differential KAT passes.

Every theorem in the development reduces to the standard axioms.

| Function | Embedded | Spec proved | Proof | Axioms | KAT |
|---|---|---|---|---|---|
| `ConstantTimeByteEq` | yes | full (equality indicator) | `decide`, exhaustive | clean | exhaustive |
| `ConstantTimeEq` | yes | full (equality indicator) | hand proof | clean | 161 |
| `ConstantTimeSelect` | yes | v=0 and v=1 | `simp` | clean | 98 |
| `ConstantTimeLessOrEq` | yes | not yet | — | — | 116 |
| `ConstantTimeCompare` | yes | not yet | — | — | 120 |
| `ConstantTimeCopy` | yes | not yet | — | — | 40 |
| `XORBytes` | no — needs the aliasing story | — | — | — | — |

## Two different claims

Worth keeping straight, because each catches what the other misses:

- `Subtle.lean` proves **the Lean model satisfies its specification**.
- `SubtleKAT.lean` proves **the Lean model agrees with Go**.

A faithful model of the wrong function passes the second and fails the first.
An unfaithful model of the right function passes the first and fails the
second. Functions with no spec yet (`LessOrEq`, `Compare`, `Copy`) rest on
the KAT alone.

## The axiom story — resolved

**`bv_decide` is not axiom-free.** It discharges its SAT certificate with
`nativeEqTrue` (`Lean/Meta/Tactic/BVDecide/Prover/Bitblast.lean:39`), minting
a per-theorem `..._native.bv_decide.ax_*` axiom and moving the LRAT check out
of the kernel into compiled code. There is no kernel-checked mode to switch
on — it is how the tactic works.

It has been removed from the development entirely. Two replacements:

1. **Small domains → `decide`.** Lean core has
   `BitVec.instDecidableForallBitVec` but no `Decidable` forall for `UInt8`.
   `Go/Decide.lean` bridges the two, after which a two-variable `uint8` goal
   closes in ~48s with `[propext, Quot.sound]`.
2. **Everything else → hand proofs over `Go/Idioms.lean`.** The borrow idiom
   (`sub_one_shiftRight_63`) is the content of `ConstantTimeEq`: for a value
   already known to fit in 32 bits, subtracting one and reading bit 63
   decides whether it was zero, because only `0 - 1` borrows that far. The
   32-bit-range hypothesis is what makes it sound — without it, anything with
   bit 63 already set would also report 1. Proof is `omega` after pushing
   through `UInt64.toNat`.

   These idioms recur across `subtle`, `bigmod`, `nistec` and `mlkem`, so they
   are proved once in their own module rather than per call site.

`tools/check-axioms.sh` enforces the policy and `ALLOW_NATIVE` is now empty.
Adding an entry means accepting a native axiom and has to be a deliberate,
reviewed edit.

**Gate regression-tested.** Reintroducing `bv_decide` on `constantTimeEq_self`
makes the gate fail with the right message. Note that testing it on
`constantTimeSelect_one` does *not* — bv_decide closes that goal by
normalization without ever calling the solver, so it stays clean. Any future
test of the gate needs a goal that genuinely reaches the SAT solver.

## Mathlib

Added, then found not to be load-bearing. It does **not** supply
`Fintype UInt8`, so it was never what unlocked `decide`; and the hand proofs
need only `omega` and `simp`, both core. Dropping the imports took the build
from 3143 jobs to 8.

The dependency is left declared in `lakefile.toml` (pinned to tag `v4.35.0`,
which must be bumped in the same commit as `lean-toolchain`) because the
field-arithmetic specs will need it. Until then it costs nothing at build
time.

## The KAT harness

`tools/kat/zz_kat_gen_test.go` is compiled **inside** the real
`crypto/internal/fips140/subtle` package — `tools/gen-kat.sh` copies it into
GOROOT, runs it, and removes it on exit. The expected values come from calling
the actual stdlib functions, not a vendored copy. The generated file records
the Go version, GOARCH, and the sha256 of `constant_time.go` (`2ff54c8b…`);
if that hash stops matching the toolchain, the vectors are stale.

Note: importing `crypto/sha256` from inside that package creates an import
cycle back through `cbc.go`, so the hash is computed outside and passed in
via `KAT_SRC_SHA`.

712 vectors over six functions: structured edge cases (0, 1, ±MAX, ±MIN,
length mismatches, empty slices) plus a deterministic pseudorandom sample
(seed 20261028), with equal-pairs forced so the interesting branch is covered.

`ConstantTimeByteEq` is handled better than by sampling: the generator checks
exhaustively on the Go side that it is the equality indicator over all 65536
pairs, and Lean proves the same statement exhaustively of the model.
Agreement on the whole domain follows transitively.

**Mutation-tested.** Both directions verified to fail: corrupting one expected
value in the vector file, and breaking the model itself (`>>> 31` → `>>> 30`).

`ConstantTimeLessOrEq` vectors stay inside the documented domain
(0 ≤ x,y ≤ 2^31−1). Outside it the Go doc comment says behaviour is undefined,
and it genuinely disagrees with `≤` there — `le(MinInt32, 0)` returns 0.
Pinning that would encode an accident as a requirement.

## Go semantics, confirmed empirically

Lean core agrees with Go on every point below, which is why the embedding is
a transliteration rather than a translation:

- `int` and `uint` are 64-bit on amd64/arm64.
- Signed overflow wraps two's-complement (Go spec guarantees this; unlike C).
- `>>` is arithmetic on signed operands, logical on unsigned. Lean's `>>>`
  matches on both `IntN` and `UIntN`.
- `uint32(uint8)` zero-extends; `uint32(int32)` reinterprets;
  `uint64(uint32(int32(-1)))` = `0x00000000FFFFFFFF`, *not* `0xFFFF…FFFF`.
  This reinterpret-then-zero-extend path is load-bearing in `ConstantTimeEq`
  and is the easiest thing in the file to get wrong.
- `byte(v-1)` truncates the low 8 bits of a 64-bit value.
- `^x` is unary bitwise NOT in Go, not xor.

Two gaps between Go and Lean core, both handled in `Go/Prelude.lean`:

1. No `Int64.toUInt8`. Truncation goes via `.toUInt64.toUInt8`.
2. The xor typeclass is not named `Xor`; use the `^^^` notation directly.

## Out of scope, by construction

These theorems are about functional correctness only. They say nothing about
timing. Constant-time behaviour is a property of the emitted machine code,
and the Go compiler rewrites that freely between releases — it has already
changed the lowering of carry chains in the fiat-generated field arithmetic
in this same module. Timing resistance needs binary-level tooling and is a
separate workstream.

## Open questions

1. `ConstantTimeCopy` is modelled as a pure function returning the new slice.
   Unsound if `x` and `y` alias. Discharge by argument about callers, or
   model the mutation properly?
2. Specs still missing for `LessOrEq`, `Compare`, `Copy` — KAT-only today.
   `Compare` needs a small induction (fold of ORs of XORs is zero iff the
   lists agree elementwise); `LessOrEq` needs the documented-domain
   hypothesis carried explicitly.
3. The sha256 staleness check can't run on this machine (no Go toolchain);
   it belongs in whatever CI has one.

## Layout

```
GoFips140Lean/Go/Prelude.lean        trusted Go↔Lean correspondence
GoFips140Lean/Go/Decide.lean         kernel-checked decision procedures
GoFips140Lean/Go/Idioms.lean         reusable branch-free idiom lemmas
GoFips140Lean/Fips140/Subtle.lean    embedding + specs
GoFips140Lean/Fips140/SubtleKAT.lean AUTO-GENERATED vectors — do not hand-edit
tools/build-watcher.sh               same protocol as the other projects
tools/check-axioms.sh                axiom gate; ALLOW_NATIVE is empty
tools/gen-kat.sh                     regenerates the vectors (needs a Go toolchain)
tools/kat/zz_kat_gen_test.go         the generator, compiled inside the stdlib package
```

Note: unlike TWISTED-lean, the lake project is at the repo root rather than
under `lean/`, so the watcher's default action is `lake build` in place.

## DSLean vendoring (Lean 4.33 to 4.35 port)

`DSLean/` and `DSLean.lean` are copied byte-for-byte from
`TWISTED-lean/lean/` (CC BY 4.0, `DSLean/LICENSE.md` and the attribution
header carried verbatim). TWISTED-lean is on Lean 4.33.0; this project is on
4.35.0.

`-- GOFIPS` source changes: none. DSLean built unmodified on 4.35.0, so there
is nothing to re-apply on the next toolchain bump. (It had no `-- TWISTED`
changes either, so the earlier 4.27 to 4.33 carry also needed none.)

Non-source changes the vendoring did need, all in `lakefile.toml` and
`lake-manifest.json`:

- Added `[[lean_lib]] name = "DSLean"`.
- Added an explicit `Qq` require, because DSLean imports `Qq.Macro`. Qq already
  arrives transitively through Mathlib; the explicit require is what keeps
  DSLean building once Mathlib is removed. Its url
  (`https://github.com/leanprover-community/quote4`, no `.git`) and rev
  (`dce0ad79c486`) must match Mathlib's own manifest entry. With a `.git`
  suffix, Mathlib's post-update hook reports mismatched pins and
  `lake exe cache get` fails to fetch.
- The Mathlib require is unchanged (tag v4.35.0, already matching the
  toolchain). DSLean still imports `Mathlib.Data.Real.Basic` in
  `ExternalToLean/Elaboration.lean`; that import is removed in a later task.

Build warning to expect until then: `Mathlib.Data.Real.Basic` is deprecated.
