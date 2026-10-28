# Go → Lean shallow embedding: working notes

Target: `go1.24.7` `crypto/internal/fips140/`. Prover: Lean 4.35.0, **core
only** — Mathlib is not a dependency (see "Mathlib" below).

## Status

First vertical slice: `subtle/constant_time.go`. Builds clean (24 jobs from a clean `.lake`, ~55s,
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

Removed entirely. It was added, then found not to be load-bearing: it does
**not** supply `Fintype UInt8`, so it was never what unlocked `decide`, and the
hand proofs need only `omega` and `simp`, both core. Dropping the imports took
the build from 3143 jobs to 8. DSLean's one use of it (`Real`, in a
scientific-literal pattern) was then cut, which let the `[[require]]` go too;
see "DSLean vendoring" below.

If a later task wants Mathlib back (the field-arithmetic specs were the
expected reason), re-add the require pinned to the tag matching
`lean-toolchain`, bumped in the same commit as the toolchain. Qq's pin then
needs to agree with Mathlib's manifest entry again (same url without `.git`,
same rev), or `lake exe cache get` fails to fetch.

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

`-- GOFIPS` changes to the library: **exactly one**, in
`DSLean/ExternalToLean/Elaboration.lean`. (`DSLean/Examples.lean`, which no
build target compiles, also carries two `-- GOFIPS` spelling fixes: `ℤ` is
Mathlib notation so it reads `Int`, and the two Mathlib-only linter options are
dropped. They matter only if someone runs the file by hand.) DSLean built unmodified on 4.35.0
and was byte-identical with upstream until Task 3 (it had no `-- TWISTED`
changes either, so the earlier 4.27 to 4.33 carry also needed none).

**The change, to re-apply on any future carry from upstream:** delete the
`import Mathlib.Data.Real.Basic` line, and delete the two lines in the
scientific-literal block that build the pattern from `q(1.0 : Real)` and
register it with `addExternalEquivalence kindName ... pat ...`. Both spots are
marked `-- GOFIPS`, with the removed code quoted in the comment.

**Why:** that pattern was the only Mathlib use in DSLean, and a Mathlib-free
build is a project requirement (Mathlib costs 800+ jobs and a 4.x-tag pin that
has to move with every toolchain bump). The Go fragment modelled here has no
floating-point or real literals, so nothing is lost. Scientific syntax still
declares and parses; `fromExternal` on it still ends in the upstream
`throwError "TODO: scientific syntax elaboration"` in `ExternalToLean/Main.lean`
(upstream never completed it either), so behaviour on that input is unchanged.

So the tree is no longer byte-identical with upstream. The expected diff is
that change plus the Examples fixes above:

```
diff -r ~/TWISTED-lean/lean/DSLean DSLean
diff ~/TWISTED-lean/lean/DSLean.lean DSLean.lean
```

The second must be empty; the first must show only `Elaboration.lean` and `Examples.lean`. One
other patch was investigated during Task 2 and reverted; see "The feasibility
gate" below for what it was and why it is not needed.

Non-source changes the vendoring did need, all in `lakefile.toml` and
`lake-manifest.json`:

- Added `[[lean_lib]] name = "DSLean"`.
- Added an explicit `Qq` require, because DSLean imports `Qq.Macro`: url
  `https://github.com/leanprover-community/quote4` (no `.git`), rev
  `dce0ad79c486`. It was chosen to match Mathlib's own manifest entry back when
  Mathlib was a dependency; with Mathlib gone the pin stands alone, and
  `lake update` resolves it unchanged.
- Task 3 removed the Mathlib require (and with it plausible, LeanSearchClient,
  importGraph, proofwidgets, aesop, batteries, Cli from the manifest) and added
  DSLean to `defaultTargets`. Previously a bare `lake build` never compiled
  DSLean, so CI could have gone green without it.


## The feasibility gate: elaborating into a user-defined inductive

**Result: the gate passes, on unmodified DSLean. No source change was needed.**

`fromExternal cat "..."` yields a term of a user-defined inductive type with the
vendored tree exactly as upstream ships it. `Tests/InductiveTarget.lean` is the
evidence and the regression guard.

### Why no change was needed

The plan predicted the gate would fail, on the diagnosis that the `fromExternal`
elaborator discards the ambient expected type so "the target type never reaches
unification". The first half of that is true — see the patch below — but it is
not what the gate depends on. In

```
"leaf" n <==> Toy.leaf n
"(" a "+" b ")" <==> Toy.node a b
```

the targets are *headed by the constructors* `Toy.leaf` and `Toy.node`. Those
pin the result type by themselves: `ExprPattern.unify` builds the application
from the eager pattern and each blank takes its type from the constructor's
signature. Nothing on that path consults the expected type. The predicted
failure never occurred.

Where the ambient type *is* what fixes a type parameter — `Box Nat` vs
`Box Int` — Lean's outer unification of the elaborator's result against the
ascription already handles it, again without DSLean's help.

**Scope of what this establishes.** A **constructor-headed** target reaches a
user-defined inductive. That is the shape the Go grammar uses, so Tasks 7-9 are
unblocked. It does *not* establish that a target needing the ambient type to
decide *which* type it is will work — see "Limits" below.

### The patch that was investigated and reverted

A `-- GOFIPS` patch to `DSLean/ExternalToLean/Main.lean` was written, tested,
and then **reverted** so the vendored tree stays byte-identical with upstream.
Recorded here in full so it can be re-applied if a later task needs
expected-type propagation.

Rationale for reverting: the patch was mandated on a diagnosis that proved
false, no test depends on it, and its only measured effect is the one numeral
route below. The governing concern is a small, defensible trusted surface, and
Task 1 established that a byte-identical vendored tree makes toolchain carries
free. A permanent local fork of a CC BY 4.0 file that nothing needs is cost
without benefit. Cost if this judgement is wrong: this one small change has to
be re-applied.

Replace the `elab` wrapper at the end of `ExternalToLean/Main.lean`:

```lean
-- TODO: how do I make these terms instead?
elab "fromExternal" cat:ident input:str : term => do
  let cat := cat.getId
  let input := input.raw.isStrLit?.get!
  let out ← fromExternal' cat input
  return out
```

with:

```lean
syntax (name := fromExternalTerm) "fromExternal" ident str : term

@[term_elab fromExternalTerm]
def elabFromExternalTerm : TermElab := fun stx expectedType? => do
  let cat := stx[1].getId
  let input := stx[2].isStrLit?.get!
  let expectedType? ← expectedType?.mapM instantiateMVars
  let out ← fromExternal' cat input expectedType?
  return out
```

`fromExternal'` needs no change; it already takes `(expectedType? : Option Expr
:= none)`.

**The trap to avoid when re-applying.** The obvious one-line version is
`elab "fromExternal" cat:ident input:str : term <= expTy => ...`. It does not
work. `Lean/Elab/ElabRules.lean:58` expands the `<= ty` binder to
`Term.withExpectedType`, and that (`Lean/Elab/Term/TermElabM.lean:1411`)
**throws** `"expected type must be known"` when there is no expected type:

```lean
def withExpectedType (expectedType? : Option Expr) (x : Expr → TermElabM Expr) : TermElabM Expr := do
  tryPostponeIfNoneOrMVar expectedType?
  let some expectedType ← pure expectedType?
    | throwError "expected type must be known"
  x expectedType
```

`fromExternal` is legitimately used with no expected type — `#check fromExternal
smoke "yes"` in `Tests/DSLeanSmoke.lean`, and most of `DSLean/Examples.lean` —
so that sugar breaks working code. Without the binder, `elab` expands to
`fun stx _ => ...` (line 70), discarding the type outright; that is what the
upstream `-- TODO: how do I make these terms instead?` is pointing at. An
explicit `syntax` + `@[term_elab]` is the form that gets the raw `Option Expr`
without demanding it be present. Note also that `expectedType?` is not in scope
under the plain `elab` form, and `Lean.Elab.Term.getExpectedType?` does not
resolve there either — both fail with `unknown identifier`.

### What the patch actually changed

Measured by building both trees and diffing the elaborated terms. **One**
observable difference, in the whole-input-numeral route only:

`elabExternal`'s num branch is the single place in DSLean that branches on
`expectedType?` being `some` vs `none`. Unpatched it takes the `none` fallback
and returns a bare `Nat` literal, which Lean then coerces from the outside;
patched it synthesises `NatCast` against the ambient type inside the elaborator.
For `#check (fromExternal numonly "1" : Int)` under `set_option pp.all true`:

```
unpatched:  @Nat.cast.{0}      Int instNatCastInt (@OfNat.ofNat.{0} Nat (nat_lit 1) ...)
patched:    @NatCast.natCast.{0} Int instNatCastInt (@OfNat.ofNat.{0} Nat (nat_lit 1) ...)
```

Same value, different route. Everything else probed was identical: polymorphic
user inductives, postponed targets (`"nil" <==> []`, `"empty" <==> Box.empty`),
and `a "+" b` at `Int` vs `Nat`.

Mechanism: `ExprPattern.unify` (`DSLean/Utils/Pattern.lean:211`) consumes
`expectedType?` **only** in its `.postponed` branch (line 217,
`elabTerm stx expectedType?`). The `.eager` branch ignores it and `go` recurses
over the abstracted mvars without it. So propagating the type reaches
`elabExternal`'s num branch and the postponed branch, and nothing else.

### Limits found while probing (relevant to Tasks 5 and 7)

These hold **with and without** the patch — it neither causes nor fixes them.
They matter because Review Focus item 3 (untyped constants) is about exactly
this:

1. A numeric target with no cast function does **not** pick up a non-`Nat`
   `OfNat` instance from the ambient type. `"zero" <==> 0` ascribed to a
   `structure Pt` with `instance : OfNat Pt 0` fails with `0 has type ℕ but is
   expected to have type Pt`. The num branch only ever tries `NatCast`, so a
   type with `OfNat` but no `NatCast` is unreachable. Ascribing to `Float`
   fails identically.
2. A target that cannot elaborate without the expected type still cannot.
   `"dflt" <==> default` ascribed to an inhabited inductive fails with
   `failed to synthesize Inhabited ?m.1`, identically either way, because of
   the `.eager`/`.postponed` split above.

**Consequence for the Go grammar: give every numeric leaf an explicit cast
function in its target** rather than letting an untyped literal take its type
from context. That is what the fragment's leaf-determined-types rule already
requires, and the elaborator will not rescue a violation — which is the
behaviour Review Focus item 3 asks for (fail, not default), though it surfaces
as a Lean type mismatch rather than a DSLean-level diagnostic. Task 5 should
decide whether that diagnostic quality is acceptable.

### How this was verified

Every claim above was checked by building each tree (`lake build DSLean`),
running the probe, switching, rebuilding and running again — not by reading the
code alone. `Tests/InductiveTarget.lean` is mutation-tested: changing the
expected `Toy.leaf 2` to `Toy.leaf 9` makes the `#guard` fail, so it is
load-bearing rather than vacuous.

Note on running these: DSLean is **not** in `defaultTargets`, so a bare
`lake build` does not compile it. Use `lake build DSLean`, and run test files
with `lake env lean <file>`.
