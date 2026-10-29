# Go → Lean shallow embedding: working notes

Target: `go1.24.7` `crypto/internal/fips140/`. Prover: Lean 4.35.0, **core
only** — Mathlib is not a dependency (see "Mathlib" below).

## Status

First vertical slice: `subtle/constant_time.go`. Builds clean (32 jobs, warning-free,
almost all the time in the one exhaustive `decide`), no `sorry`, no `bv_decide`,
axiom gate passes with an **empty allowlist** over 25 theorems, `lake test`
green, differential KAT passes.

Every theorem in the development reduces to the standard axioms.

## Three different claims

Worth keeping straight, because each catches what the others miss:

- `Subtle.lean` proves **the Lean model satisfies its specification**.
- `SubtleKAT.lean` proves **the Lean model agrees with Go**.
- `SubtleDerived.lean` proves **the model derived from the Go SOURCE TEXT
  agrees with the hand-written transliteration** — two independent routes from
  one file, reaching the same answer.

The third is what makes the transliteration auditable rather than trusted. It
does not subsume the KAT: a grammar and a transliteration could agree with each
other and both be wrong about Go. Nor does the KAT subsume it: the KAT checks
the transliteration against Go on a finite vector set, while the bridges hold
for all inputs (modulo the `< 2^63` size bound on the two loop bridges).

| Function | Embedded | Derived | Spec proved | Proof | Axioms | KAT |
|---|---|---|---|---|---|---|
| `ConstantTimeByteEq` | yes | yes, `rfl` | full (equality indicator) | `decide`, exhaustive | clean | exhaustive |
| `ConstantTimeEq` | yes | yes, `rfl` | full (equality indicator) | hand proof | clean | 161 |
| `ConstantTimeSelect` | yes | yes, `rfl` | v=0 and v=1 | `simp` | clean | 98 |
| `ConstantTimeLessOrEq` | yes | yes, `rfl` | not yet | — | — | 116 |
| `ConstantTimeCompare` | yes | yes, induction | not yet | — | — | 120 |
| `ConstantTimeCopy` | yes | yes, induction | not yet | — | — | 40 |
| `XORBytes` | no — needs the aliasing story, and lives in `xor.go` | — | — | — | — | — |

"Derived" means built from the Go source text by `tools/normalize-go.py` plus
the `go` grammar plus `Go.runFn`, and bridged to the hand-written
transliteration (now in `Go.Fips140.Subtle.Legacy`) by a `<name>_derived_eq`
theorem. See "The derived definitions (Task 9)" below. The two loop bridges
carry a `< 2^63` size hypothesis that is real rather than bookkeeping; that
section says why.

**`constant_time.go` has SIX functions, not seven.** The plan's prose says
seven; the seventh name is `XORBytes`, which is in a different file. Nothing is
missing.

### How the first two interact

A faithful model of the wrong function passes the KAT and fails the spec. An
unfaithful model of the right function passes the spec and fails the KAT.
Functions with no spec yet (`LessOrEq`, `Compare`, `Copy`) rest on the KAT and
on the derivation bridge.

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
3. The sha256 staleness check belongs in whatever CI has a Go toolchain.
   (Correction, Task 8 fix round: this machine DOES have one — go1.27.3 at
   `/opt/homebrew/bin/go` — so the earlier "no Go toolchain here" note was
   wrong. It was used to verify the semicolon-separator normalization under
   `go build`, `go vet` and a differential test. Note the KAT vectors were
   generated against go1.24.7, so running `tools/gen-kat.sh` with this
   newer toolchain would regenerate them against a different stdlib and
   change the recorded hash; that is a deliberate decision, not a cleanup.)

## Layout

```
GoFips140Lean/Go/Prelude.lean        trusted Go↔Lean correspondence
GoFips140Lean/Go/StmtBuilders.lean   targets of the statement rules, + containsReject
GoFips140Lean/Go/Decide.lean         kernel-checked decision procedures
GoFips140Lean/Go/Idioms.lean         reusable branch-free idiom lemmas
GoFips140Lean/Fips140/Subtle.lean    transliteration (namespace Legacy) + specs
GoFips140Lean/Fips140/SubtleSrc.lean AUTO-GENERATED Go text + parses — do not hand-edit
GoFips140Lean/Fips140/SubtleDerived.lean  derived definitions + the bridges
GoFips140Lean/Fips140/SubtleKAT.lean AUTO-GENERATED vectors — do not hand-edit
reference/go1.24.7/constant_time.go  the pinned source of record, sha256-gated
tools/build-watcher.sh               same protocol as the other projects
tools/check-axioms.sh                axiom gate; ALLOW_NATIVE is empty
tools/normalize-go.py                generates SubtleSrc.lean; --check runs in CI
tools/gen-kat.sh                     regenerates the vectors (needs a Go toolchain)
tools/kat/zz_kat_gen_test.go         the generator, compiled inside the stdlib package
```

**Two generated files, two generators, and neither is ever hand-edited.**
`SubtleSrc.lean` comes from `tools/normalize-go.py --emit` and CI runs
`--check`; `SubtleKAT.lean` comes from `tools/gen-kat.sh`, which needs a
go1.24.7 toolchain. A hand edit to either is a defect by construction.

Note: unlike TWISTED-lean, the lake project is at the repo root rather than
under `lean/`, so the watcher's default action is `lake build` in place.

## DSLean vendoring (Lean 4.33 to 4.35 port)

`DSLean/` and `DSLean.lean` are copied byte-for-byte from
`TWISTED-lean/lean/` (CC BY 4.0, `DSLean/LICENSE.md` and the attribution
header carried verbatim). TWISTED-lean is on Lean 4.33.0; this project is on
4.35.0.

`-- GOFIPS` changes to the library: **five**, one from Task 3 and four from
Task 7. Task 8 needed NONE — it wrote and measured a fifth, then reverted it
once an in-DSL route was found; see "The statement grammar (Task 8)" below. The Task 3 one is in `DSLean/ExternalToLean/Elaboration.lean`; the
Task 7 ones are described under "DSLean changes Task 7 needed" below. (`DSLean/Examples.lean`, which no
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

## DSLean changes Task 7 needed

Task 2 found the vendored tree sufficient for its gate and reverted the one
patch it had tried. Task 7 is the first task to declare a real grammar, and it
needed four `-- GOFIPS` changes. Each was found by measurement and each is
load-bearing (verified by reverting it and watching a specific guard in
`Tests/GrammarExpr.lean` fail).

**Opt-in status, which differs per change — read this before a carry-forward.**
Changes 1, 3 and 4 are opt-in and change nothing for a DSL that does not use
them: 1 fires only when a rule passes `(precedence := k)`, and 3 and 4 only
when the declaration passes `(identCast := f)` (with no `identCast` the
equivalence's `postprocess` is `none` and the new branches never run).

**Change 2 is NOT opt-in.** It fires on `isDelimited` alone — any category with
an atom on each side — so it applies to every DSL, including one that declares
no precedence at all. Measured: a DSL with no precedence options and the rule
`a "<" b ">" c` fails on `1 < 2 + 3 > 4` with the change reverted and parses
with it applied, because the middle operand is widened from 61 to 60. It is a
widening, so it admits inputs that previously failed rather than changing how
anything already-parsing parses, and `DSLeanSmoke`, `InductiveTarget` and
`DSLean/Examples.lean` are unaffected. But "unlikely to break anything" is not
"opt-in", and a future carry-forward should treat it as a behaviour change to
every DSL in the tree.

### 1. Argument precedences now track `options.precedence`

`DSLean/ExternalToLean/Parsing.lean`, in `addPrecedences`. Upstream ships the
line `let prec := prec + options.precedence` **commented out**, so a rule's own
node precedence moves with `(precedence := k)` (the
`let prec := 60 + options.precedence` in `declareExternalSyntax`, further down
the same file) while its ARGUMENT precedences stay pinned at 60/61. Only two levels are then reachable: any node above 61 clears
every other node's hardcoded right-argument requirement, so a looser operator
gets absorbed as the right operand of a tighter one.

Go's expression grammar has five binary levels, so two is not enough. The
measured failure is exactly Review Focus item 1: with the line commented out,
`^(v-1)&x | (v-1)&y` parses as `^((v-1) & (x | ((v-1)&y)))` — a single `bnot`
at the root instead of an `or`, which is a different function and would have
been a silently wrong model. Uncommenting the line gives the standard
precedence-climbing encoding (60+k left, 61+k right) that the
`ExternalEquivalenceOptions.precedence` field plainly exists for.

The levels in `Go/Grammar.lean` are spaced by TWO, but that is headroom and not
necessity — spacing by one was tried and the whole test file passes. See "The
expression grammar" below.

### 2. A `cat` with atoms on both sides takes upstream's own 60

Same file and function. Upstream already drops a cat from 60/61 to a flat 60
when `startsWithAtom && hasSeparators` — a pattern "nicely interspersed with
atoms" needs no precedence protection, because the atoms delimit it. That test
looks at the whole pattern, so it misses any pattern whose FIRST element is a
cat: every infix and every postfix rule. This change extends the same 60 to a
cat that has an atom immediately before it AND immediately after it, which is
interspersed in exactly the same sense whatever the pattern starts with.

**What the test actually does, which is broader than "bracketed".** Nothing
inspects the atoms, so it does not distinguish a bracket from any other
separator. The cases this project needs are the subscript of `s "[" i "]"` and
the arguments of `"min" "(" a "," b ")"`, but `a "<" b ">" c` matches too and
its middle operand is widened the same way — which is why this change is not
opt-in; see the note at the top of this section.

Consequence measured without it: with the index rule at `(precedence := 12)`
its subscript demanded precedence 73, so `s[1]` and `s[(1 - 1)]` parsed but
`s[1 - 1]` failed with `Syntax error in input: some (expected ']')`. Go
requires no such parenthesis.

Lowering the index rule's own precedence is NOT a fix: at precedence 0 the
subscript parses, but `^s[1]` then parses as `(^s)[1]` and `s[0] ^ s[1]` fails
outright. The rule has to bind tightly while its subscript binds loosely.

**The value pushed is 60, matching upstream's branch, not 0.** An earlier draft
used 0. 60 was then checked to suffice for every delimited position in the Go
grammar — including operands at the loosest declared level, `s[1 == 2]` and
`min(1 == 1, 2 < 2)`, and the nested `s[min(1 - 1, 2)]` — with the full test
suite passing. 60 is preferred because it is the value upstream already uses
for the analogous case, so the change reads as extending one branch's reach
rather than introducing a new precedence, which matters for code we carry.

### 3. `identCast`, so identifiers can be data

`DSLean/Command.lean`, `ExternalToLean/Elaboration.lean`,
`ExternalToLean/Main.lean`, `LeanToExternal/Main.lean`.

Upstream gives a DSL exactly one way to elaborate a parsed identifier: resolve
it as a LEAN identifier in the ambient local context (the `.fvar` branch of
`ExprPattern.unify`). For a DSL whose identifiers are data this is wrong in
both directions. `fromExternal go "x"` reported `Unknown identifier 'x'` unless
Lean happened to have something named `x` in scope — and if it did, the parse
silently picked that up instead of producing `GoExpr.var "x"`. A let-prelude
(`let x : GoExpr := .var "x"` around each call) does work, and was measured to
work, but it makes every parse site carry a binding per Go variable, puts the
variable names in Lean's scope rather than in the string, trips the unused-
variable linter, and cannot express the brief's mandated top-level `#guard`
form at all. It also breaks `toExternal`, which Task 9 Step 4 needs.

`(identCast := f)` makes a parsed identifier elaborate to `f "name"` instead.
It mirrors the `(numberCast := f)` clause already present for numerals —
whose own upstream TODO says "Might be nice to parameterize this" — and is
carried the same way, through the equivalence's `postprocess` field.
`LeanToExternal/Main.lean` gets the inverse so the round trip closes:
recognise `identCast "name"` and emit `name`. A DSL that declares no
`identCast` has `postprocess = none`, the new branch never fires, and
behaviour is upstream's exactly; `Tests/DSLeanSmoke.lean`,
`Tests/InductiveTarget.lean` and `DSLean/Examples.lean` all still pass.

One parser detail: the two clauses could not be written as two adjacent
optional groups, because both open with `(` and the parser commits on that
token, so `(identCast := g)` alone failed with `unexpected token ')'`. They are
factored into an `externalCastClause` category with the choice INSIDE the
parens, which backtracks, and taken as `*` so either order works. Also note
`numberCast` and `identCast` become reserved tokens once declared, so neither
can be used as a Lean identifier inside `DSLean/Command.lean`.

### 4. (not a patch) `external` must be declared at the TOP LEVEL

Not a change to DSLean, but a constraint on its use, recorded here because it
cost real time and is invisible from the source.

`initializeExternalCategory` elaborates `declare_syntax_cat go` in whatever
namespace is open, so inside `namespace Go` the parser category is registered
as `Go.go` — while `declareExternal` and `parseExternal` are both handed
`name.getId`, the bare `go`. The two never meet and EVERY input fails to parse,
including from inside the namespace itself. The symptom is a bare
`Syntax error in input: unexpected trailing characters ...` with no hint of the
cause.

So `Go/Grammar.lean` declares `external go` outside `namespace Go` and spells
its targets `Go.GoExpr.…` in full. Tasks 8 and 9 must keep it there.

### Re-applying on a future carry from upstream

All four spots are marked `-- GOFIPS` with the reason inline. The expected diff
against upstream is now:

```
diff -r ~/TWISTED-lean/lean/DSLean DSLean
```

showing `Command.lean`, `Examples.lean`, `ExternalToLean/Elaboration.lean`,
`ExternalToLean/Main.lean`, `ExternalToLean/Parsing.lean` and
`LeanToExternal/Main.lean`. `diff ~/TWISTED-lean/lean/DSLean.lean DSLean.lean`
must still be empty.

Changes 1 and 2 are arguably upstream bugs rather than local policy — one is a
commented-out line that the surrounding code assumes is live, the other a case
analysis that misses infix and postfix patterns — and are worth reporting
upstream rather than carrying forever.

## The expression grammar (Task 7)

`GoFips140Lean/Go/Grammar.lean` holds the rule table; `Tests/GrammarExpr.lean`
is its test. Two things in it are worth knowing before changing either.

### Precedence is Go's, not Lean's and not C's

Five binary levels, highest first: `* / % << >> & &^`, then `+ - | ^`, then the
comparisons, then `&&`, then `||`. Two placements are where a C or Lean
intuition gives the wrong tree, and both are pinned by a test:

- `&` binds TIGHTER than `+`. So `a + b & c` is `a + (b & c)` in Go, where C
  reads it as `(a + b) & c`.
- `|` and `^` are at the SAME level as `+` and `-`, not below them. So
  `a + b | c` is `(a + b) | c` by left association at one level, not by `+`
  outranking `|`.

The ladder lives in `Go.Precedence` as named `Nat`s and is applied with
`(precedence := k)`. Declaration order carries no precedence in DSLean; it is
the `k` values that do the work. `&&` and `||` have named rungs but no rules,
because `GoBinOp` has no logical connectives. `/` and `%` are Go level 5 but
absent from `GoBinOp`, so a body using them fails to parse — which is the
intended behaviour.

**Spacing by two is headroom, not necessity.** An earlier draft of this file
claimed the gap was required, on the reasoning that a rule at `k` accepts a
right operand at `k+1` so adjacent levels would let a looser operator through.
That claim is false and the reasoning is backwards: a rule declared at `k` gets
node precedence `60 + k` and demands `61 + k` of its right operand, so an
operator at a LOWER level `j < k` can never satisfy it at any spacing.
Measured: the levels set to 0/1/2/3/4/5/6 and the whole of
`Tests/GrammarExpr.lean` passes with no errors. The gap is kept only so a level
can be inserted later — `&&` and `||` are already named and vacant — without
renumbering everything below it.

### Negative constants: always type them, and write `-T(n)`, never `T(-n)`

Go has no negative literal — `int_lit` is unsigned and `-5` is a unary
expression — so the grammar maps `-e` to `GoExpr.neg e` and nothing else. That
is the faithful map. It also means the grammar emits well-formed trees that
`evalExpr` refuses, so this is a **constraint on the Go text the fragment
accepts**, not just a note about awkward spellings.

**The cause, once.** `Semantics.lean`'s `litLike` matches `.lit` and nothing
else, so only a node that IS a `.lit` takes its type from a sibling operand. A
`.neg (.lit n)` is not a `.lit`, so it acquires a type from nowhere and the
expression is `none`. That is deliberate — leaf-determined types, no inference
(Review Focus 3: fail, do not default) — and `litLike` was NOT widened for
Task 7, by controller ruling: the current slice does not need it and widening
an already-reviewed evaluator for an unused shape is the wrong trade. A later
package that needs bare negative constants can widen it under its own review.

**A bare negative constant is legal Go and `none` here.** This is the part an
earlier draft of this file missed entirely:

| text | parses to | evaluates to |
|---|---|---|
| `a & -1` | `bin .and (var a) (neg (lit 1))` | **`none`** |
| `i1 + -1` | `bin .add (var i1) (neg (lit 1))` | **`none`** |
| `min(i1, -1)` | `min2 (var i1) (neg (lit 1))` | **`none`** |
| `s[-1]` | `index (var s) (neg (lit 1))` | **`none`** |
| `i1 << -1` | `bin .shl (var i1) (neg (lit 1))` | **`none`** |

The working spelling is to type the constant: `a & -uint32(1)` gives
`some (.u32 5)`, `i1 + -int64(1)` gives `some (.i64 0)`, `min(i1, -int64(1))`
gives `some (.i64 -1)`. (`s[-1]` and `i1 << -1` are a run-time panic in Go
regardless, which the fragment also models as `none`, so those two have no
working spelling.)

**With the constant typed, position still matters:**

| text | parses to | evaluates to |
|---|---|---|
| `-int32(5)` | `neg (conv .int32 (lit 5))` | `-5` |
| `int32(-5)` | `conv .int32 (neg (lit 5))` | **`none`** |
| `-int32(2147483648)` | `neg (conv .int32 (lit 2147483648))` | **`none`** |
| `int32(-int64(2147483648))` | `conv .int32 (neg (conv .int64 (lit …)))` | `-2147483648` |
| `-int64(9223372036854775807) - int64(1)` | `bin .sub (neg …) (conv …)` | `int64` minimum |

`T(-n)` fails by the same `litLike` cause, one level in. `-T(n)` fails at a
signed type's MINIMUM because `|min|` is one past the type's maximum and
`coerceLit` rejects it before the negation applies. The minimum is still
reachable through a wider intermediate, as the last two rows show.

Every row in both tables is pinned in `Tests/GrammarExpr.lean` by EVALUATING
the parse, not merely by parsing it, with each refused shape next to the
spelling that works. That is deliberate: a grammar that emits a shape which
parses into a well-formed `GoExpr` and then evaluates to `none` is the failure
mode worth hunting, because the AST looks fine on inspection and only turns
into `none` downstream in Task 9.

`constant_time.go` uses neither — every `-` in it is binary (`^(v-1)&x`,
`x32 - y32 - 1`) — so nothing in the current slice depends on any of this. It
is written down so a later slice finds the rule rather than a silent `none`.

### Conversion and builtin names cannot be Go variable names

`len`, `min`, `byte`, `uint8`, `uint32`, `uint64`, `int32`, `int64` and `int`
are declared as ATOMS, so none can be a Go variable name in text this grammar
parses: each is the head of a rule, and on its own fails with
`unexpected end of input; expected '('`. Go permits them as identifiers (they
are predeclared, not keywords), so a body that shadows one is outside the
fragment. `constant_time.go` shadows none of them.

These atoms are scoped to the `go` category and do NOT become Lean keywords —
checked, because `Prelude.lean` defines `uint32`, `int` and `byte` as abbrevs
and a collision would have been fatal: `def probeU32 : uint32 := 7` and
`def usesX (x y : Nat)` both still elaborate.

## The statement grammar (Task 8)

Same file, `GoFips140Lean/Go/Grammar.lean`; tests are `Tests/GrammarStmt.lean`
and `Tests/Rejection.lean`. **No fifth DSLean patch was needed** — see below.

### The `String`-slot problem, and why no patch

`GoStmt.assign`, `define`, `compound` and `varDecl` each hold a `String`,
while `identCast := GoExpr.var` makes a parsed identifier a `GoExpr`. So the
obvious rule `x "=" e <==> Go.GoStmt.assign x e` fails:

```
Type mismatch when filling in blank 'x': expected to unify with ?m.1,
got GoExpr.var "y".
```

Three routes measured:

1. **Antiquot**, `($nm) "=" e <==> Go.GoStmt.assign nm e`. Rejected at
   DECLARATION — "Variables don't match. Got [e] on lefthand side and [nm, e]
   on righthand side" — because an antiquot contributes a binder name and
   `checkVars` compares variable names. Confirms what Task 7's reviewer
   found.
2. **A DSLean patch** to `ExternalToLean/Main.lean`: in the `identCast`
   branch, test `expectedType?` for `String` and return the bare name. Written,
   built, and measured to work, INCLUDING that a non-identifier reaching such a
   slot still failed to unify (so it was not unsound). Then **REVERTED**, because
   route 3 does the same job inside the DSL. A fifth permanent change to a
   CC BY 4.0 file that nothing needs is cost without benefit, by the same
   reasoning Task 2 used to revert its patch. To re-apply: in the `.ident`
   case of the `externalIdentKind` branch, before `return mkApp identCastFn …`,
   add `if let some t := expectedType? then if (← instantiateMVars t).isConstOf ``String then return mkStrLit name.toString`.
3. **Partial builders in the rule targets** — what the file uses.
   `Go.mkAssign`, `mkDefine`, `mkCompound`, `mkVarDecl` take the `GoExpr`,
   match `.var x` out, and send anything else to `Go.rejectStmt`
   (`.varDecl "" (.slice .byte)`, which `evalStmts` refuses in every state —
   Task 6 pinned that).

**Why PARTIAL and not total.** A total `GoExpr → String` extractor
(`nameOf (.var x) = x`, `nameOf _ = ""`) was tried first and is **unsound**:
`a + b = c` and `s[0] = c` both parsed to `assign "" (var "c")` — measured.
That is out-of-fragment Go silently mistranslated, which the spec forbids.
Returning `List GoStmt` is what makes the bad case expressible as a refusal.
`Tests/Rejection.lean` mutation-tests this: making `mkAssign` total again
fails three named guards.

### Sequencing must use an explicit `;`, not juxtaposition

The gofmt'd stdlib file separates statements by newlines, so the natural rule
is `a b <==> a ++ b`. **It makes the EXPRESSION grammar ambiguous and is
unusable.** `1 - 2 ^ 3` gets a second reading (`1 - 2`, then unary `^ 3`) and
elaboration dies with "no elaborator found for external syntax of kind
'choice'". 37 guards in `Tests/GrammarExpr.lean` break, Review Focus 1's among
them. Structural, not a precedence accident: identical at every
`stmtLevel`/`seqLevel` pair tried (0/−1, 0/−2, 1/−1, 2/−1, 0/−3, 0/−5, 0/−10,
13/−1). A newline atom is not available (`invalid atom`).

So the rule is `a ";" b`. All of `Tests/GrammarExpr.lean` passes again.

### Precedence: statements at the BOTTOM of the ladder

`ExternalEquivalenceOptions.precedence` is an `Int`, so levels may be
negative. `stmtLevel = 0`, `seqLevel = -1`, pinned exactly by three
constraints (full derivation above `Go.Precedence.stmtLevel`):

- `stmtLevel ≤ 0`, or an operand slot cannot take a whole expression
  (statements at 14 demand 75; the loosest expression rule supplies 64, and
  `a = q ^ r` fails).
- `stmtLevel ≥ 0`, because the `for` init slot is delimited and takes the flat
  60, refusing a node below it.
- `seqLevel < 0`, or the sequencing rule fills `"var" x "byte"`'s middle slot
  and `var v byte` mis-parses.

### Four constraints on the input text

The first three are deviations from the stdlib text; the fourth is a limit on
what can be embedded at all. All four bind Task 9.

1. **Semicolons, as SEPARATORS.** A `;` goes between consecutive statements at
   the same nesting level — never before a closing `}`, never after the final
   statement. See the controller ruling below, which is the normalization
   Task 9 applies.
2. **Tabs.** Lean's tokeniser refuses a tab inside a string literal it parses
   ("tabs are not allowed; please configure your editor to expand them"), and
   the stdlib file indents with tabs. Pinned in `Tests/Rejection.lean`.
3. **`ConstantTimeByteEq(v, 0)` is inlined**, since `GoExpr` has no call
   constructor. Task 6's `compareBody` made the same substitution.
4. **A loop body holds exactly one statement and cannot be empty.** Ordinary
   Go that this grammar does not parse; see the section of its own below. It
   costs this slice nothing but it constrains what Task 9 can embed.

### CONTROLLER RULING: the Task 9 input normalization

Task 9's input is the stdlib source under a normalization of **exactly two
steps**:

- insert `;` as a **separator** between consecutive statements at the same
  nesting level — never before a closing `}`, never after the final
  statement;
- expand tabs.

Conditions: the normalization must be **checked-in code that is applied**,
not a hand transcription, and the **sha256 check stays against the ORIGINAL
stdlib file**.

**The justification is NOT "this is Go's own lexer rule".** An earlier
version of this ruling said that, and it is wrong. Go's automatic semicolon
insertion puts a semicolon at every statement end, INCLUDING the last in a
block, and this grammar rejects exactly those positions. Measured:

| text | result |
|---|---|
| `a = b; c = d;` (trailing) | `some (unexpected end of input)` |
| `for i := 0; i < n; i++ { v = q; }` (before `}`) | `some (expected '}')` |
| `if a < b { return int(0); }` (before `}`) | `some (expected '}')` |

A normalizer written to "apply Go's ASI" would fail on every block in the
file. All three are pinned as refusals in `Tests/Rejection.lean` so the
mistake cannot be made silently.

**The real justification is that both forms are legal Go and mean the same
thing**, verified with a Go toolchain (go1.27.3) rather than argued:

```
$ go build ./...   # separator-form ConstantTimeCompare body
BUILD: clean
$ go vet ./...
VET: clean
$ go test ./...    # differential, 6 input pairs vs the stdlib form
ok  	gochk	0.244s
$ gofmt -d a.go    # emits a diff REMOVING those semicolons
```

`gofmt` treating them as redundant is the same fact from the other side: they
are surplus punctuation, not a change of meaning.

### `rejectStmt` is refused WHEN EXECUTED — `containsReject` closes the gap

An earlier draft of these notes said `rejectStmt` is "refused in every state".
That is too strong, and the difference matters. `evalStmt` refuses it only
when it REACHES it, so a `rejectStmt` in a position control never visits is
not refused at all: the program runs to a clean answer with a mistranslated
statement sitting in its AST.

Four positions measured, every one ACCEPTING:

| text | result |
|---|---|
| `for i := 0; i < len(e); i++ { a + b = c }`, `e` empty | `.ok`, no value |
| `return int(7); a + b = c` | `.ok`, `some (i64 7)` |
| a `ConstantTimeCompare` shape with `a + b = c` after the length guard, called with mismatched lengths | `.ok`, `some (i64 0)` |
| `for … { for j := 0; j <= n; j++ { a = b } }`, outer empty | `.ok`, no value |

The third is the dangerous one: a plausible answer, from a body the fragment
does not model, with nothing in the result to signal it. Note the same body
is faithful or not depending on its ARGUMENTS — with equal lengths control
does reach the bad statement and it is refused — which is why a run-time
check is the wrong instrument.

`Go.containsReject` / `containsRejectList` (`Go/StmtBuilders.lean`) is a
decidable predicate over the whole statement tree, recursing into `forCount`
bodies. It is asserted ALONGSIDE a parse rather than after running it.

**Task 9 must assert `containsReject ast = false` beside each embedded body.**
A body whose unreachable corner is out of fragment is not a faithful
embedding even where the reachable part agrees with Go. The two bodies this
slice embeds are both clean, checked in `Tests/GrammarStmt.lean`.

The predicate matches the EXACT sentinel `varDecl "" (slice byte)`, not
slice-typed declarations generally — a broader test would also flag a genuine
`var s []byte`, which the fragment refuses on its own terms and which is not
a mistranslation. Both near misses are pinned `false` so the sentinel stays
unique.

### `lake test` now runs the test files, and CI runs `lake test`

Before Task 8's fix round `Tests/` was in no lake target and CI ran only
`lake build`, so **nothing executed the rejection corpus**. Measured: a
deliberately broken `Tests/Rejection.lean` left `lake build` at exit 0 while
the file's own guards were never elaborated. A corpus nothing runs is no
evidence for spec criterion 2.

`lakefile.toml` now has a `Tests` `lean_lib` with `globs = ["Tests.+"]` and
`testDriver = "Tests"`, so `lake test` builds it and elaborates every file
under `Tests/`, running every `#guard` and `#guard_msgs`.
`.github/workflows/lean_action_ci.yml` passes `test: true` to
`leanprover/lean-action@v1`, a documented input that takes precedence over
its auto-config.

Verified by mutation: with one guard in `Tests/Rejection.lean` broken,
`lake test` exits 1 ("Some required targets logged failures: Tests.Rejection")
while `lake build` still exits 0 — which is both the proof the gate works and
a restatement of why it was needed. Restored after.

Adding a file to `Tests/` needs no lakefile edit; the glob picks it up.

### The AST matches Task 6's hand-built fixture exactly

`ConstantTimeCompare`'s full body, parsed from source text, equals
`Tests/SemanticsStmt.lean`'s `compareBody` constructor for constructor — two
independent routes (a hand transliteration and a parse) agreeing. The parse
also RUNS, reproducing Task 6's answers including Review Focus 4's empty-slice
case. `ConstantTimeCopy`'s body matches `copyBody` minus its trailing
`.retVoid`, which has no source text.

### Known limitation: a loop body holds exactly one statement

`for … { a; b }` and `for … { }` both fail to parse. The `for` body slot is
delimited (flat 60) and so refuses the sequencing node, which constraint 3
forces below 60. Not reconcilable by renumbering — the ten pairs measured are
listed above `stmtLevel`. Costs this slice nothing (both real bodies have
single-statement loops) and is pinned as a refusal in `Tests/Rejection.lean`.
A later slice needing it will want a third DSLean change.

### Other parser facts found, worth not re-deriving

- A repeated variable name on a rule's left-hand side is rejected at
  declaration, so the `for` rule cannot require its three occurrences of the
  counter to agree. `Go.mkForCount` checks them instead, mapping a near-miss
  header to `rejectStmt` — `i <= n` runs one more iteration than `forCount`
  models, so approximating it would silently disagree with Go.
- There is no `str` leaf in an external category, and an atom may not BEGIN
  with `"` (though it may contain one: `lengths")` is valid, `"subtle:` is
  not). So the `ifPanic` message is spelled as fixed atoms, and the fragment
  admits that one panic message and no other.
- A numeral atom (`"0"`) and a multi-token atom (`":= 0"`) are both
  `invalid atom`.
- Lean's identifier parser accepts a dot, so `s.field` parses as a single
  `GoExpr.var "s.field"`. Not a field selection and not usable (no binding can
  ever match), but the weakest refusal in the corpus; pinned explicitly.

### Known gap: `toExternal` does not handle numerals (affects Task 9 Step 4)

`toExternal` now works for identifiers, through the `identCast` inverse added
in Task 7. It still fails on any tree containing a numeral:

```
#eval toExternal go (Go.GoExpr.lit 1)
  → Performed no reduction! started with GoExpr.lit 1, ...
```

This is a **pre-existing upstream gap**, not a Task 7 regression — the hunk is
byte-identical to upstream:

```lean
if pat.stxNodeKind == (externalNumKind (mkIdent cat)) then
  if e.nat?.isSome || e.isRawNatLit then
    return (← PrettyPrinter.ppExpr e).pretty
  else
    continue
```

With `numberCast := GoExpr.lit` declared, a literal elaborates to
`GoExpr.lit 1` — an application, not a raw `Nat` — so the test is false, the
numeral route is skipped, and the expression falls through and fails. The
reverse direction never learned about `numberCast`, the same way it had never
learned about identifiers. The fix is the same shape as the `identCast`
inverse: recognise `numberCast <lit>` and emit the numeral. Left unpatched
because nothing in Task 7 needs it and it is Task 9 Step 4's own deliverable.

Separately: `"(" e ")"` maps to a bare `e`, so parenthesisation leaves no
trace in the AST. Even with the numeral route fixed, a round trip cannot
reproduce parentheses from source text. Task 9 Step 4's "returns the original
source string" is therefore not achievable for any body containing
parentheses — which includes `ConstantTimeByteEq`. Either loosen the criterion
to "re-parses to the same AST", or make the paren rule non-identity.

## The derived definitions (Task 9)

Each of the six functions in `constant_time.go` is now derived from the Go
source text and bridged to the hand-written transliteration. The route is:

    reference/go1.24.7/constant_time.go   (pinned, sha256-gated)
      → tools/normalize-go.py             (checked-in, APPLIED, CI-checked)
      → GoFips140Lean/Fips140/SubtleSrc.lean   (GENERATED — never hand-edited)
      → the `go` category                 (parse)
      → Go.runFn                          (run)
      → <name>_derived_eq                 (bridge to Go.Fips140.Subtle.Legacy)

### Six functions, not seven

The plan and every task brief say "the seven functions". `constant_time.go`
contains **six**. The seventh name in the plan's prose is `XORBytes`, which
lives in `xor.go`, not this file, and which the status table at the top of this
document has recorded from the start as "no — needs the aliasing story" with
Task 11 owning it. So the count in the plan is an error in the plan. Nothing is
missing from `SubtleDerived.lean`.

### The normalization is three steps, not two

The controller's ruling named two mechanical steps: tab expansion and `;` as a
separator. A **third** was needed and is in `tools/normalize-go.py` as step
(b): **dedent**, removing the common leading indentation.

It is forced by the parser, not a convenience. **Any leading whitespace at
input position 0 is a syntax error, in BOTH the statement and the expression
category.** Measured, everything else held fixed:

| input | result |
|---|---|
| `"a := b;\n    c = d"` | parses |
| `"    a := b;\n    c = d"` | `Syntax error in input: some (expected token)` |
| `" a := b"` | same error |
| `"\na := b"` | same error |
| `" a + b"` (expression category) | same error |
| `"a := b "` (TRAILING whitespace) | **parses** |

So interior and trailing whitespace are fine and leading whitespace is not.
Every body in the pinned file except the three one-liners is indented by a tab,
so without this step five of six functions fail to parse. The step is
whitespace-only and the grammar is otherwise whitespace-insensitive
(`Tests/GrammarStmt.lean` pins that), so it cannot change a tree — but it is an
addition to the ruling and is recorded as one rather than folded into "tab
expansion".

### The separator rule, restated

`;` goes BETWEEN consecutive statements at the same nesting level — never
before a closing `}`, never after a block's final statement. `insert_separators`
in the normalizer implements exactly that, recursing into each compound
statement's block so nesting is handled by one rule at every level. It is **not
Go's ASI**, which terminates every statement including the last in a block;
this grammar rejects precisely that, and Task 8 measured all three positions.

The sha256 gate is on the ORIGINAL pinned file and is never recomputed over a
normalized form, so normalizing cannot launder a source change past it. Both
halves were verified by tampering: a hand edit to the generated file makes
`--check` print a diff and exit 1, and an appended comment in the pinned source
makes it report the sha mismatch and refuse to re-baseline.

### `GoSrc` is the audit anchor, so it really is the bytes

`GoSrc` is **every byte between a function's outermost braces** — the newline
after `{`, the tab indentation, and the indentation before `}` all included.
It is the only artefact in the development that advertises byte-exactness
against the global constraint "Go source text embedded in Lean must be
byte-identical to the stdlib file", so it has to be what a reviewer would take
it for.

**Fix round 1 corrected this.** `extract_body` used to end with

```python
if body.startswith("\n"): body = body[1:]
if body.endswith("\n"):   body = body[:-1]
if "\n" not in body:      body = body.strip()
```

which made the advertised byte-exactness **false for all six functions**, not
the three first reported:

| function | true bytes | was stored |
|---|---|---|
| `byteEq` | `'\n\treturn int((uint32(x^y) - 1) >> 31)\n'` | `'return int((uint32(x^y) - 1) >> 31)'` |
| `eq` | `'\n\treturn int((uint64(uint32(x^y)) - 1) >> 63)\n'` | `'return int((uint64(uint32(x^y)) - 1) >> 63)'` |
| `select` | `' return ^(v-1)&x | (v-1)&y '` | `'return ^(v-1)&x | (v-1)&y'` |
| `compare`, `copy`, `lessOrEq` | leading `\n`, trailing `\n` | both dropped |

Worse, it removed **the very tab that the dedent step exists to remove**, which
made `Tests/Derived.lean`'s `byteEqGoSrc = byteEqSrc` and `eqGoSrc = eqSrc`
**tautologies that asserted nothing** — they compared a string with itself. The
accompanying comment called `byteEq` and `eq` "one-line bodies", which is
false: both are `func … {` / tab / `return …` / `}` across three lines.
`ConstantTimeSelect` is the only genuine one-liner in the file.

The padding is now removed by `trim_padding`, a **named step inside
`mechanical`** where it is visible, and `extract_body` strips nothing.
`GoSrc ≠ Src` holds for all six, which the generated file now `#guard`s per
function and `Tests/Derived.lean` restates with the per-body reason. Verified
surgical: of the 24 generated definitions, exactly the six `GoSrc` strings
changed and all 18 `Src`/`Fragment`/`Ast` definitions are byte-identical to
before. Not a soundness defect — `Src`, `Fragment`, `Ast` and the sha256 gate
were all correct throughout — but the one artefact claiming byte-exactness was
not delivering it.

Mutation E (reintroduce the strip, rebuild) now fails three generated guards
and takes `lake test` to exit 1, so the claim is machine-enforced rather than
documented.

### What the normalizer REFUSES

`insert_separators` works on whole LINES and understands neither Go comments
nor raw (backquoted) strings, so `check_fragment_safe` **refuses** any body
containing `//`, `/*` or a backtick. Measured on the normalizer before the
guard existed:

```
mechanical("\ta := b // why\n\tc = d")
  -> 'a := b // why;\nc = d'            -- `;` INSIDE a line comment
mechanical("\ts := `line1\n    line2`\n\tc = d")
  -> 's := `line1;\nline2`;\nc = d'     -- `;` INJECTED INTO a raw string
mechanical("\ta := b /* why */\n\tc = d")
  -> 'a := b /* why;\nmore */;\nc = d'
```

The comment cases fail loudly at the grammar today — no rule matches `//`.
**The raw-string case does not:** it changes a string's VALUE and the result
still parses, which is a silent miscompile, the one outcome this project's spec
forbids. `constant_time.go` reaches none of these, but `xor.go` is a different
file and Task 11 processes it, so this is an explicit refusal now rather than a
silent miscompile later. The fix, when a body needs one, is to give
`insert_separators` a real Go scanner — not to relax the guard.

### Three strings per function, and the only function that deviates

`SubtleSrc.lean` carries `GoSrc` (byte-exact), `Src` (mechanically normalized)
and `Fragment` (after the per-function rewrites), and `#guard`s which functions
have `Fragment = Src`. **Five of six do.**

`ConstantTimeCompare` alone needs two rewrites, and neither is mechanical:

* **`inline-call`** — `ConstantTimeByteEq(v, 0)` becomes its own body, because
  `GoExpr` has no call constructor. Task 6's `compareBody` fixture made the
  identical substitution. **Discharged in Lean, not asserted:** `tail_eq`
  proves the inlined tail computes `Legacy.constantTimeByteEq acc 0`, so if the
  substituted body were wrong the compare bridge would not close. Checked by
  mutation — changing the inlined shift from 31 to 30 breaks `tail_eq` and
  `compare_derived_eq_of_size`.
* **`typed-zero`** — `return 0` becomes `return int(0)`, because an untyped
  constant has no type under the leaf-determined typing rule and `evalStmts`
  refuses `.ret (.lit 0)`. Task 8 pinned both the parse and the refusal.

### `toExternal` cannot round-trip, and the controller's ruling replaced Step 4

The brief's Step 4 asked for `toExternal go <ast> = <src>`. It is not
achievable. **Three independent causes**, the first two already diagnosed in
"DSLean changes Task 7 needed" above and the third found in this task:

1. **The numeral gap.** With `numberCast := GoExpr.lit` declared, a literal
   elaborates to `GoExpr.lit 1` — an application, not a raw `Nat` — so
   `toExternal`'s numeral test (`e.nat?.isSome || e.isRawNatLit`) is false, the
   numeral route is skipped, and the term falls through and fails. Re-measured
   in this task: `toExternal go (GoExpr.bin .add (.var "a") (.var "b"))` gives
   `"a + b"`, while the same tree with `.lit 1` in place of `.var "b"` gives
   `Performed no reduction!`. **Every real body contains a numeral**, so this
   alone is fatal. A pre-existing upstream gap, byte-identical to upstream, not
   a local regression; the fix would be the same shape as the `identCast`
   inverse.
2. **The identity paren rule.** `"(" e ")" <==> e` leaves parenthesisation with
   no trace in the AST, so exact source text cannot be reproduced even with the
   numeral route fixed.
3. **Statement lists fail regardless of numerals.** New here:
   `toExternal go ([GoStmt.assign "a" (.var "b")] : List GoStmt)` also gives
   `Performed no reduction!`, with no numeral anywhere in the tree. The
   statement rules target the partial BUILDERS (`Go.mkAssign` and friends,
   `Go/StmtBuilders.lean`) rather than `GoStmt` constructors, and the reverse
   direction cannot invert a function application. So the print direction is
   unavailable for the statement fragment as a whole, not merely for trees
   containing literals.

Causes 1 and 3 are reportable upstream, **alongside the two Task 7 patches that
look like upstream bugs** (the commented-out `prec + options.precedence` line,
and the delimited-slot floor). Cause 2 is a design choice in this grammar, not
a bug.

**The replacement, which is what is implemented:**

(a) An explicit EXACT-AST assertion per function — six `#guard`s in
`Tests/Derived.lean` against spelled-out constructor trees, plus
`compareAst_eq` and `copyAst_eq` as theorems in `SubtleDerived.lean` because
the bridge proofs need them as rewrites. Two further guards check the generated
text parses to the SAME trees as Task 8's hand-typed text and Task 6's
hand-built fixtures, so the normalizer did not quietly move what the earlier
tasks pinned.

(b) `containsRejectList <ast> = false` for all six. **Load-bearing, not
belt-and-braces:** Task 8 established that `containsReject` is opt-in and that
out-of-fragment Go in an unreachable position — dead code after a `return`, a
zero-iteration loop body — is otherwise ACCEPTED and runs to a clean, plausible
answer. Without these six assertions Task 8's fix buys nothing.
`Tests/Derived.lean` also checks the predicate is not vacuous, by finding a
refusal planted in a zero-iteration loop body.

(c) The differential KAT (Task 10) carries the Go-versus-model evidence.

**What is lost, stated plainly rather than papered over.** The print-direction
check would have caught **a rule that parses correctly and is non-injective** —
two different Go texts mapping to one AST. Nothing in (a), (b) or (c) catches
that. An exact-AST assertion fixes the tree the parser produces and says
nothing about whether some other source text produces the same tree; the KAT
compares the model against Go on the ONE text that was embedded. **The
evidence here is not equivalent to what Step 4 asked for, it is weaker in that
specific way.** The identity paren rule (cause 2) is itself an instance:
`(a)` and `a` are two texts with one tree, and nothing in this task would
notice.

### How the bridge statements are shaped, given that `Store` has no `DecidableEq`

`Go.Store` holds `arrays : Nat → Array UInt8` (the Task 4 decision that makes
aliasing observable), so it has neither `DecidableEq` nor `Repr`, and the
brief's Step 1 suggestion of `decide` cannot even be stated against one. Task 6
hit this and restated its guards through projections; the same move is used
here, decided before the statements were written rather than after they failed.

* The five value-returning functions go through `valOf`, which projects the
  returned `Option GoValue` and discards the store.
* `ConstantTimeCopy` returns nothing — its whole effect is the write through
  `x` — so `copy_derived_eq` goes through `arrOf`, which projects ONE backing
  array by index. An `Array UInt8` does have `DecidableEq`.

`decide` is used nowhere in the file. The four scalar bridges close by `rfl`,
because `runFn` on a fully-applied parse is a closed computation. The two loop
bridges take an induction.

The problem reappears INSIDE one proof and is handled there rather than in a
statement: `cpyStep_eq`'s updated store is a lambda, so the final step is
`funext` on `Store.arrays` under `Store.mk.injEq`.

### The `2^63` hypothesis on the two loop bridges is real

`compare_derived_eq` and `copy_derived_eq` both carry `x.size < 2^63`. **Not
slack a better proof would remove.** Go's loop counter here is an `int`, i.e.
`int64` on a 64-bit target, so `forCount` binds it as `GoValue.i64`. At
`k = 2^63` the counter's `Int64.ofNat k` is negative, and `countOf` returns
`none` on a negative signed count by a deliberate Task 5 decision — so `x[i]`
is refused and the model answers `.error .typeError` rather than indexing.

So the model and the transliteration **genuinely disagree** for an array of
2^63 or more bytes, and the hypothesis is where that is written down. It is
unreachable in fact (2^63 bytes is 8 exabytes, and `Array.size` is bounded by
`USize`), but dropping it would make the theorem false, not tidier. The same
bound appears on `guard_ne`, for the companion reason that two distinct `Nat`s
can collide under `Int64.ofNat` past 2^63.

### Why the transliterations moved to `Legacy` rather than being deleted

Task 10 makes the derived definitions authoritative. Deleting the
transliterations at that point — or letting a derived definition take one of
their names — would turn every bridge theorem into `rfl` and destroy the
evidence it carries, **by a rename rather than by a decision**. So the six
hand-written definitions are in `Go.Fips140.Subtle.Legacy` and every bridge
names `Legacy.*` explicitly. An `export` keeps the unqualified names working,
so the specs in `Subtle.lean`, the AUTO-GENERATED `SubtleKAT.lean` and the
axiom gate's theorem list are untouched by the move. (Regenerating the KAT
needs a go1.24.7 toolchain, which this machine does not have — it runs
go1.27.3 — so not editing it was a constraint and not a preference.)

### Mutation testing: four mutations, all caught

Each was applied, built, and reverted.

| mutation | caught by |
|---|---|
| A. `Legacy.constantTimeSelect` re-associated as C would (`&` looser than `|`) | `constantTimeSelect_one`/`_zero` in `Subtle.lean` |
| B. `Legacy.constantTimeCopy`'s two masks swapped | `copy_derived_eq` **and** `copy_kat` |
| C. the `inline-call` rewrite emitting `>> 30` instead of `>> 31` | `tail_eq` and `compare_derived_eq_of_size` |
| D. `&` given `cmpLevel` in `Go/Grammar.lean`, i.e. C's precedence | **`select_derived_eq`**, plus the compare and copy bridges |

D is the one worth naming: **Review Focus 1 now has a guard at the strongest
point in the development.** `Tests/GrammarExpr.lean` checks that
`^(v-1)&x | (v-1)&y` PARSES to the intended tree; `select_derived_eq` checks
that the parsed tree COMPUTES what the reviewed transliteration computes, for
all `v x y`. A precedence error that happened to produce a well-formed tree
would survive the first and not the second.

### What each function cost

| function | bridge | proof |
|---|---|---|
| `ConstantTimeByteEq` | `byteEq_derived_eq` | `rfl` |
| `ConstantTimeEq` | `eq_derived_eq` | `rfl` |
| `ConstantTimeSelect` | `select_derived_eq` | `rfl` |
| `ConstantTimeLessOrEq` | `lessOrEq_derived_eq` | `rfl` |
| `ConstantTimeCompare` | `compare_derived_eq` | induction over `iterate`, then `foldFrom → zipWith/foldl` |
| `ConstantTimeCopy` | `copy_derived_eq` | induction over `iterate` generalised over the ARRAY, then `partialCopy → Array.ofFn` pointwise |

The four scalar ones were free: `runFn` on a closed parse computes, and `rfl`
sees it. The two loop ones were the task's actual work.

**`ConstantTimeCopy` was the one that fought back**, in three places:

1. **The array changes every iteration**, so `iterate_cpy` has to generalise
   over `a` as well as the index — unlike `iterate_acc`, where only the
   accumulator moves. The slice LENGTH stays fixed, because `assignIdx` writes
   contents and not headers, which is the same asymmetry `loopBoundSafe` relies
   on to accept a `len` bound next to an `assignIdx` body.
2. **`Array.ofFn` makes `rw` fail with "motive is not type correct"** every
   time, because `getElem`'s in-bounds proof mentions the term being rewritten.
   The fix was to state both element lemmas (`partialCopy_get?`,
   `legacyCopy_get?`) through `getElem?`, which carries no proof obligation,
   and close the array equality with `Array.ext_getElem?`. Three attempts via
   `getElem`, `Array.ext` and `Array.ext'` all failed on this before the
   `getElem?` route worked.
3. **The store is a function**, so `cpyStep_eq` ends in `funext`.

The mask polarity was checked and not reasoned about: `mask_polarity` pins
`(xm 1, ym 1, xm 0, ym 0) = (0, 255, 255, 0)`, which is what makes `v = 1`
copy `y` into `x` — opposite to what the names suggest, and the thing three of
Task 6's own expectations had backwards.

**The aliasing case is deliberately NOT bridged.** `twoStore` puts `x` in
array 0 and `y` in array 1, so they do not alias. The hand-written
`constantTimeCopy` is only a faithful model in that case (its own FAITHFULNESS
CAVEAT), so a bridge over aliased slices would be comparing the derived
definition against something already known to be wrong. That case is treated
in `Fips140/SubtleDerived.lean`'s section "Review Focus 5: ALIASING, over the
STORE MODEL" (headline: `copy_alias_self`, and the measured disagreement
`copy_alias_backward_cascades`).

`copy_panics_of_ne` has no counterpart on the hand-written side at all: that
definition takes the length equality as a dependent argument, so it has no
behaviour on a mismatch to compare against. The derived definition does — it
panics, with the Go source's own message — and that asymmetry is the point:
the model says what `ConstantTimeCopy` DOES on a length mismatch rather than
assuming the case away.

## Task 10 — loop-to-fold, and what "authoritative" could actually mean

### `forCount_eq_foldl` is in `Go/Loop.lean`, not `Go/Semantics.lean`

The brief's file list says to modify `Go/Semantics.lean`. A **Task 7 ruling
froze that file**, so the theorem lives in a new `GoFips140Lean/Go/Loop.lean`
and `Semantics.lean` is byte-for-byte untouched (`git diff --stat` on it is
empty).

Nothing was lost by not touching it, and that is the vindication of the Task 6
design rather than a workaround. `Go.iterate` is already defined OUTSIDE the
mutual block with `step` as a parameter — chosen then "to make exactly this
induction possible" — so the proof needed no new definition in `Semantics.lean`
and no change to `forCount`. `forCount_iterate` closes the identification of
the loop's closure with `loopStep` by `rfl`.

### The statement, and the hypothesis it does NOT carry

```lean
theorem forCount_eq_foldl (st : State) (i : String) (bound : GoExpr)
    (body : List GoStmt) (bv : GoValue) (n : Nat)
    (hsafe : loopBoundSafe i bound body = true)
    (hbv : evalExpr st bound = some bv) (hn : loopBound bv = some n) :
    evalStmt st (.forCount i bound body)
      = (List.range n).foldl (stepFold (loopStep i body))
          (.ok (st, .fallthrough))
```

Three hypotheses, and all three are `forCount`'s **own** rule rather than
proof convenience: without `loopBoundSafe` the loop is refused outright, and
without the bound evaluating to an `int` iteration count it is
`.error .typeError`. In either case there is no loop left to equate to a fold.

**It carries NO `< 2 ^ 63` bound, unlike Task 9's two loop bridges, and that
is a real difference and not an oversight.** Those bridges relate the counter
back to a `Nat` index — `countOf` refuses a negative signed count,
`Int64.ofNat (2 ^ 63)` is negative, so `x[i]` is refused past that point and
the model and the transliteration genuinely disagree there. This theorem never
reads the counter. `Int64.ofNat k` appears inside `loopStep` on **both sides**
of the equation, identically, so whatever a body does with a wrapped counter it
does the same way in the loop and in the fold. Adding the bound would state a
restriction the proof does not need.

`iterate_eq_foldl`, the induction underneath, is **axiom-free** — nothing
assumed about `step` at all. The `forCount` forms pick up `Classical.choice`
on the way out, from the `ite`/`dite` lemmas.

### The fold SHORT-CIRCUITS, because a Go body can `return` or panic

`stepFold` is the combining function, and it stops on both of `iterate`'s own
stops: once the accumulator is `.error p` or `.ok (st, .returned v)`, every
later index is a no-op. Both are proved absorbing (`foldl_stepFold_error`,
`foldl_stepFold_returned`), so the short-circuit **matches** `iterate`'s early
exit rather than merely resembling it.

Folding a plain `State → State` transformer instead would have been a strictly
weaker claim that silently excluded every body with a `return` in it.
`forCount_pure_eq_foldl` is that plain-`List.foldl` reading — no `Except`, no
`Flow` — stated for return-free, panic-free bodies, **relative to a state
invariant**. See the fix-round-1 entry below: the first version of it quantified
purity over all states and was unsatisfiable for every real body, this sentence
included a false claim about the embedded loops, and both are now corrected.

### Three near-misses that do NOT close, so the statement is load-bearing

Checked by construction, not asserted (the probes are in `Tests/Loop.lean` and
the task report):

| wrong version | what goes wrong |
|---|---|
| `List.range (n+1)` instead of `List.range n` | visits one index too many; a body returning at index 4 of a 4-iteration loop returns 99 where the real loop falls through |
| a `stepFold` that ignores `.returned` | runs past the `return`, ends in `fallthrough`, and **loses the returned value** |
| a step without `scopeOut` | leaks `i` and the body's own `define`s out of the loop: three copies of `i` left behind after three iterations |

### CONTROLLER RULING HELD: "make the derived definitions authoritative" is not a rename

The brief's Step 3 says to "make the bodies in `Subtle.lean` the derived ones".
**Taken literally that is impossible, for two independent reasons, and the
`Legacy` arrangement was left exactly as Task 9 built it.**

1. **The ruling.** Task 9 put the transliterations in
   `Go.Fips140.Subtle.Legacy` with an `export` precisely so that a derived
   definition could not take a transliteration's name — every
   `<name>_derived_eq` bridge would collapse to `rfl` and the evidence it
   carries would be destroyed by a rename rather than by a decision.

2. **A hard type obstruction on top of it.** The derived definitions do not
   have the transliterations' types and cannot be given them:

   | transliteration | derived |
   |---|---|
   | `constantTimeByteEq : uint8 → uint8 → int` | `byteEqDerived : UInt8 → UInt8 → Option GoValue` |
   | `constantTimeCopy : int → slice byte → (y : slice byte) → x.size = y.size → slice byte` | `copyDerived : Int64 → Array UInt8 → Array UInt8 → Option (Array UInt8)` |

   The `Option` is not removable: `runFn` can refuse (`.typeError`) or panic
   (`.msg`), and the whole point of the staged design is that those outcomes
   are reported rather than fabricated away. So substituting would change every
   spec statement's text — and Step 3's own wording forbids that ("keeping
   every existing spec statement textually unchanged").

**So what re-pointing actually remained, and was done:** what makes a
definition authoritative is not whose name it wears but what the project's
**evidence** is attached to. After Task 9 the differential KAT — the only
evidence tying anything here to the real Go implementation — still ran against
`Legacy.*` alone. Task 10 attaches it to the derived definitions as well, so
every KAT vector now constrains **both** routes. Nothing renamed, nothing
deleted, no spec statement changed by a character.

### The derived-side KAT: four direct, two chained, and why

| function | how the derived side is checked | cost |
|---|---|---|
| `ConstantTimeByteEq`, `ConstantTimeEq`, `ConstantTimeSelect`, `ConstantTimeLessOrEq` | `decide` runs the **evaluator over the parsed Go AST** on every vector; the transliteration is not on the path at all | ~3s for all four |
| `ConstantTimeCompare`, `ConstantTimeCopy` | chained: `derived = Legacy` (the bridge, by induction) with `Legacy = Go's answer` (the KAT) | the bridge route is instant |

The chain is weaker than direct computation and it is reported as such. The
reason is measured, not guessed: `decide` on `compareDerived` over the 120
compare vectors runs the loop evaluator symbolically and **did not finish in
nine minutes at `maxHeartbeats 0`**, where the whole library builds in under a
minute. Both bridges' side conditions are discharged **on the vectors** by
`decide` (`cmpVec_bounded`, `cpyVec_ok`) rather than assumed, and
`cpyVec_ok` is also what discharges `copyKat`'s own `dite`.

`select_derived_kat` is worth singling out: those vectors came from the stdlib
function, so **Review Focus 1 is now checked against real Go answers** and not
only against the hand-written tree in `select_derived_eq`. A grammar that
associated `^(v-1)&x | (v-1)&y` as C or Lean would fail in both places.

### The KAT was regenerated against go1.24.7, and the vectors did not move

The device has **go1.27.3**, whose `constant_time.go` is a different file
(sha256 `00dedee2…` vs the pinned `2ff54c8b…`), so running `tools/gen-kat.sh`
there would have silently re-baselined the vectors against the wrong source.
It was regenerated in a go1.24.7 sandbox instead, against the real stdlib
package, with `KAT_SRC_SHA` taken from that toolchain's own file — which came
out as `2ff54c8bc9a2c9279df784a255a64d32d298c16d714deedd0457726487fa7aed`, the
pinned value.

Result: **byte-identical**, sha256
`f004d7658bfa27ac3bf8ed246968be14c0f054de8b9165e316cd7af14f7bfd04` before and
after. The generator's `math/rand` seed is fixed at 20261028 and the
implementation did not change between the pinned file and itself, so this is
the expected outcome and it is now a measured one rather than an assumption.
`TestByteEqExhaustive` also passed, which is Go/Lean agreement on all 65536
`ConstantTimeByteEq` pairs.

### The KAT is still LIVE against the derived definitions

Step 5's mutation test, re-run after the definitions changed shape:

* **Mutation A** — `ConstantTimeCompare(#[], #[])` expected value `1 → 0` in
  `SubtleKAT.lean`. `lake build` **fails**: "Tactic `decide` proved that the
  proposition … is false". Restored; sha256 back to
  `f004d765…`.
* **Mutation B** — `ConstantTimeSelect(0, MinInt64, -1)` expected `-1 → 0`.
  `lake build` **fails** at `select_kat`.
* **Mutation C** — the same corrupted select vector, isolated so the derived
  side is actually reached (in-tree, `SubtleKAT.lean` fails first and masks
  it). `select_derived_kat`'s predicate evaluates to `false` on the mutated
  list and `true` on the real one. **The derived-side KAT is live, not
  accidentally vacuous.**

### FIX ROUND 1: the companion theorem's hypothesis was unsatisfiable

**`forCount_eq_foldl` survived review; its companion did not.** The reviewer
verified the centrepiece independently — hypotheses are exactly `forCount`'s own
three, `iterate_eq_foldl` and `iterate_eq_foldl_range` depend on no axioms, the
`rfl` identification in `forCount_iterate` closes the drift hole, and both
short-circuits are proved absorbing rather than assumed. Success criterion 3 was
never at risk. The defect was confined to the plain-`foldl` companion, and it is
worth recording in full because **the wrong version looks exactly like the right
one**.

#### What was wrong

`forCount_pure_eq_foldl` asked for

```lean
hpure : ∀ k s, loopStep i body k s = .ok (f k s, .fallthrough)
```

quantified over **all** states. Three places — the theorem's own section header,
this file, and the task report — claimed it was "stated for the return-free,
panic-free bodies where it actually holds, which is what both embedded loop
bodies are".

**That is false for both bodies, and for every other real one.** Step either in
a state with no `x`/`y` bindings and the index lookup fails:

```lean
loopStep "i" accBody 0 ⟨[], _⟩ = .error .typeError   -- by rfl
loopStep "i" cpyBody 0 ⟨[], _⟩ = .error .typeError   -- by rfl
```

so no total `f : Nat → State → State` exists. Only a body total in every state
— the empty body — could have discharged it. A theorem with an unsatisfiable
hypothesis constrains nothing, and one advertised as the literal reading of a
success criterion had better constrain something.

Worse, `Tests/Loop.lean`'s `compare_pure_fold` was an instance of that
hypothesis, **placed as the check that ruled vacuity out**, under a header that
set out to exclude exactly this failure mode. The report's §8 suggestion that
"each caller supplies its own `accStep_eq`-style lemma" could not have worked
either: `accStep_eq` is stated at `accEnv x y acc`, never for all states, which
is precisely the information the `∀ s` form was pretending not to need.

#### The fix: purity RELATIVE to an invariant

`forCount_pure_eq_foldl` now takes

```lean
(P : State → Prop) (hP : P st)
(hpure : ∀ j s, j < n → P s →
  loopStep i body j s = .ok (f j s, .fallthrough) ∧ P (f j s))
```

— purity where the loop actually runs, which needs the two things the `∀ s`
version threw away: a **state predicate the step preserves**, and an **index
bound**, because `x[i]` is in range only for `i < x.size`.

`Fips140/SubtleDerived.lean` now carries a **real instance** for
`ConstantTimeCompare`:

| name | role |
|---|---|
| `accT` | the loop body as a total `Nat → State → State` |
| `AccShape x y s` | `∃ acc, s = ⟨accEnv x y acc, twoStore x y⟩` — the invariant `accStep_eq` preserves |
| `accT_accEnv` | on an `accEnv`-shaped state, `accT` is `accStep`'s effect |
| `accT_pure` | **the discharge** — `accStep_eq` gives purity and invariant preservation at once |
| `compare_pure_fold` | the instance: `forCount` = `List.foldl` over `List.range x.size`, **nothing left assumed** beyond the two side conditions the existing loop bridges already carry |

Non-vacuity is checked three ways over the same 3-byte case: the loop, the
wrapped fold and the **plain** fold all reach `v = 7`. If they disagreed, one of
them would be about a different loop.

#### The two impossibilities are now CHECKED, not commented

`no_total_f_accBody` and `no_total_f_cpyBody` prove the `∀ s` form
unsatisfiable for both embedded bodies. They are theorems rather than prose
precisely because the original error was a confident comment, so a regression to
the `∀ s` form now fails a proof rather than reading plausibly.

#### Why these live in the LIBRARY and not in `Tests/`

They were drafted in `Tests/Loop.lean` and moved to
`Fips140/SubtleDerived.lean`, because **`tools/check-axioms.sh` builds
`.build/AxiomCheck.lean` with `import GoFips140Lean` alone**. A theorem under
`Tests/` is invisible to the gate, so its axiom footprint is checked by nobody —
and the whole point of this round was that an unchecked claim had gone wrong.
Putting them where the gate can see them was the consistent move. `Tests/Loop.lean`
now exercises the library's versions rather than re-proving them, so there is no
second copy to drift.

#### `hn` already IMPLIES the `< 2 ^ 63` bound

The reviewer also proved something stronger than the original argument for the
absent arithmetic hypothesis. `loopBound_lt` is now in the development:

```lean
theorem loopBound_lt : ∀ (bv : GoValue) (n : Nat), loopBound bv = some n → n < 2 ^ 63
```

`loopBound` goes through `Int64.toInt`, whose range is `[-2^63, 2^63)`, with the
negative case clamped to `0`. So `forCount_eq_foldl`'s `hn` carries the bound
already: a `< 2 ^ 63` hypothesis there would be **redundant**, not merely
unused, which is a better reason to leave it out than "the proof does not read
the counter". This does **not** make Task 9's bridges' bounds redundant — theirs
are on `x.size`, an `Array` size with no `loopBound` in sight, and they feed
`count_i`, which does read the counter back.

#### Also corrected

* The file header and `forCount_eq_foldl`'s docstring said the theorem "carries
  exactly the two side conditions" while listing three. Now says three.
* The task report's Mutation C was described as "the derived side, isolated"
  when it perturbs the **vector list**, i.e. the predicate's sensitivity to
  expected values. The genuine derived-side perturbation — corrupting the Go
  **source text** and re-deriving through `fromExternal go … → runFn` — is the
  one the reviewer ran, and the report now attributes it correctly rather than
  claiming the stronger check.

#### Recorded, not fixed

`forCount_eq_foldl` is used by nothing in `GoFips140Lean/`, so its liveness
rests on `Tests/Loop.lean` and on the `compare_pure_fold` instance. The
controller judged that acceptable for a criterion-3 deliverable rather than
refactoring the existing loop bridges onto it mid-plan.
