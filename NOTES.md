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

`-- GOFIPS` changes to the library: **five**, one from Task 3 and four from
Task 7. The Task 3 one is in `DSLean/ExternalToLean/Elaboration.lean`; the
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
needed four `-- GOFIPS` changes. Each was found by measurement, each is
load-bearing (verified by reverting it and watching a specific guard in
`Tests/GrammarExpr.lean` fail), and none changes behaviour for a DSL that does
not opt in.

### 1. Argument precedences now track `options.precedence`

`DSLean/ExternalToLean/Parsing.lean`, in `addPrecedences`. Upstream ships the
line `let prec := prec + options.precedence` **commented out**, so a rule's own
node precedence moves with `(precedence := k)` (line ~126,
`let prec := 60 + options.precedence`) while its ARGUMENT precedences stay
pinned at 60/61. Only two levels are then reachable: any node above 61 clears
every other node's hardcoded right-argument requirement, so a looser operator
gets absorbed as the right operand of a tighter one.

Go's expression grammar has five binary levels, so two is not enough. The
measured failure is exactly Review Focus item 1: with the line commented out,
`^(v-1)&x | (v-1)&y` parses as `^((v-1) & (x | ((v-1)&y)))` — a single `bnot`
at the root instead of an `or`, which is a different function and would have
been a silently wrong model. Uncommenting the line gives the standard
precedence-climbing encoding (60+k left, 61+k right) that the
`ExternalEquivalenceOptions.precedence` field plainly exists for.

Note the levels in `Go/Grammar.lean` are spaced by TWO, not one. A rule at `k`
accepts a right operand at `k+1`, so adjacent levels one apart still let a
looser operator through.

### 2. A delimited argument accepts any expression

Same file and function. A `cat` with an atom immediately before it AND an atom
immediately after it is in a bracketed position: the subscript of
`s "[" i "]"`, an argument of `"min" "(" a "," b ")"`. It is delimited on both
sides, so it needs no precedence protection and should take an expression at
precedence 0, exactly as Lean's own `"(" term ")"` does.

Upstream recognises this case only through `startsWithAtom && hasSeparators`,
which tests the whole pattern and so misses any pattern whose FIRST element is
a cat — that is, every infix and every postfix rule. Consequence measured: with
the index rule at `(precedence := 12)`, its subscript demanded precedence 73,
so `s[1]` and `s[(1 - 1)]` parsed but `s[1 - 1]` failed with
`Syntax error in input: some (expected ']')`. Go requires no such parenthesis.

Lowering the index rule's own precedence is NOT a fix: at precedence 0 the
subscript parses, but `^s[1]` then parses as `(^s)[1]` and `s[0] ^ s[1]` fails
outright. The rule has to bind tightly while its subscript binds loosely, which
is what this change expresses.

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

### Negative literals: `-T(n)`, never `T(-n)`

Go has no negative literal — `int_lit` is unsigned and `-5` is a unary
expression — so the grammar maps `-e` to `GoExpr.neg e` and nothing else. That
is the faithful map, and combined with Task 5's literal-coercion rule it means
the two spellings behave very differently, one of them silently:

| text | parses to | evaluates to |
|---|---|---|
| `-int32(5)` | `neg (conv .int32 (lit 5))` | `-5` |
| `int32(-5)` | `conv .int32 (neg (lit 5))` | **`none`** |
| `-int32(2147483648)` | `neg (conv .int32 (lit 2147483648))` | **`none`** |
| `int32(-int64(2147483648))` | `conv .int32 (neg (conv .int64 (lit …)))` | `-2147483648` |
| `-int64(9223372036854775807) - int64(1)` | `bin .sub (neg …) (conv …)` | `int64` minimum |

`T(-n)` fails because the inner `neg` has no sibling to type its literal, so
the literal stays untyped (Review Focus 3: fail, do not default). `-T(n)` fails
at a signed type's MINIMUM because `|min|` is one past the type's maximum and
`coerceLit` rejects it before the negation applies. The minimum is still
reachable, through a wider intermediate, as the last two rows show.

Every row above is pinned in `Tests/GrammarExpr.lean` by EVALUATING the parse,
not merely by parsing it. That is deliberate: a grammar that emits a shape
which parses into a well-formed `GoExpr` and then evaluates to `none` is the
failure mode worth hunting, because the AST looks fine on inspection and only
turns into `none` downstream in Task 9.

`constant_time.go` contains no negative literal at all — every `-` in it is
binary — so nothing in the current slice depends on the awkward spellings. They
are pinned so a later slice that needs one finds the rule written down.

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
