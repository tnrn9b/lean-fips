# Deriving the Go embedding from source with DSLean

Date: 2026-10-28
Status: implemented, with four controller amendments (below). The body of
this document is the design AS APPROVED and has not been rewritten; where it
disagrees with the amendments, the amendments and `NOTES.md` are what shipped.

## Amendments

Recorded after implementation. Each is a controller ruling made when the design
met the code, and each names the `NOTES.md` section that gives the measurements.

1. **`Legacy` is retained as a second route.** Success criterion 1 says no
   embedding definition in `Fips140/` is written by hand. Six hand
   transliterations do ship, in namespace `Legacy`, on purpose: the derived
   definitions are authoritative, and every bridge theorem proves a derived
   definition equal to the `Legacy` one, so deleting or renaming the
   transliterations would turn each bridge into `rfl` and discard the evidence
   it carries. Beyond them, `XORBytes.result` is a hand-written, DECLARED
   definition (marked `-- GOFIPS`), not derived. See "Why the transliterations
   moved to `Legacy` rather than being deleted" and "CONTROLLER RULING HELD:
   'make the derived definitions authoritative' is not a rename".
2. **`XORBytes` is declared, not modelled.** Success criterion 5 says its
   exclusion is "resolved rather than documented". Its aliasing half IS
   resolved (by measurement, over the store model). The `XORBytes` half is
   documented at length and explicitly NOT resolved: the body is outside the
   fragment four times over, so there is no derived definition and no theorem
   says it does anything. See "`XORBytes` is declared, not modelled" and
   "`XORBytes`: the assessment behind 'declared, not modelled'".
3. **The round-trip test is replaced.** `toExternal` cannot invert the
   statement rules, so "Round-trip" under Testing was not delivered. It is
   replaced by an exact-AST assertion per function, a rejection corpus, and the
   differential KAT. This is weaker in one stated way: it cannot catch a rule
   that parses correctly but non-injectively. See "`toExternal` cannot
   round-trip, and the controller's ruling replaced Step 4".
4. **Native tactics are allowed for theorems listed by name (Decision 2,
   2026-10-29).** This design's statements that the proofs reduce to the
   standard axioms, that the axiom gate runs with an empty allowlist, and (in the
   plan) that `GoFips140Lean/` has no `bv_decide`, describe the tree as shipped,
   not a standing rule. `bv_decide` and `native_decide` are now allowed for a
   theorem listed in `ALLOW_NATIVE` in `tools/check-axioms.sh`. Such a theorem
   rests on Lean's compiler as well as its kernel, which is why it must be
   named. `ALLOW_NATIVE` stays empty in Phase 0. The gate also now counts
   definitions marked `GOFIPS: declared` against `DECLARED_COUNT` (1, for
   `XORBytes.result`) and fails if a theorem names one. See
   `2026-10-29-phase0-foundations-design.md`, "Decision 2 in the documents" and
   "Declared definitions are counted", and `NOTES.md`, "The axiom story".

## Why

`go-fips140-lean` verifies Go code from `crypto/internal/fips140` in Lean. The
proofs are in good shape: every theorem reduces to the standard axioms, the
axiom gate runs with an empty allowlist, and a differential KAT checks the
model against the real stdlib implementation.

The weak link is the embedding itself. Each Lean definition is a hand
transliteration of one Go function, and the only evidence that it is faithful
is that a human compared the two by eye, backed by sampled test vectors. That
is seven independent opportunities to be wrong, and it grows linearly with
every package added.

This design replaces hand transliteration with derivation from the Go source
text, using DSLean.

### Success criteria

1. No *embedding* definition in `Fips140/` is written by hand; each function's
   body is derived from the verbatim Go source of the function it models.
   Specifications, lemmas and proofs remain hand-written — they are claims
   about the model, not the model itself. *(See Amendment 1: `Legacy` ships
   by ruling.)*
2. Go outside the declared fragment is **rejected**, not silently
   mistranslated.
3. The loop→fold correspondence is a proved theorem, not a declared rule.
4. The existing specs, KAT and axiom gate continue to pass against the
   derived definitions.
5. `ConstantTimeCopy`'s aliasing caveat and `XORBytes`' exclusion are resolved
   rather than documented. *(See Amendment 2: only the aliasing half
   was resolved.)*

### Constraints

- Lean 4.35.0. DSLean is vendored from TWISTED-lean, which is on 4.33.0.
- DSLean imports `Qq.Macro` and `Mathlib.Data.Real.Basic`. The latter is only
  for a definition of the reals and should be trimmable; the build is
  currently 8 jobs and keeping Mathlib out is worth some effort.
- DSLean is CC BY 4.0 (Rowney, Ahuja, Avigad, Welleck, FMCAD 2026;
  doi:10.5281/zenodo.22145618). Attribution must be preserved on the vendored
  copy, as TWISTED-lean does.
- Go toolchain is not available on the development machine; it lives in the
  environment that runs `tools/gen-kat.sh`.

### Out of scope

Timing and constant-time behaviour. These are properties of emitted machine
code, not of Go source, and the Go compiler rewrites that freely between
releases. Nothing in this design speaks to them.

## Approach

Considered three options:

1. **Direct derivation.** One grammar mapping Go concrete syntax straight to
   the semantic functions. Smallest machinery, but the loop→fold step becomes
   a declared rule and is therefore trusted by fiat.
2. **Staged lowering.** Selected. DSLean maps text to a Go AST; an ordinary
   Lean function gives that AST its semantics.
3. **Expression-only derivation.** Derive the five expression-bodied
   functions, hand-write the two with loops. Rejected: leaves the weakest
   functions hand-written.

Approach 2 was chosen because it achieves the same coverage as 1 while moving
everything semantic out of the trusted table and into provable Lean. It costs
a small operational semantics for the Go fragment, which is reusable across
every subsequent package.

Note this partially revises the original shallow-embedding decision. The AST
layer is a deep embedding. The shallow result survives: `evalStmt` applied to
a parsed function reduces to the same pure Lean function we have today, and
the existing specs and KAT apply to that reduct unchanged.

## Architecture

```
GoFips140Lean/
  Go/
    Syntax.lean      GoExpr / GoStmt / GoType inductives — the AST
    Grammar.lean     `external go where ...` — DSLean rule table, text → AST
    Value.lean       GoValue, environment, slice store
    Semantics.lean   evalExpr / evalStmt — operational semantics
    Prelude.lean     (exists) Go operator & conversion meanings
    Idioms.lean      (exists) branch-free idiom lemmas
    Decide.lean      (exists) kernel-checked decision procedures
  Fips140/
    Subtle.lean      derived definitions + specs
    SubtleKAT.lean   (exists) generated vectors
DSLean/              vendored, ported 4.33 → 4.35
```

`Prelude.lean` changes role. It stops being the vocabulary used for hand
translation and becomes the operator semantics that `Semantics.lean` calls.
The rules and their empirical justification are unchanged; they gain a single
consumer instead of being spread across every definition.

## Data flow and trusted surface

```
Go source text (hash-pinned to the stdlib)
  │   DSLean grammar          ← TRUSTED, purely syntactic
  ▼
GoStmt AST
  │   evalStmt                ← ordinary Lean; this IS the definition
  ▼
semantic function
  │   loop-reduces-to-fold    ← PROVED
  ▼
pure shallow function
  │
  ▼
specs (Subtle.lean) + differential KAT (SubtleKAT.lean)
```

Trusted after this change:

1. The DSLean grammar rules — a syntactic correspondence between Go concrete
   syntax and AST constructors, reviewable one rule at a time.
2. The Go operator and conversion meanings in `Prelude.lean`, already pinned
   empirically against the real toolchain.
3. That the pasted Go text is the stdlib text — machine-checkable against the
   sha256 the KAT generator already records.

No longer trusted: the per-function transliterations, and the loop→fold step.

## The fragment

Expressions: integer literals; identifiers; unary `^` and `-`; binary
`^ & | &^ + - * << >>`; comparisons; conversions `T(e)` for the integer types;
indexing `x[i]`; `len(x)`; `min(a, b)`.

Statements: `var v T`; `v := e`; `v = e`; compound `|=` and `^=`;
`if cond { return e }`; `if cond { panic(s) }`; the counted loop
`for i := 0; i < len(x); i++ { … }`; `return e` and bare `return`.

Rejected, and tested to be rejected: `go`, channels, `select`, `defer`,
`range`, closures, interfaces, method calls, multi-value returns, pointer
arithmetic, `unsafe`, variadics.

### Untyped constants

Go's untyped constants have no type until context supplies one, and a grammar
cannot do type inference. The fragment is therefore restricted to code where
every expression's type is fixed by its leaves and its declared types, and
`evalExpr` is partial — it returns `Option GoValue` and fails when types do
not line up.

`constant_time.go` satisfies this. Whether `bigmod` does is unknown and should
be checked before committing to it as the next slice.

## Panics and aliasing

`evalStmt` returns `Except GoPanic State`. `ConstantTimeCopy`'s length-mismatch
panic becomes modelled behaviour rather than, as today, a dependent
precondition that quietly changes the function.

Slices need identity, not just contents, so a slice value is
`{ base, off, len }` into a `Store` rather than a bare `Array UInt8`. This
buys three things:

- `alias.InexactOverlap` becomes definable instead of prose in a docstring.
- `XORBytes` becomes expressible at all.
- The faithfulness caveat in `constantTimeCopy` becomes a hypothesis that is
  either discharged or visible.

Keep the store model as small as possible. Do not generalise it until a second
package demands it.

## Testing

- **Differential KAT.** Unchanged in form, regenerated against the derived
  definitions. Remains mutation-tested in both directions.
- **Round-trip.** For the bijective subset, `toExternal` of a parsed function
  returns the original source text. *(Not delivered; replaced. See Amendment 3.)*
- **Rejection corpus.** Out-of-fragment Go snippets that must fail to parse.
  This is what enforces success criterion 2; without it that criterion is an
  intention rather than a property.
- **Axiom gate.** Extended to the new theorems, allowlist stays empty.
  *(Allowlist-stays-empty held at ship time; see Amendment 4.)*

## Remaining specs

These get easier under this design and are part of the work:

- `ConstantTimeLessOrEq` — carry the documented-domain hypothesis
  (0 ≤ x, y ≤ 2^31−1) explicitly; needs a width-31 analogue of
  `sub_one_shiftRight_63`. Outside that domain the Go function genuinely
  disagrees with `≤` (`le(MinInt32, 0) = 0`), so the hypothesis is real and
  must not be dropped.
- `ConstantTimeCompare` — induction showing a fold of ORs of XORs is zero
  exactly when the lists agree elementwise, then reuse
  `constantTimeByteEq_spec`.
- `ConstantTimeCopy` — a statement about the store, with aliasing explicit.
- `XORBytes` — newly expressible; spec plus its two panic conditions.

## Risks and fallback

The gating unknown is whether `fromExternal` elaborates into a user-defined
inductive type on 4.35 with the Real import trimmed. The DSLean examples
produce `Prop` and numeric terms; producing structured AST values is the thing
this design depends on and is unverified.

Implementation therefore begins with a feasibility gate on exactly that
question, before any grammar or semantics work. If it fails, the fallback is
Approach 1 for the expression-bodied functions with loops hand-written — and
that is a decision to bring back for review, not to take unilaterally.

Secondary risks:

- The 4.33 → 4.35 port may be more than cosmetic. DSLean was already carried
  from 4.27 to 4.33 once, so there is precedent, and `-- TWISTED` markers show
  where local changes were needed.
- Trimming `Mathlib.Data.Real.Basic` may not be clean. If Mathlib must come
  back, the build goes from 8 jobs to ~3100. That is a cost, not a blocker.
- The store model is the part most likely to grow beyond its brief.
