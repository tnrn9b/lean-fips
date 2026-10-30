# Phase 0: foundations for extending coverage

Date: 2026-10-29
Status: implemented on `sdd/phase0-foundations`, with the amendments at the end
of this document.

## Why

The embedding derives Lean definitions from pinned Go source, but its pipeline
reads one file and its grammar covers a fragment that expresses 9 of the 800
functions in the `purego` build of `crypto/internal/fips140` (go1.24.7). The
FIPS-140 Coverage Roadmap lays out four phases that reach all 800, preceded by
a Phase 0 that adds no coverage of its own but builds what the rest stands on.
`tools/fips-inventory/run.sh` reproduces the roadmap's figures.

This document designs Phase 0. Phases 1 to 4, and the port of published
specifications, each get their own design, plan and implementation.

## Decisions

The roadmap asks for four decisions before Phase 1. They are settled here and
bind every later phase until a later design changes them.

1. **Parser front end: grow the DSLean grammar.** Go's own toolchain stays out
   of the derivation. It may appear in CI as a test oracle (below), never as a
   step that produces a derived definition.
2. **Native axioms: `bv_decide` and `native_decide` are allowed.** Each theorem
   that carries a native axiom is still listed by name in the gate's
   `ALLOW_NATIVE`, so the set stays visible and countable. A listed theorem
   rests on Lean's compiler as well as its kernel, and the documents say so.
3. **fiat proofs: one generic proof.** Word-by-word Montgomery multiplication
   is proved correct once, parametric in the number of limbs; each unrolled
   fiat function is shown equal to its instance by symbolic evaluation. Phase
   1's evaluator must produce terms that can be matched against the algorithm.
4. **Published specifications: port, don't import.** SymCrypt's executable Lean
   specifications (SHA-3, ML-KEM, AES, AES-GCM's carry-less multiply; MIT
   licence, Lean 4.31.0) are ported without Mathlib or Aeneas, which every one
   of them imports today. Their proofs are not ported. Local changes are marked
   as DSLean's are. The port is a separate track, needed from Phase 2.

Scope rulings made in the same discussion:

- Phase 0 is the core plus three grammar spikes and the oracle (the second of
  the three shapes considered). The core alone would defer the riskiest
  questions behind Decision 1 to the phases that depend on their answers; a
  first vertical slice would pull Phase 1's features forward.
- The spikes' timing bar is 15 minutes (spike (c)).

## Constraints

Carried unchanged: Lean 4.35.0; Mathlib-free; the version of record is go1.24.7
and the target is its `purego` build for linux/amd64; `Go/Prelude.lean` and
`Go/Semantics.lean` change only through the sha-pin ceremony in
`tools/check-axioms.sh`; the theorems are about functional correctness only;
`tools/check-axioms.sh` passes, with every theorem listed and every footprint
inside `ALLOW_AXIOMS` or listed in `ALLOW_NATIVE`.

Changed by Decision 2: "no `bv_decide` in `GoFips140Lean/`" no longer holds as a
rule. Native tactics are allowed for theorems listed in `ALLOW_NATIVE`.
`ALLOW_NATIVE` stays empty in Phase 0, because nothing in Phase 0 needs it.

No grammar change made in Phase 0 is kept: grammar work happens only in the
spikes.

## Architecture

The derivation path stays as it is. Everything new either feeds it or checks
it from outside.

```
reference/go1.24.7/*.go ─┬─► normalize-go.py ──► <Pkg>Src.lean ──► DSLean grammar ──► <name>Ast ──► derived defs, bridges, KAT
   (sha in manifest)     │                              │                                   │
                         └─► go-oracle ──────────► body bytes ═════ must match ═════════════╡
                                              └──► AST s-expr ════ must match ════ Lean printer
```

### The manifest

`tools/manifest.toml` replaces the normalizer's module-level constants (`SRC`,
`OUT`, `FUNCTIONS`, `FRAGMENT_REWRITES`). One entry per pinned file:

- the path under `reference/go1.24.7/` and its sha256;
- the Go package and the generated Lean file;
- the functions to derive, in order;
- the rewrites, keyed by function, with each rewrite's name and reason.

In Phase 0 the manifest holds exactly today's content: `constant_time.go` and
`xor.go`. The normalizer reads it with Python's standard `tomllib`.

### The scanner

The normalizer's brace matcher and line-based separator rule are replaced by a
tokenizer that recognises line and block comments, interpreted and raw
strings, and rune literals. Bodies are sliced and statement separators placed
from tokens, not from lines.

- `GoSrc` stays every byte between a function's outermost braces.
- The normalized form drops comments, which removes today's refusal of any body
  containing one.
- String literals and raw strings are still refused, because the grammar cannot
  parse them. The refusal now names the token and its offset.

### The oracle

`tools/go-oracle/` is a Go program built against go1.24.7 that reads the same
pinned files with `go/parser`. It has two modes.

- **Bodies.** For every function in a set of files, it prints the key (file,
  byte offset of `func`, receiver type, name) and the byte range of the body.
  The normalizer gains a mode that prints the same records from its own
  scanner. CI runs both over every file of the `purego` build of
  `crypto/internal/fips140` and requires identical output: all 800 functions,
  not only those in the manifest.
- **ASTs.** For every manifest function, it parses the normalized fragment —
  valid Go, wrapped in the function's real signature — and prints its AST as an
  s-expression in the fragment's own constructors (`(bin xor (var x) (lit 1))`).
  A `lean_exe` target, `print-asts`, prints every `<name>Ast` in the same form.
  CI diffs the two. A construct outside the fragment makes the oracle exit
  non-zero.

The AST check parses the fragment rather than the original source because two
functions are derived from rewritten text (`inline-call`, `typed-zero`). The
rewrites keep their existing justification in Lean (`tail_eq`); the byte check
covers the original source.

CI gains an `actions/setup-go` step pinned to go1.24.7, which also provides the
GOROOT the bodies check reads. That step checks the same two sha256 pins as
`tools/gen-kat.sh` before using the tree.

## Grammar spikes

Each spike answers one question Decision 1 depends on. Its code lives on a
`spike/` branch that is never merged. Its output is a findings note committed
to `docs/design/spikes/`: feasible, feasible with a stated change, or
infeasible, with the evidence. Each is one plan task; a spike that is
inconclusive at the end of its task records that as its finding.

| Spike | Question | Probe | Pass |
| --- | --- | --- | --- |
| (a) Loop bodies | Can a fifth local DSLean change accept `for … { s1; s2 }`? Today the delimited-argument floor refuses a sequence inside braces. | Patch DSLean, then parse SHA-256's message-schedule loop and AES key expansion's loop. | Both parse to the AST the oracle reports; today's grammar tests and rejection corpus pass unchanged. |
| (b) Composite literals | Can the grammar apply Go's rule that an unparenthesized `T{…}` between `if`, `for` or `switch` and its block is read as the block? | Rules for positional and keyed literals and `&T{…}`, tested on `&Modulus{nat: n}`, `[4]uint64{…}` and both forms of the ambiguous header. | `if x == (T{}) {` parses; `if x == T{} {` is handled as Go handles it; the oracle agrees. |
| (c) Calls and multiple values | Can it parse `x6, x5 = bits.Mul64(x4, arg2[3])` — qualified calls, argument lists, comma-separated targets — fast enough for fiat? | Parse the first ~60 lines of `p256Mul`, then all 1,512 lines of `p521Mul`, timing elaboration on the development Mac. | Correct AST per the oracle, and `p521Mul` elaborates in under 15 minutes. |

The oracle's AST mode covers only today's fragment, and every spike's construct
lies outside it. Each spike therefore extends the oracle's mapping to the
constructs it adds, on its own branch; the extension is discarded with the
spike and rebuilt with the grammar change.

A successful spike's change is rebuilt properly in the phase that needs it: (b)
and (c) in Phase 1, (a) in Phase 2.

**Stop rule.** If any spike fails, Phase 0 stops and Decision 1 is revisited
with the evidence before anything else proceeds.

## Trusted surface and gate

### `Prelude.lean`, unfrozen once

Through the sha-pin ceremony:

- the stale `tools/goprobe` citation points at `tools/goprobe-shift`;
- correspondences are added for `uint` (64 bits on the target, an assumption
  of the same kind as A1), `uint16` and `bool`, and for Go's `/`
  and `%` on each integer type: truncation toward zero, and `MinInt / -1` equal
  to `MinInt` without a panic (go1.24.7 specification, Integer operators). A
  zero divisor panics; that is `Semantics.lean`'s concern, stated here;
- `tools/goprobe-shift` gains division and modulo cases and is re-run on
  go1.24.7. The header records the platforms actually probed.

The new definitions are staged for Phase 1. `Semantics.lean` uses them only when
the grammar does, so its pin does not move in Phase 0.

### Decision 2 in the documents

The gate already lists native-axiom theorems by name and recognises both
`_native.bv_decide.ax_*` and `_native.native_decide.ax_*`, so its mechanism does
not change. The policy text does, everywhere it is stated: the header of
`tools/check-axioms.sh`, `NOTES.md`, `README.md`, and the 2026-10-28 design's
constraints (as an amendment). After Phase 0, no statement that native tactics
are forbidden, or that every footprint is a subset of the three standard
axioms, survives.

### Declared definitions are counted

A new gate section requires that no theorem name a definition marked
`GOFIPS: declared`, and that the number of such definitions equal a recorded
count. The count is 1 (`XORBytes.result`). Adding one is an edit to the count.

### The general loop theorem, used

`ConstantTimeCopy`'s bridge moves onto `forCount_eq_foldl`, and the induction it
replaces (`iterate_cpy` and the `partialCopy_*` lemmas it needs only for that
purpose) is deleted. Each removed theorem leaves the gate's list by name. If the
move cannot be made cleanly, the reason is recorded as a finding for Phase 1's
evaluator, in the same form as a spike's, and the existing bridge stays.

## Error handling

The normalizer and the oracle exit non-zero, naming the file, function and byte
offset, on:

- a pinned file whose sha256 differs from the manifest;
- an unterminated comment, string or rune;
- a raw string literal in a manifest function's body, or any other token the
  grammar cannot take (interpreted string literals are passed to the grammar
  rather than refused outright; see Amendment 1);
- a manifest function absent from its file;
- any disagreement between the normalizer and the oracle.

There is no path that skips a function and continues.

## Testing

- **Bodies across the tree.** The normalizer and the oracle agree on all 800
  function bodies of the `purego` build, byte for byte.
- **Scanner corpus.** `--selftest` covers `//` inside a string, `/*` inside a raw
  string, braces in comments and runes, and each unterminated form.
- **The oracle bites.** A deliberately altered `<name>Ast` fails the AST
  comparison, and a deliberately mis-sliced body fails the byte comparison.
- **The declared count bites.** In a scratch copy, an extra declared definition
  fails the gate, and so does a theorem that names one.

## Exit criteria

Phase 0 is done when all of these hold:

1. The six `subtle` ASTs are unchanged, and `SubtleSrc.lean` is byte-identical
   apart from its header comment.
2. Body extraction matches the oracle for all 800 functions, in CI.
3. The six ASTs match the oracle, and both mutation tests pass.
4. The axiom gate passes with `ALLOW_NATIVE` empty and a declared count of 1.
   The theorem list changes only by the loop-bridge removals, each named.
5. `Prelude.lean` is re-pinned, with the go1.24.7 probe output recorded.
6. No stale statement of the old native-axiom policy remains in the repository.
7. All three spike findings are committed. A failed spike stops Phase 0.
8. `lake build` is warning-free, and `lake test`, `normalize-go.py --check` and
   `--selftest` pass.

## Out of scope

Any kept grammar change; any newly derived function; the specification port;
Phase 1's semantics (calls, pointers, aggregates, multiple values); the
derivation of `math/bits` and `byteorder`; CI on platforms other than
linux/amd64.

## Amendments

Recorded after implementation. Each is a decision made when the design met the
code, with its reason. `NOTES.md`, "The Phase 0 tooling", gives the commands
and measurements.

1. **The normalizer refuses raw strings only.** The design said a manifest
   function's body is refused if it holds a string literal of any kind. Only
   raw (backquoted) strings are refused. Interpreted string literals pass
   through to the grammar, which refuses any it cannot parse. Refusing them
   would refuse `ConstantTimeCopy`'s `panic("subtle: slices have different
   lengths")` and break exit criterion 1. A raw string was the measured
   miscompile: it can span lines, the separator pass works per line, and a `;`
   inserted inside one changes the string's value while the result still
   parses.
2. **One function finder.** `tools/goscan.py` provides `find_functions`, and
   both body extraction in the normalizer and the bodies oracle use it, so
   there is one discovery implementation rather than two that could drift.
3. **The theorem list change is one removal and one replacement.** Moving the
   loop bridge onto `forCount_eq_foldl` removes `iterate_cpy` and adds
   `foldl_cpy`. Relating the fold to `partialCopy` still needs an induction,
   so the replacement is a theorem, not a rewrite.
4. **The VERSION line is part of the toolchain check.** `tools/purego-files.sh`
   (and so `run.sh` and the bodies oracle) requires the first line of
   `$GOROOT/VERSION` to be `go1.24.7`, as well as the bytes of the two pinned
   sources. A patch release such as go1.24.13 keeps those two files
   byte-identical while other files in the tree may differ.
5. **The `asts` modes take no GOROOT.** `oracle-check.sh asts` and
   `mutation-asts` read only the normalized fragment text, so they skip the
   VERSION check and use the `go` on `PATH`, printing its version. CI runs
   them under the go1.24.7 `setup-go` step. The bodies modes read the real
   standard library and keep the full check.
6. **Spike branches may re-pin rejection guards, on conditions.** On a spike
   branch a guard in the rejection corpus may be re-pinned only if each change
   is listed with the old and the new behaviour. A construct that newly parses
   must either be refused downstream or be disclosed as not refused, with a
   rebuild item, so that a spike cannot loosen the grammar unnoticed.
7. **Statement separators are still placed per line.** The design said
   separators would be placed from tokens. They are still placed per line, in
   `insert_separators` in `tools/normalize-go.py`, with goscan used only for
   brace depth. No silent path exists. Comments are stripped, raw strings are
   refused, and a `;` inserted after a line ending in `+` or `,`, or inside a
   multi-line composite literal, makes the parse fail loudly. Moving the pass
   onto goscan's token stream, which already carries Go's own semicolon rule
   (`nl_before`, `ends_stmt`), is Phase 1 work, because multi-line literals
   first appear there.
8. **Octal literals are decoded wrongly, and this is parked.** The kept grammar
   reads octal `017` as 17; Go gives 15. This predates Phase 0 and is left for
   Phase 1. No pinned function contains an octal literal, and the AST oracle
   would catch one.
9. **Dotted names are accepted, and this is parked.** The kept grammar parses a
   dotted name (`c.f`) as one ordinary variable, and the evaluator binds it:
   `c.f := uint32(3); return c.f` gives ok 3, although Go rejects the program.
   This predates Phase 0 and is left for Phase 1, which must refuse dotted names
   or map them to selectors. No pinned function uses one, and the AST oracle
   would catch one.
10. **The Prelude change landed in two commits.** The single unfreeze of
    `Go/Prelude.lean` is commits 6e982f4 and then b92aa35, which leave the file
    at sha256 278ee307… and then 1ee57def…. Review tightened A5 and A1 after the
    first, so the pin in `check-axioms.sh` is the file hash after the second.
11. **`partialCopy_size` is kept.** No proof uses it, and none did before
    Phase 0. It stays as a stated property of `partialCopy`, because exit
    criterion 4 limits the theorem list change to the loop bridge.
