# Phase 1, piece 1: grammar and front end

Date: 2026-10-29
Status: implemented on `sdd/phase1-grammar-frontend`, with the amendments at
the end of this document.

## Why

Phase 1 of the FIPS-140 Coverage Roadmap brings the embedding from 9 of the
800 functions in the `purego` build of `crypto/internal/fips140` (go1.24.7)
to 323, and from 21 to 13,909 body lines. Its gate is one fiat curve's Add,
Sub, Mul, Square and Select, with the generated code beneath them, proved
against arithmetic modulo p.

Phase 1 is split into five pieces, each with its own design, plan and
implementation:

1. **Grammar and front end** (this document): every Phase 1 function parses,
   and Go's parser agrees on its syntax tree.
2. **Semantics and model**: arrays and structs with value semantics, pointer
   aliasing, many-function programs with calls, multiple results, named
   results, package constants and initialisation, and a zero divisor
   panicking. Changes `Go/Semantics.lean` through the sha-pin ceremony.
3. **`math/bits` and `byteorder`**, derived from pinned go1.24.7 source.
4. **The generic Montgomery proof**: word-by-word Montgomery multiplication,
   parametric in the number of limbs (Decision 3 of the Phase 0 design).
   Independent of 1 to 3.
5. **The gate curve**: one fiat curve's functions derived and tied to piece 4
   by symbolic evaluation.

Order: 1, 2, 3, 5, with 4 alongside.

Piece 1 is syntax only. It gives no meaning to any new construct.

## Constraints

Carried from Phase 0 unchanged: Lean 4.35.0; Mathlib-free; the version of
record is go1.24.7 and the target is its `purego` build for linux/amd64; Go's
toolchain never produces a derived definition and appears only as a test
oracle (Decision 1); native tactics are allowed only for theorems listed in
`ALLOW_NATIVE` (Decision 2); `Go/Prelude.lean` and `Go/Semantics.lean` change
only through the sha-pin ceremony; refuse loudly, with no path that skips a
function and continues.

Specific to this piece: neither pinned file changes, so neither pin moves.

## Architecture

```
reference/go1.24.7/<pkg>/*.go --(sha in manifest)--> normalize-go.py --> <Pkg>Src.lean
      |                                                  | (separators from goscan tokens)
      |                                                  v
      |                                     DSLean grammar `external go`
      |                                                  v
      |                                     Go.Surface syntax tree  <== must match == go-oracle asts
      |                                                  v
      |                                     lower : Surface -> Except Refusal (List GoStmt)
      |                                                  v
      '--> go-oracle bodies (unchanged)        today's GoStmt / GoExpr --> Semantics.lean (unchanged)
```

### The surface tree

`GoFips140Lean/Go/Surface.lean` defines a syntax tree for the subset of Go
that Phase 1 needs, shaped like Go's own:

- expressions: identifiers; selectors `x.f`; calls of any arity, including
  zero; index; unary `^`, `-`, `!`; binary operators including `&&` and
  `||`, and `/` and `%`; conversions; composite literals (positional,
  keyed with identifier or index keys, nested, with elided inner types,
  trailing commas allowed); `&e`; integer literals in any base;
- statements: assignment and `:=` with any number of targets and values;
  compound assignment; `x++` and `x--`; call statements; `var x T`; `if`
  with no init and no else; the counted `for` with a body of any number of
  statements; `return` with any number of results, and a bare `return`;
- types: named types, `[N]T`, `*T`, `[]T`, and the existing basic types.

Anything outside this subset has no grammar rule and fails to parse.

### The translation

`GoFips140Lean/Go/Lower.lean` defines `lower`, a total function from the
surface tree to today's `GoStmt`/`GoExpr`, returning a refusal that names the
construct for anything today's forms cannot express. It is defined one
constructor at a time and kept small.

A derived definition is the translation of the parse. For the six `subtle`
functions, `lower` must produce exactly their current trees, shown by
`decide` or `rfl` in theorems listed in the gate. This keeps Phase 0's exit
criterion 1 true and leaves the path into `Go/Semantics.lean` unchanged.

Piece 2 widens today's tree, the translation and `Go/Semantics.lean`
together, under one pin ceremony.

### The grammar

`GoFips140Lean/Go/Grammar.lean` is retargeted at the surface tree and rebuilt
from the rebuild lists in the three spike notes
(`docs/design/spikes/2026-10-29-*.md`), under review, not merged from the
spike branches. DSLean changes, each a recorded `-- GOFIPS` change:

1. **Sequencing nested to the right**, so elaboration depth does not grow
   with statement count. This removes the need to raise `elabExternal`'s
   depth cap of 1000 and keeps its early loop diagnostic. If DSLean cannot
   express it, the fallback is the raised cap, with its cost recorded: a
   looping specification recurses up to the new cap before the diagnostic.
2. **Forbidden-token scopes**: header slots of `if` and `for` are parsed with
   `{` forbidden, and the restriction is lifted only inside a bracket pair
   (`(…)`, `[…]`, `{…}`, including `,`-separated slots within one), not in
   every slot with an atom on each side.
3. **The block-body slot**: a `"{" x "}"` slot parses as
   `atomic(x:0 lookahead("}")) <|> x:60`, keeping the fallback. The argument
   that no previously accepted tree changes is re-derived against the final
   rule set, because spike (c)'s lower precedence rungs and spike (b)'s brace
   rules both break the argument spike (a) relied on.
4. **Numerals**: decoded with Go's rules, through `Syntax.decodeNatLitVal?`
   or its equivalent: hex, octal (`0o17` and the legacy `017`, both 15), and
   binary, with underscores.

Grammar fixes the spikes identified, each with a test:

- `_` is accepted only as an assignment target;
- `(T){}` is refused, as go/parser refuses it;
- a dotted name is a selector, never one identifier;
- a Go keyword cannot head a composite literal.

### The front end

- **Separators from tokens.** `normalize-go.py`'s `insert_separators` places
  statement separators from `goscan`'s token stream, using Go's own
  semicolon rule (`nl_before`, `ends_stmt`), instead of line by line. This
  is the change Amendment 7 of the Phase 0 design deferred. Amendments 8
  and 9 (octal literals, dotted names) are resolved by the grammar fixes
  above.
- **The manifest** grows to every file that holds a Phase 1 function, each
  pinned by sha256 under `reference/go1.24.7/`, with its functions listed.
- **Generated output** is split per package, one `<Pkg>Src.lean` each, so no
  single generated file grows unbounded.
- **The oracle.** `tools/go-oracle`'s `asts` mode maps every surface
  construct to the shared s-expression format, and the Lean printer
  (`Go/Sexp.lean`) prints the surface tree in the same format. Anything
  outside the mapping exits non-zero, naming the construct and position.

## Scope: which functions

`tools/fips-inventory` already places each function in a phase. A new mode
prints the Phase 1 set as data (file, receiver, name). A check fails unless
the manifest lists exactly that set: no Phase 1 function missing, none
extra. The count is read from the scanner, not written down; today it is
323.

## Checking

Every Phase 1 function must:

1. agree with go/parser on its body bytes (the existing bodies oracle, now
   over every Phase 1 file);
2. parse through `fromExternal go` into the surface tree;
3. print the same s-expression as `go-oracle asts`;
4. either translate, or be refused with the reason recorded for it in a
   refusal table of `(function, reason)`. In this piece only the six
   `subtle` functions are expected to translate. Any change to the table's
   outcome, in either direction, fails the build.

## Error handling

The normalizer, the grammar, the oracle and the translation each refuse
loudly, naming the file, function and offset or construct, on: a pinned
file whose sha256 differs from the manifest; an unterminated comment, string
or rune; a raw string in a manifest body; a separator that cannot be placed;
a manifest function absent from its file; a parse failure; a construct
outside the oracle's mapping; a disagreement between the oracle and the Lean
printer; and a refusal not recorded in the table.

`tools/oracle-check.sh` keeps its convention: exit 1 for a disagreement or a
refusal, exit 2 when a check cannot run.

## Testing

- Grammar tests in `Tests/` for each new construct, including the precedence
  cases measured in the spikes.
- `Tests/Rejection.lean`: the spikes' re-pinned guards, rebuilt; a guard for
  each fix above; and guards that forms outside the Phase 1 subset still
  fail to parse, including a newline-separated body, an empty body and a
  trailing separator.
- `normalize-go.py --selftest` cases for token-based separators: multi-line
  composite literals, a line ending in `,` or `+`, and comments between
  statements.
- The six translation equalities, and a test of the refusal table.
- `mutation-asts` extended so the planted change can land in a function
  outside `subtle`.
- The bodies oracle over the larger file set, in CI under go1.24.7.

## Time and size

The spike measured `p521Mul` at about 2.5 s on the development Mac. CI's
`lake build` of all generated sources must finish within 15 minutes on the
CI runner. A per-function elaboration timing table is recorded in
`NOTES.md`, so a slow function is visible rather than averaged away.

## Trusted surface and gate

- `Go/Semantics.lean` and `Go/Prelude.lean` keep their pins.
- `lower` is on the derivation path and is therefore trusted. The six
  equalities pin its effect on every function proved today.
- The theorem list grows only by the six translation equalities, each listed
  by name. `ALLOW_NATIVE` stays empty and the declared count stays 1.
- Every DSLean change is a recorded `-- GOFIPS` change, described in
  `NOTES.md`. New modules are covered by the gate's module check.

## Stop condition

A Phase 1 function that no reasonable rule can parse, or whose oracle
disagreement cannot be resolved, is recorded as a finding and moved out of
the Phase 1 set by an explicit, recorded edit. It is never dropped silently.
If more than a handful do, the piece stops and the scope is revisited.

## Exit criteria

1. The manifest matches the inventory's Phase 1 set exactly, and every file
   is sha-pinned.
2. Every Phase 1 function passes the bodies oracle, parses, and matches
   `go-oracle asts`, in CI.
3. Every Phase 1 function translates or is refused with its recorded reason.
   The six `subtle` functions translate to their existing trees.
4. Every Phase 0 check still passes: the six syntax trees are unchanged; the
   gate passes with `ALLOW_NATIVE` empty, a declared count of 1 and the pins
   unmoved; `lake build` is warning-free; `lake test`, `--check` and
   `--selftest` pass.
5. The CI time budget is met and the timing table is recorded.
6. Every item on the three spike notes' rebuild lists is done or explicitly
   assigned to a later piece, with a reason.
7. The `017`, dotted-name, `_` and `(T){}` defects are fixed, each with a
   test.

## Out of scope

Any meaning for the new constructs and any change to `Go/Semantics.lean`
(piece 2); deriving `math/bits` and `byteorder` (piece 3); every proof
(pieces 4 and 5); syntax beyond Phase 1, such as slicing, `switch`, `else`,
`range`, strings and errors (Phase 2); pinning files that hold no Phase 1
function.

## Amendments

Recorded after implementation. Each is a decision made where this design was
silent or met the code, with its reason. `NOTES.md` gives the commands and
measurements, in "DSLean changes Phase 1 needed", "The Phase 1 function set
and its files" and "Phase 1, piece 1: build time, breadth and rebuild
accounting".

Decisions taken where the design was silent:

1. **Bodies only.** The grammar parses function bodies, as before.
   Signatures and package-level declarations (constant tables, initialised
   globals) are not parsed in this piece: they carry types and
   initialisation order, which belong with piece 2's model.
2. **Conversions are calls.** The surface tree has no conversion node:
   `uint32(x)` parses as a call of the identifier `uint32`, as go/parser
   reads it. `lower` turns a one-argument call of one of the seven basic type
   names into `GoExpr.conv`, and recognises `len` and `min` the same way. So
   one call rule serves calls, builtins and conversions, and those names stay
   ordinary identifiers, as they are in Go.
3. **The two fragment rewrites stay.** `ConstantTimeCompare`'s `inline-call`
   and `typed-zero` rewrites remain, because the evaluated tree still has no
   call. Piece 2 removes them.
4. **Reference layout.** New pinned files live under
   `reference/go1.24.7/<package path below crypto/internal/fips140>/<file>.go`.
   The two files pinned before this piece keep their flat paths.
5. **`if` forms.** The inventory places `else`, an `if` init and a general
   `if` body in Phase 2. So the `if` forms stay the two the grammar had,
   `if c { return e… }` and `if c { panic(…) }`, generalised only to a
   `return` with any number of results.
6. **Grammar breadth follows the set.** A form no Phase 1 function uses may
   be dropped, and a drop is recorded. The check was made and no rule was
   dropped: each unused rule is a Phase 0 form, one the design lists, or one
   gofmt writes (the list and reasons are in `NOTES.md`).

Decisions taken during implementation that change or refine what the design
says:

7. **Separators follow Go's lexical semicolon rule.** A `;` is placed after a
   token that can end a statement when the next token starts a new line, as
   Go's lexer does, with no tracking of brackets; a `;` that would fall
   immediately before a `}` or at the end of the body is then removed,
   because the grammar takes `;` as a separator, not a terminator. Go's rule
   is lexical, and gofmt-formatted code never ends a line inside a call or
   literal with a token that ends a statement (it writes a trailing comma),
   so bracket tracking would add nothing.
8. **A Go lexical pre-scan, opt-in on `external`.** Lean's tokenizer reads
   `--` as a line comment and a slash followed by a minus as a block
   comment, so Go text such as `a--` or `a/-b` would otherwise be silently
   truncated. The pre-scan (`lexicalSyntax := "go"`) runs before Lean
   tokenizes the input: outside string and rune literals it refuses an
   unspaced slash-minus, maps Go's decrement `--` to the reserved atom
   `~-~`, and reads identifiers exactly as Lean does, refusing one that
   contains `!`, `?`, `'` or `«`, which Go identifiers never contain and
   which would let Lean absorb following text into the identifier. The
   normalizer writes `a/-b` as `a/ -b`, a spacing that changes no Go token,
   so such a body is still derivable.
9. **Sequencing depth is bounded by iterating chains, not by right-nesting.**
   Elaboration iterates over a chain of nodes of the same rule instead of
   recursing, but only when the chain is chainable: its rule binds no
   variables, is elaborated eagerly, and its nodes are not wrapped in
   metadata. Those conditions keep the result identical to the recursive
   elaboration for any DSL, including ones whose rules bind variables. The
   depth cap stays at 1000, so a looping specification still gets the early
   diagnostic; a 1,600-statement body elaborates under it.
10. **Go numeral decoding is opt-in** (`numberSyntax := "go"`). Other DSLs
    built on the same library keep the decimal reading they were written
    for; only the Go grammar asks for Go's integer-literal rules.
11. **The multi-statement block body is opt-in (`blockBody`) and set on the
    `for` rule only.** Applied to every `"{" x "}"` slot, it changed no
    accepted tree but widened what composite-literal braces parse: inputs
    such as `T{a; b}` moved from a parse failure to an elaboration failure.
    An element list is not a statement list, so the option is per rule.
12. **The scope check exempts one named function.** The manifest must hold
    exactly the inventory's Phase 1 set, with one exception named by key:
    `ConstantTimeCopy`, derived and proved before Phase 1, which the
    inventory places in Phase 2 because its panic message is a string
    literal. It is accepted only while it is translated. Removing it would
    remove a proved derivation, which the Phase 0 exit criteria forbid; any
    other difference fails.
13. **The extra translations are syntax only.** Besides the six `subtle`
    functions, 36 Phase 1 functions translate under `lower` (accessors,
    empty bodies, the fiat `SetOne`/`ToBytes`/`FromBytes` and a few more),
    and their `Ast`s are emitted, as for every function that translates.
    Since `lower` ignores types and scope, these are translations of the
    syntax only: a pointer parameter written through is read as a local
    value, a package-level name as an unbound variable. No theorem relies on
    them; the generated headers say so.
14. **The refusal table's key.** `tools/refusals.tsv` is keyed by file,
    receiver and name (the inventory's own key, since a Go name is not unique
    across packages), and records the refused construct and `lower`'s reason
    for each function.
15. **`_` is a target only.** `_` can appear as an assignment or `:=`
    target, and nowhere else: not as a value, not after `var`, not as a loop
    counter. This matches Go.
16. **Forms added while parsing every Phase 1 function.** Generic composite
    types (`T[P]{…}`), the dereference `*e`, `var` with a name list and with
    values, and the identifier `in` (a Lean keyword) were added when the
    first build of all 323 functions failed on 47 of them. Each was added
    with tests, and no function was moved out of the set.
17. **Three guards re-pinned beyond the composite spike's list.** `*b` is
    now refused at elaboration, `[]byte{1, 2}` now parses and `lower`
    refuses it, and the selector-name message changed text. Each follows
    from a form this design requires (`*T`, `[]T{…}` composites, the
    parenthesis marker that refuses `(T){}`); every input is still refused,
    and the guards record the old and the new behaviour.
