# go-fips140-lean

A Lean 4 embedding of Go's FIPS 140 `crypto/internal/fips140/subtle` package,
with machine-checked functional-correctness theorems about it.

Six functions are modelled from the Go source text (`ConstantTimeByteEq`, `Eq`,
`Select`, `LessOrEq`, `Compare`, `Copy`) and agree, by proof, with an
independent hand-written model; both are checked against the real standard
library by a differential known-answer test. `XORBytes` is **declared, not
modelled**: only its contract is stated. The theorems are about functional
correctness only; constant-time behaviour is out of scope.

The front end also reads the 323 functions of the coverage
roadmap's Phase 1 (fiat field arithmetic, `nistec`, `edwards25519`, `bigmod`,
the hashes and more) from pinned go1.24.7 source: every body parses into a
Go-shaped syntax tree that matches `go/parser`'s. That is syntax only: apart
from the `subtle` functions above, none of them has a meaning or a theorem
yet.

The Go version of record is **go1.24.7**. The pinned source this project models
is in `reference/go1.24.7/`, and the derivation reads only that. Two things
need a live go1.24.7 toolchain: regenerating the KAT vectors (`tools/gen-kat.sh`,
which refuses any other stdlib by sha) and the bodies oracle
(`tools/oracle-check.sh bodies GOROOT`, see "The Go oracles"). The AST oracle
needs only a Go on `PATH`.

Lean 4.35.0 (`lean-toolchain`), core only, no Mathlib.

## Where to read

- `NOTES.md` is the place to start: what is covered, what is not, what is
  derived versus hand-written versus declared, and the trusted surface.
  Read "Status" and "What this does not cover" before relying on anything.
- `reference/go1.24.7/` holds the pinned Go source and its sha256s.
- `tools/check-axioms.sh` is the axiom gate (see below).
- `docs/design/` holds the design spec and the implementation plan.

## Build, test, check

    lake build                                # the library, DSLean, and what they depend on
    lake test                                 # elaborates Tests/ (its #guards are the tests)
    python3 tools/normalize-go.py --check     # the generated Go source text is current
    python3 tools/normalize-go.py --selftest  # the normalizer's scanner
    python3 tools/normalize-go.py --check-scope tools/phase1-set.tsv
                                              # the manifest is the Phase 1 set
    tools/check-axioms.sh                     # the axiom gate

`lake build` does not run the tests; `lake test` does. CI runs all of these
(`.github/workflows/lean_action_ci.yml`).

The axiom gate prints the axiom footprint of every named theorem and fails if any
depends on something outside `propext`, `Classical.choice` and `Quot.sound`, or
on `sorry`. The one exception is a native-code axiom (`bv_decide`,
`native_decide`) on a theorem listed by name in `ALLOW_NATIVE`; such a theorem
rests on Lean's compiler as well as its kernel. `ALLOW_NATIVE` is empty today.
The gate also fails if a named theorem exists that is not on its list, so the
list cannot silently go stale, and it checks the sha256 of the two trusted files
(`Go/Prelude.lean` and `Go/Semantics.lean`). Finally it counts the definitions
marked `GOFIPS: declared` (hand-written from documented behaviour, not derived
from Go; today only `XORBytes.result`) against `DECLARED_COUNT`, and fails if
any theorem's statement names one.

`tools/gen-kat.sh` regenerates the known-answer vectors. It needs a go1.24.7
toolchain with a writable GOROOT and refuses any other stdlib.

## The Go oracles

Go's toolchain never produces a derived definition. It is used only as a test
oracle, by `tools/oracle-check.sh`, which compares what the project computes
with what `go/parser` sees. Exit 0 is agreement, 1 is a disagreement (or a
refusal), 2 is that the check could not run.

    tools/oracle-check.sh asts                # each parsed <name>Surface, printed by
                                              # `lake exe print-asts`, equals the AST
                                              # go/parser gives the normalized fragment,
                                              # and that fragment's AST equals the AST of
                                              # the ORIGINAL body (the normalization pass
                                              # is checked, not trusted)
    tools/oracle-check.sh mutation-asts       # proves that comparison can fail, in the
                                              # derived functions, in the fixtures and in
                                              # the originals comparison;
                                              # PRINT_ASTS_MUTATE_FN=<name> plants the
                                              # change in that function
    tools/oracle-check.sh bodies GOROOT       # the normalizer's function-body byte ranges
                                              # equal go/parser's, over the purego tree
    tools/oracle-check.sh mutation-bodies GOROOT

`asts` and `mutation-asts` read only the normalized fragments
(`tools/normalize-go.py --fragments`), so they take no GOROOT and run with any Go
on `PATH` (the version used is printed on stderr). `asts` also checks
`tools/oracle-fixtures/asts-fixtures.json`, fragments covering grammar forms
the derived functions do not use, parsed by both sides. For every manifest
function without fragment rewrites it renders the original body (byte-exact
from the pinned file, carried by `--fragments`) and the normalized fragment
with go/parser, each in the function's real signature, and requires the two to
be equal; this checks comment stripping, `;` insertion, dedent and slash-minus
spacing against Go's own reading. A function with any other rewrite would be
skipped and named; none is today. A function whose only rewrite is
`const-len` (the fiat encoders `Bytes` and `bytes`, whose array length is a
package constant written as its number) is compared too, with the pinned
file's integer constants resolved, so every original is compared (0
skipped). `bodies` and
`mutation-bodies` read the real standard library and need a go1.24.7 GOROOT.

The manifest (`tools/manifest.toml`) holds exactly the Phase 1 function set
the inventory computes (`tools/fips-inventory/run.sh`), plus the Phase 0
derivation `ConstantTimeCopy`; `python3 tools/normalize-go.py --check-scope
tools/phase1-set.tsv` checks that, and CI re-runs the inventory on go1.24.7
and compares its set with the committed `tools/phase1-set.tsv`. Every
manifest function parses; the 36 Phase 1 functions that also translate are
translations of the syntax only (see `NOTES.md`).

### The s-expression format

Both sides of `asts` print the Go-shaped surface tree the grammar parses into
(`GoFips140Lean/Go/Surface.lean`), one line per function:
`<GoName> TAB (stmt ...)`. Names, operators and strings are JSON-quoted;
operators are Go's own spellings; a conversion is a call, as go/parser reads
it. For example `return int((uint32(x^y) - 1) >> 31)` prints as

    ((ret ((call (ident "int") ((binop ">>" (binop "-" (call (ident "uint32")
      ((binop "^" (ident "x") (ident "y")))) (lit 1)) (lit 31)))))))

(on one line). Statements are `(vardecl "x" type)`, `(define ("x" ...) (e ...))`,
`(assign (e ...) (e ...))`, `(compound "op=" e e)`, `(incdec e "++")`,
`(expr e)`, `(ifreturn c (e ...))`, `(ifpanic c "msg")`,
`(forcount "i" bound (stmt ...))` and `(ret (e ...))`;
the full grammar is in the header of `GoFips140Lean/Go/Sexp.lean`. `Go.lower`
(`GoFips140Lean/Go/Lower.lean`) then translates the surface tree onto the
evaluated forms each derived `<name>Ast` holds.

## Licence

`DSLean/` is vendored from TWISTED-lean under CC BY 4.0; see
`DSLean/LICENSE.md`.
