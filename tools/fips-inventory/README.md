# fips-inventory

Measures how much of `crypto/internal/fips140` the embedding's Go fragment can
express, function by function, and reproduces the figures in the FIPS-140
coverage roadmap.

```
tools/fips-inventory/run.sh /path/to/go1.24.7    # GOROOT of the version of record
```

It needs a **go1.24.7** toolchain and `python3`. The script identifies the tree by its
`VERSION` line (exactly `go1.24.7`) and the same two sha256 pins as
`tools/gen-kat.sh`, and refuses any other tree. A newer Go on
`PATH` is not enough: go1.27.3's `constant_time.go` differs from the pin.

## What it does

1. Lists the `purego` build of every package for linux/amd64 (`go list -tags
   purego`), minus the `checktest` helper. That build contains no assembly.
2. `main.go` walks each file with `go/parser` and records, per function, the
   constructs it uses. References to package-level declarations are resolved
   through Go's scope resolution, not by name.
3. `globals.go` records package-level variables, constants and tables.
4. `blockers.py` maps each function to the categories of features the
   evaluated fragment lacks, and separately to the body constructs the grammar
   cannot parse. `report.py` prints the functions that fit the evaluated
   fragment, how many fit today (their bodies parse), how many need each
   category, coverage after each phase, and the phase in which each package
   becomes complete.

Output goes to `out/` (git-ignored): `purego-files.txt`, `inv.json`,
`purego.json`, `globals.tsv`.

## Keep the fragment current

`blockers.py` answers two questions separately. Its categories say what the
evaluated fragment (`GoFips140Lean/Go/Syntax.lean`, `Go/Semantics.lean`) gives
no meaning to yet; the phases and the Phase 1 set are computed from them, and
CI checks the committed `tools/phase1-set.tsv` against a fresh run. Its parse
gaps are a hand-kept copy of what `Go/Grammar.lean` parses, and give the
report's "fit today". When the grammar grows, update the parse gaps, or the
report will understate what parses; the docstring records how closely the copy
agreed with the real grammar when it was last measured.

## Limits

The figures are upper bounds. They are syntactic and per function: a function
counts as representable when the language can express it, not when anything is
proved about it. They ignore the call graph: `sha256.block` is representable
in Phase 1 but calls `blockGeneric`, which needs Phase 2. The category
boundaries are a judgement.

This is a measurement tool. It is not part of the trusted base, and the axiom
gate checks nothing it prints.
