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
4. `blockers.py` maps each function to the categories of features the current
   fragment lacks. `report.py` prints the functions that fit today, how many
   need each category, coverage after each phase, and the phase in which each
   package becomes complete.

Output goes to `out/` (git-ignored): `purego-files.txt`, `inv.json`,
`purego.json`, `globals.tsv`.

## Keep the fragment current

`blockers.py` holds a hand-kept copy of what `GoFips140Lean/Go/Syntax.lean` and
`Go/Grammar.lean` accept. When the grammar grows, update it there, or the
report will understate coverage.

## Limits

The figures are upper bounds. They are syntactic and per function: a function
counts as representable when the language can express it, not when anything is
proved about it. They ignore the call graph: `sha256.block` is representable
in Phase 1 but calls `blockGeneric`, which needs Phase 2. The category
boundaries are a judgement.

This is a measurement tool. It is not part of the trusted base, and the axiom
gate checks nothing it prints.
