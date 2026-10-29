# Pinned reference source

This directory holds the EXACT Go source this project models, pinned so the
embedding does not depend on whatever Go toolchain happens to be installed.

    file     crypto/internal/fips140/subtle/constant_time.go
    go       go1.24.7
    sha256   2ff54c8bc9a2c9279df784a255a64d32d298c16d714deedd0457726487fa7aed

The project's Go version of record is go1.24.7. Note that constant_time.go
CHANGED between go1.24.7 and go1.27.3 (sha256 00dedee2...), so a machine with a
newer toolchain will not reproduce this file. tools/gen-kat.sh must verify the
toolchain's copy against the sha above and fail loudly on a mismatch rather than
silently re-baselining.

Derived Lean definitions are built from THIS file, normalized by the documented
separator rule (see NOTES.md), never from a live GOROOT.

## xor.go — pinned, but NOT derived

    file     crypto/internal/fips140/subtle/xor.go
    go       go1.24.7
    sha256   7ee3aa840d46884e788f1fa42fc9d276dd8272fc44f9df3f57bf6467291f13c0

Pinned by Task 11 so the `XORBytes` assessment refers to a fixed text, and for
the same reason as `constant_time.go`: this machine's GOROOT is go1.27.3 and
must not be read instead.

**This file produces NO derived Lean definition, by decision rather than by
omission.** `XORBytes`' body is outside the declared fragment four times over —
function calls, slice expressions, address-of and `||` all have no grammar
constructor, and `tools/normalize-go.py`'s `check_fragment_safe` refuses the
body outright over its `// arch-specific` line comment. All four were measured;
the assessment is in `GoFips140Lean/Fips140/SubtleDerived.lean`'s `XORBytes`
section and the measurements, with exact error text, are in
`.work/sdd/2026-10-28-dslean-derived-go-embedding/task-11-report.md`.

So `tools/normalize-go.py` does NOT read this file, and `XORBytes`' Lean
content is the aliasing PRECONDITION (`XORBytes.Pre`), the length rule
(`XORBytes.n`) and a DECLARED model of the arch-specific core
(`XORBytes.result`, marked `-- GOFIPS`), not a parse.

Provenance note: `xor.go` is byte-identical across go1.24.0, go1.24.7,
go1.25.0 and go1.27.3, so a newer toolchain WOULD reproduce it. That is a
convenience and not the basis of the pin — the sha above is. The fetch route
was validated by pulling `constant_time.go` from the same `go1.24.7` tag and
reproducing `2ff54c8b…`, the sha already recorded here.
