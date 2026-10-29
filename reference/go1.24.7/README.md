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
