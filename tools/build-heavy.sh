#!/usr/bin/env bash
# Build the memory-heavy modules one at a time.
#
# Usage: tools/build-heavy.sh [lib|tests]
#   lib    the heavy library modules (HEAVY_LIB) only
#   tests  the heavy test modules (HEAVY_TESTS) only
#   (none) both, the library's first; tools/check-axioms.sh uses this
#
# WHY. `lake build` and `lake test` build independent modules in parallel, and
# this version of lake has no option for the number of jobs. A few modules
# each peak at several GB on their own (the figures are in NOTES.md), so when
# two or three of them are rebuilt at once the build passes 16 GB: the memory
# of a CI runner, and the limit of the local watchdog. Started from a stale
# build, `lake build GoFips140Lean Tests` reached 16.7 GB that way.
#
# Building each module below alone first, in dependency order, means that the
# parallel build which follows finds every one of them already built and only
# has the lighter modules left to run side by side. The modules' own
# dependencies are still built in parallel by each `lake build` here, but each
# heavy module starts only once they are done and runs by itself.
#
# Run `lib` before `lake build`, `tests` before `lake test` (CI runs them as
# two steps, with separate time limits), or both before
# tools/check-axioms.sh, which calls it with no argument. It exits non-zero
# on the first module that fails to build. When everything is current every
# step is a no-op.
#
# THE LIST. Every module that NOTES.md records at about 4 GB peak or more for
# its own `lean` process, as last measured:
#
#   GoFips140Lean.Phase1.NistecFiatSrc  5.5 GB  (Gate semantics, Build cost)
#   GoFips140Lean.Gate.P384Eval         5.8 GB  (The P-384 field layer)
#   GoFips140Lean.Gate.P384Any          6.0 GB  (The P-384 field layer)
#   Tests.FiatKAT                       7.8 GB  (p256_kat_kernel's file)
#   Tests.PointVars                     6.6 GB  (point_vars_kernel's file)
#   Tests.PointsKAT                     7.1 GB  (points_kat_kernel's file)
#   Tests.NistecVars                    9.4 GB
#   Tests.NistecKAT                     7.7 GB
#
# (The 7.8, 6.6, 7.1 and 9.4 GB figures are from "Kernel times and memory for
# the nistec points"; 7.7 GB from "Known answers from Go for the nistec
# points", Cost.) The next largest recorded, Tests.SlicesKAT (3.6 GB) and
# Tests.Ed25519KAT (3.4 GB), are left to the parallel build.
#
# TO ADD A MODULE. When a module is measured at about 4 GB or more, record the
# figure in NOTES.md and add its name to HEAVY_LIB (a module under
# GoFips140Lean/) or HEAVY_TESTS (under Tests/), after every listed module it
# imports, directly or not, and before every listed module that imports it.
# A test module may import library modules but no library module imports a
# test module, so the library list always goes first. Keep the comment above
# in step.
#
# This script does not call any memory watchdog; CI has none. Locally, run it
# under one, as every other lake invocation.

set -u
cd "$(dirname "$0")/.." || exit 1

HEAVY_LIB=(
  GoFips140Lean.Phase1.NistecFiatSrc
  GoFips140Lean.Gate.P384Eval
  GoFips140Lean.Gate.P384Any
)
HEAVY_TESTS=(
  Tests.FiatKAT
  Tests.PointVars
  Tests.PointsKAT
  Tests.NistecVars
  Tests.NistecKAT
)

case "${1:-}" in
  lib)   HEAVY=("${HEAVY_LIB[@]}") ;;
  tests) HEAVY=("${HEAVY_TESTS[@]}") ;;
  "")    HEAVY=("${HEAVY_LIB[@]}" "${HEAVY_TESTS[@]}") ;;
  *)     echo "usage: tools/build-heavy.sh [lib|tests]" >&2; exit 2 ;;
esac

for m in "${HEAVY[@]}"; do
  echo "build-heavy: lake build $m"
  if ! lake build "$m"; then
    echo "build-heavy: FAILED to build $m" >&2
    exit 1
  fi
done
echo "build-heavy: ${#HEAVY[@]} heavy modules built one at a time"
