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
# SERIAL MODE. With SERIAL_BUILD=1 in the environment, after the heavy
# modules the script also builds every other module of the selected
# libraries (`lib`: GoFips140Lean and DSLean; `tests`: Tests; none: all
# three), and every project module they import, one `lake build M` at a time
# in import order, so that each `lean` process runs alone. The parallel build
# that follows then has nothing left to do. Use it from a cold build on a
# machine whose cores outnumber its memory: on the 12-core development Mac
# the parallel `lake build GoFips140Lean Tests` passes 16 GB with about a
# dozen modules of 1.4-3.4 GB side by side (NOTES.md, "Build time").
# `SERIAL_BUILD=1 tools/check-axioms.sh` passes the flag through. The import
# order is read from the `import` lines by python3. Without the flag (CI
# sets none) nothing changes.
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
  lib)   HEAVY=("${HEAVY_LIB[@]}"); LIBS=(GoFips140Lean DSLean) ;;
  tests) HEAVY=("${HEAVY_TESTS[@]}"); LIBS=(Tests) ;;
  "")    HEAVY=("${HEAVY_LIB[@]}" "${HEAVY_TESTS[@]}"); LIBS=(GoFips140Lean DSLean Tests) ;;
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

[[ "${SERIAL_BUILD:-}" == 1 ]] || exit 0

# Every module of the libraries named as arguments (a library `L` is `L.lean`,
# if present, and every file under `L/`), with the project modules they
# import, in import order: each module after everything it imports.
module_order() {
  python3 - "$@" <<'EOF'
import os, re, sys
def path(m): return m.replace(".", "/") + ".lean"
def imports(m):
    out = []
    for line in open(path(m), encoding="utf-8"):
        s = re.match(r"\s*import\s+(\S+)", line)
        if s and os.path.isfile(path(s.group(1))):
            out.append(s.group(1))
    return out
roots = []
for lib in sys.argv[1:]:
    if os.path.isfile(lib + ".lean"):
        roots.append(lib)
    for d, _, fs in os.walk(lib):
        for f in fs:
            if f.endswith(".lean"):
                roots.append(os.path.join(d, f)[:-5].replace(os.sep, "."))
done, order = set(), []
def visit(m):
    if m in done: return
    done.add(m)
    for i in sorted(imports(m)): visit(i)
    order.append(m)
for m in sorted(roots): visit(m)
print("\n".join(order))
EOF
}

order="$(module_order "${LIBS[@]}")" || { echo "build-heavy: FAILED to read the import order" >&2; exit 1; }
n=0
while read -r m; do
  [[ -z "$m" ]] && continue
  skip=0
  for h in "${HEAVY[@]}"; do [[ "$m" == "$h" ]] && skip=1; done
  (( skip )) && continue
  echo "build-heavy: lake build $m"
  if ! lake build "$m" < /dev/null; then
    echo "build-heavy: FAILED to build $m" >&2
    exit 1
  fi
  n=$((n + 1))
done <<< "$order"
echo "build-heavy: SERIAL_BUILD=1: $n further modules built one at a time"
