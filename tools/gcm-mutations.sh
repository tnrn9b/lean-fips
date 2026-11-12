#!/usr/bin/env bash
# Planted bugs in the GCM core, in the declared XORBytes, and in the evaluator
# forms the core needs, each of which the guards of
# GoFips140Lean/Phase2/GCMProg.lean (the GCM specification's test cases, the
# failing and short ciphertexts, the constructor's refusals, the counter, J0
# and GHASH runs) and the go1.24.7 known answers of Tests/GCMKAT.lean must
# catch (and, for the bug in the declared function and the two in trusted
# files, the guards of Phase2/XorBytes.lean, Tests/Prelude.lean and
# Tests/SemanticsExpr.lean as well).
#
# Each bug is planted alone in a fresh copy of the repository, made with its
# build directory (copy-on-write where the file system allows it); the
# repository itself is never written, and neither are its trusted files. In
# the copy the script rebuilds, with `lake build`, the modules GCMProg.lean
# imports (only what the bug changed and what imports it is rebuilt, each
# module under `-M 6000`, set in the copy's lakefile only), then elaborates
# each catching test file with `lake env lean -M 6000`. A test file catches
# the bug when its run ends in errors (exit 1), every error is a failing
# `#guard` (Lean's "did not evaluate to `true`"), and the output shows no
# sign of the memory cap or a kill. A failure of any other kind, or a copy
# that does not build, counts as not caught.
#
# The known answers import GCMProg, whose own guards a bug breaks, so after
# GCMProg.lean's run its `#guard` commands are deleted in the copy (each with
# its indented continuation lines; nothing else changes) and the module is
# built for Tests/GCMKAT.lean to run on. The same is done to
# Phase2/XorBytes.lean after its own run, for xor-len, and, for the two bugs
# in trusted files, to any module that GCMProg.lean imports whose own guards
# the bug breaks (the module is then built without them).
#
# The unchanged copy comes first: every guard of the test files
# (GCMProg.lean, Tests/GCMKAT.lean, Phase2/XorBytes.lean, Tests/Prelude.lean,
# Tests/SemanticsExpr.lean) must pass there, and GoFips140Lean/Phase1/
# AesGcmSrc.lean must elaborate without an error, so a failure under a bug is
# the bug's doing.
#
# The bugs:
#   inc-carry        the pinned gcm_generic.go, in `gcmInc32`: the last
#                    eight bytes are incremented as a `uint64`
#                    (`ctr := counterBlock[len(counterBlock)-8:]` and
#                    `byteorder.BEPutUint64(ctr, byteorder.BEUint64(ctr)+1)`),
#                    so the carry out of the low 32 bits reaches the nonce.
#                    Made in the copy, the copy's manifest pin is set to the
#                    changed file's sha256, and the copy's normalizer
#                    (`tools/normalize-go.py --emit`) writes
#                    GoFips140Lean/Phase1/AesGcmSrc.lean from it; the
#                    lowering and the program are then rebuilt from that
#                    text. Caught only by the wrap: in Tests/GCMKAT.lean only
#                    the blocks of vectors holding the `inc32` and `ctr`
#                    vectors may fail (and one must)
#   reduction-const  the pinned ghash.go (made as inc-carry is): in
#                    `ghashDouble` `0xe100000000000000` becomes
#                    `0xe000000000000000`. Caught by every tag
#   reduction-table  ghash.go: `ghashReductionTable` has `0xe101` for
#                    `0xe100`. Caught by every tag, `ghashMul`
#   tag-short        gcm_generic.go, in `openGeneric`: the comparison is
#                    `expectedTag[:g.tagSize-1]` against `tag[:g.tagSize-1]`.
#                    Caught only by the failure vectors that flip the last
#                    tag byte: in Tests/GCMKAT.lean only the blocks holding
#                    `fail` vectors may fail (and one must)
#   len-swap         gcm_generic.go, in `gcmAuthGeneric`: `lenBlock[:8]` and
#                    `lenBlock[8:]` exchange. Caught by every tag whose
#                    additional data and ciphertext differ in length
#   j0-bits          gcm_generic.go, in `deriveCounterGeneric`:
#                    `uint64(len(nonce))*8` becomes `uint64(len(nonce))`.
#                    Caught only by a nonce that is not 12 bytes: in
#                    Tests/GCMKAT.lean only the blocks holding `nonce` and
#                    `j0` vectors and test case 6 may fail (and one must)
#   open-order       gcm_generic.go, in `openGeneric`: the last
#                    `gcmCounterCryptGeneric` (on `out`) runs before
#                    `gcmAuthGeneric`. Caught by opening in place and by the
#                    output buffer after a failure
#   xor-len          GoFips140Lean/Phase2/XorBytes.lean, the declared
#                    function: `n := min(len(dst), len(x))` for
#                    `n := min(len(x), len(y))`, in the source texts and the
#                    guard that pins them alike, so that the other guards
#                    of the file see the changed function. Caught by the
#                    XORBytes vectors and every message of more than a block
#   u16-conv         the evaluator's prelude (GoFips140Lean/Go/Prelude.lean,
#                    trusted): `u16_to_u64`, Go's `uint64(x)` of a `uint16`,
#                    keeps only the low byte. Caught by every tag (the
#                    reduction table is `uint16`) and by Tests/Prelude.lean
#   or-as-and        the evaluator (GoFips140Lean/Go/Semantics.lean, trusted):
#                    `.or` on bools computes `&&`. Caught by the tag-size
#                    errors of `gcmNew` and by Tests/SemanticsExpr.lean
#
# xor-len, u16-conv and or-as-and are caught on the files named, and on
# GCMProg.lean and Tests/GCMKAT.lean as well. u16-conv and or-as-and change a
# trusted file, in the copy only; the copy's own pins are not consulted (the
# axiom gate is not run in the copy).
#
# Requires the library built (the script builds GoFips140Lean.Phase2.GCMProg,
# GoFips140Lean.Phase2.XorBytes, Tests.GCMKAT, Tests.Prelude and
# Tests.SemanticsExpr in the repository first, so the copy starts warm) and
# Tests/GCMKAT.lean current (tools/gen-gcm-kat.sh reproduces its table).
# Every Lean step runs one at a time. Where /usr/bin/time -l works (macOS),
# each step's peak memory is printed with its exit code, and each step's
# seconds.
#
# Run it under the watchdog with WD_SECS=5400 (90 minutes): every bug
# rebuilds modules in its copy. It exits 2 unless WD_SECS is set.
#
# Usage:  tools/gcm-mutations.sh
#         MUTATIONS="len-swap" tools/gcm-mutations.sh
#           (only the named bugs; the unchanged copy is still checked first)
set -eu

# Every step rebuilds modules and some peak at several GB: run it through the
# watchdog, with the limit in seconds in WD_SECS.
if [[ -z "${WD_SECS:-}" ]]; then
  echo "gcm-mutations: WD_SECS is not set; run it as WD_SECS=5400 /tmp/wd.sh LOG zsh -c tools/gcm-mutations.sh" >&2
  exit 2
fi

if [[ -n "${MUTATIONS+x}" && -z "${MUTATIONS//[[:space:]]/}" ]]; then
  echo "gcm-mutations: no bugs selected (MUTATIONS is empty or only whitespace); unset it to run every bug" >&2
  exit 2
fi
cd "$(dirname "$0")/.." || exit 1
ROOT="$(pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
trap 'exit 130' INT TERM

ALL=(inc-carry reduction-const reduction-table tag-short len-swap j0-bits open-order
     xor-len u16-conv or-as-and)
SEL=("${ALL[@]}")
if [[ -n "${MUTATIONS+x}" ]]; then
  SEL=()
  for m in $MUTATIONS; do
    case " ${ALL[*]} " in *" $m "*) SEL+=("$m");;
      *) echo "gcm-mutations: unknown bug $m (known: ${ALL[*]})" >&2; exit 2;; esac
  done
fi

TIMEL=()
if /usr/bin/time -l true > /dev/null 2>&1; then TIMEL=(/usr/bin/time -l); fi
peak() { awk '/maximum resident set size/ { printf ", peak %.2f GB", $1 / 1e9 }' "$1" 2> /dev/null || true; }
COPY="$TMP/repo"
# Run "$@" in the copy, its output in $1; the exit code in RC, the seconds in SECS.
incopy() {
  local out="$1" t0; shift
  t0=$SECONDS
  set +e; (cd "$COPY" && ${TIMEL[@]+"${TIMEL[@]}"} "$@") > "$out" 2>&1; RC=$?; set -e
  SECS=$((SECONDS - t0))
}
# A fresh copy. Each way of copying starts from an empty $COPY, so a copy
# that fails part-way is removed rather than copied into (which would nest
# the next copy inside it). The copy's lakefile then gives every module of
# the library `-M 6000` (`weakLeanArgs`, which Lake leaves out of its build
# traces, so nothing is rebuilt for it): a build of a module the bug breaks
# runs its false checks under the same 6 GB cap as the test files.
fresh() {
  local how
  for how in "cp -cR" "cp -R --reflink=auto" "cp -R"; do
    rm -rf "$COPY"
    # $how is split into the command and its flags on purpose.
    if $how "$ROOT" "$COPY" 2>/dev/null; then break; fi
    rm -rf "$COPY"
  done
  [[ -d "$COPY" ]] || { echo "gcm-mutations: the repository could not be copied" >&2; exit 1; }
  python3 - "$COPY/lakefile.toml" <<'PY'
import sys
p = sys.argv[1]
s = open(p).read()
old = 'globs = ["GoFips140Lean", "GoFips140Lean.+"]\n'
assert s.count(old) == 1, "the library's globs line is not in lakefile.toml exactly once"
open(p, "w").write(s.replace(old, old + 'weakLeanArgs = ["-M", "6000"]\n'))
PY
}

for m in GoFips140Lean.Go.Semantics GoFips140Lean.Phase2.XorBytes GoFips140Lean.Phase2.GCMProg \
         Tests.GCMKAT Tests.Prelude Tests.SemanticsExpr; do
  lake build "$m" > "$TMP/build.log" 2>&1 \
    || { cat "$TMP/build.log" >&2; echo "gcm-mutations: build of $m failed" >&2; exit 1; }
done

# plant.py NAME COPY: plant bug NAME in the copy, each text changed exactly once.
cat > "$TMP/plant.py" <<'PY'
import hashlib, sys
name, copy = sys.argv[1], sys.argv[2]

def once(path, old, new):
    p = f"{copy}/{path}"
    text = open(p).read()
    assert text.count(old) == 1, f"{name}: the text to change is not in {path} exactly once"
    open(p, "w").write(text.replace(old, new))

def pinned(path, old, new):
    """Change a pinned Go file and set the copy's manifest pin to its new sha256."""
    old_sha = hashlib.sha256(open(f"{copy}/{path}", "rb").read()).hexdigest()
    once(path, old, new)
    new_sha = hashlib.sha256(open(f"{copy}/{path}", "rb").read()).hexdigest()
    once("tools/manifest.toml",
         f'path = "{path}"\nsha256 = "{old_sha}"\n', f'path = "{path}"\nsha256 = "{new_sha}"\n')

GEN = "reference/go1.24.7/aes/gcm/gcm_generic.go"
GHASH = "reference/go1.24.7/aes/gcm/ghash.go"
if name == "inc-carry":
    pinned(GEN,
           "\tctr := counterBlock[len(counterBlock)-4:]\n\tbyteorder.BEPutUint32(ctr, byteorder.BEUint32(ctr)+1)\n",
           "\tctr := counterBlock[len(counterBlock)-8:]\n\tbyteorder.BEPutUint64(ctr, byteorder.BEUint64(ctr)+1)\n")
elif name == "reduction-const":
    pinned(GHASH, "double.low ^= 0xe100000000000000", "double.low ^= 0xe000000000000000")
elif name == "reduction-table":
    pinned(GHASH, "0xe100, 0xfd20,", "0xe101, 0xfd20,")
elif name == "tag-short":
    pinned(GEN, "subtle.ConstantTimeCompare(expectedTag[:g.tagSize], tag)",
                "subtle.ConstantTimeCompare(expectedTag[:g.tagSize-1], tag[:g.tagSize-1])")
elif name == "len-swap":
    pinned(GEN,
           "byteorder.BEPutUint64(lenBlock[:8], uint64(len(additionalData))*8)\n"
           "\tbyteorder.BEPutUint64(lenBlock[8:], uint64(len(ciphertext))*8)",
           "byteorder.BEPutUint64(lenBlock[8:], uint64(len(additionalData))*8)\n"
           "\tbyteorder.BEPutUint64(lenBlock[:8], uint64(len(ciphertext))*8)")
elif name == "j0-bits":
    pinned(GEN, "byteorder.BEPutUint64(lenBlock[8:], uint64(len(nonce))*8)",
                "byteorder.BEPutUint64(lenBlock[8:], uint64(len(nonce)))")
elif name == "open-order":
    # The write of `out` moves from after the comparison to before the
    # authentication, right after the tag is cut off the ciphertext.
    call = "\tgcmCounterCryptGeneric(&g.cipher, out, ciphertext, &counter)\n"
    p = f"{copy}/{GEN}"
    text = open(p).read()
    assert text.count(call) == 1, "open-order: the write of out is not in gcm_generic.go exactly once"
    anchor = "\tciphertext = ciphertext[:len(ciphertext)-g.tagSize]\n"
    assert text.count(anchor) == 1, "open-order: the cut of the tag is not in gcm_generic.go exactly once"
    old_sha = hashlib.sha256(open(p, "rb").read()).hexdigest()
    text = text.replace("\n" + call, "")
    text = text.replace(anchor, anchor + call)
    open(p, "w").write(text)
    new_sha = hashlib.sha256(open(p, "rb").read()).hexdigest()
    once("tools/manifest.toml",
         f'path = "{GEN}"\nsha256 = "{old_sha}"\n', f'path = "{GEN}"\nsha256 = "{new_sha}"\n')
elif name == "xor-len":
    p = f"{copy}/GoFips140Lean/Phase2/XorBytes.lean"
    text = open(p).read()
    old, new = "n := min(len(x), len(y))", "n := min(len(dst), len(x))"
    # the three string literals (the source, its parse, the guard that pins
    # it) and the doc comment's copy of Go's line
    assert text.count(old) == 4, f"xor-len: expected four copies of the line, found {text.count(old)}"
    open(p, "w").write(text.replace(old, new))
elif name == "u16-conv":
    once("GoFips140Lean/Go/Prelude.lean",
         "@[inline] def u16_to_u64 (x : uint16) : uint64 := x.toUInt64",
         "@[inline] def u16_to_u64 (x : uint16) : uint64 := x.toUInt8.toUInt64")
elif name == "or-as-and":
    once("GoFips140Lean/Go/Semantics.lean",
         "      | .or => some (.bool (a || b))", "      | .or => some (.bool (a && b))")
else:
    sys.exit(f"unknown bug {name}")
PY

# which.py OUT FILE KINDS...: the blocks of Tests/GCMKAT.lean (a `#guard
# vectorsNN.all check` each) whose guard failed in OUT, against the blocks
# that hold a vector of one of the KINDS (or the label gcm-spec-tc6, for
# the kind "tc6"). Prints the failing blocks, then OK if there is one and
# all of them are allowed, else BAD.
cat > "$TMP/which.py" <<'PY'
import re, sys
out, src, kinds = open(sys.argv[1]).read(), open(sys.argv[2]).read(), set(sys.argv[3:])
lines = src.split("\n")
failing = set()
for m in re.finditer(r"^[^ ]+\.lean:(\d+):\d+: error", out, re.M):
    g = re.match(r"#guard vectors(\d\d)\.all check", lines[int(m.group(1)) - 1])
    failing.add(g.group(1) if g else "?" + m.group(1))
allowed = set()
for m in re.finditer(r"def vectors(\d\d) : List GcmVector := \[\n(.*?)\n\]", src, re.S):
    for label, kind in re.findall(r'label := "([^"]*)", kind := \.(\w+)', m.group(2)):
        if kind in kinds or ("tc6" in kinds and label == "gcm-spec-tc6"):
            allowed.add(m.group(1))
print(f"failing blocks {sorted(failing)}, allowed blocks {sorted(allowed)} "
      f"{'OK' if failing and failing <= allowed else 'BAD'}")
PY

# Elaborate test file $2 in the copy (label $1); sets G (failing guards) and
# OK (1 when the file passed, 0 when it failed only by failing guards, 2
# otherwise).
runtest() {
  local label="$1" file="$2" out="$TMP/$1.$(basename "$2" .lean).out"
  incopy "$out" lake env lean -M 6000 "$file"
  local E G0
  E="$(grep -cE '^[^ ]+\.lean:[0-9]+:[0-9]+: error' "$out" || true)"
  G0="$(grep -c 'did not evaluate to `true`' "$out" || true)"
  G="$G0"
  LASTOUT="$out"
  if [[ "$RC" == 0 && "$E" == 0 ]]; then OK=1
  elif [[ "$RC" == 1 && "$E" -gt 0 && "$E" == "$G0" ]] \
       && ! grep -qiE 'out of memory|memory limit|WATCHDOG|Killed' "$out"; then OK=0
  else OK=2; fi
  echo "gcm-mutations: $label: $file exit $RC$(peak "$out"), ${SECS}s, $E errors, $G0 failing guards"
  if [[ "$OK" == 0 ]]; then
    grep -E '^[^ ]+\.lean:[0-9]+:[0-9]+: error' "$out" | sed -E 's/^[^ ]+\.lean:([0-9]+):.*/\1/' \
      | awk 'NR == 1 { f = $1 } { l = $1 } END { if (NR) printf "gcm-mutations:   failing guards from line %d to line %d\n", f, l }'
  fi
  if [[ "$OK" == 2 ]]; then head -n 40 "$out" >&2; fi
}

buildmod() {
  incopy "$TMP/$1.build" lake build -v "$2"
  echo "gcm-mutations: $1: lake build $2 exit $RC$(peak "$TMP/$1.build"), ${SECS}s"
  # Every library module compiled ran under the cap (`-v` prints each
  # compile command).
  local nb nm
  nb="$(grep -c 'Built GoFips140Lean\.' "$TMP/$1.build" || true)"
  nm="$(grep -c -- '-M 6000' "$TMP/$1.build" || true)"
  if [[ "$nm" -lt "$nb" ]]; then
    echo "gcm-mutations: $1: $nb modules built but only $nm compiled with -M 6000" >&2; exit 1
  fi
  if [[ "$RC" != 0 ]]; then
    grep -E 'error' "$TMP/$1.build" | head -n 20 >&2
    return 1
  fi
}
# stripguards LABEL FILE MODULE: delete FILE's `#guard`s in the copy (each
# with its indented continuation lines, nothing else), build MODULE.
stripguards() {
  python3 - "$COPY/$2" <<'PY'
import sys
p = sys.argv[1]
out, skip, n = [], False, 0
for ln in open(p).read().split("\n"):
    if ln == "#guard" or ln.startswith("#guard "):
        skip, n = True, n + 1
        continue
    if skip and ln.startswith((" ", "\t")):
        continue
    skip = False
    out.append(ln)
assert n > 0, f"no #guard in {p}"
open(p, "w").write("\n".join(out))
PY
  buildmod "$1" "$3"
}
PROG=GoFips140Lean/Phase2/GCMProg.lean
XOR=GoFips140Lean/Phase2/XorBytes.lean
AESP=GoFips140Lean/Phase2/AESProg.lean
stripprog() { stripguards "$1" "$PROG" GoFips140Lean.Phase2.GCMProg; }
# Build, in the copy, what GCMProg.lean imports other than the declared
# XORBytes; $2 is "strict" (the module's guards must pass, so a build that
# fails is a failure) or "tolerant" (a bug in a trusted file may break the
# guards of AESProg.lean and the others, which are then deleted and the
# module built again: only GCMProg.lean's and the named files' guards are
# the test).
buildcopy() {
  local m f
  for m in GoFips140Lean.Go.Program GoFips140Lean.Phase2.Indicator GoFips140Lean.Phase1.AesSrc \
           GoFips140Lean.Phase1.ByteorderSrc GoFips140Lean.Phase1.AesGcmSrc; do
    buildmod "$1" "$m" || return 1
  done
  if [[ "$2" == strict ]]; then
    buildmod "$1" GoFips140Lean.Phase2.AESProg || return 1
  else
    buildmod "$1" GoFips140Lean.Phase2.AESProg \
      || { echo "gcm-mutations: $1: AESProg's own guards fail; they are deleted"; \
           stripguards "$1" "$AESP" GoFips140Lean.Phase2.AESProg || return 1; }
  fi
}
buildxor() {
  if [[ "$2" == strict ]]; then
    buildmod "$1" GoFips140Lean.Phase2.XorBytes
  else
    buildmod "$1" GoFips140Lean.Phase2.XorBytes \
      || { echo "gcm-mutations: $1: XorBytes' own guards fail; they are deleted"; \
           stripguards "$1" "$XOR" GoFips140Lean.Phase2.XorBytes; }
  fi
}

# The unchanged copy: every test file passes, and AesGcmSrc.lean elaborates.
fresh
buildcopy baseline strict || { echo "gcm-mutations: the unchanged copy does not build" >&2; exit 1; }
runtest baseline GoFips140Lean/Phase1/AesGcmSrc.lean
[[ "$OK" == 1 ]] || { echo "gcm-mutations: AesGcmSrc.lean does not elaborate on the unchanged copy" >&2; exit 1; }
runtest baseline "$XOR"
[[ "$OK" == 1 ]] || { echo "gcm-mutations: $XOR does not pass on the unchanged copy" >&2; exit 1; }
buildxor baseline strict || { echo "gcm-mutations: the unchanged copy does not build" >&2; exit 1; }
runtest baseline "$PROG"
[[ "$OK" == 1 ]] || { echo "gcm-mutations: $PROG does not pass on the unchanged copy" >&2; exit 1; }
stripprog baseline || { echo "gcm-mutations: the unchanged copy does not build" >&2; exit 1; }
for f in Tests/GCMKAT.lean Tests/Prelude.lean Tests/SemanticsExpr.lean; do
  runtest baseline "$f"
  [[ "$OK" == 1 ]] || { echo "gcm-mutations: $f does not pass on the unchanged copy" >&2; exit 1; }
done

BAD=0
SUMMARY=()
for name in "${SEL[@]}"; do
  fresh
  python3 "$TMP/plant.py" "$name" "$COPY"
  MARK=""
  case "$name" in
    inc-carry) MARK='BEPutUint64(ctr';;
    reduction-const) MARK='0xe000000000000000';;
    reduction-table) MARK='0xe101';;
    tag-short) MARK='tagSize-1';;
    len-swap) MARK='lenBlock[8:], uint64(len(additionalData))';;
    j0-bits) MARK='';;  # the changed text also occurs unchanged: only the cmp below tells
    open-order) MARK='ciphertext = ciphertext[:len(ciphertext)-g.tagSize]';;
  esac
  if [[ -n "$MARK" || "$name" == j0-bits ]]; then
    incopy "$TMP/$name.emit" python3 tools/normalize-go.py --emit
    [[ "$RC" == 0 ]] || { cat "$TMP/$name.emit" >&2; echo "gcm-mutations: $name: the normalizer refused the changed file" >&2; exit 1; }
    if cmp -s "$ROOT/GoFips140Lean/Phase1/AesGcmSrc.lean" "$COPY/GoFips140Lean/Phase1/AesGcmSrc.lean" \
       || { [[ -n "$MARK" ]] && ! grep -qF "$MARK" "$COPY/GoFips140Lean/Phase1/AesGcmSrc.lean"; }; then
      echo "gcm-mutations: $name: the normalizer did not carry the change into AesGcmSrc.lean" >&2; exit 1
    fi
    echo "gcm-mutations: $name: the normalizer wrote AesGcmSrc.lean from the changed file"
  fi
  MODE=strict
  case "$name" in u16-conv|or-as-and) MODE=tolerant;; esac
  # The files that catch the bug: GCMProg.lean and Tests/GCMKAT.lean, and the
  # file of its own for the three that change another file (XorBytes.lean's
  # run comes first, above).
  TESTS=("$PROG" Tests/GCMKAT.lean)
  case "$name" in
    u16-conv) TESTS+=(Tests/Prelude.lean);;
    or-as-and) TESTS+=(Tests/SemanticsExpr.lean);;
  esac
  if [[ "$name" == xor-len ]]; then
    # AesGcmSrc.lean imports XorBytes, so the declared function is the first
    # module to build. XorBytes.lean is a test file here: its own run, then
    # its guards are deleted and the module built for what imports it.
    if ! buildmod "$name" GoFips140Lean.Go.Program; then
      echo "gcm-mutations: $name NOT CAUGHT: the copy with the bug does not build" >&2
      BAD=1; continue
    fi
    runtest "$name" "$XOR"
    if [[ "$OK" == 0 ]]; then
      echo "gcm-mutations: $name caught by $XOR ($G failing guards)"
      SUMMARY+=("$name:$XOR:$G")
    else
      echo "gcm-mutations: $name NOT CAUGHT by $XOR" >&2
      BAD=1
    fi
    if ! stripguards "$name" "$XOR" GoFips140Lean.Phase2.XorBytes; then
      echo "gcm-mutations: $name: XorBytes without its guards does not build" >&2
      BAD=1; continue
    fi
  fi
  if ! buildcopy "$name" "$MODE"; then
    echo "gcm-mutations: $name NOT CAUGHT: the copy with the bug does not build" >&2
    BAD=1; continue
  fi
  PEAKS=""
  for f in "${TESTS[@]}"; do
    if [[ "$f" == "$PROG" ]]; then
      buildxor "$name" "$MODE" \
        || { echo "gcm-mutations: $name: XorBytes does not build" >&2; BAD=1; continue 2; }
    fi
    if [[ "$f" == Tests/GCMKAT.lean ]] && ! stripprog "$name"; then
      echo "gcm-mutations: $name: GCMProg without its guards does not build" >&2
      BAD=1; continue 2
    fi
    runtest "$name" "$f"
    if [[ "$OK" == 0 ]]; then
      echo "gcm-mutations: $name caught by $f ($G failing guards)"
      SUMMARY+=("$name:$f:$G")
      # Which guards fail, for the three bugs only a few vectors may catch.
      KINDS=""
      case "$name" in
        inc-carry) KINDS="inc32 ctr";;
        tag-short) KINDS="fail";;
        j0-bits) KINDS="nonce j0 tc6";;
      esac
      if [[ -n "$KINDS" && "$f" == Tests/GCMKAT.lean ]]; then
        # shellcheck disable=SC2086
        W="$(python3 "$TMP/which.py" "$LASTOUT" "$COPY/$f" $KINDS)"
        echo "gcm-mutations: $name: $W"
        if [[ "$W" != *" OK" ]]; then
          echo "gcm-mutations: $name NOT CAUGHT as it should be: guards other than the ones for $KINDS fail" >&2
          BAD=1
        fi
      fi
    else
      echo "gcm-mutations: $name NOT CAUGHT by $f" >&2
      BAD=1
    fi
  done
done

echo "gcm-mutations: caught by (bug:file:failing guards): ${SUMMARY[*]:-none}"
if [[ "$BAD" != 0 ]]; then
  echo "gcm-mutations: FAIL: a planted bug was not caught" >&2
  exit 1
fi
echo "gcm-mutations: PASS: every planted bug is caught (${SEL[*]})"
