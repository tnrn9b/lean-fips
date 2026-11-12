#!/usr/bin/env bash
# Planted bugs in the AES block cipher path and in the lowering and
# evaluator forms it needs, each of which the guards of
# GoFips140Lean/Phase2/AESProg.lean (FIPS 197's C.1 to C.3 examples, the
# expanded keys, the bad key lengths) and the go1.24.7 known answers of
# Tests/AESKAT.lean must catch (and, for the two bugs in trusted files,
# the guards of Tests/Prelude.lean and Tests/Lower.lean as well).
#
# Each bug is planted alone in a fresh copy of the repository, made with its
# build directory (copy-on-write where the file system allows it); the
# repository itself is never written, and neither are its trusted files. In
# the copy the script rebuilds, with `lake build`, the modules AESProg.lean
# imports (only what the bug changed and what imports it is rebuilt, each
# module under `-M 6000`, set in the copy's lakefile only), then elaborates
# each catching test file with `lake env lean -M 6000`. A test file catches
# the bug when its run ends in errors (exit 1), every error is a failing
# `#guard` (Lean's "did not evaluate to `true`"), and the output shows no
# sign of the memory cap or a kill. A failure of any other kind, or a copy
# that does not build, counts as not caught.
#
# The known answers import AESProg, whose own guards a bug breaks, so after
# AESProg.lean's run its `#guard` commands are deleted in the copy (each
# with its indented continuation lines; nothing else changes) and the module
# is built for Tests/AESKAT.lean to run on.
#
# The unchanged copy comes first: every guard of the test files (AESProg.lean,
# Tests/AESKAT.lean, Tests/Prelude.lean, Tests/Lower.lean) must pass there,
# and GoFips140Lean/Phase1/AesSrc.lean must elaborate without an error, so
# a failure under a bug is the bug's doing.
#
# The bugs:
#   rcon-index       the pinned aes_generic.go: in `expandKeyGeneric`
#                    `powx[i/nk-1]` becomes `powx[i/nk]`, so every round
#                    constant is the next one; made in the copy, the copy's
#                    manifest pin is set to the changed file's sha256, and
#                    the copy's normalizer (`tools/normalize-go.py --emit`)
#                    writes GoFips140Lean/Phase1/AesSrc.lean from it; the
#                    lowering and the program are then rebuilt from that
#                    text. Caught by every expanded key and every ciphertext
#   dec-boundary     the pinned aes_generic.go, made as rcon-index is: the
#                    decryption schedule's `i > 0 && i+4 < n` becomes
#                    `i > 0 && i+4 <= n`, so the last round-key set also
#                    passes through the inverse MixColumns tables. Caught by
#                    the `dec` arrays and every decryption
#   td-swap          the pinned aes_generic.go, made as rcon-index is: in
#                    the decryption round `td1[uint8(s3>>16)]` and
#                    `td3[uint8(s1)]` exchange their operands. Caught by
#                    every decryption
#   u8-conv          the evaluator's prelude (GoFips140Lean/Go/Prelude.lean,
#                    trusted): `u32_to_u8`, Go's `uint8(x)` of a `uint32`,
#                    takes the second byte instead of the low one. Caught by
#                    every encryption and by the guards of Tests/Prelude.lean
#   post-first       lowering (GoFips140Lean/Go/Lower.lean, `threeLoop`,
#                    trusted): a three-clause loop runs its post statement
#                    before its body. Caught by the expanded keys and by
#                    Tests/Lower.lean
#   promoted-depth   lowering (`promoted?`): the depth bound of the search
#                    for a promoted field is 0, one short of the one level of
#                    embedded fields that `c.blockExpanded` on a `*Block`
#                    needs (Block embeds block, which embeds blockExpanded);
#                    every selector through an embedded field is refused
#                    ("nested deeper than the bound"). The functions that
#                    select one are refused, so AesSrc.lean
#                    does not elaborate: the bug counts as caught only if
#                    every error of AesSrc.lean is in a `<name>Fn` of
#                    newBlock, encryptBlock or decryptBlock (an error is
#                    placed in the last `def` above its line), at least one
#                    is, and the output shows no sign of the memory cap or a
#                    kill. The copy's lowering is rebuilt with `lake build`;
#                    no other module is
#   spec-rcon        the FIPS 197 reference (GoFips140Lean/Spec/AES.lean):
#                    `rcon j` is `Nat.repeat xtime j 1`, one power of x too
#                    many. Caught by the Rcon guard and Appendix A's expanded
#                    keys
#   spec-sbox        the reference: `sbox` returns 0xee at 0x53 (a one-entry
#                    override). Caught by the S-box table guard and Appendix B
#   spec-eic-last    the reference: `dwOf` applies `invMixColumn` for
#                    `4 ≤ i`, the last round key included. Caught by C.1's
#                    `ik_sch` guard and by `decryptEIC` on C.1 to C.3
#   spec-shiftrows   the reference: row 2 of `shiftRows` moves left by 1, not
#                    2. Caught by Appendix B's round-1 ShiftRows state and
#                    Appendix C
#
# The four spec bugs are caught by failing `#guard`s only: Spec/AES.lean holds
# no theorem. They are tested on two files, Spec/AES.lean itself and
# Tests/AESSpec.lean (the known answers the reference can be compared on).
# Before the second, the `#guard` commands of Spec/AES.lean are deleted in
# the copy, as AESProg.lean's are, and the module is built, so that the test
# file runs on the changed reference.
#
# u8-conv, post-first and promoted-depth change a trusted file, in the copy
# only; the copy's own pins are not consulted (the axiom gate is not run in
# the copy). For post-first, Tests/Lower.lean runs the changed lowering on
# the surface trees of the modules it imports, which stay as built; only
# the modules AESProg.lean imports are rebuilt from the changed lowering.
#
# Requires the library built (the script builds GoFips140Lean.Phase2.AESProg,
# Tests.AESKAT, Tests.Prelude and Tests.Lower in the repository first, so the
# copy starts warm) and Tests/AESKAT.lean current (tools/gen-aes-kat.sh
# reproduces its table).
# Every Lean step runs one at a time. Where /usr/bin/time -l works (macOS),
# each step's peak memory is printed with its exit code, and each step's
# seconds.
#
# Run it under the watchdog with WD_SECS=5400 (90 minutes): every bug
# rebuilds modules in its copy.
#
# Usage:  tools/aes-mutations.sh
#         MUTATIONS="td-swap" tools/aes-mutations.sh
#           (only the named bugs; the unchanged copy is still checked first)
set -eu

if [[ -n "${MUTATIONS+x}" && -z "${MUTATIONS//[[:space:]]/}" ]]; then
  echo "aes-mutations: no bugs selected (MUTATIONS is empty or only whitespace); unset it to run every bug" >&2
  exit 2
fi
cd "$(dirname "$0")/.." || exit 1
ROOT="$(pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
trap 'exit 130' INT TERM

ALL=(rcon-index dec-boundary td-swap u8-conv post-first promoted-depth
     spec-rcon spec-sbox spec-eic-last spec-shiftrows)
SEL=("${ALL[@]}")
if [[ -n "${MUTATIONS+x}" ]]; then
  SEL=()
  for m in $MUTATIONS; do
    case " ${ALL[*]} " in *" $m "*) SEL+=("$m");;
      *) echo "aes-mutations: unknown bug $m (known: ${ALL[*]})" >&2; exit 2;; esac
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
  [[ -d "$COPY" ]] || { echo "aes-mutations: the repository could not be copied" >&2; exit 1; }
  python3 - "$COPY/lakefile.toml" <<'PY'
import sys
p = sys.argv[1]
s = open(p).read()
old = 'globs = ["GoFips140Lean", "GoFips140Lean.+"]\n'
assert s.count(old) == 1, "the library's globs line is not in lakefile.toml exactly once"
open(p, "w").write(s.replace(old, old + 'weakLeanArgs = ["-M", "6000"]\n'))
PY
}

for m in GoFips140Lean.Go.Semantics GoFips140Lean.Phase2.AESProg Tests.AESKAT Tests.Prelude Tests.Lower \
         GoFips140Lean.Spec.AES Tests.AESSpec; do
  lake build "$m" > "$TMP/build.log" 2>&1 \
    || { cat "$TMP/build.log" >&2; echo "aes-mutations: build of $m failed" >&2; exit 1; }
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

LOW = "GoFips140Lean/Go/Lower.lean"
SPEC = "GoFips140Lean/Spec/AES.lean"
GEN = "reference/go1.24.7/aes/aes_generic.go"
if name in ("rcon-index", "dec-boundary", "td-swap"):
    if name == "rcon-index":
        change = ("powx[i/nk-1]", "powx[i/nk]")
    elif name == "dec-boundary":
        change = ("i > 0 && i+4 < n", "i > 0 && i+4 <= n")
    else:
        change = ("td1[uint8(s3>>16)] ^ td2[uint8(s2>>8)] ^ td3[uint8(s1)]",
                  "td1[uint8(s1)] ^ td2[uint8(s2>>8)] ^ td3[uint8(s3>>16)]")
    old_sha = hashlib.sha256(open(f"{copy}/{GEN}", "rb").read()).hexdigest()
    once(GEN, *change)
    new_sha = hashlib.sha256(open(f"{copy}/{GEN}", "rb").read()).hexdigest()
    once("tools/manifest.toml",
         f'path = "{GEN}"\nsha256 = "{old_sha}"\n', f'path = "{GEN}"\nsha256 = "{new_sha}"\n')
elif name == "u8-conv":
    once("GoFips140Lean/Go/Prelude.lean",
         "def u32_to_u8  (x : uint32) : uint8  := x.toUInt8",
         "def u32_to_u8  (x : uint32) : uint8  := (x >>> 8).toUInt8")
elif name == "post-first":
    once(LOW, "GoStmt.forCond g (body' ++ post')", "GoStmt.forCond g (post' ++ body')")
    once(LOW, "[.ifElse g [] [.brk]] ++ body' ++ post')", "[.ifElse g [] [.brk]] ++ post' ++ body')")
elif name == "promoted-depth":
    once(LOW, "  | some fs => promotedAux pk c f typeFuel ((embeddedOf fs)",
              "  | some fs => promotedAux pk c f 0 ((embeddedOf fs)")
elif name == "spec-rcon":
    once(SPEC, "⟨Nat.repeat xtime (j - 1) 1, 0, 0, 0⟩", "⟨Nat.repeat xtime j 1, 0, 0, 0⟩")
elif name == "spec-sbox":
    once(SPEC, "  let x := ginv b\n  x ^^^ rotl8 x 1 ^^^",
               "  let x := ginv b\n  if b == 0x53 then 0xee else x ^^^ rotl8 x 1 ^^^")
elif name == "spec-eic-last":
    once(SPEC, "if 4 ≤ i ∧ i < 4 * Nr then invMixColumn x else x",
               "if 4 ≤ i then invMixColumn x else x")
elif name == "spec-shiftrows":
    once(SPEC, "  ⟨⟨s.c0.b0, s.c1.b1, s.c2.b2, s.c3.b3⟩, ⟨s.c1.b0, s.c2.b1, s.c3.b2, s.c0.b3⟩,\n"
               "   ⟨s.c2.b0, s.c3.b1, s.c0.b2, s.c1.b3⟩, ⟨s.c3.b0, s.c0.b1, s.c1.b2, s.c2.b3⟩⟩",
               "  ⟨⟨s.c0.b0, s.c1.b1, s.c1.b2, s.c3.b3⟩, ⟨s.c1.b0, s.c2.b1, s.c2.b2, s.c0.b3⟩,\n"
               "   ⟨s.c2.b0, s.c3.b1, s.c3.b2, s.c1.b3⟩, ⟨s.c3.b0, s.c0.b1, s.c0.b2, s.c2.b3⟩⟩")
else:
    sys.exit(f"unknown bug {name}")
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
  if [[ "$RC" == 0 && "$E" == 0 ]]; then OK=1
  elif [[ "$RC" == 1 && "$E" -gt 0 && "$E" == "$G0" ]] \
       && ! grep -qiE 'out of memory|memory limit|WATCHDOG|Killed' "$out"; then OK=0
  else OK=2; fi
  echo "aes-mutations: $label: $file exit $RC$(peak "$out"), ${SECS}s, $E errors, $G0 failing guards"
  if [[ "$OK" == 0 ]]; then
    grep -E '^[^ ]+\.lean:[0-9]+:[0-9]+: error' "$out" | sed -E 's/^[^ ]+\.lean:([0-9]+):.*/\1/' \
      | awk 'NR == 1 { f = $1 } { l = $1 } END { if (NR) printf "aes-mutations:   failing guards from line %d to line %d\n", f, l }'
  fi
  if [[ "$OK" == 2 ]]; then head -n 40 "$out" >&2; fi
}

# AesSrc.lean after promoted-depth: each error must lie in the `def` of the
# translation of newBlock, encryptBlock or decryptBlock, or in the `#guard`
# of that def's lowering: the `#guard (Go.lowerProgFn <args>).isOk` just
# before it, whose <args> are exactly those of the def's
# `Go.loweredProgFn <args> (by decide +kernel)`. An error on any other
# `#guard` (the type table's, the signature table's, the package's, another
# function's) is not credited to the next `def`: it is judged bad. Sets OK as
# runtest does (0: caught, 2: not), and prints the functions refused.
runsrc() {
  local label="$1" file=GoFips140Lean/Phase1/AesSrc.lean out="$TMP/$1.AesSrc.out"
  incopy "$out" lake env lean -M 6000 "$file"
  local verdict
  verdict="$(python3 - "$out" "$COPY/$file" <<'PY'
import re, sys
out, src = open(sys.argv[1]).read(), open(sys.argv[2]).read().split("\n")
allowed = {"newBlockFn", "encryptBlockFn", "decryptBlockFn"}
lines = [int(m.group(1)) for m in re.finditer(r"^[^ ]+\.lean:(\d+):\d+: error", out, re.M)]
names = []
for ln in lines:
    n = None
    if src[ln - 1].startswith("#guard"):
        # the generated `#guard` of a lowering stands before the `def` it
        # guards. The error belongs to that `def` only if the text of the guard
        # is the lowering the `def` makes: the same arguments.
        gi = ln - 1
        gj = gi + 1
        while gj < len(src) and src[gj][:1] in (" ", "\t"):
            gj += 1
        gtxt = " ".join(" ".join(src[gi:gj]).split())
        gpre, gsuf = "#guard " + chr(40) + "Go.lowerProgFn ", chr(41) + ".isOk"
        gargs = None
        if gtxt.startswith(gpre) and gtxt.endswith(gsuf):
            gargs = gtxt[len(gpre):len(gtxt) - len(gsuf)].split()
        for i in range(gj, len(src)):
            m = re.match(r"def (\w+)", src[i])
            if m:
                j = i + 1
                while j < len(src) and src[j][:1] in (" ", "\t"):
                    j += 1
                dtxt = " ".join(" ".join(src[i:j]).split())
                dpre, dsuf = "Go.loweredProgFn ", " " + chr(40) + "by decide +kernel" + chr(41)
                dargs = None
                if dpre in dtxt and dtxt.endswith(dsuf):
                    dargs = dtxt[dtxt.index(dpre) + len(dpre):len(dtxt) - len(dsuf)].split()
                if gargs is not None and gargs == dargs:
                    n = m.group(1)
                break
    else:
        for i in range(min(ln, len(src)) - 1, -1, -1):
            m = re.match(r"def (\w+)", src[i])
            if m:
                n = m.group(1)
                break
    names.append(n)
bad = [n for n in names if n not in allowed]
print(f"{len(lines)} {sorted(set(n or '?' for n in names))} {'ok' if lines and not bad else 'bad'}")
PY
)"
  echo "aes-mutations: $label: $file exit $RC$(peak "$out"), ${SECS}s, errors in: $verdict"
  if [[ "$RC" == 1 && "$verdict" == *" ok" ]] \
     && ! grep -qiE 'out of memory|memory limit|WATCHDOG|Killed' "$out"; then OK=0
  else OK=2; head -n 40 "$out" >&2; fi
}

buildmod() {
  incopy "$TMP/$1.build" lake build -v "$2"
  echo "aes-mutations: $1: lake build $2 exit $RC$(peak "$TMP/$1.build"), ${SECS}s"
  # Every library module compiled ran under the cap (`-v` prints each
  # compile command).
  local nb nm
  nb="$(grep -c 'Built GoFips140Lean\.' "$TMP/$1.build" || true)"
  nm="$(grep -c -- '-M 6000' "$TMP/$1.build" || true)"
  if [[ "$nm" -lt "$nb" ]]; then
    echo "aes-mutations: $1: $nb modules built but only $nm compiled with -M 6000" >&2; exit 1
  fi
  if [[ "$RC" != 0 ]]; then
    grep -E 'error' "$TMP/$1.build" | head -n 20 >&2
    return 1
  fi
}
# Build what AESProg.lean imports, in the copy.
buildcopy() {
  local m
  for m in GoFips140Lean.Go.Program GoFips140Lean.Phase2.Indicator GoFips140Lean.Phase1.AesSrc; do
    buildmod "$1" "$m" || return 1
  done
}
# AESProg.lean holds guards of its own (FIPS 197's examples, the expanded
# keys, the bad key lengths), which a bug may break, so its module cannot be
# built to run the known answers on. After its own run, its `#guard`
# commands are deleted in the copy (each with its indented continuation
# lines, nothing else) and the module is built.
stripprog() { stripguards "$1" GoFips140Lean/Phase2/AESProg.lean GoFips140Lean.Phase2.AESProg; }
# The same for the reference, GoFips140Lean/Spec/AES.lean, before
# Tests/AESSpec.lean runs on it.
stripspec() { stripguards "$1" GoFips140Lean/Spec/AES.lean GoFips140Lean.Spec.AES; }
# stripguards LABEL FILE MODULE: delete FILE's `#guard`s in the copy, build MODULE.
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

PROG=GoFips140Lean/Phase2/AESProg.lean
SPEC=GoFips140Lean/Spec/AES.lean
# The unchanged copy: every test file passes, and AesSrc.lean elaborates.
fresh
buildcopy baseline || { echo "aes-mutations: the unchanged copy does not build" >&2; exit 1; }
runtest baseline "$PROG"
[[ "$OK" == 1 ]] || { echo "aes-mutations: $PROG does not pass on the unchanged copy" >&2; exit 1; }
runtest baseline GoFips140Lean/Phase1/AesSrc.lean
[[ "$OK" == 1 ]] || { echo "aes-mutations: AesSrc.lean does not elaborate on the unchanged copy" >&2; exit 1; }
stripprog baseline || { echo "aes-mutations: the unchanged copy does not build" >&2; exit 1; }
for f in Tests/AESKAT.lean Tests/Prelude.lean Tests/Lower.lean; do
  runtest baseline "$f"
  [[ "$OK" == 1 ]] || { echo "aes-mutations: $f does not pass on the unchanged copy" >&2; exit 1; }
done
runtest baseline "$SPEC"
[[ "$OK" == 1 ]] || { echo "aes-mutations: $SPEC does not pass on the unchanged copy" >&2; exit 1; }
stripspec baseline || { echo "aes-mutations: the unchanged copy does not build" >&2; exit 1; }
runtest baseline Tests/AESSpec.lean
[[ "$OK" == 1 ]] || { echo "aes-mutations: Tests/AESSpec.lean does not pass on the unchanged copy" >&2; exit 1; }

BAD=0
for name in "${SEL[@]}"; do
  fresh
  python3 "$TMP/plant.py" "$name" "$COPY"
  MARK=""
  case "$name" in
    rcon-index) MARK='powx[i/nk]';;
    dec-boundary) MARK='i+4 <= n';;
    td-swap) MARK='td1[uint8(s1)]';;
  esac
  if [[ -n "$MARK" ]]; then
    incopy "$TMP/$name.emit" python3 tools/normalize-go.py --emit
    [[ "$RC" == 0 ]] || { cat "$TMP/$name.emit" >&2; echo "aes-mutations: $name: the normalizer refused the changed file" >&2; exit 1; }
    if cmp -s "$ROOT/GoFips140Lean/Phase1/AesSrc.lean" "$COPY/GoFips140Lean/Phase1/AesSrc.lean" \
       || ! grep -qF "$MARK" "$COPY/GoFips140Lean/Phase1/AesSrc.lean"; then
      echo "aes-mutations: $name: the normalizer did not carry the change into AesSrc.lean" >&2; exit 1
    fi
    echo "aes-mutations: $name: the normalizer wrote AesSrc.lean from the changed file"
  fi
  if [[ "$name" == promoted-depth ]]; then
    if ! buildmod "$name" GoFips140Lean.Go.Lower; then
      echo "aes-mutations: $name NOT CAUGHT: the copy with the bug does not build" >&2
      BAD=1; continue
    fi
    runsrc "$name"
    if [[ "$OK" == 0 ]]; then
      echo "aes-mutations: $name caught at the elaboration of AesSrc.lean"
    else
      echo "aes-mutations: $name NOT CAUGHT at the elaboration of AesSrc.lean" >&2
      BAD=1
    fi
    continue
  fi
  TESTS=("$PROG" Tests/AESKAT.lean)
  case "$name" in
    u8-conv) TESTS+=(Tests/Prelude.lean);;
    post-first) TESTS+=(Tests/Lower.lean);;
    spec-*) TESTS=("$SPEC" Tests/AESSpec.lean);;
  esac
  # The spec bugs leave the Go side as it is, already built in the copy.
  if [[ "$name" != spec-* ]] && ! buildcopy "$name"; then
    echo "aes-mutations: $name NOT CAUGHT: the copy with the bug does not build" >&2
    BAD=1; continue
  fi
  for f in "${TESTS[@]}"; do
    if [[ "$f" == Tests/AESKAT.lean ]] && ! stripprog "$name"; then
      echo "aes-mutations: $name: AESProg without its guards does not build" >&2
      BAD=1; continue
    fi
    if [[ "$f" == Tests/AESSpec.lean ]] && ! stripspec "$name"; then
      echo "aes-mutations: $name: Spec/AES without its guards does not build" >&2
      BAD=1; continue
    fi
    runtest "$name" "$f"
    if [[ "$OK" == 0 ]]; then
      echo "aes-mutations: $name caught by $f ($G failing guards)"
    else
      echo "aes-mutations: $name NOT CAUGHT by $f" >&2
      BAD=1
    fi
  done
done
rm -rf "$COPY"

if [[ "$BAD" != 0 ]]; then
  echo "aes-mutations: FAIL: a planted bug was not caught" >&2
  exit 1
fi
echo "aes-mutations: PASS: every planted bug is caught (${SEL[*]})"
