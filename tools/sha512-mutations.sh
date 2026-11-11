#!/usr/bin/env bash
# Planted bugs in the SHA-384/512 hashing path and in the evaluator and
# lowering forms it needs, each of which the guards of
# GoFips140Lean/Phase2/SHA512Prog.lean (FIPS 180-4's "abc" digests, `Size`,
# the call fuel) and the go1.24.7 known answers of Tests/SHA512KAT.lean must
# catch (and, for the two evaluator bugs, the guards of
# Tests/SemanticsStmt.lean as well).
#
# Each bug is planted alone in a fresh copy of the repository, made with its
# build directory (copy-on-write where the file system allows it); the
# repository itself is never written. In the copy the script rebuilds, with
# `lake build`, the modules SHA512Prog.lean imports (only what the bug
# changed and what imports it is rebuilt, each module under `-M 6000`, set
# in the copy's lakefile only), then elaborates each catching
# test file with `lake env lean -M 6000`. A test file catches the bug when
# its run ends in errors (exit 1), every error is a failing `#guard` (Lean's
# "did not evaluate to `true`"), and the output shows no sign of the memory
# cap or a kill. A failure of any other kind, or a copy that does not build,
# counts as not caught.
#
# The known answers import SHA512Prog, whose own guards a bug breaks, so
# after SHA512Prog.lean's run its `#guard` commands are deleted in the copy
# (each with its indented continuation lines; nothing else changes) and the
# module is built for Tests/SHA512KAT.lean to run on.
#
# The unchanged copy comes first: every guard of the five test files
# (SHA512Prog.lean, Spec/SHA512.lean, Tests/SHA512KAT.lean,
# Tests/SHA512Spec.lean and Tests/SemanticsStmt.lean) must pass there, so a
# failure under a bug is the bug's doing.
#
# The bugs:
#   forcond-extra    the evaluator (GoFips140Lean/Go/Semantics.lean,
#                    `iterCond`): a condition loop whose condition turns
#                    false runs its body one extra time
#   append-past-cap  the evaluator (`appendVal`): `append` always writes in
#                    place, also beyond the slice's capacity, where it must
#                    grow into a fresh array
#   switch-default   lowering (GoFips140Lean/Go/Lower.lean, `switchOf`): the
#                    `default` body is run unconditionally before the case
#                    chain (which still runs after it unless the default
#                    returns or panics)
#   rotate-amount    the translated blockGeneric: in the copy, one rotation
#                    amount in the pinned sha512block.go is changed
#                    (`bits.RotateLeft64(e, -14)` to `-15`), the copy's
#                    manifest pin is set to the changed file's sha256, and
#                    the copy's normalizer (`tools/normalize-go.py --emit`)
#                    writes GoFips140Lean/Phase1/Sha512Src.lean from it; the
#                    lowering and the program are then rebuilt from that text
#   sigma0-rotate    the reference (GoFips140Lean/Spec/SHA512.lean, `sigma0`):
#                    ROTR 8 becomes ROTR 9
#   k-constant       the reference's constants `K`: the eighteenth, K₁₇ =
#                    0xefbe4786384f25e3, ends in e4 instead of e3
#   pad-boundary     the reference's `pad`: the count of zero bytes is
#                    (240 - len % 128) % 128 instead of (239 - len % 128)
#                    % 128 (the definition writes 111 + 128 = 239, not
#                    112), so the zero count is one too many at every
#                    length, not only at the 112-byte boundary; the
#                    reference's guards that every padded length is a whole
#                    number of blocks, and that 111 and 112 bytes pad to one
#                    and two blocks, catch it directly
#   write-buffer     the pinned sha512.go: `Write` keeps one byte more than
#                    it copied (`d.nx = copy(d.x[:], p)` is followed by
#                    `d.nx += 1`; the one-line form `copy(...) + 1` makes the
#                    elaboration of the surface parse run out of memory), made
#                    in the copy as rotate-amount is
#   checksum-boundary  the pinned sha512.go at the 112-byte boundary itself:
#                    checkSum's `if len%128 < 112` becomes `< 113`, so a
#                    message of 112 bytes mod 128 gets no 0x80 byte and no
#                    zeros (t = 0, the length overwriting the marker); made
#                    in the copy as rotate-amount is. SHA512Prog.lean's own
#                    guards hash only "abc", which this does not reach, so
#                    only Tests/SHA512KAT.lean is run for it: its known
#                    answers at the lengths 112 and 240 catch it
#   reset-nx         the pinned sha512.go's Reset forgets the buffered count:
#                    `d.nx = 0` is deleted from Reset (`\td.nx = 0\n\td.len = 0\n}`
#                    becomes `\td.len = 0\n}`); made in the copy as
#                    rotate-amount is. The constructors call Reset on a zero
#                    digest, so the 1428 old vectors cannot catch it; the
#                    reset vectors of Tests/SHA512KAT.lean do, and only
#                    that file is run for it
#   reset-len        the same for the length: `d.len = 0` is deleted from
#                    Reset (it becomes `\td.nx = 0\n}`); caught by the reset
#                    vectors alone
#
# The three bugs in the reference are caught by the reference's own guards
# (the standard's examples and the padding rule) and by
# Tests/SHA512Spec.lean's known answers; only those two files are
# elaborated, and no proof module is. The guards of the reference are
# deleted in the copy, as SHA512Prog's are, to build the module that
# Tests/SHA512Spec.lean imports.
#
# The first three bugs change a trusted file; the copy's own pins are not
# consulted (the axiom gate is not run in the copy).
#
# Requires the library built (the script builds GoFips140Lean.Phase2.SHA512Prog
# and GoFips140Lean.Go.Semantics in the repository first, so the copy starts
# warm) and Tests/SHA512KAT.lean current (tools/gen-sha512-kat.sh GOROOT
# reproduces its table).
# Every Lean step runs one at a time. Where /usr/bin/time -l works (macOS),
# each step's peak memory is printed with its exit code.
#
# A full run (the unchanged copy and the first nine bugs) took about 10 minutes
# from a warm build, but every bug rebuilds modules in its copy, and a run that
# starts less warm can pass the watchdog's default 20-minute limit; run it
# under the watchdog with WD_SECS=5400 (90 minutes).
#
# Usage:  tools/sha512-mutations.sh
#         MUTATIONS="rotate-amount" tools/sha512-mutations.sh
#           (only the named bugs; the unchanged copy is still checked first)
set -eu

if [[ -n "${MUTATIONS+x}" && -z "${MUTATIONS//[[:space:]]/}" ]]; then
  echo "sha512-mutations: no bugs selected (MUTATIONS is empty or only whitespace); unset it to run every bug" >&2
  exit 2
fi
cd "$(dirname "$0")/.." || exit 1
ROOT="$(pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
trap 'exit 130' INT TERM

ALL=(forcond-extra append-past-cap switch-default rotate-amount sigma0-rotate k-constant pad-boundary write-buffer checksum-boundary reset-nx reset-len)
SEL=("${ALL[@]}")
if [[ -n "${MUTATIONS+x}" ]]; then
  SEL=()
  for m in $MUTATIONS; do
    case " ${ALL[*]} " in *" $m "*) SEL+=("$m");;
      *) echo "sha512-mutations: unknown bug $m (known: ${ALL[*]})" >&2; exit 2;; esac
  done
fi

TIMEL=()
if /usr/bin/time -l true > /dev/null 2>&1; then TIMEL=(/usr/bin/time -l); fi
peak() { awk '/maximum resident set size/ { printf ", peak %.2f GB", $1 / 1e9 }' "$1" 2> /dev/null || true; }
COPY="$TMP/repo"
# Run "$@" in the copy, its output in $1; the exit code in RC.
incopy() {
  local out="$1"; shift
  set +e; (cd "$COPY" && ${TIMEL[@]+"${TIMEL[@]}"} "$@") > "$out" 2>&1; RC=$?; set -e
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
  [[ -d "$COPY" ]] || { echo "sha512-mutations: the repository could not be copied" >&2; exit 1; }
  python3 - "$COPY/lakefile.toml" <<'PY'
import sys
p = sys.argv[1]
s = open(p).read()
old = 'globs = ["GoFips140Lean", "GoFips140Lean.+"]\n'
assert s.count(old) == 1, "the library's globs line is not in lakefile.toml exactly once"
open(p, "w").write(s.replace(old, old + 'weakLeanArgs = ["-M", "6000"]\n'))
PY
}

for m in GoFips140Lean.Go.Semantics GoFips140Lean.Phase2.SHA512Prog GoFips140Lean.Spec.SHA512 Tests.SHA512KAT; do
  lake build "$m" > "$TMP/build.log" 2>&1 \
    || { cat "$TMP/build.log" >&2; echo "sha512-mutations: build of $m failed" >&2; exit 1; }
done

# plant.py NAME COPY: plant bug NAME in the copy, each text changed exactly once.
cat > "$TMP/plant.py" <<'PY'
import hashlib, re, sys
name, copy = sys.argv[1], sys.argv[2]

def once(path, old, new):
    p = f"{copy}/{path}"
    text = open(p).read()
    assert text.count(old) == 1, f"{name}: the text to change is not in {path} exactly once"
    open(p, "w").write(text.replace(old, new))

SEM, LOW = "GoFips140Lean/Go/Semantics.lean", "GoFips140Lean/Go/Lower.lean"
if name == "forcond-extra":
    once(SEM,
         "        | (st', .broke) => .ok (st', .broke)\n      else .ok (st, .fallthrough)\n",
         "        | (st', .broke) => .ok (st', .broke)\n      else do\n"
         "        let r ← step st\n        .ok (r.1, .fallthrough)\n")
elif name == "append-past-cap":
    once(SEM,
         "  | .hslice c path off len cap, vs =>\n      if len + vs.length ≤ cap then do\n",
         "  | .hslice c path off len cap, vs =>\n      if len + vs.length ≤ cap + vs.length then do\n")
elif name == "switch-default":
    once(LOW,
         "  else do return switchChain (d.getD []) (← switchConds tt sc tag cs)\n",
         "  else do return d.getD [] ++ switchChain [] (← switchConds tt sc tag cs)\n")
elif name == "sigma0-rotate":
    once("GoFips140Lean/Spec/SHA512.lean",
         "ROTR 1 x ^^^ ROTR 8 x ^^^ SHR 7 x", "ROTR 1 x ^^^ ROTR 9 x ^^^ SHR 7 x")
elif name == "k-constant":
    once("GoFips140Lean/Spec/SHA512.lean", "0xefbe4786384f25e3,", "0xefbe4786384f25e4,")
elif name == "pad-boundary":
    once("GoFips140Lean/Spec/SHA512.lean",
         "(239 - m.length % 128) % 128", "(240 - m.length % 128) % 128")
elif name in ("rotate-amount", "write-buffer", "checksum-boundary", "reset-nx", "reset-len"):
    if name == "rotate-amount":
        go = "reference/go1.24.7/sha512/sha512block.go"
        change = ("bits.RotateLeft64(e, -14)", "bits.RotateLeft64(e, -15)")
    elif name == "write-buffer":
        go = "reference/go1.24.7/sha512/sha512.go"
        change = ("d.nx = copy(d.x[:], p)\n", "d.nx = copy(d.x[:], p)\n\t\td.nx += 1\n")
    elif name == "checksum-boundary":
        go = "reference/go1.24.7/sha512/sha512.go"
        change = ("if len%128 < 112 {", "if len%128 < 113 {")
    elif name == "reset-nx":
        go = "reference/go1.24.7/sha512/sha512.go"
        change = ("\td.nx = 0\n\td.len = 0\n}", "\td.len = 0\n}")
    else:
        go = "reference/go1.24.7/sha512/sha512.go"
        change = ("\td.nx = 0\n\td.len = 0\n}", "\td.nx = 0\n}")
    old_sha = hashlib.sha256(open(f"{copy}/{go}", "rb").read()).hexdigest()
    once(go, *change)
    new_sha = hashlib.sha256(open(f"{copy}/{go}", "rb").read()).hexdigest()
    once("tools/manifest.toml",
         f'path = "{go}"\nsha256 = "{old_sha}"\n', f'path = "{go}"\nsha256 = "{new_sha}"\n')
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
  echo "sha512-mutations: $label: $file exit $RC$(peak "$out"), $E errors, $G0 failing guards"
  if [[ "$OK" == 0 ]]; then
    grep -E '^[^ ]+\.lean:[0-9]+:[0-9]+: error' "$out" | sed -E 's/^[^ ]+\.lean:([0-9]+):.*/\1/' \
      | awk 'NR == 1 { f = $1 } { l = $1; a = a " " $1 } END { if (NR) printf "sha512-mutations:   failing guards from line %d to line %d\nsha512-mutations:   failing guard lines:%s\n", f, l, a }'
  fi
  if [[ "$OK" == 2 ]]; then head -n 40 "$out" >&2; fi
}

buildmod() {
  incopy "$TMP/$1.build" lake build -v "$2"
  echo "sha512-mutations: $1: lake build $2 exit $RC$(peak "$TMP/$1.build")"
  # Every library module compiled ran under the cap (`-v` prints each
  # compile command).
  local nb nm
  nb="$(grep -c 'Built GoFips140Lean\.' "$TMP/$1.build" || true)"
  nm="$(grep -c -- '-M 6000' "$TMP/$1.build" || true)"
  if [[ "$nm" -lt "$nb" ]]; then
    echo "sha512-mutations: $1: $nb modules built but only $nm compiled with -M 6000" >&2; exit 1
  fi
  if [[ "$RC" != 0 ]]; then
    grep -E 'error' "$TMP/$1.build" | head -n 20 >&2
    return 1
  fi
}
# Build what SHA512Prog.lean imports, in the copy.
buildcopy() {
  local m
  for m in GoFips140Lean.Go.Program GoFips140Lean.Phase2.Indicator GoFips140Lean.Phase1.Sha512Src; do
    buildmod "$1" "$m" || return 1
  done
}
# SHA512Prog.lean holds guards of its own ("abc", Size, the call fuel), which
# a bug may break, so its module cannot be built to run the known answers on.
# After its own run, its `#guard` commands are deleted in the copy (each with
# its indented continuation lines, nothing else) and the module is built.
stripguards() {
  python3 - "$1" <<'PY'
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
}
stripprog() {
  stripguards "$COPY/GoFips140Lean/Phase2/SHA512Prog.lean"
  buildmod "$1" GoFips140Lean.Phase2.SHA512Prog
}
# The same for the reference, whose own guards (the standard's examples) a
# bug in it breaks: Tests/SHA512Spec.lean runs on the module built without
# them.
stripspec() {
  stripguards "$COPY/$SPEC"
  buildmod "$1" GoFips140Lean.Spec.SHA512
}

PROG=GoFips140Lean/Phase2/SHA512Prog.lean
SPEC=GoFips140Lean/Spec/SHA512.lean
# The unchanged copy: every test file passes.
fresh
buildcopy baseline || { echo "sha512-mutations: the unchanged copy does not build" >&2; exit 1; }
for f in "$PROG" "$SPEC"; do
  runtest baseline "$f"
  [[ "$OK" == 1 ]] || { echo "sha512-mutations: $f does not pass on the unchanged copy" >&2; exit 1; }
done
stripprog baseline || { echo "sha512-mutations: the unchanged copy does not build" >&2; exit 1; }
for f in Tests/SHA512KAT.lean Tests/SHA512Spec.lean Tests/SemanticsStmt.lean; do
  runtest baseline "$f"
  [[ "$OK" == 1 ]] || { echo "sha512-mutations: $f does not pass on the unchanged copy" >&2; exit 1; }
done

BAD=0
for name in "${SEL[@]}"; do
  fresh
  python3 "$TMP/plant.py" "$name" "$COPY"
  MARK=""
  case "$name" in
    rotate-amount) MARK='bits.RotateLeft64(e, -15)';;
    write-buffer) MARK='d.nx += 1';;
    checksum-boundary) MARK='len%128 < 113';;
    reset-nx) MARK='d.nx = 0';;
    reset-len) MARK='d.len = 0';;
  esac
  if [[ -n "$MARK" ]]; then
    incopy "$TMP/$name.emit" python3 tools/normalize-go.py --emit
    [[ "$RC" == 0 ]] || { cat "$TMP/$name.emit" >&2; echo "sha512-mutations: $name: the normalizer refused the changed file" >&2; exit 1; }
    # The two Reset bugs delete a line: the carried change is that the line
    # occurs fewer times in the copy's text than in the repository's (Reset's
    # text is in it three times: raw, normalized and in `fromExternal`).
    case "$name" in
      reset-nx|reset-len)
        NOLD="$(grep -cF "$MARK" "$ROOT/GoFips140Lean/Phase1/Sha512Src.lean" || true)"
        NNEW="$(grep -cF "$MARK" "$COPY/GoFips140Lean/Phase1/Sha512Src.lean" || true)"
        CARRIED=0; if [[ "$NNEW" -lt "$NOLD" ]]; then CARRIED=1; fi;;
      *)
        CARRIED=1
        if cmp -s "$ROOT/GoFips140Lean/Phase1/Sha512Src.lean" "$COPY/GoFips140Lean/Phase1/Sha512Src.lean" \
           || ! grep -qF "$MARK" "$COPY/GoFips140Lean/Phase1/Sha512Src.lean"; then CARRIED=0; fi;;
    esac
    if [[ "$CARRIED" == 0 ]]; then
      echo "sha512-mutations: $name: the normalizer did not carry the change into Sha512Src.lean" >&2; exit 1
    fi
    echo "sha512-mutations: $name: the normalizer wrote Sha512Src.lean from the changed file"
  fi
  # The three bugs in the reference change no module the program imports:
  # they are caught by the reference's own guards and by the known answers
  # run against it, and nothing else is rebuilt for them.
  TESTS=("$PROG" Tests/SHA512KAT.lean)
  case "$name" in
    forcond-extra|append-past-cap) TESTS+=(Tests/SemanticsStmt.lean);;
    sigma0-rotate|k-constant|pad-boundary) TESTS=("$SPEC" Tests/SHA512Spec.lean);;
    # SHA512Prog.lean's guards hash only "abc" (3 bytes), away from the
    # boundary; the known answers cover every length 0 to 300.
    checksum-boundary) TESTS=(Tests/SHA512KAT.lean);;
    # The constructors call Reset on a zero digest, so only the reset
    # vectors of the known answers see Reset's effect (SHA512Prog.lean's two
    # Reset guards would too, but are not run for these two bugs).
    reset-nx|reset-len) TESTS=(Tests/SHA512KAT.lean);;
  esac
  case "$name" in
    sigma0-rotate|k-constant|pad-boundary) ;;
    *) if ! buildcopy "$name"; then
         echo "sha512-mutations: $name NOT CAUGHT: the copy with the bug does not build" >&2
         BAD=1; continue
       fi;;
  esac
  for f in "${TESTS[@]}"; do
    if [[ "$f" == Tests/SHA512KAT.lean ]] && ! stripprog "$name"; then
      echo "sha512-mutations: $name: SHA512Prog without its guards does not build" >&2
      BAD=1; continue
    fi
    if [[ "$f" == Tests/SHA512Spec.lean ]] && ! stripspec "$name"; then
      echo "sha512-mutations: $name: Spec/SHA512 without its guards does not build" >&2
      BAD=1; continue
    fi
    runtest "$name" "$f"
    if [[ "$OK" == 0 ]]; then
      echo "sha512-mutations: $name caught by $f ($G failing guards)"
    else
      echo "sha512-mutations: $name NOT CAUGHT by $f" >&2
      BAD=1
    fi
  done
done
rm -rf "$COPY"

if [[ "$BAD" != 0 ]]; then
  echo "sha512-mutations: FAIL: a planted bug was not caught" >&2
  exit 1
fi
echo "sha512-mutations: PASS: every planted bug is caught (${SEL[*]})"
