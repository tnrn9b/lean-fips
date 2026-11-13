#!/usr/bin/env bash
# Planted bugs in the SP 800-38D reference (GoFips140Lean/Spec/GCM.lean).
#
# Spec/GCM.lean holds definitions and `#guard`s and no theorem, so a bug in it
# can only be caught by failing guards: its own (the GCM specification's test
# cases and the checks on the pieces of the construction) and those of
# Tests/GCMSpec.lean, which compares the reference with go1.24.7's known
# answers and NIST's CAVP selection. The bugs change the reference only, so
# unlike tools/gcm-mutations.sh nothing on the Go side is rebuilt: the copy
# of the repository is built warm and only Spec/GCM.lean is elaborated and
# built again.
#
# Each bug is planted alone in a fresh copy of the repository, made with its
# build directory (copy-on-write where the file system allows it); the
# repository itself is never written. The copy's lakefile gives every module
# of the library `-M 6000` (set in the copy only), and each test file is
# elaborated with `lake env lean -M 6000`. A test file catches the bug when
# its run ends in errors (exit 1), every error is a failing `#guard` (Lean's
# "did not evaluate to `true`"), and the output shows no sign of the memory
# cap or a kill. A failure of any other kind counts as not caught.
#
# Two files are run per bug, as tools/aes-mutations.sh does for its reference
# bugs: Spec/GCM.lean itself and then Tests/GCMSpec.lean. Before the second,
# the `#guard` commands of Spec/GCM.lean are deleted in the copy (each with
# its indented continuation lines; nothing else changes) and the module is
# built, so that the test file runs on the changed reference.
#
# Which vectors fail is asserted, not only that some do. Before
# Tests/GCMSpec.lean runs, a summary is appended to it in the copy (an
# `#eval` per source of vectors, after every guard): for the known answers
# (Tests/GCMKAT.lean) and for each CAVP file it counts the vectors the
# reference fails and, among them, those with additional data and ciphertext
# of equal length, those with a nonce that is not 12 bytes, and those of a
# kind other than `inc32` and `ctr`; and it counts the vectors that must
# fail, those that seal and open, which the reference still passes. The
# unchanged copy must show no failing vector.
#
# The bugs:
#   spec-r         `R` is `0xe0 ‖ 0^120`. Caught by every tag and every
#                  `ghash` vector with a nonzero input and a nonzero
#                  subkey H (with all-zero input or H = 0 the hash is zero
#                  whatever R is, so those are exempt): no vector that seals
#                  and opens passes unless its message and additional data
#                  are both empty and its nonce is 12 bytes (GHASH of the
#                  zero length block is zero for any R; a nonce of another
#                  length gives J_0 by GHASH over the IV, which depends on R)
#   spec-len-swap  the length block of GHASH's last input is
#                  `be64 (8·|C|) ++ be64 (8·|A|)`. Caught by every tag with
#                  `|A| ≠ |C|`: no vector with `|A| = |C|` fails, and no
#                  vector that seals and opens with `|A| ≠ |C|` passes
#   spec-inc-carry `inc32` adds 1 to the rightmost 64 bits, so the carry out
#                  of the rightmost 32 bits reaches the 33rd bit from the
#                  right. Caught only by the guards that cross `ffffffff`: in
#                  Spec/GCM.lean only guards on `inc32` and `gctr` fail, and
#                  in Tests/GCMSpec.lean only `inc32` and `ctr` vectors do
#   spec-j0        the 96-bit `J_0` is `IV ‖ 0^32`, the counter starting at
#                  0. Caught by every vector with a 12-byte nonce that seals
#                  and opens, and by none with another nonce length
#
# Requires the library built (the script builds GoFips140Lean.Spec.GCM and
# Tests.GCMSpec in the repository first, so the copy starts warm). Every Lean
# step runs one at a time. Where /usr/bin/time -l works (macOS), each step's
# peak memory is printed with its exit code, and each step's seconds.
#
# Run it under the watchdog with WD_SECS set (a few minutes per bug are
# enough; 5400 is generous). It exits 2 unless WD_SECS is set.
#
# Usage:  WD_SECS=5400 /tmp/wd.sh LOG zsh -c tools/gcm-spec-mutations.sh
#         MUTATIONS="spec-j0" tools/gcm-spec-mutations.sh
#           (only the named bugs; the unchanged copy is still checked first)
set -eu

if [[ -z "${WD_SECS:-}" ]]; then
  echo "gcm-spec-mutations: WD_SECS is not set; run it as WD_SECS=5400 /tmp/wd.sh LOG zsh -c tools/gcm-spec-mutations.sh" >&2
  exit 2
fi
if [[ -n "${MUTATIONS+x}" && -z "${MUTATIONS//[[:space:]]/}" ]]; then
  echo "gcm-spec-mutations: no bugs selected (MUTATIONS is empty or only whitespace); unset it to run every bug" >&2
  exit 2
fi
cd "$(dirname "$0")/.." || exit 1
ROOT="$(pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
trap 'exit 130' INT TERM

ALL=(spec-r spec-len-swap spec-inc-carry spec-j0)
SEL=("${ALL[@]}")
if [[ -n "${MUTATIONS+x}" ]]; then
  SEL=()
  for m in $MUTATIONS; do
    case " ${ALL[*]} " in *" $m "*) SEL+=("$m");;
      *) echo "gcm-spec-mutations: unknown bug $m (known: ${ALL[*]})" >&2; exit 2;; esac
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
# traces, so nothing is rebuilt for it).
fresh() {
  local how
  for how in "cp -cR" "cp -R --reflink=auto" "cp -R"; do
    rm -rf "$COPY"
    # $how is split into the command and its flags on purpose.
    if $how "$ROOT" "$COPY" 2>/dev/null; then break; fi
    rm -rf "$COPY"
  done
  [[ -d "$COPY" ]] || { echo "gcm-spec-mutations: the repository could not be copied" >&2; exit 1; }
  python3 - "$COPY/lakefile.toml" <<'PY'
import sys
p = sys.argv[1]
s = open(p).read()
old = 'globs = ["GoFips140Lean", "GoFips140Lean.+"]\n'
assert s.count(old) == 1, "the library's globs line is not in lakefile.toml exactly once"
open(p, "w").write(s.replace(old, old + 'weakLeanArgs = ["-M", "6000"]\n'))
PY
}

SPEC=GoFips140Lean/Spec/GCM.lean
TESTSPEC=Tests/GCMSpec.lean
for m in GoFips140Lean.Spec.GCM Tests.GCMSpec; do
  lake build "$m" > "$TMP/build.log" 2>&1 \
    || { cat "$TMP/build.log" >&2; echo "gcm-spec-mutations: build of $m failed" >&2; exit 1; }
done

# plant.py NAME COPY: plant bug NAME in the copy, each text changed exactly once.
cat > "$TMP/plant.py" <<'PY'
import sys
name, copy = sys.argv[1], sys.argv[2]
SPEC = "GoFips140Lean/Spec/GCM.lean"

def once(path, old, new):
    p = f"{copy}/{path}"
    text = open(p).read()
    assert text.count(old) == 1, f"{name}: the text to change is not in {path} exactly once"
    assert old != new
    open(p, "w").write(text.replace(old, new))

if name == "spec-r":
    once(SPEC, "def R : Block := BitVec.ofNat 128 (0xe1 <<< 120)",
               "def R : Block := BitVec.ofNat 128 (0xe0 <<< 120)")
elif name == "spec-len-swap":
    once(SPEC, "ghash H (zpad A ++ zpad C ++ be64 (8 * A.length) ++ be64 (8 * C.length))",
               "ghash H (zpad A ++ zpad C ++ be64 (8 * C.length) ++ be64 (8 * A.length))")
elif name == "spec-inc-carry":
    once(SPEC, "BitVec.ofNat 128 ((x.toNat / 2 ^ 32) * 2 ^ 32 + (x.toNat % 2 ^ 32 + 1) % 2 ^ 32)",
               "BitVec.ofNat 128 ((x.toNat / 2 ^ 64) * 2 ^ 64 + (x.toNat % 2 ^ 64 + 1) % 2 ^ 64)")
elif name == "spec-j0":
    once(SPEC, "if 8 * IV.length = 96 then toBlock (IV ++ [0, 0, 0, 1])",
               "if 8 * IV.length = 96 then toBlock (IV ++ [0, 0, 0, 0])")
else:
    sys.exit(f"unknown bug {name}")
PY

# The summary appended to Tests/GCMSpec.lean in the copy.
cat > "$TMP/diag.lean" <<'LEAN'

/-! ## Which vectors fail (summary appended by tools/gcm-spec-mutations.sh) -/

structure DiagRow where
  pos : Bool
  kind : String
  nonceLen : Nat
  aadLen : Nat
  ctLen : Nat
  ok : Bool
  nz : Bool := false

def diagKind : Go.Tests.GCMKAT.GcmKind → String
  | .inc32 => "inc32"
  | .ctr => "ctr"
  | .ghash => "ghash"
  | .j0 => "j0"
  | _ => "other"

/-- The kinds whose vector seals and opens. -/
def diagPos : Go.Tests.GCMKAT.GcmKind → Bool
  | .spec | .len | .long | .nonce | .tag | .inplace => true
  | _ => false

def diagSummary (src : String) (rows : List DiagRow) : IO Unit := do
  let f := rows.filter fun r => !r.ok
  let p := rows.filter fun r => r.pos
  let pp := p.filter fun r => r.ok
  IO.println s!"DIAG {src} total={rows.length} failing={f.length} fail_aad_eq_ct={(f.filter fun r => r.aadLen == r.ctLen).length} fail_nonce_ne12={(f.filter fun r => r.nonceLen != 12).length} aad_eq_ct={(rows.filter fun r => r.aadLen == r.ctLen).length} nonce_ne12={(rows.filter fun r => r.nonceLen != 12).length} fail_kind_other={(f.filter fun r => r.kind != "inc32" && r.kind != "ctr").length} pos={p.length} pos_pass={pp.length} pos_pass_aad_ne_ct={(pp.filter fun r => r.aadLen != r.ctLen).length} pos_pass_nonce12={(pp.filter fun r => r.nonceLen == 12).length} pos_pass_nonempty={(pp.filter fun r => r.aadLen + r.ctLen > 0).length} pos_aad_ne_ct={(p.filter fun r => r.aadLen != r.ctLen).length} pos_nonce12={(p.filter fun r => r.nonceLen == 12).length} gh_nz={(rows.filter fun r => r.kind == "ghash" && r.nz).length} gh_nz_pass={(rows.filter fun r => r.kind == "ghash" && r.nz && r.ok).length} j0_12={(rows.filter fun r => r.kind == "j0" && r.nonceLen == 12).length} j0_12_pass={(rows.filter fun r => r.kind == "j0" && r.nonceLen == 12 && r.ok).length}"

#eval diagSummary "kat" (vectors.map fun v =>
  ({ pos := diagPos v.kind, kind := diagKind v.kind, nonceLen := v.nonce.length / 2,
     aadLen := v.aad.length / 2, ctLen := v.ct.length / 2, ok := katOk v,
     nz := (v.inputs.any fun s => s.any fun c => c != '0') && v.h.any fun c => c != '0' } : DiagRow))
#eval diagSummary "cavp128" (Go.Tests.GCMCavp128.vectors.map fun v =>
  ({ pos := v.kind == .enc, kind := "cavp", nonceLen := v.iv.length / 2,
     aadLen := v.aad.length / 2, ctLen := v.ct.length / 2, ok := ok128 v } : DiagRow))
#eval diagSummary "cavp192" (Go.Tests.GCMCavp192.vectors.map fun v =>
  ({ pos := v.kind == .enc, kind := "cavp", nonceLen := v.iv.length / 2,
     aadLen := v.aad.length / 2, ctLen := v.ct.length / 2, ok := ok192 v } : DiagRow))
#eval diagSummary "cavp256" (Go.Tests.GCMCavp256.vectors.map fun v =>
  ({ pos := v.kind == .enc, kind := "cavp", nonceLen := v.iv.length / 2,
     aadLen := v.aad.length / 2, ctLen := v.ct.length / 2, ok := ok256 v } : DiagRow))

LEAN

# guards.py OUT SRC [REGEX]: the failing `#guard`s of OUT, by the text of the
# guard in SRC (its first lines). With REGEX, exit 1 if the text of a failing
# guard does not match it.
cat > "$TMP/guards.py" <<'PY'
import re, sys
out, src = open(sys.argv[1]).read(), open(sys.argv[2]).read().split("\n")
rx = re.compile(sys.argv[3]) if len(sys.argv) > 3 else None
texts, bad = [], []
for m in re.finditer(r"^[^ ]+\.lean:(\d+):\d+: error", out, re.M):
    i = int(m.group(1)) - 1
    j = i + 1
    while j < len(src) and src[j][:1] in (" ", "\t"):
        j += 1
    t = " ".join(" ".join(src[i:j]).split())
    texts.append(t)
    if rx and not rx.search(t):
        bad.append(t)
for t in texts:
    print("    failing guard: " + (t if len(t) <= 130 else t[:127] + "..."))
if bad:
    print(f"    {len(bad)} failing guards are not the expected ones")
    sys.exit(1)
PY

# judge.py BUG OUT: check the summary lines of OUT against what BUG must do.
cat > "$TMP/judge.py" <<'PY'
import re, sys
bug, out = sys.argv[1], open(sys.argv[2]).read()
rows = {}
for m in re.finditer(r"DIAG (\w+) (.*)", out):
    rows[m.group(1)] = {k: int(v) for k, v in re.findall(r"(\w+)=(\d+)", m.group(2))}
srcs = ["kat", "cavp128", "cavp192", "cavp256"]
errs = []
if sorted(rows) != sorted(srcs):
    errs.append(f"summary lines for {sorted(rows)}, expected {srcs}")
else:
    for s in srcs:
        r = rows[s]
        print(f"    {s}: " + " ".join(f"{k}={v}" for k, v in r.items()))
    def need(cond, msg):
        if not cond: errs.append(msg)
    if bug == "baseline":
        for s in srcs: need(rows[s]["failing"] == 0, f"{s}: a vector fails on the unchanged copy")
    elif bug == "spec-r":
        need(rows["kat"]["failing"] > 0, "kat: no vector fails")
        for s in srcs:
            # the empty message with empty additional data hashes to zero
            # whatever R is, so only those may pass
            need(rows[s]["pos"] > 0 and rows[s]["pos_pass_nonempty"] == 0,
                 f"{s}: a vector that seals and opens, with a nonempty input, passes")
            need(rows[s]["pos_pass"] == rows[s]["pos_pass_nonce12"],
                 f"{s}: a vector that seals and opens passes with a nonce other than 12 bytes")
        # every `ghash` vector with a nonzero input and a nonzero H fails (the
        # hash is zero whatever R is when either is zero, so those are exempt)
        need(rows["kat"]["gh_nz"] > 0 and rows["kat"]["gh_nz_pass"] == 0,
             "kat: a ghash vector with a nonzero input passes, or there is none")
    elif bug == "spec-len-swap":
        need(rows["kat"]["failing"] > 0, "kat: no vector fails")
        for s in srcs:
            need(rows[s]["aad_eq_ct"] > 0, f"{s}: no vector with |A| = |C|")
            need(rows[s]["fail_aad_eq_ct"] == 0, f"{s}: a vector with |A| = |C| fails")
            need(rows[s]["pos_pass_aad_ne_ct"] == 0, f"{s}: a vector with |A| != |C| passes")
            need(rows[s]["pos_aad_ne_ct"] > 0, f"{s}: no vector with |A| != |C|")
    elif bug == "spec-inc-carry":
        need(rows["kat"]["failing"] > 0, "kat: no vector fails")
        for s in srcs:
            need(rows[s]["fail_kind_other"] == 0, f"{s}: a vector other than inc32 and ctr fails")
    elif bug == "spec-j0":
        need(rows["kat"]["failing"] > 0, "kat: no vector fails")
        for s in srcs:
            need(rows[s]["nonce_ne12"] > 0, f"{s}: no vector with a nonce other than 12 bytes")
            need(rows[s]["fail_nonce_ne12"] == 0, f"{s}: a vector with a nonce other than 12 bytes fails")
            need(rows[s]["pos_pass_nonce12"] == 0, f"{s}: a vector with a 12-byte nonce passes")
            need(rows[s]["pos_nonce12"] > 0, f"{s}: no vector with a 12-byte nonce")
        need(rows["kat"]["j0_12"] > 0 and rows["kat"]["j0_12_pass"] == 0,
             "kat: a j0 vector with a 12-byte nonce passes, or there is none")
for e in errs: print("    " + e)
sys.exit(1 if errs else 0)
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
  echo "gcm-spec-mutations: $label: $file exit $RC$(peak "$out"), ${SECS}s, $E errors, $G0 failing guards"
  if [[ "$OK" == 2 ]]; then head -n 40 "$out" >&2; fi
}

buildmod() {
  incopy "$TMP/$1.build" lake build -v "$2"
  echo "gcm-spec-mutations: $1: lake build $2 exit $RC$(peak "$TMP/$1.build"), ${SECS}s"
  # Every library module compiled ran under the cap (`-v` prints each
  # compile command).
  local nb nm
  nb="$(grep -c 'Built GoFips140Lean\.' "$TMP/$1.build" || true)"
  nm="$(grep -c -- '-M 6000' "$TMP/$1.build" || true)"
  if [[ "$nm" -lt "$nb" ]]; then
    echo "gcm-spec-mutations: $1: $nb modules built but only $nm compiled with -M 6000" >&2; exit 1
  fi
  if [[ "$RC" != 0 ]]; then
    grep -E 'error' "$TMP/$1.build" | head -n 20 >&2
    return 1
  fi
}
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
stripspec() { stripguards "$1" "$SPEC" GoFips140Lean.Spec.GCM; }
# Append the summary to Tests/GCMSpec.lean in the copy, before its `end`.
adddiag() {
  python3 - "$COPY/$TESTSPEC" "$TMP/diag.lean" <<'PY'
import sys
p, d = sys.argv[1], open(sys.argv[2]).read()
s = open(p).read()
end = "\nend Go.Tests.GCMSpec"
assert s.count(end) == 1, "the end of the namespace is not in Tests/GCMSpec.lean exactly once"
open(p, "w").write(s.replace(end, d + end))
PY
}

# The unchanged copy: both files pass and no vector fails.
fresh
runtest baseline "$SPEC"
[[ "$OK" == 1 ]] || { echo "gcm-spec-mutations: $SPEC does not pass on the unchanged copy" >&2; exit 1; }
stripspec baseline || { echo "gcm-spec-mutations: the unchanged copy does not build" >&2; exit 1; }
adddiag
runtest baseline "$TESTSPEC"
[[ "$OK" == 1 ]] || { echo "gcm-spec-mutations: $TESTSPEC does not pass on the unchanged copy" >&2; exit 1; }
python3 "$TMP/judge.py" baseline "$LASTOUT" \
  || { echo "gcm-spec-mutations: the summary is not clean on the unchanged copy" >&2; exit 1; }

BAD=0
SUMMARY=()
for name in "${SEL[@]}"; do
  fresh
  python3 "$TMP/plant.py" "$name" "$COPY"
  # Guards of Spec/GCM.lean that may fail: all for most bugs, only the ones
  # on `inc32` and `gctr` for spec-inc-carry.
  RX=""
  case "$name" in spec-inc-carry) RX='inc32|gctr';; esac
  runtest "$name" "$SPEC"
  if [[ "$OK" == 0 ]]; then
    if python3 "$TMP/guards.py" "$LASTOUT" "$COPY/$SPEC" $RX; then
      echo "gcm-spec-mutations: $name caught by $SPEC ($G failing guards)"
      SUMMARY+=("$name:$SPEC:$G")
    else
      echo "gcm-spec-mutations: $name NOT CAUGHT as it should be by $SPEC: other guards fail" >&2
      BAD=1
    fi
  else
    echo "gcm-spec-mutations: $name NOT CAUGHT by $SPEC" >&2
    BAD=1
  fi
  if ! stripspec "$name"; then
    echo "gcm-spec-mutations: $name: Spec/GCM without its guards does not build" >&2
    BAD=1; continue
  fi
  adddiag
  runtest "$name" "$TESTSPEC"
  if [[ "$OK" == 0 ]]; then
    python3 "$TMP/guards.py" "$LASTOUT" "$COPY/$TESTSPEC" > "$TMP/$name.guards" || true
    cat "$TMP/$name.guards"
    if python3 "$TMP/judge.py" "$name" "$LASTOUT"; then
      echo "gcm-spec-mutations: $name caught by $TESTSPEC ($G failing guards)"
      SUMMARY+=("$name:$TESTSPEC:$G")
    else
      echo "gcm-spec-mutations: $name NOT CAUGHT as it should be by $TESTSPEC: the vectors that fail are not the expected ones" >&2
      BAD=1
    fi
  else
    echo "gcm-spec-mutations: $name NOT CAUGHT by $TESTSPEC" >&2
    BAD=1
  fi
done
rm -rf "$COPY"

echo "gcm-spec-mutations: caught by (bug:file:failing guards): ${SUMMARY[*]:-none}"
if [[ "$BAD" != 0 ]]; then
  echo "gcm-spec-mutations: FAIL: a planted bug was not caught" >&2
  exit 1
fi
echo "gcm-spec-mutations: PASS: every planted bug is caught (${SEL[*]})"
