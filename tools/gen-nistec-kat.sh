#!/usr/bin/env bash
# Regenerate the known-answer vectors of the nistec point functions,
# Tests/NistecKAT.lean: the 31 point functions of p224.go, p256.go, p384.go
# and p521.go in scope (their helpers run inside them), run in each curve's
# linked program (GoFips140Lean/Phase1/NistecProg.lean) by the harnesses of
# GoFips140Lean/Phase1/NistecHarness.lean.
#
# Requires a Go toolchain. The generator, tools/kat/zz_nistec_kat_gen_test.go,
# is compiled INSIDE the real package crypto/internal/fips140/nistec, so every
# operand is built and every expected value computed by the stdlib code
# rather than a copy of it. It is dropped into GOROOT for the duration of the
# run and removed afterwards, as tools/gen-nistec-vars.sh does, and built with
# the `purego` tag, so the generic files pinned in reference/go1.24.7/ are the
# ones compiled.
#
# Usage:  tools/gen-nistec-kat.sh           regenerate Tests/NistecKAT.lean
#         tools/gen-nistec-kat.sh --check   regenerate into a temporary file
#                                           and fail if it differs
set -eu
cd "$(dirname "$0")/.." || exit 1
ROOT="$(pwd)"

MODE=write
if [[ "${1:-}" == "--check" ]]; then MODE=check; fi

command -v go >/dev/null 2>&1 || { echo "gen-nistec-kat: no go toolchain on PATH" >&2; exit 1; }

GOSRC="$(go env GOROOT)/src"
FIPS="$GOSRC/crypto/internal/fips140"
NISTEC="$FIPS/nistec"
FIAT="$NISTEC/fiat"
for d in "$NISTEC" "$FIAT"; do
  [[ -d "$d" ]] || { echo "gen-nistec-kat: $d not found" >&2; exit 1; }
done

# ---------------------------------------------------------------------------
# VERSION GUARD. Refuse to generate against any stdlib whose sources are not
# the pinned ones. The pins are read from the files that record them (the
# headers of the generated Src modules, and reference/go1.24.7/README.md for
# constant_time.go), never repeated here; each reference copy is checked
# against its pin first. The check is on the bytes of the files the
# generator runs: the point files and the fiat field files, with subtle. The
# generator also calls `SetGenerator` and the field's `SetBytes` and
# `Invert` (p*_invert.go) to build operands; those files are not pinned, and
# every value they give is an operand written out as limbs here, not an
# expected value.
sha_of() { shasum -a 256 "$1" | cut -d' ' -f1; }

pin_of_module() {
  awk -v f="reference/go1.24.7/$2" '
    $1 == f { getline; if ($1 == "sha256") print $2; exit }' "$1"
}

pin_of_readme() {
  awk -v f="$1" '
    $1 == "file" && $2 == f { getline; getline; if ($1 == "sha256") print $2; exit }' \
    "$ROOT/reference/go1.24.7/README.md"
}

SHAS=""
BAD=0
check() {
  local label="$1" pin="$2" ref="$3" have refsha
  [[ -n "$pin" ]] || { echo "gen-nistec-kat: no sha256 pin for $label" >&2; exit 1; }
  if [[ -n "$ref" ]]; then
    refsha="$(sha_of "$ref")"
    [[ "$refsha" == "$pin" ]] || {
      echo "gen-nistec-kat: ${ref#$ROOT/} has sha256 $refsha but the pin for $label is $pin" >&2
      exit 1
    }
  fi
  have="$(sha_of "$4")"
  if [[ "$have" == "$pin" ]]; then
    echo "gen-nistec-kat:   $label  $have  OK"
  else
    echo "gen-nistec-kat:   $label  found $have, pinned $pin  MISMATCH" >&2
    BAD=1
  fi
  SHAS="$SHAS      $label  $have"$'\n'
}

NISTEC_MODULE="$ROOT/GoFips140Lean/Phase1/NistecSrc.lean"
FIAT_MODULE="$ROOT/GoFips140Lean/Phase1/NistecFiatSrc.lean"
for c in 224 256 384 521; do
  check "nistec/p$c.go" "$(pin_of_module "$NISTEC_MODULE" "nistec/p$c.go")" \
    "$ROOT/reference/go1.24.7/nistec/p$c.go" "$NISTEC/p$c.go"
done
for c in 224 256 384 521; do
  for f in "p$c.go" "p${c}_fiat64.go"; do
    check "nistec/fiat/$f" "$(pin_of_module "$FIAT_MODULE" "nistec/fiat/$f")" \
      "$ROOT/reference/go1.24.7/nistec/fiat/$f" "$FIAT/$f"
  done
done
check "subtle/constant_time.go" "$(pin_of_readme crypto/internal/fips140/subtle/constant_time.go)" \
  "$ROOT/reference/go1.24.7/constant_time.go" "$FIPS/subtle/constant_time.go"

if [[ "$BAD" != 0 ]]; then
  echo "gen-nistec-kat: REFUSING to regenerate: the sources in $(go env GOROOT)" >&2
  echo "gen-nistec-kat: ($(go env GOVERSION)) are not the pinned ones. Put a toolchain whose" >&2
  echo "gen-nistec-kat: files match the pins (go1.24.7 is the version of record) first" >&2
  echo "gen-nistec-kat: on PATH. Its GOROOT must be writable." >&2
  echo "gen-nistec-kat: Do NOT re-baseline by editing a pin." >&2
  exit 1
fi

GEN="$NISTEC/zz_nistec_kat_gen_test.go"
TMP="$(mktemp -d)"
cleanup() { rm -f "$GEN"; rm -rf "$TMP"; }
trap cleanup EXIT INT TERM

cp "$ROOT/tools/kat/zz_nistec_kat_gen_test.go" "$GEN"
( cd "$NISTEC" && KAT_OUT="$TMP/kat.lean" KAT_IDS="$TMP/kat.ids" KAT_COUNTS="$TMP/kat.counts" \
    go test -tags purego -count=1 -run 'TestGenNistecKAT' . > "$TMP/go.log" 2>&1 ) \
  || { cat "$TMP/go.log" >&2; exit 1; }
[[ -s "$TMP/kat.lean" ]] || { cat "$TMP/go.log" >&2; echo "gen-nistec-kat: no output" >&2; exit 1; }
SHAS="${SHAS%$'\n'}"

COUNTS="$(awk '{ printf "      %-28s %d\n", $1, $2 }' "$TMP/kat.counts")"
TOTAL="$(awk '{ s += $2 } END { print s }' "$TMP/kat.counts")"
NFN="$(wc -l < "$TMP/kat.counts" | tr -d ' ')"

# The vectors the kernel checks again, by id (function/number), in a few
# theorems; see NOTES.md for the time and memory of each. None may run a
# square root (`pNNNSqrt`, `pNNNSqrtCandidate`, `nistecP256Square`), an
# inversion or a table's `FromP3`: the functions listed here call only the
# Element methods `Mul`, `Square`, `Add`, `Sub`, `Select`, `Set` and `One`
# and `pNNNB()`. That is checked, not assumed: the generated file has a
# #guard that every one of them holds on the program with those functions
# taken out (`withoutDear`, NistecHarness.lean), where a run that reaches one
# stops. A Sqrt id is also refused here, so the list fails early.
#
# Each entry is one kernel theorem: the suffix of its Bool (`kernel<S>`),
# the infix of its name (`nistec_kat_<I>_kernel`), the curve, and the ids.
# Every P-256 or P-224 `Add`, `Double` or `AddAffine` vector costs 12 to
# 14 s and about 5 GB in the kernel alone, so they go two to a theorem.
# P-384's `Add` and `Double` (36 to 46 s, 10.9 to 12.5 GB alone) fit the
# limit but not the aim, and would make this one module a 12.6 GB process
# beside the others of a parallel `lake test`; P-521's do not fit at all.
# Both stay `#guard` only (NOTES.md).
KGROUPS=(
  "P224 p224 224 P224Point.Add/8 P224Point.Double/6"
  "P256Add p256_add 256 P256Point.Add/6 P256Point.Add/8"
  "P256Double p256_double 256 P256Point.Double/1 P256Point.Double/6"
  "P256AddAffine p256_add_affine 256 P256Point.AddAffine/2 P256Point.AddAffine/7"
  "P256Small p256_small 256 P256Point.Select/1 P256Point.Select/2 P256Point.Select/4 P256Point.Negate/1 P256Point.Negate/2 p256AffinePoint.Negate/1 p256AffinePoint.Negate/2 p256AffinePoint.Projective/1 p256AffinePoint.Projective/2"
)

# kernel_lines CURVE IDS... : the props of the ids, one per line.
kernel_lines() {
  local c="$1" id line
  shift
  for id in "$@"; do
    case "$id" in
      *Sqrt*|*Invert*|*FromP3*) echo "gen-nistec-kat: $id is not allowed in the kernel subset" >&2; exit 1 ;;
    esac
    [[ "$id" == *"$c"* ]] || { echo "gen-nistec-kat: $id is not a P-$c vector" >&2; exit 1; }
    line="$(awk -F '\t' -v id="$id" '$1 == id { print $2; exit }' "$TMP/kat.ids")"
    [[ -n "$line" ]] || { echo "gen-nistec-kat: no vector $id for the kernel check" >&2; exit 1; }
    echo "$line"
  done
}
: > "$TMP/kall"
: > "$TMP/kids"
for g in "${KGROUPS[@]}"; do
  set -- $g
  s="$1" c="$3"
  shift 3
  kernel_lines "$c" "$@" > "$TMP/k$s"
  cat "$TMP/k$s" >> "$TMP/kall"
  printf '%s\n' "$@" >> "$TMP/kids"
done
[[ "$(sort "$TMP/kids" | uniq -d)" == "" ]] || { echo "gen-nistec-kat: a kernel id is listed twice" >&2; exit 1; }
ALLK="$(cat "$TMP/kall")"
NKERNEL="$(grep -c . "$TMP/kall" || true)"
NTHM="${#KGROUPS[@]}"
KLIST="$(awk '{ printf "%s%s", (NR > 1 ? ", " : ""), $0 } END { print "." }' "$TMP/kids" \
  | fold -s -w 66 | sed 's/^/    /; s/ *$//')"

if [[ "$MODE" == check ]]; then OUT="$TMP/NistecKAT.lean"; else OUT="$ROOT/Tests/NistecKAT.lean"; fi
{
cat <<EOF
/-
  AUTO-GENERATED by tools/gen-nistec-kat.sh — do not edit by hand.

  Known-answer vectors for the nistec point functions of P-224, P-256,
  P-384 and P-521: the 31 functions in scope, translated whole from the
  pinned Go source with their helpers and run in each curve's linked
  program (\`p224Prog\`, \`p256Prog\`, \`p384Prog\`, \`p521Prog\`,
  GoFips140Lean/Phase1/NistecProg.lean) by the harnesses of
  GoFips140Lean/Phase1/NistecHarness.lean.

  Every operand below was built, and every expected value produced, by
  CALLING the real package's code from a generator compiled inside it
  (tools/kat/zz_nistec_kat_gen_test.go), built with the \`purego\` tag.
  Inputs are given as limbs, since \`SetGenerator\` is not translated; the
  generator used it, and the field's \`Invert\` for the affine 2·generator,
  only to build operands.

  Provenance
    go version   $(go env GOVERSION)
    GOARCH       $(go env GOARCH)
    build tags   purego
    sources      sha256 of each file the expected values run:
$SHAS

  Under \`purego\` the compiled files are the pinned generic ones on arm64
  and amd64 alike, and the code is pure 64-bit Go, so these are the
  linux/amd64 answers; every file above is byte-identical to its go1.24.7
  pin.

  Regenerate with tools/gen-nistec-kat.sh; \`tools/gen-nistec-kat.sh --check\`
  regenerates into a temporary file and fails if it differs from this one.
  It refuses to run against a GOROOT whose files differ by sha256 from the
  pins.

  Inputs, per curve: the point at infinity, the generator, 2·generator and
  3·generator (as \`Double\` and \`Add\` leave them), -generator, the
  generator scaled by another Z, and a zero receiver; a point added to
  itself and to its negation; every receiver aliased with an argument
  (\`q.Add(q, q)\`, \`q.Add(q, p)\`, \`q.Add(p, q)\`, \`q.Add(p, p)\`,
  \`q.Double(q)\`, \`p.Set(p)\`, \`Select\` with \`q\` as either operand or
  both, \`q.AddAffine(q, a, 0)\` and with infinity 1); \`AddAffine\` with
  infinity 0 and 1, \`Select\` and \`Negate\` with conditions 0 and 1,
  \`Negate\` on both receiver types; \`Polynomial\` at the generator's x,
  where Go checks that it equals y², and with its two arguments the same
  Element; \`Sqrt\` of a square (a root and \`true\`), of a non-square
  (\`false\`, \`e\` unchanged), of zero, and with \`e\` the same Element as
  \`x\`. \`p224Sqrt\` is not translated.

  Vectors, $TOTAL in all, over $NFN functions:
$COUNTS

  How each vector is checked
    Every vector is a \`#guard\`, evaluated by the compiled interpreter. Each
    names its operands, the operand each pointer argument points to, and
    the value of EVERY operand after the call, as Go left it: the receiver's
    new value, and each other operand unchanged (or changed, where it is the
    receiver too). A point of pointers is read through its pointers. The
    harness also requires that the call returns the receiver pointer (the
    first argument, for \`Polynomial\`), that \`_pNNNB\` is left as it was,
    and that each point of pointers still names its own coordinate cells;
    a new point (\`NewPNNNPoint\`, \`Projective\`) must be in a cell the
    call made, and \`NewPNNNPoint\`'s three coordinates in three distinct
    cells.

    $NKERNEL of them are checked a second time by the kernel, in $NTHM
    theorems (\`decide +kernel\`) and their conjunction \`nistec_kat_kernel\`:
$KLIST
    None of them runs a square root, an inversion or a \`FromP3\`: a
    \`#guard\` before the theorems checks that each holds on the program
    with those functions taken out (\`withoutDear\`), where a run that
    reaches one stops. The \`Sqrt\` vectors (253 to 519 squarings) and the
    rest are \`#guard\` only. So are P-384's and P-521's \`Add\` and
    \`Double\`. Alone in the kernel, P-384's took 36 to 46 s at 10.9 to
    12.5 GB, inside the limit but over the aim, and would make this module
    a 12.6 GB process. P-521's \`Double\` was stopped unfinished at 150 s
    and 14.9 GB, and its \`Add\` by the 16 GB watchdog at 54 s. NOTES.md
    gives the measured costs.
-/
import GoFips140Lean.Phase1.NistecHarness

open Go Go.Phase1.Nistec

namespace Tests.NistecKAT
EOF
cat "$TMP/kat.lean"
echo
echo "/-! ## The kernel subset -/"
echo
echo "-- None of the vectors the kernel checks runs a square root, an inversion or a"
echo "-- \`FromP3\`: each holds on the program with them taken out, where a run that"
echo "-- reaches one stops."
if [[ -n "$ALLK" ]]; then
  SEP="#guard [ "
  while IFS= read -r k; do
    k="$(printf '%s' "$k" | sed -E 's/(p(224|256|384|521)Prog)/(withoutDear \1)/')"
    echo "${SEP}decide ($k)"
    SEP="        , "
  done <<< "$ALLK"
  echo "        ].all id"
fi
CONJ=()
for g in "${KGROUPS[@]}"; do
  set -- $g
  s="$1" i="$2" c="$3"
  shift 3
  n="$(grep -c . "$TMP/k$s")"
  echo
  echo "/-- $n of the P-$c vectors above: $(echo "$*" | sed 's/ /, /g'). -/" | fold -s -w 78 \
    | sed '2,$s/^/    /; s/ *$//'
  echo "def kernel$s : Bool :="
  SEP="  [ "
  while IFS= read -r k; do
    echo "${SEP}decide ($k)"
    SEP="  , "
  done < "$TMP/k$s"
  echo "  ].all id"
  echo
  echo "-- The theorem below, run by the compiler first."
  echo "#guard kernel$s"
  echo
  echo "set_option maxRecDepth 100000 in"
  echo "/-- The vectors of \`kernel$s\`, checked again by the kernel: \`decide +kernel\`"
  echo "    reduces each run of the evaluator in the kernel itself. -/"
  echo "theorem nistec_kat_${i}_kernel : kernel$s = true := by"
  echo "  decide +kernel"
  CONJ+=("$s:$i")
done
echo
echo "/-- Every vector of the kernel subset, each checked by the kernel above. -/"
printf 'theorem nistec_kat_kernel :\n    ('
SEP=""
for e in "${CONJ[@]}"; do printf '%skernel%s' "$SEP" "${e%%:*}"; SEP=" && "; done
printf ') = true := by\n  rw ['
SEP=""
for e in "${CONJ[@]}"; do printf '%snistec_kat_%s_kernel' "$SEP" "${e#*:}"; SEP=", "; done
printf ']\n  rfl\n'
echo
echo "end Tests.NistecKAT"
} > "$OUT"

if [[ "$MODE" == check ]]; then
  # The two provenance lines naming the toolchain's version and GOARCH are
  # left out of the comparison: under the sha256 guard above, the files the
  # vectors come from are the pinned ones whatever the Go patch release or
  # architecture, so only the vectors and the rest of the text must match.
  # The header still records both.
  noprov() { grep -v -e '^    go version   ' -e '^    GOARCH       ' "$1"; }
  noprov "$ROOT/Tests/NistecKAT.lean" > "$TMP/old.lean"
  noprov "$OUT" > "$TMP/new.lean"
  [[ "$(grep -c '^    go version   ' "$ROOT/Tests/NistecKAT.lean")" -eq 1 && "$(grep -c '^    GOARCH       ' "$ROOT/Tests/NistecKAT.lean")" -eq 1 ]] || {
    echo "gen-nistec-kat: Tests/NistecKAT.lean does not have exactly one go version and one GOARCH line" >&2
    exit 1
  }
  if diff -u "$TMP/old.lean" "$TMP/new.lean" > "$TMP/diff"; then
    echo "gen-nistec-kat: Tests/NistecKAT.lean is up to date ($TOTAL vectors)"
  else
    cat "$TMP/diff" >&2
    echo "gen-nistec-kat: Tests/NistecKAT.lean differs from a fresh generation" >&2
    exit 1
  fi
else
  echo "gen-nistec-kat: wrote Tests/NistecKAT.lean, $TOTAL vectors ($(go env GOVERSION), GOROOT $(go env GOROOT))"
fi
