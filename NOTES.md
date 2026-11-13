# Go → Lean shallow embedding: working notes

Target: `go1.24.7` `crypto/internal/fips140`, the Phase 1 function set. Prover: Lean 4.35.0, **core
only** — Mathlib is not a dependency (see "Mathlib" below).

These notes describe the project as it now stands. The sections after the
status block are engineering records of how particular decisions were reached
and measured; they are kept because the measurements are the reason for the
decisions, but the status block, "What this does not cover" and "What is
derived, what is hand-written, what is declared" are the part to read first.

## Status

Go's `crypto/internal/fips140` at **go1.24.7** is embedded in Lean: pinned
source is normalized by checked-in code, parsed, lowered and run by an
evaluator (`Go/Semantics.lean`). Results are **proved**, **tested against
Go** (known answers) or **declared**, kept apart below.

**Coverage.** The manifest holds the inventory's 323 Phase 1 functions,
`ConstantTimeCopy`, and the callees the translated functions need.
`tools/refusals.tsv` refuses 92 of the 323, each with its reason (`call`
31, `addrOf` 26, `exprStmt` 12, `sel` 6, `binop` 7, other 10; it also holds
five lines outside the 323: `Block.Encrypt`, `Block.Decrypt`, `GCM.Seal`,
`GCM.sealAfterIndicator` and `GHASH`). Of the
231 that translate, **216 run in the evaluator**, translated whole or linked
into programs: every Phase 1 function of `subtle` (5), `nistec/fiat` (80),
`edwards25519/field` (28), `edwards25519` (49), `sha512` (7), `aes` (9) and
`aes/gcm` (7: `GCM.NonceSize`, `GCM.Overhead`, `checkGenericIsExpected`,
`initGCM`, `seal`, `reverseBits`, `ghashAdd`),
and the 31 point functions of `nistec`'s 38. With the seven of `aes/gcm` run
the fourteen functions of its core outside the Phase 1 set (`New`,
`newGCM`, `open`, the six of `gcm_generic.go`, `ghash`, `ghashDouble`,
`ghashMul`, `updateBlocks`, `ghashUpdate`) and the five callees they need
outside the package (`subtle.XORBytes`, declared, `ConstantTimeCompare`,
`ConstantTimeByteEq`, `byteorder.BEUint64`, `BEPutUint64`), linked with the
AES program (see "The GCM core, translated and run"). With sha512's seven run the
five functions of its hashing path outside the Phase 1 set (`Reset`,
`Write`, `Sum`, `checkSum`, `blockGeneric`) and the two callees they need
outside the module, `bits.RotateLeft64` and `byteorder.BEPutUint64`, all
translated from source; with aes's nine run the six functions of its block
cipher path outside the Phase 1 set (`New`, `newOutlined`,
`newBlockExpanded`, `encryptBlockGeneric`, `decryptBlockGeneric`,
`expandKeyGeneric`) and `byteorder.BEUint32` and `BEPutUint32`, likewise
(see "The AES block cipher path, translated and run"). **15 are
translations of the syntax only** (the `translate` lists in
tools/manifest.toml, in `aes`, `aes/gcm`, `bigmod`, `ecdsa`, `sha256`): no
meaning, and no theorem uses them. Nothing of `fips140` (but the declared
`RecordApproved`), `mlkem`, `sha3`, `hmac`, `rsa`, `ecdh`, `tls13`,
`pbkdf2` or `alias` translates.

**Proved.** The axiom gate passes over **2838 library theorems and 118
`Tests/` theorems** with an empty `ALLOW_NATIVE`; every footprint is within
`{propext, Classical.choice, Quot.sound}`. In substance:

* **`subtle`**: six functions of `constant_time.go`, derived from source and
  proved equal to a hand-written model, specified as in the table below.
* **Arithmetic**: generic Montgomery multiplication and squaring and modular
  add, subtract and select over `Vector UInt64 n`, at the four NIST primes
  (GoFips140Lean/Arith; "Arithmetic layer").
* **P-256 field**: the five `P256Element` methods (`Mul`, `Square`, `Add`,
  `Sub`, `Select`), run by the evaluator from the translated program, equal
  that arithmetic for every limb vector, aliased calls included; corollaries
  give the modular results for operands below p ("The P-256 gate").
* **P-224, P-384 and P-521 fields**: the same for the five Element methods
  of P-224, P-384 and P-521. P-521's `Mul` and `Square` are checked one
  Montgomery row at a time, each row a small check, and composed ("The
  P-521 field multiply, split by rows").
* **Field calls from any state**: for all four curves, a field method
  called from any state, with its pointers anywhere in the heap, gives the
  generic result (`pNNNElemStubs_sound`, through the relocation of
  GoFips140Lean/Compose/Reloc.lean), so a point function can be checked with
  each field call as one step.
* **nistec points, at the level of formulas**: `Add`, `Double` and `Select`
  of P-224, P-256, P-384 and P-521, and P-256's `Negate`, `Projective` and
  `AddAffine`, aliased calls included. For inputs below p, the result,
  decoded out of the Montgomery domain, is what the complete formulas of
  eprint 2015/1060 give (GoFips140Lean/Spec/RCB.lean, each algorithm with
  its closed form), or the chosen, negated or projective point. These are
  stated on the known-answer harness's layout ("The nistec point formulas";
  limits under "What this does not cover").
* **Point calls from any state**: for the same 15 functions, point stubs
  sound from any state (`pNNNPointStubs_sound`). A call from any state, its
  points anywhere in the heap (table entries included), gives the
  limb-level result the formula theorems are about and exactly the cells
  the body makes, when all of these hold: every point argument is a heap
  pointer (a frame pointer is declined) to a point of the expected kind;
  the points, their coordinate cells and the b cell are disjoint except as
  one of the covered aliasing patterns says; `_pNNNB` is bound to a cell
  holding b; the fuel is at least the canonical run's (3); a condition
  argument is 0 or 1; and the operands are below p. Every other call runs
  its body ("nistec point calls from any state" has the full list).
* **The complete formulas against affine addition**: for any prime p > 3
  and any b for which x³ − 3x + b has no root mod p, Algorithms 4, 5 and 6
  take points on the curve to a point on the curve whose affine image is
  the chord-and-tangent sum of the inputs' (Spec/RCBGroup.lean). The four
  NIST primes are proved prime, and their cubics root-free, by certificates
  checked in the kernel (Gate/Group.lean). Chained with the point theorems:
  for inputs below p on the curve, `Add` and `Double` of P-224, P-256, P-384
  and P-521 and P-256's `AddAffine` return a point on the curve that is the
  affine sum of the inputs ("The complete formulas against affine
  addition"). Associativity is not proved.
* **`math/bits`**: the evaluator's `Add64`, `Sub64` and `Mul64` equal what
  the lowered source of `bits.go` computes (Gate/Bits.lean).
* **The SHA-512 path's two outside callees**, translated from source and
  linked (no built-in): `bits.RotateLeft64(x, k)` gives the source's
  formula `rotateLeft64Go x k` for every word and count
  (`rotateLeft64_source`); `byteorder.BEPutUint64` writes the big-endian
  bytes of every word, at two fixed shapes only: the slice `a[0:8]` of an
  eight-byte array (`bePutUint64_source`) and the window `a[1:10]` of a
  ten-byte array, the bytes outside it unchanged (`bePutUint64_window`),
  for all contents of the array (Gate/Sha512Deps.lean). With the proofs
  below, `BEPutUint64` at any offset and length into any heap cell
  (`bePutUint64_any`, Gate/Sha512Put.lean), and the rotation equal to FIPS
  180-4's `ROTR` (`BitVec.rotateRight`) at the ten counts SHA-512 uses
  (`rotR_eq_ROTR_<n>`, Gate/Sha512Words.lean).
* **SHA-384, SHA-512, SHA-512/224 and SHA-512/256**: from the harness's
  canonical state, the constructor, the message written in any number of
  pieces of at most 2^39 bytes each, then one `Sum`, return the hash of a
  reference written from FIPS 180-4 (GoFips140Lean/Spec/SHA512.lean), for
  every message shorter than 2^61 bytes (`sha_hash` and `sha384_hash`,
  `sha512_hash`, `sha512_224_hash`, `sha512_256_hash`,
  Gate/Sha512Hash.lean). On the way: `blockGeneric` from any state on one
  block and on many (`blockGeneric_one`, `blockGeneric_many`), `Write` on
  the streaming model (`write_streaming`), `checkSum` and `Sum`. All of
  it is checked by the kernel as Lean proof terms; the schedule and the
  rounds are discharged by kernel evaluation (`kernel_rfl`) over free
  words, the rest by ordinary proofs, rewriting over a symbolic state.
  `Sum` calls the declared `RecordApproved`, so these rest on it being a
  no-op ("SHA-384/512 proved against FIPS 180-4").
* **AES-128, AES-192 and AES-256 block encryption and decryption**: from
  the harness's start state, `New(key)` for a key of 16, 24 or 32 bytes
  leaves a block whose `enc` is FIPS 197's `KeyExpansion` and whose `dec`
  is the Equivalent Inverse Cipher's schedule (`aesNew_ok`); then
  `encryptBlock` and `EncryptBlockInternal` on a 16-byte block give FIPS
  197's `Cipher`, `decryptBlock` its `InvCipher`, and decryption undoes
  encryption (`aesEncrypt_ok`, `aesEncryptInternal_ok`, `aesDecrypt_ok`,
  `aesNew_encrypt`, `aesNew_encryptInternal`, `aesNew_decrypt`,
  `aes_roundTrip`, `aesNew_roundTrip`); any other key length below 2^63
  gives `KeySizeError(len)` (`aesNew_bad`), and `BlockSize` is 16
  (Gate/AesHarness.lean). The reference is written from FIPS 197 alone
  (GoFips140Lean/Spec/AES.lean) and checked against the standard's
  appendices. On the way, `expandKeyGeneric`, `encryptBlockGeneric`,
  `decryptBlockGeneric`, `encryptBlock`, `decryptBlock` and
  `EncryptBlockInternal` are proved from any state, the block and the
  slices anywhere in the heap, `dst` allowed to alias `src`, with the
  bounds panics on short slices as theorems. Kernel-checked as proof
  terms; the ciphers are tactic proofs over a symbolic state, and only the
  table identities, the pinned bodies and a few finite side conditions are
  discharged by kernel evaluation ("AES proved against FIPS 197").
* **`Tests/`**: 84 theorems pin the tree lowering gives chosen functions
  (`*_lower_eq`; 38 of them pin the 31 translated nistec functions and
  seven of their callees), 17 re-check known answers and package-variable
  values in the kernel, 15 are loop lemmas, `p256Mul` measurements and
  one `kernel_rfl` check, and 2 prove the closed form of complete
  addition's Z by `grind` (Tests/Compose.lean).

Not proved: the other fiat functions, edwards25519, scalar multiplication,
SHA-384/512's state marshalling, AES's
`Block.Encrypt`/`Block.Decrypt` (refused) and modes, and every nistec
function that runs `Invert` or `Sqrt` have no theorem over all inputs;
their evidence is below. Nor is associativity: the point
functions are proved to agree with affine addition, not that affine
addition makes the curve's points a group.

**Tested against Go.** Each expected value comes from running the pinned Go
package. Vectors are `#guard`s (for `subtle`, `decide` theorems on the
hand-written model); some are checked again by `decide +kernel`, a theorem
about those inputs only:

| what | file | vectors | in the kernel |
|---|---|---|---|
| `subtle`, six functions | Fips140/SubtleKAT.lean | 712 | all |
| fiat field, four curves | Tests/FiatKAT.lean | 272 | the 68 of P-256 |
| edwards25519 field and scalar | Tests/Ed25519KAT.lean | 250 | a subset |
| slices, errors, calls between packages | Tests/SlicesKAT.lean | 364 | a subset |
| edwards25519 points | Tests/PointsKAT.lean | 147 | a subset |
| edwards25519 lookup tables | Tests/TablesKAT.lean | 99 | 10 |
| nistec points | Tests/NistecKAT.lean | 157 | 17 |
| the decoded point formulas, on those answers | Tests/NistecFormulas.lean | 110 of the 157 | none |
| `math/bits` | Tests/BitsKAT.lean | 576 | none |
| SHA-384, SHA-512, SHA-512/224, SHA-512/256 | Tests/SHA512KAT.lean | 1476 (1428, and 48 with `Reset`) | none |
| `bits.RotateLeft64`, `byteorder.BEPutUint64`, their callers' texts | Tests/Sha512DepsKAT.lean | 393 guards | none |
| AES block cipher path (`New`, `encryptBlock`, `decryptBlock`, `EncryptBlockInternal`, `BlockSize`) | Tests/AESKAT.lean | 1089 | none |
| the FIPS 197 reference, on those answers | Tests/AESSpec.lean | 1078 of the 1089 | none |
| the GCM core (`New`, `seal`, `open`, the counter, J0, GHASH, `XORBytes`) | Tests/GCMKAT.lean | 178 | none |
| the GCM core, NIST CAVP's vectors for AES-128, AES-192 and AES-256 | Tests/GCMCavp128.lean, GCMCavp192.lean, GCMCavp256.lean | 300, 300, 300 entries | none |

No known-answer hash is re-checked in the kernel: every SHA-384/512 vector
is a `#guard` only ("Kernel re-checks: dropped, over budget"). The hashing
path is instead proved for all inputs (above).

Package variables whose values come from Go's initialisers (edwards25519's
points, nistec's `_pNNNB`) are checked through translated functions, in
Tests/PointVars.lean and Tests/NistecVars.lean.

**Declared**: two definitions, `subtle.XORBytes` (`xorBytesFn`,
GoFips140Lean/Phase2/XorBytes.lean; the marker moved there from
`XORBytes.result`, below, which stays as the reference it is checked against)
and `fips140.RecordApproved` (`recordApprovedFn`, GoFips140Lean/Phase2/Indicator.lean:
a no-op on the modelled state, since it sets only the runtime's
per-goroutine service indicator, which nothing modelled reads). No theorem
statement names either, and the gate's `ALLOW_DECLARED_USE` is empty. The
SHA-384/512 `Sum` calls `RecordApproved`: `sum_eq_of` takes its behaviour as
the hypothesis `Go.Gate.Indicator.IndicatorNoop`, and `sum_eq`, `sha_hash` and
its corollaries discharge it through `recordApproved_eq`. No theorem names the declared
body `recordApprovedFn`: `lookup_recordApproved` identifies the linked entry with the empty function (kernel-checked), `indicatorNoop_of_lookup` runs the empty function, and `recordApproved_eq` joins them.

| Function | Modelled | Spec theorem (what, and under which hypotheses) | KAT vectors |
|---|---|---|---|
| `ConstantTimeByteEq` | derived and hand-written, bridged by `rfl` | `constantTimeByteEq_spec`: equals the equality indicator on all 65536 pairs (`decide`) | 177, plus an exhaustive check on the Go side |
| `ConstantTimeEq` | derived and hand-written, bridged by `rfl` | `constantTimeEq_spec`: equals the equality indicator on all `int32` pairs | 161 |
| `ConstantTimeSelect` | derived and hand-written, bridged by `rfl` | `constantTimeSelect_one`, `_zero`. Nothing for other `v`: Go leaves it undefined | 98 |
| `ConstantTimeLessOrEq` | derived and hand-written, bridged by `rfl` | `constantTimeLessOrEq_spec`: equals `≤`, **only for `0 ≤ x,y ≤ 2^31-1`**; `_outside_domain` shows the hypothesis is needed | 116 |
| `ConstantTimeCompare` | translated whole (calling `ConstantTimeByteEq`) and hand-written | `constantTimeCompare_spec`, and `compare_derived_spec` over the translation: `if x = y then 1 else 0`, **unconditional** | 120 |
| `ConstantTimeCopy` | derived and hand-written, bridged by induction | `constantTimeCopy_spec`: `if v = 1 then y else x`, **only for `v = 0 ∨ v = 1`** (`_undefined_v`: a counter-example at `v = 7`). `v = 1` copies `y` | 40 |
| `XORBytes` | **DECLARED, NOT MODELLED** | **none, on purpose.** Only the aliasing precondition and the length rule | none |

**Checks and trust.** `tools/normalize-go.py --check` and `--check-scope`,
`tools/shallow-go.py --check`, `tools/gen-elem-any.py --check`,
`tools/gen-p521-rows.py --check`, `tools/gen-formula-kat.py --check`,
`tools/gen-certs.py --check`, `tools/gen-sha512-kernel.py --check`,
`tools/gen-aes-tables.py --check` and `tools/gen-aes-round.py --check`
pass, as does `tools/gen-sha512-deps-kat.sh
--check`, and `tools/gen-sha512-kat.sh` run on go1.24.7 reproduces
Tests/SHA512KAT.lean's table byte for byte. The Go-to-Lean correspondence is
trusted at eight files under GoFips140Lean/Go/ (`Prelude`, `Semantics`,
`Value`, `Bits`, `Analysis`, `Program`, `Lower`, `Syntax`), pinned by sha256 in
`TRUSTED_SHA256` in tools/check-axioms.sh. None is frozen: each has been
re-pinned as the evaluator grew, every re-pin recorded by a history line in
the script. The gate enumerates the environment and fails on a named theorem
missing from its lists, in either direction. It covers `GoFips140Lean/` and
`Tests/`; `DSLean` declares no theorem today, so the first one there would
need the gate extended. The theorems are about **functional correctness
only**. The sections after the next two record how each step was reached.

### `XORBytes` is declared, not modelled — do not read it as modelled

`XORBytes` (`xor.go`) is outside the Phase 1 set and has no translation:
its body calls `alias.InexactOverlap`, which lowering refuses (its `||`,
tools/refusals.tsv), and the architecture-specific `xorBytes`. So **no
derived definition exists, and no theorem says `XORBytes` does anything.**
What exists, all in `Fips140/SubtleDerived.lean`'s `XORBytes` section, whose
header says none of it is derived from Go text:

- `XORBytes.n`, the length rule `min(len x, len y)`;
- `XORBytes.Pre`, `InexactOverlap`, `ExactOverlap`, the aliasing rule from
  the doc comment ("dst and x or y may overlap exactly or not at all"), over
  `SliceRef`; and `ShortDst`, the `dst`-too-short guard;
- `XORBytes.result`: the pointwise XOR the arch-specific core is documented
  to compute. It was the marked declared definition; the marker has moved to
  `xorBytesFn` (below), and this stays as the reference that function is
  checked against, **the specification by its own body**, and **no theorem
  restates it**;
- four small theorems about the precondition and the length rule
  (`xorBytes_alias_pre`, `_empty`, `_short_dst`, `_pre_stronger_than_body`).

One fidelity gap is known and pinned: `Pre` tests the full headers where the
body tests headers truncated to `n`, so it is **stronger** than the body's
guard: it can refuse calls Go accepts and cannot miss a panic
(`xorBytes_pre_stronger_than_body`).

Since the GCM core runs, `XORBytes` also has a form a program can link:
`xorBytesFn` (GoFips140Lean/Phase2/XorBytes.lean) is Go's `XORBytes` without
the overlap panic, with `xorBytes` written as the byte loop of its doc
comment, parsed and lowered like any translated function; it carries the
`GOFIPS: declared` marker, so `DECLARED_COUNT` is still 2. It is still
declared, not modelled: nothing derives it from the pinned `xor.go`, and the
overlap panic is not reproduced. See "The declared stand-in" in "The GCM
core, translated and run".

## What this does not cover

A reader who finds this repository should learn its limits here and not by
discovering them.

- **Constant-time behaviour is out of scope, and nothing at this layer can
  establish it.** Constant-time is a property of the *emitted machine code*, not
  of Go source: the compiler rewrites control flow, lowers carry chains and
  chooses instructions freely between releases. A theorem about a Lean model
  of the source cannot see any of that. Timing resistance
  needs binary-level tooling and is a separate workstream. Every theorem here
  is functional correctness: *what value comes out*, never *how long it took to
  compute*. The names `ConstantTime*` are Go's, and say nothing about this
  development.
- **`XORBytes` is declared, not modelled** (above). Anything this repository
  appears to say about it is the documented precondition and a hand-written
  statement of the documented result.
- **SHA-384/512 is proved under stated hypotheses.** `sha_steps` covers the
  constructor and then any sequence of `Write`, `Sum` and `Reset`, from the
  harness's canonical state: every `Write` of at most 2^39 bytes (a limit of
  the model's loop fuel, not of Go) and fewer than 2^61 bytes in the message
  at each `Sum`, counted since the constructor or the last `Reset` (Go's
  limit: `len <<= 3`). `Reset`, `Size` and `BlockSize` are proved from any
  state. State marshalling has no theorem. The theorems rest on
  `fips140.RecordApproved` being a no-op, as it is declared (the general
  forms take that as a hypothesis); nothing models the FIPS service
  indicator. No known-answer hash is re-checked in the kernel (over the 4 GB
  budget, "Kernel re-checks: dropped, over budget"). The proofs are all
  kernel-checked as proof terms; only the schedule and the rounds, over free
  words, are discharged by kernel evaluation (`kernel_rfl`), the rest by
  ordinary proofs ("SHA-384/512 proved against FIPS 180-4", "SHA-384/512: any
  sequence of Write, Sum and Reset").
- **AES is proved for the block cipher only.** `New`, `encryptBlock`,
  `decryptBlock` and `EncryptBlockInternal` are proved against FIPS 197;
  `Block.Encrypt` and `Block.Decrypt` are refused, and CBC, CTR and GCM
  have no theorem. The harness theorems take a 16-byte source (Go reads the
  first 16 bytes of a longer one; the function-level theorems cover that),
  and repeated calls on one block are covered only for a destination
  outside the block's cell ("AES proved against FIPS 197", "What this does
  not cover").
- **The modelled fragment is bounded.** The evaluator has the integer types
  `uint8`, `uint32`, `uint64`, `int8`, `int32`, `int64` and `int`, `bool`,
  arrays, structs, pointers into frames and into a heap that is never freed,
  slices (with `append`; a grown slice's capacity is unknown, and anything
  depending on it is refused; nil slices are not modelled), and an `error`
  value; expressions with Go's
  `/` and `%`, conversions, indexing, slicing, `len`, `min`, address-of,
  `new` and composite literals, `==` on comparable values, and `&&` (both
  operands evaluated: a refusal, never a wrong value, where Go would short
  circuit); statements for assignment and stores (n-way included), calls
  (methods, several results, calls between linked packages), the general
  `if`/`else` (and `switch`, lowered to an `if` chain), counted and `range`
  loops, condition loops under a loop fuel (a run out of it stops with no
  result), and `break`; package variables and read-only package tables.
  Outside it, and *refused rather than approximated*: `||`, `fallthrough`,
  labels and `goto`, strings other than a panic
  message, maps, floats, `uint16`, interfaces other than `error`, function
  values and goroutines, plus the forms behind each row of
  tools/refusals.tsv. "Refused" is enforced: out-of-fragment text fails to
  parse, is refused by lowering (a `#guard` pins each recorded refusal), or
  stops evaluation with no result, as does a run out of call fuel;
  `Tests/Rejection.lean` is the parse-level corpus. The later sections list
  the known over-refusals, places where Go gives a meaning and the model
  gives none.
- **The Go↔Lean correspondence is trusted at the eight pinned files under
  `Go/`**: `Prelude.lean` (types, conversions, assumptions A1-A5: 64-bit
  `int`, wrapping signed arithmetic, arithmetic/logical `>>`, conversions,
  `/` and `%`), `Semantics.lean` (the evaluator, its operator records and
  shift rules), `Value.lean` (values, the store, frames and the heap),
  `Bits.lean` (the `math/bits` built-ins, which Gate/Bits.lean proves equal
  to the lowered Go source, so they are about Go's source and not its
  compiled intrinsics), `Analysis.lean`, `Program.lean`, `Lower.lean` and
  `Syntax.lean`.
  The harness steps outside them, such as nistec's `loadState`, are checked
  by `#guard`s, and values taken from Go (package variables) are checked
  through translated functions. Prelude declares no operator, and
  Semantics makes these correspondences with no Prelude assumption behind them:
  the bitwise operators and the comparison primitives in the six `IntOps`
  records (including that `Int32 <` is the signed order and `UInt32 <` the
  unsigned one), `andNot` (`&^`), `min2Val`, `convVal`'s six identity
  conversions (one of which re-encodes A1), and the whole shift model
  (`shlVal`, `shrVal`), which is where Lean disagrees with Go at or beyond the
  operand width and so the most load-bearing correspondence in the
  development. The header of `Semantics.lean` lists these. All eight files
  are pinned by sha256 in the gate. Apart from the `math/bits` built-ins they
  are checked *empirically* against the real stdlib (the known answers, and
  the probe below) and not proved. The store model in
  `Go/Value.lean` is what `Derived.copy_alias_*` and `XORBytes` use, and
  Prelude's header now says so.
  - **Prelude's probe citation is resolved (Phase 0).** Prelude's
    header used to say each rule "was checked empirically ... see
    tools/goprobe", a directory that does not exist. In Phase 0 Prelude was
    edited once, deliberately (new sha recorded in the gate; it has been
    re-pinned since for further conversions, each with a history line in
    tools/check-axioms.sh), and now cites
    `tools/goprobe-shift`, adds the `uint`, `uint16` and `bool` aliases, and
    adds assumption **(A5)**: for a nonzero divisor Go's `/` and `%` agree with
    Lean's on the corresponding `IntN`/`UIntN` (truncation toward zero, the
    remainder taking the dividend's sign, `MinInt / -1 = MinInt`,
    `MinInt % -1 = 0`). A zero divisor panics in Go and is left to
    `Semantics.lean`. Its "NOT MODELLED" paragraph now points at the store
    model in `Go/Value.lean` for aliasing and the heap. A5 is pinned by
    `Tests/Prelude.lean`, whose values are read off `tools/goprobe-shift`.
  - **What the probe covers.** A3 fully; A5 (`check3`) for `int`, `int64` and
    `int32` in all four sign cases and the `MinInt` pair, plus the unsigned
    cases listed in Prelude; A2 for negation, left shift and unsigned
    subtraction but not signed `+ - *` overflow; A4 for all eight conversions,
    though `int(uint64)` is only ever fed 0 or 1, so the sign reinterpretation
    a large `uint64` would exercise is untested; and A1 directly, by printing
    `unsafe.Sizeof(int(0))` and `unsafe.Sizeof(uint(0))` (both 8). A5 covers
    `uint8`, `uint16`, `uint32`, `uint64`, `uint`, `int32` and `int`/`int64`
    exactly as listed in Prelude's "Probed:" lines.
  - **Where it was run.** The whole probe, including `check3`, was run on
    **go1.24.7 linux/amd64** (x86_64) on 2026-10-29. It was not re-run on
    darwin/arm64 at go1.24.7; the earlier darwin/arm64 run (quoted in
    `Tests/SemanticsExpr.lean`) was go1.27.3, and Prelude's header says so.
- **Aliasing is proved only in a few places.** For `subtle`, over the store
  model (slice headers `(base, off, len)` over function-valued backing
  arrays): it says what the *model* does on aliased input (sequential writes
  into shared memory, which is what Go's `x[i] = …` is), not that Go's
  `ConstantTimeCopy` is correct on aliased input; the Go source makes no such
  claim. Coverage is partial: `copy_alias_self` is exact overlap at offset 0
  only (exact overlap at a non-zero shared offset is not proved in general),
  and inexact overlap is covered by two computed instances (forward and
  backward) and not a general theorem. For the field methods of all four
  curves, the aliased calls
  (`e.Mul(e, e)` and the like); and for the nistec points, the aliased calls
  Go makes (`p.Add(p, t)`, `p.Double(p)`, the table lookup's
  `p.Select(p1, p, c)`, P-256's `p.AddAffine(p, t, c)` and the others in
  "The nistec point formulas"), on the harness's layout, and from any state
  for the aliasing patterns the point stubs cover. Elsewhere aliasing
  is exercised only by the aliased known-answer vectors.
- **`< 2^63` size bounds.** The two loop bridges carry `x.size < 2^63` and the
  model genuinely disagrees with the transliteration beyond it (a counter
  past `2^63` wraps negative). Unreachable in fact (8 exabytes); recorded
  because dropping it would make the theorem false.
- **The `< 2^61` message bound of SHA-384/512.** Go counts a digest's
  bytes in a `uint64` and `checkSum` shifts the count left by 3, so beyond
  2^61 bytes the bit length written into the padding wraps and Go's result
  is no longer FIPS 180-4's hash; `sha_hash` carries the bound, and it is
  real, not a proof convenience. Beside it, each `Write` piece of at most
  2^39 bytes (2^32 blocks, the loop fuel of a callee's condition loop), and
  `blockGeneric_many`'s `128 * n < 2^63` (the slice length as an `int`).
- **The grammar is not proved injective.** `(a)` and `a` parse to one tree, and
  the print direction (`toExternal`) cannot round-trip the fragment. A rule that
  parses correctly but non-injectively would be caught by neither the
  exact-AST assertions nor the KAT. See "`toExternal` cannot round-trip".
- **One Go version.** Everything is pinned to go1.24.7. `constant_time.go`
  differs in go1.27.3 (sha256 `00dedee2…` against `2ff54c8b…`); nothing here
  says anything about that file.
- **Part of the module, and few theorems.** Of the Phase 1 set, 107
  functions are refused and 23 translate as syntax only (see "Status"), and
  nothing outside the set is attempted beyond the callees the translated
  functions need. Untranslated, for example: nistec's `SetBytes`, `Bytes`,
  `ScalarMult` and P-256 generator table, and the edwards25519 point
  decoders. Functional-correctness
  theorems about translated Go exist for `subtle`, `math/bits`' `Add64`,
  `Sub64` and `Mul64`, the field methods of P-224, P-256, P-384 and P-521,
  and the nistec point functions listed
  in the next item only; for everything else that runs, the evidence is
  known answers on chosen inputs, which can miss a bug that no vector
  reaches.
- **The nistec point theorems stop at affine addition; from states other
  than the harness's they are carried by stubs, under conditions.** They
  say what `Add`, `Double`, `Select` (P-224, P-256, P-384, P-521) and
  P-256's `Negate`, `Projective` and `AddAffine` compute
  ("The nistec point formulas"), and for `Add`, `Double` and `AddAffine`,
  on inputs on the curve, that the result is the affine sum ("The complete
  formulas against affine addition"):
  - **Agreement with affine addition, not the group structure.** The
    decoded result is what the complete formulas of eprint 2015/1060
    (Algorithms 4, 5 and 6) give on the decoded inputs. For inputs on the
    curve (`ProjOnCurve`, and `OnCurve` for `AddAffine`'s affine operand
    when `inf = 0`), the result is on the curve and its affine image is the
    chord-and-tangent sum `affAdd`. That `affAdd` is associative, so that
    the points form a group, is **not proved**; a `#guard` checks it over
    one small field (p = 11) only. Inputs off the curve have only the
    formula-level theorems. `Select`, `Negate` and `Projective` state exact
    results and have no affine corollary. Scalar multiplication and
    everything that runs `Invert` or `Sqrt` have no theorem.
  - **The formula and affine theorems are stated over the known-answer
    harness's heap layout; stubs carry the results to other states.** Each
    formula theorem is about a call made by `nCall` (or `nFresh`) on the
    heap the harness builds: the operand cells, then for P-224, P-384 and
    P-521 the coordinate cells, then `_pNNNB`, with fuel `nistecFuel`. For a
    call from any other state (other frames below it, its points in table
    entries or among other cells, other globals bound), the point stubs
    (`pNNNPointStubs_sound`, "nistec point calls from any state") give the
    limb-level result (`addL`, `doubleL`, …) and exactly the cells the body
    makes, but only under their conditions: the points, their coordinate
    cells and the b cell disjoint as one of the covered aliasing patterns
    says, `_pNNNB` bound to a cell holding b, fuel at least 3, a condition
    0 or 1, the operands below p. A call outside them runs its body, and
    nothing says what it computes. The decoded formula and affine-sum
    statements are not restated for calls from other states; they follow
    from the limb-level theorems (`addL_dec` and its siblings) in a step
    that is not written.
  - **The stub precondition.** The field stubs answer a call only when
    every pointer argument is a heap pointer to an Element, any two
    pointers are equal or disjoint, two levels of fuel are left and a
    `Select` condition is 0 or 1; otherwise the call runs its body. Every
    field call in the point functions above meets this (the kernel checks
    would be refused otherwise), so it is not a hypothesis of their
    theorems. But a function whose field calls take a frame pointer, or
    pointers that partly overlap, could not be checked this way.

## What is derived, what is hand-written, what is declared

Three different kinds of artefact, kept visibly apart because they carry
different amounts of trust.

**Derived from pinned Go text** (nothing hand-written between the Go bytes and
the definition):

    reference/go1.24.7/constant_time.go   pinned, sha256-gated
      → tools/normalize-go.py             checked-in, applied, CI-checked
      → Fips140/SubtleSrc.lean            GENERATED, never hand-edited
      → the `go` grammar (parse)          Go/Grammar.lean, via DSLean
      → Go.runFn (run)                    Go/Semantics.lean
      → Fips140/SubtleDerived.lean        the six derived definitions

The normalization is mechanical and small (tab expansion, dedent, `;` as a
statement *separator*) plus two named per-function rewrites on `Compare`
(`inline-call`, `typed-zero`). `GoSrc` is the byte-exact source; `Src` and
`Fragment` are the normalized forms, and the generated file `#guard`s which
functions needed which rewrite.

**Hand-written, and why each is hand-written:**

- `Go/Prelude.lean` — the trusted correspondence for types and conversions.
  It *has* to be written by hand: it states how Go's integer types map to
  Lean's, the conversions between them, and the assumptions A1-A5 about
  width, wrapping, shifts, conversions and `/` and `%`. It declares no
  operator; the operator and shift rules live in `Go/Semantics.lean`.
- `Go/Syntax.lean`, `Value.lean`, `Semantics.lean`, `Analysis.lean`,
  `StmtBuilders.lean`, `Loop.lean` — the fragment's AST, values, evaluator and
  the loop-to-fold theorem. The evaluator is partial by design: `none` means
  "outside the fragment or ill-typed", a decision and never an omission.
- `Go/Grammar.lean` — the rule table (DSLean `external go`). Precedence is
  Go's, not Lean's: `^(v-1)&x | (v-1)&y` must associate as Go does.
- `Go/Idioms.lean` — branch-free idiom lemmas (the borrow idiom, the mask
  recombination), proved once for reuse.
- `Fips140/Subtle.lean`, namespace `Legacy` — the six transliterations written
  by hand *before* the derivation existed. They are kept on purpose as the
  second, independent route. Letting a derived definition take their names, or
  deleting them, would turn every bridge theorem into `rfl` by a rename rather
  than by a decision. The specs are stated over them.
- The specs and the bridge theorems themselves.

**Declared** (an assertion, not a parse and not a theorem):

- `XORBytes.result` (marked `-- GOFIPS`) and the `XORBytes` precondition
  definitions, described above. This is the *only* declared artefact.

**Generated:** `SubtleSrc.lean` (`tools/normalize-go.py --emit`; CI runs
`--check`) and `SubtleKAT.lean` (`tools/gen-kat.sh`). Neither is hand-edited. A
hand edit to either is a defect by construction.

### What the DSLean port needed

`DSLean/` is vendored from the artifact of Rowney, Ahuja, Avigad and Welleck,
"DSLean: A Framework for Type-Correct Interoperability Between Lean 4 and
External DSLs" (FMCAD 2026; doi:10.5281/zenodo.22145618), via TWISTED-lean,
CC BY 4.0 (`DSLean/LICENSE.md` and the attribution header carried verbatim).
It was carried from Lean 4.33 to 4.35.0 with no change forced by the toolchain.
Local changes are marked `-- GOFIPS` (mirroring TWISTED's `-- TWISTED`) and
there are **eleven** (1 to 4 are Phase 0's, 5 to 11 are Phase 1's; the list
below gives 1 to 8, and 9 to 11 are under "DSLean changes Phase 1
needed"):

1. **Mathlib removed** (`ExternalToLean/Elaboration.lean`): the `import
   Mathlib.Data.Real.Basic` and the real-literal equivalence built from
   `q(1.0 : Real)`. The only Mathlib use in DSLean, and a Mathlib-free build is
   a requirement. Nothing is lost: the Go fragment has no real literals.
2. **Argument precedences track `options.precedence`** (`ExternalToLean/
   Parsing.lean`, `addPrecedences`): upstream ships `let prec := prec +
   options.precedence` commented out, which leaves only two reachable levels.
   Go has five binary levels. Without this, `^(v-1)&x | (v-1)&y` parses as a
   single `bnot` at the root, a different function and a silently wrong model.
3. **A `cat` with atoms on both sides takes upstream's own flat 60**
   (`Parsing.lean`): without it `s[1 - 1]` fails to parse though Go needs no
   parenthesis. **This one is NOT opt-in** — it fires on any category with an
   atom on each side, in every DSL.
4. **`identCast`** (`Command.lean`, `ExternalToLean/Elaboration.lean`,
   `ExternalToLean/Main.lean`, `LeanToExternal/Main.lean`): a parsed identifier
   elaborates to `f "name"`, so identifiers can be data (`GoExpr.var "x"`)
   rather than Lean names. Opt-in; a DSL without it behaves as upstream.
5. **Bounded elaboration depth for same-kind chains**
   (`ExternalToLean/Main.lean`, `elabExternal`): a chain of nodes of one
   syntax kind, such as a statement list's `;` nodes, is elaborated bottom-up
   in a loop when the rule's target has no binder, so statement count no
   longer counts against the depth cap of 1000. The cap is unchanged. Not
   opt-in. The value produced is identical to upstream's; only which error
   is reported when a chain holds several, the order of messages, and
   metavariable numbering in messages can differ (detail below).
6. **Go integer literals** (`Command.lean`, `Utils/Datatypes.lean`,
   `ExternalToLean/Elaboration.lean`, `ExternalToLean/Main.lean`):
   `(numberSyntax := "go")` on an `external` declaration makes its numerals
   decode by Go's `int_lit` rules (hex, octal, binary, legacy octal, `_`
   placement), refusing a spelling Go refuses (`08`). Opt-in; a DSL without
   the clause keeps upstream's `String.toNat?`. `Go/Grammar.lean` declares
   it.
7. **A dotted identifier is re-parsed, never handed to `identCast`**
   (`ExternalToLean/Main.lean`, `elabExternal`): Lean's tokenizer reads
   `c.f` as one identifier, so a DSL whose identifiers are data received
   `"c.f"` as one name. The parts are re-parsed as `c . f` in the DSL's own
   category and that parse is elaborated, so the DSL's own `.` rule decides
   what a dotted name means; with no rule that parses the parts, the
   identifier is refused. Applies only to a DSL that declares `identCast`.
   The Go grammar's selector rule turns `c.f` into `sel (ident "c") "f"`.
8. **Go's lexical pre-scan** (`Command.lean`, `Utils/Datatypes.lean`,
   `ExternalToLean/Elaboration.lean`, `ExternalToLean/Main.lean`):
   `(lexicalSyntax := "go")` makes `parseExternal` scan the input before
   Lean tokenizes it, so Lean's comment openers cannot silently eat Go text.
   Outside literals it refuses a slash-minus pair and rewrites Go's `--` to
   the reserved spelling `~-~`. Opt-in; `Go/Grammar.lean` declares it.

Changes 2 and 3 look like upstream bugs and are worth reporting upstream.
`DSLean/Examples.lean` also carries two `-- GOFIPS` spelling fixes (`ℤ` is
Mathlib notation; two Mathlib-only linter options dropped). Two further patches
(expected-type propagation in `fromExternal`, and a `String`-slot route for the
statement builders) were written, measured and **reverted**; they are recorded in
full below so they can be re-applied, and the tree does not carry them.

Constraints on *using* DSLean that are not patches: `external go` must be
declared at the top level, outside `namespace Go`; and `toExternal` cannot
print numerals or statement lists (upstream gap, not fixed).

### The claims, and how they interact

Four different claims; each catches what the others miss.

- `Subtle.lean` proves **the Lean model satisfies its specification**.
- `SubtleKAT.lean` proves **the Lean model agrees with Go** on a finite vector
  set (and exhaustively for `ConstantTimeByteEq`).
- `SubtleDerived.lean` proves **the model derived from the Go SOURCE TEXT agrees
  with the hand-written transliteration for all inputs** (modulo the `< 2^63`
  bound on the two loop bridges) — two independent routes from one file
  reaching the same answer. It also carries the derived-side KAT, the
  loop-to-fold instances and the aliasing results.
- The axiom gate proves **none of the above rests on a native or `sorry`
  axiom**.

A faithful model of the wrong function passes the KAT and fails the spec. An
unfaithful model of the right function passes the spec and fails the KAT. A
grammar and a transliteration could agree with each other and both be wrong
about Go, which is why the bridge does not subsume the KAT; and the KAT checks
the transliteration on finitely many vectors where the bridges hold for all
inputs, which is why the KAT does not subsume the bridge.

"Derived" means built from the Go source text by `tools/normalize-go.py` plus
the `go` grammar plus `Go.runFn`, and bridged to the transliteration by a
`<name>_derived_eq` theorem. See "The derived definitions".

**`constant_time.go` has SIX functions, not seven.** The design notes' prose says
seven; the seventh name is `XORBytes`, which is in a different file. Nothing is
missing from the six.

## The axiom story — resolved

**`bv_decide` is not axiom-free.** It discharges its SAT certificate with
`nativeEqTrue` (`Lean/Meta/Tactic/BVDecide/Prover/Bitblast.lean:39`), minting
a per-theorem `..._native.bv_decide.ax_*` axiom and moving the LRAT check out
of the kernel into compiled code. There is no kernel-checked mode to switch
on — it is how the tactic works.

It was removed from the development entirely (as of the later tree; see
"Decision 2" below for the policy that now applies). Two replacements:

1. **Small domains → `decide`.** Lean core has
   `BitVec.instDecidableForallBitVec` but no `Decidable` forall for `UInt8`.
   `Go/Decide.lean` bridges the two, after which a two-variable `uint8` goal
   closes in ~48s with `[propext, Quot.sound]`.
2. **Everything else → hand proofs over `Go/Idioms.lean`.** The borrow idiom
   (`sub_one_shiftRight_63`) is the content of `ConstantTimeEq`: for a value
   already known to fit in 32 bits, subtracting one and reading bit 63
   decides whether it was zero, because only `0 - 1` borrows that far. The
   32-bit-range hypothesis is what makes it sound — without it, anything with
   bit 63 already set would also report 1. Proof is `omega` after pushing
   through `UInt64.toNat`.

   These idioms recur across `subtle`, `bigmod`, `nistec` and `mlkem`, so they
   are proved once in their own module rather than per call site.

`tools/check-axioms.sh` enforces the policy and `ALLOW_NATIVE` is empty.
Adding an entry means accepting a native axiom and has to be a deliberate
edit. See "The axiom gate and CI" below for how the gate is built and
what it covers.

**Decision 2 (2026-10-29): native tactics are allowed, by name.** `bv_decide`
and `native_decide` may be used for a theorem that is listed in `ALLOW_NATIVE`
in `tools/check-axioms.sh`, and for no other. Such a theorem rests on Lean's
compiler as well as its kernel, which is why each one is named: the set stays
visible and countable, and adding to it is a deliberate edit. `ALLOW_NATIVE`
stays empty in Phase 0, because nothing in Phase 0 needs it. The gate's
mechanism is unchanged; only the policy text changed. The 2026-10-28 design
records this as Amendment 4, and the 2026-10-29 design gives the reasoning.

**Gate regression-tested.** Reintroducing `bv_decide` on `constantTimeEq_self`
makes the gate fail with the right message. Note that testing it on
`constantTimeSelect_one` does *not* — bv_decide closes that goal by
normalization without ever calling the solver, so it mints no native axiom and
the gate stays green either way. Any future test of the gate needs a goal that
genuinely reaches the SAT solver. (A later pass re-ran this against the rebuilt gate,
in a scratch copy of the tree; the gate printed
`Go.Fips140.Subtle.constantTimeEq_self._native.bv_decide.ax_1_5` and failed.)

## Mathlib

Removed entirely. It was added, then found not to be load-bearing: it does
**not** supply `Fintype UInt8`, so it was never what unlocked `decide`, and the
hand proofs need only `omega` and `simp`, both core. Dropping the imports took
the build from 3143 jobs to 8. DSLean's one use of it (`Real`, in a
scientific-literal pattern) was then cut, which let the `[[require]]` go too;
see "DSLean vendoring" below.

If a later change wants Mathlib back (the field-arithmetic specs were the
expected reason), re-add the require pinned to the tag matching
`lean-toolchain`, bumped in the same commit as the toolchain. Qq's pin then
needs to agree with Mathlib's manifest entry again (same url without `.git`,
same rev), or `lake exe cache get` fails to fetch.

## The KAT harness

`tools/kat/zz_kat_gen_test.go` is compiled **inside** the real
`crypto/internal/fips140/subtle` package — `tools/gen-kat.sh` copies it into
GOROOT, runs it, and removes it on exit. The expected values come from calling
the actual stdlib functions, not a vendored copy. The generated file records
the Go version, GOARCH, and the sha256 of `constant_time.go` (`2ff54c8b…`).

**`tools/gen-kat.sh` refuses to run against any other stdlib.** Before it
touches GOROOT it compares the toolchain's `constant_time.go` and `xor.go`
against the pinned shas and, on any mismatch, exits 1 naming both. This is a
real hazard and not a hypothetical one: go1.27.3 is installed on this machine,
its `constant_time.go` is a different file (`00dedee2…`), and without the guard
the script silently regenerated the vectors against it. (An earlier version of
this note said the hash "stops matching" and the vectors "are stale"; nothing
enforced that. The sha gate that exists elsewhere, `normalize-go.py --check`,
guards the *derived text*, not the KAT. The generator and the generated
`SubtleKAT.lean` header carried the same false sentence for a while longer and
were corrected at the end, to point at this guard.) The check is on the file's sha rather
than `go version` because the file is what the derivation consumes. The pins
in the script are themselves cross-checked against `reference/go1.24.7/`, so
editing only the script cannot move them. Regeneration therefore needs a
go1.24.7 toolchain with a writable GOROOT (the script writes a test file into
the stdlib package); one fetched through `GOTOOLCHAIN` lives in the read-only
module cache and will not do.

Note: importing `crypto/sha256` from inside that package creates an import
cycle back through `cbc.go`, so the hash is computed outside and passed in
via `KAT_SRC_SHA`.

712 vectors over six functions: structured edge cases (0, 1, ±MAX, ±MIN,
length mismatches, empty slices) plus a deterministic pseudorandom sample
(seed 20261028), with equal-pairs forced so the interesting branch is covered.

`ConstantTimeByteEq` is handled better than by sampling: the generator checks
exhaustively on the Go side that it is the equality indicator over all 65536
pairs, and Lean proves the same statement exhaustively of the model.
Agreement on the whole domain follows transitively.

**Mutation-tested.** Both directions verified to fail: corrupting one expected
value in the vector file, and breaking the model itself (`>>> 31` → `>>> 30`).

`ConstantTimeLessOrEq` vectors stay inside the documented domain
(0 ≤ x,y ≤ 2^31−1). Outside it the Go doc comment says behaviour is undefined,
and it genuinely disagrees with `≤` there — `le(MinInt32, 0)` returns 0.
Pinning that would encode an accident as a requirement.

## Go semantics, confirmed empirically

Lean core agrees with Go on every point below, which is why the embedding is
a transliteration rather than a translation:

- `int` and `uint` are 64-bit on amd64/arm64.
- Signed overflow wraps two's-complement (Go spec guarantees this; unlike C).
- `>>` is arithmetic on signed operands, logical on unsigned. Lean's `>>>`
  matches on both `IntN` and `UIntN`.
- `uint32(uint8)` zero-extends; `uint32(int32)` reinterprets;
  `uint64(uint32(int32(-1)))` = `0x00000000FFFFFFFF`, *not* `0xFFFF…FFFF`.
  This reinterpret-then-zero-extend path is load-bearing in `ConstantTimeEq`
  and is the easiest thing in the file to get wrong.
- `byte(v-1)` truncates the low 8 bits of a 64-bit value.
- `^x` is unary bitwise NOT in Go, not xor.

Two gaps between Go and Lean core, both handled in `Go/Prelude.lean`:

1. No `Int64.toUInt8`. Truncation goes via `.toUInt64.toUInt8`.
2. The xor typeclass is not named `Xor`; use the `^^^` notation directly.

## Open questions

1. **`XORBytes` has no model.** Giving it one needs, at minimum, a call
   constructor in `GoExpr`, slice expressions, an address-of, `||`, and a
   per-architecture story for `xorBytes`, which is assembly. None of that is
   needed by the six functions in `constant_time.go`. Until then it stays
   declared.
2. **Is `XORBytes.Pre` worth tightening?** It is stronger than the body's guard
   (see Status). Re-indexing it by `n` over truncated headers would be modelling
   work on a function this repository declines to model, for a predicate whose
   only consumers are the declared theorems.
3. **Multi-statement loop bodies.** CLOSED in Phase 1. The `for` body
   held exactly one statement because the delimited slot refused the
   sequencing node. DSLean change 10, the block-body slot (opt-in, on the
   `for` rule only), lets the body take a `;`-separated list; see "10. The
   block-body slot" under "DSLean changes Phase 1 needed".
4. **Printing.** `toExternal` cannot print numerals or statement lists, and the
   identity paren rule makes exact source round-trip impossible. The evidence
   that replaced it is weaker in one specific way: nothing catches a rule that
   parses correctly and is non-injective.
5. **Other packages.** Nothing beyond `subtle` is embedded.

(Closed since the first slice: the aliasing question for `ConstantTimeCopy` was
answered by *measurement* in the store model — see the aliasing section; the
specs for `LessOrEq`, `Compare` and `Copy` exist; and the staleness check for
the KAT is enforced by `tools/gen-kat.sh`, no longer a note about CI.)

## Layout

```
GoFips140Lean.lean                   root module; every library module must be
                                     reachable from it (imported here directly
                                     or through another module; Go/StmtBuilders
                                     arrives via Go/Grammar). The gate's rule is
                                     REACHABILITY: an unreachable file is
                                     invisible to the enumeration and fails it
GoFips140Lean/Go/Prelude.lean        trusted Go↔Lean correspondence (sha-pinned)
GoFips140Lean/Go/Syntax.lean         GoExpr / GoStmt abstract syntax
GoFips140Lean/Go/Value.lean          GoValue, SliceRef, Store, State
GoFips140Lean/Go/Semantics.lean      the evaluator (partial by design); also TRUSTED
                                     (operators, shifts); frozen as of branch end
GoFips140Lean/Go/Analysis.lean       static analyses over the AST (loop-bound safety)
GoFips140Lean/Go/Loop.lean           forCount = fold over List.range (success criterion 3)
GoFips140Lean/Go/Grammar.lean        the `external go` rule table
GoFips140Lean/Go/StmtBuilders.lean   targets of the statement rules, + containsReject
GoFips140Lean/Go/Decide.lean         kernel-checked decision procedures
GoFips140Lean/Go/Idioms.lean         reusable branch-free idiom lemmas
GoFips140Lean/Go/Sexp.lean           s-expression printer for GoExpr/GoStmt (the Lean side of
                                     the AST oracle)
GoFips140Lean/Generated/AstTable.lean AUTO-GENERATED list of the derived <name>Ast terms
                                     — do not hand-edit
PrintAsts.lean                       `lake exe print-asts`: every derived Ast as an s-expression
GoFips140Lean/Fips140/Subtle.lean    transliteration (namespace Legacy) + specs
GoFips140Lean/Fips140/SubtleSrc.lean AUTO-GENERATED Go text + parses — do not hand-edit
GoFips140Lean/Fips140/SubtleDerived.lean  derived definitions, bridges, aliasing, XORBytes (declared)
GoFips140Lean/Fips140/SubtleKAT.lean AUTO-GENERATED vectors — do not hand-edit
Tests/                               #guard / #guard_msgs / example files (lean_lib `Tests`)
Tests/Prelude.lean                   the Prelude's integer rules and A5, as values printed
                                     by tools/goprobe-shift
Tests/Sexp.lean                      the s-expression printer's format
DSLean/, DSLean.lean                 vendored DSLean (CC BY 4.0)
reference/go1.24.7/constant_time.go  the pinned source of record, sha256-gated; DERIVED from
reference/go1.24.7/xor.go            pinned, but NOT derived (see Status)
tools/build-watcher.sh               same protocol as the other projects
tools/check-axioms.sh                axiom gate (library + Tests/); ALLOW_NATIVE is empty
tools/manifest.toml                  the pinned Go files, and which functions are derived
tools/manifest.py                    loads and verifies the manifest (sha256 pins, strict keys)
tools/goscan.py                      Go tokenizer: comments, strings, runes, function finder
tools/normalize-go.py                generates SubtleSrc.lean and AstTable.lean; --check and
                                     --selftest run in CI
tools/go-oracle/                     Go program: function-body ranges and ASTs from go/parser
tools/oracle-check.sh                runs the two oracles and their mutation tests
tools/purego-files.sh                the purego file list, for a go1.24.7 GOROOT only
tools/oracle-fixtures/               fixture Go files and the expected body ranges
tools/fips-inventory/                reproduces the roadmap's function counts (run.sh)
tools/goprobe-shift/                 the probe behind the Prelude's integer rules
tools/gen-kat.sh                     regenerates the vectors; refuses a non-pinned stdlib
tools/kat/zz_kat_gen_test.go         the generator, compiled inside the stdlib package
.github/workflows/lean_action_ci.yml normalize --check and --selftest; bodies and
                                     mutation-bodies oracles; lake build and lake test;
                                     asts and mutation-asts oracles; axiom gate
```

**Three generated files, two generators, and none is ever hand-edited.**
`SubtleSrc.lean` and `Generated/AstTable.lean` come from
`tools/normalize-go.py --emit` and CI runs `--check` on both; `SubtleKAT.lean`
comes from `tools/gen-kat.sh`, which needs a go1.24.7 toolchain and refuses any
other. A hand edit to any of them is a defect by construction.

Note: unlike TWISTED-lean, the lake project is at the repo root rather than
under `lean/`, so the watcher's default action is `lake build` in place.

## The Phase 0 tooling

Phase 0 adds no coverage. It adds what later phases check themselves against.

**The manifest.** `tools/manifest.toml` lists each pinned file (path, sha256
over the original bytes, package) and, for a file that is derived, its output
module, namespace, and functions (name, prefix, parameters, and any fragment
rewrites, each with a tag and a reason). `tools/manifest.py` loads it and
refuses an unknown key, a missing field, a pinned file whose sha256 differs, and
a function absent from its file. `constant_time.go` is derived; `xor.go` is
pinned only. There is no path that skips a function and continues.

**The tokenizer.** `tools/goscan.py` works on bytes and reports UTF-8 byte
offsets, as go/token does. It understands line and block comments, interpreted
and raw strings, and rune literals, and from them finds each top-level
function and its body. It is not a parser. An unterminated comment, string or
rune is an error naming the offset.

**What the normalizer refuses, and why.** It strips comments, so a comment
neither takes a `;` nor counts as a statement. It refuses a body containing a
RAW string and nothing else at this stage: a raw string can span lines, and a
`;` inserted inside one by the earlier line-based pass changed its value while
the result still parsed (measured; a silent miscompile). The guard stays. Interpreted
strings pass through to the grammar, which refuses any it cannot parse.
Refusing them would refuse `ConstantTimeCopy`'s
`panic("subtle: slices have different lengths")`. Separators are placed from
goscan's token stream (`goscan.tokens`) by `insert_separators`
(`tools/normalize-go.py`), using Go's own automatic-semicolon rule: a `;` after
a token that can end a statement (`ends_stmt`) when the next token starts a
line (`nl_before`). The rule is lexical and ignores brackets and braces. A `;`
that would land before a closing `}` or at the end of the body is then dropped,
because the grammar treats a trailing separator as an error. A multi-line
composite literal, call or expression gets no separator inside it: gofmt ends
every broken line in a comma or an operator, which cannot end a statement.

**The two oracles.** Go's toolchain never produces a derived definition; it is
only compared against. `tools/oracle-check.sh` runs both.

* `bodies GOROOT` compares function-body byte ranges. `go-oracle bodies` (using
  go/parser) and `normalize-go.py --bodies` (using goscan's `find_functions`,
  which the normalizer's own body extraction also uses, so there is one
  discovery implementation) each list every function with a body, over the whole
  go1.24.7 `purego` tree of `crypto/internal/fips140` (from
  `tools/purego-files.sh`) plus the manifest's pinned files, and the lists are
  diffed. It needs a go1.24.7 GOROOT. `purego-files.sh` (so `bodies`) requires the
  first line of `$GOROOT/VERSION` to be `go1.24.7` as well as the bytes of two
  pinned sources, because a patch release such as go1.24.13 keeps those two files
  byte-identical while others may differ. Success prints
  `oracle-check: bodies PASS (807 functions)`.
* `asts` compares what the project computes with what go/parser sees. `lake exe
  print-asts` prints every derived `<name>Ast` as an s-expression;
  `go-oracle asts` parses `normalize-go.py --fragments` with go/parser and prints
  the same format; the two are diffed. It reads only fragment text, so it takes
  no GOROOT, skips the VERSION check, and uses the `go` on `PATH` (it prints that
  `go version`). CI runs it under `setup-go` 1.24.7. Since Phase 1 it
  also checks `tools/oracle-fixtures/asts-fixtures.json` (named
  `asts-exprs.json` until statements were added), fragments for grammar
  forms the derived functions do not use: `go-oracle asts` renders them, and
  `fromExternal go` parses them in a Lean file generated from the same JSON,
  so the two sides cannot drift; any difference or refusal fails the check.
  It also checks the normalization pass: `--fragments` carries each function's
  ORIGINAL body (byte-exact from the pinned file, as in `GoSrc`) beside its
  fragment, `go-oracle asts` renders both in the function's real signature,
  and `render(original) == render(fragment)` is required for every function
  without a fragment rewrite. That puts comment stripping, `;` insertion,
  dedent and slash-minus spacing under Go's own reading of the text. The one
  function with rewrites, `subtle.ConstantTimeCompare` (`inline-call`,
  `typed-zero`), differs from its original on purpose and is skipped, named on
  stderr with its tags. Measured: 323 compared, 1 skipped, all equal; the
  PASS line reads `oracle-check: asts PASS (324 functions; originals: 323
  compared, 1 skipped)`. A mismatch exits 1 naming the function.
* `mutation-bodies GOROOT` and `mutation-asts` prove each comparison can fail:
  the unmutated run must pass, then a deliberate fault (`bodies-off-by-one`;
  the first `(lit 1)` printed as `(lit 2)`) must be caught as a disagreement and
  not as a crash. They exit 0 only if it is.

Run them from the repository root:

```
tools/oracle-check.sh asts
tools/oracle-check.sh mutation-asts
tools/oracle-check.sh bodies "$(go env GOROOT)"          # go1.24.7 only
tools/oracle-check.sh mutation-bodies "$(go env GOROOT)"
```

**Exit codes.** For `oracle-check.sh`: 0 is agreement; 1 is a disagreement, a
refusal by either producer (the normalizer, or `go-oracle` on a file or
construct it will not take), a pinned file that differs from the manifest, or a
mutation that went unnoticed; 2 is that the check could not run (bad arguments,
the wrong toolchain, a failure to build `go-oracle` or `print-asts`). The same
convention holds in `asts` and `bodies`. `go-oracle` itself exits 1 on a refusal
and 2 on bad arguments; `normalize-go.py` exits non-zero with a message on any
refusal.

**Known gaps in the kept grammar, parked for Phase 1.** Neither affected a
pinned function, and the AST oracle would have caught either. Both are now
fixed.

* Octal: the grammar decoded `017` as 17; Go gives 15. Fixed in Phase 1
  (DSLean change 6).
* Dotted names: `c.f` parsed as one ordinary variable and the evaluator bound
  it (`c.f := uint32(3); return c.f` gave `ok 3`), though Go rejects the
  program. Fixed in Phase 1: a dotted name is a selector (DSLean
  change 7 and the grammar's selector rule), and `c.f := …` fails to parse.
  See `Tests/Rejection.lean`, "`s.field`, a dotted name".

**Prelude and its probe.** The Prelude's one unfreeze landed in two commits,
ff5739c and 648588f (file sha256 278ee307… and then 1ee57def…): a recheck
tightened A5 and A1 after the first. It is pinned at sha256 `1ee57defdcc3f0b66956f60720e79ea87ae373acb086610d68f4f0e4d3d035f6`.
`tools/goprobe-shift`'s `check3` (the `/` and `%` cases for A5, and the
`unsafe.Sizeof` lines for A1) was run on the version of record:

```
$ /usr/local/go1.24.7/bin/go version
go version go1.24.7 linux/amd64
$ uname -m
x86_64
$ GOTOOLCHAIN=local /usr/local/go1.24.7/bin/go run .      # in tools/goprobe-shift
...
-- round 3: / and % --
int(-7) / 2 = -3
int(-7) % 2 = -1
int(7) / -2 = -3
int(7) % -2 = 1
int(MinInt) / -1 = -9223372036854775808
int(MinInt) % -1 = 0
int32(-7) / 2 = -3
int32(-7) % 2 = -1
int32(7) / -2 = -3
int32(7) % -2 = 1
int32(MinInt) / -1 = -2147483648
int32(MinInt) % -1 = 0
uint32(7) / 2 = 3
uint16(7) % 4 = 3
uint(7) / 2 = 3
uint8(7) / 2 = 3
uint8(7) % 4 = 3
uint8(255) / 16 = 15
uint8(255) % 16 = 15
uint64(7) / 2 = 3
uint64(7) % 4 = 3
uint64(max) / 10 = 1844674407370955161
uint64(max) % 10 = 5
uint16(65535) / 10 = 6553
uint16(65535) % 10 = 5
uint32(max) / 10 = 429496729
uint32(max) % 10 = 5
uint(max) % 10 = 5
int64(-7) / 2 = -3
int64(-7) % 2 = -1
int64(7) / -2 = -3
int64(7) % -2 = 1
int64(MinInt) / -1 = -9223372036854775808
int64(MinInt) % -1 = 0
unsafe.Sizeof(int(0)) = 8
unsafe.Sizeof(uint(0)) = 8
bool(true) && !false = true
```

(The earlier rounds' lines, which the program also prints, are omitted here;
`check3` is the part from `-- round 3` on.) Every `#guard` in
`Tests/Prelude.lean` agrees with a printed line: the `Go.int` cases with the
`int` and `int64` lines, `int32`, `uint8`/`byte`, `uint16`, `uint32`, `uint64`
and `uint` likewise, and `bool(true) && !false = true`. The two wrap-at-64-bits
guards for A1 follow from the two `unsafe.Sizeof` lines (8 bytes each) rather than
from a printed wrapped value.

## The Phase 1 function set and its files (Phase 1)

**The set.** `tools/fips-inventory/report.py --phase1-set` prints one line
per function that is representable after Phase 1 (the cumulative set the
report's "Phase 1" line counts), as `<file below crypto/internal/>`, TAB, the
receiver's base type or `-`, TAB, the name, sorted. `run.sh` writes it to
`out/phase1-set.tsv`; `tools/phase1-set.tsv` is the committed copy. On
go1.24.7 it has 323 lines across 56 files, the total the report prints
(`Phase 1: +314  323 functions (40.4%), 13909 lines (60.6%)`).

**The pins.** Every file holding a Phase 1 function is copied unmodified to
`reference/go1.24.7/<package path below fips140>/<file>.go` (55 new files;
`constant_time.go` keeps its flat path), with its sha256 in the manifest. The
README there carries the Go licence and the fiat-crypto licence.

**The manifest** grew from 2 files and 6 functions to 57 files and 324
functions. New keys: `receiver` on a method; `params` is now optional (only a
function that is run needs it); `translate` on a file, the functions whose
`<prefix>Ast` is emitted (no key means all, the Phase 0 form). Files that
share an `out` form one generated module per Go package
(`GoFips140Lean/Phase1/<Pkg>Src.lean`, namespace `Go.Phase1.<Pkg>.Src`) and
must agree on `package`, module and namespace. A prefix must be unique within
its namespace, not across the manifest. Prefixes follow the rule in the
manifest's header (`P256Element.Add` is `p256ElementAdd`; a clash within a
package takes a numeric suffix in source order; none occurs today).

**`--check-scope SET`** exits 1 unless the manifest's functions are the set.
One function is outside it: `ConstantTimeCopy`, which the inventory places in
Phase 2 (its panic message is a string literal). It keeps its derivation; a
manifest function outside the set is accepted only when its key, in the set
file's `file TAB receiver TAB name` format, is named in `SCOPE_EXEMPT` in
tools/normalize-go.py and it is translated; it is printed as a note. The set
holds exactly one key, `fips140/subtle/constant_time.go - ConstantTimeCopy`,
and adding one is a deliberate edit. The check fails closed for everything
else, whatever the file's form: dropping `fips140/aes/aes.go Block
BlockSize` or `fips140/subtle/constant_time.go - ConstantTimeCompare` from
the set fails it (selftests pin both).

**The generated modules** hold, per function, `<prefix>GoSrc` (byte-exact),
`<prefix>Src` (normalized) and `<prefix>Surface` (parsed). 42 functions
translate (`lower` succeeds): the six of `constant_time.go`, and 36 Phase 1
functions (methods such as `Digest.BlockSize`, the five empty bodies, `subw`,
`rotw`, `reverseBits`, and the fiat `SetOne`/`ToBytes`/`FromBytes`), which
the manifest lists under `translate` and whose `<prefix>Ast` is emitted. The
other 282 are refused by `lower`. (Counts as of Phase 1. Since then three of
those 36 `<prefix>Ast`s no longer exist: `checkGenericIsExpected` and
`initGCM`, two of the five empty bodies, and `reverseBits` are link
functions of the GCM core now, lowered and run in a program, with
`translate = []` for them. So 39 functions translate in this sense, 33 Phase
1 functions are emitted as `<prefix>Ast` and three of the five empty bodies
are left; and `GCM.NonceSize`, `GCM.Overhead`, `seal` and `ghashAdd` have
left the refusal list, because they lower in the program. See "The GCM core,
translated and run".)

**Those `<prefix>Ast`s (36 when this was written, 33 now) are translations of the SYNTAX only.** `lower`
ignores types and scope, so a successful `lower` says nothing about meaning:
the fiat `SetOne`/`ToBytes`/`FromBytes` write through pointer parameters
(`out1[0] = x` on a `*[N]T`), which the evaluated tree treats as local
values; `subw` reads the package global `sbox0`; the `BlockSize`,
`NonceSize` and `Overhead` methods return package constants, which are
unbound names there; and receivers are ordinary names. Pointers,
package-level names, receivers and types are not modelled until the gate semantics. No
theorem may rely on these definitions, and none does. The generated module
headers and each such definition's docstring say so. The six
`constant_time.go` translations are different: their equality theorems pin
them, and they are unchanged.

**`tools/refusals.tsv`** has one line per refused function,
`file TAB receiver TAB name TAB construct TAB detail`, keyed like the set,
sorted; `construct` and `detail` are `Go.Refusal`'s two fields (the detail is
`lower`'s human-readable reason). The
normalizer holds it to the manifest (a refused function must have exactly one
line, a translated one none, every line a manifest function), writes each
construct into its module's header table, both fields next to the function,
and emits a `#guard` that `Go.lower` refuses that function with that
construct and detail. So a
change in `lower` fails `lake build` at the function, and a change to the
table that is not regenerated fails `--check`. By construct: exprStmt 88,
assign 50, call 46, addrOf 39, sel 25, binop 11, define 9, varSpec 6, ret 2,
deref 2, composite 1, varDecl 1, unop 1, compound 1.

**The AST table** names each entry `<package>.<key>` (`nistec.P256Point.Add`,
`subtle.ConstantTimeCompare`), so names are unique across packages. The six
`subtle` entries were renamed from their bare Go names; both oracle sides
take the name from `--fragments`, so nothing compares the old spelling.

**Both oracles cover the manifest.** `tools/oracle-check.sh bodies` already
read every manifest file beside the purego tree, so it now compares the 55
new pins too; `asts` compares all 324 functions. CI runs `--check-scope` as
well.

## Phase 1: build time, breadth and rebuild accounting

### Build time

**The budget.** CI's build of every generated source must finish within 15
minutes on the runner (Phase 1 design, "Time and size"). The generated
sources are the library, so CI's "Build the library" step
(`tools/build-heavy.sh lib`, then `lake build`) carries
`timeout-minutes: 15` (now 25, for the reason given at the end of this
section), and a library build over the limit fails CI rather than running
on. The tests are not generated sources: "Build and run the
tests" (`tools/build-heavy.sh tests`, then `lake test`) has a limit of its
own, 25 minutes. Both were once one `lean-action` step under the 15-minute
limit.

**Memory: the heavy modules go first, one at a time.** Some modules peak
at 5 to 10 GB each on their own (NistecVars 9.4 GB, FiatKAT 7.8 GB,
NistecKAT 7.7 GB among them; the figures are in the later sections), and
lake builds independent modules in parallel with no option for the number
of jobs. When a parallel build reaches two or three of them at once it can
pass 16 GB, the memory of the CI runner: started from a stale build,
`lake build GoFips140Lean Tests` reached 16.7 GB and was stopped. So
`tools/build-heavy.sh` holds the list of every module recorded at about
4 GB or more and builds each alone, in dependency order, and CI (its
`lib` half before `lake build`, its `tests` half before `lake test`) and
tools/check-axioms.sh (both) run it before their parallel build, which then
finds those modules built. A module newly measured at that size is added to the
list there. Measured on the development Mac (resident size of all `lean` and
`lake` processes, sampled once a second): from an empty `.lake`,
`tools/build-heavy.sh` took 9 min 11 s at a peak of 9.1 GB, and the
tools/check-axioms.sh run after it (the parallel build of everything else,
then the checks) 11 min 5 s at 12.6 GB; with Tests/NistecVars.lean,
FiatKAT, NistecKAT and PointsKAT edited so that all four rebuild,
tools/check-axioms.sh took 14 min 23 s at 9.1 GB. Serial building costs
time: the heavy modules no longer share the cores.

**On the development Mac** (Apple M2 Max, 12 cores): a clean `lake build`
(`.lake/build` removed, packages kept) took 107 s wall clock, and the
`lake test` after it 14 s. Those figures are from early in Phase 1, before
the later clusters and before the heavy modules were built one at a time;
the current ones are in the memory paragraph above (9 min 11 s for the
heavy modules alone from an empty `.lake`). **The runner (`ubuntu-latest`,
fewer and slower cores) has not been timed.** The first CI run after this
change must be timed, step by step, and the figures recorded here; until
then nothing says the library step fits its 25 minutes (or the job its 75)
on a cold cache, only that the limit stops it if not.
The incremental build after an edit to
`Go/Grammar.lean`, which every generated module imports, took 47 s; in it
the slowest module was `GoFips140Lean/Phase1/NistecFiatSrc.lean` at 21 s,
and every other generated module took 10 s or less.

**The P-384 field layer adds serial work to the library step.**
`tools/build-heavy.sh lib` now builds GoFips140Lean/Gate/P384Eval.lean
(71 s on the development Mac, 5.8 GB) and GoFips140Lean/Gate/P384Any.lean
(159 s, 6.0 GB) one at a time after NistecFiatSrc, before the parallel
`lake build`: about 230 s of serial work locally that the 15-minute step did
not carry before, and more on the slower runner. No build from an empty
`.lake` has been timed since. The first CI run after this change must
confirm that "Build the library" still fits its 15 minutes on a cold cache.
(Measured locally from a cold cache on 2026-11-11; see "The library from a
cold cache, measured locally" below.)
The limit was then left at 15 minutes, because it is the design's budget and
no run had yet shown it exceeded (it has since been raised to 25 minutes; see
the next paragraph). The budget looks tight for the two curves
still to come: P-521 has nine limbs, and its Element checks will cost
several times P-384's. The remedies considered then were to move the
P-384 (and later) canonical-run and evaluation blocks out of the library
into a test module with its own time limit, or to split P384Any so that the
heavy blocks build in parallel with other modules, and to raise the limit
itself only with the reason recorded here; the next paragraph records why
the first does not fit and the limit was raised.

**The P-224 and P-521 field layers, and the library step's limit raised to
25 minutes.** Re-measured on the development Mac after the P-224 and P-521
layers were added, with the outputs of NistecFiatSrc, P384Eval, P384Any and
every new P-224 and P-521 module removed so that they rebuilt:
`tools/build-heavy.sh lib` took 324 s (NistecFiatSrc 109 s, P384Eval 65 s,
P384Any 148 s), and the `lake build` after it 83 s, whose longest chain is the
new P-224 one (P224Rows 2 s, P224Eval 25 s, P224 2 s, P224Any 50 s). That is
407 s for the library step with every other module already built. HEAVY_LIB
is unchanged: no new module reaches 4 GB (P224Any, the largest, peaks at
3.40 GB). From an empty `.lake` the step also builds everything those
modules import, which the early clean build put at about 107 s and which has
grown since, so the step is estimated at 8 to 9 minutes locally, on a
machine whose single cores are faster than the runner's. Ten minutes
locally was the working mark, on this branch, at which the library step was
to be reconsidered; the estimate is close to it. The other remedy, moving the
evaluation and canonical-run blocks into a test module, does not fit: the
stubs' soundness theorems are library theorems that the point layers build
on, and they need those blocks. So "Build the library" now has
`timeout-minutes: 25`, and the job's limit is 75 minutes (25 for the
library, 25 for the tests, and the oracle checks and axiom gate) so that the
two stay consistent. The 15-minute figure of the Phase 1 design was set for
the generated sources alone, before the library held kernel-checked field
layers; the first CI run after this change should still be timed step by
step and recorded here.

**The point formulas: a serial build from empty, and the parallel build
past 16 GB on twelve cores.** Measured on the development Mac at the end of
the point-formulas work, from an empty `.lake/build` (packages kept), each
step under the watchdog, with the resident size of all `lean` and `lake`
processes sampled once a second:

| step | time | peak |
|---|---|---|
| `tools/build-heavy.sh lib` | 393 s | 5.90 GB |
| `tools/build-heavy.sh tests` | 335 s | 9.25 GB |
| the remaining modules, `lake build M` one at a time in import order | 798 s | 3.76 GB |
| `lake test` (everything built) | 2 s | — |
| tools/check-axioms.sh (everything built) | 570 s | 1.45 GB |

That is 25 min 26 s of building, and the five rows sum to 2098 s (34 min
58 s) at 9.25 GB peak. The whole run took 35 min 23 s: the other 25 s are
the measuring script's own pauses, 5 s around each step to start and stop
the memory sampler, with no `lean` or `lake` running.
The slowest of the 155 were Tests/TablesKAT.lean (82 s), Gate/P224Any.lean
(51 s), Gate/P256Any.lean (49 s), Fips140/Subtle.lean (43 s) and
Tests/SlicesKAT.lean (31 s); the new Tests/NistecFormulaKAT.lean and
Tests/NistecFormulas.lean took 4 s each, lake's own start included. CI's
library step builds the heavy library modules and then the library and
DSLean (90 and 11 of the 155, 459 s and 22 s here): 14 min 34 s on this
machine one module at a time, inside its 25 minutes. CI builds the lighter
modules four at a time on slower cores, which has not been timed.

The remaining modules were built one at a time because the parallel
`lake build GoFips140Lean Tests`, started after the two heavy steps, was
stopped by the 16 GB watchdog after 54 s. On twelve cores lake runs about a
dozen modules side by side. Every module above the nistec programs carries
their 1.36 GB import before its own work: P224Any 3.4 GB, P256Any 3.25 GB,
P224Eval 2.8 GB, and about 1.8 GB for each point file. None is near the
4 GB line of tools/build-heavy.sh, so the list is unchanged; the sum is the
problem. CI's runner has four cores, so its parallel steps run about four
modules at a time, at most about 14 GB by these figures; that has not been
measured. Locally, from a cold build, build module by module before
tools/check-axioms.sh, or its parallel build meets the watchdog:
`SERIAL_BUILD=1 tools/check-axioms.sh` does that. With `SERIAL_BUILD=1`,
tools/build-heavy.sh, after the heavy modules, builds every other module of
the selected libraries and the project modules they import with one
`lake build M` at a time, in import order read from the `import` lines (by
python3), so the parallel build that follows has nothing left; the gate
passes the flag on. Without the flag, which CI does not set, nothing
changes.

**The P-521 split: a serial build from empty.** Measured on the
development Mac at the end of the P-521 split, from an empty
`.lake/build` (packages kept). Each of the 161 modules of GoFips140Lean,
DSLean and Tests was built by its own `lake build M`, in import order (the
order `SERIAL_BUILD=1` uses), each under the watchdog with
`/usr/bin/time -l`, so each `lean` process ran alone and no `lake build`
had a dependency left to build; then `SERIAL_BUILD=1 tools/check-axioms.sh`
ran on the warm cache under the watchdog, and then every generator check
CI runs.

| step | time | peak |
|---|---|---|
| the 96 library modules, one at a time | 1123 s | 5.97 GB (P384Any) |
| the 11 DSLean modules | 22 s | 1.40 GB |
| the 54 Tests modules | 589 s | 9.41 GB (NistecVars) |
| all 161, wall clock, with the watchdog's pauses | 1914 s | 9.41 GB |
| `lake test` (everything built) | 0.3 s | — |
| `SERIAL_BUILD=1 tools/check-axioms.sh` (everything built): PASS, 1600 library and 118 Tests theorems | 628 s | 1.45 GB |
| the generator checks: `normalize-go.py --check`, `--check-scope` and `--selftest`, `shallow-go.py`, `gen-elem-any.py`, `gen-p521-rows.py` and `gen-formula-kat.py --check`, all passing | 172 s | — |

That is 45 min 14 s in all, 31 min 54 s of it building, at 9.41 GB peak;
the peaks are `/usr/bin/time`'s maximum resident size of each `lake build`.
No module came near 16 GB, and the longest single build was 154 s
(P384Any), so neither watchdog limit was approached. The slowest were
P384Any (154 s), Tests/NistecKAT.lean (152 s), NistecFiatSrc (118 s),
P521MulRows (103 s), P521BodySplit (89 s), Tests/TablesKAT.lean (82 s) and
P384Eval (71 s). Against the point formulas' serial build (25 min 26 s of
building), the P-521 split's eight modules (Compose/Seq and LowerSplit,
and Gate/P521MulRows to P521Points, listed in "The P-521 field multiply,
split by rows") take about 278 s, none above 3.10 GB. Two of them existed
before the split, P521Eval (10.0 s) and P521 (1.6 s), so the split adds
about 266 s. CI's library step builds the library and DSLean, 1145 s here one
module at a time, inside its 25 minutes; on the runner it builds four at a
time on slower cores, which has not been timed.

**The library from a cold cache, measured locally (2026-11-11).** Commit
f791b4cc1f81ecf1704bb8661c0041e026b4ae9a. Method: a scratch clone of the
worktree at that commit, with the main repository's `.lake/packages` copied
in and an empty `.lake/build`; then, under the watchdog (limit raised to
90 minutes), `SERIAL_BUILD=1 tools/build-heavy.sh lib` followed by
`lake build`, as CI's library step runs them, so that one `lean` process ran
at a time. `L`, the wall time of the whole step, is 1916 s (31 min 56 s); the
following `lake build` found nothing to build (0 s). The 151 modules built
(GoFips140Lean and DSLean, with the project modules they import) sum to
1915 s, so `L` is the sum of the module times. `C`, the largest sum of module
times along an import chain, is 561 s (9 min 21 s), a chain of 19 modules
from DSLean.Utils.Syntax through DSLean, Go.Grammar, Fips140.SubtleSrc,
Phase1.NistecFiatSrc and Phase1.NistecFiatProg, then the P-521 chain
(Gate.P521MulRows, P521BodySplit, P521Eval, P521, P521Any, P521Points,
P521PointAny) to GoFips140Lean. The ten slowest modules: Gate.P384Any 196 s,
Phase1.NistecFiatSrc 184 s, Gate.P521MulRows 106 s, Gate.P521BodySplit 97 s,
Gate.P384Eval 87 s, Gate.P224Any 79 s, Gate.P256Any 75 s, Gate.AesBody 67 s,
Phase1.AesSrc 64 s and Gate.P521Any 57 s. The peak (`/usr/bin/time -l`,
maximum resident set size of the build-heavy step) is 6.40 GB; the final
`lake build` peaked at 0.07 GB. The three modules added since that commit
(Gate.Indicator, Gate.Sha512Reset, Gate.Sha512Steps) take about 10 s together.

The runner estimate. CI's step is not one parallel build: `tools/build-heavy.sh lib`
builds `Phase1.NistecFiatSrc`, `Gate.P384Eval` and `Gate.P384Any` one after
another, each `lake build M` building only M's own imports, and only then does
`lake build` build the rest, the P-521 chain included. The longest import
chain of each phase is a floor on its time with any number of cores, and the
floors add. From the module times in the cold log and the import graph:

| phase of CI's step | modules built | critical path | work |
|---|---|---|---|
| `lake build Phase1.NistecFiatSrc` | 24 | 203 s | 234 s |
| `lake build Gate.P384Eval` | 11 | 95 s | 104 s |
| `lake build Gate.P384Any` (NistecSrc, NistecProg, P384Any) | 9 | 246 s | 264 s |
| `lake build`, the rest (the P-521 chain to GoFips140Lean) | 107 | 362 s | 1313 s |
| sum | 151 | 907 s (15.1 min) | 1915 s |

So the schedule floor is `C'` = 907 s, not 561 s, and the estimate is
`R = 2 × max(C', L / 4)` = 2 × max(907 s, 479 s) = 1814 s (30.2 min). The
factor 2 is an assumption (the runner's cores taken as half as fast as the
Mac's); nothing here measures the runner. `R` is above the 20-minute rule
(80% of the step's former 25 minutes), so the workflow changes: the "Build the
library" step's `timeout-minutes` is 50 (the smallest multiple of 5 at least
1.5 × 30.2 = 45.3) and the job's is 100 (it was 75, raised by the same 25).
The runner remains untimed: timing it needs a push, which has not been made.

**The Tests modules, serially (GCM).** Every module of `Tests` (65) was
elaborated alone with `lake env lean`, one at a time, none failing: the serial
sum was 966 s (16 min 6 s). The same modules built by name when already built
take 22 s in all, which measures nothing, so the first figure is the one
used. It is over the 10 minutes allowed, so the selection of NIST CAVP
vectors for AES-256 was halved (`Taglen` 96 and 128, as for AES-128 and
AES-192): tools/gen-gcm-cavp.py, tools/kat/gcm-cavp.tsv and the four
GCM tables were regenerated, and Tests/GCMCavp256.lean fell from 79 s to 36
s (750 entries to 300). The serial sum is now about 920 s (15 min 20 s),
still over 10 minutes, because the modules that existed before add up to
about 13 minutes by themselves (NistecKAT 148 s, SHA512KAT 111 s, TablesKAT
79 s, AESSpec 62 s, NistecVars 53 s, AESKAT 49 s, FiatKAT 44 s). The GCM
modules are 24 s (GCMKAT), 31 s, 33 s and 36 s (CAVP). The step's limit of 25
minutes is not raised and the runner remains untimed.

**How the per-function table was measured.** For each generated module
(`GoFips140Lean/Phase1/*Src.lean` and `Fips140/SubtleSrc.lean`), a copy was
written with a command printing `IO.monoNanosNow` before each function's
section and after the last, and the copy was run once with
`lake env lean -DElab.async=false` (one run per module; commands elaborate
in order, so the difference between two stamps is the time of that
function's commands: its `GoSrc`, `Src` and `Surface` definitions, the
refusal `#guard` and any `Ast`). The library was built beforehand, so the
time to load the imports is outside every stamp. The 324 functions sum to
17.1 s, 11.3 s of it in `NistecFiatSrc.lean`. Lines are the function's body
lines in the pinned Go file. Then the three largest functions were each put
alone in a file under `set_option profiler true`:

| function | elaboration | compilation (LCNF and IR) | interpretation | total |
|---|---|---|---|---|
| `p521Mul` | 0.44 s | 1.32 s | 0.18 s | about 1.9 s |
| `p521Square` | 0.44 s | 1.30 s | 0.18 s | about 1.9 s |
| `p384Mul` | 0.20 s | 0.54 s | 0.08 s | about 0.8 s |

So about two thirds of a large function's time is the code generator
compiling the `Surface` definition (the generated `set_option maxRecDepth`
is for it), not the parse. Alone, `p521Square` costs what `p521Mul` does;
in its module it measured 1.04 s against `p521Mul`'s 1.74 s, so single
figures below one second should be read as ±0.3 s. The spike measured
`p521Mul` at about 2.5 s.

The 20 slowest functions:

| # | function | module | lines | seconds |
|---|---|---|---|---|
| 1 | `p521Mul` | NistecFiatSrc | 1510 | 1.74 |
| 2 | `p521Square` | NistecFiatSrc | 1510 | 1.04 |
| 3 | `p521FromMontgomery` | NistecFiatSrc | 943 | 0.74 |
| 4 | `p384Mul` | NistecFiatSrc | 694 | 0.74 |
| 5 | `p384ToBytes` | NistecFiatSrc | 138 | 0.67 |
| 6 | `p521ToMontgomery` | NistecFiatSrc | 850 | 0.65 |
| 7 | `p384ToMontgomery` | NistecFiatSrc | 608 | 0.48 |
| 8 | `p384Square` | NistecFiatSrc | 694 | 0.45 |
| 9 | `p384FromBytes` | NistecFiatSrc | 96 | 0.40 |
| 10 | `p224Mul` | NistecFiatSrc | 294 | 0.37 |
| 11 | `p384FromMontgomery` | NistecFiatSrc | 459 | 0.36 |
| 12 | `fiatScalarMul` | Edwards25519Src | 282 | 0.35 |
| 13 | `fiatScalarToBytes` | Edwards25519Src | 92 | 0.35 |
| 14 | `p256ToBytes` | NistecFiatSrc | 92 | 0.33 |
| 15 | `p224ToBytes` | NistecFiatSrc | 80 | 0.29 |
| 16 | `testPrivateKey` | RsaSrc | 160 | 0.26 |
| 17 | `fiatScalarFromBytes` | Edwards25519Src | 64 | 0.25 |
| 18 | `p256FromBytes` | NistecFiatSrc | 64 | 0.25 |
| 19 | `p224ToMontgomery` | NistecFiatSrc | 263 | 0.21 |
| 20 | `p224FromBytes` | NistecFiatSrc | 56 | 0.21 |

The `ToBytes` and `FromBytes` functions are short but slow for their size:
each is a translating function, so its `Ast` is checked by `decide` as well.

### The tamper test reaches every path

`tools/oracle-check.sh mutation-asts` now proves both halves of the AST
comparison can fail. The derived functions: `PRINT_ASTS_MUTATE=1` makes
`print-asts` change the first `(lit 1)` it prints, or, with
`PRINT_ASTS_MUTATE_FN=<name>`, the first `(lit N)` in that function's line
(to `(lit 1N)`), and the diff must name that function. CI runs it once
plain and once on `nistec/fiat.p256Mul`. The fixtures:
`ASTS_MUTATE_FIXTURE=1` increases the first integer literal of the first
fixture without a string or rune literal, on the Lean side only, so the
fixture comparison (which the derived comparison used to return before
reaching, when it failed) has a standing check of its own. An unknown
function name, or a line with no literal, is refused, not ignored.

The originals comparison has its own standing mutation:
`NORMALIZE_GO_MUTATE_FRAGMENTS=drop-statement` makes `normalize-go.py
--fragments` remove one whole simple statement from the first fragment
without a rewrite that has one (the fragment still parses), and the originals
comparison must fail as a disagreement naming that function. Dropping only an
inserted `;` would prove nothing: Go reads a line break as a `;` there, so
both renderings stay equal. `mutation-asts` runs this as its third mutation.

CI also re-runs the inventory on go1.24.7 and compares its `phase1-set.tsv`
byte-for-byte with the committed `tools/phase1-set.tsv`, so the copy cannot
go stale.

### Grammar breadth

Every rule of the `go` table, checked against the 324 manifest functions'
surface trees (go-oracle's output) and their normalized text. The rules no
manifest function uses:

| rule(s) | kept because |
|---|---|
| binary `%`, `<=`, `>`, `>=`, `&^` | `<=`, `>`, `>=` and `&^` are Phase 0 forms: `lower` maps them onto `GoBinOp` and `Go/Semantics.lean` gives them meaning; `Tests/GrammarExpr.lean` and `Tests/SemanticsExpr.lean` pin them. `%` completes Go's multiplicative level (the design names `/` and `%` together) and Phase 2 bodies use it (`op-mod` in the inventory). Each is one line at an existing rung; dropping one would only move a parse failure into a later piece |
| compound `&=`, `&^=`, `-=`, `*=`, `<<=`, `>>=` | Phase 0 forms, lowered onto `GoStmt.compound` and modelled; pinned in `Tests/GrammarStmt.lean` and `Tests/Lower.lean` |
| decrement `x--` (`~-~`) | The design's statement list names `x++` and `x--`; the lexical pre-scan maps `--` to this atom so that Lean never reads it as a comment, and that guard is wanted whether or not a body decrements. Fixtures `dec`, `decSel` |
| trailing comma in a call, `a ","` | gofmt writes it in every multi-line call; fixtures `callTrailingComma`, `callMultiLine` |
| `[N]T{…}`, `[N]T{}` and the elided `{…}`, `{}` | The design's composite-literal list (`[N]T`, nested literals with elided inner types); the composite spike's own probes (`[4]uint64{0x1, …}`) and aliasing use them; nine fixtures |
| `if c { panic("…") }` | Used only by `ConstantTimeCopy`, the Phase 0 derivation outside the set; its `Ast` and theorems depend on it |
| the multi-statement `for` body (`blockBody`) | No manifest function's loop has more than one statement; kept because the design includes it; eight fixtures |

`[N]T` as a type was used once (`(*[4]uint64)(…)` in
`edwards25519.Scalar.Equal`). Every other rule (both call forms, the
argument comma, `_`, `in`, `[]T`, `*e`, `"(" e ")"`, the keyed element,
`var` in all three forms, `:=`, `=`, `++`, `s[i] = e`, `+=`, `^=`, `|=`,
both `return` forms, `if … { return … }`, the counted `for` and sequencing)
is used by at least one manifest function. **No rule was dropped.**

Known divergences from go/parser, all loud, none in a Phase 1 body:

- **Multi-dimensional and slice-of-array literals.** `[2][2]uint64{{1, 2},
  {3, 4}}` and `[][4]uint64{}` are refused at elaboration ("failed to
  synthesize Go.Surface.TypeOf …"), though go/parser accepts both: the
  element-type slot of `"[" n "]" t "{" es "}"` admits a leading composite,
  so the parser reads `[2]` applied to the literal `[2]uint64{…}`. Fixing it
  means giving the element type its own category or precedence, which is
  not a trivial change to a rule every array literal goes through; no
  fips140 body uses either form. Left for Phase 2.
- **Go identifiers that are Lean keywords.** Lean's tokenizer reads `unsafe`
  as a keyword, so `unsafe.Pointer(p)` fails to parse
  (`alias.AnyOverlap`, `subtle.aligned` and eight other bodies: the ten
  functions the inventory places in Phase 4 for `unsafe`). This is the case
  the `in` rule already names ("Dereference, generic types, `var`
  lists and `in`"): a Lean keyword used as a Go identifier fails loudly
  until it gets a rule `"unsafe" <==> SExpr.ident "unsafe"` of its own. Left
  for the phase that adds `unsafe` (Phase 4).
- `var x [N]T` with a named-constant length (`p224ElementLen`) is refused:
  the array rule takes an integer literal, as `Go.Surface.SType.array`
  holds a number. Those bodies are Phase 2 or later.

**The evaluated printer `Go.stmtsToSexp` is kept.** Since the oracle moved
to the surface printer it is used only by `Tests/Sexp.lean`, which pins the
lowered (evaluated) trees of the six `constant_time.go` functions as text.
That is a second, independent check on `lower`'s output beside the six
equality theorems, readable when it fails, and the gate semantics, which widen the
evaluated tree, will need a printed form of it to compare `lower`'s output
with. It shares `sexpQuote` with the surface printer, so removing it would
save about forty lines.

### The inventory's "fits today"

`tools/fips-inventory/blockers.py` now answers two questions separately: the
roadmap's categories (what the evaluated fragment gives no meaning to; the
phases and the Phase 1 set come from these, unchanged) and a hand-kept copy
of the grammar's reach (what parses: the report's "fit today"). A counted
`for` with a multi-statement body is no longer filed under CONTROL-FLOW
(Phase 2); that moved no function between phases. The grammar copy was
measured against the real grammar on all 800 purego bodies on go1.24.7: 407
parse, the copy agrees on 757, and every Phase 1 function parses. The
docstring gives the disagreements. With the SHA-384/512 run the copy no
longer counts the general `if`, `switch`, the condition loop, `range`,
slicing, `break`/`continue` or local `const` as gaps, and the report's "fit
today" is 507 on go1.24.7; that copy has not been measured against the
real grammar again.

### The spike rebuild lists, item by item

Every item on the three spike notes' "What the owning phase must rebuild"
lists (docs/design/spikes/2026-10-29-{calls,composite-literals,loop-bodies}.md).
"Done" cites the commit that did it.

**Calls** (spike (c)):

| item | status |
|---|---|
| 1. DSLean's depth cap | Done, 8ffb75d and 44a3a30: same-kind chains of binder-free, eager rules are elaborated iteratively (change 5), so depth does not grow with statement count; the cap stays at 1000 with its loop diagnostic. A 1,600-statement body passes (`Tests/GrammarScale.lean`) |
| 2. Hex numerals | Done, 8ffb75d (opt-in since 44a3a30): change 6 decodes every Go integer spelling |
| 3a. Syntax constructors `call`, `sel`, `addrOf`, named types, multi-target assignment, `exprStmt` | Done, in `Go.Surface` rather than `GoExpr`: 57ed3ac (tree), 2932818 (calls, selectors), aff6ca6 (multi-target, call statements), 3f3869d (`addrOf`, named types). `Go/Semantics.lean` is unchanged, as the design requires |
| 3b. The same in the evaluated tree, with `DecidableEq` and semantics, through the sha-pin ceremony | The gate semantics: the evaluated tree, `lower` and `Go/Semantics.lean` widen together under one pin ceremony |
| 3c. Meaning for `bits.Mul64`, `bits.Add64`, `bits.Sub64` | The `math/bits` derivation from pinned source |
| 3d. Meaning for the `p521Uint1`/`p256Uint1` conversions, `&x` with `p521CmovznzU64`'s pointer write, `[N]uint64` through a pointer | The gate semantics (named types, pointer aliasing, arrays with value semantics) |
| 4. Grammar rules and their precedence | Done, 2932818 and aff6ca6, differently from the spike: one generic call rule with an argument comma at `argLevel` 1, and no multi-value rule at all (lists reach `=` and `:=` through the builders), so neither of the spike's two failures arises and no rung moved. The note above `stmtLevel` re-measures both failures |
| 5a. Fixed-arity calls | Done, 2932818: one call rule over a comma list |
| 5b. Expression statement only for four arguments | Done, aff6ca6: a call statement of any arity |
| 5c. No zero-argument call | Done, 2932818: `f "(" ")"` |
| 5d. Two-target assignment only | Done, aff6ca6: any number of targets and values |
| 5e. Selector only as a callee | Done, 2932818: a dotted name is re-parsed as a selector (DSLean change 7) |
| 6. Oracle mappings; four re-pinned guards; identifiers in type positions | Done, 2932818, aff6ca6, 3f3869d: `go-oracle asts` maps every surface construct and refuses anything else; the guards are re-pinned to `lower`'s refusal; types are printed as `(named …)` wherever they occur |
| 7. `_` only as an assignment target; guards for Evidence 6 | Done, 2932818 and aff6ca6: `_` is a Lean token, so only the target rules produce it. `Tests/Rejection.lean` pins `_ := e`, `_, _ := f()`, `var _ uint64` and `_` as a value |
| 8. Fiat files through the manifest and `--emit` | Done, 87cdbf6 and 8099cd5: no separate generator |

**Composite literals** (spike (b)):

| item | status |
|---|---|
| 1. Forbidden-token scopes, reset only inside a bracket pair | Done, 3f3869d (DSLean change 9); the reset is limited to `(…)`, `[…]`, `{…}` and pinned in `Tests/DSLeanForbidden.lean` |
| 2. Numerals | Done, 8ffb75d (as calls item 2) |
| 3. Legacy octal `017` | Done, 8ffb75d: decoded as 15, `08` refused; `Tests/Numerals.lean` |
| 4a. Syntax constructors `composite`, `addrOf`, array types | Done, 3f3869d, in `Go.Surface` (`SExpr.composite`, `SExpr.addrOf`, `SType.array`) |
| 4b. `rejectExpr` | Not needed: done differently in 57ed3ac. `lower` returns a refusal naming the construct, so no reject node is built |
| 4c. The evaluated constructors, `DecidableEq GoExpr` and semantics | The gate semantics (as calls item 3b) |
| 5. The composite rules, `"&" e`, `header := true` on `if` and `for` | Done, 3f3869d |
| 5'. `header := true` on a future `switch` tag | Phase 2, which adds `switch` |
| 6. Builders; `containsReject` finding `rejectExpr` at any depth | Builders done, 3f3869d (`mkComposite`, `mkTypedComposite`, `elided`, `keyed`). `containsReject` is superseded, 57ed3ac: `lower` is total and refuses a composite wherever it occurs, dead code included |
| 7. Oracle mappings for `CompositeLit`, keys, `[N]T`, `&`; three re-pinned guards | Done, 3f3869d |
| 8a. `(T){}` parsed as `T{}` | Done, 3f3869d: a parenthesis marker; refused at elaboration, pinned |
| 8b. Element forms: fixed arity, no trailing comma, separators inside multi-line literals | Done: 3f3869d (comma lists, trailing comma), 92da9bb and 4109526 (separators from tokens) |
| 8c. Key kinds: index keys; mixed keyed and positional | Done, 3f3869d: any expression as a key (fixtures `compArrayIndexKey`, `compMixed`) |
| 8c'. Map keys | Phase 2: no Phase 1 body has a map |
| 8d. Elided inner types | Done, 3f3869d: the elided `{…}` rule |
| 8e. Other array element types, slice types, generic instantiations, a dotted type as a selector | Done: 3f3869d (`[N]T`, `[]T`, selector types) and 1790f6f (generic types) |
| 8e'. Map types, struct types, `[...]T`; multi-dimensional literals | Phase 2: no Phase 1 body uses them (the multi-dimensional divergence is under "Grammar breadth") |
| 8f. Go keywords heading a literal | Done, 3f3869d: `Go.Surface.TypeOf` refuses every Go keyword as a literal's type; `Tests/Rejection.lean` checks all 25 as `kw{}` and `kw{1}` |
| 9. Real bodies through the manifest | Done, 8099cd5 |

**Loop bodies** (spike (a)):

| item | status |
|---|---|
| 1. The block-body change, and the prose in `Go/Grammar.lean`, `Tests/GrammarStmt.lean` and `Tests/Rejection.lean` | Done, 073fc3a (DSLean change 10, opt-in `blockBody`, fallback kept; every paragraph named is rewritten) |
| 2. The re-pinned guard, and guards that nothing else is admitted | Done, 073fc3a (newline-separated body, `{ }`, `{ v = q; }`); this change adds `{ v = q;; w = r }` and `{ ; }` |
| 3. Its scope if more brace rules are added | Done, 073fc3a: the change is per rule and set on `for` only, after the all-slots variant was measured to widen composite braces; the re-derivation over the final table is in the note above `stmtLevel` |
| 4. Statement separation | Done, 92da9bb: separators placed from goscan tokens by Go's rule |
| 5a. Dotted names refused or `sel` | Done, 2932818: always `sel` (change 7); `c.f := uint32(3); return c.f` is pinned as refused |
| 5b. The cause of the AES loop's `typeError` | The gate semantics: an evaluation question, and the loop does not evaluate until arrays and receivers are modelled |
| 6. What the inputs need to evaluate (typed bounds, `c.rounds`, fixed arrays, conversions of variables) | The gate semantics |
| 7. The four-target AES assignment | Done, aff6ca6 (fixture `assign4`) |
| 8. Whole bodies through the manifest | Phase 2 for the two spike inputs: SHA-256 `blockGeneric` and AES `encryptBlockGeneric` are Phase 2 by the inventory (both need SLICING+BUILTINS), so they are not in the manifest. Their loop shapes are checked as fixtures (073fc3a, e.g. `forBodyLines`) |
| 9. Spike scaffolding not carried over | Done: nothing from the spike branch was merged; no `Spike` library, no `print-spike-asts`, no flat `sha256block.go`/`aes_generic.go` pins |
| 10. The evaluator checks as tests | Done, 073fc3a: per-iteration `:=` shadowing in `Tests/GrammarStmt.lean`; expression items refused in `Tests/Rejection.lean` |

In all, 45 rows (15 calls, 19 composite literals, 11 loop bodies): 35 done
(composite items 4b and 6 done differently, by `lower`), 5 assigned to
the gate semantics, 1 to the `math/bits` derivation and 4 to Phase 2.

## DSLean vendoring (Lean 4.33 to 4.35 port)

`DSLean/` and `DSLean.lean` were copied from `TWISTED-lean/lean/` (CC BY 4.0,
`DSLean/LICENSE.md` and the attribution header carried verbatim). TWISTED-lean
is on Lean 4.33.0; this project is on 4.35.0. DSLean built unmodified on 4.35.0:
no change was forced by the toolchain, and the earlier 4.27 to 4.33 carry
needed none either (it has no `-- TWISTED` changes).

`-- GOFIPS` changes to the library: **eight**. They are summarised under
"What the DSLean port needed" at the top of this file; the detail is in this
section (the Mathlib removal), under "DSLean changes the grammar needed" (argument
precedences, the delimited-slot 60, and `identCast`) and under "DSLean changes
Phase 1 needed" (bounded chain depth, opt-in Go integer literals, dotted
identifiers, and the opt-in Go lexical pre-scan). Two
more patches were written and measured and then reverted, so they are not in the
tree: expected-type propagation (see "The feasibility gate") and a `String`-slot
route for the statement builders (see "The statement grammar").
`DSLean/Examples.lean` also carries two `-- GOFIPS` spelling fixes: `ℤ` is
Mathlib notation so it reads `Int`, and the two Mathlib-only linter options are
dropped. **`DSLean/Examples.lean` is now compiled by `lake build`** (the `DSLean`
lib's `globs` in `lakefile.toml` name every DSLean module explicitly). Before
that it was in no target — nothing imports it — so it could rot silently, and it
is exactly the file a toolchain bump breaks first. Its `#check`/`#eval` lines
print as informational messages; they are not warnings.

**The change, to re-apply on any future carry from upstream:** delete the
`import Mathlib.Data.Real.Basic` line, and delete the two lines in the
scientific-literal block that build the pattern from `q(1.0 : Real)` and
register it with `addExternalEquivalence kindName ... pat ...`. Both spots are
marked `-- GOFIPS`, with the removed code quoted in the comment.

**Why:** that pattern was the only Mathlib use in DSLean, and a Mathlib-free
build is a project requirement (Mathlib costs 800+ jobs and a 4.x-tag pin that
has to move with every toolchain bump). The Go fragment modelled here has no
floating-point or real literals, so nothing is lost. Scientific syntax still
declares and parses; `fromExternal` on it still ends in the upstream
`throwError "TODO: scientific syntax elaboration"` in `ExternalToLean/Main.lean`
(upstream never completed it either), so behaviour on that input is unchanged.

So the tree is no longer byte-identical with upstream. The expected diff is
the four changes plus the Examples fixes above:

```
diff -r ~/TWISTED-lean/lean/DSLean DSLean
diff ~/TWISTED-lean/lean/DSLean.lean DSLean.lean
```

The second must be empty. The first must show exactly six files and no others:
`Command.lean`, `Examples.lean`, `ExternalToLean/Elaboration.lean`,
`ExternalToLean/Main.lean`, `ExternalToLean/Parsing.lean` and
`LeanToExternal/Main.lean` (checked against the vendored tree).

Non-source changes the vendoring did need, all in `lakefile.toml` and
`lake-manifest.json`:

- Added `[[lean_lib]] name = "DSLean"` with `globs = ["DSLean", "DSLean.+"]`.
- Added an explicit `Qq` require, because DSLean imports `Qq.Macro`: url
  `https://github.com/leanprover-community/quote4` (no `.git`), rev
  `dce0ad79c486`. It was chosen to match Mathlib's own manifest entry back when
  Mathlib was a dependency; with Mathlib gone the pin stands alone, and
  `lake update` resolves it unchanged.
- The Mathlib require was removed (and with it plausible, LeanSearchClient,
  importGraph, proofwidgets, aesop, batteries, Cli from the manifest) and added
  DSLean to `defaultTargets`. Previously a bare `lake build` never compiled
  DSLean, so CI could have gone green without it.


## The feasibility gate: elaborating into a user-defined inductive

**Result: the gate passes, on unmodified DSLean. No source change was needed.**

`fromExternal cat "..."` yields a term of a user-defined inductive type with the
vendored tree exactly as upstream ships it. `Tests/InductiveTarget.lean` is the
evidence and the regression guard.

### Why no change was needed

The design predicted the gate would fail, on the diagnosis that the `fromExternal`
elaborator discards the ambient expected type so "the target type never reaches
unification". The first half of that is true — see the patch below — but it is
not what the gate depends on. In

```
"leaf" n <==> Toy.leaf n
"(" a "+" b ")" <==> Toy.node a b
```

the targets are *headed by the constructors* `Toy.leaf` and `Toy.node`. Those
pin the result type by themselves: `ExprPattern.unify` builds the application
from the eager pattern and each blank takes its type from the constructor's
signature. Nothing on that path consults the expected type. The predicted
failure never occurred.

Where the ambient type *is* what fixes a type parameter — `Box Nat` vs
`Box Int` — Lean's outer unification of the elaborator's result against the
ascription already handles it, again without DSLean's help.

**Scope of what this establishes.** A **constructor-headed** target reaches a
user-defined inductive. That is the shape the Go grammar uses, so the grammar's later statement forms are
unblocked. It does *not* establish that a target needing the ambient type to
decide *which* type it is will work — see "Limits" below.

### The patch that was investigated and reverted

A `-- GOFIPS` patch to `DSLean/ExternalToLean/Main.lean` was written, tested,
and then **reverted** so the vendored tree stays byte-identical with upstream.
Recorded here in full so it can be re-applied if a later change needs
expected-type propagation.

Rationale for reverting: the patch was mandated on a diagnosis that proved
false, no test depends on it, and its only measured effect is the one numeral
route below. The governing concern is a small, defensible trusted surface, and
It was established early that a byte-identical vendored tree makes toolchain carries
free. A permanent local fork of a CC BY 4.0 file that nothing needs is cost
without benefit. Cost if this judgement is wrong: this one small change has to
be re-applied.

Replace the `elab` wrapper at the end of `ExternalToLean/Main.lean`:

```lean
-- TODO: how do I make these terms instead?
elab "fromExternal" cat:ident input:str : term => do
  let cat := cat.getId
  let input := input.raw.isStrLit?.get!
  let out ← fromExternal' cat input
  return out
```

with:

```lean
syntax (name := fromExternalTerm) "fromExternal" ident str : term

@[term_elab fromExternalTerm]
def elabFromExternalTerm : TermElab := fun stx expectedType? => do
  let cat := stx[1].getId
  let input := stx[2].isStrLit?.get!
  let expectedType? ← expectedType?.mapM instantiateMVars
  let out ← fromExternal' cat input expectedType?
  return out
```

`fromExternal'` needs no change; it already takes `(expectedType? : Option Expr
:= none)`.

**The trap to avoid when re-applying.** The obvious one-line version is
`elab "fromExternal" cat:ident input:str : term <= expTy => ...`. It does not
work. `Lean/Elab/ElabRules.lean:58` expands the `<= ty` binder to
`Term.withExpectedType`, and that (`Lean/Elab/Term/TermElabM.lean:1411`)
**throws** `"expected type must be known"` when there is no expected type:

```lean
def withExpectedType (expectedType? : Option Expr) (x : Expr → TermElabM Expr) : TermElabM Expr := do
  tryPostponeIfNoneOrMVar expectedType?
  let some expectedType ← pure expectedType?
    | throwError "expected type must be known"
  x expectedType
```

`fromExternal` is legitimately used with no expected type — `#check fromExternal
smoke "yes"` in `Tests/DSLeanSmoke.lean`, and most of `DSLean/Examples.lean` —
so that sugar breaks working code. Without the binder, `elab` expands to
`fun stx _ => ...` (line 70), discarding the type outright; that is what the
upstream `-- TODO: how do I make these terms instead?` is pointing at. An
explicit `syntax` + `@[term_elab]` is the form that gets the raw `Option Expr`
without demanding it be present. Note also that `expectedType?` is not in scope
under the plain `elab` form, and `Lean.Elab.Term.getExpectedType?` does not
resolve there either — both fail with `unknown identifier`.

### What the patch actually changed

Measured by building both trees and diffing the elaborated terms. **One**
observable difference, in the whole-input-numeral route only:

`elabExternal`'s num branch is the single place in DSLean that branches on
`expectedType?` being `some` vs `none`. Unpatched it takes the `none` fallback
and returns a bare `Nat` literal, which Lean then coerces from the outside;
patched it synthesises `NatCast` against the ambient type inside the elaborator.
For `#check (fromExternal numonly "1" : Int)` under `set_option pp.all true`:

```
unpatched:  @Nat.cast.{0}      Int instNatCastInt (@OfNat.ofNat.{0} Nat (nat_lit 1) ...)
patched:    @NatCast.natCast.{0} Int instNatCastInt (@OfNat.ofNat.{0} Nat (nat_lit 1) ...)
```

Same value, different route. Everything else probed was identical: polymorphic
user inductives, postponed targets (`"nil" <==> []`, `"empty" <==> Box.empty`),
and `a "+" b` at `Int` vs `Nat`.

Mechanism: `ExprPattern.unify` (`DSLean/Utils/Pattern.lean:211`) consumes
`expectedType?` **only** in its `.postponed` branch (line 217,
`elabTerm stx expectedType?`). The `.eager` branch ignores it and `go` recurses
over the abstracted mvars without it. So propagating the type reaches
`elabExternal`'s num branch and the postponed branch, and nothing else.

### Limits found while probing (relevant to the grammar's statement forms)

These hold **with and without** the patch — it neither causes nor fixes them.
They matter because leaf-determined typing (untyped constants) is about exactly
this:

1. A numeric target with no cast function does **not** pick up a non-`Nat`
   `OfNat` instance from the ambient type. `"zero" <==> 0` ascribed to a
   `structure Pt` with `instance : OfNat Pt 0` fails with `0 has type ℕ but is
   expected to have type Pt`. The num branch only ever tries `NatCast`, so a
   type with `OfNat` but no `NatCast` is unreachable. Ascribing to `Float`
   fails identically.
2. A target that cannot elaborate without the expected type still cannot.
   `"dflt" <==> default` ascribed to an inhabited inductive fails with
   `failed to synthesize Inhabited ?m.1`, identically either way, because of
   the `.eager`/`.postponed` split above.

**Consequence for the Go grammar: give every numeric leaf an explicit cast
function in its target** rather than letting an untyped literal take its type
from context. That is what the fragment's leaf-determined-types rule already
requires, and the elaborator will not rescue a violation — which is the
behaviour leaf-determined typing asks for (fail, not default), though it surfaces
as a Lean type mismatch rather than a DSLean-level diagnostic. The expression semantics should
decide whether that diagnostic quality is acceptable.

### How this was verified

Every claim above was checked by building each tree (`lake build DSLean`),
running the probe, switching, rebuilding and running again — not by reading the
code alone. `Tests/InductiveTarget.lean` is mutation-tested: changing the
expected `Toy.leaf 2` to `Toy.leaf 9` makes the `#guard` fail, so it is
load-bearing rather than vacuous.

Note on running these: when this was written DSLean was not in
`defaultTargets`; it is now (it was added later), so a bare `lake build` compiles
it. Run individual test files with `lake env lean <file>`.

## DSLean changes the grammar needed

The feasibility gate found the vendored tree sufficient and reverted the one
patch it had tried. The expression grammar is the first to declare a real grammar, and it
needed four `-- GOFIPS` changes. Each was found by measurement and each is
load-bearing (verified by reverting it and watching a specific guard in
`Tests/GrammarExpr.lean` fail).

**Opt-in status, which differs per change — read this before a carry-forward.**
Changes 1, 3 and 4 are opt-in and change nothing for a DSL that does not use
them: 1 fires only when a rule passes `(precedence := k)`, and 3 and 4 only
when the declaration passes `(identCast := f)` (with no `identCast` the
equivalence's `postprocess` is `none` and the new branches never run).

**Change 2 is NOT opt-in.** It fires on `isDelimited` alone — any category with
an atom on each side — so it applies to every DSL, including one that declares
no precedence at all. Measured: a DSL with no precedence options and the rule
`a "<" b ">" c` fails on `1 < 2 + 3 > 4` with the change reverted and parses
with it applied, because the middle operand is widened from 61 to 60. It is a
widening, so it admits inputs that previously failed rather than changing how
anything already-parsing parses, and `DSLeanSmoke`, `InductiveTarget` and
`DSLean/Examples.lean` are unaffected. But "unlikely to break anything" is not
"opt-in", and a future carry-forward should treat it as a behaviour change to
every DSL in the tree.

### 1. Argument precedences now track `options.precedence`

`DSLean/ExternalToLean/Parsing.lean`, in `addPrecedences`. Upstream ships the
line `let prec := prec + options.precedence` **commented out**, so a rule's own
node precedence moves with `(precedence := k)` (the
`let prec := 60 + options.precedence` in `declareExternalSyntax`, further down
the same file) while its ARGUMENT precedences stay pinned at 60/61. Only two levels are then reachable: any node above 61 clears
every other node's hardcoded right-argument requirement, so a looser operator
gets absorbed as the right operand of a tighter one.

Go's expression grammar has five binary levels, so two is not enough. The
measured failure is exactly with the line commented out,
`^(v-1)&x | (v-1)&y` parses as `^((v-1) & (x | ((v-1)&y)))` — a single `bnot`
at the root instead of an `or`, which is a different function and would have
been a silently wrong model. Uncommenting the line gives the standard
precedence-climbing encoding (60+k left, 61+k right) that the
`ExternalEquivalenceOptions.precedence` field plainly exists for.

The levels in `Go/Grammar.lean` are spaced by TWO, but that is headroom and not
necessity — spacing by one was tried and the whole test file passes. See "The
expression grammar" below.

### 2. A `cat` with atoms on both sides takes upstream's own 60

Same file and function. Upstream already drops a cat from 60/61 to a flat 60
when `startsWithAtom && hasSeparators` — a pattern "nicely interspersed with
atoms" needs no precedence protection, because the atoms delimit it. That test
looks at the whole pattern, so it misses any pattern whose FIRST element is a
cat: every infix and every postfix rule. This change extends the same 60 to a
cat that has an atom immediately before it AND immediately after it, which is
interspersed in exactly the same sense whatever the pattern starts with.

**What the test actually does, which is broader than "bracketed".** Nothing
inspects the atoms, so it does not distinguish a bracket from any other
separator. The cases this project needs are the subscript of `s "[" i "]"` and
the arguments of `"min" "(" a "," b ")"`, but `a "<" b ">" c` matches too and
its middle operand is widened the same way — which is why this change is not
opt-in; see the note at the top of this section.

Consequence measured without it: with the index rule at `(precedence := 12)`
its subscript demanded precedence 73, so `s[1]` and `s[(1 - 1)]` parsed but
`s[1 - 1]` failed with `Syntax error in input: some (expected ']')`. Go
requires no such parenthesis.

Lowering the index rule's own precedence is NOT a fix: at precedence 0 the
subscript parses, but `^s[1]` then parses as `(^s)[1]` and `s[0] ^ s[1]` fails
outright. The rule has to bind tightly while its subscript binds loosely.

**The value pushed is 60, matching upstream's branch, not 0.** An earlier draft
used 0. 60 was then checked to suffice for every delimited position in the Go
grammar — including operands at the loosest declared level, `s[1 == 2]` and
`min(1 == 1, 2 < 2)`, and the nested `s[min(1 - 1, 2)]` — with the full test
suite passing. 60 is preferred because it is the value upstream already uses
for the analogous case, so the change reads as extending one branch's reach
rather than introducing a new precedence, which matters for code we carry.

### 3. `identCast`, so identifiers can be data

`DSLean/Command.lean`, `ExternalToLean/Elaboration.lean`,
`ExternalToLean/Main.lean`, `LeanToExternal/Main.lean`.

Upstream gives a DSL exactly one way to elaborate a parsed identifier: resolve
it as a LEAN identifier in the ambient local context (the `.fvar` branch of
`ExprPattern.unify`). For a DSL whose identifiers are data this is wrong in
both directions. `fromExternal go "x"` reported `Unknown identifier 'x'` unless
Lean happened to have something named `x` in scope — and if it did, the parse
silently picked that up instead of producing `GoExpr.var "x"`. A let-prelude
(`let x : GoExpr := .var "x"` around each call) does work, and was measured to
work, but it makes every parse site carry a binding per Go variable, puts the
variable names in Lean's scope rather than in the string, trips the unused-
variable linter, and cannot express the mandated top-level `#guard`
form at all. It also breaks `toExternal`, which the derivation needs.

`(identCast := f)` makes a parsed identifier elaborate to `f "name"` instead.
It mirrors the `(numberCast := f)` clause already present for numerals —
whose own upstream TODO says "Might be nice to parameterize this" — and is
carried the same way, through the equivalence's `postprocess` field.
`LeanToExternal/Main.lean` gets the inverse so the round trip closes:
recognise `identCast "name"` and emit `name`. A DSL that declares no
`identCast` has `postprocess = none`, the new branch never fires, and
behaviour is upstream's exactly; `Tests/DSLeanSmoke.lean`,
`Tests/InductiveTarget.lean` and `DSLean/Examples.lean` all still pass.

One parser detail: the two clauses could not be written as two adjacent
optional groups, because both open with `(` and the parser commits on that
token, so `(identCast := g)` alone failed with `unexpected token ')'`. They are
factored into an `externalCastClause` category with the choice INSIDE the
parens, which backtracks, and taken as `*` so either order works. Also note
`numberCast` and `identCast` become reserved tokens once declared, so neither
can be used as a Lean identifier inside `DSLean/Command.lean`.

### 4. (not a patch) `external` must be declared at the TOP LEVEL

Not a change to DSLean, but a constraint on its use, recorded here because it
cost real time and is invisible from the source.

`initializeExternalCategory` elaborates `declare_syntax_cat go` in whatever
namespace is open, so inside `namespace Go` the parser category is registered
as `Go.go` — while `declareExternal` and `parseExternal` are both handed
`name.getId`, the bare `go`. The two never meet and EVERY input fails to parse,
including from inside the namespace itself. The symptom is a bare
`Syntax error in input: unexpected trailing characters ...` with no hint of the
cause.

So `Go/Grammar.lean` declares `external go` outside `namespace Go` and spells
its targets `Go.GoExpr.…` in full. The grammar's later statement forms must keep it there.

### Re-applying on a future carry from upstream

All four spots are marked `-- GOFIPS` with the reason inline. The expected diff
against upstream is now:

```
diff -r ~/TWISTED-lean/lean/DSLean DSLean
```

showing `Command.lean`, `Examples.lean`, `ExternalToLean/Elaboration.lean`,
`ExternalToLean/Main.lean`, `ExternalToLean/Parsing.lean` and
`LeanToExternal/Main.lean`. `diff ~/TWISTED-lean/lean/DSLean.lean DSLean.lean`
must still be empty.

Changes 1 and 2 are arguably upstream bugs rather than local policy — one is a
commented-out line that the surrounding code assumes is live, the other a case
analysis that misses infix and postfix patterns — and are worth reporting
upstream rather than carrying forever.

## DSLean changes Phase 1 needed

Phase 1 added **seven** `-- GOFIPS` changes to DSLean, numbered 5 to
11, which with the four of Phase 0 (1 to 4) make eleven: 5, bounded
elaboration depth for same-kind chains; 6, Go integer literals; 7, a dotted
identifier re-parsed; 8, Go's lexical pre-scan; 9, forbidden-token scopes;
10, the block-body slot; 11, a `:` between the brackets of a slice
expression, stepped over by the bracket-pair test as a `,` is (it came with
fixed slices; see its section). (The design's list of four intended changes
became 5, 9, 10 and 6; 7 and 8 were found during implementation.) Change 9
also added one further condition to change 5 (spine blank not under
`.mdata`). Change 5 is not opt-in and applies to every DSL in the tree;
changes 6, 8, 9, 10 and 11 are opt-in (11 acts only for a rule declared with
`bracketForbids := ":"`); change 7 applies only to a DSL that declares
`identCast`.
The paragraph that follows is about changes 5 and 6; changes 7 to 11
have their own sections, which say what was checked for them.
`Tests/DSLeanSmoke.lean`, `Tests/InductiveTarget.lean` and
`DSLean/Examples.lean` still pass, `DSLean/Examples.lean`'s output is
byte-identical to the output before the changes (measured: same sha1 over
the same file elaborated against both trees), and every existing grammar and
rejection test passes unedited.

### 5. Statement count no longer counts against the depth cap

**The problem.** `elabExternal` guards its recursion with a depth cap of 1000
("There is likely an infinite loop in the specification"), and upstream
recursed into every blank at `depth + 1`. The sequencing rule `a ";" b` parses
a statement list as a LEFT-nested chain of `;` nodes, one per statement, so
depth grew one per statement. Measured: a 1,600-statement body (`x = x ^ 1`
repeated, `Tests/GrammarScale.lean`) was refused with "Elaboration failed:
exceeded maximum recursion depth", though nothing in it loops. The spike on
`spike/calls` hit the same wall with `p521Mul`'s 1,510 statements and raised
the cap to 100000.

**Why the grammar cannot fix it.** Right-nesting the rule does not help: a
right-nested chain is exactly as deep. DSLean has no repetition (`many`,
`sepBy`) in an external pattern, so a list cannot be one node. Depth is set
by the elaborator, so the fix is there.

**The change** (`DSLean/ExternalToLean/Main.lean`, `elabExternal`). Before
elaborating a rule node, `elabExternal` follows its SPINE: the node, then its
unique blank whose syntax has the same kind (so the same rule), then that
node's, and so on, stopping at a node with zero or several same-kind blanks.
It follows a spine only through a rule whose target is `chainable`: an
`.eager` pattern with no binder variable and no `fun`, `∀` or `let` in the
target or in the types of its metavariables. It then elaborates the innermost
node first and each node above it in a loop, handing each the value for its
spine blank through a new `override` argument to `blankCont`. Every other
blank is elaborated as upstream does, at `depth + 1`; every spine node is
elaborated at the depth of the call that found the spine. Any other node, and
a chain of one node, takes upstream's path unchanged. The helpers are
`matchRule`, `chainable` and `elabRule` (upstream's rule elaboration, moved
into a `where` helper and so re-indented; its body is otherwise unchanged
apart from receiving the rule match from its caller, so a spine node is
matched once, and passing `override`).

**Depth is bounded only along SAME-KIND chains.** A chain that alternates
rules is not a spine, because consecutive nodes have different kinds:
`x + x - x + …` with 1,200 operators still reaches the cap (measured), as it
did before. A long `x + x + … + x` (1,500 operands, measured) or
`x ^ x ^ … ^ x` (1,500 operands, measured, a tree 1,499 levels deep)
elaborates, as does any statement list, since every link is the same `;`
rule.

**When the result is identical to upstream's, and why.** For a `chainable`
rule, always, in value:

* `ExprPattern.unify` ignores its expected type for an `.eager` target
  (`DSLean/Utils/Pattern.lean`), so a spine node's value does not depend on
  the type its parent asks of it, and elaborating it before the parent's
  `unify` runs gives the value upstream's recursion would.
* With no binder in the target, the parent elaborates that blank in the
  caller's own local context, which is where the loop elaborates it.
* The parent's `unify` then checks the handed-over value against the blank
  with the same `isDefEq` it applies to a recursively elaborated one. There
  is no fallback path: the value is never elaborated twice.

The binder condition is load-bearing. A first version had no such condition,
and upstream's own `let` example (`($name) "=" val ";" rest <==> let name :=
val; rest`, in `DSLean/Examples.lean`) elaborates `rest` with `name` in
scope. Reusing a `rest` elaborated outside the `let` read the wrong
variable. `x = float(1); y = x + x; y` failed with `Unknown identifier 'x'`.
Under an ambient Lean `let x : Float := 5` it silently evaluated to 10.0
instead of 2.0. `Tests/DSLeanChains.lean` pins upstream's behaviour on both
(the full `let` term, and 2.0), and a binder-free chain's value besides.

**What can differ, none of it a value:**

* **Which error is reported, when a chain holds more than one.** Spine nodes
  are elaborated innermost first. Upstream reaches a parent's other blanks
  before its spine blank when they precede it in the target, so with errors
  in both places upstream reports the parent's and the loop reports the
  inner one. With one error, the same one is reported.
* **Message wrapping is restored, metavariable numbering is not.** An error
  inside a spine node is rewrapped with one "Type mismatch when filling in
  blank '…'" prefix per ancestor, which is what upstream's nested `unify`
  calls produce. Measured on a binder-free chain DSL with an ill-typed first
  element: the wrapper chain is identical to upstream's, but a metavariable
  printed in the innermost message is numbered differently (`?m.1` against
  `?m.3`), because fewer metavariables exist when the inner node runs.
* **Order of messages and info-tree entries** emitted by different nodes.

**The spine blank must not sit under `.mdata` (Phase 1).**
`ExprPattern.unify` does not descend into an `.mdata` node (an annotation,
such as `no_index`), so upstream never elaborates a blank under one: it stays
a metavariable. The loop, which hands the spine blank its value directly,
would fill it anyway. So `chainable` (`Main.lean`, `-- GOFIPS`) now also
requires that the spine blank, located through the pattern's `varMap` and its
position among the abstracted metavariables, occurs under no `.mdata` node of
the target; a spine blank it cannot locate counts as unsafe. Such a rule
takes upstream's path exactly. `Tests/DSLeanChains.lean` pins it with
`a ";" b <==> (no_index a + b : Nat)`: `one ; one ; one ; one` is
`?m.1 + 1`, as `one ; one` is, which is upstream's term. At `2905bba`,
before the condition, the four-element chain printed `?m.5 + 1` (measured):
the loop elaborated the inner nodes, whose results upstream's `unify` then
never used, so only metavariable numbering showed it. The value was the
same open term either way; the condition makes the path, and so every
message, upstream's. No DSL in the tree puts a blank under `.mdata`, so no
derived term changes.

**The cap is unchanged at 1000**, so it still gives its early diagnostic for
a specification that genuinely loops. The fallback of raising it was not
needed.

**Cost.** `/usr/bin/time -l lake env lean Tests/GrammarScale.lean` measured
about 2.2 s real (Apple silicon), including the 1,600-statement body and the
single-statement parse it is compared against.

### 6. Integer literals are decoded by Go's rules, for a DSL that asks

**The problem.** Upstream decoded a `num` token with `String.toNat?`, which
reads decimal digits (and `_`) only. Every hex, binary and `0o` literal
elaborated to "Internal assertion failed: malformed num syntax", and `017`
elaborated to 17 where Go reads 15. Every literal in the fiat-generated bodies
is hex.

**The change.** A new clause on an `external` declaration,
`(numberSyntax := "go")` (`DSLean/Command.lean`; `"go"` is the only value
accepted), carried to the numeral equivalence as `goIntLits`
(`Utils/Datatypes.lean`, `ExternalToLean/Elaboration.lean`,
`initializeExternalCategory`). When it is set, the `num` branch of
`elabExternal` decodes with `decodeGoIntLit`, one decoder written to the
go1.24 spec's `int_lit`. When it is not, the branch is upstream's `toNat?`
exactly, so every other DSL is unaffected; `Tests/Numerals.lean` pins that
with a DSL that omits the clause (`017` is 17, `08` is 8, `0x1F` is
"malformed num syntax"). `Go/Grammar.lean` declares the clause. The
expected diff against upstream (see "Re-applying on a future carry from
upstream") now also shows `Utils/Datatypes.lean`, for the `goIntLits`
field.

`decodeGoIntLit` reads decimal, `0x`/`0X`, `0o`/`0O`, `0b`/`0B` and legacy
octal. It is its own decoder rather than Lean's `Syntax.decodeNatLitVal?`
because the two disagree with Go:

| text | `decodeNatLitVal?` | Go | `decodeGoIntLit` |
|---|---|---|---|
| `017` | 17 | 15 (legacy octal) | 15 |
| `0_17` | none | 15 | 15 |
| `08`, `09` | 8, 9 | not a literal | refused |
| `1__0` | 10 | not a literal | refused |

The rules: a literal with a leading `0`, more than one character and no base
letter is octal, and one containing `8` or `9` is refused; `_` may stand only
between two digits or between a base prefix and the first digit; a digit
outside the base is refused. `0` alone is decimal zero. A refusal is an
elaboration error naming the literal and the reason, for example
`Go integer literal '08': a literal with a leading 0 is octal, and 8 is not an octal digit`.
`Tests/Numerals.lean` pins each spelling, the refusals with `#guard_msgs`.
Some malformed spellings never reach the decoder, because Lean's tokenizer
already refuses them at parse time: `0x`, `0x_`, `1_`, `0xG` and `0b2` each
give "Syntax error in input" (measured).

### 7. A dotted identifier is re-parsed, never handed to `identCast`

**The problem.** Lean's tokenizer continues an identifier across any `.`
followed by an identifier character (`identFnAux`, `isIdCont`), so `c.f` and
`bits.Mul64` each arrive as ONE identifier token, whatever rules the DSL
declares; a `.` atom does not split them. Through `identCast` the Go grammar
therefore produced `ident "c.f"`, a variable named `c.f`, and
`c.f := uint32(3); return c.f` evaluated to 3 though Go rejects the program
(the Phase 0 dotted-name defect). A selector rule `x "." f` alone fixes
nothing, because it never sees the dot. Measured with the grammar and
this change reverted: `a.b.c` parsed to `ident "a.b.c"` and `c.f := e` to
`define ["c.f"] [ident "e"]`, while `(c).f`, where `)` ends the token
before the dot, was already `sel (ident "c") "f"`.

**The change** (`ExternalToLean/Main.lean`, the `identCast` branch of
`elabExternal`). When the DSL declares `identCast` and the identifier has
more than one part, the parts are joined with " . ", parsed in the DSL's own
category with `parseExternalWithNamespace`, and that parse is elaborated in
place of the identifier. So the DSL's own `.` rule decides what a dotted name
means, and each part reaches `identCast` on its own. If the parts do not
parse, the identifier is refused ("identifier 'c.f' contains '.', and its
parts 'c . f' do not parse in this language"). A one-part name that still
contains `.` (spellable only as `«a.b»`) is refused too. A DSL without
`identCast` is untouched; no DSL in the tree other than `go` declares it.
`Tests/DSLeanDotted.lean` pins both refusals with a DSL that has no `.` rule.

**Why re-parse rather than build the selector in DSLean.** DSLean knows
nothing of Go. Re-parsing routes a dotted name through the same rule as an
explicit `.` after any other primary (`f(x).y`, `s[i].f`, `(c).f`), so
`c.f`, `c . f` and `(c).f` give one tree, as in go/parser, from one rule.
The re-parse happens at a leaf, so the selector binds exactly as tightly as
the identifier it replaces: `-c.f` is `unop "-" (sel …)`, `c.f[i]` is
`index (sel …) i`, `c.f(x)` is `call (sel …) [x]`.

**What the Go grammar does with it.** The selector rule is
`x "." f <==> SExpr.sel x (selName f)` at `primaryLevel`. `selName` needs a
`SelName f` instance, which exists only for an identifier, so a field that
is not one fails to elaborate. A name on the left of `:=` or after `var`
must be an identifier, and those rules demand `NotSelector` of it, so
`c.f := e` fails to parse ("failed to synthesize NotSelector …"), which is
the empty-slice case. Both are ordinary instance arguments of the rules' target
functions (`Go/StmtBuilders.lean`), resolved by DSLean's existing
`synthTCMVarsIn` after the blanks are filled; no further DSLean change.

**One limitation, pinned.** `x.(T)` (a type assertion) fails to parse,
because Lean reads `.(` as one token. Written with a space, `x . (T)`, the
selector rule reads it as `x.T` (`SelName` looks through the parenthesis
marker `paren`, which since Phase 1 is the parenthesis rule's only
trace).
gofmt never writes that space, and `go-oracle asts` refuses a type
assertion, so a body containing either spelling fails
`tools/oracle-check.sh asts`. `Tests/Rejection.lean` pins both spellings.

### 8. Go's lexical pre-scan: Lean's comment openers are not Go

**The hazard.** `parseExternal` hands the input to Lean's own tokenizer, and
Lean's whitespace reader opens a line comment at two minus signs and a block
comment at a slash followed by a minus sign, after any token. Go has no such
comments: `--` is its decrement token and the slash-minus pair is `/` then
unary `-`, which gofmt does emit (`a/-b`, `x*y/-z`). Measured before this
change, each of these parsed SILENTLY to a different program:

| input | parsed as |
|---|---|
| `x = a--b` | `[assign [ident "x"] [ident "a"]]` |
| `x = a -- b; y = c` | the same; `y = c` dropped too |
| `x = s` slash-minus ` c ` minus-slash ` + 1` | `x = s + 1` |
| `return a/-b; return c` | refused, "unterminated comment" (loud, by luck) |

At position 0 Lean does not skip whitespace, so `--int32(5)` happened to
tokenize as two minus signs, and a guard pinned it as a double negation,
which Go's lexer does not accept. Worse, the `i--` loop-header guard in
`Tests/Rejection.lean` passed only because `-- { v = q }` was eaten as a
comment: `for i := 0; i < n; i` gave the identical message.

**The change.** A new `external` clause, `(lexicalSyntax := "go")` (only
`"go"` is accepted; any other value, or a second clause, is refused when the
DSL is declared), stored as `goLexical` on the numeral equivalence like
change 6's `goIntLits`. When it is set, `parseExternal` runs
`goLexicalScan` over the input first. Outside interpreted string, rune and
raw string literals, the scan:

* refuses a slash immediately followed by a minus sign: "Go lexical scan:
  '/' followed by '-' at byte N would open a Lean comment; write '/ -'";
* rewrites each `--`, left to right as Go's lexer reads `---`, to the
  reserved spelling `~-~` (`goLexicalDecrement`);
* refuses an input that already contains `~-~`.

**The spelling `~-~`.** `~` is not a Go operator in a function body, so the
spelling cannot be Go text, and it neither begins nor ends with `-`, so no
rewrite leaves a `--` for Lean to see (`---` becomes `~-~-`). No rule names
it yet: the decrement rule is to be written as `x "~-~"`. Until then
every mapped `--` fails to parse loudly (`i--` gives "unexpected trailing
characters ~-~"; `for … i-- {` gives "expected '++'").

**The normalizer's side.** `normalize-go.py`'s `space_slash_minus`, the last
whitespace step of the mechanical pass, writes a `/` token touching a `-`
token as `a/ -b`. That is the same Go (the two are separate tokens to Go's
lexer), so go/parser's AST and the oracle are unchanged, and a real body
with `a/-b` still derives. Selftests cover `a/-b`, `x*y/-z`, an unchanged
`a / -b`, a pair inside a string, and the pass through `mechanical`. None of
the six pinned bodies contains the pair.

**Other DSLs are unaffected.** Without the clause the scan never runs;
`Tests/DSLeanDotted.lean` pins that a DSL without it still reads `x --y` as
`x`, as upstream does. `DSLean/Examples.lean`'s output is byte-identical to
its output at the Phase 1 base `4109526` (both sha1
`2317b89652b723f4779c76ea9fbcafb776ff9e5e`, elaborated in a worktree at the
base and in the tree).

**Pinned in** `Tests/Rejection.lean` ("Lean's comment openers are not Go"):
each input in the table now fails loudly, as do `x = a---b`, `x = a ~-~ b`
and `i--`; `return a/ -b` and `return x*y/ -z` parse to the trees Go reads.

**Identifiers are read as Lean reads them (spec
Amendment 8).** Lean's identifier reader continues through `'`, `!` and `?`
(`Lean.isIdRest` in Lean's `Init/Meta/Defs.lean`: `Char.isAlphanum`, `_`,
`'`, `!`, `?`, `isLetterLike`, `isSubScriptAlnum`), and a Go identifier
contains none of the three. The scan used to open a rune literal at every
`'`. From a quote inside an identifier on, the two disagreed: the scan
believed it was inside a rune literal and stopped looking for comment
openers, while Lean went on reading Go text. Measured, each of these parsed
SILENTLY:

| input | parsed as | measured at |
|---|---|---|
| `x = a' -- b; y = c` | `x = a'`; `y = c` dropped | `a4494eb` |
| `x = a'` slash-minus ` b ` minus-slash ` + 1` | `x = a' + 1` | `a4494eb` |
| `x = a.b' -- b; y = c` | `x = a.b'`; `y = c` dropped | `a4494eb` |
| `x = a!' -- b; y = c` | `x = a!'`; `y = c` dropped | `aff6ca6` |
| `x = a?'` slash-minus ` b ` minus-slash ` + 1` | `x = a?' + 1` | `aff6ca6` |
| `x = a.b!' -- b; y = c` | `x = a.b!'`; `y = c` dropped | `aff6ca6` |

The first fix (`aff6ca6`) refused a quote directly after a letter, digit
or `_`, which left the last three open. The scan now reads each
identifier exactly as Lean's tokenizer does: from a character satisfying
`Lean.isIdFirst` through every following character satisfying
`Lean.isIdRest`, using Lean's own predicates rather than a copy. It refuses
an identifier containing `'`, `!` or `?` (`goLexicalNonGoIdChar`), naming
that character's byte offset and where the identifier starts: "Go lexical
scan: `!` at byte 5 is inside the identifier starting at byte 4; Lean reads
it as part of the identifier, and a Go identifier never contains it". It
opens a rune literal only at a quote outside an identifier, so `x = !'a'`,
`f('a')`, `a['b']` and `x = 1'a'` (a number, then a rune) pass the scan and
reach the parser, which has no rune rule yet. It also refuses `«`, which
opens a Lean escaped identifier that would swallow Go text up to `»`; Go
allows `«` only inside a literal.

**Consequences.** `a!b`, which used to parse silently as the identifier
`a!b`, is refused. Unspaced `a!=b`, which is valid Go, is refused too,
loudly and with its offset. gofmt always writes `a != b`, and every body this
project derives is gofmt output, so no real input is affected. A letter
inside a number (`0xab`) starts an identifier for the scan; that can only add
refusals, never hide text, and Go allows none of the three characters there.

It is part of the same opt-in `(lexicalSyntax := "go")` pass and marked
`-- GOFIPS` in `DSLean/ExternalToLean/Main.lean`. `DSLean/Examples.lean`'s
output is unchanged (sha1 `2317b89652b723f4779c76ea9fbcafb776ff9e5e` before
and after, the value recorded above). Pinned in `Tests/Rejection.lean`
("Identifiers are read as Lean reads them"). (`a.x'`, which parsed as a
selector with the field `x'` until Phase 1, is refused by the same rule.)

### 9. Forbidden-token scopes, for Go's header rule (Phase 1)

**The problem.** Go reads an unparenthesized `T{` in an `if`, `for` or
`switch` header as the start of the block: go/parser refuses
`if x == T{} { return 1 }` with "expected ';', found '{'". Once the grammar
has a trailing composite-literal rule `t "{" es "}"`, nothing in DSLean stops
it from taking the `{` of every `if c { … }`: `y { return 1 }` becomes a
literal of type `y` and the `if` rule finds no block. Spike (b) measured
this (its Evidence 5): without the rule, `if x == y { return 1 }` and the
derived `constant_time.go` bodies fail, and `for i := 0; i < T{}; i++ { … }`
is accepted.

**Lean's mechanism.** `withForbidden tk p` parses `p` with `tk` forbidden:
reading `tk` inside `p` fails ("forbidden token"), and a trailing parser that
would start with `tk` is not tried, so the trailing loop stops in front of
it and the enclosing rule gets the token. `withoutForbidden p` clears every
forbidden token. Lean uses the pair for `for x in arr do` and for its
brackets. In Lean 4.35 the context holds a SET of forbidden tokens
(`forbiddenTks`), and a nested `withForbidden` adds to it rather than
replacing it, which matters below.

**The change** (`DSLean/ExternalToLean/Basic.lean`, `Parsing.lean`,
`-- GOFIPS` at each site). Three rule options, all off by default:

* `header := true`: every category slot before the rule's first `"{"` atom
  that is not inside a bracket pair is wrapped in `withForbiddenLBrace`
  (`withForbidden "{"`).
* `resetForbidden := true`: the whole rule is wrapped in `withoutForbidden`
  (for a trailing rule, everything after the left operand).
* `bracketForbids := ":"`: the rule's bracket-pair slots are wrapped in
  `withForbiddenColon` (`withoutForbidden (withForbidden ":" ·)`) instead of
  `withoutForbidden`. The reset comes first because of the set semantics
  above: without it, `s[T{}]` in a header still had `{` forbidden inside the
  brackets (measured: "expected forbidden token"). `""` (the default) and
  `":"` are the only values accepted; any other is refused when the DSL is
  declared.

`addForbiddenScopes`, run after `addPrecedences` in `declareExternalSyntax`,
places the wrappers. A slot is **inside a bracket pair** when the atoms on
its left, read outwards through a `,`-separated run of category slots, end
at `(`, `[` or `{`, and those on its right end at the matching `)`, `]` or
`}` (`insideBracketPair`). Such a slot is wrapped in `withoutForbidden` (or
`withForbiddenColon`); this is Go's rule that parentheses, brackets, braces
and argument lists lift the header restriction. Every other slot is left
alone and inherits what its context forbids. In particular **a slot between
two atoms that are not a bracket pair does not lift the restriction**
(spike (b) reset every slot with an atom on each side; that was too broad, because a future rule with a slot between, say, `"lt"` and
`"gt"`, reachable from a header, would silently lift it there). The first
element of a pattern is never wrapped, because a leading category slot is
how `toParserDescr` recognises a trailing rule, and `ident`, `num` and `str`
slots are never wrapped. `withForbiddenLBrace` and `withForbiddenColon` are
registered in an `initialize` block as unary parser aliases, with identity
formatter and parenthesizer aliases; Lean has an alias for
`withoutForbidden` but none for the token-taking `withForbidden`. The
wrappers add no syntax node, so DSLean's positional slot lookup is
unaffected. The expected diff against upstream (see "Re-applying on a
future carry from upstream") now also shows `ExternalToLean/Basic.lean`,
for the three option fields.

**Other DSLs are unaffected.** With no forbidden token in force,
`withoutForbidden` changes nothing, so a DSL that never sets `header` or
`bracketForbids` accepts exactly what it accepted before; the extra wrapper
nodes in its parser descriptor are invisible to parsing.
`DSLean/Examples.lean`'s output is byte-identical (sha1
`2317b89652b723f4779c76ea9fbcafb776ff9e5e`, the value recorded under change
8), and `Tests/DSLeanSmoke.lean`, `Tests/InductiveTarget.lean`,
`Tests/DSLeanChains.lean` and `Tests/DSLeanDotted.lean` pass unedited apart
from the `.mdata` check added to `DSLeanChains`.

**Pinned in** `Tests/DSLeanForbidden.lean`, on a scratch DSL with a header
rule `"when" c "{" "}"`, a trailing `x "{" "}"`, a parenthesis rule, a
`"pair" "(" a "," b ")"` rule and a `"lt" e "gt"` rule: outside a header
`x { }` is the trailing rule; in a header the `{` is the header's;
parentheses and each slot of the `,` pair lift the restriction; `lt x gt`
parses in a header, `lt x { } gt` fails with "expected forbidden token"
(the bracket-pair-only reset), and `lt ( x { } ) gt` parses again. How the
Go grammar uses the options is under "Types and composite literals"
below.

### 10. The block-body slot, for multi-statement loop bodies (Phase 1)

**The problem.** A category slot with an atom on each side takes the
delimited floor of 60 (change 2). The Go grammar's sequencing rule
`a ";" b` is at 59, below that floor on purpose (constraint 3 above
`stmtLevel` in `Go/Grammar.lean`: a sequence must not fill other delimited
slots). The `for` rule's `"{" body "}"` slot is delimited, so a loop body
held exactly one statement, and no renumbering of the levels fixes it (ten
pairs were measured; the note above `stmtLevel` lists them). Spike (a)
(branch `spike/loop-bodies`, note `docs/design/spikes/2026-10-29-loop-bodies.md`)
found the change below; this is its rebuild, against the final Phase 1
rule set.

**The change** (`DSLean/ExternalToLean/Basic.lean`, `Parsing.lean`,
`-- GOFIPS` at each site). One rule option, off by default:
`blockBody := true`. For such a rule, every category slot written
`"{" x "}"` (the atom before it is exactly `{` and the atom after it exactly
`}`, compared by text; `ident`, `num` and `str` slots excluded;
`blockBodySlots`) is parsed as

```
atomic(x:0 lookahead("}")) <|> x:60
```

instead of `x:60`. `addBlockBodies` builds it from Lean's `atomic`,
`lookahead` and `orelse` parser aliases and runs after `addForbiddenScopes`
in `declareExternalSyntax`, so both alternatives carry the slot's
forbidden-token wrapper (`withoutForbidden` for a brace pair); `setCatPrec`
changes only the precedence inside it. None of the three aliases adds a node
to the parsed tree, so the elaborator's positional slot lookup is unchanged.
A rule that sets the option and has no such slot is refused when the DSL is
declared. In the `go` category only the `for` rule sets it; the one other
user is the `struct` rule of the `go_typedecl` category (see "The
declaration grammar" below).

- The first alternative parses the slot at precedence 0, which admits the
  sequencing node, and is kept only if the next token is the closing `}`.
- If it fails in any way (after consuming input, at the start, or by
  stopping before a token other than `}`), `atomic` resets the position and
  the second alternative, the slot exactly as without the option, runs.
- **The fallback is needed.** With `x:0` alone, `for … { v = q; }` changes
  its message from `some (expected '}')` to `some (expected go)`: the
  sequencing rule takes the `;` and fails at `}` wanting a statement.
  Measured on the final rule set (the spike's Evidence 5 reproduced): with
  the slot as plain `x:0`, `lake build Tests` fails in exactly two guards,
  that one (`Tests/Rejection.lean`) and its scratch-DSL twin
  `loop { a = b; }` (`Tests/DSLeanBlockBody.lean`).

**Why no previously accepted tree changes.** Written out in full in the
note above `stmtLevel` in `Go/Grammar.lean`; in short:

1. Every leading rule has node precedence 1024 and every trailing rule
   `60 + k`. Enumerating the final table's trailing rules: `||` 62, `&&` 64,
   comparisons 66, `+ - | ^` 68, `* / % << >> & &^` 70, index, selector,
   both call rules and both trailing composite rules 74, the argument comma
   and trailing comma 61, the keyed element 62, `:=`, `=`, `x++`, `x--`,
   `s[i] = e` and the nine compound assignments 60, sequencing 59. **The
   sequencing rule is the only rule below 60.**
2. Its first token after the left operand is `;`, which starts no other
   trailing rule. So the slot's trailing loop tries the same successful
   candidates at 0 as at 60 at every token but `;`.
3. An input the old slot accepted reached `}` with no `;` at the slot's own
   level, so `x:0` makes the same steps and gives the same tree, and the
   lookahead succeeds.
4. What is added is exactly a `;`-separated sequence of old one-statement
   bodies before the `}`. Everything else reaches the old slot from the same
   position; when both alternatives fail at the slot's first token, they fail
   with the same parsers on the same token, so the message is the old one.

**The `"{" x "}"` slots, and why the option is per rule.** The `go` table
has five: the `for` body, and the element list of `t "{" es "}"`,
`"[" n "]" t "{" es "}"`, `"[" "]" t "{" es "}"` and the elided
`"{" es "}"`. An element list is not a statement list. The change
was first measured applied to all five (the option forced on for every
rule): `lake test` failed only in the guards this change adds, every accepted
probe tree was unchanged, but every input measured with a `;` inside
composite braces, namely `x = T{a; b}`, `x = T{a = 1; b = 2}`,
`x = []T{a; b}`, `x = [2]T{a; b}`, `x = T{{a; b}}`, `x = T{{a = 1; b = 2}}`,
`x = T{f(); g()}` and `{ a = b; c = d }` (the same list as the note in
`Go/Grammar.lean`), moved from the parse failure
`some (expected '}')` to the elaboration failure "failed to synthesize
Go.Surface.ElemItems (List Go.Surface.SStmt)". That widens what composite
braces parse, so the change is opt-in per rule, set on the `for` rule
alone, and `Tests/Rejection.lean` pins the old message for one input per
composite slot (`T{a; b}`, `[]T{a; b}`, `[2]T{a; b}`, and the elided inner
braces of `T{{a = 1; b = 2}}`), plus `T{a, b; c}`, which was not among the
measured inputs. With the option on the `for` rule only, the same 37 probe inputs
give the old output for every input but the multi-statement `for` bodies.

**What a later change must re-check.** A new rule below 60, or a new rule
given `blockBody`, reopens items 1 and 2 above.

**Other DSLs are unaffected.** Without the option `addBlockBodies` returns
the pattern unchanged. `DSLean/Examples.lean`'s output is byte-identical
(sha1 `2317b89652b723f4779c76ea9fbcafb776ff9e5e`, the value recorded under
change 8), and `Tests/DSLeanSmoke.lean`, `Tests/InductiveTarget.lean`,
`Tests/DSLeanChains.lean`, `Tests/DSLeanDotted.lean` and
`Tests/DSLeanForbidden.lean` pass unedited.

**Pinned in** `Tests/DSLeanBlockBody.lean` (a scratch DSL with two
otherwise identical brace rules, one opted in: a sequence parses in the
opted-in rule only, and `{ a = b; }` and `{ }` give the same message in
both), `Tests/GrammarStmt.lean` ("Multi-statement loop bodies": trees, and
the spike's evaluator checks, including per-iteration `:=` shadowing),
`Tests/Rejection.lean` (the re-pinned `;`-separated body, the refusals that
stay, expression items, composite braces), and
`tools/oracle-fixtures/asts-fixtures.json` (eight multi-statement bodies
against go/parser, among them SHA-256 `blockGeneric`'s first
message-schedule loop).

### 11. A colon between bracket-pair slots, for slice expressions

`insideBracketPair` (`ExternalToLean/Parsing.lean`) decides which category
slots lift a header's `{` restriction and, under `bracketForbids := ":"`,
are parsed with `:` forbidden. It walks outwards from a slot over
`slot "," slot …` to the nearest other atom on each side. The slice rules
`s "[" lo ":" hi "]"`, `s "[" ":" hi "]"` and `s "[" lo ":" "]"` need `lo`
and `hi` treated as bracket-pair slots, so that `:` is forbidden in them and
the keyed-element rule `k ":" v` is never tried there: otherwise `lo` takes
`lo : hi` as a keyed element and the rule then fails wanting `:`.

**The change.** `insideBracketPair` takes a flag, `colon`, and with it steps
over a `":"` atom, and the category slot beyond it if there is one, as it
steps over a `","`. `addForbiddenScopes` passes the flag only for a rule
declared with `bracketForbids := ":"`.

**What was checked.** Before the change the only rules with
`bracketForbids := ":"` were the subscript `s "[" i "]"` and
`s "[" i "]" "=" e`, neither of which has a `:` atom, so the flag changes
nothing for them; every other rule is read as before because it does not
pass the flag. The keyed-element rule `k ":" v` does not declare the option.
All existing grammar, rejection and DSLean tests pass; the pins in
`Tests/Rejection.lean` that recorded `x[1:2]`, `break`, `continue`,
`for i := range x` and `for a < b { … }` as parse failures were re-pinned,
since those now parse (and `lower` refuses each of them, while `lowerFn`
translates the slice, `break` inside a loop and the range loop).

### 12. A string-literal leaf, opt-in (`stringCast`)

Added later, with the edwards25519 point functions. A DSL that declares
`(stringCast := f)` gets a string-literal leaf (`process_str`), declared and
elaborated as the numeral leaf is (`declareDefaultElaborators`,
`elabExternal`): a parsed interpreted string literal elaborates to
`f "text"`. A literal containing a backslash is refused, because Lean's
string escapes and Go's do not agree, and with no escape the text between
the quotes is the value in both. A DSL without the clause declares no string
leaf, so every other DSL, and `go_sig`, `go_typedecl` and `go_package`, parse
as before. The `go` category uses it for the panic guard's message (see "The
edwards25519 points"). Change 12 is opt-in; with it the count is twelve.

### 13. A case list with `:` forbidden, opt-in (`caseHead`)

Added with `switch`, for SHA-384/512's `Reset`. A rule declared with
`(caseHead := true)` has every category slot before its first `":"` atom
that is not inside a bracket pair wrapped in `withForbiddenColon` (the
alias of change 11: every token in force cleared, then `:` forbidden), in
`addForbiddenScopes`. Go's `"case" es ":" s` needs it: the case list `es` is
delimited, and without the option the keyed-element rule `k ":" v` reads
`size384: d.h[0]` inside it and the rule then misses its `:`. The price,
recorded beside the rule in `Go/Grammar.lean`: a slice expression `x[a:b]`
in a case list fails to parse (its own `:` is forbidden there). Only the two
`case` rules declare it; every other rule is read as before.

### 14. A slot that may not begin with `{`, opt-in (`elseTail`)

Added with `else if`. A rule declared with `(elseTail := true)` has its last
category slot wrapped in a new unary alias, `withoutLBraceStart` (Lean's
`notSymbol "{"`, then the slot as it was; it reads no token and adds no
node). Go's `"if" c "{" t "}" "else" s` needs it: `s` is an `if` statement
there, and a block after `else` is the other rule, `… "else" "{" e "}"`.
Without the option the slot also reads a one-statement block `{ y = 2 }`
as an elided composite literal, both rules succeed over the same text, and
the parse is ambiguous (measured: "no elaborator found for external syntax
of kind 'choice'"). Only that rule declares it. With changes 13 and 14 the
count is fourteen.

## The expression grammar

`GoFips140Lean/Go/Grammar.lean` holds the rule table; `Tests/GrammarExpr.lean`
is its test. Two things in it are worth knowing before changing either.

### Precedence is Go's, not Lean's and not C's

Five binary levels, highest first: `* / % << >> & &^`, then `+ - | ^`, then the
comparisons, then `&&`, then `||`. Two placements are where a C or Lean
intuition gives the wrong tree, and both are pinned by a test:

- `&` binds TIGHTER than `+`. So `a + b & c` is `a + (b & c)` in Go, where C
  reads it as `(a + b) & c`.
- `|` and `^` are at the SAME level as `+` and `-`, not below them. So
  `a + b | c` is `(a + b) | c` by left association at one level, not by `+`
  outranking `|`.

The ladder lives in `Go.Precedence` as named `Nat`s and is applied with
`(precedence := k)`. Declaration order carries no precedence in DSLean; it is
the `k` values that do the work. Until Phase 1, `&&` and `||` had
named rungs but no rules, and `/` and `%` had no rules either, so a body
using any of them failed to parse. Since Phase 1 all four parse, as go/parser
reads them, and `Go.lower` refuses them, because `GoBinOp` has none of them;
see "Calls, selectors and the remaining operators (Phase 1)" below.

**Spacing by two is headroom, not necessity.** An earlier draft of this file
claimed the gap was required, on the reasoning that a rule at `k` accepts a
right operand at `k+1` so adjacent levels would let a looser operator through.
That claim is false and the reasoning is backwards: a rule declared at `k` gets
node precedence `60 + k` and demands `61 + k` of its right operand, so an
operator at a LOWER level `j < k` can never satisfy it at any spacing.
Measured: the levels set to 0/1/2/3/4/5/6 and the whole of
`Tests/GrammarExpr.lean` passes with no errors. The gap is kept only so a level
can be inserted later without renumbering everything below it. (Phase 1 moved
the whole ladder up by two so that `||` no longer shares rung 0 with the
statements; see below.)

### Negative constants: always type them, and write `-T(n)`, never `T(-n)`

Go has no negative literal — `int_lit` is unsigned and `-5` is a unary
expression — so the grammar maps `-e` to `GoExpr.neg e` and nothing else. That
is the faithful map. It also means the grammar emits well-formed trees that
`evalExpr` refuses, so this is a **constraint on the Go text the fragment
accepts**, not just a note about awkward spellings.

**The cause, once.** `Semantics.lean`'s `litLike` matches `.lit` and nothing
else, so only a node that IS a `.lit` takes its type from a sibling operand. A
`.neg (.lit n)` is not a `.lit`, so it acquires a type from nowhere and the
expression is `none`. That is deliberate — leaf-determined types, no inference
(fail, do not default) — and `litLike` was NOT widened:
the current slice does not need it and widening
an already-checked evaluator for an unused shape is the wrong trade. A later
package that needs bare negative constants can widen it deliberately.

**A bare negative constant is legal Go and `none` here.** This is the part an
earlier draft of this file missed entirely:

| text | parses to | evaluates to |
|---|---|---|
| `a & -1` | `bin .and (var a) (neg (lit 1))` | **`none`** |
| `i1 + -1` | `bin .add (var i1) (neg (lit 1))` | **`none`** |
| `min(i1, -1)` | `min2 (var i1) (neg (lit 1))` | **`none`** |
| `s[-1]` | `index (var s) (neg (lit 1))` | **`none`** |
| `i1 << -1` | `bin .shl (var i1) (neg (lit 1))` | **`none`** |

The working spelling is to type the constant: `a & -uint32(1)` gives
`some (.u32 5)`, `i1 + -int64(1)` gives `some (.i64 0)`, `min(i1, -int64(1))`
gives `some (.i64 -1)`. (`s[-1]` and `i1 << -1` are a run-time panic in Go
regardless, which the fragment also models as `none`, so those two have no
working spelling.)

**With the constant typed, position still matters:**

| text | parses to | evaluates to |
|---|---|---|
| `-int32(5)` | `neg (conv .int32 (lit 5))` | `-5` |
| `int32(-5)` | `conv .int32 (neg (lit 5))` | **`none`** |
| `-int32(2147483648)` | `neg (conv .int32 (lit 2147483648))` | **`none`** |
| `int32(-int64(2147483648))` | `conv .int32 (neg (conv .int64 (lit …)))` | `-2147483648` |
| `-int64(9223372036854775807) - int64(1)` | `bin .sub (neg …) (conv …)` | `int64` minimum |

`T(-n)` fails by the same `litLike` cause, one level in. `-T(n)` fails at a
signed type's MINIMUM because `|min|` is one past the type's maximum and
`coerceLit` rejects it before the negation applies. The minimum is still
reachable through a wider intermediate, as the last two rows show.

Every row in both tables is pinned in `Tests/GrammarExpr.lean` by EVALUATING
the parse, not merely by parsing it, with each refused shape next to the
spelling that works. That is deliberate: a grammar that emits a shape which
parses into a well-formed `GoExpr` and then evaluates to `none` is the failure
mode worth hunting, because the AST looks fine on inspection and only turns
into `none` downstream, in the derivation.

`constant_time.go` uses neither — every `-` in it is binary (`^(v-1)&x`,
`x32 - y32 - 1`) — so nothing in the current slice depends on any of this. It
is written down so a later slice finds the rule rather than a silent `none`.

### Conversion and builtin names were reserved (until Phase 1)

`len`, `min`, `byte`, `uint8`, `uint32`, `uint64`, `int32`, `int64` and `int`
were declared as ATOMS, so none could be a Go variable name in text this
grammar parsed: each was the head of a rule, and on its own failed with
`unexpected end of input; expected '('`. Go permits them as identifiers (they
are predeclared, not keywords).

These atoms were scoped to the `go` category and did NOT become Lean
keywords — checked, because `Prelude.lean` defines `uint32`, `int` and `byte`
as abbrevs: `def probeU32 : uint32 := 7` and `def usesX (x y : Nat)` both
still elaborated.

**Since Phase 1 they are ordinary identifiers** (spec Amendment 2): one generic call
rule replaces the nine dedicated ones, and `Go.lower` recognises `len`, `min`
and the seven type names by identifier and arity. An atom is a keyword to
Lean's scanner, so `uint32(e)` could only be a call of the identifier
`uint32` once `uint32` stopped being an atom; the seven `var x T` rules,
which also named the types as atoms, became one rule `"var" x t` whose type
`Go.Surface.mkVarDecl` checks. `len = q`, `int := q` and `var uint32 byte`
now parse, as go/parser reads them (re-pinned in `Tests/Rejection.lean`).
`lower`'s recognition is by name, not scope: in a body that shadowed
`uint32` with a variable, `uint32(x)` would still lower to a conversion. In
Go that call needs a function value, which the fragment does not have, and
any other value there is a type error; no pinned body shadows a predeclared
name.

### Calls, selectors and the remaining operators (Phase 1)

The grammar now parses every Phase 1 expression form into the surface tree,
as go/parser reads it: calls of any callee and arity, selectors, unary `!`
and `&`, and binary `/`, `%`, `&&` and `||`. `Go.lower` refuses each form
the evaluated tree cannot express, by name; it accepts only `len(e)`,
`min(a, b)` and `T(e)` for the seven basic types, as before. The derived
trees are unchanged in value (`Tests/Derived.lean`, the six
`<prefix>_lower_eq` theorems and `tools/oracle-check.sh asts` pass as
before), and `tools/oracle-fixtures/asts-exprs.json` (since statements were added,
`asts-fixtures.json`) holds 31 fragments
covering the new forms, which `oracle-check.sh asts` checks against
go/parser.

* **Argument lists.** DSLean has one category per language, so a call's
  arguments are built by a comma rule `a "," b` (target
  `Go.Surface.argsAppend`), and one call rule `f "(" args ")"` takes one
  expression or such a list (`Go.Surface.ToArgs`); `f "(" ")"` is the
  zero-argument call. The parenthesis rule is ascribed `SExpr`, so a
  parenthesised list `f((a, b))` cannot flatten into `f(a, b)`. A trailing
  comma, `f(a, b,)` as gofmt writes it when `)` sits on its own line, is a
  postfix comma rule whose result type (`TrailingArgs`) only the call rule
  accepts, so `f(a,,)` and `f(a,, b)` fail; a rule `f "(" args "," ")"` does
  not work, because the infix comma commits on the `,` (measured).
* **Precedence.** `||` and `&&` took rungs 2 and 4, and every level above
  moved up by two, because an expression may not sit at rung 0 with the
  statements (a statement's right operand demands 61). The comma is at rung
  1, between the statements and `||`. The note above
  `Go.Precedence.stmtLevel` has the constraints and the measurements,
  including a re-run of spike (c)'s two failures against these rules: the
  delimited-slot swallow of `y = e` reproduces exactly; the argument-list
  failure becomes an ambiguity (`choice`) against the generic comma; and
  the spike's remedy, a multi-value rung at −1 with `seqLevel` at −2, still
  works, which is what the statement rules will need.
* **Selectors** need DSLean change 7, above, and the instance arguments
  `SelName` and `NotSelector` (`Go/StmtBuilders.lean`).

### Types and composite literals (Phase 1)

The grammar parses types and composite literals into the surface tree as
go/parser reads them; `Go.lower` refuses every composite, every `&`, and
every `var` type other than the seven basic types, by name. The derived
trees are unchanged (`Tests/Derived.lean`, `asts PASS (6 functions)`), and
`tools/oracle-fixtures/asts-fixtures.json` grew from 71 to 108 fragments
covering the new forms and the header cases, all agreeing with go/parser.

* **Types.** A name `T` or `pkg.T` is an ordinary expression (as in
  go/parser); `[N]T`, `[]T` and `*T` have leading rules whose result is a
  `Go.Surface.TypeE`, which is not an `SExpr`, so a type stands only where
  one is accepted (a `var` type, a literal's type, an element type). Their
  operand is at `typeLevel` (16, above `primaryLevel`), so it takes a
  primary and no trailing rule. `Go.Surface.TypeOf t false` is the class of
  things that are types; `identType` makes `bool` and the thirteen integer
  names `SType.basic` and any other name `SType.named`, which is how
  `go-oracle asts` prints them. An array length must be an integer literal
  (`ArrayLen`; `SType.array` holds a `Nat`, and the oracle refuses any other
  length). `*b` where an expression is wanted fails at elaboration (a
  `TypeE` is not an `SExpr`): there is still no dereference.
* **Literals.** `T{…}` and `pkg.T{…}` are trailing rules at `primaryLevel`
  whose left operand must satisfy `TypeOf`; `[N]T{…}` and `[]T{…}` are
  leading rules of their own (Lean's longest match prefers them to the type
  rule followed by the trailing rule). Elements are built by the call
  argument comma: a keyed element `k ":" v` (at `orOrLevel`,
  right-associative) yields a `KeyedElem`, an elided inner literal
  `"{" es "}"` an `Elided`, and the comma joins any mix of these and
  expressions into `Elems` (`ArgsJoin`); a trailing comma is the call's
  postfix comma rule, now yielding `TrailingElems` for element lists. None
  of these is an `SExpr`, so a keyed element or an elided literal is
  accepted inside a literal's braces (`ElemItems`) and nowhere else
  (`x = {1}` and `f(a: 1)` fail). The subscript of `x[…]` and of the
  `x[i] = e` rule is parsed with `:` forbidden (`bracketForbids`), so a
  keyed element is never read there and `x[1:2]` stays a parse failure.
* **Heads.** A literal's type is never a keyword and never a parenthesized
  expression. Keywords: Lean's tokenizer reads most Go keywords as
  identifiers, so `TypeOf` has one default-priority instance per go1.24
  keyword (all 25) with its out-parameter `true`, beside the low-priority
  instance for every identifier with `false`; the builders demand `false`,
  and Lean's out-parameter resolution takes the first solution, so a keyword
  fails. `Tests/Rejection.lean` checks every keyword as `kw{}`, `kw{1}` and
  `kw.T{}`. Parentheses: the parenthesis rule now targets
  `Go.Surface.paren e`, a plain `def` equal to `e`; instance resolution does
  not unfold it, so no `TypeOf` instance matches and `(T){}` fails, as
  go/parser refuses it ("cannot parenthesize type in composite literal").
  `NotSelector`, `SelName` and the call statement's `CoeDep` each get an
  instance through `paren`, so what they accepted before they accept now;
  one message text changed (the `SelName` failure for `x . (a + b)` now
  prints the marker), re-pinned in `Tests/Rejection.lean`.
* **The header rule.** Both `if` rules and the `for` rule carry
  `header := true` (change 9): their header slots are parsed with `{`
  forbidden, so `if x == T{} { return 1 }` fails as in Go
  ("expected 'panic' or 'return'"; go/parser: "expected ';', found '{'"),
  as do `for i := 0; i < T{}; i++ { … }`, `if p == &T{} { … }` and
  `if x == fiat.P256Element{} { … }`. Inside parentheses, brackets, braces
  and argument lists the restriction is lifted: `if x == (T{}) {`,
  `if x == (T{a: U{}}) {`, `if x == f(T{}) {`, `if s[T{}.i] == 0 {` and
  `i < len([4]uint64{1, 2, 3, 4})` in a `for` condition parse. The
  `[N]T{…}` and `[]T{…}` rules carry `resetForbidden` and `header`: an
  array or slice literal is accepted unparenthesized in a header, as
  go/parser accepts it (`for i, l := range [5]uint64{…} {` occurs in
  edwards25519), and its element type does not take the `{` itself. A future
  `switch` rule needs `header := true` on its tag slot.
* **`var x T`** now admits any `TypeOf`. Its operands moved from
  `stmtLevel` to `typeLevel`, so the name stays a primary: at `stmtLevel`,
  `var x [4]uint64` read `x[4]` as the name and `var p *T` read `p * T`.
* **Re-pinned guards** (`Tests/Rejection.lean`, each with its old and new
  behaviour in a comment): `for { v = q }` (now "expected forbidden token"),
  `select { }` (now a `TypeOf` failure), `*b` (now an elaboration failure),
  `[]byte{1, 2}` (now parses; `lower` refuses it) and the `SelName` message
  above. `&b` needed no re-pin here; Phase 1 already moved it.

### Dereference, generic types, `var` lists and `in` (Phase 1)

Parsing all 323 Phase 1 functions found 47 that did not parse, in six
groups. Four were grammar gaps (every form below is accepted by go/parser,
and `tools/oracle-fixtures/asts-fixtures.json` grew from 108 to 122
fragments covering them); one is the normalizer's (empty bodies); one is
Lean's code generator. No function was removed from the set.

* **Dereference (26 functions).** `*e` is now one rule, `"*" e <==>
  Go.Surface.star e` at `unaryLevel`, as go/parser reads it: one node,
  `StarExpr`, whose meaning depends on where it stands. `star` keeps the
  operand's reading (`StarOf`): an expression gives `SExpr.deref e`, and a
  `TypeE` (`*[4]uint64`) gives a pointer `TypeE`. Where a type is wanted,
  `TypeOf (star e)` reads the dereference of a type as the pointer type, so
  `var p *T`, `[]*T{…}` and `Curve[*T]` keep or get the type trees. The
  parenthesis rule takes a `TypeE` too (`ParenArg`), as `SExpr.typeExpr`,
  which is what the conversion `(*[4]uint64)(&diff)` needs. The operand at
  `unaryLevel` makes `*NewCMAC(b)` `*(NewCMAC(b))` and `*T{}` `*(T{})`, both
  as Go reads them; to keep `[]*T{a}` unambiguous the `[N]T` and `[]T` type
  rules now parse their element type with `{` forbidden (`header := true`;
  an element type is never followed by its own `{`). A dereference is not a
  name (`*p := e` fails: no `NotSelector` instance for `star e`).
  `lower` refuses it as `deref`.
* **Generic types (4, ecdh).** `&Curve[*nistec.P224Point]{…}`: an index
  expression whose operand and subscript are types is the type
  `SType.generic T A` (`TypeOf (SExpr.index x i)`). One type argument only;
  go-oracle refuses several.
* **`var` lists and values (8).** `var a, b, c T` is read by a LEADING comma
  rule in the `var` type slot, `"," y t <==> Go.Surface.varRest y t`, so it
  is `var a (, b (, c T))`. A name list in the `var` rule's own slot does
  not work: a slot loose enough for the comma list reads `var x [4]uint64`'s
  name as `x[4]`, and a second `"var"` rule with a list slot also matches
  `var x T`, an ambiguous parse. `var x T = e` is its own rule at
  `orOrLevel`, because a pattern that starts with an atom and holds another
  gives every operand `60 + k`; the price, pinned in `Tests/Rejection.lean`,
  is that `var x [4]uint64 = e` gives `rejectStmt`, and `var p *T = e` and
  `var a, b T = x, y` fail to parse (all legal Go, none in the Phase 1 set).
  Both forms are `SStmt.varSpec names type values`; `var x T` stays
  `varDecl`, so no existing tree moved. `lower` refuses `varSpec`. The type
  slot's class is `VarTail`, which passes `TypeOf`'s keyword index through
  rather than fixing it to `false`: a subgoal with `false` fixed backtracks
  to the low-priority identifier instance and would accept `var a, b select`.
  The `*T` and `T[A]` `TypeOf` instances pass it through for the same reason;
  `Tests/Rejection.lean` checks every keyword in all the new type positions.
* **`in` (2, nistec `boothW5`/`boothW6`).** `in` is a Go identifier and a
  Lean keyword, so Lean's tokenizer never hands it to `identCast`; a rule
  `"in" <==> SExpr.ident "in"` makes it the identifier it is. Any other Lean
  keyword used as a Go identifier still fails to parse, loudly, until it gets
  the same rule; none occurs in the Phase 1 bodies.
* **Empty bodies (5).** The grammar has no rule for empty input
  (`fromExternal go ""` fails), so the normalizer emits `[]` for an empty
  body, with a comment; go-oracle prints `()` for it, and the asts oracle
  compares the two.
* **Code generator depth (2, `p521Mul`, `p521Square`, 1,509 statements).**
  Elaboration succeeds, but compiling the parsed term fails with "maximum
  recursion depth reached in the code generator": the inliner recurses
  through the builders about once per statement. Every Phase 1
  `<prefix>Surface` is declared under `set_option maxRecDepth 100000`
  (`SURFACE_MAX_REC_DEPTH` in tools/normalize-go.py). DSLean's own
  elaboration cap (1000, `elabExternal`) is a separate constant and is not
  affected; `Tests/GrammarScale.lean` still pins it.

Re-pinned guards (`Tests/Rejection.lean`, old and new behaviour in a
comment each): `*b` (now `deref b`), `*T{}` (now the dereference of the
literal `T{}`; `(*T){}` still fails), `f((a, b))` (message only: a missing
`ParenArg` instance), and `f(a,,)`, `f(a,, b)`, `f(,)` (message only: the
leading comma rule gets further before failing, so all three are now parse
errors). No other expectation changed.

## The statement grammar

Same file, `GoFips140Lean/Go/Grammar.lean`; tests are `Tests/GrammarStmt.lean`
and `Tests/Rejection.lean`. **No fifth DSLean patch was needed** — see below.

### Since Phase 1: the safety property lives in `lower`

Read the statement-grammar notes below as history where they name the evaluated tree.
In that first statement grammar the safety property ("out-of-fragment Go is refused, never
mistranslated") lived in the PARTIAL BUILDERS: `identCast` was
`GoExpr.var`, the rules targeted `Go.mkAssign`, `mkDefine`, `mkCompound`,
`mkVarDecl` and `Go.mkForCount`, and each sent a shape it could not model to
`Go.rejectStmt`, which the evaluator refused only when it reached it.

Since Phase 1, the grammar parses into the surface tree
(`identCast := Go.Surface.SExpr.ident`), and the property lives in
`Go.lower`. `mkAssign` and `mkCompound` are total; `mkDefine`, `mkVarDecl`
and `mkForCount` send a non-name or a near-miss loop header to
`Go.Surface.rejectStmt` (`define [] []`), which `lower` refuses; and `lower`
refuses every surface form the evaluated tree cannot express, at translation
time, wherever it sits, so the derivation (`Go.lowered … (by decide)`)
refuses the whole body. The `Tests/Rejection.lean` guards test that through
`GoTest.ls`, which marks each statement `lower` refuses as `Go.rejectStmt` so
the old guards still read as they did, and `GoTest.lx`, which since Phase 1
fails to elaborate on a refusal, so no guard can pass on a refusal it does
not name. Phase 1 added one parse-time refusal on top: `:=` and `var` demand
`NotSelector` of their name, so `c.f := e` fails to parse.

### Phase 1 statements (Phase 1)

Phase 1 adds the statement forms it needs, each parsed into the surface
tree as go/parser reads it and refused by `Go.lower` (which is unchanged),
since the evaluated tree has none of them: multi-value `=` and `:=`
(`x6, x5 = bits.Mul64(x4, y)`, `_, c := bits.Add64(a, b, 0)`), `x++` and
`x--`, a call as a statement, `var x T` for `bool` and every predeclared
integer type, multi-result `return`, and `if c { return e1, e2, … }`.
`Tests/GrammarStmt.lean` pins each tree; `tools/oracle-fixtures/asts-fixtures.json`
(renamed from `asts-exprs.json`) holds them all, 71 fragments, and
`tools/oracle-check.sh asts` checks each against go/parser.

* **No new rung.** The multi-value forms need no rule of their own. The
  comma node (61) already satisfies both operand slots of `x "=" e` and
  `x ":=" e` (60 on the left, 61 on the right) and the `return` operand, so
  those rules already received the lists and failed only in elaboration
  (measured for `return a, b`). Their targets are now builders
  that take one item or a list by type class (`Go/StmtBuilders.lean`,
  "Statement builders over lists"). The calls spike's `x "," y "=" e` needed
  a rung below the argument floor and `seqLevel` at −2; this route needs
  neither, and the ladder is unchanged.
* **The blank identifier** (spec Amendment 15) has a rule, `"_"`, whose target is
  `Go.Surface.Blank`, not an expression. The comma rule's target
  `argsAppend` builds a `List SExpr` when neither operand holds `_` and a
  `Targets named` otherwise (`ArgsJoin`, an `outParam` class), where `named`
  records a non-blank item. An `=` target slot takes every shape (`ToArgs`);
  a `:=` name slot (`DefineNames`) takes an item, a plain list, or
  `Targets true`, so `_ := e` and `_, _ := f()` fail to elaborate; values,
  results and arguments (`ValueArgs`, `CallArgs`) take no `_` at all; `var`
  takes an `SExpr`, so `var _ uint64` fails. In a target list `_` is
  `ident "_"`, as go-oracle prints it.
* **Call statements.** There is no rule: one yielding a statement from
  `f "(" args ")"` would duplicate the call rule and parse ambiguously.
  Instead the sequencing rule's target `Go.Surface.seq` and the loop body
  take an operand of any type with a `ToStmts` instance: a statement list,
  or an expression, which becomes `exprStmt` if it is a call and
  `Go.Surface.rejectStmt` otherwise. A whole input that is one call becomes
  a statement list by a `CoeDep` instance for `call` only, so a non-call
  expression standing alone fails to elaborate. A class indexed by the VALUE
  (failing for a non-call everywhere) was tried first and abandoned: on the
  left operand of `;` the value is the whole list so far, repeated in every
  instance term, and `Tests/GrammarScale.lean`'s 1,600-statement body timed
  out in the compiler ("(deterministic) timeout at `«LCNF simp»`"); with a
  field-less class it took 4.8 s in "compilation (LCNF base)".
* **`x++` and `x--`** are `x "++"` and `x "~-~"` (the pre-scan's spelling of
  `--`, change 8), at `stmtLevel`. That forced one change to the `for` rule:
  it read `post "++"`, naming the atom, and its post slot is delimited, so
  it would now take `i++` whole as a statement and then find no second `++`.
  The rule is now `"for" init ";" cnd ";" post "{" body "}"`, with `post` a
  statement that `mkForCount` requires to be `i++` for the loop's own `i`.
  So `i--` and `i += 2` there parse and become `rejectStmt` (refused by
  `lower`), where they used to fail to parse.
* **`var x T`** admits `bool`, `byte`, `rune`, `int`, `int8`…`int64`, `uint`,
  `uint8`…`uint64` and `uintptr`, each as `SType.basic` (as Phase 1 treats a
  type name: an identifier, not an atom). `lower` accepts the seven of
  `GoType` and refuses the others by name ("type bool (want one of the seven
  basic types)"). Array, pointer and named types come later in Phase 1.
* **go-oracle** maps `AssignStmt` with any number of targets and values
  (refusing a `:=` whose every name is `_`, as the grammar does),
  `IncDecStmt` as `(incdec e "++")`, an `ExprStmt` whose expression is a call
  as `(expr e)` (any other is refused), `ReturnStmt` with any number of
  results, the guarded return with at least one, and `DeclStmt` for the
  fourteen type names.

**`rejectStmt` has its own construct name** (an earlier fix). `lower` used to
report `Go.Surface.rejectStmt`, the empty `define`, as construct `"define"`
("one name and one value"), which would count a near-miss loop header or a
non-call expression statement as a define in a table of refusals. It is now
`"rejectStmt"`, with a detail listing the builders that produce it (the tree
does not record which one did). The guards that pinned `"define"` for a
`rejectStmt` (`Tests/Lower.lean`: `a + b := c` and the `i <= n` header;
`Tests/Rejection.lean`: the `i--` and `i += 2` post clauses, `x + 1` and
`x[i]` as statements, `a, c.f := e, g`) now pin `"rejectStmt"`. A real
multi-name or blank-only `define` is still `"define"`.

**Guards re-pinned** in `Tests/Rejection.lean`, each with its old and new
behaviour in the file: `a, b := f()` (elaboration failure, now a
two-name `define` that `lower` refuses); the `for` post clauses `i--` and
`i += 2` (parse failure "expected '++'", now `rejectStmt`) and the truncated
header (now "expected '{'"); `return _`, `f(_)` and `x + _` (parse failures,
now elaboration failures, since `_` parses); `x = a--b`, `x = a -- b; y = c`
and `x = a---b` (the parse now stops one token later, after the decrement)
and `i--` (now the decrement statement).

### New `fstmt` arms go in helper functions

Put a new statement form's translation in a function outside `Lower.lean`'s
`fstmt`/`fstmts`/`fclauses` mutual block (as `defineOne`, `assignOne`,
`retOne`, `condParts` and `switchChain` are), with only a one-line dispatch
arm in `fstmt`. The `rfl` theorems in `Tests/Lower.lean` unfold `fstmt`
whole: `slice_lower_eq` needs about 150,000 of the 200,000 default
heartbeats with the SHA-384/512 forms out of line, and with them inline it
ran out.

### The `String`-slot problem, and why no patch

`GoStmt.assign`, `define`, `compound` and `varDecl` each hold a `String`,
while `identCast := GoExpr.var` (as it was originally; since Phase 1 it is
`Go.Surface.SExpr.ident`) makes a parsed identifier a `GoExpr`. So the
obvious rule `x "=" e <==> Go.GoStmt.assign x e` fails:

```
Type mismatch when filling in blank 'x': expected to unify with ?m.1,
got GoExpr.var "y".
```

Three routes measured:

1. **Antiquot**, `($nm) "=" e <==> Go.GoStmt.assign nm e`. Rejected at
   DECLARATION — "Variables don't match. Got [e] on lefthand side and [nm, e]
   on righthand side" — because an antiquot contributes a binder name and
   `checkVars` compares variable names. Confirms what the reader
   found.
2. **A DSLean patch** to `ExternalToLean/Main.lean`: in the `identCast`
   branch, test `expectedType?` for `String` and return the bare name. Written,
   built, and measured to work, INCLUDING that a non-identifier reaching such a
   slot still failed to unify (so it was not unsound). Then **REVERTED**, because
   route 3 does the same job inside the DSL. A fifth permanent change to a
   CC BY 4.0 file that nothing needs is cost without benefit, by the same
   reasoning that reverted the earlier patch. To re-apply: in the `.ident`
   case of the `externalIdentKind` branch, before `return mkApp identCastFn …`,
   add `if let some t := expectedType? then if (← instantiateMVars t).isConstOf ``String then return mkStrLit name.toString`.
3. **Partial builders in the rule targets** — what the file used originally,
   and the shape it still uses over the surface tree (see "Since Phase 1"
   above for what changed). Originally,
   `Go.mkAssign`, `mkDefine`, `mkCompound`, `mkVarDecl` took the `GoExpr`,
   matched `.var x` out, and sent anything else to `Go.rejectStmt`
   (`.varDecl "" (.slice .byte)`). `evalStmt` refuses that statement only WHEN
   CONTROL REACHES it — a slice `var` has no zero value in the fragment, which
   the statement semantics pinned — and NOT in every state: a `rejectStmt` in a position control
   never visits is not refused at all. That is why `containsReject` exists; see
   "`rejectStmt` is refused WHEN EXECUTED" below.

**Why PARTIAL and not total.** A total `GoExpr → String` extractor
(`nameOf (.var x) = x`, `nameOf _ = ""`) was tried first and is **unsound**:
`a + b = c` and `s[0] = c` both parsed to `assign "" (var "c")` — measured.
That is out-of-fragment Go silently mistranslated, which the spec forbids.
Returning `List GoStmt` is what makes the bad case expressible as a refusal.
`Tests/Rejection.lean` mutation-tests this: making `mkAssign` total again
fails three named guards.

### Sequencing must use an explicit `;`, not juxtaposition

The gofmt'd stdlib file separates statements by newlines, so the natural rule
is `a b <==> a ++ b`. **It makes the EXPRESSION grammar ambiguous and is
unusable.** `1 - 2 ^ 3` gets a second reading (`1 - 2`, then unary `^ 3`) and
elaboration dies with "no elaborator found for external syntax of kind
'choice'". 37 guards in `Tests/GrammarExpr.lean` break, the among
them. Structural, not a precedence accident: identical at every
`stmtLevel`/`seqLevel` pair tried (0/−1, 0/−2, 1/−1, 2/−1, 0/−3, 0/−5, 0/−10,
13/−1). A newline atom is not available (`invalid atom`).

So the rule is `a ";" b`. All of `Tests/GrammarExpr.lean` passes again.

### Precedence: statements at the BOTTOM of the ladder

`ExternalEquivalenceOptions.precedence` is an `Int`, so levels may be
negative. `stmtLevel = 0`, `seqLevel = -1`, pinned exactly by three
constraints (full derivation above `Go.Precedence.stmtLevel`):

- `stmtLevel ≤ 0`, or an operand slot cannot take a whole expression
  (statements at 14 demand 75; the loosest expression rule supplies 64, and
  `a = q ^ r` fails).
- `stmtLevel ≥ 0`, because the `for` init slot is delimited and takes the flat
  60, refusing a node below it.
- `seqLevel < 0`, or the sequencing rule fills `"var" x "byte"`'s middle slot
  and `var v byte` mis-parses.

### Four constraints on the input text

The first three are deviations from the stdlib text; the fourth is a limit on
what can be embedded at all. All four bind the derivation.

1. **Semicolons, as SEPARATORS.** A `;` goes between consecutive statements at
   the same nesting level — never before a closing `}`, never after the final
   statement. See the input normalization below, which is the normalization
   the derivation applies.
2. **Tabs.** Lean's tokeniser refuses a tab inside a string literal it parses
   ("tabs are not allowed; please configure your editor to expand them"), and
   the stdlib file indents with tabs. Pinned in `Tests/Rejection.lean`.
3. **`ConstantTimeByteEq(v, 0)` is inlined**, since `GoExpr` has no call
   constructor. the `compareBody` made the same substitution.
4. **A loop body cannot be empty** (and until Phase 1 held exactly
   one statement). The empty body is ordinary Go that this grammar does not
   parse; a body of several statements parses since Phase 1, `;`-separated as
   in constraint 1. See the section of its own below.

### The input normalization

the input is the stdlib source under a normalization of **exactly two
steps**:

- insert `;` as a **separator** between consecutive statements at the same
  nesting level — never before a closing `}`, never after the final
  statement;
- expand tabs.

Conditions: the normalization must be **checked-in code that is applied**,
not a hand transcription, and the **sha256 check stays against the ORIGINAL
stdlib file**.

**The justification is NOT "this is Go's own lexer rule".** An earlier
version of this section said that, and it is wrong. Go's automatic semicolon
insertion puts a semicolon at every statement end, INCLUDING the last in a
block, and this grammar rejects exactly those positions. Measured:

| text | result |
|---|---|
| `a = b; c = d;` (trailing) | `some (unexpected end of input)` |
| `for i := 0; i < n; i++ { v = q; }` (before `}`) | `some (expected '}')` |
| `if a < b { return int(0); }` (before `}`) | `some (expected '}')` |

A normalizer written to "apply Go's ASI" would fail on every block in the
file. All three are pinned as refusals in `Tests/Rejection.lean` so the
mistake cannot be made silently.

**The real justification is that both forms are legal Go and mean the same
thing**, verified with a Go toolchain (go1.27.3) rather than argued:

```
$ go build ./...   # separator-form ConstantTimeCompare body
BUILD: clean
$ go vet ./...
VET: clean
$ go test ./...    # differential, 6 input pairs vs the stdlib form
ok  	gochk	0.244s
$ gofmt -d a.go    # emits a diff REMOVING those semicolons
```

`gofmt` treating them as redundant is the same fact from the other side: they
are surplus punctuation, not a change of meaning.

### `rejectStmt` is refused WHEN EXECUTED — `containsReject` closes the gap

An earlier draft of these notes said `rejectStmt` is "refused in every state".
That is too strong, and the difference matters. `evalStmt` refuses it only
when it REACHES it, so a `rejectStmt` in a position control never visits is
not refused at all: the program runs to a clean answer with a mistranslated
statement sitting in its AST.

Four positions measured, every one ACCEPTING:

| text | result |
|---|---|
| `for i := 0; i < len(e); i++ { a + b = c }`, `e` empty | `.ok`, no value |
| `return int(7); a + b = c` | `.ok`, `some (i64 7)` |
| a `ConstantTimeCompare` shape with `a + b = c` after the length guard, called with mismatched lengths | `.ok`, `some (i64 0)` |
| `for … { for j := 0; j <= n; j++ { a = b } }`, outer empty | `.ok`, no value |

The third is the dangerous one: a plausible answer, from a body the fragment
does not model, with nothing in the result to signal it. Note the same body
is faithful or not depending on its ARGUMENTS — with equal lengths control
does reach the bad statement and it is refused — which is why a run-time
check is the wrong instrument.

`Go.containsReject` / `containsRejectList` (`Go/StmtBuilders.lean`) is a
decidable predicate over the whole statement tree, recursing into `forCount`
bodies. It is asserted ALONGSIDE a parse rather than after running it.

**The derivation must assert `containsReject ast = false` beside each embedded body.**
A body whose unreachable corner is out of fragment is not a faithful
embedding even where the reachable part agrees with Go. The two bodies this
slice embeds are both clean, checked in `Tests/GrammarStmt.lean`.

The predicate matches the EXACT sentinel `varDecl "" (slice byte)`, not
slice-typed declarations generally — a broader test would also flag a genuine
`var s []byte`, which the fragment refuses on its own terms and which is not
a mistranslation. Both near misses are pinned `false` so the sentinel stays
unique.

### `lake test` now runs the test files, and CI runs `lake test`

Originally `Tests/` was in no lake target and CI ran only
`lake build`, so **nothing executed the rejection corpus**. Measured: a
deliberately broken `Tests/Rejection.lean` left `lake build` at exit 0 while
the file's own guards were never elaborated. A corpus nothing runs is no
evidence for spec criterion 2.

`lakefile.toml` now has a `Tests` `lean_lib` with `globs = ["Tests.+"]` and
`testDriver = "Tests"`, so `lake test` builds it and elaborates every file
under `Tests/`, running every `#guard` and `#guard_msgs`.
`.github/workflows/lean_action_ci.yml` passes `test: true` to
`leanprover/lean-action@v1`, a documented input that takes precedence over
its auto-config.

Verified by mutation: with one guard in `Tests/Rejection.lean` broken,
`lake test` exits 1 ("Some required targets logged failures: Tests.Rejection")
while `lake build` still exits 0 — which is both the proof the gate works and
a restatement of why it was needed. Restored after.

Adding a file to `Tests/` needs no lakefile edit; the glob picks it up.

### The AST matches the hand-built fixture exactly

`ConstantTimeCompare`'s full body, parsed from source text, equals
`Tests/SemanticsStmt.lean`'s `compareBody` constructor for constructor — two
independent routes (a hand transliteration and a parse) agreeing. The parse
also RUNS, reproducing the answers including the empty-slice
case. `ConstantTimeCopy`'s body matches `copyBody` minus its trailing
`.retVoid`, which has no source text.

### Loop bodies: `;`-separated, never empty (one statement until Phase 1)

Until Phase 1, `for … { a; b }` and `for … { }` both failed to
parse: the `for` body slot is delimited (flat 60) and so refused the
sequencing node, which constraint 3 forces below 60, and no renumbering
reconciles the two (the ten pairs measured are listed above `stmtLevel`).
Since Phase 1 the `for` rule carries `(blockBody := true)` (DSLean change 10,
"The block-body slot" below), so `for … { a; b }` parses to a two-statement
body. The empty body `{ }` and a newline-separated body still fail, with
their old messages, pinned in `Tests/Rejection.lean`.

### Other parser facts found, worth not re-deriving

- A repeated variable name on a rule's left-hand side is rejected at
  declaration, so the `for` rule cannot require its three occurrences of the
  counter to agree. `Go.Surface.mkForCount` checks them instead, mapping a
  near-miss header to `Go.Surface.rejectStmt`, which `lower` refuses (originally
  it was `Go.mkForCount`, mapping to the evaluated `rejectStmt`) —
  `i <= n` runs one more iteration than `forCount` models, so approximating
  it would silently disagree with Go.
- There is no `str` leaf in an external category, and an atom may not BEGIN
  with `"` (though it may contain one: `lengths")` is valid, `"subtle:` is
  not). So the `ifPanic` message is spelled as fixed atoms, and the fragment
  admits that one panic message and no other.
- A numeral atom (`"0"`) and a multi-token atom (`":= 0"`) are both
  `invalid atom`.
- Lean's identifier parser accepts a dot, so `s.field` parsed as a single
  `GoExpr.var "s.field"`, the weakest refusal in the corpus. Fixed in Phase 1:
  it is now the selector `sel (ident "s") "field"` (DSLean change 7).

### Known gap: `toExternal` does not handle numerals (affects the derivation)

`toExternal` now works for identifiers, through the `identCast` inverse added
in Phase 1. It still fails on any tree containing a numeral:

```
#eval toExternal go (Go.GoExpr.lit 1)
  → Performed no reduction! started with GoExpr.lit 1, ...
```

This is a **pre-existing upstream gap**, not a local regression — the hunk is
byte-identical to upstream:

```lean
if pat.stxNodeKind == (externalNumKind (mkIdent cat)) then
  if e.nat?.isSome || e.isRawNatLit then
    return (← PrettyPrinter.ppExpr e).pretty
  else
    continue
```

With `numberCast := GoExpr.lit` declared, a literal elaborates to
`GoExpr.lit 1` — an application, not a raw `Nat` — so the test is false, the
numeral route is skipped, and the expression falls through and fails. The
reverse direction never learned about `numberCast`, the same way it had never
learned about identifiers. The fix is the same shape as the `identCast`
inverse: recognise `numberCast <lit>` and emit the numeral. Left unpatched
because nothing in the grammar work needs it and it is the derivation's own deliverable.

Separately: `"(" e ")"` maps to a bare `e`, so parenthesisation leaves no
trace in the AST. Even with the numeral route fixed, a round trip cannot
reproduce parentheses from source text. The derivation's "returns the original
source string" is therefore not achievable for any body containing
parentheses — which includes `ConstantTimeByteEq`. Either loosen the criterion
to "re-parses to the same AST", or make the paren rule non-identity.

## The declaration grammar: signatures, type declarations, the package clause (Phase 1)

Lowering whole fiat functions needs each function's head and
the package's types as parsed trees, not only the bodies. `Go/Grammar.lean`
gains three categories for that, `Go/Surface.lean` the trees they parse into
(`SParam`, `SSig`, `STypeDecl`, and `SType.strct` for a struct type), and the
normalizer emits their input text for `nistec/fiat`.

### Three categories, not rules of `go`

`go_sig` parses a head (`func (e *P256Element) Add(t1, t2 *P256Element)
*P256Element`) into an `SSig`; `go_typedecl` parses `type` declarations,
one or a `;`-separated list, into `STypeDecl`s; `go_package` parses
`package fiat` into `"fiat"`. A head, a type declaration and a package clause
never occur inside a body, and the juxtaposition `x T` that every parameter
and field needs is exactly the rule that made the statement grammar ambiguous
when it was tried for sequencing (see "Sequencing must use an explicit `;`"
above). In categories of their own these rules meet only declaration text,
and the `go` table is unchanged.

**No DSLean change was needed, so the count stays at ten.** DSLean already
supports several `external` categories, and it declares each category's
parsers as `scoped` in the category's namespace, so the new atoms (`func`,
`type`, `struct`, `package`) are keywords only while these categories parse.
Each category declares `identCast` (so a dotted name such as `pkg.T` is
re-parsed through the category's own `.` rule, change 7), Go numerals
(change 6, for array lengths) and the lexical pre-scan (change 8). The type
rules of `go` are repeated in each category with the same targets
(`arrayOf`, `sliceOf`, `star`, `SExpr.sel`), so a type has the tree it has
in a `var` declaration. The `struct` rule uses change 10, `blockBody`; see
below.

### Rungs, and one measured failure

The rungs are independent of the `go` ladder (`Go/Grammar.lean`, "The
declaration categories' rungs"). In `go_sig` the parameter comma is at 0
(its node, 60, fits the delimited `(`…`)` slot) and right-associative, and
`x T` is at 1, so its node satisfies the comma's left operand (61). The
`type` rules and the `func` rules' result slot are at 2, above every
juxtaposition and separator.

In `go_typedecl` the `;` and the field juxtaposition were first put at 0 and
1 as in `go_sig`. Single declarations parsed, but a list failed:
`type p256Uint1 uint64; type p256Int1 int64; …; type p256UntypedFieldElement
= [4]uint64` gave "unexpected end of input; expected '='". The name slot of
`"type" n "=" t` sits between two atoms, so it takes the flat 60 and read the
juxtaposition `p256Uint1 uint64` (61) and the whole `;` chain (60) as the
alias's name, failing further along than the definition rule succeeded. The
fix moves both below the delimited floor, `;` to -2 and the field
juxtaposition to -1, so no delimited slot takes either; the struct's braces,
the one slot that must take a field list, carry `blockBody`, whose first
alternative parses the slot at precedence 0 when `}` follows.

The check change 10 asks of a new `blockBody` rule: the rules of
`go_typedecl` below 60 are the `;` (58) and the field juxtaposition (59),
and no other trailing rule there starts with `;`. The `struct` rule is new,
so no earlier tree can change; through the fallback, a field list ending in
a separator (`struct { x T; }`) is refused with `some (expected '}')`, as a
loop body ending in one is, which `Tests/GrammarDecl.lean` pins.

### Grouping parameters

go/parser groups names that share a type, and a parse that reordered or
regrouped them would mistype parameters silently. The comma associates to
the right, so `a, b *T, cond int` is `a , ((b *T) , (cond int))`, and `paramJoin`
(`Go/StmtBuilders.lean`) builds the groups from the right: an `x T` opens a
group, and a bare name joins the group that starts its right-hand side. A
list ending in a bare name (unnamed parameters, `(int)` or `(a, b)`) has no
instance and fails to elaborate; a parenthesized result list, named results,
a struct field list with several names, an embedded field and a tag have no
rule and fail to parse. None occurs in the in-scope functions or the pinned struct types, and
`go-oracle asts` refuses each as well. `Tests/GrammarDecl.lean` pins the
trees for the grouping shapes (one group of two, groups after a run of bare
names, several runs) and the refusals.

### What the normalizer emits

For the packages in `DECL_PACKAGES` (`nistec/fiat` alone), the generated
module carries, beside each function, `<prefix>SigSrc` and `<prefix>Sig`
(80 functions), and at its end `nistecFiatPackageSrc`, `nistecFiatPackage`
(checked by a `#guard` against the clause's second token), and
`nistecFiatTypesSrc` and `nistecFiatTypes`, the 24 top-level `type`
declarations of the eight pinned files in manifest and source order. Every
other generated module is byte-identical to before.

The text is the source after one mechanical step, `decl_text`: comments
removed, and each gap between two tokens made empty if it was empty, `; `
if it holds a line break where Go's semicolon rule puts a `;`, and one space
otherwise. So `type P256Element struct {` / `// comment` / `x …` / `}`
becomes `type P256Element struct { x p256MontgomeryDomainFieldElement }`.
No token changes. A grouped `type ( … )` declaration is refused rather
than split, and the files of a package must agree on the package clause.

### What the oracle checks

`lake exe print-asts` prints, after the 324 body lines, one `<GoName>#sig`
line per signature, and a `nistec/fiat#types` and a `nistec/fiat#package`
line (`Go.Generated.sigTable`, `typesTable`, `packageTable` in the generated
`AstTable.lean`). `go-oracle asts` prints the same lines from go/parser's
reading of the normalized text, and checks each text against go/parser's
reading of the pinned file it came from: a head against the function of
the same name and receiver, the type declarations against every top-level
type declaration of the package's files in order, the clause against each
file's package name. A difference there is refused, naming the function or
package, so the normalizer's step is checked against Go's reading of the
source, as the originals comparison checks the body normalization.

`tools/oracle-check.sh mutation-asts` gains two mutations. `swap-params`
makes print-asts swap the first two parameter names of a signature (the
first with two: `P224Element.Add`'s `t1` and `t2`), as a grammar that
regrouped or reordered parameters would print them, and the diff must name
that `#sig` line. `swap-sig-params` swaps two parameter names in one
normalized head that go-oracle reads; both sides of the diff would agree on
that text, so the check against the pinned file must refuse it, naming the
function.

## The derived definitions

Each of the six functions in `constant_time.go` is now derived from the Go
source text and bridged to the hand-written transliteration. The route is:

    reference/go1.24.7/constant_time.go   (pinned, sha256-gated)
      → tools/normalize-go.py             (checked-in, APPLIED, CI-checked)
      → GoFips140Lean/Fips140/SubtleSrc.lean   (GENERATED — never hand-edited)
      → the `go` category                 (parse)
      → Go.runFn                          (run)
      → <name>_derived_eq                 (bridge to Go.Fips140.Subtle.Legacy)

### Six functions, not seven

The design notes say "the seven functions". `constant_time.go`
contains **six**. The seventh name in the design notes' prose is `XORBytes`, which
lives in `xor.go`, not this file, and which is declared rather than modelled
(see Status at the top of this document and the section on the remaining specs). So the count
in the design notes is an error in them. Nothing is missing from `SubtleDerived.lean`.

### The normalization is three steps, not two

The two-step normalization named two mechanical steps: tab expansion and `;` as a
separator. A **third** was needed and is in `tools/normalize-go.py` as step
(b): **dedent**, removing the common leading indentation.

It is forced by the parser, not a convenience. **Any leading whitespace at
input position 0 is a syntax error, in BOTH the statement and the expression
category.** Measured, everything else held fixed:

| input | result |
|---|---|
| `"a := b;\n    c = d"` | parses |
| `"    a := b;\n    c = d"` | `Syntax error in input: some (expected token)` |
| `" a := b"` | same error |
| `"\na := b"` | same error |
| `" a + b"` (expression category) | same error |
| `"a := b "` (TRAILING whitespace) | **parses** |

So interior and trailing whitespace are fine and leading whitespace is not.
Every body in the pinned file except the three one-liners is indented by a tab,
so without this step five of six functions fail to parse. The step is
whitespace-only and the grammar is otherwise whitespace-insensitive
(`Tests/GrammarStmt.lean` pins that), so it cannot change a tree — but it is an
addition to those two steps and is recorded as one rather than folded into "tab
expansion".

### The separator rule, restated

`;` goes BETWEEN consecutive statements at the same nesting level — never
before a closing `}`, never after a block's final statement. `insert_separators`
in the normalizer implements exactly that: Go's automatic-semicolon rule applied
to goscan's token stream, with each `;` that would precede a `}` or end the body
dropped, so one rule serves every nesting level. It is **not
Go's ASI alone**, which terminates every statement including the last in a block;
this grammar rejects precisely that, and the statement grammar measured all three positions.

The sha256 gate is on the ORIGINAL pinned file and is never recomputed over a
normalized form, so normalizing cannot launder a source change past it. Both
halves were verified by tampering: a hand edit to the generated file makes
`--check` print a diff and exit 1, and an appended comment in the pinned source
makes it report the sha mismatch and refuse to re-baseline.

### `GoSrc` is the audit anchor, so it really is the bytes

`GoSrc` is **every byte between a function's outermost braces** — the newline
after `{`, the tab indentation, and the indentation before `}` all included.
It is the only artefact in the development that advertises byte-exactness
against the global constraint "Go source text embedded in Lean must be
byte-identical to the stdlib file", so it has to be what a reader would take
it for.

**This was later corrected.** `extract_body` used to end with

```python
if body.startswith("\n"): body = body[1:]
if body.endswith("\n"):   body = body[:-1]
if "\n" not in body:      body = body.strip()
```

which made the advertised byte-exactness **false for all six functions**, not
the three first reported:

| function | true bytes | was stored |
|---|---|---|
| `byteEq` | `'\n\treturn int((uint32(x^y) - 1) >> 31)\n'` | `'return int((uint32(x^y) - 1) >> 31)'` |
| `eq` | `'\n\treturn int((uint64(uint32(x^y)) - 1) >> 63)\n'` | `'return int((uint64(uint32(x^y)) - 1) >> 63)'` |
| `select` | `' return ^(v-1)&x | (v-1)&y '` | `'return ^(v-1)&x | (v-1)&y'` |
| `compare`, `copy`, `lessOrEq` | leading `\n`, trailing `\n` | both dropped |

Worse, it removed **the very tab that the dedent step exists to remove**, which
made `Tests/Derived.lean`'s `byteEqGoSrc = byteEqSrc` and `eqGoSrc = eqSrc`
**tautologies that asserted nothing** — they compared a string with itself. The
accompanying comment called `byteEq` and `eq` "one-line bodies", which is
false: both are `func … {` / tab / `return …` / `}` across three lines.
`ConstantTimeSelect` is the only genuine one-liner in the file.

The padding is now removed by `trim_padding`, a **named step inside
`mechanical`** where it is visible, and `extract_body` strips nothing.
`GoSrc ≠ Src` holds for all six, which the generated file now `#guard`s per
function and `Tests/Derived.lean` restates with the per-body reason. Verified
surgical: of the 24 generated definitions, exactly the six `GoSrc` strings
changed and all 18 `Src`/`Fragment`/`Ast` definitions are byte-identical to
before. Not a soundness defect — `Src`, `Fragment`, `Ast` and the sha256 gate
were all correct throughout — but the one artefact claiming byte-exactness was
not delivering it.

Mutation E (reintroduce the strip, rebuild) now fails three generated guards
and takes `lake test` to exit 1, so the claim is machine-enforced rather than
documented.

### What the normalizer REFUSES

`insert_separators` works on goscan's token stream (it was line-based before
Phase 1), and it never sees comments: `mechanical` removes them first, using `tools/goscan.py` (a line comment is
removed up to its newline; a block comment becomes a newline if it holds one
and a space otherwise, as Go's own scanner treats it for semicolon insertion).
A comment therefore cannot receive a `;` and never counts
as a statement. A RAW (backquoted) string is still refused, so `check_fragment_safe` **refuses** any body containing
one, naming the byte offset. Measured on the line-based pass before the
tokenizer and the guard existed:

```
mechanical("\ts := `line1\n    line2`\n\tc = d")
  -> 's := `line1;\nline2`;\nc = d'     -- `;` INJECTED INTO a raw string
```

This is the case that does not fail at the grammar: it changes a string's VALUE
and the result still parses, a silent miscompile, the one outcome this
project's spec forbids. Interpreted strings are not refused: they cannot span
a line, so the separator pass cannot mislead them, and the grammar refuses any
it cannot parse. Refusing them outright would refuse `ConstantTimeCopy`'s
`panic("subtle: slices have different lengths")` and fail the first exit
criterion. `constant_time.go` has no raw string. The fix, when a body needs
one, is to teach the separator pass about raw strings, not to relax the guard.

### Three strings per function, and the only function that deviates

`SubtleSrc.lean` carries `GoSrc` (byte-exact), `Src` (mechanically normalized)
and `Fragment` (after the per-function rewrites), and `#guard`s which functions
have `Fragment = Src`. **All six do now.** Until `ConstantTimeCompare` was
translated from source (section "Linked functions" below), it alone needed the
two rewrites described next; both are gone, with `tail_eq`, which discharged
the first, and the bridge was reproved over the derived function
(`runCompare_eq`, `compare_derived_eq`). As it was:

* **`inline-call`** — `ConstantTimeByteEq(v, 0)` becomes its own body, because
  `GoExpr` has no call constructor. the `compareBody` fixture made the
  identical substitution. **Discharged in Lean, not asserted:** `tail_eq`
  proves the inlined tail computes `Legacy.constantTimeByteEq acc 0`, so if the
  substituted body were wrong the compare bridge would not close. Checked by
  mutation — changing the inlined shift from 31 to 30 breaks `tail_eq` and
  `compare_derived_eq_of_size`.
* **`typed-zero`** — `return 0` becomes `return int(0)`, because an untyped
  constant has no type under the leaf-determined typing rule and `evalStmts`
  refuses `.ret (.lit 0)`. The statement grammar tests pin both the parse and the refusal.

### `toExternal` cannot round-trip, so a replacement check stands in

The original design asked for `toExternal go <ast> = <src>`. It is not
achievable. **Three independent causes**, the first two already diagnosed in
"DSLean changes the grammar needed" above and the third found later:

1. **The numeral gap.** With `numberCast := GoExpr.lit` declared, a literal
   elaborates to `GoExpr.lit 1` — an application, not a raw `Nat` — so
   `toExternal`'s numeral test (`e.nat?.isSome || e.isRawNatLit`) is false, the
   numeral route is skipped, and the term falls through and fails. Re-measured
   in this change: `toExternal go (GoExpr.bin .add (.var "a") (.var "b"))` gives
   `"a + b"`, while the same tree with `.lit 1` in place of `.var "b"` gives
   `Performed no reduction!`. **Every real body contains a numeral**, so this
   alone is fatal. A pre-existing upstream gap, byte-identical to upstream, not
   a local regression; the fix would be the same shape as the `identCast`
   inverse.
2. **The identity paren rule.** `"(" e ")" <==> e` leaves parenthesisation with
   no trace in the AST, so exact source text cannot be reproduced even with the
   numeral route fixed.
3. **Statement lists fail regardless of numerals.** New here:
   `toExternal go ([GoStmt.assign "a" (.var "b")] : List GoStmt)` also gives
   `Performed no reduction!`, with no numeral anywhere in the tree. The
   statement rules target the partial BUILDERS (`Go.mkAssign` and friends,
   `Go/StmtBuilders.lean`) rather than `GoStmt` constructors, and the reverse
   direction cannot invert a function application. So the print direction is
   unavailable for the statement fragment as a whole, not merely for trees
   containing literals.

Causes 1 and 3 are reportable upstream, **alongside the two grammar-work patches that
look like upstream bugs** (the commented-out `prec + options.precedence` line,
and the delimited-slot floor). Cause 2 is a design choice in this grammar, not
a bug.

**The replacement, which is what is implemented:**

(a) An explicit EXACT-AST assertion per function — six `#guard`s in
`Tests/Derived.lean` against spelled-out constructor trees, plus
`compareFn_eq` (by `kernel_rfl`; it replaced `compareAst_eq` when
`ConstantTimeCompare` was translated whole) and `copyAst_eq` as theorems in
`SubtleDerived.lean` because the bridge proofs need them as rewrites. Two further guards check the generated
text parses to the SAME trees as the hand-typed text and the
hand-built fixtures, so the normalizer did not quietly move what the earlier
changes pinned.

(b) `containsRejectList <ast> = false` for all six. **Load-bearing, not
belt-and-braces:** the rejection corpus established that `containsReject` is opt-in and that
out-of-fragment Go in an unreachable position — dead code after a `return`, a
zero-iteration loop body — is otherwise ACCEPTED and runs to a clean, plausible
answer. Without these six assertions the fix buys nothing.
`Tests/Derived.lean` also checks the predicate is not vacuous, by finding a
refusal planted in a zero-iteration loop body.

(c) The differential KAT carries the Go-versus-model evidence.

**What is lost, stated plainly rather than papered over.** The print-direction
check would have caught **a rule that parses correctly and is non-injective** —
two different Go texts mapping to one AST. Nothing in (a), (b) or (c) catches
that. An exact-AST assertion fixes the tree the parser produces and says
nothing about whether some other source text produces the same tree; the KAT
compares the model against Go on the ONE text that was embedded. **The
evidence here is not equivalent to what Step 4 asked for, it is weaker in that
specific way.** The identity paren rule (cause 2) is itself an instance:
`(a)` and `a` are two texts with one tree, and nothing in this change would
notice.

### How the bridge statements are shaped, given that `Store` has no `DecidableEq`

`Go.Store` holds `arrays : Nat → Array UInt8` (the design decision that makes
aliasing observable), so it has neither `DecidableEq` nor `Repr`, and the
original suggestion of `decide` cannot even be stated against one. The statement
semantics hit this and restated their guards through projections; the same move is used
here, decided before the statements were written rather than after they failed.

* The five value-returning functions go through `valOf`, which projects the
  returned `Option GoValue` and discards the store.
* `ConstantTimeCopy` returns nothing — its whole effect is the write through
  `x` — so `copy_derived_eq` goes through `arrOf`, which projects ONE backing
  array by index. An `Array UInt8` does have `DecidableEq`.

`decide` is used nowhere in the file. The four scalar bridges close by `rfl`,
because `runFn` on a fully-applied parse is a closed computation. The two loop
bridges take an induction.

The problem reappears INSIDE one proof and is handled there rather than in a
statement: `cpyStep_eq`'s updated store is a lambda, so the final step is
`funext` on `Store.arrays` under `Store.mk.injEq`.

### The `2^63` hypothesis on the two loop bridges is real

`compare_derived_eq` and `copy_derived_eq` both carry `x.size < 2^63`. **Not
slack a better proof would remove.** Go's loop counter here is an `int`, i.e.
`int64` on a 64-bit target, so `forCount` binds it as `GoValue.i64`. At
`k = 2^63` the counter's `Int64.ofNat k` is negative, and `countOf` returns
`none` on a negative signed count by a deliberate decision — so `x[i]`
is refused and the model answers `.error .typeError` rather than indexing.

So the model and the transliteration **genuinely disagree** for an array of
2^63 or more bytes, and the hypothesis is where that is written down. It is
unreachable in fact (2^63 bytes is 8 exabytes, and `Array.size` is bounded by
`USize`), but dropping it would make the theorem false, not tidier. The same
bound appears on `guard_ne`, for the companion reason that two distinct `Nat`s
can collide under `Int64.ofNat` past 2^63.

### Why the transliterations moved to `Legacy` rather than being deleted

The loop-to-fold step makes the derived definitions authoritative. Deleting the
transliterations at that point — or letting a derived definition take one of
their names — would turn every bridge theorem into `rfl` and destroy the
evidence it carries, **by a rename rather than by a decision**. So the six
hand-written definitions are in `Go.Fips140.Subtle.Legacy` and every bridge
names `Legacy.*` explicitly. An `export` keeps the unqualified names working,
so the specs in `Subtle.lean`, the AUTO-GENERATED `SubtleKAT.lean` and the
axiom gate's theorem list are untouched by the move. (Regenerating the KAT
needs a go1.24.7 toolchain, which this machine does not have — it runs
go1.27.3 — so not editing it was a constraint and not a preference.)

### Mutation testing: four mutations, all caught

Each was applied, built, and reverted.

| mutation | caught by |
|---|---|
| A. `Legacy.constantTimeSelect` re-associated as C would (`&` looser than `|`) | `constantTimeSelect_one`/`_zero` in `Subtle.lean` |
| B. `Legacy.constantTimeCopy`'s two masks swapped | `copy_derived_eq` **and** `copy_kat` |
| C. the `inline-call` rewrite emitting `>> 30` instead of `>> 31` (the rewrite and `tail_eq` are gone since `ConstantTimeCompare` is translated from source; a wrong translation of `ConstantTimeByteEq` would now break `byteEq_derived_eq` and, through `hcall`, `runCompare_eq`; not re-measured) | `tail_eq` and `compare_derived_eq_of_size`, at the time |
| D. `&` given `cmpLevel` in `Go/Grammar.lean`, i.e. C's precedence | **`select_derived_eq`**, plus the compare and copy bridges |

D is the one worth naming: **operator precedence now has a guard at the strongest
point in the development.** `Tests/GrammarExpr.lean` checks that
`^(v-1)&x | (v-1)&y` PARSES to the intended tree; `select_derived_eq` checks
that the parsed tree COMPUTES what the hand-checked transliteration computes, for
all `v x y`. A precedence error that happened to produce a well-formed tree
would survive the first and not the second.

### What each function cost

| function | bridge | proof |
|---|---|---|
| `ConstantTimeByteEq` | `byteEq_derived_eq` | `rfl` |
| `ConstantTimeEq` | `eq_derived_eq` | `rfl` |
| `ConstantTimeSelect` | `select_derived_eq` | `rfl` |
| `ConstantTimeLessOrEq` | `lessOrEq_derived_eq` | `rfl` |
| `ConstantTimeCompare` | `compare_derived_eq` | induction over `iterate`, then `foldFrom → zipWith/foldl` |
| `ConstantTimeCopy` | `copy_derived_eq` | induction over the loop's fold (originally over `iterate`; now the fold `forCount_eq_foldl` returns, see the last section) generalised over the ARRAY, then `partialCopy → Array.ofFn` pointwise |

The four scalar ones were free: `runFn` on a closed parse computes, and `rfl`
sees it. The two loop ones were this change's actual work.

**`ConstantTimeCopy` was the one that fought back**, in three places:

1. **The array changes every iteration**, so `iterate_cpy` (now `foldl_cpy`) has to generalise
   over `a` as well as the index — unlike `iterate_acc`, where only the
   accumulator moves. The slice LENGTH stays fixed, because `assignIdx` writes
   contents and not headers, which is the same asymmetry `loopBoundSafe` relies
   on to accept a `len` bound next to an `assignIdx` body.
2. **`Array.ofFn` makes `rw` fail with "motive is not type correct"** every
   time, because `getElem`'s in-bounds proof mentions the term being rewritten.
   The fix was to state both element lemmas (`partialCopy_get?`,
   `legacyCopy_get?`) through `getElem?`, which carries no proof obligation,
   and close the array equality with `Array.ext_getElem?`. Three attempts via
   `getElem`, `Array.ext` and `Array.ext'` all failed on this before the
   `getElem?` route worked.
3. **The store is a function**, so `cpyStep_eq` ends in `funext`.

The mask polarity was checked and not reasoned about: `mask_polarity` pins
`(xm 1, ym 1, xm 0, ym 0) = (0, 255, 255, 0)`, which is what makes `v = 1`
copy `y` into `x` — opposite to what the names suggest, and the thing three of
the own expectations had backwards.

**The aliasing case is deliberately NOT bridged.** `twoStore` puts `x` in
array 0 and `y` in array 1, so they do not alias. The hand-written
`constantTimeCopy` is only a faithful model in that case (its own FAITHFULNESS
CAVEAT), so a bridge over aliased slices would be comparing the derived
definition against something already known to be wrong. That case is treated
in `Fips140/SubtleDerived.lean`'s section "ALIASING, over the
STORE MODEL" (headline: `copy_alias_self`, and the measured disagreement
`copy_alias_backward_cascades`).

`copy_panics_of_ne` has no counterpart on the hand-written side at all: that
definition takes the length equality as a dependent argument, so it has no
behaviour on a mismatch to compare against. The derived definition does — it
panics, with the Go source's own message — and that asymmetry is the point:
the model says what `ConstantTimeCopy` DOES on a length mismatch rather than
assuming the case away.

## Loop-to-fold, and what "authoritative" could actually mean

### `forCount_eq_foldl` is in `Go/Loop.lean`, not `Go/Semantics.lean`

The original design was to modify `Go/Semantics.lean`, but a **design decision
froze that file**, so the theorem lives in a new `GoFips140Lean/Go/Loop.lean`
and `Semantics.lean` is byte-for-byte untouched (`git diff --stat` on it is
empty).

Nothing was lost by not touching it, and that is the vindication of the statement
semantics design rather than a workaround. `Go.iterate` is already defined OUTSIDE the
mutual block with `step` as a parameter — chosen then "to make exactly this
induction possible" — so the proof needed no new definition in `Semantics.lean`
and no change to `forCount`. `forCount_iterate` closes the identification of
the loop's closure with `loopStep` by `rfl`.

### The statement, and the hypothesis it does NOT carry

```lean
theorem forCount_eq_foldl (st : State) (i : String) (bound : GoExpr)
    (body : List GoStmt) (bv : GoValue) (n : Nat)
    (hsafe : loopBoundSafe i bound body = true)
    (hbv : evalExpr st bound = some bv) (hn : loopBound bv = some n) :
    evalStmt st (.forCount i bound body)
      = (List.range n).foldl (stepFold (loopStep i body))
          (.ok (st, .fallthrough))
```

Three hypotheses, and all three are `forCount`'s **own** rule rather than
proof convenience: without `loopBoundSafe` the loop is refused outright, and
without the bound evaluating to an `int` iteration count it is
`.error .typeError`. In either case there is no loop left to equate to a fold.

**It carries NO `< 2 ^ 63` bound, unlike the two loop bridges, and that
is a real difference and not an oversight.** Those bridges relate the counter
back to a `Nat` index — `countOf` refuses a negative signed count,
`Int64.ofNat (2 ^ 63)` is negative, so `x[i]` is refused past that point and
the model and the transliteration genuinely disagree there. This theorem never
reads the counter. `Int64.ofNat k` appears inside `loopStep` on **both sides**
of the equation, identically, so whatever a body does with a wrapped counter it
does the same way in the loop and in the fold. Adding the bound would state a
restriction the proof does not need.

`iterate_eq_foldl`, the induction underneath, is **axiom-free** — nothing
assumed about `step` at all. The `forCount` forms pick up `Classical.choice`
on the way out, from the `ite`/`dite` lemmas.

### The fold SHORT-CIRCUITS, because a Go body can `return` or panic

`stepFold` is the combining function, and it stops on both of `iterate`'s own
stops: once the accumulator is `.error p` or `.ok (st, .returned v)`, every
later index is a no-op. Both are proved absorbing (`foldl_stepFold_error`,
`foldl_stepFold_returned`), so the short-circuit **matches** `iterate`'s early
exit rather than merely resembling it.

Folding a plain `State → State` transformer instead would have been a strictly
weaker claim that silently excluded every body with a `return` in it.
`forCount_pure_eq_foldl` is that plain-`List.foldl` reading — no `Except`, no
`Flow` — stated for return-free, panic-free bodies, **relative to a state
invariant**. See the entry on the companion theorem's hypothesis below: the first version of it quantified
purity over all states and was unsatisfiable for every real body, this sentence
included a false claim about the embedded loops, and both are now corrected.

### Three near-misses that do NOT close, so the statement is load-bearing

Checked by construction, not asserted (the probes are in `Tests/Loop.lean`; the
rest were recorded at the time and are not kept here):

| wrong version | what goes wrong |
|---|---|
| `List.range (n+1)` instead of `List.range n` | visits one index too many; a body returning at index 4 of a 4-iteration loop returns 99 where the real loop falls through |
| a `stepFold` that ignores `.returned` | runs past the `return`, ends in `fallthrough`, and **loses the returned value** |
| a step without `scopeOut` | leaks `i` and the body's own `define`s out of the loop: three copies of `i` left behind after three iterations |

### "Make the derived definitions authoritative" is not a rename

The original design said to "make the bodies in `Subtle.lean` the derived ones".
**Taken literally that is impossible, for two independent reasons, and the
`Legacy` arrangement was left exactly as the derivation built it.**

1. **The earlier decision.** The derivation put the transliterations in
   `Go.Fips140.Subtle.Legacy` with an `export` precisely so that a derived
   definition could not take a transliteration's name — every
   `<name>_derived_eq` bridge would collapse to `rfl` and the evidence it
   carries would be destroyed by a rename rather than by a decision.

2. **A hard type obstruction on top of it.** The derived definitions do not
   have the transliterations' types and cannot be given them:

   | transliteration | derived |
   |---|---|
   | `constantTimeByteEq : uint8 → uint8 → int` | `byteEqDerived : UInt8 → UInt8 → Option GoValue` |
   | `constantTimeCopy : int → slice byte → (y : slice byte) → x.size = y.size → slice byte` | `copyDerived : Int64 → Array UInt8 → Array UInt8 → Option (Array UInt8)` |

   The `Option` is not removable: `runFn` can refuse (`.typeError`) or panic
   (`.msg`), and the whole point of the staged design is that those outcomes
   are reported rather than fabricated away. So substituting would change every
   spec statement's text — and Step 3's own wording forbids that ("keeping
   every existing spec statement textually unchanged").

**So what re-pointing actually remained, and was done:** what makes a
definition authoritative is not whose name it wears but what the project's
**evidence** is attached to. After the derivation the differential KAT — the only
evidence tying anything here to the real Go implementation — still ran against
`Legacy.*` alone. The loop-to-fold step attaches it to the derived definitions as well, so
every KAT vector now constrains **both** routes. Nothing renamed, nothing
deleted, no spec statement changed by a character.

### The derived-side KAT: four direct, two chained, and why

| function | how the derived side is checked | cost |
|---|---|---|
| `ConstantTimeByteEq`, `ConstantTimeEq`, `ConstantTimeSelect`, `ConstantTimeLessOrEq` | `decide` runs the **evaluator over the parsed Go AST** on every vector; the transliteration is not on the path at all | ~3s for all four |
| `ConstantTimeCompare`, `ConstantTimeCopy` | chained: `derived = Legacy` (the bridge, by induction) with `Legacy = Go's answer` (the KAT) | the bridge route is instant |

The chain is weaker than direct computation and it is reported as such. The
reason is measured, not guessed: `decide` on `compareDerived` over the 120
compare vectors runs the loop evaluator symbolically and **did not finish in
nine minutes at `maxHeartbeats 0`**, where the whole library builds in under a
minute. Both bridges' side conditions are discharged **on the vectors** by
`decide` (`cmpVec_bounded`, `cpyVec_ok`) rather than assumed, and
`cpyVec_ok` is also what discharges `copyKat`'s own `dite`.

`select_derived_kat` is worth singling out: those vectors came from the stdlib
function, so **operator precedence is now checked against real Go answers** and not
only against the hand-written tree in `select_derived_eq`. A grammar that
associated `^(v-1)&x | (v-1)&y` as C or Lean would fail in both places.

### The KAT was regenerated against go1.24.7, and the vectors did not move

The device has **go1.27.3**, whose `constant_time.go` is a different file
(sha256 `00dedee2…` vs the pinned `2ff54c8b…`), so running `tools/gen-kat.sh`
there would have silently re-baselined the vectors against the wrong source.
It was regenerated in a go1.24.7 sandbox instead, against the real stdlib
package, with `KAT_SRC_SHA` taken from that toolchain's own file — which came
out as `2ff54c8bc9a2c9279df784a255a64d32d298c16d714deedd0457726487fa7aed`, the
pinned value.

Result: **byte-identical**, sha256
`f004d7658bfa27ac3bf8ed246968be14c0f054de8b9165e316cd7af14f7bfd04` before and
after. The generator's `math/rand` seed is fixed at 20261028 and the
implementation did not change between the pinned file and itself, so this is
the expected outcome and it is now a measured one rather than an assumption.
`TestByteEqExhaustive` also passed, which is Go/Lean agreement on all 65536
`ConstantTimeByteEq` pairs.

### The KAT is still LIVE against the derived definitions

Step 5's mutation test, re-run after the definitions changed shape:

* **Mutation A** — `ConstantTimeCompare(#[], #[])` expected value `1 → 0` in
  `SubtleKAT.lean`. `lake build` **fails**: "Tactic `decide` proved that the
  proposition … is false". Restored; sha256 back to
  `f004d765…`.
* **Mutation B** — `ConstantTimeSelect(0, MinInt64, -1)` expected `-1 → 0`.
  `lake build` **fails** at `select_kat`.
* **Mutation C** — the same corrupted select vector, isolated so the derived
  side is actually reached (in-tree, `SubtleKAT.lean` fails first and masks
  it). `select_derived_kat`'s predicate evaluates to `false` on the mutated
  list and `true` on the real one. **The derived-side KAT is live, not
  accidentally vacuous.**

### The companion theorem's hypothesis was unsatisfiable

**`forCount_eq_foldl` survived scrutiny; its companion did not.** The centrepiece was
verified independently — hypotheses are exactly `forCount`'s own
three, `iterate_eq_foldl` and `iterate_eq_foldl_range` depend on no axioms, the
`rfl` identification in `forCount_iterate` closes the drift hole, and both
short-circuits are proved absorbing rather than assumed. Success criterion 3 was
never at risk. The defect was confined to the plain-`foldl` companion, and it is
worth recording in full because **the wrong version looks exactly like the right
one**.

#### What was wrong

`forCount_pure_eq_foldl` asked for

```lean
hpure : ∀ k s, loopStep i body k s = .ok (f k s, .fallthrough)
```

quantified over **all** states. Three places — the theorem's own section header,
this file, and a measurement note that is not kept here — claimed it was "stated for the return-free,
panic-free bodies where it actually holds, which is what both embedded loop
bodies are".

**That is false for both bodies, and for every other real one.** Step either in
a state with no `x`/`y` bindings and the index lookup fails:

```lean
loopStep "i" accBody 0 ⟨[], _⟩ = .error .typeError   -- by rfl
loopStep "i" cpyBody 0 ⟨[], _⟩ = .error .typeError   -- by rfl
```

so no total `f : Nat → State → State` exists. Only a body total in every state
— the empty body — could have discharged it. A theorem with an unsatisfiable
hypothesis constrains nothing, and one advertised as the literal reading of a
success criterion had better constrain something.

Worse, `Tests/Loop.lean`'s `compare_pure_fold` was an instance of that
hypothesis, **placed as the check that excluded vacuity**, under a header that
set out to exclude exactly this failure mode. The suggestion that
"each caller supplies its own `accStep_eq`-style lemma" could not have worked
either: `accStep_eq` is stated at `accEnv x y acc`, never for all states, which
is precisely the information the `∀ s` form was pretending not to need.

#### The fix: purity RELATIVE to an invariant

`forCount_pure_eq_foldl` now takes

```lean
(P : State → Prop) (hP : P st)
(hpure : ∀ j s, j < n → P s →
  loopStep i body j s = .ok (f j s, .fallthrough) ∧ P (f j s))
```

— purity where the loop actually runs, which needs the two things the `∀ s`
version threw away: a **state predicate the step preserves**, and an **index
bound**, because `x[i]` is in range only for `i < x.size`.

`Fips140/SubtleDerived.lean` now carries a **real instance** for
`ConstantTimeCompare`:

| name | role |
|---|---|
| `accT` | the loop body as a total `Nat → State → State` |
| `AccShape x y s` | `∃ acc, s = ⟨accEnv x y acc, twoStore x y⟩` — the invariant `accStep_eq` preserves |
| `accT_accEnv` | on an `accEnv`-shaped state, `accT` is `accStep`'s effect |
| `accT_pure` | **the discharge** — `accStep_eq` gives purity and invariant preservation at once |
| `compare_pure_fold` | the instance: `forCount` = `List.foldl` over `List.range x.size`, **nothing left assumed** beyond the two side conditions the existing loop bridges already carry |

Non-vacuity is checked three ways over the same 3-byte case: the loop, the
wrapped fold and the **plain** fold all reach `v = 7`. If they disagreed, one of
them would be about a different loop.

#### The two impossibilities are now CHECKED, not commented

`no_total_f_accBody` and `no_total_f_cpyBody` prove the `∀ s` form
unsatisfiable for both embedded bodies. They are theorems rather than prose
precisely because the original error was a confident comment, so a regression to
the `∀ s` form now fails a proof rather than reading plausibly.

#### Why these live in the LIBRARY and not in `Tests/`

They were drafted in `Tests/Loop.lean` and moved to
`Fips140/SubtleDerived.lean`, because **`tools/check-axioms.sh` builds
`.build/AxiomCheck.lean` with `import GoFips140Lean` alone**. A theorem under
`Tests/` is invisible to the gate, so its axiom footprint is checked by nobody —
and the whole point of this round was that an unchecked claim had gone wrong.
Putting them where the gate can see them was the consistent move. `Tests/Loop.lean`
now exercises the library's versions rather than re-proving them, so there is no
second copy to drift.

(The hole was later closed itself: the gate now also checks `Tests/` theorems and
fails on any unlisted one — see "The axiom gate and CI". The placement stands, but
for a different reason: these are results, not test scaffolding.)

#### `hn` already IMPLIES the `< 2 ^ 63` bound

It was also proved that something stronger holds than the original argument for the
absent arithmetic hypothesis. `loopBound_lt` is now in the development:

```lean
theorem loopBound_lt : ∀ (bv : GoValue) (n : Nat), loopBound bv = some n → n < 2 ^ 63
```

`loopBound` goes through `Int64.toInt`, whose range is `[-2^63, 2^63)`, with the
negative case clamped to `0`. So `forCount_eq_foldl`'s `hn` carries the bound
already: a `< 2 ^ 63` hypothesis there would be **redundant**, not merely
unused, which is a better reason to leave it out than "the proof does not read
the counter".

This does **not** make the bridges' bounds redundant, and the reason is
which side of the conversion each bound is on. `loopBound_lt` bounds the
**output** of `loopBound`, a count already read back out of an `Int64`. The derivation's
bounds (`x.size < 2^63`, and the `k < 2^63` they induct to) constrain the
**input** of `Int64.ofNat`: they say the `Nat` index can be turned into a
counter without wrapping negative, which `count_i` needs in order to read it
back. Those bridges never go through `loopBound`, so a fact about its output
cannot discharge a hypothesis about `Int64.ofNat`'s input.

#### Also corrected

* The file header and `forCount_eq_foldl`'s docstring said the theorem "carries
  exactly the two side conditions" while listing three. Now says three.
* Mutation C was described as "the derived side, isolated"
  when it perturbs the **vector list**, i.e. the predicate's sensitivity to
  expected values. The genuine derived-side perturbation — corrupting the Go
  **source text** and re-deriving through `fromExternal go … → runFn` — is a
  separate check, and it is attributed correctly here rather than being
  claimed as the stronger one.

#### Recorded, not fixed

`forCount_eq_foldl` is used by nothing in `GoFips140Lean/`, so its liveness
rests on `Tests/Loop.lean` and on the `compare_pure_fold` instance. That
was judged acceptable for a criterion-3 deliverable rather than
refactoring the existing loop bridges onto it midway. (Since closed for the
copy loop: see "`ConstantTimeCopy`'s loop now goes through
`forCount_eq_foldl`" at the end of this file.)

## The remaining specs, aliasing over the store model, and `XORBytes`

### Three of the four specs needed a hypothesis the original statements left out

The original statements were written as if Go's documented preconditions were
absent. Two were false as written and a third was true only because of where its
check lives:

- **`ConstantTimeCopy`.** The unconstrained `constantTimeCopy v x y h = if v = 1
  then y else x` is *refuted by computation*: at `v = 7` the masks are `6` and
  `249` and `constantTimeCopy 7 #[1,2,3] #[9,9,9] = #[9,11,11]`, neither `x` nor
  `y`. The Go doc comment says as much ("undefined if v takes any other value").
  So the spec carries `hv : v = 0 ∨ v = 1`, and the refutation is a library
  theorem (`constantTimeCopy_undefined_v`), in the gate, so dropping the
  hypothesis would have to contradict a checked result. Polarity, checked
  against `Derived.mask_polarity` rather than reasoned from the names:
  `v = 1` copies **`y`** into `x` (`constantTimeCopy_one`).
- **`ConstantTimeLessOrEq`.** Equal to `≤` only on Go's documented domain
  `0 ≤ x,y ≤ 2^31-1`. The domain hypothesis is spent entirely on excluding
  wraparound of `x32 - y32 - 1` (the sign-bit lemma `sub_one_shiftRight_31`
  itself needs *no* hypothesis). Outside it the function is wrong:
  `constantTimeLessOrEq_outside_domain` pins `le(MinInt32, 0) = 0` alongside
  `MinInt32 ≤ 0`.
- **`ConstantTimeCompare`.** Unconditional — no length hypothesis, no `2^63`
  bound. The length guard is inside the function, and the statement is about the
  transliteration, which never reads a loop counter back as a `Nat`.
  `zipxor_zero_iff`'s length hypothesis is not slack: `zipWith` truncates, so
  without it `#[]` and `#[1]` satisfy the left side vacuously and refute the
  right (the empty-slice case, the empty-slice case).

`sub_one_shiftRight_31` is the signed analogue of the borrow idiom, and the
original "same proof shape" as `sub_one_shiftRight_63` was half right: same
structure, different content (arithmetic against logical shift; "is it
negative?" against "was it zero?"; no hypothesis against a required one).

`mask_recombine` (`(a &&& m) ||| (a &&& ~~~m) = a`) is closed by `decide` over
all 2^16 pairs, about 27 s of kernel time, rather than a sub-second `bv_decide`. That trade was **deliberate**: `bv_decide` would put a native axiom in the
`copy_alias_self` chain, and under Decision 2 that would need `copy_alias_self` and the
theorems above it to be listed in `ALLOW_NATIVE`. It was not worth it for a 27 s proof.

### Aliasing is stated over the store model because it cannot be stated over `Array`

Over `Array UInt8` a slice *is* its contents, so "x and y alias" can only mean
`x = y` as values and partial overlap has no description at all. So the specs are
over `Array` (useful in their own right) and the aliasing claims are over
`SliceRef` + `Store`, run against the **derived** definition, with no
transliteration on the path.

| store | `x` | `y` | Go's rule | result |
|---|---|---|---|---|
| `oneStore a` | `⟨0,0,n⟩` | `⟨0,0,n⟩` | exact overlap | identity, **for every `v`** (`copy_alias_self`) |
| `oneStore a` | `⟨0,0,n⟩` | `⟨0,1,n⟩` | inexact, forward | shifts; the `Array` model agrees **by luck** |
| `oneStore a` | `⟨0,1,n⟩` | `⟨0,0,n⟩` | inexact, backward | cascades; the `Array` model **disagrees** |

Exact overlap is the identity at *every* `v`, with no `v = 0 ∨ v = 1`, because
the undefined behaviour at other `v` consists of mixing two different bytes and
under exact aliasing there is only one. The proof rests on `mask_recombine` and
`ym_eq_not_xm` (`ym v = ~~~ xm v` for all `v`).

The backward case is the one that matters. With `a = #[1,2,3,4]`, `n = 3`,
`v = 1`, writing through `x` at offset 1 while reading `y` at offset 0 makes
iteration `i`'s write to `a[1+i]` iteration `i+1`'s read: the **store model
gives `#[1,1,1,1]`; the `Array` model gives `#[1,1,2,3]`**. The store model's
answer is the one Go gives (`x[i] = …` is a sequential write into shared
memory). This is what **discharges `Legacy.constantTimeCopy`'s faithfulness
caveat as a MEASURED disagreement** (`copy_alias_backward_cascades`, in the
gate, run by `Tests/Aliasing.lean`) rather than by the earlier "callers in this
module never alias; that obligation is discharged outside Lean" — a statement
about test coverage and not a guarantee, which is the shape of error the statement semantics once made.
The forward case is pinned alongside precisely because the models agree there by
luck and it must not be read as evidence.

What this does and does not say about Go: it says what the *model* does on
aliased input. It does not say Go's `ConstantTimeCopy` is correct there; its
contract is that callers do not alias.

`ConstantTimeCompare` cannot observe aliasing, and that is **proved for every
caller**, not claimed: `runCompare_eq` holds for any heap and any two cells,
the same cell included, holding byte arrays of fewer than 2^63 bytes each
(its hypotheses `x.size < 2 ^ 63` and `y.size < 2 ^ 63`), and says the run returns
`Legacy.constantTimeCompare x y` and leaves the heap exactly as it was;
`compare_alias_heap_eq` is the aliased case. (Before `ConstantTimeCompare` was
translated from source this rested on `writesStoreList cmpList = false`,
`compare_writes_no_store`; the derived body holds a call, which that analysis
counts as a possible write, so the theorem was removed and the guarantee
moved to the run.)

Residual limits, named so the theorem names do not overstate: `copy_alias_self`
covers exact overlap at offset 0 only (`⟨0,0,n⟩` twice); exact overlap at a
non-zero shared offset is not proved in general, and inexact overlap is covered
only by the two computed instances, not by a general theorem.

### `XORBytes`: the assessment behind "declared, not modelled"

`xor.go` is pinned (`reference/go1.24.7/xor.go`, sha256 `7ee3aa84…`; fetched
from the `go1.24.7` tag, with the route validated by reproducing
`constant_time.go`'s pinned sha from the same tag). `xor.go` is byte-identical
across go1.24.0, .7, 1.25.0 and 1.27.3 — a convenience, not the basis of the
pin; the sha is. `tools/gen-kat.sh` checks it anyway.

The body is outside the fragment four times over, each measured with the exact
error: the body normalizes (comments are stripped first, so the
`// arch-specific` comment is gone) but the grammar refuses it; function calls have no
constructor (`unexpected trailing characters (dst, x)`); slice expressions and
address-of have none (`expected go`); and `||` is not in the fragment (the
grammar's `or` is bitwise). Separately, neither panic message can be parsed,
because the `ifPanic` rule spells the one `constant_time.go` message as fixed
atoms. The `inline-call` rewrite that handled `ConstantTimeByteEq(v, 0)` cannot
help: `alias.InexactOverlap` needs pointer comparison and `xorBytes` is
per-architecture assembly.

A fifth hazard did not fire on this input: `extract_body`'s brace matcher
guarded string literals but not rune literals, so a body containing `'{'` or
`'}'` would have been mis-sliced -- the one failure in the pipeline that returns
WRONG BYTES SILENTLY, and one `--check` cannot see (it re-runs the same
generator and diffs, so the bug reproduces identically). "Did not fire on this
input" is not "cannot fire", and it was **fixed at the end**:
`extract_body` and `net_depth` now skip a rune literal whole, and
`tools/normalize-go.py --selftest` (run by CI before `--check`) exercises it on
synthetic Go text. Measured, on `func F(c byte) int { if c == '}' { return 1 };
return 0 }`: the previous scanner returned `"\n\tif c == '"` with no error; the
new one returns the whole body. A stray `'` that is not a valid rune literal --
as in a comment, `// don't`, at the time the scanner did not understand
comments -- was refused loudly rather than guessed at. That sentence is
superseded: the scanner is now `tools/goscan.py`, which understands comments,
and only raw strings are still refused (see "The Phase 0 tooling").

So what is stated is the Go *contract*, not the body: the length rule, the
aliasing precondition (modelled on `alias.InexactOverlap`'s own go1.24.7 body,
fetched rather than guessed from its name), and a declared `result`. The
aliasing theorem is named `xorBytes_alias_pre` and **not** `_panics`, because it
says what the contract allows and not that the implementation panics; the
implementation is `alias.InexactOverlap` plus assembly and neither is modelled.

`xorBytes_spec` was written, checked and **deleted**. Every conjunct restated a
hypothesis or the body of `result`, so the theorem constrained nothing and read
as if it did; a theorem that restates a definition is worse than no theorem. It
is not renamed or weakened — it is gone, and `result` is its own specification.

## The axiom gate and CI

### What `tools/check-axioms.sh` checks

Two lists, two check files, one verdict. The output says which footprints are
library and which are `Tests/`.

- `THEOREMS` — **117** library theorems, `#print axioms` from a check file that
  imports `GoFips140Lean`.
- `TEST_THEOREMS` — **10** theorems in `Tests/Loop.lean`, `#print axioms` from
  per-module check files that import each `Tests/` module. (One file per module:
  the test files are independent scripts and several define the same helper
  names, `tStore` among them, so importing them together fails with
  "environment already contains".)

Each footprint is refused if it contains `sorryAx`, or a native axiom
(`<thm>._native.bv_decide.ax_*` and `<thm>._native.native_decide.ax_*` — measured:
on this toolchain `native_decide` mints the latter, not `Lean.ofReduceBool`)
unless the theorem is in `ALLOW_NATIVE`, which is **empty** in Phase 0. The script builds
`GoFips140Lean` and `Tests` first, so it never checks stale `.olean`s.

Those are three DENYLIST checks, and for most of this branch they were all the
gate had, while its header claimed it "fails if anything outside the allowed set
appears". It did not: a hand-declared `axiom` used in a theorem gave the
footprint `[propext, <the axiom>, Quot.sound]` and the gate passed (a
harness demonstrated it). The claim was true of the tree only
because no `axiom` declaration existed, not because anything enforced it. The
gate now also checks POSITIVELY: every name in every footprint must be in
`ALLOW_AXIOMS` (`propext`, `Classical.choice`, `Quot.sound`), or be a
per-theorem native axiom of a theorem in `ALLOW_NATIVE`. The three denylist
checks stay, for their more specific messages.

It also pins the trusted surface: the sha256 of `Go/Prelude.lean` and
`Go/Semantics.lean` is recorded in `TRUSTED_SHA256`, and any edit to either
fails the gate until the new sha is recorded in the same commit. The failure
message says that changing a trusted file is a deliberate act. That
turns "frozen" from a convention into a ceremony: the convention had already
been broken once, by `b938d43`, a soundness fix to `Semantics.lean`.

### Declared definitions are counted

A declared definition is a constant from a `GoFips140Lean` module whose
docstring contains `GOFIPS: declared`: a body written by hand from documented
behaviour, not derived from Go source. When the check was added there was
one, `XORBytes.result`; there are now two (below). (The `math/bits`
built-ins used to be declared too; see "The `math/bits` built-ins are
justified by source".) The library check file reads them from the
elaborated environment (generated equation lemmas such as `f.eq_1` are
skipped, as in the completeness enumeration), and the gate fails in two
cases. If their number differs from `DECLARED_COUNT` (now 2), it names the
constants, so a new declared definition is a deliberate edit. If any
theorem's statement mentions one, it names the theorem and the constant
(apart from the pairs listed in `ALLOW_DECLARED_USE`, below), because a
theorem about a declared definition unfolds a hand-written body and says
nothing about the Go code. On success it prints `axiom gate: [declared] 2
declared definition(s); no theorem STATEMENT names one except the 1
pair(s) in ALLOW_DECLARED_USE` (it printed `1 declared definition, named
by no library or Tests theorem` before the second was added).
The count is taken once, from the library check file. The "names one" half
covers both the library theorems and the `Tests/` theorems (each `Tests/`
check file emits its own pairs). It reads the theorem's statement only: it does
not reach through other definitions, so a wrapper `def` around a declared
constant would hide it from the check.

Today there are two declared definitions (`DECLARED_COUNT` 2; the second is
`fips140.RecordApproved`'s `recordApprovedFn`), and `ALLOW_DECLARED_USE` is
empty: no statement names either. SHA-384/512's `Sum` calls `RecordApproved`,
so the hash theorems rest on the declared no-op, but visibly: the program's
entry is stated by value (`lookup_recordApproved`), `recordApproved_eq`
unfolds it, `sum_eq_of` takes the no-op as the hypothesis `IndicatorNoop`,
and `sum_eq` discharges that hypothesis through `recordApproved_eq`. The
gate's `GATE-DECLARED-VIA` list over-approximates here (every theorem about
`sha512Prog` reaches the program's entry, which contains the declared
function), so it cannot tell `sum_eq_of` from `sum_eq`; Tests/SHA512Indicator.lean
can: it walks each proof's used constants through theorems only and fails if
`sum_eq_of` reaches `lookup_recordApproved`, `recordApproved_eq` or
`indicatorNoop_of_lookup`, or if `sum_eq` does not reach `recordApproved_eq`.
The check subtracts the listed pairs (none), fails on any unlisted pair, and
fails on a listed pair that no statement contains any more (a stale entry);
adding a pair remains a deliberate edit. On success it prints `2 declared
definition(s); no theorem STATEMENT names one except the 0 pair(s) in
ALLOW_DECLARED_USE`.

### A list is not a gate unless it is complete

This is the lesson of this change, so it is stated plainly. A theorem absent from
the list is **ungated and the gate still prints PASS**. A later measurement found the
real gap by enumerating the elaborated environment: **117 named theorems exist
under `GoFips140Lean/` and the list had 85.** Thirty-two were ungated — the derivation's
bridge building blocks (`iterate_cpy`, `loop_eq`, `cpy_loop`, `cpy_guard`, …),
`count_i`, two `Idioms` lemmas and the two fold-absorption lemmas. A check that diffs
a new list against the *previous list* cannot find what was never on it. Their footprints are clean (all
within the three standard axioms), so nothing was wrong; the point is that
nothing would have noticed if it had been.

Separately, `Tests/Loop.lean` declares ten named theorems, three with real
content, whose footprints nothing checked for a long stretch. Two earlier pieces of work had
each worked *around* the hole by moving lemmas into the library, which kept the
library clean and left the hole open.

So each check file also **enumerates every named theorem in the elaborated
environment** for its modules and the script compares that set with the list in
**both directions**: an existing-but-unlisted theorem fails, and a listed name
that is not a named theorem fails. The enumeration reads the environment
(constants that are theorems, from the module prefix, with a source declaration
range, not internal), not source text, so it does not depend on how the theorem
is spelled; a `private` theorem is reported and fails, because `#print axioms`
cannot be pointed at it by a name a list could hold. `example`, `#guard` and
`#guard_msgs` are the intended idiom under `Tests/` and are not theorems.

Banning named theorems under `Tests/` was considered and rejected: three of the
ten carry real content and `Tests/Loop.lean` is their right home.

**The enumeration only sees what the root module imports.** The library check
file is `import GoFips140Lean`, so the library enumeration covers the modules
reachable from `GoFips140Lean.lean`. A library module that nothing there imports
— but that, say, a `Tests/` file does — was built and elaborated while invisible
to both halves (the `Tests/` half filters on the `Tests` prefix); a reader
demonstrated exactly that with a `GoFips140Lean/Go/Orphan.lean` and one extra
import in `Tests/Loop.lean`, and the gate printed PASS. Two fixes: the library
lib declares `globs = ["GoFips140Lean", "GoFips140Lean.+"]` in `lakefile.toml`
so such a module is at least built, and the gate compares
`find GoFips140Lean -name '*.lean'` with the modules the environment actually
loaded and fails on any file the root does not reach (the fix is to import it
from `GoFips140Lean.lean`).

The gate also fixes `LC_ALL=C` (its `comm` inputs are C-sorted and `comm`
honours the ambient collation, which can misname a theorem in a failure
message), deduplicates the lists, and asserts that the counts agree as a second
signal independent of `comm`.

**Verified by trying to break it**, in a scratch copy of the tree outside the
repository: declaring `axiom zz_cheat : (1 : Nat) = 1` and a theorem using it
(`Go.zz_cheat_thm`) makes the gate fail with `Go.zz_cheat_thm depends on axiom
'zz_cheat', which is not in ALLOW_AXIOMS`, where the previous gate printed PASS
on the identical tree; removing one entry from `THEOREMS` makes the gate fail naming
`Go.Idioms.and_zero_mask`; adding `theorem zz_gate_probe : True := trivial` to
`Tests/Loop.lean` makes it fail naming `zz_gate_probe`; and reintroducing
`bv_decide` on `constantTimeEq_self` makes it fail with
`Go.Fips140.Subtle.constantTimeEq_self._native.bv_decide.ax_1_5`. The test that
is easy to get wrong: use `constantTimeEq_self`, **not**
`constantTimeSelect_one`. `bv_decide` closes `constantTimeSelect_one` by
normalization without ever calling the SAT solver, so it mints no native axiom
and the gate passes with the tactic reintroduced.

The script is bash, not zsh, because CI runs it on `ubuntu-latest`.

### What CI runs

`.github/workflows/lean_action_ci.yml`, in order: `python3 tools/normalize-go.py
--check`; `python3 tools/normalize-go.py --selftest`; `lean-action` with `test: true` (so `lake build` *and* `lake test`);
`tools/check-axioms.sh`. The `test: true` is load-bearing: `lake build` does not
elaborate `Tests/`, and a deliberately broken `Tests/Rejection.lean` leaves
`lake build` at exit 0 while `lake test` fails. Originally CI never ran the
axiom gate at all. `gen-kat.sh` is not in CI (it needs a go1.24.7 toolchain with
a writable GOROOT); its version guard is what protects the vectors.

### Hygiene settled in the same change

- `.idea/` is ignored **and untracked** (`git rm --cached`): it had been swept
  into the first commit, and an ignore rule alone does not remove a tracked
  file.
- `DSLean/Examples.lean`, previously in no build target, is compiled by
  `lake build`; the `GoFips140Lean` lib got the same explicit `globs`.
- `tools/gen-kat.sh` is bash, like `check-axioms.sh`.
- `tools/gen-kat.sh` refuses a non-pinned stdlib (see "The KAT harness").

## `ConstantTimeCopy`'s loop now goes through `forCount_eq_foldl` (Phase 0)

The general loop theorem now carries a real bridge. Until this change
`forCount_eq_foldl` was used by nothing in `GoFips140Lean/`; its liveness
rested on `Tests/Loop.lean` and the `compare_pure_fold` instance.

* `cpy_loop` keeps its name and hypotheses. Its conclusion is now the fold
  `(List.range x.size).foldl (stepFold cpyStep) (.ok (st, .fallthrough))`,
  obtained by rewriting with `forCount_eq_foldl` after discharging its three
  side conditions (`loopBoundSafe` and the bound's value by `rfl`, the
  iteration count by `Int64.toInt_ofNat_of_lt`). The proof no longer restates
  `Semantics.lean`'s `forCount` closure by hand; `cpyStep` and
  `loopStep "i" cpyBody` are identified by `rfl`.
* `iterate_cpy` is replaced by `foldl_cpy`, with the same hypotheses: folding
  `stepFold cpyStep` over the window `List.range' k m` from the copy loop's
  state yields `partialCopy v a y k m`. It is still an induction on `m`
  generalised over the array and the index; each step falls through, so the
  fold's panic and `return` stops never fire.
* `copy_derived_eq` rewrites with `cpy_loop` and `List.range_eq_range'`, then
  applies `foldl_cpy`. Its statement, and those of `copy_derived_kat` and
  `constantTimeCopy_spec`, are unchanged.
* The gate's library list changes by one removal (`iterate_cpy`) and one
  replacement (`foldl_cpy`); the count stays at 117. `partialCopy_succ`
  (used by `foldl_cpy` and `partialCopy_get?`), `partialCopy_get?` (used by
  `copy_derived_eq`) and `partialCopy_size` stay. `partialCopy_size` is not
  used by any proof, and was not before this change either; it is kept as a
  stated property of `partialCopy`.

`ConstantTimeCompare`'s bridge went through `iterate` directly (`loop_eq`,
`iterate_acc`); it now goes through the derived function's loop (`hloop`,
`hIterate`), still by `iterate`, and `loop_eq` is gone.

## Arithmetic layer

`GoFips140Lean/Arith/` holds generic word-level modular arithmetic over
`Vector UInt64 n`, and its instances for the four NIST prime fields. It imports
nothing from `GoFips140Lean/Go/`; the work that connects the derived Go
definitions to these theorems is separate. Everything is in `namespace Go.Arith`, is kernel-checked, and is
stated without inverses or `ZMod`: a Montgomery product `r` of `a` and `b`
satisfies `val r < val p` and `val r * R % val p = val a * val b % val p`, with
`R = 2^(64 n)`.

### The four layers

1. `Word.lean`: `mul64`, `add64`, `sub64` and `cmov`, the results of Go's
   `bits.Mul64`, `bits.Add64`, `bits.Sub64` and fiat's `cmovznz`, each with a
   specification through `toNat` (`mul64_spec`, `add64_spec`, `sub64_spec`,
   `cmov_zero`, `cmov_one`, plus the carry and borrow bounds). A carry-in above
   1 is unspecified, as in Go.
2. `Limbs.lean`: `val`, the value of a limb vector (`val_lt`: below `2^(64 n)`),
   the carry chains `addChain` and `subChain` with their specifications, and
   `selectV` and `maskV`.
3. `ModArith.lean` and `Montgomery.lean`: the generic operations, in the order
   of the generated code.
4. `Curves.lean`: the instances for P-224, P-256, P-384 and P-521.

### What each theorem says

* `modAdd_correct`: for `a, b < p`, `val (modAdd p a b) =
  (val a + val b) % val p`. It does not assume `a + b` fits in `n` limbs: the
  carry out of the top limb is part of the borrow test. (For P-256 and P-384,
  `2 (p - 1) > R`, so this is exercised.)
* `modSub_correct`: for `a, b < p`, `val (modSub p a b) = (val a + val p - val
  b) % val p`.
* `modSelect_correct`: `modSelect 0 x y = x` and `modSelect 1 x y = y`.
* `montRow_contract`: one Montgomery row. For `0 < n` and `m' * p[0] + 1 = 0
  (mod 2^64)`, the row result times `2^64` equals `acc + ai * b + m * p`, where
  `m` is the word the row computes (`montRowM`; `montRowM_toNat` gives its
  value from the inputs), and the dropped lowest word is zero. If `acc < 2 p`
  and `b < p` the result is below `2 p`.
* `montMul_correct`: for `0 < n`, the `m'` condition and `b < p`,
  `val (montMul p m' a b) < val p` and the product satisfies the congruence
  above. `montSquare_correct` is the same for `montMul p m' a a`.
* `Curves.<c>.mul_correct`, `square_correct`, `add_correct`, `sub_correct` and
  `select_correct`: the generic theorems at the curve's limbs, prime and `m'`,
  each a one-line application. `Curves.<c>.p_eq` states that the limbs are the
  published prime; `limbs_pos` and `m'_inv` are the hypotheses of the generic
  theorems, and `odd`, `pos` and `lt_R` are further facts about the prime, all
  proved by `decide`.

### The row contract, and how to use it from the generated code

`montRow` follows one row of `p256Mul`: multiply `arg2` by `arg1[i]`, add the
product into the accumulator, compute `m` from the lowest word, add `m * p`,
drop the lowest word. The contract is stated on the value of the accumulator
(`Acc.val = val lo + hi * 2^(64 n)`), not on its limbs, so a proof about
generated code has to show that the generated statements compute the same
limbs as `montRow` and then apply `montRow_contract`. Fiat elides some
operations, and that correspondence has to account for them:

* In row 0 the accumulator is zero and the accumulate step is absent.
  `montMul` starts from the zero accumulator, so its first row adds into
  zeros; the generated first row is that row with the additions of zero
  removed.
* A prime limb equal to 0 has its `m * p_j` product and addition elided. In
  `p256Mul` the third limb of the prime is 0, and only three products by
  `m` appear (lines 117-125). The generic row multiplies by it anyway, and the
  product of `m` and 0 is 0.
* For P-256 and P-521 fiat elides the multiplication by `m'`, because
  `m' = 1` and `m` is the lowest word itself (`x11` is used directly). In the
  generic code `m` is `(mul64 w m').2`, which is `w` for `m' = 1`.
  `Curves.p256.m'_inv` and `Curves.p521.m'_inv` prove that `m' = 1` satisfies
  the condition, so the elision is justified rather than assumed.

### Curve constants and where they come from

All constants are copied from the pinned files
`reference/go1.24.7/nistec/fiat/<c>_fiat64.go`. The prime limbs are the
`Sub64(..., <limb>, ...)` constants in the final subtraction of `<c>Mul`
(they are the same as in `<c>Add`); `m'` is the constant in the first
`Mul64(x, <m'>)` of `<c>Mul`.

| Curve | limbs | prime limb source | `m'` | `m'` source |
|---|---|---|---|---|
| P-224 | 4 | `p224_fiat64.go` 359-368 | `0xffffffffffffffff` | line 116 |
| P-256 | 4 | `p256_fiat64.go` 339-348 | `1` | elided; line 117 is already a prime-limb product |
| P-384 | 6 | `p384_fiat64.go` 747-762 | `0x100000001` | line 130 |
| P-521 | 9 | `p521_fiat64.go` 1545-1569 | `1` | elided; line 152 is already a prime-limb product |

`p_eq` proves each limb vector equals the published prime
(`2^224 - 2^96 + 1`; `2^256 - 2^224 + 2^192 + 2^96 - 1`;
`2^384 - 2^128 - 2^96 + 2^32 - 1`; `2^521 - 1`). The `decide` calls needed
`set_option exponentiation.threshold 1024` in `Curves.lean`: the default of 256
stops the elaborator from evaluating `2^384` and larger, before the kernel is
involved. With it each instance is checked at once (the whole module builds in
under a second).

`Tests/ArithCurves.lean` checks `montMul`, `montSquare`, `modAdd` and `modSub`
on every ordered pair of `0`, `1`, `p - 1` and the value with every limb
`0x8000000000000000` reduced mod `p`, against the number formulas, with `R⁻¹
mod p` as a literal whose inverse property is also checked. Literal results are
pinned for `(p - 1)^2`, a zero operand, the all-`0x8000...` value squared, and
the edge cases of add and sub. P-224 and P-521 have `2 p < R`, so their
`p - 1` checks exercise the final reduction without a carry out of the top
limb; P-256 and P-384 have `2 (p - 1) > R` and exercise the carry out.

### Planted error: a wrong `m'`

A scratch copy of `Curves.lean` outside the repository, with `p256.m'` changed
from `0x1` to `0x2` (the condition needs `(m' * p[0] + 1) % 2^64 = 0`, and
P-256's lowest limb is `0xffffffffffffffff`, so `m' = 1`), fails at `m'_inv`:

```
Curves.lean:95:76: error: Tactic `decide` proved that the proposition
  (m'.toNat * p[0].toNat + 1) % 2 ^ 64 = 0
is false
```

This is a recorded experiment, not a committed test.

### Build time

Elaborating each module on its own with its imports already built
(`lake env lean <file>`, wall-clock including startup): `Word` 0.72 s, `Limbs`
0.71 s, `ModArith` 0.75 s, `Montgomery` 1.00 s, `Curves` 0.71 s,
`Tests/ArithCurves` 0.82 s. `lake build GoFips140Lean.Arith.Curves` took
0.64 s.

## Amendment, 2026-10-30: evaluating fiat's `p256Mul`, and the decision

Phase 1 asked whether the evaluator can run fiat's `p256Mul`
symbolically fast enough to be the route to connecting fiat's code to the generic arithmetic, or whether a typed
layer is needed. Measured on the development Mac (12 cores, 32 GB), every
run under a watchdog that stops the process above 16 GB or 15 minutes.

### What the evaluator gained

Arrays and one-field structs are values (`GoValue.arr`, `GoValue.strct`),
copied on assignment. A pointer is a location `Ptr {frame, var, path}`:
a variable of a numbered call frame plus a path of indices and fields.
`State.frames` holds the callers' environments, bottom first, and the
current frame is number `frames.length`, so a pointer a caller passes down
names the caller's variable for as long as the callee runs, and a write
through it lands there. The environment is still an association list; no
Phase 0 theorem statement changed.

`GoStmt.tuple` assigns the two results of `bits.Mul64`, `Add64` or `Sub64`.
Every argument is evaluated and every target resolved before either result
is written, as Go's two-phase assignment requires. The three functions are
built-ins (Go/Bits.lean), bound to `Go.Arith.mul64`, `add64` and
`sub64` and proved equal to the lowered Go source (Gate/Bits.lean);
`DECLARED_COUNT` is 1. `GoStmt.call` hands its arguments to a
`Calls` parameter of the statement evaluator; Go/Program.lean builds one from
a program table and fuel, and running out of fuel is `GoPanic.outOfFuel`,
which is not a Go panic. `loopBoundSafe` refuses a loop whose body writes
through a pointer or makes a call.

The shallow reference `p256MulRef` is generated by tools/shallow-go.py from
`p256MulSrc`, one `let` per Go statement. It is split at the final `Sub64`
into `p256MulHead` and `p256MulTail`, and the conditional move is a
parameter (`p256MulRefWith`): fiat's move is a mask, the generic `cmov` is an
`if`, and the two agree only for a condition of 0 or 1, which is a lemma
about the tail alone (`p256MulTail_congr`).

### The theorems and how they were checked

All in Tests/MeasureP256Mul.lean, which used the bodies printed by
`tools/shallow-go.py --lower` as scaffolding until the lowering covered these
constructs. The scaffolding and `--lower` have since been removed: the
theorems now run the translated `p256MulFn` and `p256CmovznzU64Fn` from the
P-256 program (see "Gate semantics" below).

* `p256Mul_concrete`: the evaluator's `p256Mul` equals `montMul p m'` (P-256,
  `m' = 1`) on `(R mod p, R mod p)`, `(p-1, p-1)`, `(B, C)` and
  `(R mod p, B)`, where B and C have the top limb set. Each was checked by
  `#guard` (compiled evaluation) before the kernel was asked; the theorem is
  `decide +kernel`.
* `p256Mul_eval`: for all `a b`, the evaluator's result is
  `p256MulRefWith p256CmovznzU64Ref a b`, a definitional equality checked by
  the kernel alone (`kernel_rfl`, now in GoFips140Lean/Go/KernelRfl.lean: it builds
  `fun a b => Eq.refl lhs` and adds it with `addDecl`; the kernel refuses it
  unless both sides are definitionally equal, which a deliberately wrong
  reference confirmed).
* `p256Mul_symbolic`: for all `a b`, the evaluator's result is
  `p256MulRef a b`, from `p256Mul_eval` and `p256MulRefWith_cmov`.

### Measurements

Wall-clock times are whole `lake env lean` runs of the file, including
about 0.8 s of startup and imports; "delta" is the difference between runs
with and without the theorem.

| theorem | method | time | heartbeats | peak RSS |
|---|---|---|---|---|
| `p256Mul_eval` (symbolic), first 14 lowered statements | elaborator `rfl`, `maxHeartbeats 2000000` | stopped at 34 s | not reached | over 8 GB, stopped |
| same, first 29 statements | elaborator `rfl` | stopped at 34 s | not reached | over 8 GB, stopped |
| same, prefixes of 14, 29, 54, 104, 154, 204 statements | `kernel_rfl` | 2.0, 2.0, 2.1, 2.5, 3.3, 4.3 s (whole file) | n/a | 1.3 to 1.5 GB |
| `p256Mul_eval`, all 274 statements (generated single-`let` reference) | `kernel_rfl` | 4.5 s whole file | n/a | 1.6 GB |
| `p256Mul_eval`, final form | `kernel_rfl`, `maxHeartbeats 2000000` set on it | delta 0.95 s | the kernel check needs between 1000 and 2000 (it times out at 1000, passes at 2000) | 1.5 GB |
| `p256Mul_concrete` (four operand pairs) | `decide +kernel` | delta 2.4 s | n/a | 1.9 GB |
| the bridge lemmas and `p256Mul_symbolic` | tactics | delta 0.1 s | | |
| Tests/MeasureP256Mul.lean, whole file | | 5.3 s | | 2.1 GB |

The prefixes end by storing the last four values they computed into
`out1`, with a reference generated the same way. The `simp only` route with
per-statement equation lemmas was not tried: the kernel route met the bar,
and the elaborator's unifier is what blew up, so a route that rewrites with
`simp` over the same terms was a memory risk without a reason to take it.

The elaborator's `rfl` (and `by rfl`, and elaborator `decide`) on these
evaluator terms is the expensive part, not the evaluation itself: the kernel
does the 274 statements in about a second. The same effect showed in Phase
0's aliasing computations in Fips140/SubtleDerived.lean: with the extended
evaluator, `copy_alias_shift_forward`'s `by rfl` alone went past 12 GB, so
the `by rfl` and elaborator `decide` proofs of the five closed evaluator
computations (`copy_alias_shift_forward`, `copy_alias_backward_cascades`,
`copy_alias_distinguishable`, `copy_alias_self_undefined_v` and
`compare_alias_self`) were switched to `decide +kernel` and their
`maxHeartbeats 0` removed, so a fallback stays bounded; the statements are
unchanged, and the module now elaborates in about 5 s at 1.5 GB. (A sixth,
`compare_writes_no_store`, was switched in the same sweep; it is a static
property of the syntax, not an evaluator computation, and it is back to
`by rfl`.) `compare_alias_self` and `compare_writes_no_store` were later
removed with the rewritten `ConstantTimeCompare` parse they were about; see
"Linked functions". Before the
change one process of the full build peaked at 19.4 GB; which module that
was was not recorded, but these proofs are the likely cause, since the
peak after is 3.8 GB.

String-keyed environment lookups did not show up as a cost: the kernel run
is near-linear in the number of statements (about 0.5 s per hundred), so
interning names is not needed now. It stays the first fallback if a larger
function changes that.

The v4.35.0 kernel honours `maxHeartbeats`: `kernel_rfl p256Mul_eval` under
`maxHeartbeats 100` fails with "(kernel) deterministic timeout", and under
`maxHeartbeats 1` the elaboration of the statement itself times out. The
theorem carries `set_option maxHeartbeats 2000000` explicitly, about a
thousand times what it uses. The first measurement ran under the default
(200000), which was already enough.

When these measurements were taken, both sides of `p256Mul_eval` came from
tools/shallow-go.py (the lowered bodies from `--lower`, the reference from
`--emit`), so a misreading of the Go source by the script could cancel. The
left side is now `Go.lowerFn`'s translation, so only the reference comes
from the script. The independent checks are `p256Mul_concrete`, against
the arithmetic layer's `montMul`, and the Go known answers in
Tests/FiatKAT.lean.

### Pointers are names, so the fragment is restricted

A pointer is `(frame, name, path)`, resolved when it is used; a Go pointer is
a cell. The two agree only while the name still means the cell, so the
evaluator refuses: a value containing a pointer as the right-hand side of
`define`, `assign` or `store` (a tuple only writes `uint64`s); a returned
pointer into the returning function's own frame or above; and, at function
entry (`invoke`), a body that takes `&x` and declares `x` more than once,
parameters included. The general rule, refusing every `define` that shadows a
name of the current frame, was not taken: Phase 0's tests pin shadowing as
intended behaviour (Tests/SemanticsStmt.lean). `runFn` does not need the
entry check: it runs with no calls, and a pointer cannot be stored, so it
never outlives the expression that takes the address. Each refusal is tested
in Tests/Program.lean.

### Kernel checking cannot be switched off

`kernel_rfl` lives in GoFips140Lean/Go/KernelRfl.lean, the only file
allowed to call `addDecl`. The axiom gate fails on `addDecl` anywhere else in
the Lean sources and on the kernel-bypass option and function anywhere at
all. `kernel_rfl` refuses a statement that still has metavariables or
`sorry` after elaboration, and Tests/KernelRfl.lean pins the refusals of a
false equation, a hole and `sorry`. A declaration the kernel refuses is an
error, and Lean records it as an axiom of the same name, so any use of it
would also fail the gate's axiom allowlist.

### Build

| | full `lake build` from a clean `.lake/build` | peak RSS of one process |
|---|---|---|
| before (8f6626d) | 115.2 s | 19.4 GB |
| after | 88.8 s | 3.8 GB |

The build got 26 s faster, because of the SubtleDerived change above. `lake
test` (rebuilding every test module) takes 16.8 s; it was not timed before.
These were the figures at the time; the current ones are under "Gate
semantics", "Build cost", below.

### Decision: direct

The symbolic `p256Mul` theorem is checked in about one second, under the
60 s bar, and the build did not grow. Later changes extend the evaluator
directly, with two conditions:

* symbolic equalities over the evaluator are checked by the kernel
  (`kernel_rfl`, in GoFips140Lean/Go/KernelRfl.lean),
  never by the elaborator's `rfl` or `decide`, which do not finish;
* any concrete run is checked by `#guard` before `decide +kernel`.

### Remeasured with the Element methods

Remeasured on the same Mac once `p256Prog` held all 16 P-256 functions and
the five Element methods were proved in GoFips140Lean/Gate/P256Eval.lean.
Times are the "type checking" figure from `-Dprofiler=true` for each
declaration. Peak memory cannot be split by declaration; it is given for the
whole `lake env lean` run of each file, of which the imports alone take
1.3 GB.

| theorem | time |
|---|---|
| `p256Mul_concrete` | 4.9 s |
| `p256Mul_eval` | 3.5 s |
| `eval_mul_lit`, `eval_mul_alias_lit` | 3.6 s, 3.5 s |
| `eval_square_lit`, `eval_square_alias_lit` | 3.5 s, 3.5 s |
| `eval_add_lit`, `eval_add_alias_lit` | 0.49 s, 0.49 s |
| `eval_sub_lit`, `eval_sub_alias_lit` | 0.58 s, 0.59 s |
| `eval_select_lit`, `eval_select_alias_lit` | 0.33 s, 0.33 s |

Tests/MeasureP256Mul.lean takes 10.4 s at 2.9 GB peak, and
GoFips140Lean/Gate/P256Eval.lean 18.8 s at 2.6 GB.

`p256Mul_eval` shows 3.5 s here where the Measurements table records a delta of
0.95 s. The gap is likely due to the two being measured differently (the
profiler's figure for the declaration, against the difference of two
whole-file runs) and to the growth of the evaluator and the program it runs
since; the cause was not isolated, and the statement is unchanged. Each check
stays well under the 60 s and 16 GB bounds.

The `_lit` theorems are stated over limb literals `#v[x0, x1, x2, x3]`. With a
variable `e : Vector UInt64 4` the harness's `e.toList` does not reduce, and
the kernel refuses the equality at once (in under a second); the vector form
of each method follows from the literal one by `vec4_eta`.

## Amendment, 2026-10-30: three conversion rules for the fiat code

Translating whole fiat functions (`Go.lowerFn`) showed that 12 of the
functions the evaluator must run used a conversion Prelude had no rule for, so
they translated but evaluated to `typeError`:

| function, per curve (P-224, P-256, P-384, P-521) | conversion | Go text |
|---|---|---|
| `P<N>Element.Select` | `uint64(x)` for `x : int` | `p256Uint1(cond)`, `cond int` |
| `p<N>ToBytes` | `uint8(x)` for `x : uint64` | `uint8(x4)` |
| `p<N>FromBytes` | `uint64(x)` for `x : uint8` | `uint64(arg1[31])` |

Prelude now names three more rules under (A4), in the style of the other
eight, and `convVal` in Go/Semantics.lean uses them:

* `int_to_u64`: two's-complement reinterpretation, same width
  (`.uint64, .i64`);
* `u64_to_u8`: truncation to the low 8 bits (`.uint8`/`.byte, .u64`);
* `u8_to_u64`: zero extension (`.uint64, .u8`).

tools/goprobe-shift gained check4, which prints each at its boundary values
(int −1 → 2^64−1, MinInt → 2^63; uint64 0x1ff → 0xff, 0x100 → 0, max → 255;
uint8 255 → 255, 128 → 128). It was run on go1.24.7 linux/amd64 and on
go1.24.13 darwin/arm64, with the same values; the
values are pinned in Tests/Prelude.lean, and through `convVal` in
Tests/SemanticsExpr.lean. Three guards there that pinned the old refusals
(`uint8(uint64)`, `uint64(int64)`, `uint64(uint8)`) were re-pinned to the
new values. Tests/FiatFns.lean runs `P256Element.Select`, `p256ToBytes` and
`p256FromBytes` from their translated functions and checks the results. The
Prelude and Semantics pins in tools/check-axioms.sh were updated once each.

## Gate semantics

What the evaluator means by the fiat code: the four `<curve>_fiat64.go`
files and the `Add`, `Sub`, `Mul`, `Square` and `Select` methods of the four
Element types. Each in-scope function is translated whole by `Go.lowerFn`
into a `<prefix>Fn` (GoFips140Lean/Phase1/NistecFiatSrc.lean), and
GoFips140Lean/Phase1/NistecFiatProg.lean assembles them into one program per
curve, `p224Prog`, `p256Prog`, `p384Prog` and `p521Prog`, each with the
curve's 11 fiat functions and 5 methods.

### Values, the store and frames

* Values (`GoValue`, Go/Value.lean) are the five integer kinds, `bool`, a
  byte slice (a reference into the store), arrays, structs and pointers.
  Arrays and structs are values: assigning one copies it, so a later write
  through `&a` does not change the copy.
* The store holds only the byte arrays behind slices. Everything else lives
  in variables.
* `State.env` is the current frame, an association list from names to
  values. `State.frames` holds the callers' frames, bottom first, so the
  current frame's number is `frames.length`.
* A pointer is a location `Ptr {frame, var, path}`: a variable of a numbered
  frame and a path of array indices and struct fields. A write through it
  lands in the frame it names, not the current one; this is how
  `p256CmovznzU64(&x184, …)` writes into its caller's local.
* Because a pointer is a name and not a cell, two things are refused, so
  that a pointer never outlives the call it is passed to and a name always
  means the cell it was taken from: storing a value that contains a pointer
  (in `define`, `assign` or `store`), and returning a pointer into the
  returning function's own frame or above (a pointer may be returned only
  into a lower frame). A third check, refusing a body that takes `&x` and
  declares `x` more than once (`addrShadowFree`), is defensive: given the
  other two it is redundant, and it is kept only because it is cheap and
  makes the property hold syntactically as well.

### Calls and fuel

* A program (`Go.Program`, Go/Program.lean) maps names to functions. A
  method is keyed `"P256Element.Add"`, and its receiver is its first
  parameter. The first entry with a name wins; each curve's table has 16
  distinct names, which a `#guard` checks.
* A call pushes the caller's frame onto `frames`, binds the parameters by
  name, runs the body and pops the caller's frame back, keeping what the
  callee wrote into it through pointers.
* A call is a statement (`GoStmt.call`). The callee's result value is not
  passed back: the `Calls` interface returns only the state. Calls in
  expression position are refused by the translation.
* Calls carry fuel, which bounds the call depth, not the number of steps.
  Each call runs its callee with one unit less, and a call with no fuel
  left is `GoPanic.outOfFuel`, which is not a Go panic. Running out is never
  `.ok` with a partial state: the error propagates through every caller.
* An Element method needs three levels (the method, the fiat function it
  calls, and `<curve>CmovznzU64`); `fiatFuel` is 4, one to spare.
* `runElement` and `runElementAt` (NistecFiatProg.lean) run a method as Go
  code in the package calls it: the receiver and the operands are Element
  variables in the caller's frame, each a struct whose one field `x` holds
  the limbs, and the method gets pointers to them. The result is the
  receiver's limbs, and only if the call returns normally and returns the
  receiver pointer itself, as every one of the five methods does. With
  `runElementAt`, several pointer arguments can name the same variable, as in
  `e.Mul(e, e)`.

### Types, and the conversions that are erased

* Each package has a type table (`Go.TypeTable`), built from its parsed type
  declarations. A defined type `type T U` and an alias `type T = U` both
  resolve to `U`'s type: values carry no type names.
* So a conversion to a named integer type, `p256Uint1(x)`, is the conversion
  to its underlying type, `uint64(x)`. A pointer conversion between named
  array types, `(*p256UntypedFieldElement)(&v.x)`, is erased to the pointer
  itself when both name the same underlying type, and refused otherwise. The
  comparison is between resolved types, so it is weaker than Go's (Go also
  compares the names inside the underlying types); it admits no conversion
  that changes a value.
* A bare untyped constant takes the type of where it goes, as Go converts
  it: the element type of a store, the parameter type of a call argument
  (from the package's signature table), the result type of a `return`, and
  `int` for `x := 5`.
* The integer conversions are the Prelude's named rules, including the
  three added for the fiat code: `int_to_u64`, `u64_to_u8` and `u8_to_u64`.

### The `math/bits` built-ins are justified by source

`bits.Mul64`, `bits.Add64` and `bits.Sub64` are bound to `Go.Arith.mul64`,
`add64` and `sub64` (Go/Bits.lean). They are assigned with `GoStmt.tuple`,
which evaluates every argument and resolves every target before writing
either result, as Go's two-phase assignment does. They are no longer
declared: the pinned `reference/go1.24.7/math/bits/bits.go` is lowered into
`bitsAdd64Fn`, `bitsSub64Fn` and `bitsMul64Fn` (Phase1/BitsSrc.lean), and
Gate/Bits.lean proves, with the evaluator and kernel-only,

* `add64_source` and `sub64_source`: the lowered body's named results end
  equal to `add64 x y c` and `sub64 x y c`, for every `x`, `y` and every
  carry-in or borrow-in (including those above 1);
* `mul64_source`: the lowered body's results are `mul64 x y`, in two steps
  (`mul64_run` by `kernel_rfl`, then `mul64Hi_toNat` showing that no step of
  Go's 32-bit-halves computation wraps);
* `bitsAdd64_source`, `bitsSub64_source` and `bitsMul64_source`: the same
  statements with the built-ins' own names.

So an evaluator theorem over a body with a tuple assignment is about what
Go's `math/bits` source computes, not about a hand-written model of its
documentation. The trust base of those theorems is the evaluator, its pinned
files under GoFips140Lean/Go/ and the Prelude; Phase 0's `XORBytes.result`
is the one declared definition left. It is part of a Phase 0 derivation,
and no theorem rests on it.

**`add64` and `sub64` were redefined as Go's formulas.** Before, they were
written from the documentation (`carry ≤ 1` assumed); they are now Go's
expressions (`sum = x + y + carry`, `carryOut = ((x & y) | ((x | y) & ^sum))
>> 63`, and `diff = x - y - borrow`, `borrowOut = ((^x & y) | (^(x ^ y) &
diff)) >> 63`), so they agree with the source for every carry. This was
checked by comparing every theorem statement before and after (the THEOREMS
list and each statement's text were identical), and by re-proving every
dependent theorem. One approved change to a helper: `sub64_zero_borrow`
carries the hypothesis that the borrow-in is at most 1 (`hb`), because the
borrow of `c - 0 - b` is only `c < b` in that range; it is a helper, not a
published result. Guards (`#guard`) distinguish
old from new: for carry 2 and 3 the old definition and the new one give
different pairs, and the guards pin the new.

**Compiled Go differs for carry-in 2 or 3.** On amd64 and arm64 the Go
compiler replaces `Add64` and `Sub64` with a hardware add-with-carry that
treats any nonzero carry-in or borrow-in as 1. Measured with the default
build: `Add64(0, 0, 2) = (1, 0)` and `Sub64(5, 0, 3) = (4, 0)`; the source
gives `(2, 0)` and `(2, 0)`. Go documents a carry above 1 as undefined, so
neither is wrong, but the theorems are about the source semantics. The model
agrees with compiled Go whenever the carry is 0 or 1, which covers
everything fiat passes.

**How the known answers were generated.** The `Add64`, `Sub64` and `Mul64`
vectors were produced by Go with the intrinsics switched off (so the
source's own code ran), and cross-checked against the default build
wherever the carry is at most 1, where the two agree.

**Mutation result.** On a scratch copy of BitsSrc.lean, the three `mask32`
strings were changed (not by regenerating from mutated pinned text). The
known-answer guards failed (`hi` came out `0xfffffffffffffffc` against the
expected `0xfffffffffffffffe`), and the kernel refused `mul64_run`.

**The gate.** `[declared]` now reports one declared definition, and
`GATE-DECLARED-VIA` is empty: no theorem, `Go.Gate.P256*`, `Go.Gate.P256Eval*`,
`Tests.MeasureP256Mul*`, `Go.Phase1*` and `Go.Gate.Bits*` included, reaches
a declared definition through the constants it uses. The gate's `[declared]`
check still fails only if a theorem's statement names a declared definition.
`GATE-DECLARED-VIA` is a cached transitive closure over `getUsedConstants`,
reported as information.

**Build note.** After a change to a core file (anything under
GoFips140Lean/Go/), a fully parallel `lake build` can exceed 16 GB. On a
smaller machine build the core modules first and then the rest, for example
`lake build GoFips140Lean.Go.Lower && lake build`. This version of lake has no
option for the number of jobs.

### The measurement decision

The evaluator is extended directly; no typed layer was needed (amendment
"evaluating fiat's `p256Mul`, and the decision" above). The measurement
theorems in Tests/MeasureP256Mul.lean now run the translated `p256MulFn` and
`p256CmovznzU64Fn` from `p256Prog`, and the hand-lowered bodies they used
before, with `tools/shallow-go.py --lower` and its `--check` comparison, are
removed. `p256Mul_concrete` and `p256Mul_eval` (with `p256Mul_symbolic`)
are unchanged in statement and still proved. The whole module, the symbolic
`kernel_rfl` theorem included, builds in 11 s, under the 60 s bar for the
symbolic theorem alone; the kernel unfolds the translation of `p256MulFn`
as part of the check.

### Known answers from Go

Tests/FiatKAT.lean holds 272 vectors, 68 per curve, covering every
in-scope function except `<curve>CmovznzU64` and `<curve>Selectznz`, which
the vectors reach through the methods that call them:

| operation | vectors per curve |
|---|---|
| `Add`, `Sub`, `Mul` | 8 each |
| `Square` | 8 |
| `Select` | 8 (4 with `cond = 1`, 4 with `cond = 0`) |
| aliased `e.Mul(e, e)` | 2 |
| aliased `e.Add(e, t)` | 2 |
| `SetOne` | 4 |
| `FromMontgomery`, `ToMontgomery` | 4 each |
| `ToBytes`, `FromBytes` | 4 each |
| round trip `ToMontgomery(FromMontgomery(x)) = x` | 2 |
| round trip `FromBytes(ToBytes(x)) = x` | 2 |

The methods run through `runElement`/`runElementAt`; the plain fiat
functions through `runFiat` (`runFiatLimbs`, `runFiatBytes`), which holds
the output and each input as an array variable (`[n]uint64` or `[N]uint8`)
of the caller's frame and passes pointers to them. The generator calls the
unexported fiat functions directly, from inside the package.

* The eight operands per curve are the field element 0, the limbs 1, the
  field element p − 1, R mod p (`One`), the limbs p − 0x1234 (top limb
  set), and three pseudo-random elements from math/rand seed 1. An operand
  is the Montgomery limbs Go holds in the Element's `x` after it is set up
  through the exported API (SetBytes, or One).
* In every vector the output starts at a value that differs from the
  expected one, so a function that does not write its output fails every
  vector; in a round trip this holds for both calls. The generator refuses
  (`t.Fatalf`) to emit a vector where the two coincide. For the methods,
  aliased ones included, the receiver of non-aliased vector i is operand
  (i + 2) mod 8, an offset for which no vector of any curve coincides.
* Every vector is a `#guard`, evaluated by the compiled interpreter. The 68
  P-256 vectors are checked a second time by the kernel, in
  `p256_kat_kernel` (`decide +kernel`, about 20 s). The P-224, P-384 and
  P-521 vectors are not: they are `#guard` only. The large P-521 bodies (850
  to 1510 statements) are roughly quadratic to reduce in the kernel, and
  P-224 and P-384 are left to the same check as P-521 to keep the build
  short. Tests/FiatKAT.lean elaborates in about 36 s (16 s without the
  kernel theorem).
* Provenance: tools/gen-fiat-kat.sh compiles tools/kat/zz_fiat_kat_gen_test.go
  inside `crypto/internal/fips140/nistec/fiat` in GOROOT, runs it, and
  removes it, as tools/gen-kat.sh does for `subtle`. Before it runs, it
  reads the sha256 pins of the eight fiat files from the header of
  NistecFiatSrc.lean, checks each against the copy in reference/go1.24.7/,
  and refuses unless the GOROOT copies match all eight. The vectors were
  generated with go1.24.13 darwin/arm64, whose eight files are byte-identical
  to the go1.24.7 pins; the file header records the toolchain and the eight
  sha256s.
* A FIPS module package may not hold read-only data with relocations, so
  the generator builds its per-curve descriptions at run time rather than
  as composite literals; the linker refused the literals.

### Build cost

Measured on the development Mac (12 cores, 32 GB), from a clean
`.lake/build`, with lake's default parallelism. Memory is the resident size
of the `lean` processes of this checkout, sampled once a second.

| | before the plain-function vectors and the wider pins | now |
|---|---|---|
| full `lake build` | 137 s | 128 s |
| of which `GoFips140Lean.Phase1.NistecFiatSrc` | 112 s | 103 s |
| peak RSS of one process (`NistecFiatSrc`) | 5.5 GB | 5.5 GB |
| peak RSS of all processes at once | 9.6 GB | 16.4 GB (1 s samples) |
| `lake test` after the build | | 51 s |
| of which Tests/FiatKAT.lean | | 41 s, peak 6.5 GB |

The library build did not grow; the two runs differ by machine noise. The
concurrent figure depends on how many modules run at once, and the two
measurements sampled differently, so the 16.4 GB is an upper reading rather
than a regression. A CI runner with 7 GB of memory would be at risk: a
single process peaks at 5.5 GB in the library build and at 6.5 GB in the
test build, which leaves little headroom even with one job at a time.

### The mutation check

In a working copy, the constant `0xffffffff00000001` in the `p256Mul`
statement `x21, x20 = bits.Mul64(x11, 0xffffffff00000001)` (p256_fiat64.go
line 117) was changed to `0xffffffff00000002`. The normalizer refuses a
pinned file whose sha256 has changed, so the change was made in the three
strings it writes for `p256Mul` in NistecFiatSrc.lean (the byte-exact body,
the normalized body and the parsed text), which is what it would emit for
the changed file. `lake build Tests.FiatKAT` then failed:

* 8 `#guard`s failed: 6 of the 8 `P256Element.Mul` vectors and both aliased
  `e.Mul(e, e)` vectors. The two `Mul` vectors that still passed multiply
  by the field element 0, where the changed constant is multiplied by 0.
* `p256_kat_kernel` was rejected by the kernel.
* `Square`, `Add`, `Sub` and `Select` were unaffected, as expected:
  `p256Square` is a separate function.

The working copy was restored with `git checkout`; the change was never
committed.

### `ConstantTimeCompare` keeps its two fragment rewrites, for now

*Superseded: both rewrites are gone and the function is translated from
source; see "Fixed slices, errors and calls between packages". The text
below is kept as the record of why they existed.*

`ConstantTimeCompare`'s two fragment rewrites, `inline-call` and
`typed-zero`, stay for now, recorded and checked by the AST oracle as
before; removing them moved to the work on the rest of the language, as
an amendment to the gate semantics design records. The function ends in
`return ConstantTimeByteEq(v, 0)`, a call whose result is used, and it
contains a loop. The evaluator refuses calls in expression position, and
whole-function lowering has no loops. The smallest addition that would be
enough is a `return f(args)` statement form whose call passes the callee's
value back, together with typing constants by the function's result type,
or loops in whole-function lowering. What was measured:

* `inline-call` replaces `return ConstantTimeByteEq(v, 0)`. The result of a
  call is not modelled: `GoStmt.call` is a statement, the `Calls`
  interface returns only the state, and `GoExpr` has no call. On the
  original body, `Go.lower` refuses with `call: callee or arity (want
  len(e), min(a, b) or T(e))`, and `Go.lowerFn` refuses the loop first
  (`forCount: a loop (lowerFn does not translate loops)`) and refuses a call
  in expression position as well.
* `typed-zero` replaces `return 0`. Only `Go.lowerFn` types a bare constant
  by the result type; `Go.lower`, which `ConstantTimeCompare`'s translation
  uses, leaves it as `.lit 0`, which the evaluator refuses. And `lowerFn`
  does not translate loops, so it cannot be used for this function.

`tools/oracle-check.sh asts` therefore still compares 323 originals and
skips this one.

## The P-256 gate

Each of the five `P256Element` methods in crypto/internal/fips140/nistec/fiat/p256.go
(go1.24.7), run by the evaluator from the translated program `p256Prog`, is
proved equal to the generic Montgomery and modular arithmetic of
GoFips140Lean/Arith, at P-256 (`p = Curves.p256.p`, `m' = 1`, `R = 2^256`).
The theorems are in GoFips140Lean/Gate/P256.lean, namespace `Go.Gate.P256`.

### The theorems

Equalities, for every limb vector (no `< p` hypothesis) and every receiver:

* `mul_run e a b : runElement p256Prog "P256Element.Mul" e [a, b] = some (montMul p 1 a b)`;
* `square_run`, `add_run`, `sub_run`, with `montSquare p 1 a`, `modAdd p a b`
  and `modSub p a b`;
* `select_run v a b c (hc : c.toUInt64.toNat ≤ 1)`, giving
  `some (modSelect c.toUInt64 b a)`. `Select(a, b, cond)` is
  `p256Selectznz(&v.x, p256Uint1(cond), &b.x, &a.x)`, so the generic select
  takes `b` first: `cond = 1` gives `a` and `cond = 0` gives `b`. For another
  `cond`, fiat's mask mixes the inputs and the result is not `modSelect`; the
  `#guard` in Tests/P256Eval.lean checks that the evaluator equality still
  holds at `cond = 2`, where the result is neither input;
* the aliased calls `e.Mul(e, e)`, `e.Square(e)`, `e.Add(e, t)`, `e.Sub(e, t)`
  and `v.Select(v, b, c)`: `mul_run_alias`, `square_run_alias`,
  `add_run_alias`, `sub_run_alias`, `select_run_alias`. They hold because
  each fiat function reads all its inputs before its first write to the
  output (checked on the generated reference by `tools/shallow-go.py`).

Corollaries, from `Curves.p256.mul_correct` and the others of
GoFips140Lean/Arith/Curves.lean, with the operands below `p`:

* `mul_correct`: there is `r` with the run `= some r`, `val r < val p` and
  `val r * 2^256 % val p = val a * val b % val p`; `square_correct` likewise;
* `add_correct`: `val r = (val a + val b) % val p`;
* `sub_correct`: `val r = (val a + val p - val b) % val p`;
* `select_correct`: `(c = 1 → r = a) ∧ (c = 0 → r = b)`;
* `mul_correct_alias`, `square_correct_alias`, `add_correct_alias`,
  `sub_correct_alias` and `select_correct_alias`: the same statements for the
  aliased calls, with the same hypotheses.

The corollaries are statements about a run that succeeds (`some r`), so a
method that got stuck would not satisfy them. `mul_correct` takes `a < p`
although only `b < p` is used; the generic theorem needs one operand below
`p`.

### What they rest on

* The evaluator (Go/Semantics.lean) and the eight pinned files under
  GoFips140Lean/Go/, whose sha256 the gate checks.
* The Prelude's conversion rules (Go/Prelude.lean).

Nothing declared is under these theorems. `bits.Mul64`, `bits.Add64` and
`bits.Sub64` are the evaluator's built-ins (Go/Bits.lean), and
Gate/Bits.lean proves them equal to the lowered Go source
(`add64_source`, `sub64_source`, `mul64_source`, and the `bits*_source`
forms), so the P-256 results are about what Go's `math/bits` source
computes. The gate's `GATE-DECLARED-VIA` lists no `Go.Gate.P256` theorem, and
`[declared]` is at 1 declared definition (Phase 0's `XORBytes.result`) with
no theorem statement naming one. Those theorems are about Go's source
semantics; see "The `math/bits` built-ins are justified by source" for the
carry-in 2 or 3 difference in compiled Go.

Proofs are kernel-only: the equalities with the evaluator are `kernel_rfl`
(Go/KernelRfl.lean), and the footprint of every theorem is `propext`,
`Classical.choice` and `Quot.sound`.

### What is not proved

* The other curves. P-224, P-384 and P-521 have the generic arithmetic
  (Arith/Curves.lean) and known-answer vectors (Tests/FiatKAT.lean), but no
  evaluator theorem.
* The other methods of `P256Element`, and the other fiat functions
  (`SetOne`, `FromMontgomery`, `ToMontgomery`, `ToBytes`, `FromBytes`) beyond
  their known-answer vectors.
* Constant time. Nothing here says anything about timing.

### How the rows were matched

fiat's `p256Mul` is four unrolled Montgomery rows and a final subtraction.
Each row was matched with the generic `montRow` limb for limb, by rewriting
the generic row to fiat's shape rather than by a case analysis on the
operands (Gate/P256Rows.lean). fiat omits `m := acc₀ * m'` (`m' = 1`) and the
product with P-256's zero limb; the omitted steps are known, so the shortened
carry chain is stated once (`mulRow_p256`). No fallback was needed. The generated reference GoFips140Lean/Phase1/P256Ref.lean
(kept equal to the pinned fiat source by `tools/shallow-go.py --check`) is the
other side of those matches. It is a proof aid, not a trust item: the final
theorems mention only `runElement p256Prog` and the generic functions, so a
generator error can only make a proof fail. Tests/MeasureP256Mul.lean keeps
its own `p256Mul_eval` as the measurement of the standalone fiat function,
alongside the library's `eval_mul` for the method. The row
lemma needs no hypothesis on the accumulator, because a product's high word
is at most `2^64 - 2` and a carry is at most 1, so the sum that fiat writes
with a plain `+` cannot overflow.

### Mutation result

In a scratch copy, the row-0 limb `0xffffffff00000001` was changed to
`0xffffffff00000002`. `row0_eq` then failed at its final `rfl`, and its
spot-check `#guard` failed as well, so the matching is sensitive to the
limbs it matches.

### Non-vacuity

Tests/P256Gate.lean evaluates the right-hand side of each `_run` theorem on
operands of the P-256 vectors of Tests/FiatKAT.lean and requires the limbs
Go itself produced (the generator calls the real fiat code). Distinct and
aliased forms are covered for every method, and both conditions for `Select`.
FiatKAT has aliased vectors only for `Mul` and `Add`; for `Square`, `Sub` and
`Select` the aliased guard uses the distinct vector on the same values, which
is what the aliased theorem says Go computes. Tests/P256Eval.lean holds the
spot-checks of each evaluator equality against the reference.

### Cost

Times are the profiler's "type checking" figure per declaration; see
"Remeasured with the Element methods" for how they were taken.

| theorem | time |
|---|---|
| `p256Mul_concrete` | 4.9 s |
| `p256Mul_eval` | 3.5 s |
| `eval_mul_lit`, `eval_mul_alias_lit` | 3.6 s, 3.5 s |
| `eval_square_lit`, `eval_square_alias_lit` | 3.5 s, 3.5 s |
| `eval_add_lit`, `eval_add_alias_lit` | 0.49 s, 0.49 s |
| `eval_sub_lit`, `eval_sub_alias_lit` | 0.58 s, 0.59 s |
| `eval_select_lit`, `eval_select_alias_lit` | 0.33 s, 0.33 s |

Gate/P256Eval.lean takes 18.8 s at 2.6 GB peak. Gate/P256.lean, which only
rewrites with the equalities, takes 1.6 s. A clean `lake build` took 2 min 26 s
and `lake test` 49 s on the same Mac. Each kernel check is well under the
60 s and 16 GB bounds.

### Warning: a false statement given to `kernel_rfl`

A false evaluator statement given to `kernel_rfl` can use many GB before the
kernel rejects it: 7.4 GB was observed for one. A wrong statement is easy to
write (a swapped operand, a mislabelled condition), so every statement gets a
concrete `#guard` on Go-generated operands first.

## The edwards25519 field and scalar

The edwards25519 field (`Element`, package `edwards25519/field`) and scalar
(`Scalar`, package `edwards25519`) of go1.24.7 run through the evaluator,
from whole-function translations of the pinned files, and agree with
known answers computed by the real Go packages. The design is
docs/design/specs/2026-10-31-phase1-ed25519-field-scalar-design.md, with
its two amendments of 2026-10-31.

### Scope: 42 functions, and four deferred

The cluster is 42 functions of the Phase 1 set: 24 of the field
(fe.go, fe_amd64_noasm.go, fe_arm64_noasm.go and fe_generic.go) and 18 of
the scalar (8 in scalar.go, 10 in scalar_fiat.go). `Element.Pow22523`,
which is outside the set, is translated whole as well, so the field
program has 25 functions and the scalar program 18.

Four field functions are deferred to a later cluster that adds slices and
calls into other packages. They keep their rows in tools/refusals.tsv
(since translated, and their rows removed; see "Fixed slices, errors and
calls between packages"):

* `Element.Equal` and `Element.IsNegative` call `Bytes`, which calls
  `bytes`. The body of `bytes` uses `range` loops, `break`, slice
  expressions (`buf[:]`, `out[:]`), `/` and `%`, and a call into
  `byteorder` (`LEPutUint64`). None of these is in the fragment.
  `Equal` also returns the result of `subtle.ConstantTimeCompare`, a call
  into another package on two byte slices.
* `Element.Absolute` calls `IsNegative`, and `Element.SqrtRatio` calls
  `Equal` and `Absolute`.

Their known answers move with them: none is emitted here for `Equal`,
`IsNegative`, `Absolute` or `SqrtRatio`. `Pow22523`, the callee of the
deferred `SqrtRatio`, stays whole and keeps its known answers; they
exercise loops that make calls, from a nonzero start, up to 99 times.
The scalar's `Equal`, which uses no slice, is in scope and has known
answers.

### The heap, and why it is sound

The evaluator keeps its frames and gains one heap that is never popped
(Go/Value.lean, Go/Semantics.lean). `State.heap` is a list of cells, and
`GoValue.hptr cell path` names a cell and a path into its value. `new(T)`
appends `T`'s zero value and returns an `hptr` to it, so two allocations
are two cells. Reads and writes through an `hptr` follow its path as a
frame pointer's do. An `hptr` may be stored, returned and passed freely.

Frame pointers (`Ptr`) keep every rule they had: no stored frame pointer
(`reqNoPtr`), a frame pointer returned only into a lower frame (`reqRet`),
and an addressed name declared at most once (`addrShadowFree`). The
runElement harness and every P-256 kernel check are unchanged.

Soundness: a heap cell is never freed, and no frame pointer can be stored,
so a stored or returned pointer always names a live location, as Go
guarantees for a value that escapes. One exception lets a call result
bind a frame pointer: `callTo` into a name that is not yet bound declares
it, and that binding may hold a pointer the callee returned. This is what
lets `return v.Multiply(…)` lower to a lifted call followed by a return of
the temporary. It stays sound because the callee's return check bounds the
pointer to a frame at or below the caller and the caller's return check
refuses a pointer into its own frame, so the temporary points strictly
below its own frame and that frame dies first; every route to the heap or
a global goes through the stored-pointer check; returning the temporary
meets the return check again; and the binding happens only when the name
is unbound, which the address-shadowing check counts as a declaration.
Letting an `hptr` overwrite a pointer location compares pointer kinds, not
pointee types, which is sound for well-typed Go input.

Tests/Heap.lean covers distinct cells, a heap pointer that outlives the
call that made it, package variables shared across calls, the refused
frame-pointer stores, and `callTo` with and without a target.

### Package variables

A program's package variables are a separate list of names and
initialisers, so `Program` stays a plain function table and every earlier
table keeps its meaning. `runProgWith globals` allocates each variable in
its own heap cell, in order, records the cell in `State.globals`, and then
runs the program as `runProg` does. `global x` is the pointer to `x`'s
cell. In this cluster every initialiser is a struct literal of constants:
the field program has `feZero` and `feOne` (cells 0 and 1), and the scalar
program has none.

A method must never write through `feZero` or `feOne`, or later calls
would see the change. The known answers check this: `negateTwice`, a
caller written in Edwards25519Prog.lean and not translated, makes two
`Negate` calls in one run (each is `v.Subtract(feZero, a)`), and
`runNegateTwice` checks that both receivers hold Go's answer and that
`feZero` and `feOne` still hold 0 and 1 afterwards.

### Calls that return values, and the lifting rule

`Calls` now returns the callee's value with the caller's state. `call`
discards it; `callTo lhs f args` writes it to `lhs`, resolved before the
call. `Go.lowerProgFn` lifts each call whose value is used, each `new(T)`,
each `&T{…}` and each package variable out of the expression it occurs
in, into a fresh temporary `%tN`, a name Go cannot spell. Lifting goes
strictly left to right and innermost first, so `evalExpr` stays pure and
the calls run in Go's lexical order, which Go specifies for calls. A
function with several results returns them as one struct with fields
`%r0`, `%r1`, …, which a caller's `a, b := f(…)` or `a, b = f(…)` reads
back by position (`mul51` is the one in this cluster).

Go leaves the order of a plain operand read relative to a call in the
same statement unspecified, and gc may read it after the call. So the
lowering refuses a read that lifting would move before a call, unless no
call can change what it reads. The check collects every read the
statements of one surface statement make, other than the first call's
own operands, whenever they hold a call; a constant field is accepted.
For example `v.Sel(&E{a.l0, 0}, v.Sq(a), 0)`, with `Sq` setting
`a.l0 = 99`, passes 99 in gc and would have passed 1 once `&E{a.l0, 0}`
was built where it stands; it is refused. `Go.lowerFn`, which knows no
package, lifts nothing.

Known over-refusals. These shapes are refused, or fail at run time, although
Go gives them one meaning. None is used by a function in this cluster, so they
were left rather than cost another re-pin of Lower.lean; a later cluster that
meets one should relax the rule then.

* A guarded return whose condition makes a call and whose value loads
  through a pointer: refused although safe, because `ifReturn` treats both
  as reads beside the call.
* A statement with a single call and a non-constant `&T{…}` argument, such
  as `x := v.Sel(&E{a.l0, 0}, b, 0)`: refused although safe, because the
  reads before the first call are checked as if a second call could change
  them.
* A field of a call's result, such as `v.Sq(b).l0`: refused although safe,
  because the load is not `stable` beside the call that produces it.
* Copying or reassigning a pointer local, `q := p` or `p = new(E)`: refused
  although safe, because only a pointer set once at its definition is
  tracked.
* A method call on a value receiver whose result is bound, `x := t.Add(…)`,
  with a frame pointer in the result: the lowering accepts it and the
  evaluator refuses it at run time, not by name; the refusal is correct and
  only late.

### Loops that make calls

A counted loop whose body makes a call or writes through a pointer is
allowed only when its bound is a constant and the body never takes the
counter's address (`Analysis.loopBoundSafe`). A write through a pointer
or a call can change any variable without naming it; a constant bound
reads nothing such a write could change, and taking the counter's address
is the only way a pointer to it can arise. This replaced the blanket
refusal of a loop body with a call. `Invert` and `Pow22523` square in
such loops, up to 99 times. Tests/Lower.lean checks that a loop whose
body passes its counter's address to a call is refused, and that the same
loop passing another variable's address is allowed.

### Whole functions for a package

* **The manifest's `whole` key.** A file's `whole` list in
  tools/manifest.toml names the functions translated with their
  signatures, against the package's type and package-level declarations,
  by `Go.lowerProgFn` into `<prefix>Fn`. A whole function is never in
  `translate` and has no refusal row. Each `<prefix>Fn` is checked
  `by decide +kernel`; the dearest, `fiatScalarMulFn`, takes about 2.5 s.
* **`var x = e`.** The grammar has no rule for `var x = e`: both ways of
  adding one parse ambiguously or not at all. The normalizer writes each
  such package variable (one name, no type, one value) as `x := e`, which
  the grammar parses and `Go.pkgOf` reads as the same variable. It is the
  one rewrite of a declaration. go-oracle prints the declarations as a
  `<package>#vars` line, after the package's `#package` line, and checks
  them against go/parser's reading of the pinned files.
* **`split_field_names`.** The `go_typedecl` grammar reads one name per
  field, so a struct field with several names (`lo, hi uint64` in
  `uint128`) is written one field per name. By the Go specification the
  two forms are the same type. go-oracle renders such a field one name per
  field on both sides of its check, so the pinned file and the normalized
  text still have to render the same.
* **`SCOPE_CALLEES`.** `--check-scope` accepts a whole function outside
  the Phase 1 set only if it is named in `SCOPE_CALLEES` in
  tools/normalize-go.py and its name is called in the body of a function
  of the set, in its package, that is either whole itself or has a row in
  tools/refusals.tsv. So a callee is never accepted on the word of a
  caller that is neither translated nor recorded as refused. The set holds
  `Element.Pow22523`, whose one caller is the deferred `SqrtRatio`.
* **The two-way package-declaration check.** go-oracle checks the
  normalized package-level declarations against the pinned files in both
  directions: each declaration in the list must render as the pinned
  file's does, and every pinned `const` or `var` that a whole function's
  body names must be in the list. The second direction trusts the list of
  whole functions (`varusers`) the normalizer passes, so
  `normalize-go.py --selftest` pins that list for both packages: 25 field
  functions, and the scalar's 18 by name. `oracle-check.sh mutation-asts`
  plants a changed literal (`bump-vars`) and a dropped declaration
  (`drop-vars`) and requires go-oracle to refuse each.

### The programs and the harness

GoFips140Lean/Phase1/Edwards25519Prog.lean assembles `edFieldProg` (25
functions) with its package variables `edFieldGlobals`, and `edScalarProg`
(18 functions) with `edScalarGlobals`, which is empty. Methods are keyed
`"Element.Add"` and `"Scalar.Add"`. The harness `runIn` runs one function
the way Go code in the package calls it: the operands are variables of
the caller's frame, each argument is a pointer to one of them or a plain
value, and the package variables are allocated first by `runProgWith`.
`runField` and `runScalar` are the method forms, after `runElementAt`: the
receiver and the operands live in the harness frame, the method gets
pointers to them, it must return the receiver pointer, and the receiver is
read back. `runFieldAt` and `runScalarAt` take the operands' values and,
for the receiver and each argument, the index of the value it points to,
which is how aliased calls are written.

The deepest chain of calls is six long, counting the harness's own call:
`Invert` or `Pow22523` → `Square` → `feSquare` → `feSquareGeneric` →
`carryPropagate` → `carryPropagateGeneric`, and the same through
`Multiply` → `feMul` → `feMulGeneric`. Nothing deeper was found: `Negate`
→ `Subtract` → `carryPropagate` → `carryPropagateGeneric` is four, and the
deepest scalar chain, `MultiplyAdd` → `Add` → `fiatScalarAdd` →
`fiatScalarCmovznzU64`, is four. `#guard`s in Edwards25519Prog.lean
measure it: with fuel 6 `Invert` and `Pow22523` return and with 5 they run
out, and with 4 `MultiplyAdd` returns and with 3 it runs out. `edFuel` is
7, the depth plus one spare level.

### Known answers from Go

Tests/Ed25519KAT.lean holds 250 vectors: 147 for the field and 103 for the
scalar. Aliased vectors count under their method.

| field | vectors | scalar | vectors |
|---|---|---|---|
| `Add` | 10 (2 aliased) | `Add` | 10 (2 aliased) |
| `Subtract` | 12 (4 aliased) | `Subtract` | 8 |
| `Multiply` | 10 (2 aliased) | `Multiply` | 10 (2 aliased) |
| `Negate` | 10 (2 aliased) | `Negate` | 10 (2 aliased) |
| `Square` | 10 (2 aliased) | `Set` | 8 |
| `Invert` | 9 (1 aliased) | `MultiplyAdd` | 12 (4 aliased) |
| `Pow22523` | 8 | `Equal` | 8 (4 equal, 4 not) |
| `Set` | 8 | `NewScalar` | 1 |
| `Zero`, `One` | 3 each | `fiatScalarCmovznzU64` | 4 |
| `Mult32` | 8 | `fiatScalarMul`, `Add`, `Sub` | 3 each |
| `Select` | 8 (4 with each `cond`) | `fiatScalarOpp` | 3 |
| `Swap` | 6 (3 with each `cond`) | `fiatScalarNonzero` | 4 |
| `carryPropagate`, `carryPropagateGeneric` | 3 each | `fiatScalarFromMontgomery`, `ToMontgomery` | 4 each |
| `reduce` | 4 | `fiatScalarToBytes`, `FromBytes` | 4 each |
| `Negate` twice in one run | 2 | | |
| `feMul`, `feMulGeneric`, `feSquare`, `feSquareGeneric` | 3 each | | |
| `mask64Bits` | 2 | | |
| `mul51`, `mul64`, `addMul64`, `shiftRightBy51` | 4 each | | |

* The aliased vectors are `v.Multiply(v, v)`, `v.Square(v)`,
  `v.Add(v, a)`, `v.Subtract(v, a)`, `v.Subtract(a, v)`, `v.Negate(v)` and
  `v.Invert(v)` for the field, and `s.Add(s, a)`, `s.Multiply(s, s)`,
  `s.Negate(s)`, `s.MultiplyAdd(s, s, s)` and `s.MultiplyAdd(x, y, s)`
  (the alias `MultiplyAdd` copies `z` for) for the scalar.
* The field operands are 0, 1, p − 1, every limb 2^51 − 1 (the unreduced
  2^255 − 1, top limb set), and four elements of pseudo-random 51-bit
  limbs from math/rand seed 1, each set limb by limb. `carryPropagate`,
  `carryPropagateGeneric` and `reduce` act on the receiver alone, so they
  start from wide operands: every limb 2^64 − 1, the limbs of p, and
  pseudo-random 64-bit limbs. The scalar operands are 0, 1, l − 1, the
  Montgomery limbs l − 0x1234 (top limb set) and four pseudo-random
  values, each the limbs Go holds in `s` after SetCanonicalBytes.
* In every vector the receiver or output starts at a value that differs
  from the expected one, so a call that does not write it fails; the
  generators refuse (`t.Fatalf`) to emit a vector where the two coincide.
  The one exception is `Swap` with `cond = 0`, which by its specification
  leaves both operands unchanged. The receiver of non-aliased method
  vector i is operand (i + 3) mod 8.
* Every vector is a `#guard`, evaluated by the compiled interpreter. Nine
  are checked a second time by the kernel, in `ed25519_kat_kernel`
  (`decide +kernel`, 5.3 s): field `Select`, `Add`, `Negate`, `Multiply`
  and `Negate` twice in one run, and scalar `Add`, `Multiply`, `Equal` and
  `NewScalar`. Each was measured alone first, between 0.1 s and 3 s. The
  rest are `#guard` only; `Invert` and `Pow22523` square about 250 times
  each (an interpreted run takes about 0.3 s).
* Provenance: tools/gen-ed25519-kat.sh compiles
  tools/kat/zz_ed25519_field_kat_gen_test.go inside
  `crypto/internal/fips140/edwards25519/field` and
  tools/kat/zz_ed25519_scalar_kat_gen_test.go inside
  `crypto/internal/fips140/edwards25519`, in GOROOT, runs them, and removes
  them. Before it runs, it reads the sha256 pins of the six files from the
  headers of Edwards25519FieldSrc.lean and Edwards25519Src.lean, checks
  each against the copy in reference/go1.24.7/, and refuses unless the
  GOROOT copies match all six. Both packages are built with the `purego`
  tag: without it an arm64 build compiles the assembly `carryPropagate`
  (and an amd64 build the assembly `feMul` and `feSquare`) instead of the
  generic files the Lean definitions come from. The vectors were generated
  with go1.24.13 darwin/arm64, whose six files are byte-identical to the
  go1.24.7 pins; the file header records the toolchain, the tag and the six
  sha256s.

### The mutation check

In a scratch copy of the generated field module, outside the checkout,
the package constant `maskLow51Bits` was changed from `(1 << 51) - 1` to
`(1 << 51) - 2` in the parsed declarations, which is what the normalizer
would emit for a changed fe.go. The 25 functions were re-translated against
the changed package and run through the same harness on the 96 `runField`
known answers of Tests/Ed25519KAT.lean:

* 62 of the 96 failed. The first, `v.Add(0, 1)`, gave limbs
  `[0, 0, 0, 0, 0]` where Go gives `[1, 0, 0, 0, 0]`: the changed mask
  clears the low bit in `carryPropagateGeneric`.
* Per method, failed of total: `Add`, `Subtract`, `Negate`, `Square`,
  `Invert` and `Pow22523` 7 of 8 each, `Multiply` 6 of 8, `Mult32` 4 of 8,
  `carryPropagate` and `carryPropagateGeneric` 3 of 3, `reduce` 4 of 4.
* `Set`, `Select`, `Zero` and `One`, which never apply the mask, passed
  all 22 of theirs. The other 12 that passed are vectors whose limbs the
  changed mask leaves alone, such as a product with 0.

The scratch copy was never in the checkout and was not committed.

### Pinned files, and two accepted deviations

`Go/Value.lean`, `Semantics.lean` and `Program.lean` were re-pinned once,
with the evaluator change. `Prelude.lean` and `Bits.lean` did not change.
The design asked for each re-pin once; two files were re-pinned twice, each
time in the same commit as its change and with a history line in
tools/check-axioms.sh, and this is accepted:

* `Go/Analysis.lean`: first with the evaluator change (an arm for each new
  syntax form, so a loop body with `callTo` is still refused), then with
  the lowering (`loopBoundSafe` admits a loop body that calls, under a
  constant bound).
* `Go/Lower.lean`: first with the lowering, then with the fix that checks
  reads made before a lifted call and makes `lowerFn` lift nothing.

`p256_kat_kernel` (Tests/FiatKAT.lean) has its heartbeat limit raised to
400000. The lowering grew its kernel cost by about 3 to 4 %, which left it
at most 1.5 % under the default 200000 (it had been 3 to 6.5 % under), so
tools/gen-fiat-kat.sh now writes the doubled limit, for headroom. Its
statement is unchanged.

### Docstring corrections deferred

One docstring of a pinned file is out of date. It is recorded here and
not fixed, so that the file is not re-pinned again for wording; it is to
be corrected at the next re-pin of its file:

* The package-variable note in Go/Program.lean says an initialiser is
  evaluated in the starting state. It is evaluated in the state as
  allocation has reached it, whose environment is the caller's frame. For
  the struct literals of constants used here this makes no difference.

Three more, all in Go/Semantics.lean, were corrected when that file was
re-pinned for `int8`: the note on the loop rule (it said `loopBoundSafe`
refuses any body that writes through a pointer or makes a call, which
stopped being true when constant bounds were admitted), the `sameKind`
wording (pointers are compared by kind only, not by pointee type), and the
module note on equality (it counted an error among the values Go cannot
compare; Go can, and the evaluator's refusal of two errors is an
over-refusal).

### Build and kernel times

Measured on the development Mac (12 cores, 32 GB), one job at a time.

| | time |
|---|---|
| clean `lake build` (74 jobs, no warnings) | 150.5 s, 5.7 GB peak for one process |
| `lake test` after it | 54.5 s, 7.1 GB peak for one process |
| Tests/Ed25519KAT.lean alone | 15.1 s, 3.0 GB peak |
| of which `ed25519_kat_kernel` | 5.3 s |
| `p256Mul_eval` | 3.66 s |
| `eval_mul_lit` | 3.84 s |
| `add64_source` | 37 ms |

The three re-measured checks are the profiler's "type checking" figure,
taken as in "Remeasured with the Element methods". Before the evaluator
change they were 3.51 s, 3.59 s and 39 ms. `p256Mul_eval` and `add64_source`
are within a few percent of those; `eval_mul_lit` is about 7 % higher. Every
kernel check stays well under 60 s and 16 GB.

## Linked functions

The manifest's `link` key (tools/manifest.toml, `emit_link_fns` in
tools/normalize-go.py) is a deliberate second kind of whole function, beside
`whole`. A link function is translated by `Go.lowerProgFn` in a section of
its own at the end of its module, with its own signature table and `Go.Pkg`,
for a program linked from several packages. It counts as whole for
`--check-scope` and tools/refusals.tsv, so "whole" in those rules means
"whole or link". It exists because a `whole` list on nistec/fiat would make
it a program package, re-emit its existing whole functions through
`emit_prog_fns` (which refuses bodies over 700 statements) and change its
type table; and for the edwards25519 field it keeps `edFieldProg`, its
globals and `ed25519_kat_kernel` unchanged. Packages with a `link_name`
(`subtle`, `byteorder`) are linked under qualified names; fiat and the field
keep unqualified names, and their linked programs (`p256LinkProg` and the
like, `edFieldLinkProg`) guard that every key is distinct and that no type
name is a linked package name. The fiat encoders `Bytes` and `bytes` carry
the one text rewrite among the link functions, `const-len` (a package
constant array length written as its value, checked by `oracle-check.sh
asts` against Go's reading of the pinned file); nothing else is rewritten.

`ConstantTimeCompare` is now one: it is translated from source with no
rewrite, as `subtle.ConstantTimeCompare` calling `subtle.ConstantTimeByteEq`.
`runCompare_eq` gives its result on any heap (with the heap unchanged), for
arrays of fewer than 2^63 bytes,
`compare_derived_eq` keeps its statement, and `compare_derived_spec` states
`constantTimeCompare_spec` over the derived function.

The field's `IsNegative` returns `int(b)` of a byte, which needed a twelfth
conversion, `u8_to_int` (Prelude (A4), probed by tools/goprobe-shift's
check5 on go1.24.13 darwin/arm64), in `convVal`.


## Fixed slices, errors and calls between packages

The evaluator and the lowering gained fixed slices (no `append`), `range`,
`break`, Go's `/` and `%` at every integer type, two-target assignment,
pointer conversions between arrays of identical type, an `error` value, and
programs made of several packages. With them 21 further Phase 1 functions,
and their callees, are translated whole from the pinned go1.24.7 source, and
`ConstantTimeCompare` is translated from source with no rewrite. The design
is docs/design/specs/2026-10-31-phase1-slices-design.md, with its
Amendment 1.

The 21 are the field's `Element.Equal`, `IsNegative`, `Absolute` and
`SqrtRatio`; for each of P-224, P-256, P-384 and P-521, `<c>InvertEndianness`
and `<C>Element.Equal`, `One` and `Set`; and `subtle.ConstantTimeCompare`.
The callees brought in are the field's and each curve's `Bytes` and `bytes`,
and `byteorder.LEPutUint64` of internal/byteorder. Each lowers with no
refusal, checked `by decide +kernel` in its generated module, and their 20
rows are gone from tools/refusals.tsv (`ConstantTimeCompare` had none).

"Whole" carries one text rewrite. The fiat encoders `Bytes` and `bytes` are
translated with `const-len`: a package constant used as an array length is
written as its literal, `[p256ElementLen]byte` as `[32]byte` (the value read
from the pinned file's own `const`), in their heads and bodies. It is
recorded on each `<prefix>Fragment`, and `oracle-check.sh asts` compares
those originals with go/parser's reading of the pinned file, constants
resolved. Nothing else in the targets is rewritten.

### The heap slice, beside the store slice

A slice is the value `GoValue.hslice cell path off len cap`: a window of
`len` elements, starting at element `off`, on the array held in heap cell
`cell` at `path`, which may be re-sliced up to `cap`. Index reads and
writes check `i < len`; slicing checks Go's `0 ≤ a ≤ b ≤ cap`; `len` and
`cap` read the header. `copy(dst, src)` reads all `min(len dst, len src)`
source elements before it writes any, so overlapping operands behave as Go
specifies, and gives the count. `make([]T, k)` with a constant `k` takes a
fresh zeroed cell. An index or bound out of range, and any other fault,
stops evaluation with no result.

**Heap promotion.** Lowering marks each local array that is sliced, whose
address a call receives, or whose address a value holds
(`Analysis.heapArrays`), and declares it with `varDeclHeap`, which
allocates the array in a fresh heap cell and binds the name to a heap
pointer to it. So `Bytes`' `var out [32]byte; return v.bytes(&out)` passes
a heap pointer, and the `out[:]` that `bytes` returns is a slice of a heap
cell that outlives `Bytes`. This is Go's escape analysis made explicit.

**Why it is sound.** A slice is built only from a heap pointer or another
slice (`sliceVal`): slicing through a frame pointer stops evaluation. So if
marking ever missed an array, the run would stop rather than produce a
slice of a frame that can die. Heap cells are never freed, so no slice
dangles. Every access is bounds-checked against `off + len`, within the
array, and nothing grows a slice. Two slices of one cell read and write the
same elements, so aliasing is real, not copied. The evaluator does not tell
heap slices of different element types apart (`sameKind`); lowering keeps
them apart, refusing a `[]uint64` wherever a `[]byte` is wanted (see the
caveat below).

**The store slice stays.** The older byte slice `GoValue.sl`, over
`State.store`, is unchanged with everything that uses it:
`ConstantTimeCopy`, its aliasing proofs and the Phase 0 theorems are stated
over it, and their evaluation and statements did not move. Every new form
uses the heap slice, and so does `ConstantTimeCompare` now that it is
translated from source.

### Errors

`error` is a first-order value, `GoValue.err msg`, with `none` the nil
error. `errors.New(s)` is accepted only for a constant string, and `e ==
nil` and `e != nil` are the only operations. None of the 21 targets returns
an error; the model is there for the byte decoders that come next.

### The new statements and their order rules

* **`break` and `brkIf`.** `break` gives `Flow.broke`; the statement list
  holding the loop absorbs it, so only the innermost loop is left. The
  fragment has no block `if`, so `if c { break }` (as in the field's
  `bytes`) is its own statement, `brkIf c`: it evaluates `c` once, leaves
  the loop if `c` is true and carries on if it is false. A block `if` is not
  needed for these targets: every `if` with a block in them is of exactly
  that shape, and the guarded `return` and `panic` were already statements.
  Lowering emits both only inside a loop; outside one the evaluator treats a
  `break`, and a `brkIf` whose condition is true, as a fault.
* **`store2`**, the two-target assignment `a, b = e1, e2`: both targets are
  resolved and both values evaluated in the state before the statement,
  left to right, and then the targets are written left to right. So
  `v[i], v[len(v)-1-i] = v[len(v)-1-i], v[i]` swaps. Calls in it are lifted
  in Go's order: the targets' index operands, then the values.
* **`forRange`**, `for i, x := range a` and `for i := range s`: the operand is
  evaluated once and its length fixed before the first iteration; ranging
  over an array ranges over a copy of it, as Go does.
* **`copyTo`**, `copy(d, s)` as a statement or `n := copy(d, s)`.
* **`varDeclHeap`**, the promoted array declaration above.

**`list_cons`.** The third `Flow` constructor forced one statement change:
`Go.Fips140.Subtle.Derived.list_cons` writes out `evalStmtList`'s match, and
gained the arm for `broke` (carry on if the statement was a loop, else pass
`broke` up). Its meaning is otherwise identical and it is still proved by
`rfl`. No other theorem statement changed.

### Go's `/` and `%`

`/` and `%` follow Go at every integer type the evaluator has: unsigned, and
signed `int32` and `int` (as `int64`). The signed quotient truncates toward
zero, `x % y` has the sign of `x`, `MinInt / -1` is `MinInt` and `MinInt %
-1` is 0 with no panic, and a zero divisor stops evaluation. These are the
rules Prelude's (A5) states and was probed against, so Prelude did not
change for them. They were brought in because the field's `bytes` divides a
signed `int` (`bitsOffset/8`, `bitsOffset%8`).

### `int(b)` of a byte

The field's `IsNegative` returns `int(v.Bytes()[0] & 1)`, a `uint8`
converted to `int`. That needed a twelfth conversion, `u8_to_int`, a zero
extension, in Prelude (A4) and in `convVal`; tools/goprobe-shift's check5
probes it at 0, 1, 127, 128 and 255.

### The loop-bound rule

A counted loop evaluates its bound once, so the model agrees with Go only
when the body cannot change the bound. `loopBoundSafe` now also admits a
body that calls or writes through a pointer when the bound reads no
location and only names whose address the body never takes, as in
`for i := 0; i < len(v)/2; i++` over a body that writes elements of `v`.
The argument: such a bound is a function of the frame's bindings of its
names; a binding changes only by an assignment that names it, which the
rule refuses (this covers a re-slice `v = v[1:]`), or through a frame
pointer to it, which can arise only from an `&` in the body, also refused;
and a write into a heap cell changes no binding. A literal bound is still
tried first, and a loop whose counter's address is taken is still refused.

### Programs made of several packages

A `GoPackage` is a name, a function table and package variables;
`linkFuncs` and `linkGlobals` qualify every name with its package's
(`subtle.ConstantTimeCompare`, `byteorder.LEPutUint64`) and join them into
one `Program`, and a call into another package is a call by the qualified
name. Linking refuses any qualified function name it would define twice,
including names that meet across the dot.

The targets are linked through the manifest's `link` key ("Linked
functions" above). fiat and the field keep their unqualified names, so the
links that `p256Mul_eval`, `eval_mul_lit` and `ed25519_kat_kernel` rest on
are untouched; `subtle` and `byteorder` are linked under their names. Two
guards close the gap this leaves, since a method call `x.m(…)` is keyed by
the receiver's type name: every key of each linked program is distinct, and
no fiat or field type name is the name of a linked package.

### The byteorder pin

internal/byteorder/byteorder.go is pinned under reference/go1.24.7/ (sha256
c31dade3…, read from the go1.24.7 tag and equal in go1.24.13), and only
`LEPutUint64` is translated. The field's fe.go imports
crypto/internal/fips140deps/byteorder instead, a forwarding package whose
`LEPutUint64(b, v)` is the one call `byteorder.LEPutUint64(b, v)` of
internal/byteorder's. It is skipped, not pinned, and recorded so in
reference/go1.24.7/README.md with its sha256 (0d162e30…); the field's
`byteorder.LEPutUint64` resolves to internal/byteorder's function. Two
packages named `byteorder` would collide in linking. The known-answer
generator checks the forwarding file's sha256 too, since the field
generator calls through it.

### `ConstantTimeCompare` from source

The `inline-call` and `typed-zero` rewrites and the hand-written bridge are
gone. `compareFn` and `byteEqFn` are translated from constant_time.go under
the package name `subtle`, and `compareFn_eq` and `byteEqFn_eq` pin them
(`kernel_rfl`). `runCompare_eq` gives, for any heap and any two cells that
hold byte arrays of fewer than 2^63 bytes each (the same cell included; the
hypotheses `x.size < 2 ^ 63` and `y.size < 2 ^ 63`), the result
`Legacy.constantTimeCompare x y` with the heap unchanged: the "writes
nothing a caller sees" guarantee for every caller. `compare_derived_eq`,
`_of_size` and `_of_ne` keep their statements and follow from it;
`compare_derived_spec` restates `constantTimeCompare_spec` over the derived
function; `compare_alias_heap_eq` and `compare_same` cover one slice passed
twice. Nine theorems about the rewritten parse were removed with it
(`compare_lower_eq`, `compareAst_eq`, `compareDerived_eq_evalStmts`,
`tail_eq`, `loop_eq`, `guard_stmt_eq`, `vardecl_stmt`,
`compare_writes_no_store` and `compare_alias_self`); the first could not be
restated, and `compare_writes_no_store` would be false of the derived body,
whose call the analysis counts as a store write.

### Known answers from Go

Tests/SlicesKAT.lean holds 364 vectors, generated by
tools/gen-slices-kat.sh and run through the harnesses of
GoFips140Lean/Phase1/SliceHarness.lean. A byte slice argument is a window
`a[off:off+len]` on a byte array the harness puts in a heap cell of its own;
after the call every cell is read back, so a write outside the window would
show. An Element operand is a variable of the caller's frame, passed by
pointer. Each harness takes the program it runs as its first argument.
`ConstantTimeCompare` must leave its arrays as they were, and `Bytes`,
`Equal`, `IsNegative` and `Absolute` (its argument) their operands; a run
that changes one gives `none`. The evaluator stops with the same fault for
an index out of range as for an unknown function or an ill-typed argument,
so a panic vector (`lePutUint64Panics`) counts only when a control call of
the same function, on an eight-byte window, returns normally; a guard in
SliceHarness.lean checks that an unknown function is not taken for a
panic.

| function | vectors |
|---|---|
| field `Bytes`, `IsNegative` | 13 each |
| field `Equal` | 33 (13 equal pairs, 13 unequal, 3 non-canonical, 4 aliased) |
| field `Absolute` | 16 (3 aliased) |
| field `SqrtRatio`, both results | 8 |
| `byteorder.LEPutUint64` | 9 (3 that panic) |
| per curve: `Bytes` | 10 |
| per curve: `Equal` | 25 (10 equal, 10 unequal, 2 non-canonical, 3 aliased) |
| per curve: `One`, `Set` | 5, 12 (2 aliased) |
| per curve: `InvertEndianness`, in place | 9 (8 for P-256) |
| `ConstantTimeCompare` | 15 |
| `copy` | 14 |

* **Inputs.** The field operands are those of Tests/Ed25519KAT.lean (0, 1,
  p − 1, every limb 2^51 − 1, four draws from math/rand seed 1) and five
  more: the limbs of p (a non-canonical 0), 18 (what 2^255 − 1 reduces
  to), every limb 2^64 − 1, and 2 and 4, a non-square and a square for
  `SqrtRatio`, which is also run on −1, 0/1, 1/0, 0/0 and pseudo-random
  pairs. The fiat operands are those of Tests/FiatKAT.lean and the limbs p
  and p + 1, set directly: non-canonical forms of 0 and of the limbs 1, so
  `Equal` is tested across encodings. `InvertEndianness` runs at lengths
  0, 1, 2, 31, 32 and the curve's length, on a window inside a longer
  array, on an odd window and on an empty one. `ConstantTimeCompare` runs on
  equal, unequal (first, middle, last byte), different-length and empty
  slices, one slice passed twice, and overlapping windows of one array.
  `copy` runs onto itself, onto overlapping halves both ways, onto disjoint
  halves and into a short destination, on whole arrays and windows.
* **`copy`.** The drivers are small Go functions in
  tools/kat/zz_slices_subtle_kat_gen_test.go. The generator reads their
  text from its own source with go/parser and go/printer and emits it, and
  the Lean side translates that text with `Go.lowerProgFn`, so the function
  run here is translated from the text Go ran.
* **Kernel.** Every vector is a `#guard`. Fifteen, each measured alone
  first (36 ms to 3.3 s), are checked again by the kernel in
  `slices_kat_kernel`: one of `LEPutUint64` and its panic, two of
  `ConstantTimeCompare`, `copyUp`, `copyHalvesUp`, P-256
  `InvertEndianness` on 2 and 32 bytes, P-256 `One`, `Set`, `Bytes` and
  `Equal` (of the limbs p + 1 and 1), and the field's `Bytes`, `IsNegative`
  and `Equal` (of the limbs of p and 0). The theorem takes about 7 s of
  kernel time (6.8 s and 7.3 s in two runs) at the default heartbeat limit;
  the whole file takes about 30 s at 3.4 GB peak. `SqrtRatio` (through `Pow22523`) and the other curves are
  `#guard` only, as in the earlier known-answer files.
* **Call depth.** `#guard`s in SliceHarness.lean measure it: field
  `SqrtRatio` returns with fuel 8 and runs out with 7 (`SqrtRatio` →
  `Absolute` → `IsNegative` → `Bytes` → `bytes` → `reduce` →
  `carryPropagate` → `carryPropagateGeneric`), field `Equal` and
  `IsNegative` with 6 and 5, and fiat `Equal` with 5 and 4 on every curve
  (`Equal` → `Bytes` → `bytes` → `FromMontgomery` → `CmovznzU64`). The
  harnesses use 9 and 6, one spare level each.
* **Provenance.** Three generators are compiled inside
  crypto/internal/fips140/edwards25519/field, nistec/fiat and subtle in
  GOROOT, with `-tags purego`, and removed afterwards. Before they run the
  script checks the sha256 of every file they run against its pin (the Src
  module headers, and reference/go1.24.7/README.md for constant_time.go and
  the forwarding byteorder package), and each pin against the reference copy
  where there is one. The vectors were made with go1.24.13 darwin/arm64,
  whose 15 files are byte-identical to the go1.24.7 pins; the file header
  records them. `tools/gen-slices-kat.sh --check` regenerates into a
  temporary file and fails on any difference. The generators avoid a
  `switch` with many cases, which compiles to a jump table that the linker
  refuses in a FIPS module package (as it refuses a static table of funcs).

### The mutation check

On scratch copies of Tests/SlicesKAT.lean outside the checkout, each
mutated function was translated from changed Go text (or changed in its
translation), put in place of the original in a copy of the program, and
the same vectors were run against that program:

| mutation | vectors on the changed program | failed |
|---|---|---|
| P-256 `bytes`: `p256InvertEndianness(out[:])` → `out[1:]` | 60 | 8, all P-256 `Bytes` |
| field `bytes`: `return out[:]` → `return out[:31]` | 83 | 13, all field `Bytes` |
| `store2` written first (`store p e; store q f`) in each `InvertEndianness` | 243 | 55: `Bytes` 8 per curve, `InvertEndianness` 5 or 6 per curve |
| `LEPutUint64` with its bytes reversed | 92 | 25: `LEPutUint64` 4, field `Bytes` 11, `IsNegative` 3, `Absolute` 4, `SqrtRatio` 3 |

Each mutation fails known answers. The vectors that still pass are ones the
change does not reach or happens to leave alone: a zero element encodes to
zero bytes either way; reversing the eight bytes of 0 or of 2^64 − 1, or a
window of 0 or 1 bytes, changes nothing; the short slices panic either way;
`IsNegative` reads one bit, and so through it do `Absolute` and
`SqrtRatio`, which the change often leaves as it was; and `Equal` compares
two encodings changed in the same way, so it answers as before.
The scratch copies were not committed.

### Pinned files re-pinned in this work

Each re-pin is in the same commit as its change, with a history line in
tools/check-axioms.sh. The design asked for one re-pin per file; Amendment 1
allows the second re-pins of Analysis and Lower, and each of the others was
forced by a target or by soundness:

* With the evaluator:
  * `Value.lean` once (fc7ce3db…): `hslice` and `err`.
  * `Semantics.lean` three times: the slice forms, errors, `break`,
    `forRange`, `store2`, `copy`, `varDeclHeap`, unsigned `/` and `%` and the
    pointer conversion (d3d738ca…); `brkIf`, and the pointer conversion
    narrowed to arrays (d5b91844…); signed `/` and `%` (d8d6c2e5…).
  * `Program.lean` twice: several packages (5f781537…); the refusal of a
    qualified name defined twice (2f813864…).
  * `Analysis.lean` twice: an over-approximating arm for each new form,
    forced by its total matches (3da03e76…); the `brkIf` arms (b14969ef…).
  * `Lower.lean` twice, for the same reason: minimal arms that lower
    nothing new (e183d2d6…); the `brkIf` arm (a73af639…).
* With the lowering: `Lower.lean` (0eaf2526…), the new forms, promotion and
  the package table; `Analysis.lean` (aa47809d…), the loop-bound rule and
  `heapArrays`.
* With the target translations:
  * `Lower.lean` twice: the element read of a single call's result
    (`int(v.Bytes()[0] & 1)`) and named pointer or slice results left
    undeclared in a program (b963c0ec…); every named result checked so none
    can shadow a package variable, and a body that names an undeclared one
    refused (29dbffb9…).
  * `Prelude.lean` once (1272f0f5…): `u8_to_int`.
  * `Semantics.lean` once (fced3f63…): `convVal` applies it.

`Bits.lean` did not change.

### Known over-refusals

These are refused, or stop at run time, although Go gives them a meaning.
None is needed by a target here.

* A method with no parameters and one named result,
  `func (v *T) F() (r *T)`, does not parse: the signature grammar refuses
  it. With a parameter or a second result it parses.
* `make([]T, k)` does not parse from source text, because the grammar does
  not read a type as a call argument; the lowering accepts it when the tree
  is built directly (Tests/Lower.lean does so).
* `cap` of an array is not folded to a constant, as `len` of one is.
* `return nil` for a slice result stops evaluation: `nil` lowers only to the
  nil error.
* An `if` block holding `break` beside other statements, any other `if`
  block, a labelled `break`, and `continue` are refused by name.
* Read by its name, an undeclared named result of pointer or slice type is
  refused as an unknown name before the named-result check; a bare `return`
  of one is refused by the named-result check (both pinned in
  Tests/Lower.lean).

### Caveats

* **Element types of slices.** That a `[]uint64` never reaches a `[]byte`
  slot rests on lowering (`sliceOk`), since the evaluator does not check it.
  For a local defined from a slice without a type, `t := b`, lowering does
  not know the element type and lets it pass; Go's type checker is what
  refuses such source, and every target is Go that type-checks. The
  docstring of `sliceOk` in Go/Lower.lean says "never" without this
  qualification; it is recorded here rather than re-pinning Lower for
  wording.
* **Stale Analysis comment.** Go/Analysis.lean says, at the `.addr` arm of
  `readsStore`, that `&p` reads nothing at `p`. Since `&p` checks that the
  location exists (see "The bound of a taken address" below), it does read
  it. The classification is still sound: whether a location exists cannot
  change under a write (a write keeps array lengths, struct fields and the
  heap's length), so a write between two evaluations of `&p` never changes
  its result. Recorded here rather than re-pinning Analysis for wording.
* **The vendored DSLean change 11** (a `:` inside slice brackets) is opt-in;
  the count in "DSLean changes Phase 1 needed" is corrected to seven Phase 1
  changes, eleven in all.

### Kernel times

The profiler's "type checking" figure for each declaration, taken in a
scratch copy of its file with `set_option profiler true` on that declaration
alone, one job at a time:

| check | before this work | after the translations | now (two runs) |
|---|---|---|---|
| `eval_mul_lit` | 3.84 s | 3.96 s | 4.22 s, 4.32 s |
| `p256Mul_eval` | 3.66 s | 3.87 s | 4.21 s, 4.24 s |
| `add64_source` | 37 ms | 43.6 ms | 45.3 ms, 48.4 ms |
| `slices_kat_kernel` | (new) | (new) | 6.8 s, 7.3 s |
| `p256_kat_kernel`, limit 400000 | passes | passes | passes, limit unchanged |

The last column was taken after the known answers were added, which change
no file these three checks depend on (the evaluator, the lowering and the
programs they run are as they were in the column before), so the rise of
about 7 % is run-to-run variation on the machine; a rise of the same size
was seen once before during the translations and did not reproduce. The
clean `lake build` of the library, one module at a time, took 374 s with no
warnings, and the test modules one at a time 193 s. Every kernel check stays
under 60 s and 16 GB.

## The edwards25519 points

### The front end

The 25 point functions of `reference/go1.24.7/edwards25519/edwards25519.go`
and their helper `checkInitialized` now parse and normalize, so each
reaches lowering; no trusted file changed for this.

* **`checkInitialized` in the manifest.** It is outside the Phase 1 set,
  so `--check-scope` accepts it as a whole callee (`SCOPE_CALLEES` in
  tools/normalize-go.py): it is a link function, and the set functions that
  call it (`Point.Add`, `Subtract`, `Negate`, `Equal`) are link functions
  too. (Before the point functions were translated it was accepted as a
  deferred callee with a refusal line; that rule had no other use and is
  gone.)
* **The variadic head.** `go_sig` reads `x ...T` last in a parameter list
  (and `...*T`, which the scanner does not split, by a rule of its own).
  The head is marked `SSig.variadic` and the group's type is held as `[]T`,
  the type the parameter has in the body. Read without the mark, a variadic
  head means a function taking a slice, and a call of it means something
  other than Go's call, which packs the trailing arguments into a fresh
  slice. Arity does not make that safe: `bindParams` binds a parameter at
  the value's type, so for a variadic `f(xs ...[N]T)` a call `f(a)` would
  bind `xs` to the array `a` and a `range xs` would run over `a`'s
  elements, a wrong value and not a refusal. Only `lowerProgFn` reads the
  mark: `Go.pkgOf` lists the package's variadic functions (`Pkg.variadic`),
  and `lowerProgFn` passes a call's trailing arguments as one slice
  literal, `sliceLit`, which the evaluator builds as a fresh heap array
  (`Lower.callArgsP`); a call with no trailing arguments is refused (Go
  passes `nil`), a call of any other function of the package must have one
  argument per parameter, and another package's variadic function has no
  entry in the package table. `lowerFn` never packs. On that path the guard
  is the normalizer, which refuses to emit a whole or link function whose
  head is variadic or whose body calls a variadic function of its package,
  unless that function is in `VARIADIC_LOWERED`, which names
  `checkInitialized` alone, whose callers are all translated by
  `lowerProgFn` (tools/normalize-go.py; its selftest shows the refusal
  firing for any other). The heads of the point file are
  emitted (`SIG_FILES`) and compared by `oracle-check.sh asts` with
  go/parser's reading, which prints a variadic group as `(variadic T)`.
* **Panic messages as string literals (DSLean change 12).** The guard
  `if c { panic("…") }` used to spell its one message out as atoms, which
  made every word of it a keyword of the `go` category (`slices`, `have`,
  `different`), and a second message would have reserved more words; a
  message that names a local of a body that needs it (scalar.go's
  `panic("NAF digits must fit in int8")` beside a local `digits`) could not
  have been admitted at all. DSLean now has an optional string-literal leaf,
  declared by `(stringCast := f)` and built like the numeral leaf: a parsed
  interpreted string with no backslash elaborates to `f "text"`. The `go`
  category declares it with `Go.Surface.PanicMsg.mk`, a type only the panic
  guard's slot accepts, so a string anywhere else parses and then fails to
  elaborate (`GoExpr` still has no string; Tests/Rejection.lean pins the
  error), and a backslash escape is refused, since Lean's escapes and Go's
  differ. One rule, `"if" c "{" "panic" "(" m ")" "}"`, covers every
  message, no word is reserved, and the subtle and edwards25519 guards parse
  to the same trees as before. The other declaration categories declare no
  string leaf. The guard lowers to the existing `GoStmt.ifPanic`, so no
  `panic` statement is added to the evaluated tree.
* **Already parsed.** The blank range key (`for _, p := range points`),
  `&&` and the empty literal `T{}` parse as they did; lowering refuses the
  first two and an empty struct literal, and the evaluator has no `==` on
  structs and no `&&` yet.
* **Three rewrites of the point file** (`REWRITE_FILES` in
  tools/normalize-go.py), each a rewrite tag, as `const-len` is:
  `field-qual` writes `field.Element` as `Element` (in bodies and type
  declarations; any other selector on `field` is refused); `var-split`
  writes `var a, b, c T` as one declaration per name; and
  `drop-incomparable` removes Point's field `_ incomparable` and the
  declaration `type incomparable [0]func()` from the type declarations.
  `oracle-check.sh asts` compares the rewritten bodies with their originals,
  go-oracle making the same two body rewrites in the original
  (`stripqual`, `splitvars`), as it resolves constants for `const-len`. The
  rewritten type declarations of the point file are emitted in the link
  section of GoFips140Lean/Phase1/Edwards25519Src.lean
  (`edwards25519LinkOwnTypes`), and `oracle-check.sh asts` compares them,
  as the entry `edwards25519#link`, with go/parser's reading of the pinned
  file made with the same two rewrites (`stripqual`, and `dropfield` for
  `drop-incomparable`, which must leave out exactly the type and the
  field).
* **Why dropping `_ incomparable` cannot change a meaning.** The field has
  type `[0]func()`: zero size, no storage, and a blank name that no program
  can read or write. Its one effect in Go is at compile time: it makes Point
  incomparable, so `==` on two Points does not compile. The pinned source
  never compares two Points (it could not), so no evaluated program can
  observe the field's absence.

### The point functions translated whole

The 25 point functions and `checkInitialized` are link functions of
edwards25519.go (the manifest's `link` list), translated by `lowerProgFn`
in the section "Linked functions" of
GoFips140Lean/Phase1/Edwards25519Src.lean, and every refusal line they had
in tools/refusals.tsv is gone. They are linked with the field under
unqualified names (the manifest key `link_with`, `emit_link_with_fns` in
tools/normalize-go.py): the section imports the field's generated module and
reads from it the type declarations and the signatures of the 12 field
methods the bodies call (`Zero`, `One`, `Add`, `Subtract`, `Negate`,
`Invert`, `Set`, `Select`, `Swap`, `Multiply`, `Square`, `Equal`).

* **One list each.** The type table and the declarations the package is
  given as written (`Pkg.withTypes`) are built from one constant,
  `edwards25519LinkTypes`; the signature table and the package from one
  list, `edwards25519LinkSigs`, and a `#guard` holds `Pkg.variadic` to the
  variadic signatures of that list (exactly `checkInitialized`). The
  package moves struct locals to the heap (`Pkg.withHeapStructs`).
* **The program.** `edPointProg` (GoFips140Lean/Phase1/Edwards25519Prog.lean)
  is the 26 functions and `edFieldLinkProg`; `#guard`s check that every key
  is distinct (60), that each point function's key is the one lowering
  derives from its signature, and that no type of the linked set is named
  `byteorder` or `subtle`. Tests/Lower.lean checks that five of the
  generated translations equal the ones it pins by hand.
* **The harness.** `runPoint` and `runPointAt` follow `runField` (receiver
  and operands by index, the receiver read back, the call required to
  return the receiver pointer), but the operands are heap cells 0, 1, …,
  allocated before the package variables, and each argument is `.hptr i
  []`: `checkInitialized`'s slice literal holds heap pointers only, as Go's
  escape analysis would put such an operand on the heap. The deepest chain
  is seven calls (`Point.Add` → `projP1xP1.Add` → `Multiply` → … →
  `carryPropagateGeneric`, and `affineCached.FromP3` through `Invert`);
  `edPointFuel` is eight, and `#guard`s show seven returns and six runs out.

### The package variables

`edwards25519.go` sets `identity`, `generator` and `d` with `SetBytes` on 32
bytes written in the file, and `d2` with `new(field.Element).Add(d, d)`.
`SetBytes` is not translated (it belongs with the decoders), so these
declarations are not translated either:

* **Types.** The link section types each variable `*T` from its initialiser
  `new(T).M(…)`, and the normalizer holds `M`'s head in the pinned files to
  returning `*T` first (`(*T, error)` for `SetBytes`). The declarations are
  kept as text (`edwards25519LinkVarsSrc`).
* **Bytes.** The normalizer copies the 32 bytes of each `SetBytes` from the
  pinned file token by token (`edwards25519LinkIdentityBytes`, `…Generator…`,
  `…DBytes`); none is typed by hand.
* **Values.** tools/gen-points-vars.sh runs a Go test inside the pinned
  package (`-tags purego`, after checking the sha256 of every file the
  initialisers run) and writes the limbs Go's initialisers leave to
  GoFips140Lean/Phase1/PointVars.lean; `--check` regenerates and compares.
  The limbs of `field.Element` are unexported, so the test reads them
  through `unsafe.Pointer` as `[5]uint64`, after checking that reading on
  `One` and `Zero`. `d2` is not generated: Edwards25519Prog.lean evaluates
  its initialiser, `return new(Element).Add(d, d)` translated in the link
  section's package as the body of a function written there, `initD2`.
* **Checks** (Tests/PointVars.lean, translated functions only): `Element.Bytes`
  of `d` is `d`'s bytes; `d2` is `initD2`'s result and what `Element.Add`
  gives on `d` and `d`; `identity`'s coordinates encode as 0, 1, 1, 0, and
  its encoding is its bytes; `generator`'s encoding is its bytes. The
  encoding is `Point.bytes`'s: y/z with the sign of x/z in bit 255, by
  `Invert`, `Multiply`, `Bytes` and `IsNegative`. Go leaves `identity`'s x
  and t as the limbs of 2^255 - 19, 0 but not reduced, so its coordinates
  are compared by their encodings. For both points the extended-coordinates
  relation X·Y = Z·T and the curve equation -X² + Y² = Z² + d·T² hold, by
  `Multiply`, `Square`, `Add`, `Subtract` and `Bytes`. And the limbs: every
  limb of `d`, `identity` and `generator` is below 2^51, and the integer the
  limbs spell is below p for every element but `identity`'s x and t, where
  it is exactly p.
* **The kernel.** `point_vars_kernel` checks the four facts by `decide
  +kernel`, except that it does not run `Invert`: reducing `Invert` (about
  265 field operations) in the kernel passed 16 GB in under five minutes
  and was stopped. For each point it takes the inverse of z that `Invert`
  returns as given, checks that it is the inverse (z·w encodes as 1, by
  `Multiply` and `Bytes`), and encodes with it; that `Invert` returns
  exactly that value is a `#guard`, run by the interpreter. A field element
  has one inverse, so the kernel's encoding is y/z with the sign of x/z.
* **Why the checks pin the values.** A field element has one encoding, so
  `Bytes` fixes `d` and `identity`'s coordinates. A point's encoding alone
  fixes only y/z and the sign of x/z: it is the curve equation (with z ≠ 0,
  which the inverse check shows) that fixes (x/z)², and so x/z, and the
  relation X·Y = Z·T that fixes T/Z. Without those two checks, wrong x or t
  limbs for `generator` would pass. These are ratios, but the coordinates
  themselves are fixed as well: the inverse of z the checks use is the
  literal 1, and z·1 encoding as 1 gives z = 1, so x, y and t are x/z, y/z
  and T/Z themselves. For the limbs: a field value has one limb vector
  with limbs below 2^51 spelling an integer below p, and 0 has one more,
  spelling p; so the limb checks fix the limbs the program runs on, not
  only their values. (The bounds are checked on these constants;
  no claim is made here about the form Go's `SetBytes` gives in general.)
* **What is assumed.** That Go's `SetBytes` returns the element or point
  whose encoding is its input: the round trip Go's own tests check. If it
  did not, the program would still run on the values Go computes, since the
  limbs are Go's own; only their tie to the bytes written in the source
  would be lost.

### The evaluator and the lowering for the points

* **The struct model.** A struct is `GoValue.strct`, its fields in
  declaration order; a `Point` is a struct of four `Element` structs, each
  a struct of five `uint64` limbs. No value form was added. A nested place
  (`&p.x`, `v.X` as a receiver, `&v.YplusX`, `p.x.l0`) lowers to a pointer
  with a longer path, `hptr c [x]` for a heap cell, followed through the
  package's type declarations as written (`Pkg.decls`, `splace`); the
  field's declared type keys a method called on it (`v.X.Multiply(…)` is
  `Element.Multiply`) and must resolve to the type table's. `*v = *u` lowers
  to a store of the dereferenced place, and the evaluator's `copyVal` gives
  Go's value semantics: after it the two share no storage (a guard in
  Tests/Point.lean writes to `u` after the copy and reads `v` unchanged),
  and `*v = *v` leaves the value as it was. `new(T)` and `T{}` are the zero
  value of `T` (`zeroLit`: every field `T(0)`, nested structs, the nil
  error; a struct with an array, pointer or slice field is refused), and
  `x := T{}` is `var x T`.
* **Heap promotion of structs, per package.** In a package built with
  `Pkg.withHeapStructs` (`heapStructs`), every local struct or array whose
  address is taken, or on which a pointer-receiver method is called, is
  declared with `varDeclHeap`: `var invZ Element; invZ.Invert(&p.z)`,
  `Point.Equal`'s `t1` … `t4`, the locals of the `projP1xP1` methods, and
  `tmp := Point{}; tmp.M()`. `Analysis.heapArrays` now names the root of
  every address a statement takes (in conditions, place operands and loop
  operands too), and a local whose address is taken but which no `var`
  declares as a struct or array (a `:=` copy of one, or a struct parameter)
  is refused rather than left in the frame. The point package asks for it;
  the field package does not, so the field's lowering is unchanged: a
  dump of every library constant of type `GoFunc` or `List GoStmt` (178)
  hashed the same before and after. The field functions still pass a frame
  pointer to a struct local (`&t0`) to a callee, which the evaluator already
  allows soundly: a frame pointer may be a call argument and is never stored
  in a heap cell, so it cannot outlive its frame or be read after a write
  it does not see. The point package needs the heap because a pointer it
  passes on can reach `checkInitialized`'s slice, which holds heap pointers
  only.
* **Equality and the comparable-type rule.** `==` and `!=` on arrays,
  structs and pointers (`eqComparable`): element by element, field by field
  (same names in the same order), pointers by location. A slice, or an
  array or struct holding one, is not comparable in Go, and comparing one is
  a refusal, never `false`. An error compared with anything but `nil` is
  refused too, although interface values such as `error` are comparable in
  Go: that refusal is an over-refusal (listed below). Lowering refuses `==`
  when an operand's known type holds a slice, unless the other side is
  `nil` (`cmpOk`).
  `checkInitialized`'s `p.x == (Element{})` compares two `Element` structs.
  Pointers to two distinct variables of zero size compare false, one of the
  answers Go allows.
* **`&&` evaluates both operands.** It is `GoBinOp.and` on two bools, both
  operands evaluated. `evalExpr` has no side effects, so this differs from
  Go's short circuit only when the right operand would stop evaluation and
  the left one is false: the evaluator then stops instead of answering
  `false`, a refusal and never a wrong value. Lowering refuses a call lifted
  out of the right operand of `&&`, which Go might not run.
* **`panic`.** No statement was added: `if c { panic("…") }` is the
  existing `GoStmt.ifPanic`, and a true condition stops the run with
  `GoPanic.msg`, carrying the message. The evaluator gives `.msg` for a
  `panic` of the source and for nothing else, so a harness can tell a Go
  panic from a fault of the fragment or a run out of fuel.
* **`checkInitialized`'s slice.** `lowerProgFn` passes the trailing
  arguments of a call of a variadic function of the package as one slice
  literal, `sliceLit T [p, q]`. Call lifting evaluates the arguments left to
  right before the call; the evaluator builds the literal as a new heap
  cell holding the array and passes a slice of all of it, so each call has
  a slice of its own. The literal refuses a frame pointer as an element,
  no elements, and elements of mixed kinds. A call with no trailing
  arguments is refused (Go passes `nil`), any other call of a package
  function must have one argument per parameter, and another package's
  variadic function has no package-table entry. Tests/Lower.lean runs a
  counter package: `see(f(), g())` gives 1233, `see(g(), f())` 2133, and
  `see(f()); see(g())` 1323 with two slice cells. Only `lowerProgFn` packs
  (see "The variadic head" above for `VARIADIC_LOWERED`).
* **The `link_with` key.** The manifest key that links a file's link
  functions with another package's whole and link functions under
  unqualified names, as the fiat and field ones are linked within their
  own packages. `tools/manifest.py` accepts it only beside `link`, and not
  with `link_name` or `link_imports`; the normalizer refuses it for an
  unknown package or one that has a `link_name`.

### Pinned files re-pinned for the points

Three trusted files were re-pinned, once each, all in one commit with a
history line each in tools/check-axioms.sh:

* `Semantics.lean` (5b5d6b77…): `==` and `!=` on arrays, structs and
  pointers, refused on a value that is not comparable; `&&` on two bools;
  the slice literal `sliceLit`, evaluated only as a whole right-hand side.
  Each needed by `checkInitialized` (`p.x == (Element{}) && …`, and its
  variadic call). Every result that was a value is unchanged.
* `Analysis.lean` (587caccb…): arms for `sliceLit`, forced by the total
  matches over `GoExpr`; `heapArrays` names the root of every address a
  statement takes, for the struct promotion.
* `Lower.lean` (facb452e…): the places through the type declarations,
  `T{}`, the comparable check on `==`, `&&` with no call lifted from its
  right operand, a blank range key, the variadic packing and the arity
  check, and the struct promotion under `Pkg.heapStructs`. Every function
  lowered before lowers to the same tree.

`Value.lean`, `Program.lean`, `Prelude.lean` and `Bits.lean` did not change,
and nothing trusted changed after that commit.

### Known answers from Go for the points

Tests/PointsKAT.lean holds 147 vectors, generated by tools/gen-points-kat.sh
from tools/kat/zz_points_kat_gen_test.go, which runs inside the pinned
package crypto/internal/fips140/edwards25519 (`-tags purego`, after the same
sha256 checks as tools/gen-points-vars.sh) and builds every operand and
computes every expected value with the package's own code. Every one of the
25 targets and `checkInitialized` is covered.

| function | vectors |
|---|---|
| `NewIdentityPoint`, `NewGeneratorPoint` | 1 each |
| `projP2.Zero`, `projCached.Zero`, `affineCached.Zero` | 2 each |
| `Point.Set` | 5 (1 aliased) |
| `projP2.FromP1xP1`, `projP2.FromP3`, `Point.fromP1xP1`, `Point.fromP2`, `projP1xP1.Double` | 3 each |
| `projCached.FromP3`, `affineCached.FromP3` | 4 each |
| `Point.Add`, `Point.Subtract` | 18 each (4 aliased, 4 that panic) |
| `projP1xP1.Add`, `Sub`, `AddAffine`, `SubAffine` | 5 each |
| `Point.Negate` | 8 (1 aliased, 3 that panic) |
| `Point.Equal` | 14 (1 aliased, 4 that panic) |
| `projCached.Select`, `affineCached.Select` | 7 each (5 aliased) |
| `projCached.CondNeg`, `affineCached.CondNeg` | 5 each |
| `checkInitialized` | 9 (3 that panic) |

* **Inputs.** The identity as the package variable holds it (x and t the
  limbs of p) and with zero limbs in x and t; the generator and its
  multiples 2 to 8, each as `Add` leaves it; −G and −3G; 3G as `5G − 2G`;
  G and 5G with every coordinate multiplied by a nonzero field element
  (another Z), for `Equal` across representations; a point added to itself
  and to its negation; the cached, affine, projP2 and projP1xP1 forms of
  these, and the zero value of each type as a receiver. Every receiver is
  aliased with each same-typed operand: `v.Add(v, v)`, `v.Add(v, q)`,
  `v.Add(p, v)`, `v.Add(p, p)` and the same for `Subtract`, `v.Negate(v)`,
  `v.Set(v)`, `v.Equal(v)`, and `Select` with `v` as `a`, as `b` and as
  both; `CondNeg` is aliased by its form. (`v.fromP1xP1(p)` with
  overlapping storage cannot be written: `Point` and `projP1xP1` are
  distinct types.) `Select` and `CondNeg` run with conditions 0 and 1. The
  uninitialized points are the zero value and a point with x and y zero but
  z and t one, passed to `Add`, `Subtract`, `Negate`, `Equal` and
  `checkInitialized`, where Go panics; a point with x one and y zero is
  initialized to `checkInitialized`.
* **The harnesses** (GoFips140Lean/Phase1/PointHarness.lean) take the
  program they run, and run it as `runPointIn` does: the operands are heap
  cells, since a pointer that reaches `checkInitialized`'s slice literal
  must be a heap pointer. A vector names its operands, the operand each
  pointer argument points to, and the value of every operand after the
  call as Go left it, so the operands Go leaves unchanged are checked
  unchanged. The harness also requires the receiver pointer back from a
  method that returns it, and the package variables left as they were. A
  panic counts only when the run stops with `GoPanic.msg` (a `panic` of the
  source, not a fault and not a run out of fuel), its message is the one Go
  gave, and a control call, the same call with every uninitialized operand
  replaced by an initialized one, returns normally. `checkInitialized` is
  also called directly, with the slice built as a Go call builds it.
  `#guard`s in the harness file show that a control that panics too, an
  unknown function and a run out of fuel are not taken for a panic.
* **Kernel.** Every vector is a `#guard`. Twenty-four are checked again by
  the kernel in `points_kat_kernel`: one or two of each target but
  `Point.Subtract`, the `projP1xP1` methods other than `AddAffine` and
  `Double`, `projP2.FromP1xP1`, `Point.fromP1xP1` and `affineCached.FromP3`,
  with one panic of `Negate` and one of `checkInitialized`. Measured alone
  first, three vectors took 1.2 s of kernel time; each vector alone took
  0.5 s (constructors, `Zero`, `Set`) to 6.5 s (`Point.Add`, `Equal`), and
  all 34 first tried together passed 15 GB, so the subset was cut to stay
  under 30 s and 8 GB at the default heartbeat limit (times below).
  **Nothing in the kernel runs `Element.Invert`.** One `Invert` under
  `decide +kernel` passes 16 GB, so `affineCached.FromP3`, the one target
  that calls it, is `#guard` only; the affine operands of the other vectors
  are literals from Go, so those vectors do not run it. This is checked: a
  `#guard` before the theorem runs each of its vectors on the program with
  `Element.Invert` taken out (`withoutInvert`, PointHarness.lean), where a
  run that reaches it stops, and each still holds; PointHarness.lean shows
  that `affineCached.FromP3` does stop there. `point_vars_kernel` avoids
  `Invert` differently, by taking the inverse of z as given and checking
  that it is one (see "The package variables" above).
* **Call depth.** `edPointFuel` was eight; `Point.Add` and
  `affineCached.FromP3` need seven, measured in Edwards25519Prog.lean. It
  is nine since the lookup tables (see "The linked set" below).

### The planted bugs

tools/points-mutations.sh plants each bug in the translated function's
body as the normalizer wrote it (`<prefix>Surface`), translates the changed
body with the same signature and tables, puts it in a scratch copy of
`edPointProg` in a temporary directory, and runs the vectors of the bug's
own set on that copy with the same harnesses: the 147 point vectors for a
point bug, and since the lookup tables the 99 table vectors for a table
bug (see "The planted bugs for the tables"). It first runs all 246 on the
unchanged program, where all must pass, and checks that each changed body
translates to a different function under the same key. It fails unless
every bug is caught. It takes about 8 min 30 s, nearly all of it the table
vectors that invert.

| bug | vectors that fail |
|---|---|
| `projP1xP1.Add`: `ZZ2.Add(&ZZ2, &ZZ2)` moved after `v.Z.Add` | 19: `Point.Add` 14, `projP1xP1.Add` 5 |
| `projP1xP1.Sub`: `q.YminusX` and `q.YplusX` back in `Add`'s order | 16: `Point.Subtract` 12, `projP1xP1.Sub` 4 |
| `Point.Set`: `*v = *u` replaced by `v.x = u.x; v.y = u.y` | 6: `Point.Set` 4, `NewIdentityPoint` 1, `NewGeneratorPoint` 1 |
| `checkInitialized` testing only `p.x` | 7: `Point.Add` 2, `Point.Subtract` 2, `Point.Negate` 1, `Point.Equal` 1, `checkInitialized` 1 |

The vectors that still pass are those the bug does not reach: the panics
stop before the changed code; subtracting the identity, whose cached form
has YplusX = YminusX, is the same either way round; `v.Set(v)` copies
nothing that differs; and a point with x zero and y nonzero (the identity
with zero limbs in x, the one input that tells the two tests apart) occurs
only in those seven vectors.

### Over-refusals found for the points

None is needed by a target. Each stops or is refused where Go gives a
meaning:

* `==` or `!=` between two errors, or between an error and anything but
  `nil`, stops: interface values are comparable in Go, but the evaluator
  compares an error only with `nil`.

* A pointer to a frame variable as an element of the slice literal: a call
  `checkInitialized(&x)` with `x` a local the analysis does not promote
  stops at run time. Go's escape analysis moves such a variable to the heap;
  here the harnesses put the operands on the heap.
* A method called on a `:=` copy of a struct, or on a struct parameter,
  is refused under `Pkg.heapStructs` (Go takes its address in place).
* A variadic call with no trailing arguments (Go passes `nil`), and a call
  of another package's variadic function.
* A call in the right operand of `&&`; and `&&` whose right operand would
  stop while the left one is false stops instead of giving `false`.
* `T{}` for a struct with an array, pointer or slice field.

Also, though neither is a refusal: two pointers to distinct zero-size
variables compare false, an answer Go allows; and `Point.Bytes`,
`Point.SetBytes` and the package variables' initialisers are out of scope
(they belong with the decoders), the variables' values coming from Go and
being checked. The slice literal checks its elements' kinds, not the
pointee types of pointers; lowering types the elements from the Go source.

### Kernel times and memory

The profiler's "type checking" figure, in a scratch copy of the file with
the declaration alone, two runs, one job at a time:

| check | before the points | now |
|---|---|---|
| `eval_mul_lit` | 3.99 s | 3.98 s, 3.94 s |
| `p256Mul_eval` | 3.97 s | 3.91 s, 3.94 s |
| `add64_source` | 45.5 ms | 44.8 ms, 45.8 ms |
| `point_vars_kernel` | (new) | 18.7 s, 19.0 s; the whole `lean` process 6.49 GB |

With the known answers added (two runs each; for the two kernel theorems,
the whole `lean` process's peak memory as well):

| check | now |
|---|---|
| `eval_mul_lit` | 3.98 s, 3.99 s |
| `p256Mul_eval` | 3.92 s, 3.89 s |
| `add64_source` | 46.4 ms, 45.5 ms |
| `point_vars_kernel` | 18.8 s, 18.9 s; 6.49 GB |
| `points_kat_kernel` | 20.4 s, 20.4 s; 6.87 GB |

`points_kat_kernel` runs at the default heartbeat limit. `p256_kat_kernel`
keeps its limit of 400000 heartbeats. Built one module at a time,
Tests/PointsKAT.lean takes 28 s.

## The edwards25519 lookup tables

### The front end

The six table functions of `reference/go1.24.7/edwards25519/tables.go` in
the Phase 1 set (`projLookupTable.FromP3`, `affineLookupTable.FromP3`, and
`FromP3` and `SelectInto` of `nafLookupTable5` and `nafLookupTable8`) and
the four table types parse and normalize, so each reaches lowering; no
trusted file changed for this.

* **Already parsed.** The bodies were already emitted and parsed, with no
  rewrite: `v.points[i+1].FromP3(tmpP3.fromP1xP1(tmpP1xP1.Add(q,
  &v.points[i])))` (`AddAffine` for the affine tables, and `&q2` in place
  of `q` for the two NAF tables, `q2` being `2·q`) and
  `*dest = v.points[x/2]` parse as they are. So do the
  `int8` forms of the two selectors outside the set (`x >> 7`,
  `uint8((x + xmask) ^ xmask)`, `int8(-128)`, `var y int8`), which are
  among the oracle fixtures now. Tests/Table.lean gives each tree.
* **`int8` in the surface tree.** A type named `int8` is
  `SType.basic "int8"`, as for the other predeclared integer names
  (`basicTypeNames`), and go-oracle prints it so. A conversion `int8(e)` is
  a call of the name `int8`, as go/parser reads it. `GoType` had no `int8`
  at first, so lowering refused the type by name (`Lower.resolve`, "want
  one of the seven basic types"), and with it the signature table of any
  set holding a `SelectInto` head. `GoType.int8` now exists and lowering
  takes `int8` as its eighth basic type (see "`int8`" below).
* **The heads.** The table file is in `SIG_FILES` (tools/normalize-go.py)
  beside the point file, so its six heads are emitted
  (`<prefix>SigSrc`, `<prefix>Sig`) and compared by `oracle-check.sh asts`
  with go/parser's reading of the pinned file.
* **The table types, ahead of linking.** A file of `SIG_FILES` with no link
  function has its type declarations emitted too (`pending_type_files`),
  as a separate constant and package entry (`#<stem>`) checked by go-oracle
  against the pinned file as it is. The table types went this way until the
  table functions became link functions; they are now the link section's
  (`edwards25519LinkOwnTypes`), and `edwards25519TablesTypes` and the entry
  `edwards25519#tables` are gone (see "The linked set").

### The linked set

The six table functions are link functions of the edwards25519 point set
(`link` and `link_with = ["edwards25519/field"]` on tables.go in
tools/manifest.toml), translated whole by `Go.lowerProgFn` at the end of
GoFips140Lean/Phase1/Edwards25519Src.lean, each with its lowering-success
proof checked `by decide +kernel`; their `refusals.tsv` rows are gone.

* **The table types.** With link functions, tables.go's four type
  declarations are among the link files' own, `edwards25519LinkOwnTypes`
  (after the point file's five), so the one list `edwards25519LinkTypes`
  gives the type table and the package's declarations, as for the points.
  `edwards25519TablesTypes` and the entry `edwards25519#tables` are gone;
  the `#link` entry of `--fragments` lists both pinned files.
* **One set of rewrites per entry.** go-oracle reads every file of an
  entry with the entry's rewrites (the point file's `field-qual` and
  `drop-incomparable`). tables.go has no rewrite, so the normalizer
  (`link_files_rewrite`) refuses the entry unless those rewrites change
  nothing in it: no `field.` qualifier and no declaration of `Point` or
  `incomparable`, alone (`type Point …`) or in a group (`type ( … )`,
  read by `declared_type_names`). A change it missed would still make
  go-oracle's rendering differ from the normalized text, which is the
  check: the normalizer builds the table file's part without the rewrites,
  go-oracle's side with them. `oracle-check.sh mutation-asts` shows it
  (its ninth mutation, `bump-link-types`, changes `[64]affineCached` in
  the table file's last declaration, and go-oracle must refuse it).
* **The program.** `edTableFns` (GoFips140Lean/Phase1/Edwards25519Prog.lean)
  holds the six, keyed by receiver type; `edPointProg` is
  `edPointFns ++ edFieldLinkProg ++ edTableFns`, the tables last so that
  every function the point functions call is found where it was. A guard
  holds the six keys to the next six entries of `edwards25519LinkSigs`.
* **Fuel.** A table's `FromP3` is one call deeper than the deepest point
  function: `nafLookupTable5.FromP3` → `Point.Add` → … and
  `affineLookupTable.FromP3` → `affineCached.FromP3` → `Invert` → … are
  eight with the harness's call. `edPointFuel` is now nine (eight plus a
  spare level); guards measure that eight returns and seven runs out.
* **`runPointVoid`** runs a method that returns nothing (every table
  method) with heap operands and gives every operand's value after it.

### `int8`

* **Type and value.** `GoType.int8` (Syntax.lean) and `GoValue.i8 (v :
  Int8)` (Value.lean). Prelude names `int8 := Int8` and ten conversions,
  twenty-two in all: out of `int8`, sign extension then reinterpretation
  (`i8_to_u8`, `i8_to_u32`, `i8_to_u64`, `i8_to_i32`, `i8_to_int`); into
  `int8`, the low eight bits reinterpreted (`u8_to_i8`, `u32_to_i8`,
  `u64_to_i8`, `i32_to_i8`, `int_to_i8`). `int8(x)` of an `int8` is the
  identity.
* **The rules** (Semantics.lean, the record `i8Ops` and an `.i8` arm in
  each operation):
  - `+ - * & | ^ &^` wrap modulo 2^8;
  - `/` and `%` truncate toward zero, `-128 / -1 = -128` and
    `-128 % -1 = 0`; a zero divisor stops the run (Go panics);
  - `<<` and `>>` take an unsigned count (a negative `int8` count stops);
    `<<` gives 0 from a count of 8 on, and `>>` is arithmetic, giving 0 or
    -1 from a count of 8 on (`-5 >> 7 = -1`);
  - `== != < <= > >=`, unary `-` and `^`, `min`, the zero value;
  - an `int8` index is converted to `int` and bounds-checked, so a negative
    or too large index stops: `t[x/2]` reads element 0 for x = -1, 0 and 1
    and stops for x = -2, -3 and -128;
  - an untyped constant becomes an `int8` only if it is below 2^7
    (`coerceLit`).
  `int8` meets no other integer type in an operation (`int8 + uint8`
  stops), as Go refuses the mix.
* **The probe.** tools/goprobe-shift `check6` prints 573 lines: every
  operator at all pairs of -128, -1, 0, 1 and 127 (`/` and `%` at the
  nonzero divisors), shifts by 0, 1, 7, 8, 9, 63, 64, 255 and 2^63 and by
  an `int8` count, and the conversions both ways at boundary values
  (`int8(int(200)) = -56`, `uint8(int8(-1)) = 255`,
  `int8(int32(-129)) = 127`). Tests/Int8.lean has one `#guard` per line,
  each after the probe line as a comment, all operands variables as in the
  probe, and 22 guards the probe cannot print (division by zero, constants
  that do not fit, mixed types, the index rule). Every line agrees. The
  probe ran on go1.24.13 darwin/arm64 only: `int8` arithmetic and
  conversions do not depend on the target in Go, but no linux/amd64 run is
  claimed.
* **Constants that do not fit.** Lowering refuses a constant out of range
  where it types the constant: `var y int8 = 200`, `return 200` from a
  function returning `int8`, a struct field or a call argument ("the
  constant 200 is out of range for its type"). Elsewhere, `int8(200)` and
  `x + 200` with `x int8`, lowering keeps the constant as written and the
  evaluator stops when it reaches it (Tests/Rejection.lean,
  `GoTest.Int8Refusals`), as it already did for `uint8(300)`. So no
  constant is ever wrapped. A constant in code that never runs lowers and
  is never refused, though Go's compiler refuses the program: the
  embedding accepts it, but gives no value Go would not.

### The lowering for the tables

Lower.lean gained two forms, and was re-pinned for them once:

* `int8` as a basic type (`basicType?`, `isIntType`, `litFits` with
  n < 2^7, `stypeOf`, `zeroLit`).
* A value read of an element of a field or of an element
  (`v.points[x/2]`, `a[i][j]`): a load of the place `splace` gives the
  operand, then the element, as `splace` takes an index (a pointer to an
  array, an array, or in a program a slice). It was refused before ("want
  a name").

The rest was already lowered:

* `*dest = v.points[x/2]` is the existing whole-struct store through a
  pointer, with an `int8` index.
* A method call on an element of an array field (`v.points[i+1].FromP3(…)`)
  and `&v.points[i]` as an argument are `hptr` places with a field step and
  an index step, the index evaluated once. As built, the bound was checked
  when the element was read or written through the pointer, not when the
  address was formed; every target reads or writes through each such
  pointer (`FromP3` writes through the receiver, `Add` and `AddAffine` read
  through `&v.points[i]`), so each run stopped where Go panics. An address
  formed out of range and never used gave a result where Go panics, though
  no target has the form. That is fixed: the bound is now also checked when
  the address is taken (see "The bound of a taken address" below).
* The nested chain `v.points[i+1].FromP3(tmpP3.fromP1xP1(
  tmpP1xP1.Add(q, &v.points[i])))` uses the existing call lifting,
  innermost first, as Go calls them.
* `tmpP3`, `tmpP1xP1` and `q2` have methods called on them and are
  promoted to the heap by the existing per-package rule; none is passed as
  a frame pointer (Tests/Lower.lean, `Tables`).
* The loops `i < 7` and `i < 63` are the existing counted loop.

Tests/Lower.lean has `nafLookupTable5SelectInto_lower_eq` and
`projLookupTableFromP3_lower_eq` (`decide +kernel`) from the real bodies,
and a `#guard` tying each emitted function to this package's lowering.

**The order of a call statement.** Go fixes the order of the calls in a
statement, not when the other operands are evaluated relative to them. The
embedding accepts an operand read beside a call only when every order Go
permits gives the same result; this is the existing order check of the
lowering, which needed no change. Every operand read of a statement that
lifts a call, other than the first call's own arguments (the outer
receiver `&v.points[i+1]` included), must be stable: a local whose address
is never taken, a parameter so used, a constant or a temporary, never a
load through a location. A method call with a pointer receiver on
`&a.f[e]` reads only the index variables and the base pointer when the
receiver is evaluated, never the element's contents, so it is refused when
a call among its arguments can write the index variables or the base
pointer, or when the receiver operand itself reads a cell (a pointer kept
in an element). The `FromP3` chains are accepted: the lowering computes the
receiver after the inner calls, and under this rule no order differs.
Tests/Lower.lean (`Tables.Chain`) runs such a chain (element i read,
element i+1 written: 111011), a receiver taken by address while an inner
call writes its element (71), and refuses a written index, a written base
and a receiver read from a cell.

### Pinned files re-pinned for the tables

Four trusted files were re-pinned, once each, all in one commit with a
history line each in tools/check-axioms.sh:

* `Value.lean` (fc7ce3db… to f7d8f01b…): `GoValue.i8`, with its arm of
  the hand-written `DecidableEq`.
* `Prelude.lean` (1272f0f5… to 33786b9f…): `int8` and its ten conversions.
* `Semantics.lean` (5b5d6b77… to f610373b…): `i8Ops` and an `.i8`/`.int8`
  arm in each operation, each a case that was a refusal, so no existing
  result changes; three stale docstrings corrected at the same time (see
  "Docstring corrections deferred").
* `Lower.lean` (facb452e… to 1eee8b2f…): the two forms above. Every
  function lowered before lowers to the same tree: the `repr` of every
  translated function and statement list of the library (205 constants)
  was byte-identical before and after.

`Analysis.lean`, `Program.lean` and `Bits.lean` did not change, and nothing
trusted changed after that commit. The fuel change (`edPointFuel` eight to
nine, "The linked set" above) is in an untrusted file.

### Known answers from Go for the tables

Tests/TablesKAT.lean holds 99 vectors, generated by tools/gen-tables-kat.sh
from tools/kat/zz_tables_kat_gen_test.go, written in the style of the
points' generator: it runs inside the pinned package (`-tags purego`),
after the same sha256 checks with tables.go added, and builds every operand
and computes every expected value with the package's own code.

| function | vectors |
|---|---|
| `projLookupTable.FromP3`, `affineLookupTable.FromP3`, `nafLookupTable5.FromP3`, `nafLookupTable8.FromP3` | 3 each |
| `nafLookupTable5.SelectInto` | 17 (6 that panic) |
| `nafLookupTable8.SelectInto` | 70 (3 that panic) |

* **Inputs.** Each `FromP3` of the identity and of the generator on a zero
  receiver, and of 3·G on a receiver holding the generator's table, so
  every element is rewritten; every element of the result is compared.
  `SelectInto` on the generator's table into a zero destination: every odd
  x the table serves (1 to 15, and 1 to 127); x = -1, which reads element
  0 because -1/2 is 0 in Go (the vector that tells `x/2` from `x>>1`);
  x = 0 and the largest even x (14, 126); and the x whose index x/2 is out
  of range, where Go panics: -3, -2 and -128 for both tables, and 16, 17
  and 127 for `nafLookupTable5`. One past `nafLookupTable8`'s last odd
  value is 128, which is not an `int8`.
* **The harnesses** (PointHarness.lean). `tableCall` runs a method that
  returns nothing, with the operands on the heap, and gives every
  operand's value after it, provided the package variables are left as
  they were: a vector states the table `FromP3` wrote and `q` unchanged,
  or the element `SelectInto` copied and the table unchanged. An index out
  of range is a Go run-time panic, which the evaluator gives as
  `.typeError` (an out-of-range index is `none` in an expression), never
  `.msg`; `tableStop` counts any stop but running out of fuel, and only
  when a control call, the same call with x = 1, returns. `#guard`s show
  that a control out of range too, an unknown function and a run out of
  fuel are not counted. The two `isSome` checks of an out-of-range
  `SelectInto` in Edwards25519Prog.lean, which any stop would have
  passed, gave way to these.
* **Interpreter times** (one vector, `#eval`): `nafLookupTable8.FromP3`
  20.7 s (64 inversions; the process 1.36 GB), `affineLookupTable.FromP3`
  2.5 s, `nafLookupTable5.FromP3` 0.17 s. Tests/TablesKAT.lean builds in
  79 s, 1.9 GB.
* **Kernel.** Ten vectors, all `SelectInto`, are checked again in
  `tables_kat_kernel`: x = 3, 15, -1, -3 and 16 of `nafLookupTable5`, and
  x = 1, 127, -1, -3 and -128 of `nafLookupTable8`. Alone, each took
  0.6 s to 1.1 s of kernel time. **Nothing in the kernel runs
  `Element.Invert`**: `affineLookupTable.FromP3` and
  `nafLookupTable8.FromP3` invert and are `#guard` only, and the existing
  check holds the subset to it (a `#guard` runs each of its vectors on the
  program without `Element.Invert`). `projLookupTable.FromP3` and
  `nafLookupTable5.FromP3` do not invert but are left out as well: alone,
  one vector took 39.1 s and 11.5 GB, and 45.2 s and 13.1 GB, over the
  30 s and 8 GB a kernel check here may take. The tables `SelectInto`
  reads are literals from Go, so its vectors run no `FromP3`.

### The planted bugs for the tables

tools/points-mutations.sh now plants nine bugs. A table bug is run
against the 99 table vectors, a point bug against the 147 point vectors as
before (a point vector calls no table function, and the table vectors that
invert take a minute and a half a run); the unchanged program first passes
all 246. The script takes about 8 min 30 s.

| bug | vectors that fail |
|---|---|
| `nafLookupTable5.SelectInto`: `x/2` replaced by `x>>1` | 1: x = -1 |
| `nafLookupTable8.SelectInto`: `x/2` replaced by `x>>1` | 1: x = -1 |
| `nafLookupTable5.FromP3`: adding `q` instead of `q2` | 3: `nafLookupTable5.FromP3` 3 |
| `nafLookupTable8.SelectInto`: the store dropped (`_ = v.points[x/2]`) | 67: every `nafLookupTable8.SelectInto` vector that returns |
| `nafLookupTable8.FromP3`: one fewer iteration (`i < 62`) | 3: `nafLookupTable8.FromP3` 3 |

`x>>1` differs from `x/2` only at x = -1 among the vectors (-2, -3 and
-128 stop either way); division by 2 rounding down is the same function as
`x>>1`, so it is not planted separately. The dropped store still reads and
bounds-checks the element, so the three out-of-range vectors still pass.

### Over-refusals found for the tables

None is needed by a target:

* `int8(-128)`, with `-128` written under the conversion, is refused: an
  untyped constant under unary minus has no type here. This is shared
  with every signed type.
* A value read through a pointer beside any call in the same statement is
  refused even when the call can change nothing:
  `use(t.points[0], t.bump(&j))` gives the order refusal though `bump`
  writes only `j` (Tests/Lower.lean). Binding the read to a local first is
  accepted.
* `==` or `!=` between two errors still stops (see the points).

### Kernel times and memory for the tables

The profiler's "type checking" figure, in a scratch copy of the file with
the profiler on that declaration alone, one job at a time; the whole
`lean` process's peak memory for the KAT theorems:

| check | before the tables | now |
|---|---|---|
| `eval_mul_lit` | 3.98 s | 4.02 s, 4.04 s |
| `p256Mul_eval` | 3.89 s | 3.94 s, 3.98 s |
| `add64_source` | 45.5 ms | 46 ms, 46 ms |
| `point_vars_kernel` | 18.9 s; 6.49 GB | 19.2 s; 6.52 GB |
| `points_kat_kernel` | 20.4 s; 6.87 GB | 20.7 s; 6.93 GB |
| `tables_kat_kernel` | (new) | 1.33 s, 1.35 s; 1.90 GB (most of it the `#guard`s) |

`p256_kat_kernel` keeps its limit of 400000 heartbeats; the other kernel
checks run at the default.

### The bound of a taken address

Go panics on `&a[i]` with `i` out of range when the address is taken,
whether or not the pointer is used afterwards. The evaluator used to check
an index only when the location was read or written, so `&a[len]` that was
never dereferenced gave a value where Go panics. That contradicted "when
the evaluator returns a value, it is Go's value", though no target has the
form (see "The lowering for the tables").

Fixed in `Semantics.lean` (re-pinned once, f610373b… to 5bb795e0…, with a
history line in tools/check-axioms.sh): `evalExpr`'s `.addr p` arm resolves
`p`, reads the location (`readLoc`) and gives the pointer only if the read
succeeds. An index past the end, a missing field, an unbound variable or a
cell past the end of the heap gives no result. This only turns values Go
does not have into refusals; no result that was Go's changes. The
docstring of `resolvePlace` now says that `&p` checks the location. The
narrower alternative (checking only each index step against its array's
length) was not needed: every kernel check stayed within run-to-run noise except
`add64_source`, which went from 47 ms to about 51 ms.

Tests/Heap.lean pins it: `&a[3]` of a three-element frame array, `&s.f[2]`
through a heap pointer, a missing field and a dangling cell give no result;
`&a[2]` and `&s.f[1]` give the pointer; and a program that passes
`&v.points[2]` (heap) or `&w[2]` (frame) to a callee that returns at once
stops, while index 1 returns. Seven of these `#guard`s fail on the old
`Semantics.lean`, and the controls pass on both.

No trusted file other than `Semantics.lean` changed, and no theorem
statement changed. The `repr` of every library constant of type `GoFunc`,
`List GoStmt` or `Program` (229: 179, 32 and 18) was byte-identical before
and after. Every KAT module was rebuilt and passes; the planted bugs are
all caught as before.

Kernel times, the profiler's "type checking" figure in a scratch copy of
the file with the profiler on that declaration alone, one job at a time;
the whole `lean` process's peak memory for the KAT theorems. Both columns
were taken on the same day, the first with the old `Semantics.lean`
rebuilt in place (the machine ran about 10 % slower than for the table
above, in both columns):

| check | before | after (two runs) |
|---|---|---|
| `eval_mul_lit` | 4.52 s | 4.48 s, 4.55 s |
| `p256Mul_eval` | 4.44 s | 4.42 s, 4.37 s |
| `add64_source` | 47.1 ms | 50.6 ms, 50.5 ms |
| `point_vars_kernel` | 20.6 s; 6.51 GB | 20.8 s, 20.6 s; 6.53 GB |
| `points_kat_kernel` | 22.4 s; 6.93 GB | 22.5 s, 22.2 s; 6.94 GB |
| `tables_kat_kernel` | 1.48 s; 1.90 GB | 1.50 s, 1.45 s; 1.90 GB |
| `slices_kat_kernel` | 7.71 s; 3.50 GB | 7.66 s, 7.49 s; 3.50 GB |
| `ed25519_kat_kernel` | 6.53 s; 3.16 GB | 6.71 s, 6.43 s; 3.16 GB |
| `p256_kat_kernel`, limit 400000 | 24.9 s; 7.65 GB | 25.0 s, 24.8 s; 7.67 GB; limit unchanged |

## The nistec points

### Loading the curve constant b

Each curve's `_pNNNB` is put in its heap cell by `loadState`
(GoFips140Lean/Phase1/NistecProg.lean), a harness step outside the trusted
files, not by `Go.runProgWith`. The reason is that a fiat Element holds an
array, and no `GoExpr` literal writes an array, so `allocGlobals` cannot be
given the initialiser. `loadState` is `allocGlobals` with the values given
instead of expressions: each variable gets a new cell after the operands,
`State.globals` comes out last variable first, and a repeated name and a
value holding a frame pointer are refused.

Guards in NistecProg.lean pin it:
- each curve's variables have distinct names and no frame pointer;
- on two variables an expression can write, `loadState` gives the same
  heap and `State.globals` as `allocGlobals`, after operands;
- both refuse a repeated name.

What `_pNNNB` holds is checked separately, in Tests/NistecVars.lean.

### The lowering forms added for the points

The 31 targets (spec "Targets") and their seven helpers (`p256Square`,
`p384SqrtCandidate`, `p521SqrtCandidate` and the four `pNNNB`) lower whole.
What they needed, beyond what the lowering had (spec Amendments 1 and 2):

* **Pointer fields.** A field holding a heap pointer is passed, or used as
  a receiver, as that pointer (`p.x.Set(q.x)`, `x3.Mul(p1.x, p2.x)`), never
  copied as a value. In a program, a field's value or address passed,
  assigned, given to `var x T = e` or returned with a different number of
  leading pointers than the type wanted is refused (`argsPtrOk`,
  `valuePtrOk`).
* **A struct with a pointer in it, built whole.** `&T{…}` for such a struct
  is a fresh one-element cell holding the struct (`sliceLit T [T{…}]`),
  and the literal's value is `&%c[0]`, the heap pointer `hptr c [idx 0]`.
  Every field must be given (a field left out would be `nil`). The fields'
  values are computed left to right before the cell is made. A struct
  with no pointer or slice in it is still `new(T)` and a store of each
  field named. This occurs only in `NewP224Point`, `NewP384Point` and
  `NewP521Point`.
* **Keyed literals.** Fields may be left out, each then its zero value
  (`&P256Point{x: p.x, y: p.y}` leaves `z` zero); the keys must be fields
  of the struct, each named once, in declaration order.
* **Calls inside a literal** run left to right before the literal is
  built; each `new` is a fresh cell.
* **`bool`.** A type, with the constants `true` and `false`; the zero value
  is `false`. In a program, arithmetic, bitwise operators, ordering and
  conversion to an integer type on a name declared `bool` or a `bool`
  constant are refused.
* **The loop `for i := k; i < b; i++`** with `k ≠ 0` and `b` not a
  constant counts `min(b, b - k)`, which is Go's count for every `b`
  (`p256Square` runs `n - 1` times for `n ≥ 1` and not at all otherwise).
* **Distinct keys.** A signature table with two functions of one key is
  refused when it is built, so a linked set whose names meet is refused
  before anything lowers.
* **The normalizer**: `t0, t1 := new(E), new(E)` is split into one
  definition per name (`define-split`), `var t0 = new(E)` is written
  `t0 := new(E)` (`var-define`), each `pNNNB()` body is replaced by
  `return _pNNNB` (`b-var`, the needle matched exactly once), and nistec's
  `p256Square(e, x, n)` is renamed `nistecP256Square` at its declaration
  and every call site (fiat has a `p256Square` of its own in the same link
  set; the reason is in tools/manifest.toml).

### The four programs

One unqualified linked program per curve (GoFips140Lean/Phase1/NistecProg.lean),
keyed by receiver type, the point functions and helpers first and the
curve's whole linked fiat field after them (the Element methods, every
function of the curve's `_fiat64.go`, and the named package `subtle`):

| program | keys | point functions and helpers |
|---|---|---|
| `p224Prog` | 31 | `NewP224Point`, `Set`, `p224B`, `p224Polynomial`, `Add`, `Double`, `Select` |
| `p256Prog` | 37 | the same for P-256, and `Projective`, `AddAffine`, both `Negate`s, `p256Sqrt`, `nistecP256Square` |
| `p384Prog` | 33 | the P-224 list for P-384, and `p384Sqrt`, `p384SqrtCandidate` |
| `p521Prog` | 33 | the same for P-521 |

Each program's package and signature table come from one signature list,
and its type table and `Pkg.decls` from one constant; guards in
NistecProg.lean pin both, and that every key is distinct. The call depth
the deepest function needs is six (`pNNNSqrt` → `Equal` → `Bytes` →
`bytes` → `FromMontgomery` → `CmovznzU64`); `nistecFuel` is seven.

### The curve constant b, and what is assumed

Every `Add`, `Double`, `AddAffine` and `Polynomial` calls `pNNNB()`, whose
Go body runs a `sync.Once` that sets `_pNNNB` by the field's `SetBytes` on
a literal of 28, 32, 48 or 66 bytes. Here `pNNNB()` is `return _pNNNB`,
and `_pNNNB` is a heap cell holding the limbs Go's own `pNNNB()` leaves
(GoFips140Lean/Phase1/NistecVars.lean, generated by
tools/gen-nistec-vars.sh). Tests/NistecVars.lean checks, with translated
functions only and once more in the kernel per curve, that `Bytes` of that
cell gives the bytes the normalizer copied from the pinned file and that
the limbs spell an integer below p; a field element has one encoding and
one limb vector below p, so this pins the limbs the program runs on.

What is assumed:
* Go's field `SetBytes` returns the element whose encoding is its input
  (the round trip Go's own tests check);
* the `sync.Once` cannot be observed: `SetBytes` has no side effect, and
  no target writes through `_pNNNB`. The second half is checked on every
  known-answer run: the harness refuses a run that leaves `_pNNNB`'s cell
  changed (`nRun`, GoFips140Lean/Phase1/NistecHarness.lean).

### The functions left out

Seven functions of the four files stay untranslated, with their
tools/refusals.tsv rows:
* the four `SetGenerator`s, which call the field's `SetBytes` (an error
  result);
* `boothW5` and `boothW6`, which return two results;
* `p224Sqrt`, which calls `p224SqrtCandidate` in `p224_sqrt.go`, a file
  that is not pinned.

They go with the errors and two-result work. `SetBytes`, `Bytes`,
`BytesX`, `BytesCompressed`, the `p256OrdElement` methods, the lookup
tables, `ScalarMult`, `ScalarBaseMult` and the embedded P-256 generator
table are out of scope too.

### Known answers from Go for the nistec points

Tests/NistecKAT.lean holds 157 vectors, generated by tools/gen-nistec-kat.sh
from tools/kat/zz_nistec_kat_gen_test.go, which runs inside the pinned
package crypto/internal/fips140/nistec (`-tags purego`, after the sha256
checks of the four point files, the eight fiat field files and
constant_time.go) and builds every operand and computes every expected
value with the package's own code. Every one of the 31 targets is covered;
the helpers run inside them.

| function, per curve | vectors |
|---|---|
| `NewPNNNPoint` | 1 |
| `PNNNPoint.Set` | 4 (1 aliased) |
| `pNNNPolynomial` | 3 (1 aliased) |
| `PNNNPoint.Add` | 11 (4 aliased) |
| `PNNNPoint.Double` | 6 (1 aliased) |
| `PNNNPoint.Select` | 7 (5 aliased) |
| `p256AffinePoint.Projective` | 2 |
| `P256Point.AddAffine` | 8 (2 aliased) |
| `P256Point.Negate`, `p256AffinePoint.Negate` | 4 and 3 |
| `p256Sqrt`, `p384Sqrt`, `p521Sqrt` | 4 each (1 aliased) |

* **Inputs**, as limbs, since `SetGenerator` is not translated: the point
  at infinity as `NewPNNNPoint` leaves it, the generator (built by Go's
  `SetGenerator`), 2G and 3G as `Double` and `Add` leave them, −G, G with
  every coordinate multiplied by x·y (another Z), a zero receiver; the
  generator's x and y, y², −y² (not a square, since p = 3 mod 4 for the
  three curves with a `Sqrt`) and 0; for P-256, the affine G and 2G (Go's
  `Invert` gives 2G's affine form; it builds an operand only). A point is
  added to itself and to its negation; every receiver is aliased with each
  argument (`q.Add(q, q)`, `q.Add(q, p)`, `q.Add(p, q)`, `q.Add(p, p)`,
  `q.Double(q)`, `p.Set(p)`, `Select` with `q` as either operand or both,
  `q.AddAffine(q, a, 0)` and `q.AddAffine(q, a, 1)`); `AddAffine` runs
  with infinity 0 and 1, and `Select` and both `Negate`s with conditions 0
  and 1. Go checks, as it generates, that `Polynomial` at the generator's
  x is y² and that `Sqrt` of y² gives a root of it while `Sqrt` of −y²
  gives `false`. `Sqrt` runs on a square (a root and `true`), on a
  non-square (`false`, `e` unchanged), on zero, and with `e` and `x` the
  same Element.
* **The harnesses** (GoFips140Lean/Phase1/NistecHarness.lean) take the
  program they run. A P-256 point operand is the struct of its three
  Elements in its cell. A P-224, P-384 or P-521 point operand's cell holds
  three pointers to three cells of its own, after all the operands, as
  `NewPNNNPoint` makes it; after the call every operand is read back
  through its pointers (`viewOf`), and a point a call made is read through
  the path of the pointer it returned, `hptr c [idx 0]`, never as a cell
  on its own (spec Amendment 2). A vector gives every operand's value
  after the call, so the operands Go leaves unchanged are checked
  unchanged. The harness also requires the receiver pointer back (the
  first argument, for `Polynomial`), `_pNNNB` unchanged, each point of
  pointers still naming the coordinate cells it named, and a new point
  (`NewPNNNPoint`, `Projective`) in a cell the call made, with
  `NewPNNNPoint`'s three coordinates in three distinct cells. `#guard`s in
  the harness file show each refusal: a run that writes `_p384B`, a heap
  in which a point names another point's coordinates, a method that does
  not return its receiver.
* **Cost.** All 157 `#guard`s take 55 s in the interpreter, at 1.5 GB.
  One `p521Sqrt` takes 8.3 s there and one `p256Sqrt` 0.6 s, so the four
  P-521 `Sqrt` vectors take about half a minute; the rest is
  small. With the kernel subset, `lake build Tests.NistecKAT` alone takes
  141 s, with a peak of 7.71 GB for the `lean` process.

### The kernel subset for the nistec points

Seventeen vectors are checked again by `decide +kernel`, in five theorems
and their conjunction `nistec_kat_kernel`. Each vector was measured alone
first (profiler's "type checking" figure, the declaration alone in a file
importing Tests/NistecKAT.lean, one job at a time, under the 16 GB
watchdog):

| vector alone | kernel time | peak of the process |
|---|---|---|
| P-256 `Set`, `Projective`, `Select` | 0.6 s to 0.9 s | 1.6 GB |
| P-256 `Negate`, `p256AffinePoint.Negate` | 1.6 s | 1.9 GB |
| P-256 `Add`, `Double`, `AddAffine` | 12.9 s, 13.3 s, 12.2 s | 4.9 to 5.2 GB |
| P-224 `Add`, `Double` | 13.6 s, 14.0 s | 5.3, 5.4 GB |
| P-384 `Add`, `Double` | 36.1 s, 41.9 s | 10.9, 12.4 GB |
| P-521 `Double` | stopped unfinished at 150 s | 14.9 GB |
| P-521 `Add` | stopped by the watchdog at 54 s | over 16 GB |

So P-521's `Add` and `Double` stay `#guard` only, and so do P-384's (see
below). The dearer P-224 and P-256 vectors go two to a theorem:

| theorem | vectors | kernel time | peak of the process |
|---|---|---|---|
| `nistec_kat_p224_kernel` | P-224 `q.Add(q, q)`, `q.Double(q)` | 22.7 s | 7.56 GB |
| `nistec_kat_p256_add_kernel` | `Add` 3G + G into 2G, `q.Add(q, q)` | 22.3 s | 7.08 GB |
| `nistec_kat_p256_double_kernel` | `Double` of G, `q.Double(q)` | 21.9 s | 6.97 GB |
| `nistec_kat_p256_add_affine_kernel` | `AddAffine` infinity 1, `q.AddAffine(q, a, 0)` | 22.4 s | 6.74 GB |
| `nistec_kat_p256_small_kernel` | `Select` ×3 (1 aliased), `Negate` ×2, `p256AffinePoint.Negate` ×2, `Projective` ×2 | 3.07 s | 2.14 GB |

Every theorem runs at the default heartbeat limit. The P-224 vectors
chosen are the aliased ones, on points of pointers.

**P-384 is out of the kernel.** P-384's `q.Add(q, q)` and `q.Double(q)`
were first checked too, each in a theorem of its own: 40.6 s at 10.9 GB
and 46.1 s at 12.5 GB. Both are inside the limit of 60 s and 16 GB but
over the aim of 30 s and 8 GB for a new check; `Double` came out at 41.9 s
alone once and 46.1 s in its theorem another time, the least margin of
any kernel check; and they made Tests/NistecKAT.lean a 12.6 GB process
(218 s). CI's `lake test` builds the test modules in parallel on a 16 GB
runner, beside NistecVars (9.4 GB) and FiatKAT (7.8 GB), so they were
taken out and P-384's `Add` and `Double` are `#guard` only, like P-521's.
The module's peak went from 12.6 GB to 7.71 GB.

**Nothing in the kernel runs a square root, an inversion or a `FromP3`.**
By construction: the functions in the subset call only the Element methods
`Mul`, `Square`, `Add`, `Sub`, `Select`, `Set` and `One`, and `pNNNB()`.
And checked: a `#guard` before the theorems runs each of the seventeen on
the program with every `pNNNSqrt`, `pNNNSqrtCandidate` and
`nistecP256Square` taken out (`withoutDear`), where a run that reaches one
stops, and each still holds. Guards in NistecHarness.lean list the keys
taken out of each program and show that no program holds an `Invert` or a
`FromP3`. Out of the kernel, besides P-384's and P-521's `Add` and
`Double`: every `Sqrt` (253 to 519 squarings), `Polynomial`, `Set`,
`NewPNNNPoint`, and the other vectors of the functions in the subset, each
`#guard` only.

### The planted bugs for the nistec points

tools/nistec-mutations.sh plants each bug in the translated function's
body as the normalizer wrote it (`<prefix>Surface` in NistecSrc.lean),
translates it with the same signature and tables, puts it in a scratch
copy of the curve's program, and runs that curve's vectors on the copy. It
first runs all 157 vectors on the unchanged programs, and the
package-variable check on the real limbs of `_p256B`, where all must pass,
and checks that each changed body translates to a different function under
the same key. It takes about 2 min 25 s, every Lean step one at a time.

| bug | caught by |
|---|---|
| P-256 `Add`: `y3.Sub(x3, y3)` written `y3.Sub(y3, x3)` | 8 of 53 P-256 vectors (`Add` 8) |
| `AddAffine`: the three final `Select`s' first two arguments reversed | 8 (`AddAffine` 8) |
| `p256Square`'s loop from 0, not 1 | 2 (`p256Sqrt` 2) |
| `Projective`: `pp.z.One()` dropped | 2 (`Projective` 2) |
| `NewP384Point`: x and z the same new Element | 1 of 36 P-384 vectors (`NewP384Point` 1: three distinct cells) |
| `_p256B`: one byte of one limb literal changed | the package-variable check (`Bytes` of the cell is not the source's bytes); also 21 P-256 vectors (`Add` 8, `AddAffine` 5, `Double` 5, `Polynomial` 3) |
| `p521Sqrt`: the check `square.Equal(x) != 1` dropped | 1 of 36 P-521 vectors (the non-square) |

The vectors that still pass under each are those the bug does not reach:
the three `Add`s with an infinity operand, where both terms of the swapped
subtraction are zero; `Sqrt` of zero, and of a non-square, which gives
`false` with the extra squaring too; and, for the unchecked `p521Sqrt`,
every vector whose check would have passed.

### Pinned files re-pinned for the nistec points

Each in the same commit as its change, with a history line in
tools/check-axioms.sh:

| file | from | to | why |
|---|---|---|---|
| `Semantics.lean` | 5bb795e0… | 605fcca5… | `bool` for the square roots' named result: `zeroVal .bool` is `false`, and the literal `boolLit b` evaluates to `.bool b`; no operator or conversion changes |
| `Analysis.lean` | 587caccb… | 7758c897… | arms for `boolLit` (it reads no local or location, takes no address and slices nothing) |
| `Lower.lean` | 1eee8b2f… | 46bbf8fc… | everything in "The lowering forms added for the points" above; every function lowered before lowers to the same tree |

`Value.lean`, `Program.lean`, `Prelude.lean` and `Bits.lean` did not
change, and no theorem statement changed.

### Over-refusals found for the nistec points

None is needed by a target. Each is refused where Go gives a meaning:

* A keyed literal whose keys are not in declaration order.
* `&T{…}` for a struct with a pointer or slice in it that leaves a field
  out, and `new(T)` of such a struct: Go gives the field `nil`, which is
  not modelled (`zeroVal` of a pointer is `none`).
* Two functions of different Go packages with one name in one link set:
  one must be renamed (nistec's `p256Square`).

Also, though not a refusal: the `bool` checks cover names declared `bool`
and the `bool` constants only. A claim still holds for any source Go
accepts, since Go refuses the rest.

### Kernel times and memory for the nistec points

The profiler's "type checking" figure for each existing recorded check, in
a scratch copy of its file with the profiler on that declaration alone,
one job at a time, and the whole `lean` process's peak memory for the KAT
theorems. In a file the figure counts the kernel time of every earlier
declaration too, so for the four `nistec_vars_*` theorems, which share a
file, the time given is the difference from the one before (the raw
figures were 3.31 s, 6.37 s, 16.4 s and 44.1 s).

| check | before | now |
|---|---|---|
| `eval_mul_lit` | 4.48 s | 3.96 s |
| `p256Mul_eval` | 4.42 s | 3.84 s |
| `add64_source` | 50.6 ms | 47.3 ms |
| `point_vars_kernel` | 20.8 s; 6.53 GB | 18.9 s; 6.59 GB |
| `points_kat_kernel` | 22.5 s; 6.94 GB | 20.7 s; 7.05 GB |
| `tables_kat_kernel` | 1.50 s; 1.90 GB | 1.51 s; 1.95 GB |
| `slices_kat_kernel` | 7.66 s; 3.50 GB | 7.36 s; 3.57 GB |
| `ed25519_kat_kernel` | 6.71 s; 3.16 GB | 6.27 s; 3.22 GB |
| `p256_kat_kernel`, limit 400000 | 25.0 s; 7.67 GB | 24.0 s; 7.83 GB; limit unchanged |
| `nistec_vars_p224_kernel` | 3.4 s | 3.31 s |
| `nistec_vars_p256_kernel` | 3.1 s | 3.06 s |
| `nistec_vars_p384_kernel` | 10.4 s | 10.0 s |
| `nistec_vars_p521_kernel` | 28.9 s; 9.2 GB | 27.7 s; 9.41 GB (the whole file) |

The "before" column is the last recorded figure (the table under "The
bound of a taken address", and Tests/NistecVars.lean); this machine ran a
little faster today. The five new theorems are in the table above.

## The nistec point formulas

The design is docs/design/specs/2026-11-03-phase1-nistec-formulas-design.md,
with its three amendments: the any-state route under Decision 4;
Amendment 1, which refused P-521's `Mul` and `Square` and dropped P-521
from the point step; and Amendment 2, which replaces that refusal with the
measured outcome of splitting P-521's `Mul` and `Square` by rows
(docs/design/specs/2026-11-03-phase1-p521-split-design.md), so that P-521
is now covered as the other curves are. This first subsection says what the
piece establishes; the later ones record how, and what each check cost.

### What is proved, under which hypotheses, and what is not

**What is proved.** For P-224, P-256, P-384 and P-521, `Add`, `Double` and
`Select`, and for P-256 also `Negate`, `Projective` and `AddAffine`. Each
call, run by the evaluator on the curve's linked program through the
known-answer harness, returns normally and leaves every output coordinate
below p. Decoded out of the Montgomery domain, its result is:

- for `Add`, `Double` and `AddAffine`, Algorithm 4, 6 or 5 of eprint
  2015/1060 §A.2 (a = -3) on the decoded inputs;
- for `Select`, the chosen operand;
- for `Negate`, the point with y negated or unchanged;
- for `Projective`, (x, y, 1).

The aliased calls Go makes are stated as well: scalar multiplication's
`p.Add(p, t)` (`q.Add(q, p2)`, `add_alias_left`) and `p.Double(p)`
(`double_alias`), the table lookup's `p.Select(p1, p, c)`
(`select_alias`), and P-256's `ScalarBaseMult` call
`p.AddAffine(p, t, c)` (`addAffine_alias`). Two more aliased forms, which
go1.24.7 does not make, are stated as extras: `q.Add(q, q)` (`add_alias`)
and, for P-224, P-384 and P-521, `q.Add(p1, q)` (`add_alias_right`). In
all, P-256 has eleven point theorems, and P-224, P-384 and P-521 eight each
(aliased forms included); the tables are in "The P-256 points, at the level
of formulas", "The P-224 and P-384 points, at the level of formulas" and
"The P-521 points, at the level of formulas". They rest on:

- **the specification**, GoFips140Lean/Spec/RCB.lean: each algorithm once,
  line for line, with its closed form proved by `grind`;
- **the curves**, Spec/Curve.lean: `c224`, `c256`, `c384` and `c521`, with b
  from SP 800-186 (§3.2.1.2, §3.2.1.3, §3.2.1.4 and §3.2.1.5), and the
  check that each package constant `_pNNNB` decodes to it (`b_ok`);
- **the field layers**: the five Element methods of P-224, P-384 and
  P-521, as P-256's, equal the generic arithmetic for every limb vector,
  aliased calls included;
- **the stubs**: `stubbed_eq`, and `p224ElemStubs_sound`,
  `p256ElemStubs_sound`, `p384ElemStubs_sound` and `p521ElemStubs_sound`,
  which let each field call in a point function be checked as one step.

**Hypotheses.**

- Every input coordinate is below p (`LtP`, `LtA`). The `_run` theorems
  under the `_correct` ones need nothing: they hold for every limb vector.
- A `Select` or `Negate` condition, or an `AddAffine` infinity flag, is 0 or
  1. With 2 the run returns but chooses neither outcome
  (Tests/NistecFormulas.lean).
- The call is the harness's: `nCall` (or `nFresh` for `Projective`) on the
  heap it builds, with fuel `nistecFuel`. That heap holds the operand cells,
  then for P-224, P-384 and P-521 the coordinate cells, then `_pNNNB`. The
  receiver's contents are arbitrary.

**The stub precondition is not a hypothesis of the point theorems.** A stub
answers only when every pointer argument is a heap pointer to an Element,
any two pointers are equal or disjoint, the fuel leaves two levels below the
call, and a `Select` condition is 0 or 1; otherwise it declines and the
call runs its body. The stubs are sound with no condition (`StubSound`).
Every field call in these point functions meets the precondition, and the
kernel checks show it: a declined call would leave the fiat body inline,
and the check would be refused. The precondition limits where the route can
be used next, not what these theorems say.

**The any-state route taken.** The design asked for each field method to be
proved from any state with no general theory about the evaluator. The
direct route fails for a truly arbitrary state: the kernel gets stuck on
the number of frames and the length of the heap. The route taken is the
relocation of the amendment under Decision 4. A call of fiat code from any
state is the call from a canonical state holding only its operands, with
every location moved into place (Compose/Reloc.lean, `invoke_top`, on the
path algebra of Compose/Paths.lean). The canonical runs are `kernel_rfl`
checks over limb literals, one for each way the pointers can coincide, and
a fragment check confirms that each curve's field code stays within the
statements the simulation covers. Both Compose files are general theory,
outside the trusted base.

**Agreement with Go.** The decoded specification gives Go's output for
every one of the 110 known-answer vectors (of 157) whose function is in the
design's table, P-521's 24 included ("Agreement with Go on every known
answer", below).

**What is not proved** is listed under "What this does not cover": the
theorems' fixed layout and the stub precondition as a limit. (The group
law was also unproved when this piece ended; agreement with affine
addition, though not associativity, is now proved: "The complete formulas
against affine addition".) Scalar multiplication, `Bytes`, `SetBytes`,
and everything that runs `Invert` or `Sqrt` are out of scope.

**Kernel figures.** Every point check takes at most 1.4 s in the kernel
and 1.82 GB (the point checks keep the field operations abstract; the
P-521 figures are the highest). The largest checks of the piece are
P-384's evaluator and canonical `Mul` and `Square` runs, 15.4 to 15.8 s and
up to 5.76 GB each, and P-384's fragment check, split in three because one
check took 7.99 GB. P-521's `Mul` and `Square`, split by rows, have no
check above 3.4 s of kernel time (8.7 s for a whole process, `tailAny`'s
elaboration included) and 2.33 GB. The tables are in the "Kernel
times and memory" subsections below; P384Eval and P384Any are in
HEAVY_LIB of tools/build-heavy.sh. The full build from empty at the end of
the piece, and why its lighter modules were built one at a time, are under
"Build time" ("The point formulas: a serial build from empty"), and the
one after the P-521 split under "The P-521 split: a serial build from
empty".

### Patched calls, and the field methods from any state

`stubbed prog stubs n` (GoFips140Lean/Compose/Calls.lean) is `callWith prog n`, except that a call whose name has a stub is first offered to it. The stub is a Lean function that either gives the call's whole outcome or declines. `stubbed_eq` proves `stubbed prog stubs n = callWith prog n` for every fuel, whenever every answer a stub gives is the body's outcome at that fuel (`StubSound`).

The P-256 stubs (GoFips140Lean/Gate/P256Any.lean, `p256ElemStubs`) answer `Mul`, `Square`, `Add`, `Sub` and `Select` with `montMul`, `montSquare`, `modAdd`, `modSub` and `modSelect`. A stub answers only when all of these hold:
- every pointer argument is a heap pointer to an Element;
- any two of the pointers name the same location or disjoint ones;
- the fuel leaves two levels below the call;
- for `Select`, the condition is 0 or 1.

Otherwise it declines. A frame pointer is declined. `p256ElemStubs_sound` proves the stubs sound for the point program `Nistec.p256Prog`, and `p256ElemStubs_sound_link` for the field program.

A `kernel_rfl` over a state of fixed shape works, with variable contents, a fixed number of frames and fixed cell indices (5.75 s, 2.6 GB). With a variable number of frames or a variable heap prefix the kernel gets stuck on the lengths, and the check is refused. So the result for any state is proved in two parts.

GoFips140Lean/Compose/Reloc.lean proves `invoke_top`. A call of fiat code from any state is the call from a canonical state that holds just the operands in cells 0, 1, … under no frames. Each location is moved to where it really is: a canonical cell goes to its root `(c, q)`, and a canonical frame `k` goes to `k + frames.length`.
- The proof is a forward simulation over the statements and expressions fiat uses (`fragS`, `fragE`, `fragP`).
- It rests on the path algebra in GoFips140Lean/Compose/Paths.lean: changes at disjoint paths commute, and a change is read back where it was made.

The canonical runs are checked by `kernel_rfl` over limb literals, once for each way the pointers can coincide. `p256_fragProg` checks that the methods and the fiat functions they reach are in the fragment.

`Tests/Compose.lean` compares `stubbed` with `callWith` on concrete calls, where the stub answers and where it declines. It also proves the closed form of the Z coordinate of complete addition (Algorithm 4 of eprint 2015/1060) with `grind`, over `Int` and over `Fin p` for P-256 (0.05 s and 0.16 s above the file's own cost).

### Kernel times and memory for the field methods from any state

Each check was run alone in a scratch file that imports the built module. Each figure is the whole `lean` process minus the import alone (1.78 s, 1.36 GB), followed by the process's peak memory.

| check | time | peak |
|---|---|---|
| `p256_fragProg_eq` | 5.65 s | 3.17 GB |
| `canon_mul_*_lit` (5) | 3.9 s each | 2.59 GB |
| `canon_square_*_lit` (2) | 3.9 s each | 2.58 GB |
| `canon_sub_*_lit` (5) | 1.0 s each | 1.72 GB |
| `canon_add_*_lit` (5) | 0.55 s each | 1.57 GB |
| `canon_select_*_lit` (5) | 0.4 s each | 1.51 GB |

GoFips140Lean/Gate/P256Any.lean builds in 53.9 s and peaks at 3.25 GB. Each canonical check there is first run on concrete limbs by a `#guard`. Tests/Compose.lean runs in 2.52 s and peaks at 1.41 GB. Both are below the 4 GB line of tools/build-heavy.sh.

Compose/Paths.lean and Compose/Reloc.lean are general theory about the evaluator, restricted to the fiat fragment. That departs from the design's "no general theory about the evaluator". The departure is recorded in the amendment dated 2026-11-03 under Decision 4 of docs/design/specs/2026-11-03-phase1-nistec-formulas-design.md.

### The P-256 points, at the level of formulas

**What is proved.** GoFips140Lean/Gate/P256Points.lean proves each P-256 point function correct against the complete formulas of Renes, Costello and Batina (eprint 2015/1060, §A.2, a = -3). Each function is run by the nistec harness (`nCall`, or `nFresh` for `Projective`) on `Nistec.p256Prog`. For inputs whose coordinates are below p, the run returns normally and every output coordinate is below p. The result, decoded out of the Montgomery domain (`c256.decP`), is the following:

| theorem | call | decoded result |
|---|---|---|
| `add_correct` | `q.Add(p1, p2)`, three distinct operands | `rcbAdd b P1 P2` (Algorithm 4) |
| `add_alias` | `q.Add(q, q)` | `rcbAdd b P P` |
| `add_alias_left` | `q.Add(q, p2)` | `rcbAdd b P1 P2` |
| `double_correct` | `q.Double(p)` | `rcbDouble b P` (Algorithm 6) |
| `double_alias` | `q.Double(q)` | `rcbDouble b P` |
| `select_correct` | `q.Select(p1, p2, c)`, c = 0 or 1 | `P1` if c = 1, `P2` if c = 0 |
| `select_alias` | `p.Select(p1, p, c)`, c = 0 or 1 (the table lookup's call) | `P1` if c = 1, `P` if c = 0 |
| `negate_correct` | `p.Negate(c)`, c = 0 or 1 | (x, -y, z) if c = 1, `P` if c = 0 |
| `projective_correct` | `a.Projective()` | (x, y, 1) |
| `addAffine_correct` | `q.AddAffine(p1, a, inf)`, inf = 0 or 1 | `P1` if inf = 1, `rcbAddMixed b P1 ax ay` (Algorithm 5) if inf = 0 |
| `addAffine_alias` | `p.AddAffine(p, a, inf)`, inf = 0 or 1 (`ScalarBaseMult`'s call, p256.go:640) | `P` if inf = 1, `rcbAddMixed b P ax ay` if inf = 0 |

`add_alias_left` is scalar multiplication's `p.Add(p, t)`, `double_alias` its `p.Double(p)`, `select_alias` the table lookup's call and `addAffine_alias` `ScalarBaseMult`'s. `add_alias` (`q.Add(q, q)`) is an extra: go1.24.7 does not make that call. Here `b` is `c256.bF`, the SP 800-186 constant, and `c256.b_ok` shows that `_p256B` decodes to it. The receiver `q` is arbitrary. Each `*_run` theorem states the run for every limb vector, with no hypothesis below p. The run leaves the generic algorithm in the receiver, evaluated at `montMul`, `modAdd` and `modSub`.

**The specification.** GoFips140Lean/Spec/RCB.lean transcribes Algorithms 4, 5 and 6 once each, line for line with the paper's step numbers. They are straight-line programs over any type with the operations given as arguments (`rcbAddWith` and the others). `rcbAdd`, `rcbAddMixed` and `rcbDouble` instantiate them at `Fp p` (Spec/Fp.lean, `Fin p`).

`rcbAdd_closed`, `rcbAddMixed_closed` and `rcbDouble_closed` prove each coordinate equal to the paper's polynomial at a = -3, for every p > 0, by `grind`. For mixed addition the polynomial is the addition polynomial with Z₂ = 1; doubling's Z₃ is 8Y³Z.

Spec/Curve.lean defines `Curve`, `dec` (val · R⁻¹ mod p) and the P-256 instance `c256`. Its constants are checked by `decide`. It also has `dec_montMul`, `dec_modAdd` and `dec_modSub`, and `MPoint`/`MAffine` for points as limbs.

**How the runs are checked.**
1. `runNistec_eq_S` uses `stubbed_eq` and `p256ElemStubs_sound` to rewrite the run into the run with every Element method answered by its stub.
2. The stubs `stubsF Fm Fq Fa Fs` take the field operations as arguments, and `p256ElemStubs` is `stubsF (montMul p 1) (montSquare p 1) (modAdd p) (modSub p)` by `rfl`. One `kernel_rfl` per function (`*_lit`) states the stubbed run for all four functions and all input points.
   - The kernel never unfolds a field operation, so it evaluates only the point function's own statements.
   - Each operation is wrapped in `eta4` (`v ↦ #v[v[0], v[1], v[2], v[3]]`), so that the next stub can read back the limbs a stub wrote.
   - `Select`'s stub computes `modSelect c` itself, so `Select`, `Negate` and `AddAffine` have one check for c = 0 and one for c = 1.
   - `Projective` calls no stubbed method, and is checked on the real run.
3. The harness compares operand values with `==`, which the kernel cannot decide on variable limbs. So `nCall_of_obs` and `nFresh_of_obs` derive the harness's result in ordinary proofs, from what the run leaves in the operand cells and in `_p256B`'s cell.
4. `rcbAddWith_map` and its counterparts carry "below p" through every step, and move `dec` through each operation. Every field operation needs an operand below p.

**Stub declines.** None. Every field call these functions make has heap-pointer arguments to Elements: a point operand's field, a `new` Element or `_p256B`'s cell. Any two are equal or disjoint, the fuel is `nistecFuel`, and every `Select` condition is the theorem's 0 or 1. A declined call would leave the fiat body inline in the stubbed run, and the `kernel_rfl` would be refused. `Set` and `One` have no stub and run their bodies.

**Guards.** Before each `kernel_rfl`, `#guard`s on concrete limbs check that two runs give its right-hand side at the real field operations: the stubbed run, and the real run in which every field call runs its fiat body. Both conditions are guarded for `Select`, `Negate` and `AddAffine`.

Tests/NistecFormulas.lean checks the decoded specification against Go's known answers P256Point.Add/6, Double/1, AddAffine/1 and Negate/2. It also checks two counterexamples:
- `Select`, `Negate` and `AddAffine` with a flag of 2 leave neither outcome.
- A coordinate equal to p is not below p, and decodes to 0.

**Out of scope here.** The group law (agreement with affine addition, though not associativity, came later: "The complete formulas against affine addition"), scalar multiplication, and everything that runs Invert or Sqrt. P-224 and P-384 are in "The P-224 and P-384 points, at the level of formulas", and P-521 in "The P-521 points, at the level of formulas".

### Kernel times and memory for the P-256 points

Each check was run alone under the watchdog, in a scratch file that imports the built module. Each figure is the whole `lean` process minus the import alone (1.74 s, 1.36 GB), followed by the process's peak memory.

| check | time | peak |
|---|---|---|
| `add_lit`, `add_alias_lit`, `add_alias_left_lit` | 1.25 s each | 1.75 GB |
| `double_lit`, `double_alias_lit` | 1.1 s each | 1.71 GB |
| `addAffine0_lit`, `addAffine1_lit` | 1.15 s each | 1.72 GB |
| `addAffine_alias0_lit`, `addAffine_alias1_lit` | 1.0 s each | 1.72 GB |
| `projective_lit` | 0.9 s | 1.65 GB |
| `select0_lit`, `select1_lit`, `negate0_lit`, `negate1_lit` | 0.6 s each | 1.56 GB |

The two `addAffine_alias` checks were measured later, the same way (import alone 1.77 s, 1.36 GB; each check 2.78 s and 1.72 GB in all).

Whole files: GoFips140Lean/Gate/P256Points.lean 15.3 s and 1.83 GB (17.8 s and 1.84 GB with `addAffine_alias`), Spec/RCB.lean (the nine `grind` closed forms included) 0.93 s and 0.45 GB, Spec/Curve.lean 0.59 s, Spec/Fp.lean 0.57 s, Tests/NistecFormulas.lean 2.34 s and 1.39 GB. None reaches the 4 GB line of tools/build-heavy.sh.

### The P-384 field layer

**What is proved.** The P-384 Element methods have the results P-256's have, under the same names in their own namespaces:
- GoFips140Lean/Gate/P384Rows.lean: fiat's six rows and tail are `montRow`/`montMul` at `p = Curves.p384.p`, `m' = Curves.p384.m'` (`mul_eq`), and Square, Add, Sub and Select are `montSquare`, `modAdd`, `modSub` and `modSelect`, for every limb vector. P-384's `m'` is not 1 and none of its prime's limbs is zero, so the only elision is row 0's addition into the zero accumulator.
- GoFips140Lean/Gate/P384Eval.lean: each method run by the evaluator from `p384Prog` is the generated reference, by `kernel_rfl` over six-limb literals, distinct and aliased.
- GoFips140Lean/Gate/P384.lean: the `_run` equalities (no hypothesis below p) and the `_correct` theorems (operands below p).
- GoFips140Lean/Gate/P384Any.lean: `p384ElemStubs_sound : StubSound Nistec.p384Prog p384ElemStubs`, so that the P-384 point functions can be checked with each field call as one step.
- GoFips140Lean/Spec/Curve.lean: `c384`, with `rInv_ok`, `b_ok` (`_p384B` decodes to the SP 800-186 b), `dec_montMul`, `dec_montSquare`, `dec_modAdd`, `dec_modSub`, `oneLimbs` and `zeroLimbs`.

**Generated.** tools/shallow-go.py now emits the shallow references of all four curves (P224Ref, P256Ref unchanged, P384Ref, P521Ref), with the row-renaming and Square-is-Mul checks run for each; `--check` covers all four. tools/gen-elem-any.py emits the 22 canonical runs of each curve's Element methods (guard, `kernel_rfl` and vector form) between the GENERATED markers of P256Any.lean and P384Any.lean; for P-256 it reproduces the earlier hand-written block exactly. CI runs both `--check`s. P224Ref and P521Ref are generated, imported and built; the layers built on them are in "The P-224 field layer" and "The P-521 field layer" below.

**Shared.** GoFips140Lean/Gate/ElemAny.lean holds the part of the any-state argument that does not depend on the curve: the stubs, the canonical state, `sound_of_canon`, the case analysis on how the pointers coincide (`bin_sound`, `un_sound`, through one `canon_sound` where each proof had a local `fin`), `elemStubs_sound` (the five stubs from the canonical runs) and `stubSound_transfer` (from the field program to the point program). P256Any.lean first kept every theorem name and statement it had, with proofs that call ElemAny; the local copies nothing used (`mapVs_u64` to `readElem_eq`, `sound_of_canon`, `readsAll_read`, `rootsOk2`, `rootsOk3`, `bin_sound`, `un_sound`, `stub2_parts`, `stub3_parts`, `fuel_two`, `stub2_sound`, `stub3_sound`, `stubSelect_sound`, the five `*_stub_sound` and `stubs_lookup`, 25 theorems), and `Compose.stubbed_zero`, were removed afterwards. P256Any keeps the canonical runs, `BinCanon`, `mulK`, `addK`, `subK`, `selectK` and the two stub-soundness theorems; without the removed theorems it builds in 47.2 s at 3.24 GB. The relocation theory of Compose/Reloc.lean is used as it is: P-384's fiat code passes the same fragment check.

**The fragment check, split.** In one kernel check, `fragProg p384LinkProg p384FragNames` takes 24.7 s and peaks at 7.99 GB, because `p384Mul` and `p384Square` are large. It is checked as three: `p384_frag_mul`, `p384_frag_square` and `p384_frag_rest` (the other nine names), joined by `p384_fragProg_eq`.

**Guards.** Every `kernel_rfl` is preceded by a concrete `#guard`. In P384Eval.lean each equation is guarded on two operand sets, one with limbs near the top of the word and one, `g3`, equal to p + 1; Select is also guarded with c = 2, where the equation still holds. P384Any.lean guards that a Select condition of 2 makes the stub decline and leaves a receiver that is neither operand. Every `decide` in `c384` has its `#guard`, and so does every name-membership `decide` (`names.contains f`) in P384Any.lean and P256Any.lean. P256Any's two stub-soundness theorems are now the generic assembly too (`ElemAny.elemStubs_sound`, `elemStubs_keys`, `stubSound_transfer`), with their statements unchanged.

### Kernel times and memory for the P-384 field layer

Each check was run alone under the watchdog in a scratch file importing the built modules. Each figure is the whole `lean` process minus the import alone (1.75 s, 1.36 GB), followed by the process's peak memory.

| check | time | peak |
|---|---|---|
| `eval_mul_lit`, `eval_mul_alias_lit`, `eval_square_lit`, `eval_square_alias_lit` | 15.5–15.8 s | 5.71–5.73 GB |
| `eval_sub_lit`, `eval_sub_alias_lit` | 1.2–1.3 s | 1.75 GB |
| `eval_add_lit`, `eval_add_alias_lit` | 0.8–0.85 s | 1.63 GB |
| `eval_select_lit`, `eval_select_alias_lit` | 0.5 s | 1.51–1.52 GB |
| `p384_frag_mul` | 14.1 s | 5.45 GB |
| `p384_frag_square` | 14.0 s | 5.42 GB |
| `p384_frag_rest` | 1.6 s | 1.87 GB |
| (one `fragProg` check, not used) | 24.7 s | 7.99 GB |
| `canon_mul_*_lit` (5) | 15.4–15.7 s | 5.74–5.76 GB |
| `canon_square_*_lit` (2) | 15.4 s | 5.71 GB |
| `canon_sub_*_lit` (5) | 1.2–1.3 s | 1.76 GB |
| `canon_add_*_lit` (5) | 0.8 s | 1.63–1.64 GB |
| `canon_select_*_lit` (5) | 0.5 s | 1.52 GB |

Whole files: GoFips140Lean/Gate/P384Eval.lean 71.0 s and 5.84 GB; GoFips140Lean/Gate/P384Any.lean 159 s and 5.96 GB; Gate/P384Rows.lean 4.4 s and 0.57 GB; Gate/P384.lean 1.8 s and 1.36 GB; Gate/ElemAny.lean 5.6 s and 1.44 GB; Phase1/P521Ref.lean 2.5 s and 0.51 GB (P224Ref and P384Ref less); Spec/Curve.lean 0.8 s and 0.45 GB. P384Eval and P384Any pass the 4 GB line and are in HEAVY_LIB of tools/build-heavy.sh. P256Any.lean, rebuilt on ElemAny, still peaks at 3.25 GB.

### The P-224 field layer

The P-384 layer at P-224, with the same theorem names under `Go.Gate.P224*` and `Go.Spec.c224`:

- GoFips140Lean/Gate/P224Rows.lean: fiat's four rows and tail are `montRow`/`montMul` at `p = Curves.p224.p`, `m' = Curves.p224.m' = 0xffffffffffffffff` (`mul_eq`), and Square, Add, Sub and Select are `montSquare`, `modAdd`, `modSub` and `modSelect`, for every limb vector. The lowest limb of P-224's prime is 1, so fiat writes no product `m * 1` and starts the `m * p` carry chain from the low word of `m * p₁` (`mul64_one`, `add64_zero_left_noCarry`); row 0 leaves out the addition into the zero accumulator. The four-limb literal lemmas are P256Rows'; `vec4_eta` is exported from P224Rows, so the other P-224 files do not open P256Rows, whose theorem names P224Rows repeats.
- GoFips140Lean/Gate/P224Eval.lean: each method run by the evaluator from `p224Prog` is the generated reference, by `kernel_rfl` over four-limb literals, distinct and aliased. The guard operand `g3` is p + 1, and Select is guarded at c = 0, 1 and 2.
- GoFips140Lean/Gate/P224.lean: the `_run` equalities (no hypothesis below p) and the `_correct` theorems (operands below p). fiat holds the 224-bit field in four 64-bit limbs, so the Montgomery radix in the statements is `R = 2^256`, not `2^224`.
- GoFips140Lean/Gate/P224Any.lean: `p224ElemStubs_sound : StubSound Nistec.p224Prog p224ElemStubs`. The fragment check is one `kernel_rfl` (`p224_fragProg_eq`, 3.3 GB), as for P-256; it needs no split. The 22 canonical runs are generated by tools/gen-elem-any.py, which now has a `p224` entry.
- GoFips140Lean/Spec/Curve.lean: `c224`, with `rInv_ok` (R⁻¹ for R = 2^256), `b_ok` (`_p224B` decodes to the SP 800-186 b, 0xb4050a85…2355ffb4), `dec_montMul`, `dec_montSquare`, `dec_modAdd`, `dec_modSub`, `oneLimbs` (the limbs fiat's `p224SetOne` writes) and `zeroLimbs`.

Every `kernel_rfl` and `decide` has a concrete `#guard` before it; a guards-only copy of P224Eval.lean (21 guards), P224Any.lean (29) and Spec/Curve.lean (33) ran first.

### Kernel times and memory for the P-224 field layer

Measured as for P-384: each check alone under the watchdog in a scratch file importing the built modules; the time is the whole `lean` process minus the import alone (1.75 s, 1.36 GB), followed by the process's peak.

| check | time | peak |
|---|---|---|
| `eval_mul_lit`, `eval_mul_alias_lit`, `eval_square_lit`, `eval_square_alias_lit` | 4.2–4.4 s | 2.67–2.70 GB |
| `eval_sub_lit`, `eval_sub_alias_lit` | 1.0 s | 1.71 GB |
| `eval_add_lit`, `eval_add_alias_lit` | 0.5 s | 1.56 GB |
| `eval_select_lit`, `eval_select_alias_lit` | 0.35 s | 1.50 GB |
| `p224_fragProg_eq` | 6.2 s | 3.32 GB |
| `canon_mul_*_lit` (5) | 4.2–4.3 s | 2.71 GB |
| `canon_square_*_lit` (2) | 4.2 s | 2.69 GB |
| `canon_sub_*_lit` (5) | 1.0–1.1 s | 1.72 GB |
| `canon_add_*_lit` (5) | 0.55–0.6 s | 1.57–1.58 GB |
| `canon_select_*_lit` (5) | 0.35–0.4 s | 1.51 GB |

Whole files: GoFips140Lean/Gate/P224Eval.lean 23 s and 2.77 GB; GoFips140Lean/Gate/P224Any.lean 50 s and 3.40 GB; Gate/P224Rows.lean 1.6 s and 0.50 GB; Gate/P224.lean 1.7 s and 1.37 GB. All are below the 4 GB line of tools/build-heavy.sh and are left to the parallel build.

### The P-521 field layer

**What is proved.**
- GoFips140Lean/Gate/P521Rows.lean: fiat's nine rows and tail are `montRow`/`montMul` at `p = Curves.p521.p`, `m' = Curves.p521.m' = 1` (`mul_eq`), so `p521MulRef` and `p521SquareRef` are `montMul` and `montSquare`; Add, Sub and Select are `modAdd`, `modSub` and `modSelect`; all for every limb vector. fiat leaves out `m := acc₀ * m'` (`m' = 1`, `mul64_one_snd`) and row 0's addition into the zero accumulator. No limb of P-521's prime is zero.
- GoFips140Lean/Gate/P521Eval.lean: `Add`, `Sub` and `Select` run by the evaluator from `p521Prog` are the generated references, by `kernel_rfl` over nine-limb literals, distinct and aliased. The guard operand `g3` is p + 1 = 2^521.
- GoFips140Lean/Gate/P521.lean: `add_run`, `sub_run`, `select_run` and their `_alias` and `_correct` forms, with P-384's statements at nine limbs.
- GoFips140Lean/Spec/Curve.lean: `c521`, with `rInv_ok` (R⁻¹ for R = 2^576), `b_ok` (`_p521B` decodes to the SP 800-186 b, 0x0051953e…1fd46b503f00), `dec_montMul`, `dec_montSquare`, `dec_modAdd`, `dec_modSub`, `oneLimbs` (2^55, the limb fiat's `p521SetOne` writes) and `zeroLimbs`.

`Mul` and `Square` were added later, split by rows: "The P-521 field multiply, split by rows", below. The rest of this subsection is the record of the refusal that came first (Amendment 1 of the design), kept because its figures are the reason for the split; Amendment 2 replaces it.

**What was refused, and why (superseded).** The evaluator checks of P-521 `Mul` and `Square` (`eval_mul_lit`, `eval_square_lit` and their aliased forms) were not stated, and with them neither were the `Mul`/`Square` gate theorems, the 22 canonical runs, the fragment check or `p521ElemStubs_sound`: the any-state stubs need all five methods. P-521's point theorems therefore had no field stubs to stand on. This was an open refusal on cost; no statement was weakened.

The design's budget for a single check is 60 s and 16 GB, aiming for 8 GB, and its route for P-521 was to measure the `Mul` check, split it row by row if it went over, and refuse with the measured numbers only if the split did not fit either. This refusal departs from that route: no P-521 `Mul` or `Square` check was run, and no row split was tried. No such check was launched, deliberately, to keep the development machine safe: the working rule on this branch was not to start a check predicted above 12 GB, a rule of the branch and not of the design, since the watchdog stops every `lean` and `lake` process at 16 GB. The grounds are an extrapolation from the measured four- and six-limb checks. The measured `Mul` evaluator check, net of the import (1.36 GB) for the time and as the whole process's peak:

| curve | limbs | highest local in fiat's `Mul` | time | peak |
|---|---|---|---|---|
| P-224 | 4 | x203 | 4.3 s | 2.70 GB |
| P-256 | 4 | x187 | 4.2 s | 2.58 GB |
| P-384 | 6 | x473 | 15.5–15.8 s | 5.73 GB |
| P-521 (estimate) | 9 | x1016 | 38–58 s | about 11–16 GB |

The third column is the highest index `N` of fiat's locals `xN` in each `Mul` (the counts of distinct names are 194, 182, 460 and 1006; the fits change by less than the rounding). The P-256 row was measured alone like the others (`eval_mul_lit`, 4.2 s and 2.58 GB), not taken from the whole file.

The projection depends on the model fitted to two points, P-224 and P-384:
- a power law in the locals, on the memory above the import (exponent 1.40): 14.1 GB peak;
- a power law in the limb count, on the memory above the import (exponent 2.9): 15.6 GB;
- linear in the locals, on the memory above the import: 11.8 GB;
- a power law in the locals, on the whole-process peak: 11.3 GB.

The P-384 time is the range of the P-384 table above ("Kernel times and memory for the P-384 field layer", `eval_mul_lit` and its three companions, 15.5–15.8 s); an earlier version of this table gave 13.8 s for the same check, which none of the P-384 table's runs reproduces, and from it a band of 33 to 45 s. The same three fits on time, from P-224's 4.3 s and P-384's 15.5 or 15.8 s: a power law in the locals 49–51 s, a power law in the limb count 56–58 s, linear in the locals 38–39 s.

So the band is about 11 to 16 GB, and the time 38 to 58 s, its top close to the 60 s budget. All of the memory band is above the 8 GB aim, and its top reaches the 16 GB hard limit; only a measured run would say where in the band the check falls. Square is the same body, and P-384's canonical `Mul` runs cost what its evaluator checks cost (5.74–5.76 GB against 5.71–5.73 GB), so the seven P-521 canonical `Mul`/`Square` runs would be in the same band. A standard CI runner has 16 GB in all, and lake builds modules side by side; it could not run such a check reliably. The cheaper checks, measured, grow slowly with the limb count and are far from the line:

| check | P-224 | P-384 | P-521 |
|---|---|---|---|
| `eval_select_lit` | 0.35 s, 1.50 GB | 0.5 s, 1.52 GB | 0.49 s, 1.54 GB |
| `eval_add_lit` | 0.53 s, 1.56 GB | 0.8 s, 1.63 GB | 1.1 s, 1.74 GB |
| `eval_sub_lit` | 1.0 s, 1.71 GB | 1.3 s, 1.75 GB | 1.4 s, 1.82 GB |

The aliased forms of all three measured the same within 0.1 s and 0.01 GB.

**What a split would take** (as judged before it was built; it was built, with the machinery described here, in "The P-521 field multiply, split by rows"). The design's fallback is to check each row as its own theorem; it was not tried then. For the evaluator check it would need a sequencing lemma through the evaluator and explicit states at the row boundaries: a lemma that `evalStmtList` on `s₁ ++ s₂` runs `s₂` from the state `s₁` leaves, carried through `runElementAt`, `runProg`, the method's call into `p521Mul` and the callee's frame, and an explicit state at each row boundary. That state holds every local declared so far (about 110 per row) and, in the canonical runs, an arbitrary store and globals as well; to keep the terms small each row lemma would have to quantify over the values of the live and dead locals. None of that machinery exists yet (the P-384 fragment check could be split only because `fragProg` is a conjunction over names), and building it for one curve's two methods is not reasonable effort at this stage. It is recorded as the route if P-521's point layer is wanted later.

**Where P521Rows came from.** Like P384Rows it is hand-maintained Lean (its text was produced by a throwaway script, not kept). Every lemma in it is checked by the kernel against GoFips140Lean/Phase1/P521Ref.lean, which `tools/shallow-go.py --check` pins to the Go source, so a slip in its text cannot pass.

**Costs** (before `Mul` and `Square` were added; the current figures are in the next subsection). Gate/P521Rows.lean 5.6 s and 0.70 GB; Gate/P521Eval.lean 10.0 s and 1.94 GB; Gate/P521.lean 1.6 s and 1.37 GB; Spec/Curve.lean, with c224 and c521, 1.0 s and 0.46 GB. None is near the 4 GB line of tools/build-heavy.sh.

### The P-521 field multiply, split by rows

The design is docs/design/specs/2026-11-03-phase1-p521-split-design.md, with its amendments; Amendment 2 of the formulas design replaces Amendment 1's refusal with this outcome.

**What is proved.** Everything the refusal above left out, with P-384's statements at nine limbs:
- GoFips140Lean/Gate/P521Eval.lean: `eval_mul_lit`, `eval_mul`, `eval_mul_alias_lit`, `eval_mul_alias` and the same four for `Square`: each method run by the evaluator from `p521Prog` is the fiat reference, for every limb vector, distinct and aliased.
- GoFips140Lean/Gate/P521.lean: `mul_run`, `square_run` and their `_alias` and `_correct` forms (`_correct` with R = 2^576).
- GoFips140Lean/Gate/P521Any.lean: the 22 canonical runs, the fragment check (`p521_fragProg`) and `p521ElemStubs_sound : StubSound Nistec.p521Prog p521ElemStubs`; Spec/Decode.lean: `c521.fieldOk`.

**The method.** Each of fiat's `p521Mul` and `p521Square` is 1510 statements. No check reduces a whole body.
1. **Generic lemmas** (GoFips140Lean/Compose/Seq.lean, no curve named). `straightLine` (no return, break, loop or call); `evalStmtList_append` (a fallthrough continues with the rest of the list); and the frame lemma `straightLine_frame`: a straight-line block that reads given expressions, each with its value, and declares only fresh names, adds the same bindings in any state where those expressions have those values, and leaves the rest of the state as it was. The reads are expressions, not names, because a row reads the words of an operand through a pointer, which is a frame pointer in a row's own check and a heap pointer in the canonical runs.
2. **Row pieces** (GoFips140Lean/Gate/P521MulRows.lean). tools/gen-p521-rows.py reads the normalized source text (`p521MulSrc`, `p521SquareSrc`), cuts each body into row 0 (142 statements: the nine loads of `arg1` and the first row), rows 1 to 8 (164 each) and the tail (56), checks the cut against the shape fiat generates (each row starts with two declarations and `bits.Mul64(x_k, arg2[8])`, reads exactly the previous row's result, and so on), and emits the pieces between GENERATED markers; `--check` runs in CI. For each row: guards that the literal is that slice of the lowered body, its length, `straightLine` and `blockOver`; a `kernel_rfl` from a small state, with free words for the row's limb, the accumulator and the operand's nine limbs (`mulRow{k}_lit`), whose right-hand side is fiat's reference row; and the row from any state by the frame lemma (`mulRow{k}`). Square's rows are the same (`squareRow{k}`).
3. **The tail.** Nine calls of `p521CmovznzU64` and nine stores through `out1`, so not straight-line. `tailAny` proves it from any state: the final subtraction as a block under the frame lemma (`tailSub`); each masked move by `cmov_pair`, proved once for any state, program and fuel; and the stores to any location outside the current frame (`stores_run`), which covers `out1` equal to either operand.
4. **The body is those pieces** (GoFips140Lean/Gate/P521BodySplit.lean, GoFips140Lean/Compose/LowerSplit.lean). In stages: the `seq_split` tactic reassociates the parsed body into the ten pieces by a propositional proof (0.08 s in the kernel); one `kernel_rfl` per piece checks its translation from a literal scope (`mulLow{j}`); the generic `fstmts_chain` and `lowerFn_of` give `p521MulFn_eq : p521MulFn = {params, body := row0 ++ … ++ tail}`. `p521MulBody` is `bodyOf p521MulFn`, not the projection `p521MulFn.body`: relating the projection to anything by unfolding reduces the whole translation, so the body is only ever rewritten with `p521MulFn_eq`.
5. **The bodies from any state** (Gate/P521Eval.lean). `mulBody` and `squareBody` chain row 0, eight `chainStep`s and `tailStep` from any state whose environment binds only the parameters, any operand pointers (equal or not) and any `out1` outside the callee's frame. fiat numbers its locals in order, and each piece declares one interval of numbers, so the rows' names are kept apart by intervals (`rowOk`, `rangeOk`, one small `decide` per piece).
6. **Composed theorems.** `mulStub`/`squareStub` answer a call `p521Mul(o, x, y)` with the reference's words; `mulCall` shows that the answer is the real call's, from `mulBody`, so `fieldStubs_sound_of` holds for any program holding fiat's three functions (`fieldStubs_sound` for `p521Prog`). The `_lit` theorems are then a `kernel_rfl` over the method wrapper and the call frame with the callee stubbed, for every result function (`mulWrap_lit` and its three companions), and a rewrite with `stubbed_eq`. The seven canonical `Mul`/`Square` runs are built the same way at the linked program's heap pointers, with any store and globals (`canon_*_wrap`, `fieldStubs_sound_link`); no relocation was needed for them.

**Tried and not used, each over budget** (measured under an inner memory cap, never committed):

| attempt | measured | replaced by |
|---|---|---|
| `p521MulFn.body.length = 1510` by `decide +kernel` | stopped at 8.25 GB after 21 s | the staged split |
| `p521MulBody := p521MulFn.body`, related to its pieces by `kernel_rfl` | past 3.6 GB in 7 s | `bodyOf` and `p521MulFn_eq` |
| row 8's names against every earlier name, as string comparisons | 24.4 s, 7.36 GB | number intervals |
| the linked program's lookups by `rfl` | 14.85 GB in the elaborator's defeq search | `lookup_append_some` |

**Each piece's time and peak.** Each check was re-run alone in a fresh `lean` process importing the built modules, under the watchdog; the time is the whole process (the import alone is 1.6–1.9 s and 1.36–1.38 GB), the peak the process's, and the kernel time from the module profile.

| piece | process time | peak | kernel |
|---|---|---|---|
| row 0, Mul and Square (`mulRow0_lit` + `row0_blockOver`) | 3.16–3.19 s | 1.71–1.74 GB | 1.57–1.59 s |
| rows 1–8, Mul and Square (16 pieces) | 3.95–4.84 s | 1.95–1.97 GB | 2.38–2.97 s |
| `tailAny` (elaboration about 7 s) | 8.66 s | 1.65 GB | — |
| `cmovFn_eq`, `cmov_pair`, `stores_run`, `tailSub_lit`, `tailSub`, `tail_parts`, `squareTailAny` | 1.63–2.32 s | 1.37–1.44 GB | — |
| translation of rows 0–8, Mul and Square (18 `kernel_rfl`s) | 3.17–4.60 s | 1.83–2.13 GB | 1.45–2.62 s |
| translation of the tail, Mul and Square | 2.30–2.40 s | 1.57 GB | 0.60–0.62 s |
| `p521Mul_shadow`, `p521Square_shadow` (`decide` over the 1510 literal statements) | 5.06–5.26 s | 2.33 GB | 3.26–3.38 s |
| `seq_split`, `promote`, `Fn_def` steps | 1.64–2.02 s | 1.36–1.47 GB | 0.00–0.27 s |
| name intervals (18 checks, run together) | 6.96 s | 1.54 GB | 0.15–0.32 s each |
| method wrappers, `mulWrap_lit` and three more | 2.66–2.94 s | 1.48 GB | 0.21–0.22 s |
| canonical `Mul`/`Square` wrappers (7) | 2.62–2.82 s | 1.48–1.49 GB | 0.20–0.23 s |
| canonical `Add`, `Sub`, `Select` runs (15) | 2.86–3.81 s | 1.59–1.86 GB | 0.54–1.53 s |
| `mulPieces_frag`, `squarePieces_frag` | 2.41–2.93 s | 1.57–1.59 GB | 0.44 s |
| `p521_frag_rest` | 4.43 s | 2.04 GB | 2.21 s |

The largest single check is `p521Mul_shadow` at 3.4 s of kernel time and 2.33 GB, against the 38–58 s and 11–16 GB extrapolated above for one whole `Mul` check. Every check is under 4 GB and 60 s, and nothing joins `HEAVY_LIB`.

**The measured whole.** The modules, each built alone by `lake build` from an empty `.lake/build` in the serial gate below ("Build time", "The P-521 split: a serial build from empty"):

| module | time | peak |
|---|---|---|
| Compose/Seq.lean | 1.5 s | 0.53 GB |
| Compose/LowerSplit.lean | 3.5 s | 1.51 GB |
| Phase1/P521Ref.lean | 2.7 s | 0.52 GB |
| Gate/P521Rows.lean | 5.9 s | 0.71 GB |
| Gate/P521MulRows.lean | 103.4 s | 3.10 GB |
| Gate/P521BodySplit.lean | 89.3 s | 2.60 GB |
| Gate/P521Eval.lean | 23.4 s | 1.96 GB |
| Gate/P521.lean | 2.1 s | 1.39 GB |
| Gate/P521Any.lean | 34.6 s | 2.11 GB |
| Gate/P521Points.lean | 20.4 s | 1.86 GB |
| Spec/Decode.lean | 0.7 s | 0.43 GB |
| Tests/NistecFormulas.lean (with the `#check`s) | 4.4 s | 1.46 GB |

The times are `lake build` wall clock, lake's start included, and the peak is the maximum resident size `/usr/bin/time -l` reports. Compose/Seq, Compose/LowerSplit and the six gate modules from P521MulRows to P521Points take 278 s of serial build between them, P521MulRows and P521BodySplit 193 s of it; the highest peak is P521MulRows' 3.10 GB.

The budget is per check, not per module (the design's amendment 8): P521MulRows and P521BodySplit hold well over two hundred checks between them, none above 2.33 GB, and stay under the 4 GB line as modules.

**Guards.** Every `kernel_rfl` and `decide` comes directly after a concrete `#guard` of the same claim. The row guards run g2·g3, g3·g2 (`g3` = 2^521) and an all-ones accumulator; P521Eval's guards run the whole 1510-statement bodies through the real evaluator, distinct and aliased; P521Any guards that a `Select` condition of 2 makes the stub decline and the real body run. Each method wrapper (`mulWrap_lit` and its three companions, the seven `canon_*_wrap`) is guarded twice: with fiat's reference as `F`, and with another `F` (the first operand) whose result is not the body's, so a stub that declined would fail a guard before the kernel check. The row run guards are weaker than they look: `g3` has one non-zero limb, so in rows 1 to 8 several products are zero under them, and a planted subtraction in place of row 1's addition `x137, x138 = bits.Add64(x84, x118, x136)` passed all three run guards (it was caught by the guard comparing the literal with the lowered body). The `kernel_rfl`s are over free words and do not depend on the guards' operands.

**Planted bugs.** tools/formula-mutations.sh plants three P-521 bugs: an operation swapped in row 0 of the shallow reference, the generator's row cut moved by one statement, and `c521`'s b changed ("The planted bugs for the point formulas", below). A row-1 bug was also planted by hand, once, to see the row guards fail: `x153, x154 = bits.Add64(x99, x134, x152)` in `p521MulRow1` made a subtraction, in a copy of P521MulRows.lean cut off before `mulRow1_lit`, run with `lake env lean -M 6000` under a 6 GB watchdog: exit 1, 7.0 s, 1.86 GB, errors at the literal-against-body guard and at two of the three run guards (g2·g3 and the all-ones accumulator; g3·g2 has the limb 0 in row 1).

### The P-521 points, at the level of formulas

**What is proved.** GoFips140Lean/Gate/P521Points.lean proves the P-521 point functions correct against the same complete formulas, with P-384's theorem names in the namespace `Go.Gate.P521Points`. Each function is run by the nistec harness (`nCall`) on `Nistec.p521Prog`. For inputs whose coordinates are below p, the run returns normally, every output coordinate is below p, and the result decoded out of the Montgomery domain (`c521.decP`) is:

| theorem | call | decoded result |
|---|---|---|
| `add_correct` | `q.Add(p1, p2)`, three distinct operands | `rcbAdd b P1 P2` (Algorithm 4) |
| `add_alias` | `q.Add(q, q)` | `rcbAdd b P P` |
| `add_alias_left` | `q.Add(q, p2)` | `rcbAdd b P1 P2` |
| `add_alias_right` | `q.Add(p1, q)` | `rcbAdd b P1 P2` |
| `double_correct` | `q.Double(p)` | `rcbDouble b P` (Algorithm 6) |
| `double_alias` | `q.Double(q)` | `rcbDouble b P` |
| `select_correct` | `q.Select(p1, p2, c)`, c = 0 or 1 | `P1` if c = 1, `P2` if c = 0 |
| `select_alias` | `p.Select(p1, p, c)`, c = 0 or 1 | `P1` if c = 1, `P` if c = 0 |

`add_alias_left` is scalar multiplication's `p.Add(p, t)`, `double_alias` its `p.Double(p)`, and `select_alias` the table lookup's `p.Select(table[i-1], p, cond)` in `p521Table.Select` (go1.24.7 p521.go); `add_alias` and `add_alias_right` are extras, calls go1.24.7 does not make. Here `b` is `c521.bF`, the constant of SP 800-186 §3.2.1.5 (`c521.b_ok`). Each `*_run` theorem states the run for every limb vector, with no hypothesis below p.

**How the runs are checked.** As for P-384, at nine limbs: `PointRun.runNistec_eq_S` with `p521ElemStubs_sound`; one `kernel_rfl` per function with the field operations abstract (`stubsF`, each operation wrapped in `eta9`), two for each `Select` form; `p521ElemStubs_eq` by `rfl`, which unfolds only the stubs. `p521Mul` and `p521Square` are reached only through `p521ElemStubs_sound`, never reduced or compared by unfolding.

**Stub declines.** None, for the reasons given for P-224 and P-384. A declined call would leave a 1510-statement fiat body inline in the stubbed run, so each `Add` and `Double` check has two more guards than P-384's: the stubbed run at other field operations (`fsub` for `Mul`, and so on) gives the `kernel_rfl`'s right-hand side at those operations, and that result differs from the one at P-521's operations. A declined call would compute with the fiat body and fail the first.

**The known answers.** 20 of the 24 P-521 `Add`, `Double` and `Select` vectors are calls these theorems state; tools/gen-formula-kat.py names the theorem in a comment before each vector in Tests/NistecFormulaKAT.lean, or says that none does (`q.Add(p, p)`, `q.Select(q, p2, c)` and `q.Select(q, q, c)`, the aliasings P-384 has no theorem for either). Tests/NistecFormulas.lean ends with a `#check` of each of the eight names, and the generator fails unless the names its comments use are exactly those checked.

**Kernel times and memory.** Each check alone in a fresh `lake env lean -M 6000` process holding the file's definitions, its guards up to that check, and that `kernel_rfl` (so the process time grows with the guards kept); kernel time from the module profile.

| check | kernel | process time | peak |
|---|---|---|---|
| `add_lit`, `add_alias_lit`, `add_alias_left_lit`, `add_alias_right_lit` | 1.33–1.39 s | 4.99–7.71 s | 1.80–1.82 GB |
| `double_lit`, `double_alias_lit` | 1.20–1.21 s | 8.30–9.10 s | 1.77–1.78 GB |
| `select0_lit`, `select1_lit`, `select_alias0_lit`, `select_alias1_lit` | 0.59–0.71 s | 8.92–10.01 s | 1.62–1.63 GB |

The field operations stay abstract, so these cost about what P-384's point checks cost. GoFips140Lean/Gate/P521Points.lean builds in 20.4 s at 1.86 GB (the serial build from empty).

### The P-224 and P-384 points, at the level of formulas

**What is proved.** GoFips140Lean/Gate/P224Points.lean and GoFips140Lean/Gate/P384Points.lean prove the P-224 and P-384 point functions correct against the same complete formulas, with P-256's theorem names in their own namespaces (`Go.Gate.P224Points`, `Go.Gate.P384Points`). Each function is run by the nistec harness (`nCall`) on `Nistec.p224Prog` or `Nistec.p384Prog`. For inputs whose coordinates are below p, the run returns normally, every output coordinate is below p, and the result decoded out of the Montgomery domain (`c224.decP`, `c384.decP`) is:

| theorem | call | decoded result |
|---|---|---|
| `add_correct` | `q.Add(p1, p2)`, three distinct operands | `rcbAdd b P1 P2` (Algorithm 4) |
| `add_alias` | `q.Add(q, q)` | `rcbAdd b P P` |
| `add_alias_left` | `q.Add(q, p2)` | `rcbAdd b P1 P2` |
| `add_alias_right` | `q.Add(p1, q)` | `rcbAdd b P1 P2` |
| `double_correct` | `q.Double(p)` | `rcbDouble b P` (Algorithm 6) |
| `double_alias` | `q.Double(q)` | `rcbDouble b P` |
| `select_correct` | `q.Select(p1, p2, c)`, c = 0 or 1 | `P1` if c = 1, `P2` if c = 0 |
| `select_alias` | `p.Select(p1, p, c)`, c = 0 or 1 | `P1` if c = 1, `P` if c = 0 |

`select_alias` is the call the table lookup makes (`p.Select(table[i-1], p, cond)`, go1.24.7 p224.go and p384.go:337): each coordinate's `Select` has its receiver and second operand in one cell. P-256's table lookup makes the same call (p256.go:462), and P256Points now has `select_alias` too, with the same shape. `add_alias_left` is scalar multiplication's `p.Add(p, t)` and `double_alias` its `p.Double(p)` (p224.go and p384.go:363-380); `add_alias` and `add_alias_right` are extras, calls go1.24.7 does not make. Here `b` is `c224.bF` or `c384.bF`, the constant of SP 800-186 §3.2.1.2 or §3.2.1.4 (`c224.b_ok`, `c384.b_ok`). Each `*_run` theorem states the run for every limb vector, with no hypothesis below p; the field operations are `montMul` and `montSquare` at the curve's `m'` (`Curves.p224.m'`, `Curves.p384.m'`), `modAdd` and `modSub`. P-224 and P-384 have no `AddAffine`, `Negate` or `Projective` (go1.24.7 p224.go and p384.go). Their `Add` and `Double` make the same field calls, in the same order and with the same operand order, as P-256's; the kernel checks pin that order, since the field operations stay abstract in them. P-521 is in "The P-521 points, at the level of formulas" above, with the same theorems.

**Points of pointers.** A P-224 or P-384 point holds `x, y, z *fiat.PNNNElement`. The harness lays a point operand out as a cell of three heap pointers, with the coordinate cells after all the operands and `_pNNNB` after them, and reads each operand back through its pointer fields (`viewOf`). GoFips140Lean/Gate/PtrPoints.lean writes that heap out as `lay` (`layoutOps_lay`, for any list of points) and proves `nCallP_of_obs`, the counterpart of `P256Points.nCall_of_obs`: the harness's result follows from what the run leaves in the first cells, provided the run leaves the point cells as they were (`ptrsKept`, by `ptrsKept_of_take`). The definitions that do not depend on the curve or on how a point holds its coordinates (`runProgS`, `runNistecS`, `runNistec_eq_S`, `obs`, `ptP`, `selP`) are in GoFips140Lean/Gate/PointRun.lean, which PtrPoints builds on; P256Points keeps its names for them as abbreviations, with its statements unchanged, so PtrPoints does not depend on P256Points.

**How the runs are checked.** As for P-256: `PointRun.runNistec_eq_S` with `p224ElemStubs_sound` or `p384ElemStubs_sound`; one `kernel_rfl` per function with the field operations abstract (`stubsF`, each operation wrapped in `eta4` or `eta6`), two for each `Select` form; `p224ElemStubs_eq` and `p384ElemStubs_eq` by `rfl`.

**Stub declines.** None. Every field call's pointer arguments are heap pointers to Elements with an empty path: a point's pointer field (one of the coordinate cells), a `new` Element, or `_pNNNB`'s cell. Any two are equal or disjoint (an aliased call passes the same coordinate cell twice), the fuel is `nistecFuel`, and every `Select` condition is the theorem's 0 or 1. A declined call would leave the fiat body inline in the stubbed run, and the `kernel_rfl` would be refused. `Set` has no stub and runs its body.

**Decoding, shared.** GoFips140Lean/Spec/Decode.lean proves `Curve.addWith_dec`, `Curve.addMixedWith_dec` and `Curve.doubleWith_dec` once for any curve, from `Curve.FieldOk` (each limb operation keeps "below p" and decodes to the operation of `Fp p`) and limbs for b below p that decode to b. `c224.fieldOk`, `c256.fieldOk` and `c384.fieldOk` (and later `c521.fieldOk`) are each curve's `dec_montMul`, `dec_montSquare`, `dec_modAdd` and `dec_modSub`. P256Points' `addL_dec`, `doubleL_dec` and `addMixedL_dec` keep their statements and are now one line each from these; the six helpers they used before (`lt_mul`, `lt_sq`, `lt_add`, `dec_mul`, `dec_sq`, `dec_add`) are removed, and `lt_sub` and `dec_sub`, which `negate_correct` uses, stay. The `_run` and `_obs` theorems stay per curve and per function: each is three to five lines around its kernel check, and the kernel check itself has to name the curve's program. The three `_map` lemmas of Spec/RCB.lean stay as they are, one per algorithm.

**Guards.** Before each `kernel_rfl`, `#guard`s on concrete limbs check the stubbed run and the real run (every field call running its fiat body) against its right-hand side at the real field operations; each `Select` form at both conditions. A guard also checks that `layoutOps true` is `lay` on concrete points, and that `nCall` gives `Add`'s result. Tests/NistecFormulas.lean checks, for each curve, the decoded specification against Go's known answers PNNNPoint.Add/6 and Double/1, with the run on the harness's pointer layout giving the vector's output; that a changed b or a changed operand no longer gives Add/6; that `Select` with a condition of 2 returns a receiver that is neither operand; and that a coordinate equal to p is not below p and decodes to 0.

Scratch negative controls, not committed: swapping `Fa` and `Fs` on the right-hand side of P-384's `add_lit`, and replacing `Fq` by `Fm a a` on the right-hand side of P-224's `double_lit`, each make the kernel refuse the declaration.

### Kernel times and memory for the P-224 and P-384 points

Each check was run alone under the watchdog, in a scratch file that imports the built module. Each figure is the whole `lean` process minus the import alone (1.76 s for P-224, 1.68 s for P-384, 1.36 GB each), followed by the process's peak.

| check | P-224 | P-384 |
|---|---|---|
| `add_lit` | 1.03 s, 1.75 GB | 1.23 s, 1.76 GB |
| `add_alias_lit` | 0.99 s, 1.73 GB | 1.13 s, 1.74 GB |
| `add_alias_left_lit` | 1.01 s, 1.74 GB | 1.22 s, 1.75 GB |
| `double_lit` | 0.89 s, 1.70 GB | 1.11 s, 1.71 GB |
| `double_alias_lit` | 0.88 s, 1.69 GB | 1.08 s, 1.71 GB |
| `add_alias_right_lit` | 1.12 s, 1.74 GB | 1.12 s, 1.75 GB |
| `select0_lit`, `select1_lit` | 0.42–0.43 s, 1.54 GB | 0.52–0.54 s, 1.55 GB |
| `select_alias0_lit`, `select_alias1_lit` | 0.47–0.48 s, 1.54 GB | 0.51–0.53 s, 1.55 GB |

P-256's `select_alias0_lit` and `select_alias1_lit`: 0.53–0.54 s and 1.56 GB each, net of its import (1.66 s).

The field operations stay abstract, so the P-384 checks cost about what P-256's do, not the 5.7 GB of P-384's field checks. Whole files (`lake env lean`): GoFips140Lean/Gate/P224Points.lean 11.3 s and 1.80 GB; GoFips140Lean/Gate/P384Points.lean 12.7 s and 1.84 GB; Gate/PtrPoints.lean 1.8 s and 1.39 GB; Gate/PointRun.lean 1.8 s and 1.37 GB; Spec/Decode.lean 0.6 s and 0.42 GB; Gate/P256Points.lean, now on Spec/Decode.lean and PointRun.lean, 14.8 s and 1.83 GB; Tests/NistecFormulas.lean 3.6 s and 1.42 GB. None reaches the 4 GB line of tools/build-heavy.sh, so nothing was added to it, and the serial part of the library build is unchanged.

### Agreement with Go on every known answer

The last section of Tests/NistecFormulas.lean (`Tests.NistecFormulas.Agree`)
checks the decoded specification against every vector of
Tests/NistecKAT.lean. It is the check of the design's "Testing" item that
catches a specification consistent with the code but wrong.

**The vectors as data.** Tests/NistecKAT.lean holds each vector as a
`#guard` that runs one call, so its values cannot be taken apart from
another module. tools/gen-formula-kat.py copies them, with no other source,
into Tests/NistecFormulaKAT.lean: the 50 operand definitions verbatim and
each of the 157 `#guard`s as one `Vec` (the function, operands, pointer
arguments, extra arguments and every operand's value after the call), in
order and with its id. The script fails unless it finds exactly 157 vectors,
each with an id and each naming its own curve's program. `--check` runs in
CI with the other generator checks.

**What is checked.** For each of the 110 vectors whose function is in the
design's table (`Add` 44, `Double` 24, `Select` 28 over the four curves;
P-256's `AddAffine` 8, `Negate` 4 and `Projective` 2), the operands and
Go's answer are read as points through the vector's pointer arguments, so
an aliased call is read as Go made it. Then the check requires what the
point theorems state of that call:

- every input coordinate below p, and a condition or flag of 0 or 1: the
  theorems' hypotheses hold, so the vector is one they speak of;
- the receiver Go left below p, decoding to the specification on the
  decoded inputs (Algorithm 4, 6 or 5, the chosen operand, y negated, or
  z one);
- every other operand left as it was.

All 110 agree. Guards also pin the counts: 157 vectors, 110 in the table,
24 of them P-521's, every function of the table with vectors, and the 47
others (`NewPNNNPoint`, `Set`, `Polynomial`, `Sqrt`, `p256AffinePoint.Negate`)
counted by function.

**P-521.** The check decodes with `c521` and evaluates Spec/RCB.lean, so
it needs no point theorem; the specification agrees with Go's P-521 `Add`,
`Double` and `Select` on all 24 of its vectors. 20 of the 24 are calls the
P-521 point theorems state, and Tests/NistecFormulaKAT.lean names the
theorem before each; the other four are aliasings no theorem states ("The
P-521 points, at the level of formulas").

**Cost.** Tests/NistecFormulaKAT.lean builds in 13 s at 1.44 GB;
Tests/NistecFormulas.lean, with this section, runs in 3.7 s at 1.43 GB
(`lake env lean`, under the watchdog); with the P-521 `#check`s and the
P521Points import added later, `lake build` takes 4.4 s at 1.46 GB.
Neither is near the 4 GB line of tools/build-heavy.sh.

### The planted bugs for the point formulas

tools/formula-mutations.sh plants eight bugs for the point formulas: three
in the formulas' algorithms, one in P-256's `select_correct`, one in each of
`c256`'s and `c521`'s b, and two in P-521's field multiply. (It also plants
four in the curve certificates, described under "The complete formulas
against affine addition".) It checks each in two ways,
and requires both to catch it:

1. **The build.** The bug is planted in a copy of the repository, made with
   its build directory (copy-on-write on APFS, 1.3 s), and the module it
   breaks is elaborated there. The build counts as catching the bug only if
   it reports an error within the declaration the bug is meant to break (the
   closed form, `c256.b_ok` or `c521.b_ok` or the guard before it,
   `select_correct`, `row0_eq`, or the guards of `mulRow0_lit`); a failure
   anywhere else counts as not caught, which a scratch run with the wrong
   declaration named confirmed. The files are then restored, so each bug is
   planted alone; the repository is never written. The two P-521 field
   bugs and the two changed b are not run by `lake build`: Lean goes on
   elaborating after a failing `#guard`, so a later `kernel_rfl` or
   `decide` would be handed a false claim, and one such run reached
   7.2 GB. Their module's file is cut off after the expected declaration,
   or before a `kernel_rfl` or `by decide` behind its guard (so `b_ok`'s
   `decide` on a false equation never runs), and elaborated with
   `lake env lean -M 6000`. The four bugs still run by `lake build` break
   `grind` proofs and a tactic proof, not decisions.
2. **A second check.** For the formulas and the curves' b, the known
   answers: the agreement section is copied into a scratch file with the
   same bug and run. For a bug in an algorithm, the scratch file carries its
   own copy of Spec/RCB.lean's algorithms (everything before the closed
   forms), so the check does not depend on the proofs the bug breaks. For
   the swapped P-521 row operation, the 16 P-521 `Mul` and `Square` known
   answers of Tests/FiatKAT.lean, run on a scratch copy of the shallow
   reference with the bug. For the moved row cut, which no known answer
   reads, the generator: `gen-p521-rows.py --check` must refuse the block
   with the moved cut, and the generator with its cut moved must refuse the
   source.

The unchanged copy must build, the cut-off files must elaborate, every
vector must agree and the generator must pass first. The whole run, under a
copy of the watchdog with its limit lowered to 6 GB: 80 s, exit 0, peak
1.83 GB (the build of P256Points with `select-flip`).

| bug | the build (exit, peak) | the second check |
|---|---|---|
| `add-op`: Algorithm 4 step 8, `t3 ← t3 − t4` an addition | Spec.RCB fails: `grind` cannot prove `rcbAdd_closed` | 44 of 110 disagree: every `Add` vector of the four curves |
| `mixed-op`: Algorithm 5 step 13, `X3 ← Y3 − Z3` an addition | Spec.RCB fails: `rcbAddMixed_closed` | 5 of the 6 `AddAffine` vectors with infinity 0 |
| `double-op`: Algorithm 6 step 9, `Y3 ← Y3 − Z3` an addition | Spec.RCB fails: `rcbDouble_closed` | 20: every `Double` vector but the doubling of infinity, per curve |
| `c256-b`: the last hex digit of `c256`'s b, 0x…604b to 0x…604c | Spec/Curve.lean, cut off before `c256.b_ok`'s `decide`, fails: the guard before it (1, 0.44 GB) | 18: P-256's `Add` (8), `AddAffine` (5) and `Double` (5) |
| `select-flip`: `if c = 1` read as `if c = 0` | Gate.P256Points fails: `select_correct`'s proof | 24: every `Select` vector but `q.Select(q, q, 1)`, 6 per curve |
| `c521-b`: the last hex digit of `c521`'s b, 0x…3f00 to 0x…3f01 | Spec/Curve.lean, cut off before `c521.b_ok`'s `decide`, fails: the guard before it (1, 0.45 GB) | 13: P-521's `Add` (8) and `Double` (5) |
| `p521-row-op`: in row 0 of the P-521 shallow reference, `(x30, x31) := add64 x25 x22 x29` a subtraction | Gate/P521Rows.lean, cut off after `row0_eq`, fails: its closing `rfl` (1, 0.44 GB) | 10 of the 16 P-521 field vectors: `Mul` 5, `Square` 5 |
| `p521-cut`: the row cut moved by one statement, row 0's last addition opening row 1 | Gate/P521MulRows.lean, cut off before `mulRow0_lit`, fails: both of its run guards (1, 1.51 GB) | the generator: `--check` refuses the moved block (exit 1); with its row-0 length 141 and tail 57 it refuses the source, "row 1 does not start at statement 141" (exit 1) |

The exits and peaks of the rest, in this run: `add-op`, `mixed-op` and
`double-op` exit 1 at 0.49–0.51 GB, `select-flip` exit 1 at 1.83 GB; each
known-answer scratch run 1.38 GB, the P-521 field scratch run 0.51 GB.

For `select-flip` the build plants the bug in the statement of P-256's
`select_correct`, and the known answers in the check's own `Select` clause,
which shows that clause is pinned by Go's answers. The vectors a bug leaves
agreeing are ones whose answer it does not change: for `mixed-op`, the two
`AddAffine` vectors with infinity 1 and infinity plus the affine generator;
for `double-op`, the doubling of infinity; for `select-flip`,
`q.Select(q, q, 1)`; for `c256-b`, the three sums and the doubling that
involve infinity, and the three `AddAffine` vectors just named; for
`c521-b`, likewise the three sums and the doubling that involve infinity,
and every `Select` vector; for `p521-row-op`, the six field vectors on
which the subtraction and the addition agree, because the word and the
carry they take are zero there (every vector with the operand 0 among
them). `add-op`
changes every `Add` vector, infinity plus infinity included.

## The complete formulas against affine addition

The point theorems ("The nistec point formulas") stop at the complete
formulas: the decoded result of `Add`, `Double` and `AddAffine` is what
Algorithms 4, 6 and 5 of eprint 2015/1060 give on the decoded inputs. This
piece proves that, on the curve, those formulas compute the
chord-and-tangent sum, and chains that to the Go functions. Design:
docs/design/specs/2026-11-03-phase1-nistec-group-law-design.md, with its
amendments.

### What is proved

**The reference.** Spec/Weierstrass.lean, over `Fp p` with a = −3:
`OnCurve b x y` (y² = x³ − 3x + b); `ProjOnCurve b P` (Y²Z = X³ − 3XZ² + bZ³
and not the all-zero triple); `NoRoot p b` (x³ − 3x + b has no root in
`Fp p`); `Aff p = Option (Fp p × Fp p)`, `none` the point at infinity;
`affAdd b`, chord-and-tangent addition with `none` as identity and
P + (−P) = `none`; `toAff`, `none` when Z = 0 and (X·Z⁻¹, Y·Z⁻¹) otherwise.
Spec/Prime.lean has `IsPrime`, Fermat's little theorem over `Fp p` (by
permuting the non-zero residues), `Fp.inv a = a^(p−2)` and the absence of
zero divisors.

**The generic theorems** (Spec/RCBGroup.lean), for `IsPrime p`, `3 < p`,
`NoRoot p b` and inputs with `ProjOnCurve b`:

| theorem | statement |
|---|---|
| `rcbAdd_onCurve`, `rcbAdd_aff` | `ProjOnCurve b (rcbAdd b P Q)`; `toAff (rcbAdd b P Q) = affAdd b (toAff P) (toAff Q)` |
| `rcbDouble_onCurve`, `rcbDouble_aff` | the same for `rcbDouble b P`, against `affAdd b (toAff P) (toAff P)` |
| `rcbAddMixed_onCurve`, `rcbAddMixed_aff` | for `OnCurve b x y`, the same for `rcbAddMixed b P x y`, against `affAdd b (toAff P) (some (x, y))` |

These hold for every representative: Go's points are never normalised, and
the inputs may have any non-zero Z, or Z = 0 (the point at infinity).

**The four curves** (Gate/Group.lean): `cNNN_prime : IsPrime cNNN.p`,
`cNNN_p_gt_three : 3 < cNNN.p` and `cNNN_noRoot : NoRoot cNNN.p cNNN.bF` for
P-224, P-256, P-384 and P-521.

**The Go functions** (Gate/Group.lean). Nine corollaries, each keeping the
call exactly as its point theorem states it:

| theorem | hypotheses | conclusion |
|---|---|---|
| `pNNN_add_aff` (four curves) | `P1`, `P2` below p, each decoding to a point with `ProjOnCurve` | the call returns some `R` below p, `ProjOnCurve` of its decoding, and `toAff` of it is `affAdd` of the inputs' |
| `pNNN_double_aff` (four curves) | `P` below p, on the curve | the same, against `affAdd` of `P` with itself |
| `p256_addAffine_aff` | `inf = 0 ∨ inf = 1`, `P` below p and on the curve, the affine operand below p, and `inf = 0 →` it is `OnCurve` | with `inf = 1` the result decodes to `P`, as `addAffine_correct` says; with `inf = 0` it is on the curve and is the mixed sum |

Every footprint is within `{propext, Classical.choice, Quot.sound}`.

### What is not proved

- **Associativity.** The theorems say the formulas agree with `affAdd`; they
  do not say `affAdd` is associative, so nothing here says the points form
  a group. A `#guard` checks associativity on all 4913 triples of one small
  curve (p = 11, b = 1), which is a test and not a proof.
- **Inputs off the curve.** The corollaries need `ProjOnCurve` (and
  `OnCurve` for `AddAffine`'s affine operand); off the curve only the
  formula-level point theorems speak.
- **Everything the point theorems leave out.** The calls are still on the
  known-answer harness's layout. `Select`, `Negate` and `Projective` already
  state exact results and have no corollary. Scalar multiplication,
  `Invert`, `Sqrt`, `Bytes` and `SetBytes` have no theorem.

### How the generic theorems are proved

- **Scaling.** Algorithm 4's closed form is bihomogeneous of degree (2, 2):
  `rcbAdd_smul` scales P by k and Q by m and the result by k²m². `toAff`
  ignores a non-zero scale, so inputs with Z ≠ 0 reduce to Z = 1.
- **Infinity.** On the curve, Z = 0 forces X = 0 and Y ≠ 0. `rcbAdd_inf_left`
  and `rcbAdd_inf_right` show the result is the other input scaled by
  P.y²·Q.y or P.y·Q.y², non-zero because `NoRoot` rules out Y = 0 on the
  curve.
- **The affine cases**, P = (x₁, y₁), Q = (x₂, y₂):
  - x₁ ≠ x₂ (chord): Z₃² is the homogenised cubic at x(P − Q) with
    denominator (x₁ − x₂)² (`chord_z_sq`), so `NoRoot` gives Z₃ ≠ 0;
    `chord_x` and `chord_y` are the chord formulas with denominators cleared.
  - x₁ = x₂, y₂ = −y₁ (P + (−P)): Z₃ = X₃ = 0, and Y₃ = (2y₁)³·y(2P). Y₃
    vanishes exactly at points of order 4, so y₁ ≠ 0 is not enough: Y₃² is
    the homogenised cubic at x(2P) (`neg_y_sq`), and `neg_case_y_ne_zero`
    takes Y₃ ≠ 0 from `NoRoot` there. A guard pins a curve with a root
    (p = 11, b = 3, P = (5, 5)) where the triple is (0, 0, 0).
  - x₁ = x₂, y₂ ≠ −y₁ (tangent): the curve equations give y₂ = y₁, the
    branch condition y₁ ≠ −y₁ gives y₁ ≠ 0, and Z₃ = 8y₁³.
- **The shape of the result.** Each case shows R = (x₃ : y₃ : 1) scaled by
  Z₃, with (x₃, y₃) `affAdd`'s chord or tangent sum, and proves (x₃, y₃) on
  the curve with the slope's denominator inverted (degree about 6). The
  projective curve equation of R proved outright, modulo both curve
  equations, is a degree-12 identity: `grind` proved it only with
  `maxRecDepth 20000`, in 10.5 s and 2.2 GB, in a scratch test, and it is
  not used.
- **Doubling and mixed addition.** On the curve `rcbDouble b P = rcbAdd b P P`
  (X and Y agree as polynomials, Z modulo the curve equation), and
  `rcbAddMixed b P x y = rcbAdd b P (x : y : 1)` outright.
- Every identity is plain `grind` over standalone lemmas with no
  disjunction in context; no explicit multipliers were needed. One identity
  (`chord_z_sq`) failed inline, where `grind` case-split on the hypotheses
  in context, and passed in under 1 s as its own lemma.

### The certificates, and how they are checked

**Primality** (Spec/Pocklington.lean). A `PrimeCert` is `.small n`, accepted
when 2 ≤ n < 2^16 and trial division finds no factor, or
`.pock n a [(q, k, cert), …]`, accepted when each sub-certificate is accepted
and is about its q, gcd(a^((n−1)/q) − 1 mod n, n) = 1 for each q,
F = ∏ q^k divides n − 1, n < F², and a^(n−1) ≡ 1 mod n. `checkPrime_sound`
proves Pocklington's criterion without element order: for a prime r ∣ n,
a^(n−1) ≡ 1 and a^(r−1) ≡ 1 mod r, so a^g ≡ 1 mod r with
g = gcd(n − 1, r − 1); a listed q dividing (n − 1)/g would put r in the gcd
above, so F ∣ g ∣ r − 1, r > F and r² > n. Modular powering is
`powMod` by repeated squaring on the exponent's bits.

**No root** (Spec/NoRoot.lean). With f = x³ − 3x + b, `checkNoRoot`
computes g = x^p mod f by repeated squaring on coefficient triples
(x³ = 3x − b). At a root r of f, evaluation respects multiplication mod f,
so g(r) = r^p = r by Fermat, and r is a root of h = g − x. The certificate
gives A = a1·x + a0, B = b2·x² + b1·x + b0 and a constant c with
A·f + B·h = c, checked coefficient by coefficient in degrees 0 to 4, and
c ≢ 0 mod p; at r it reads 0 = c. A double root is a root, so `NoRoot` also
makes the curve non-singular.

**The data** (tools/gen-certs.py, tools/certs/<curve>.json,
GoFips140Lean/Generated/Certs.lean). Each JSON file records, for p and every
number whose primality the certificate needs, a fully factored part F of
n − 1 with F² > n. `--emit` writes Certs.lean from it: the least witness
meeting every Pocklington condition at each node, and the Bezout
coefficients by the extended Euclidean algorithm over F_p. `--check`
(run in CI) recomputes every condition in Python from the JSON, checks p
and b against Spec/Curve.lean, and fails if Certs.lean is not what `--emit`
writes. Certificate depths: P-224 1, P-256 5, P-384 5, P-521 2.

**Where the factors come from.** P-224's, P-256's and P-521's were found by
`--factor` (trial division and Brent's Pollard rho, pure Python), in 0.0 s,
3.3 s and 14.9 s. P-384's were not: p − 1 = 2·19·67·807145746439·P101, and
P101 − 1 = 2⁴·11³·8389·38557·312289·1357291859799823621·
529709925838459440593·(a 44-digit prime), whose 60- and 69-bit factors are
beyond pure-Python rho within its time limit. These two factor lists are a
published factorisation, taken from factordb.com (status "fully factored")
and recorded by hand in tools/certs/p384.json, whose "how" field says so;
the lists of the smaller primes were produced by the generator, and the
44-digit factor is not needed. Nothing in the data is trusted: the kernel
checks every factor's certificate and every condition. `--factor p384`
cannot regenerate the file.

**In the kernel.** Gate/Group.lean proves each fact by `decide +kernel` on
`checkPrime pNNNPrime && pNNNPrime.n == cNNN.p` or
`checkNoRoot cNNN.p cNNN.b pNNNRoot`, after a `#guard` of the same
expression, then applies the soundness theorem; `cNNN.bF` is definitionally
`Fin.ofNat cNNN.p cNNN.b`, the form `checkNoRoot_sound` concludes with.
Plain `decide` exceeds the elaborator's recursion depth evaluating these
terms; `decide +kernel` leaves the evaluation to the kernel and adds no
axiom.

**Rejection.** Guards in Spec/Pocklington.lean reject a certificate with
F² ≤ n, a wrong witness, a forged factor list for a composite, the
Carmichael number 561 with base 2, a sub-certificate about the wrong
number, an exponent too high and a failing nested certificate. Guards in
Spec/NoRoot.lean reject each of the six certificate fields off by one, the
all-zero certificate, c ≡ 0, a cubic with a root and a split cubic. The
planted bugs below do the same for the four curves' certificates.

### Tests

- Spec/Weierstrass.lean, p = 11, b = 1 (16 affine points and infinity):
  `affAdd` closed, with identity, commutative, with inverses, and
  associative on all 4913 triples; `toAff` and scaling on every
  representative with Z ∈ {2, 7} and at infinity.
- Spec/RCBGroup.lean, p = 11: the chord, tangent and P + (−P) identities on
  every pair and point; on 50 projective points (each affine point at
  Z = 1, 2 and 7, and two representatives of infinity) `rcbAdd` agrees with
  `affAdd` on all 2500 pairs, `rcbDouble` on all 50, `rcbAddMixed` on
  50 × 16, with the scaling lemmas on every pair.
- Tests/NistecFormulas.lean: P-256's `Add`/6, `Double`/1 and `AddAffine`/1
  (inputs or results with Z ≠ 1) give the affine sums, and `AddAffine` with
  `inf = 1` leaves the projective input. `Tests.NistecFormulas.AffineLaw`
  checks, for each of the four curves, the 17 `Add` and `Double` vectors of
  Tests/NistecKAT.lean (8 with an input whose decoded Z is neither 0 nor
  1): Go's result is on the curve and its affine image is `affAdd` of the
  inputs'.

### Measurements

Each module built or elaborated alone (`lake build`, or `lake env lean` for
the Spec/Prime and Spec/Weierstrass rows) under the watchdog (`/usr/bin/time -l`,
maximum resident set size):

| module | time | peak |
|---|---|---|
| Spec/Prime.lean | 0.82 s | 0.44 GB |
| Spec/Weierstrass.lean | 2.1 s | 0.43 GB |
| Spec/RCBGroup.lean | 3.66 s | 0.69 GB |
| Spec/Pocklington.lean | 1.39 s | 0.48 GB |
| Spec/NoRoot.lean | 0.84 s | 0.46 GB |
| Generated/Certs.lean | 2.5 s | 0.43 GB |
| Gate/Group.lean | 3.0 s (6 s with lake) | 1.69 GB (the process imports the point modules) |

The slowest `grind` step in Spec/RCBGroup.lean takes 0.61 s, and the slowest
theorem of the identities, `affine_triple_ne_zero`, 0.89 s.

The certificate checks, each in its own scratch file under `-M 6000`
(kernel time from the profiler; the import alone is 0.50 s and 0.40 GB):

| curve | `cNNN_prime` | `cNNN_noRoot` |
|---|---|---|
| P-224 | 93 ms, 0.44 GB | 38 ms, 0.42 GB |
| P-256 | 392 ms, 0.51 GB | 40 ms, 0.42 GB |
| P-384 | 438 ms, 0.52 GB | 75 ms, 0.44 GB |
| P-521 | 1.23 s, 0.66 GB | 119 ms, 0.45 GB |

Each `cNNN_p_gt_three` takes under 1 ms. All are far inside the 60 s and
4 GB budget.

### The planted bugs for the certificates

tools/formula-mutations.sh plants four bugs in the curve certificates, in
the same way as its bugs for the point formulas ("The planted bugs for the
point formulas"): each in a copy of the repository, never in the repository
itself. Three are planted in GoFips140Lean/Generated/Certs.lean (the module
is rebuilt in the copy with the bug); the changed b is planted in the check
of Gate/Group.lean, since b is not part of the certificate. In each case
Gate/Group.lean is cut off before the `decide +kernel` of the affected fact,
keeping the `#guard` before it, and elaborated with `lake env lean -M 6000`,
so the false claim never reaches the kernel. The run counts as catching the
bug only if the error is in that guard or theorem. The second check runs
tools/gen-certs.py's own Python checks (`check_prime`, `check_root`, the
kernel's conditions written again) on the certificate built from the JSON
with the same bug; they must accept the unchanged certificate and reject the
planted one. Cut off unchanged, each Gate/Group.lean prefix elaborates
(exit 0, peak 1.42 to 1.67 GB), and `gen-certs.py --check` passes on the
unchanged copy.

| bug | the build (exit, peak) | the second check |
|---|---|---|
| `p256-witness`: P-256's witness for p lowered from 6 to 5 (the generator picks the least witness that works, so 5 fails a condition) | Gate/Group.lean, cut off before `c256_prime`'s `decide +kernel`, fails at the guard before it (1, 1.42 GB) | rejected with witness 5 |
| `p384-drop`: P-384's 101-digit prime factor of p − 1 dropped with its certificate, so F² < p | the guard before `c384_prime` (1, 1.50 GB) | rejected with the factor dropped |
| `p521-root-b`: P-521's no-root check run with b + 1 and the certificate unchanged | the guard before `c521_noRoot` (1, 1.67 GB) | rejected with b + 1 |
| `p224-bezout`: P-224's Bezout coefficient a0 one more | the guard before `c224_noRoot` (1, 1.42 GB) | rejected with a0 + 1 |

The whole script, all twelve bugs, under a copy of the watchdog with its
limit lowered to 6 GB: 252 s, exit 0, peak 1.84 GB (the build of P256Points
with `select-flip`). The eight bugs for the point formulas are caught as
before, with the same counts of disagreeing vectors.

### The gate at the end of the piece

Every module of `GoFips140Lean`, `DSLean` and `Tests` (168) was built by
name, one at a time and in import order, each under the watchdog; all were
already current except DSLean's example file. Then:

- `SERIAL_BUILD=1 tools/check-axioms.sh`: PASS, 1722 library and 118
  `Tests/` theorems, `ALLOW_NATIVE` empty; 1083 s, peak 1.46 GB (most of the
  time is the per-module elaboration of the `Tests/` check files).
- every generator `--check` CI runs (`normalize-go.py --check`,
  `--check-scope` and `--selftest`, `shallow-go.py`, `gen-elem-any.py`,
  `gen-p521-rows.py`, `gen-formula-kat.py`, `gen-certs.py`): pass.
- `lake test`: exit 0 (every module replayed, 0.9 s).
- tools/formula-mutations.sh: PASS, as above.

## nistec point calls from any state

The point theorems ("The nistec point formulas") are about calls made on the
known-answer harness's heap layout. This piece proves, for each curve, point
stubs that are sound from any state, as the field stubs are ("Patched calls,
and the field methods from any state"), so that a later proof (scalar
multiplication, for example) can take each point call as one step. Design:
docs/design/specs/2026-11-04-phase1-nistec-point-any-design.md, with its
amendments.

### What is proved

For each curve, a list of stubs and its soundness:

| theorem | stubs |
|---|---|
| `p224PointStubs_sound : StubSound p224Prog p224PointStubs` | `P224Point.Add`, `Double`, `Select` |
| `p256PointStubs_sound : StubSound p256Prog p256PointStubs` | `P256Point.Add`, `Double`, `Select`, `AddAffine`, `Negate`, `p256AffinePoint.Projective` |
| `p384PointStubs_sound : StubSound p384Prog p384PointStubs` | `P384Point.Add`, `Double`, `Select` |
| `p521PointStubs_sound : StubSound p521Prog p521PointStubs` | `P521Point.Add`, `Double`, `Select` |

These are the 15 functions with formula theorems. `StubSound prog stubs`
(GoFips140Lean/Compose/Calls.lean) says that every answer a stub gives to a
call `f k args st`, from any state `st`, is the run of `f`'s body,
`invoke prog (callWith prog k) f args st`; so by `stubbed_eq`, the program
run with these stubs is the program run without them, at every fuel. The
theorems are in GoFips140Lean/Gate/P224PointAny.lean … P521PointAny.lean.

**When a stub answers.** A stub answers only when all of these hold, and
otherwise declines, so the body runs:

- the pointer arguments are heap pointers `hptr c q` (a path `q` may lead
  into an array or struct cell, as for a table entry) to points of the
  function's kinds: on P-256 projective or affine points of Elements, on
  P-224, P-384 and P-521 points whose three fields are heap pointers to
  Elements; a frame pointer is declined;
- the way the pointer arguments coincide is one the canonical runs cover:
  the patterns of the existing `*_run` theorems (for `Add` all distinct,
  q = p1, q = p2 (not on P-256), all the same; for `Double` distinct and
  q = p; for `Select` distinct and q = p2; for `AddAffine` distinct and
  q = p1; one operand for `Negate` and `Projective`);
- the roots the call touches (each distinct point, every coordinate cell on
  the pointer layout, and the b cell) are pairwise disjoint, so the receiver
  cannot alias the b cell and no two points can share part of their cells;
- the globals bind `_pNNNB` to a cell holding an Element whose limbs are
  b's;
- the call has at least the canonical run's fuel (3);
- a `Select`, `Negate` or `AddAffine` condition is 0 or 1;
- every operand whose limbs the formula theorems constrain has limbs below
  p.

**The answer.** The receiver's pointer is returned (for `Projective`, a
pointer to the point it makes); the receiver's cells hold the limb-level
result the formula theorems name (`addL`, `doubleL`, the chosen point,
`addMixedL` or the input for `AddAffine`, the negated or unchanged point for
`Negate`); every other location is as it was; and the heap is extended,
after every cell it already has, by exactly the cells the body makes, with
their contents at return (`addCells`, `doubleCells`, `addAffineCells`,
`negateCells`, Projective's new point; on the pointer layout the generic
`rcbAddCells` and `rcbDoubleCells`). The frames, environment and globals are
unchanged, and so is the store.

The decoded meaning of the answer comes from the existing limb-level
theorems (`addL_dec`, `doubleL_dec` and their siblings): for operands below
p, `addL P1 P2` decodes to `rcbAdd` of the decoded operands, and so on. No
theorem yet restates `add_correct` and its siblings, or the affine
corollaries of Gate/Group.lean, for a call from any state: the parts are
proved, the corollaries are not written.

### How it is proved

- **Canonical runs over free globals.** For each function and each aliasing
  pattern, `*_canon` states the run of the real program
  (`callWith pNNNProg (m + 3)`) from a canonical state: the operands' cells
  (on the pointer layout, the point cells then the coordinate cells), then
  the b cell, no frames, any store, and globals `(_pNNNB, bcell) :: g` with
  `g` free. The final heap is stated whole, made cells included. Each is
  derived from `*_lit` `kernel_rfl` checks over all limbs, the fuel, the
  store and `g`, with the field operations abstract, the field stubs taken
  out by `stubbed_eq` and `pNNNElemStubs_sound`. Free globals are written as
  a binding in front of a free list because the kernel cannot reduce a
  lookup in a free list.
- **Relocation with allocation** (GoFips140Lean/Compose/RelocAlloc.lean).
  `RelocA` extends Compose/Reloc.lean's relocation: canonical cell i < n
  goes to its root (a cell and a path), and canonical cell n + k, made during
  the run, goes to real cell L₀ + k, L₀ the real heap's length at the call.
  `RelA` relates a canonical state to a real one: environment and frames
  moved as before, the real heap the starting heap with the root cells put
  at their roots followed by the made cells, the canonical globals
  `(bname, cb) :: G` against the real `G`, which must bind `bname` to the
  real cell cb moves to. `fragPt` extends the field's `fragE`/`fragS` with
  `new`, a call whose pointer result goes to a local (or is discarded), and
  a read of the package variable `bname` as a whole right-hand side; a read
  of any other package variable, or a nested one, is outside it.
  `invoke_topA` carries a canonical run to any state whose roots are
  pairwise disjoint and whose globals bind `bname` to the moved b cell. The
  expression and statement lemmas of Compose/Reloc.lean were generalised over
  the relation (`RelOps`, `CallsSimG`) to be reused here; their statements
  did not change.
- **The generic stub** (GoFips140Lean/Compose/PointStub.lean). `pointStub n
  bL ltp lay sh F bName fuel` decodes the call, checks the conditions above,
  and writes `F`'s answer without running anything; `pointStub_sound`
  proves it sound from `PointCanon`, the statement that each listed pattern's
  canonical run gives `F`'s answer, for the inline layout (P-256) and the
  pointer layout (P-224, P-384, P-521).
- **The fragment check.** Each curve checks in the kernel that every
  function its point code reaches (the point functions, the Element methods,
  `pNNNB`, and the fiat functions behind them, listed literally) is in the
  program and in `fragPt` for `_pNNNB`. P-256 does it in one check. P-224,
  P-384 and P-521 split it in five parts (`FragPtProg.of_parts`): as one
  check P-224's peaked at 3.64 GB. P-384's and P-521's `Mul` and `Square`
  parts are not checked again: `fragPtSub_of_fragS` derives them from the
  field layer's kernel-checked `p384_frag_mul`/`_square` and
  `p521_frag_mul`/`_square`, since checking `p384Mul` directly peaked at
  5.5 GB (the cost is lowering its 694 statements in the kernel).

### Tests

Per curve, in the PNNNPointAny file:

- before each `*_lit` check, the same claim on concrete limbs (fuel m = 0 and
  4, each condition separately), and the real run (every fiat body running)
  with the exact final heap; below the canonical fuel the run differs;
- stub guards on a state unlike the harness: a frame below the call and an
  environment, unrelated cells before, between and after the points, points
  inside an array cell, extra package variables, and, on the pointer layout,
  coordinate cells scattered through the heap, two of them inside one array
  cell. Each answered call checks that the stub's answer equals the body's
  run, and that the program run with the field and point stubs equals the
  run without them; one exact-answer guard per curve checks the heap cell by
  cell;
- decline guards: the receiver is the b cell; each of the receiver's
  coordinates is the b cell (all three, for `Add`, `Double` and `Select`, on
  P-384 and P-521); another operand's coordinate is the b cell; two points
  share a coordinate cell; a point's two coordinates share a cell; an operand
  is the array cell holding the receiver; patterns with no canonical run;
  conditions 2 and −1; wrong arity or argument kinds; `_pNNNB` unbound, bound
  to a cell that is not an Element (shadowing a correct binding), or to an
  Element whose limbs are not b's; a limb not below p; fuel below 3.

Compose/PointStub.lean runs the generic stub on toy programs in both
layouts, and Tests/Compose.lean checks the relocation of a run that makes a
cell and reads a package variable against the real run from a state with a
frame, cells around the roots and a root inside an array cell.

### Measurements

Each check measured alone (a scratch copy with every other kernel check an
axiom), whole `lean` process under the watchdog, `/usr/bin/time -l`:

| check | time | peak |
|---|---|---|
| P-256 `p256_fragPtProg_eq` | 14.5 s | 3.76 GB |
| P-256 canonical checks (16) | 7.0–7.6 s each | 1.63–1.81 GB |
| P-224 fragment parts (5) | 5.0–8.5 s | 1.53–2.63 GB |
| P-224 canonical checks (10) | 5.1–5.9 s | 1.60–1.79 GB |
| P-384 fragment parts (3) | 2.6–3.8 s | 1.55–1.88 GB |
| P-384 canonical checks (10) | 2.5–3.5 s | 1.61–1.82 GB |
| P-521 fragment parts (3) | 2.6–4.0 s | 1.59–2.02 GB |
| P-521 canonical checks (10) | 2.5–3.4 s | 1.62–1.83 GB |

The import baselines are 6.5 s / 1.52 GB (P-256), 4.6 s / 1.44 GB (P-224)
and 2.8 s / 1.43 GB (P-384, P-521). Rejected: P-224's fragment as one check
(9.2 s, 3.64 GB, near the line) and P-384's `Mul` or `Square` alone (16.9 s,
5.5 GB).

Module builds (`lake build` by name, alone): Compose/RelocAlloc 2.1 s,
0.54 GB; Compose/PointStub 3.1 s, 1.52 GB; Gate/P256PointAny 28.0 s,
3.77 GB; Gate/P224PointAny 23.3 s, 2.66 GB; Gate/P384PointAny 18.5 s,
1.89 GB; Gate/P521PointAny 25.0 s, 2.03 GB. Every check is under 60 s and
4 GB; P-256's fragment check, at 3.76 GB, has the least margin.

### What this does not cover

- **Calls outside the conditions run their body.** A call the stubs decline
  (points that partly overlap, the receiver on the b cell, an unlisted
  aliasing pattern, an operand not below p, a frame pointer) runs the
  function's body, so the stubbed program is still the real program, but
  nothing here says what such a call computes.
- **No restated formula or affine theorems.** The stubs answer with the
  limb-level results; the decoded formula and affine-sum statements for a
  call from any state are one step away (above) and not written.
- **Scalar multiplication, the table lookups (`p256Table`, `SelectInto`),
  `Invert`, `Sqrt`, `Bytes`, `SetBytes` and associativity** have no theorem.
  The stubs are the step a proof of scalar multiplication would take each
  point call by.

### The planted bugs for the point calls

tools/formula-mutations.sh plants three bugs, each in a copy of the
repository, elaborated with `lake env lean -M 6000` on the file that holds
its guards, cut off before the next proof or kernel check after them. These
bugs have no second check: what catches each is its failing `#guard`s, and
the run counts only if every error it reports is a failing guard between the
guards' first and last line, and it ended as Lean ends on errors (exit 1,
with no sign of the memory cap, a kill or a watchdog). Cut off unchanged,
each file elaborates. `MUTATIONS="…" tools/formula-mutations.sh` runs only
the named bugs (the three alone: 127 s, all caught).

| bug | the run (exit, peak) |
|---|---|
| `fresh-base`: the relocation of Tests/Compose.lean's allocating run with its first fresh real cell one past the real heap's end | Tests/Compose.lean, cut off before its fragment guards: 2 guards fail, the first the fresh cell's moved pointer (1, 1.44 GB) |
| `p256-add-double`: P-256's `Add` stub answering with `doubleL P1` | the guards of Gate/P256PointAny.lean, cut off before its soundness proofs: 4 guards fail, the answered `Add` calls and the exact `Add` answer (1, 3.77 GB) |
| `p384-no-disj`: P-384's stubs on a copy of `pointStub` whose checks leave out the disjointness of the roots | the guards of Gate/P384PointAny.lean, cut off before its soundness proofs: 13 decline guards fail (1, 1.88 GB) |

The whole script, now fifteen bugs, under the copy of the watchdog with its
limit lowered to 6 GB: 203 s, exit 0, peak 3.77 GB (Gate/P256PointAny.lean,
whose kernel checks before the guards still run). The twelve earlier bugs
are caught as before, each by its build and its second check.

### The gate at the end of the piece

Every module of `GoFips140Lean`, `DSLean` and `Tests` (174) was built by
name, one at a time and in import order, each under the watchdog; 12 were
out of date (Spec/Prime and the modules after it, the root module, and four
`Tests/` modules), the slowest Gate/Group.lean at 11.1 s and 1.70 GB. Then:

- `SERIAL_BUILD=1 tools/check-axioms.sh`: PASS, 1977 library and 118
  `Tests/` theorems (255 library theorems more than before this piece),
  `ALLOW_NATIVE` empty; 606 s, peak 1.47 GB.
- every generator `--check` CI runs (`normalize-go.py --check`,
  `--check-scope` and `--selftest`, `shallow-go.py`, `gen-elem-any.py`,
  `gen-p521-rows.py`, `gen-formula-kat.py`, `gen-certs.py`): pass.
- `lake test`: exit 0 (every module replayed).
- tools/formula-mutations.sh: PASS, as above.

## The SHA-384/512 hashing path, translated and run

The twelve functions of the hashing path of crypto/internal/fips140/sha512
at go1.24.7 (`New`, `New384`, `New512_224`, `New512_256`, `Reset`, `Size`,
`BlockSize`, `Write`, `Sum`, `checkSum`, `block`, `blockGeneric`) are
translated from the pinned source (GoFips140Lean/Phase1/Sha512Src.lean) and
linked into one program with `bits.RotateLeft64` and
`byteorder.BEPutUint64`, translated from their pinned source, and the
declared `fips140.RecordApproved` (GoFips140Lean/Phase2/SHA512Prog.lean).
The constructors, `Reset`, `Size` and `BlockSize` are whole functions; the
other five are link functions of an unnamed package, so every function
keeps its unqualified name. The six sha512 lines of tools/refusals.tsv are
gone. `Reset`, `Write`, `Sum`, `checkSum` and `blockGeneric` are outside
the Phase 1 set; `--check-scope` accepts them by name, whole
(`SCOPE_HASH_PATH` in tools/normalize-go.py).

### What the normalizer does for it

* A grouped constant declaration whose specs each have one name, no type
  and an explicit value without `iota` is read one spec at a time, `const
  NAME = e` (`const_group_specs`); `go-oracle asts` splits it the same way
  (`simpleConstGroup`). A group with any other spec is not split.
* `const-len` also writes an array length that is a constant expression
  (`[128 + 16]byte`, followed by a type) as its value, and is applied to the
  type declarations of a program package (`x [chunk]byte`); go-oracle
  evaluates the same expressions in the pinned text (`constLen`).
* A package variable `var x = [...]T{e1, …, eN}` is written
  `x := [N]T{…}` (`ellipsis_len`; a keyed element is refused); go-oracle
  reads the pinned declaration the same way (`ellipsisLen`).
* A package with one type declaration gets it as a one-element list.
* `TYPED_PKGS`: sha512's `Go.Pkg` carries its type declarations
  (`withTypes`), so `d.h[0]` on `d *Digest` is followed.
* `DECLARED_LINK_PKGS`: `link_imports` may name `fips140`, whose table is
  GoFips140Lean/Phase2/Indicator.lean's.

### The evaluator's new forms, and the Go probes behind them

Four forms were added to `GoStmt` (GoFips140Lean/Go/Syntax.lean) and given
a meaning in the trusted Go/Semantics.lean. Each is checked against
go1.24.7 by a probe whose output is quoted beside the guards that pin it
(`GOTOOLCHAIN=local ~/sdk/go1.24.7/bin/go run .` in the probe's
directory). For `defineN` only the fresh-name cases are probed as values:
where a name is already bound the model refuses, so the probe's line
there pins a refusal.

* **`ifElse c t e`** (`if c { t } else { e }`, no `else` being `[]`):
  `c` is evaluated once and must be a `bool`; each branch is a block (its
  declarations go, assignments to outer names stay); a `return` returns
  and a `break` leaves the enclosing loop. Probe tools/goprobe-control;
  guards in Tests/SemanticsStmt.lean, "General if/else and condition
  loops".
* **`forCond c body`** (`for c { body }`, run by `iterCond`): the
  condition is tested before every iteration, then one unit of LOOP FUEL is
  spent, so a loop of k iterations needs exactly k units, and a condition
  true with no fuel left stops the run with `GoPanic.outOfFuel`, never a
  value (pinned by a guard with fuel one less than needed). The fuel is a
  defaulted last parameter of the statement evaluator,
  `defaultLoopFuel = 2^32`, given whole to each loop run (nested loops
  each get all of it: a per-loop bound, not a total) and not passed through
  a call (a callee's loops get the default). Go/Program.lean's runners
  pass none, so a program run has 2^32 per loop; a theorem that wants the
  fuel as an explicit bound in the message length will need a runner that
  threads it. (The proofs took the other way: the bound is a hypothesis on
  each `Write` piece, "SHA-384/512 proved against FIPS 180-4".) Same probe
  and guards.
* **`appendTo lhs s xs` and `appendSpread lhs s src`** (`lhs =
  append(s, x1, …)`, `lhs = append(s, src...)`): every new element is
  evaluated (a spread source read whole) before any write, so overlapping
  spreads behave as Go's memmove. Within capacity the elements are written
  in place and the result shares `s`'s array, as in gc. Beyond it the
  result is a fresh heap cell holding the old elements and the new ones.
  A bare constant element takes the type of the slice's elements, and is
  refused over an empty array. Probe tools/goprobe-append; guards in
  Tests/SemanticsStmt.lean, section `AppendN`.
* **`storeN ps es` and `defineN xs es`** (`p1, …, pn = e1, …, en` and its
  `:=` form): every target and value is evaluated before any write, then
  the writes go left to right (a later write to the same location wins).
  Pure expressions only; refused when the lengths differ, the list is
  empty, or a value is a frame pointer. `defineN` also refuses a repeated
  name and a name already bound, since Go's `:=` may assign an existing
  name where the model would shadow it; lowering never emits `defineN`
  (an n-way `:=` keeps its earlier translation). Probes in
  tools/goprobe-append (`rot8`, `mixed8`, `def8`, `defSwap`, `redecl`,
  `idxTarget`, `ptrTarget`).

**`append` and aliasing.** The spec of Go leaves a grown slice's capacity
to the implementation, and gc's `growslice` picks one larger than the
length. The model does not guess it: a grown slice is marked
capacity-unknown (its cell holds the array under the reserved field
`%grown`, which no Go name can spell and lowering never generates), its
`cap` field is only a lower bound, and everything that would depend on
the real capacity is refused: `cap(g)`, an append that does not fit
within the lower bound, slicing past it. So elements and `len` agree with
gc in every case that runs, and the aliasing that gc's choice creates
(two appends onto one grown slice writing the same spare element, probe
`afterGrowth`: gc gives `x[3]` = 5) is never given a value; the run stops.
The price: appending again past the length of `Sum`'s result is refused.
**Nil slices are not modelled**: the harness calls `Sum` with an empty
slice of a fresh heap cell, onto which `Sum`'s spread append runs, and
that stands for Go's `Sum(nil)`. The decision is that nil slices stay
unmodelled: the evaluator has no value for one (`zeroVal` of a slice is
`none`), and every source of one in translated code is refused by name,
none approximated. Each source and the guard that pins its refusal:
`nil` passed where a `[]byte` parameter is wanted, `x = nil` for a slice
local, `return nil` from a function with a `[]byte` result, a named
`[]byte` result the body names (or a bare `return`), `T{}` and `var p T`
for a struct `T` with a slice field, `var s []byte` (all lowering,
Tests/Rejection.lean section "Nil slices are refused, by name", with the
older guards of Tests/Lower.lean); `[]byte(nil)` (the grammar, the same
section); a variadic call with no trailing arguments (lowering, the
`see()` guard of Tests/Rejection.lean); and the two that lowering lets
through and the evaluator refuses: `s == nil` (written as a comparison
with the nil error, which a slice is never equal to or different from) and
`new(T)` for a struct `T` with a slice field (Tests/SemanticsStmt.lean,
section "Nil slices are refused by the evaluator"). The stand-in itself is
pinned two ways. The generator runs every vector with `Sum(nil)`,
`Sum([]byte{})` and `Sum(make([]byte, 0))` and refuses to write the table
unless the three agree in bytes, `len` and `cap` and none is nil (they
did, for all 1476 vectors); and Tests/SHA512KAT.lean, section "`Sum(nil)`
and other empty slices", checks that the model's `Sum` gives the same
bytes, for each variant, on the harness's empty slice, on a capacity-0
empty slice at the end of a two-element array and on a capacity-0 empty
slice of a struct field, and leaves the argument's cell as it was.

### The lowering forms added for it

Grammar (Go/Grammar.lean), surface tree, s-expression (Go/Sexp.lean and
tools/go-oracle, so the AST oracle compares each with `go/parser`) and
lowering (Go/Lower.lean). The miniature package of
tools/goprobe-lowering, run under go1.24.7, is lowered, linked and run in
Tests/Lower.lean (namespace `Sh`) with every value equal to the probe's.

* `if c { body }` with any body lowers to `ifElse c body []` (a lone
  `return e`, `panic("m")` or `break` keeps its earlier tree); `if`/`else`
  and `else if` to `ifElse`, each branch its own block, the condition's
  calls lifted before it (Go evaluates it once).
* `switch tag { case a, b: …; default: … }` to an `ifElse` chain: the
  comparisons in source order, a case list one comparison each with the
  body repeated, `default` last wherever it is written. Refused:
  `fallthrough`, `break` in a clause (it would leave the switch), a
  switch with no case clause or two defaults, a tagless switch; an init
  statement fails to parse.
* `for c { … }` to `forCond`; a condition that would need a call lifted is
  refused (Go evaluates it before every iteration).
* Three or more targets, `a, b, c = …`, to `storeN` (two keep `store2`).
* `append` in three positions: `x = append(…)`, `x := append(…)` (through
  a fresh temporary, so a shadowing `x` is declared, not assigned) and
  `return append(…)`; the spread form likewise. `append` anywhere else, or
  onto `make(…)`, is refused.
* Named results with a bare `return` (refused where an inner block
  redeclares a result); `l = copy(…)` into any place; an assignment target
  that is a field or an element of one (`d.h[0] = …`); slicing a field or
  an element of one (`d.x[d.nx:]`, `slicedElem?`); `in` as a parameter
  name; a `panic("msg")` statement.
* An untyped constant argument takes the type of the callee's parameter,
  as Go converts it: `-n` becomes `neg (conv T (lit n))` when `n` fits a
  signed `T`; for an unsigned `T` only `-0`; a signed type's least value
  (`-(1<<63)` as an `int`) is refused rather than written another way.
  Gate/Sha512Deps.lean guards every width: the boundary accepted, and at
  each signed width the least value and the one below it refused.
* The two DSLean options this needed, `caseHead` and `elseTail` (changes
  13 and 14 above).

### What the evaluator and lowering gained

* **A package table** (Go/Lower.lean `Pkg.tables`, Go/Program.lean
  `initVal`). `var _K = [...]uint64{…}` is a package variable whose cell
  holds the array: its initialiser is the slice literal of its elements,
  which `allocGlobals` stores as `.arr`. The only lowered use is the element
  read `_K[i]` (two temporaries: the cell, then the element); a write,
  `&_K[i]`, a slice of it and `_K` as a value are refused, so no translation
  writes a table or lets its address out. `initVal`'s case is a new
  trusted rule, with no Go probe of its own: the evidence that the stored
  array is Go's is `startState`'s guard (80 elements, the first
  `0x428a2f98d728ae22`) and every known answer below.
* **Reads after a call.** In `t1 := h + (bits.RotateLeft64(e, -14) ^ …) +
  _K[i] + w[i]` Go does not fix whether `_K[i]` and `w[i]` are read before
  or after the calls. `w` is a frame array whose address is never taken,
  which the order check already accepted. A table element is accepted too
  (`tabElemOk`), its index still checked: nothing can write the table.
* **`for i := 16; i < 80; i++` reading `i`**: a fresh counter from 0, each
  iteration starting `i := t + 16` (`fromLoop`); a body assigning `i` is
  refused. The one guard (Tests/Lower.lean) that pinned the old refusal
  now pins the translation.
* **`hash := d0.checkSum()` sliced**: in a program a `:=` local of array
  type in the function's own block that is sliced, or whose address is
  passed or stored, is declared `var hash [64]byte; hash = …` first and
  moves to the heap (`splitHeapDefs`, the types from the scope's locals,
  `arrLocals`). A `:=` array declared in a nested block is not moved: its
  slice stops the run (a frame location is never sliced), never a wrong
  value.
* No derived tree changed: a fingerprint of every `Go.GoFunc` and
  `List Go.GoStmt` constant of the library (279 in common) is the same
  before and after; the only one gone is sha512's `digestBlockSizeAst`,
  now the whole `digestBlockSizeFn`.
* The regenerated GoFips140Lean/Phase1/Sha512Src.lean no longer carries
  the six generated guards that pinned `Go.lower`'s refusal of `New`,
  `New384`, `New512_224`, `New512_256`, `Digest.Size` and `block` (each
  `= some ("addrOf" …)` and the like), nor `digestBlockSizeAst`. The
  normalizer emits such a guard only for a function that is neither
  translated nor whole, with its tools/refusals.tsv line; these functions
  are whole now, their lines are gone, and each has a `<prefix>Fn`
  instead. The guards would still hold (the Phase 1 `Go.lower` is
  unchanged); they are dropped because the functions they described are
  no longer refused.
* An empty table, `var x = [0]T{}` (or `[...]T{}`), is refused by
  `pkgTable`; `initVal`'s own refusals (an empty literal, an element of
  another kind, an element type with no zero value) are guarded in
  Gate/Sha512Lower.lean.

Gate/Sha512Lower.lean pins each form on a miniature package (`get`, `mix`,
`sumFrom`, `use`, by `decide +kernel` after a `#guard`) with the refusals
around it, and runs it.

### Known answers

Tests/SHA512KAT.lean holds tools/gen-sha512-kat.sh's table (go1.24.7,
purego): 1428 vectors, 357 operation sequences per variant: "abc", every
length 0 to 300, empty writes and 13-byte pieces straddling a block, `Sum`
twice and `Write` after `Sum`; and a second list, `resetVectors`, of 48
(twelve sequences per variant, each with a `Reset`: on a fresh digest, after
a short write, after more than a block, followed by writes of a block's
edge lengths, twice in a row, after a `Sum`, and between empty and ordinary
writes), 1476 in all, the 1428 unchanged. The constructors call `Reset` on
a zero digest, so only the 48 show what `Reset` does to a digest that has
state. Every vector passes, each 64-vector block under a `#guard` and the
reset list under one (about 115 s for the module). Every vector is also
run by the generator three ways for `Sum(nil)`, with the argument `nil`,
`[]byte{}` and `make([]byte, 0)`, on three fresh digests: the table is
written only if, at every sum, the three results have equal bytes, equal
`len` and equal `cap` and none is `nil`; it was, for every vector. The table's record type is
`KatVector` (core Lean defines `Vector`). The vectors were generated on
darwin/arm64 (the file's provenance says `GOARCH arm64`), not on the
version of record's linux/amd64. With the `purego` tag the block function
compiled is the generic one of the pinned sha512block.go on every
architecture, and `int` is 64-bit on both, so the digests do not depend
on the architecture; they were not regenerated on amd64.

### Kernel re-checks: dropped, over budget

**No hash is kernel-checked.** The intended re-check of "abc" and of a
two-block message by `decide +kernel` was dropped: every SHA-384/512
known answer, "abc" included, is checked by `#guard` only.

`decide +kernel` of `shaRunHex .sha384 [.write abc, .sum] = some […]` (one
block) takes 14.3 s and peaks at 4.91 GB (1.36 GB of it the imports alone),
over the 4 GB budget; `kernel_rfl` is the same (4.83 GB). The two-block
message would be about twice that. A built-in for `RotateLeft64` would not
bring it under: with the rotations replaced by inline shifts in the lowered
`blockGeneric` (a measurement only), the same check peaks at 4.19 GB. Most
of the cost is the evaluator's statements themselves, about 2300 per block.
The budget was not raised, and the evaluator was not reworked for the
kernel's speed. Kernel checks of the hashing path are intended with its
proofs, as lemmas over one schedule step and one round each; that these
fit the budget is expected, not measured. (They did: the whole schedule
loop and the whole round loop over free words are each one check of
about 5 to 6 s and under 2.5 GB, "SHA-384/512 proved against FIPS
180-4".)

### `bits.RotateLeft64` and `byteorder.BEPutUint64`

Both are translated from the pinned math/bits/bits.go and
internal/byteorder/byteorder.go and linked as the packages `bits` and
`byteorder`, called by name like `LEPutUint64`; **no built-in was added**
for either. Gate/Sha512Deps.lean proves, each `kernel_rfl` after
`#guard`s of the same claim:

* `rotateLeft64_source`: for every word `x` and every `int` count `k`,
  the call returns `rotateLeft64Go x k`, the source's formula
  (`x<<s | x>>(64-s)` with `s = uint(k) & 63`) written in Lean. Here that
  formula was not yet related to `BitVec`'s rotation; the proofs relate
  it, as FIPS 180-4's `ROTR` through `BitVec.rotateRight`, at the ten
  counts SHA-512 uses (Gate/Sha512Words.lean).
* `bePutUint64_source`: for every word and every contents of an eight-byte
  array, `BEPutUint64(a[0:8], v)` returns normally and leaves the
  big-endian bytes of `v`.
* `bePutUint64_window`: for every word and every contents of a ten-byte
  array, `BEPutUint64(a[1:10], v)` writes the big-endian bytes into
  `a[1..9)` and leaves `a[0]` and `a[9]` unchanged.

Those are the only shapes proved: a symbolic slice length or offset needs
the evaluator unfolded over a symbolic heap, not evaluated, and is left to
the proofs of the hashing path (done there: `bePutUint64_any`,
Gate/Sha512Put.lean). Tests/Sha512DepsKAT.lean checks both
functions against Go inside the real sha512 package (393 guards, counts
from the least to the greatest `int`, and slices shorter than 8 bytes,
which panic).

### The planted bugs for SHA-384/512

tools/sha512-mutations.sh plants each bug alone in a copy of the
repository with its build directory, never in the repository, rebuilds
what SHA512Prog.lean imports there (each module under `-M 6000`, given by
`weakLeanArgs` in the copy's lakefile only), and elaborates the catching files
with `lake env lean -M 6000`. A bug is caught when every error of a run
is a failing `#guard`. The unchanged copy passes all of them first.

* `forcond-extra` (Go/Semantics.lean, `iterCond`): a condition loop runs
  its body once more after its condition turns false.
* `append-past-cap` (`appendVal`): `append` writes in place even beyond
  the capacity, where it must grow into a fresh cell.
* `switch-default` (Go/Lower.lean, `switchOf`): the `default` body is run
  unconditionally before the case chain (the chain still runs after it
  unless the default returns or panics).
* `rotate-amount`: in the copy, `bits.RotateLeft64(e, -14)` in the pinned
  sha512block.go becomes `-15`, the copy's manifest pin is set to the
  changed file, `tools/normalize-go.py --emit` writes
  GoFips140Lean/Phase1/Sha512Src.lean from it, and the lowering and the
  program are rebuilt from that text.
* `reset-nx`: in the copy, the pinned sha512.go's `Reset` loses its
  `d.nx = 0` (it forgets the buffered count), carried through the same
  normalizer into Sha512Src.lean (the line occurs one time fewer there).
  The constructors call `Reset` on a zero digest, so the 1428 old vectors
  cannot see it; only Tests/SHA512KAT.lean is run for it (SHA512Prog.lean's two
  `Reset` guards also fail on it, by reading Go's `checkSum`, but the script does
  not run that file for it), and exactly one
  of its guards fails, `failures resetVectors = []`, none of the 23
  `failures vectorsNN`.
* `reset-len`: the same with `d.len = 0` (`Reset` forgets the length),
  caught the same way: one failing guard, `failures resetVectors = []`.

Measured (failing `#guard`s per file; SHA512Prog.lean has 13 guards: 4
structural ones (the program's function names, the one package variable
`_K` and its 80 elements, no package initialisers), which pass under
every bug, and the 9 counted below, which run the program: `_K`, `Size`,
`BlockSize`, the "abc" digests, two on `Reset` and the call fuel;
Tests/SHA512KAT.lean has 39 guards, 32 that run the program (23 over the
64-vector blocks, 1 over the reset vectors, 3 over the focus sets and 5 on
`Sum(nil)` and other empty slices) and 7 that only count the table's
vectors):

| bug | SHA512Prog.lean | Tests/SHA512KAT.lean | Tests/SemanticsStmt.lean |
|---|---|---|---|
| `forcond-extra` | 3 of 9 | 29 of 32 | 5 (condition loops) |
| `append-past-cap` | 3 of 9 | 29 of 32 | 24 (section `AppendN`) |
| `switch-default` | 6 of 9 | 29 of 32 | not run |
| `rotate-amount` | 2 of 9 (the "abc" digests) | 27 of 32 | not run |

(`reset-nx` and `reset-len` are run on Tests/SHA512KAT.lean only: for each,
exactly one guard fails, `failures resetVectors = []`, and every other
guard of the file passes.)

Every run peaked under 1.8 GB; the script took 8 to 16 minutes. The
copies are deleted afterwards and nothing in the repository changes.

### The gate at the end of the piece

From the warm build, every Lean step under the watchdog, one at a time:

- `SERIAL_BUILD=1 tools/check-axioms.sh`: PASS, 1992 library and 118
  `Tests/` theorems, `ALLOW_NATIVE` empty, the seven trusted files at their
  recorded sha256, 113 modules on disk and loaded, 2 declared definitions
  named by no theorem statement; 637 s, peak 1.47 GB.
- `normalize-go.py --check`, `--selftest` and `--check-scope
  tools/phase1-set.tsv`, `shallow-go.py`, `gen-elem-any.py`,
  `gen-p521-rows.py`, `gen-formula-kat.py` and `gen-certs.py --check`,
  and with go1.24.7 `gen-sha512-deps-kat.sh`, `gen-nistec-kat.sh`,
  `gen-nistec-lower.sh`, `gen-nistec-vars.sh`, `gen-points-kat.sh`,
  `gen-points-vars.sh`, `gen-slices-kat.sh` and `gen-tables-kat.sh
  --check`: pass; `gen-sha512-kat.sh` reproduces Tests/SHA512KAT.lean's
  table byte for byte. Tests/PointsKAT.lean, Tests/SlicesKAT.lean,
  Tests/TablesKAT.lean and GoFips140Lean/Phase1/PointVars.lean had been
  generated by go1.24.13 from the same pinned sources (every source sha256
  agrees); they were regenerated with go1.24.7, and the only line that
  changed in each is the recorded `go version`.
- With go1.24.7: `tools/oracle-check.sh asts` (354 functions, 232
  signatures, 350 originals compared), `mutation-asts`, `bodies` (1547
  functions) and `mutation-bodies`: PASS.
- All 56 `Tests/` modules built by name, then `lake test`: exit 0.
- tools/sha512-mutations.sh, tools/points-mutations.sh,
  tools/nistec-mutations.sh and tools/formula-mutations.sh: PASS, every
  planted bug caught.

## SHA-384/512 proved against FIPS 180-4

The translated hashing path of "The SHA-384/512 hashing path, translated
and run" (GoFips140Lean/Phase2/SHA512Prog.lean) is proved equal to a
reference written from FIPS 180-4 alone, for all four variants, on every
message shorter than 2^61 bytes written in any number of pieces of at most
2^39 bytes each. Design:
docs/design/specs/2026-11-04-phase2-sha512-design.md, the part on the
proofs against FIPS 180-4, with its amendments. No trusted file under
`Go/` changed (`TRUSTED_SHA256` is as it was), and no existing statement,
guard or known answer changed.

### What is proved

* **The reference** (GoFips140Lean/Spec/SHA512.lean, namespace
  `Go.Spec.SHA512`): `ROTR` (through `BitVec.rotateRight`), `SHR`, `Ch`,
  `Maj`, `bigSigma0`/`bigSigma1`, `sigma0`/`sigma1`, the 80 constants `K`,
  the four initial values, `round`, `schedule`, `compress`, `be64`,
  `parseBlock`, `chunks`, `absorb`, `pad`, `hashWords`, `varsBytes` and
  `hash a m`, with `sha384`, `sha512`, `sha512_224` and `sha512_256`. Each
  definition names the section of the standard it transcribes; the
  constants, initial values and example digests were extracted from the
  text of FIPS 180-4 and NIST's example documents and cross-checked at the
  time (K as the cube roots of the first 80 primes, the SHA-512 and
  SHA-384 initial values as square roots, every example digest against
  OpenSSL); the extraction script is not in the repository, and the
  checks that remain in it are the `#guard`s and Tests/SHA512Spec.lean.
  The `#guard`s: the standard's "abc" and two-block examples for all four
  variants, the §5.1.2 padding example, a whole number of blocks for every
  length 0 to 300, and the §5.3.6 generation of the SHA-512/t initial
  values (a computation through K, the SHA-512 initial value and the
  compression, so it pins them independently of the examples).
  Tests/SHA512Spec.lean checks it against all 1476 go1.24.7
  known answers, used as a check only.
* **Theorem 1, one block** (`blockGeneric_one`, Gate/Sha512Block.lean):
  for any state whose globals are `("_K", 0) :: g` with `_K`'s table in
  heap cell 0, a digest `digestValue H xs nx len size` in cell `cd`, the
  128 bytes `bs` readable at `(c, q, off)` (any cell, any field path, any
  offset) and two or four frames below the call, `blockGeneric(&cd,
  p)` returns with the digest's words replaced by `compress H (parseBlock
  bs)` and nothing else changed.
* **Theorem 2, many blocks** (`blockGeneric_many`): the same for
  `128 * n` bytes, `n ≤ 2^32`, giving `absorb H bs`, the compression
  folded over the 128-byte chunks.
* **Theorem 3, `Write`** (`write_streaming`, Gate/Sha512Write.lean): a
  digest on the streaming model of a message `msg` (`Streaming a msg H xs
  nx len`: `H` the absorption of `msg`'s whole blocks from the variant's
  initial value, the rest buffered at the front of the 128-byte `x`,
  `nx = msg.length % 128`, `len = msg.length`) is on the model of
  `msg ++ piece` after `Write(piece)`, for any piece of at most 2^39 bytes
  not in the digest's cell, called with zero or two frames below; `Write`
  returns `(len(piece), nil)`. No bound on the message is needed (the
  digest's `len` field wraps as Go's does; the model counts in `Nat`).
* **`checkSum` and `Sum`** (`checkSum_eq`, `sum_eq`, Gate/Sha512Hash.lean):
  on a digest on the model of `msg`, `msg.length < 2^61`, `checkSum`
  returns the FIPS 180-4 digest bytes (`digestBytes`, SHA-384's truncated
  and zero-filled as Go's array is), changing no cell of the caller's but
  the digest's; `Sum` on an empty heap slice returns a slice whose bytes
  (`sliceBytes?`) are `hash a msg`, with every cell of the caller's heap,
  the digest's included, unchanged. `padT_bounds` and `pad_arith` pin the
  112-byte boundary; `padlen_eq` is the padding `checkSum` writes against
  the reference's `pad`.
* **Theorem 4, the hash from the harness** (`sha_hash`): for each variant
  `v` and pieces each of at most 2^39 bytes whose concatenation is shorter
  than 2^61 bytes, `shaRun v (pieces.map .write ++ [.sum]) = some [hash
  v.alg pieces.flatten]`: the constructor, the writes, then one `Sum`,
  from the harness's canonical state. The corollaries `sha384_hash`,
  `sha512_hash`, `sha512_224_hash` and `sha512_256_hash` name the four
  reference functions. `steps_hash` is the induction behind it, from any
  digest on the model in cell 1.
* **The items the run left open**: Go's rotation is FIPS 180-4's `ROTR` at
  every count the block uses (`rotR_eq_ROTR_<n>` for 1, 8, 14, 18, 19, 28,
  34, 39, 41, 61, from one lemma `rotR_of_countOk`; `bigSigma0_go` and the
  other five function lemmas, Gate/Sha512Words.lean); `BEPutUint64` at any
  offset and length into any heap cell and path (`bePutUint64_any`,
  `bePutUint64_any'`: the eight big-endian bytes, nothing else written;
  `bePutUint64_short`: on a slice shorter than 8 the call ends in
  `.error .typeError`, the evaluator's out-of-range result, which stands
  for Go's panic; Gate/Sha512Put.lean);
  `Sum` stated by the bytes it returns; and `nil` as an empty heap slice.

### How it is proved

* **The evaluator's loops.** `forCount` evaluates its bound once and runs
  `iterate`; `forCond` re-tests its condition and runs `iterCond` under the
  loop fuel, a parameter of `evalStmt` that a call does not pass on, so
  every callee's condition loop gets `defaultLoopFuel = 2^32`. Go/Loop.lean's
  fold theorems are stated with the default calls and fuel, so
  Compose/LoopFold.lean restates them with both as parameters
  (`loopStepC`, `forCount_iterate_calls`, `forCount_pure_eq_foldl_calls`)
  and gives the condition loop its first fold theorem (`condOf`,
  `condStep`, `iterCond_pure_eq` with a measure and an invariant,
  `forCond_pure_eq`) and its converse (`iterCond_pure_outOfFuel`). The
  condition is tested before fuel is spent, so k iterations need exactly k
  units; the countdown loop `for n > 0 { n = n - 1 }` from 2 is the worked
  instance (`countdown_fold`, `countdown_outOfFuel`), and guards pin fuel 2
  succeeding and fuel 1 giving `outOfFuel`.
* **Statement lemmas over a symbolic state** (Compose/Slices.lean, 68
  theorems): for each statement form the path uses (`define`, `assign`,
  `compound`, stores through a pointer, a field or a slice index,
  `storeN`, `copyTo`, `appendSpread` onto an empty slice, `varDecl`,
  `varDeclHeap`, `ifElse`, `ifPanic`, `call`, `callTo`, `ret`) and each
  expression over heap slices and struct fields (`len`, index, slicing a
  slice, a field or a heap local, `load`), a lemma with hypotheses on
  `env.lookup`, `nth? st.heap`, `readRange` and `writeRange`, and the
  result spelled out; `writeRange_splice` turns a range write into one
  splice, `invoke_eq` and `callWith_succ` take a call apart. Everything
  outside `blockGeneric`'s two inner loops (the message load, `block`,
  `Write`, `checkSum`, `Sum`, `BEPutUint64`) is proved by rewriting with
  these, with the frames symbolic, not by kernel evaluation (the kernel
  still checks the resulting proof terms).
* **The bodies pinned** (Gate/Sha512Body.lean): each lowered body of the
  path is pinned as a literal statement list by `kernel_rfl`
  (`blockGenericFn_eq`, `blockFn_eq`, `digestWriteFn_eq`, …), and each
  program lookup by name (`lookup_blockGeneric`, …), so no later check
  reduces the translation. `startState_eq` pins the canonical state
  (`canonSt`, `kCell`). `roundBody` has 18 statements (three rotation
  calls on `e`, the two table temporaries, `t1`, three rotation calls on
  `a`, `t2`, eight assignments).
* **The rotation stub** (Gate/Sha512Kernel.lean). A call through
  `callWith` pushes `st.frames ++ [st.env]` and pops it with `unsnoc?`,
  stuck on free frames, so the kernel checks run with `stubbed sha512Prog
  rotStubs (m + 1)` (Compose/Calls.lean): `rotStub` answers
  `bits.RotateLeft64` on `[.u64 x, .i64 k]` with `rotateLeft64Go x k` and
  the state unchanged, and DECLINES every other argument shape (guards on
  a byte word, a missing count, a count of the wrong kind, an extra
  argument and no arguments), so the body runs there. `rotStub_sound :
  StubSound sha512Prog rotStubs` is proved once (from the pinned body and
  `rot_body`), and `rotCalls_eq` turns the real calls into the stub.
* **What the kernel checks** (Gate/Sha512Kernel.lean, generated by
  tools/gen-sha512-kernel.py, whose `--check` CI runs): the 64-step
  schedule loop from any 80 words (`sched_loop_d3`, `sched_loop_d5`), and
  the eight defines, the 80 rounds and the eight additions over the words
  as they stand (`rounds_part_d3`, `rounds_part_d5`), each with the eight
  state words, all 80 schedule words, the store, the frames' contents, the
  heap after `_K`'s cell, the globals after `_K`, `dig` and `p` free, and
  each first run on concrete nonzero words by a `#guard` of the same
  claim. Measured in one check (9.3 s, 3.25 GB in the feasibility probe)
  the schedule and the rounds left too little headroom, so they are two
  checks. A frame-array place (`w[i]`) resolves through `frameEnv`, which
  compares a frame number with `st.frames.length`; with free frames that
  is stuck, so the frames are free environments of literal number, and the
  lemmas are generated at the two depths the path reaches `blockGeneric`
  at: three frames below its own inside `Write` (harness, `Write`,
  `block`) and five inside `Sum` (harness, `Sum`, `checkSum`, `Write`,
  `block`). A general frame-shift theorem is the way to lift that if a
  later caller needs a third depth. The message load reads `p`, a slice
  with a symbolic cell, path and offset in every real call, which the
  kernel cannot reduce, so its sixteen steps are statement lemmas
  (`load_step`, `load_loop`); the schedule and rounds never touch `p`.
* **Go-shaped reference functions, then FIPS 180-4.** The kernel lemmas
  state their results with `roundRef`, `schedFromRef`, `addRef` and
  `midRef`, written as `blockGeneric` writes its loops (the rotations as
  `rotR`); `roundRef_eq`, `schedFromRef_eq_schedule` and
  `midRef_eq_compress` carry them to the reference's `round`, `schedule`
  and `compress`.
* **One block, many blocks.** `blockIter_eq` is one iteration of the
  condition loop (`condStep blockIter`): load, schedule, rounds and
  additions, then `p = p[128:]`. It is stated over `condStep`, not over
  the body as a statement list, because only the loop's iteration drops the
  eight working variables `a`–`h` the body binds (the statement-list form
  is `blockIter_run`, with them in front). `blocks_loop` folds it by
  induction on the blocks left, one unit of loop fuel per block, with the
  final schedule words left existential; `blockGeneric_of_loop` is the call
  plumbing (`invoke`, `var w`, the defines, the final `storeN` into
  `dig.h`). No disjointness of the digest's cell and the block's is needed:
  every read of `p` happens before the one write to `dig.h`.
* **`block`.** `block_eq` is the exact unfolding: `blockGeneric` runs from
  `block`'s frame, one frame deeper, which is then popped; `block_heap`
  carries a `blockGeneric` result through it, and `block_many` (in
  Gate/Sha512Write.lean) is theorem 2 for a `block` call made with one or
  three frames below.
* **`Write`.** `write_run` takes the call from any outcome of its first
  branch; the three cases of that branch (`nx = 0`, the buffer not filled,
  the buffer filled and compressed through `block(d, d.x[:])`) are
  `front_zero`, `front_part`, `front_full`, then `block(d, p[:n])` for the
  whole blocks (`n = len(p) &^ 127`, `andNot127`) and the copy of the rest.
  The model side is `stream_tail`, `stream_part` and `stream_full`.
* **`checkSum`, `Sum`, the constructors.** `checkSum`'s front (the
  128 + 16-byte `tmp` as a fresh heap cell, `t` by both branches,
  `len <<= 3`), the length `BEPutUint64` and `d.Write(padlen)` through
  theorem 3 with two frames below, then the eight (or six) `BEPutUint64`s
  into `digest` by induction; `Sum` statement by statement through
  `RecordApproved`, `new(Digest)`, `*d0 = *d`, `checkSum`, the spread
  append onto the empty slice and `return`. `shaNew_eq` is four
  `kernel_rfl`s, one per constructor.
* **The hash.** `shaSum_of` and `shaWrite_of` read the harness's `Sum`
  and `Write` steps as calls at `callWith sha512Prog 6`, keeping the state
  abstract (unifying on `canonSt` made the elaborator unfold `K` past its
  recursion limit); `steps_hash` is an induction over the pieces with the
  invariant "no frames, `("_K", 0) :: g` as globals, `kCell` in cell 0, a
  digest on the model in cell 1"; `sha_hash` starts it from `shaNew_eq`.

### What is assumed, and the decisions the design left open

* **The loop fuel is a hypothesis on the pieces.** The fuel of `block`'s
  condition loop is always 2^32, so one `Write` of more than 2^32 blocks
  stops with `outOfFuel`. Theorem 4 assumes every piece has at most 2^39
  bytes (2^32 blocks of 128), beside the message bound; the design's "loop
  fuel given by an explicit bound in the message length" is delivered as
  that explicit hypothesis. A Go program would need a single write of
  more than 512 GiB to fall outside it.
* **The kernel lemmas are at the two depths the path uses** (above).
* **`_K` heads the globals.** Theorems 1 to 3 assume `st.globals =
  ("_K", 0) :: g`, not only that `_K` looks up to cell 0: the kernel
  cannot reduce a lookup in a free list. On the real path the globals are
  always `[("_K", 0)]`.
* **The declared `RecordApproved`.** `Sum` calls `fips140.RecordApproved`,
  declared a no-op (GoFips140Lean/Phase2/Indicator.lean). No theorem
  statement names the declared `recordApprovedFn`:
  `lookup_recordApproved` states the program's entry by value, and
  tools/check-axioms.sh's `ALLOW_DECLARED_USE` is empty ("Declared
  definitions are counted"). `recordApproved_eq` rests on the declared
  no-op; `sum_eq_of` takes it as the hypothesis `IndicatorNoop`; `sum_eq`,
  `steps_hash`, `sha_hash` and its corollaries discharge it through
  `recordApproved_eq` and rest on it, as their docstrings say.
  Tests/SHA512Indicator.lean pins which proofs use the declared body.
* **One trailing `Sum`.** Theorem 4 covers the constructor, the writes,
  then one `Sum`. Any sequence of `Write`, `Sum` and `Reset` is proved in
  "SHA-384/512: any sequence of Write, Sum and Reset", by induction from a
  state on the streaming model.
* **Frames.** `Write` is proved with zero or two frames below the call,
  `checkSum` with one, `Sum` with none: the depths of the harness's calls.
* **The message must not share the digest's cell** (`c ≠ cd` in theorem
  3). Go allows `p` to alias `d.x`; the hashing path never does.

### The bounds

The message bound of theorem 4 is `< 2^61` bytes: Go counts bytes in the
`uint64` `d.len` and `checkSum` shifts it left by 3, so past 2^61 bytes
the bit length in the padding wraps and the hash is no longer FIPS
180-4's. It enters through `padlen_eq` (the length bytes `checkSum` writes);
`write_streaming` needs no message bound. Beside it, the per-piece `≤ 2^39`
of the loop fuel, and the existing `< 2^63` bounds ("What this does not
cover"): `blockGeneric_many` also carries `128 * n < 2^63`, the slice
length as an `int`, implied by the piece bound on the hashing path.

### Kernel times and memory

Each `kernel_rfl` measured alone, in a scratch copy importing the same
modules, `/usr/bin/time -l lake env lean -M 6000`, under the watchdog. The
import baselines are about 1.8 to 2.1 s and 1.35 to 1.41 GB.

| check | time | peak |
|---|---|---|
| `sched_loop_d3` (64 schedule steps, 80 free words) | 4.84 s | 2.19 GB |
| `sched_loop_d5` | 5.14 s | 2.19 GB |
| `rounds_part_d3` (defines, 80 rounds, additions) | 6.09 s | 2.48 GB |
| `rounds_part_d5` | 5.64 s | 2.48 GB |
| `blockGenericFn_eq` (the pinned body) | 3.14 s | 1.69 GB |
| `blockFn_eq`, `digestWriteFn_eq`, `digestCheckSumFn_eq`, `digestSumFn_eq`, `digestResetFn_eq` | 2.45–2.60 s | 1.52–1.57 GB |
| `newFn_eq`, `new384Fn_eq`, `new512_224Fn_eq`, `new512_256Fn_eq` | 2.25–2.27 s | 1.47–1.48 GB |
| `startState_eq` | 2.39 s | 1.52 GB |
| the program lookups (`lookup_blockGeneric`, `lookup_rotateLeft64`, …) | 1.88–1.89 s | 1.36 GB |
| `bePutUint64Fn_eq` | 2.12 s | 1.40 GB |
| `load_safe`, `load_bound`, `load_count`, `blockGeneric_distinct` (together) | 1.84 s | 1.39 GB |
| `block_distinct` | 1.79 s | 1.38 GB |
| `write_distinct` | 1.76 s | 1.38 GB |
| one `shaNew_*` | 2.6 s | 1.68 GB |

For comparison, the feasibility probes before the proofs: one round over
free words 2.2 s, 1.43 GB; one schedule step 2.2 s, 1.41 GB; the whole
round loop 6.1 s, 2.45 GB; the whole schedule loop 5.0 s, 2.18 GB; the
message-load loop on a canonical slice 2.9 s, 1.63 GB; the schedule, the
defines, the rounds and the additions in one check 9.3 s, 3.25 GB
(rejected for its headroom); pinning `blockGenericFn` 3.4 s, 1.74 GB. The
measured lemmas match the probes. A negative control (`new384Fn` pinned
to the wrong body) is refused by the kernel in 2.32 s, 1.48 GB.

Module builds (`lake build` by name, alone): Compose/Slices about 2 s,
0.5 GB; Gate/Sha512Put 2.7 s; Gate/Sha512Body 8.6 s, 1.74 GB;
Gate/Sha512Kernel 14.5 s, 2.52 GB; Gate/Sha512Block 22 s, 1.68 GB (the
`#guard`s run `blockGeneric` on one and two blocks at both depths);
Gate/Sha512Write 4.6 s, 1.52 GB; Gate/Sha512Hash 10 to 12 s, 1.84 GB.
Every check is under 60 s and 4 GB; `rounds_part`, at 2.48 GB, has the
least margin.

### Tests

* The points most likely to hide a mistake, each pinned by guards: the
  condition loop's fuel (fuel 2 succeeds, 1 and 0 give `outOfFuel`,
  Compose/LoopFold.lean); the stub declining every other argument shape;
  the schedule lemma's guard run from nonzero `w[16..79]`, and FIPS
  180-4's two-block message through `blockGeneric` with `len(p) = 256`
  (block two's schedule starting from block one's words), with two and
  four frames below; the load loop on a block in a field path (`d.x[:]`)
  and at offset 37 of a 202-byte cell; `blockGeneric` called as `Write`
  calls it, `block(d, d.x[:])`, on the padded "abc" held in the digest
  cell's own buffer; the loop fuel of the block loop on two blocks (1 and
  0 out of fuel, 2 the standard's words).
* `Write` against an independent checker (`writeOkA`) at `nx = 0` and
  `nx = 100`, pieces of 0, 3, 20, 28, 128, 130, 156, 200, 256 and 300
  bytes, at offsets, at both depths, and on a SHA-384 digest.
* `checkSum` at message lengths 0, 3, 111, 112, 127 and 128 and the other
  variants; `(len + t + 16) % 128 = 0` and `1 ≤ t ≤ 128` for every length
  0 to 300 (the second guard is the one that pins the boundary at 112: a
  boundary at 111 passes the first and fails the second); the padding
  bytes against `pad` for every length 0 to 300; `Sum` for all four
  variants on "abc", 112 and 256 bytes and the empty message; the
  constructors field by field.
* `shaRun` for all four variants on "abc", on the empty message, and on
  messages in uneven pieces (257 bytes in four writes, one empty; 240
  bytes in three).
* Deliberately false variants of these guards were run once each under
  `lake env lean -M 6000` and fail, so the checkers are not vacuous.

### The planted bugs for the proofs

tools/sha512-mutations.sh gains five bugs, beside the four of the run
(each in a copy of the repository, as before):

| bug | planted | failing guards |
|---|---|---|
| `sigma0-rotate` | the reference's σ₀: `ROTR 8` becomes `ROTR 9` | Spec/SHA512.lean 9, Tests/SHA512Spec.lean 24 |
| `k-constant` | K₁₇ (0-based; the eighteenth constant) `0xefbe4786384f25e3` ends in `e4` | Spec/SHA512.lean 9, Tests/SHA512Spec.lean 24 |
| `pad-boundary` | the reference's zero count `(239 - len % 128) % 128` (111 + 128: the definition has no literal 112) becomes `240`, one zero too many at every length | Spec/SHA512.lean 12, Tests/SHA512Spec.lean 24 |
| `write-buffer` | sha512.go: `d.nx += 1` after `d.nx = copy(d.x[:], p)`, so `Write` keeps one byte too many; re-normalized as `rotate-amount` is | SHA512Prog.lean 3 of 9, Tests/SHA512KAT.lean 29 of 32 |
| `checksum-boundary` | sha512.go: checkSum's `if len%128 < 112` becomes `< 113`, so a message of 112 bytes mod 128 gets `t = 0` (no 0x80 byte, no zeros); re-normalized as `rotate-amount` is | Tests/SHA512KAT.lean 19 of 32 |

The three bugs in the reference are caught by its own guards and by
Tests/SHA512Spec.lean's known answers (built on a copy of the reference
with its guards deleted); no proof module is elaborated for them.
`pad-boundary` is not a boundary bug (the reference has no branch at 112),
so `checksum-boundary` plants the boundary that `padT_bounds` pins, on the
Go side. SHA512Prog.lean's guards hash only "abc", which it does not
reach, so only the known answers are run for it: 19 of their 32 guards
fail, the boundary set (single writes of 111,
112, 127, 128, 239, 240, 255 and 256 bytes) among them. The four earlier bugs are caught as
before. Peaks: the reference 0.43 GB, Tests/SHA512Spec 1.37 GB, the known
answers 1.48 GB, the rebuilt Sha512Src 1.73 GB. The full run of all nine
bugs took 814 s from a warm build; since each bug rebuilds modules in its
copy, a less warm run can pass the watchdog's default 20 minutes, so it
is run with `WD_SECS=5400` (90 minutes). In these runs the memory cap
relied on is the 16 GB watchdog, not `-M 6000`: the script passes `-M
6000` to every `lean` it starts, but the `copy(…) + 1` run below went past
6 GB under it.

**Known issue.** The design's form of the write-buffer bug, `d.nx =
copy(d.x[:], p) + 1` in a copy of sha512.go, drove the elaboration of the
generated source module (GoFips140Lean/Phase1/Sha512Src.lean) past 7 GB
despite `-M 6000`, stopped only by the 16 GB watchdog; it was reproduced
by hand under the 6 GB watchdog. It is neither refused nor caught, so the
bug was planted as two statements instead. An unsupported form should be
refused cleanly, not exhaust memory; finding where the surface parse or
lowering runs away on `copy(…)` inside an expression is a follow-up. The
pinned source never uses the form.

### What this does not cover

* State marshalling has no theorem. (`Write` after `Sum`, a second `Sum`,
  `Reset`, `Size` and `BlockSize` are proved in "SHA-384/512: any sequence
  of Write, Sum and Reset".)
* The theorems are about the evaluator's run of the translation; the
  translation's faithfulness to Go rests, as everywhere, on the trusted
  files, the known answers and the oracles.
* Messages of 2^61 bytes or more, and single writes of more than 2^39
  bytes, are outside the hypotheses (the second is a limit of the model's
  loop fuel, not of Go).
* `fips140.RecordApproved` is declared, not modelled; nothing here says
  anything about the FIPS service indicator.
* Constant-time behaviour, as everywhere.

### The gate at the end of the piece

From the warm build, every Lean step under the watchdog, one at a time:

- `SERIAL_BUILD=1 tools/check-axioms.sh`: PASS, 2300 library and 118
  `Tests/` theorems (308 library theorems more than before this piece),
  `ALLOW_NATIVE` empty, the seven trusted files at their recorded sha256,
  123 modules on disk and loaded, 2 declared definitions named by no
  theorem statement except the 1 pair in `ALLOW_DECLARED_USE` (60 theorems
  rest on a declared definition through the constants they use, listed as
  information); 656 s.
- `normalize-go.py --check`, `--check-scope tools/phase1-set.tsv` and
  `--selftest`, `shallow-go.py`, `gen-elem-any.py`, `gen-p521-rows.py`,
  `gen-formula-kat.py`, `gen-certs.py` and `gen-sha512-kernel.py --check`:
  pass. The inventory on go1.24.7 reproduces tools/phase1-set.tsv.
- With go1.24.7: `tools/oracle-check.sh asts` (354 functions, 232
  signatures, 350 originals compared), `mutation-asts` (also with
  `PRINT_ASTS_MUTATE_FN=nistec/fiat.p256Mul`), `bodies` (1547 functions)
  and `mutation-bodies`: PASS.
- All 57 `Tests/` modules built by name, then `lake test`: exit 0.
- tools/sha512-mutations.sh (all eight bugs, 595 s, peak 1.73 GB; all
  nine, with `checksum-boundary`, 814 s, peak 1.74 GB),
  tools/points-mutations.sh (519 s), tools/nistec-mutations.sh (144 s) and
  tools/formula-mutations.sh (204 s, peak 3.78 GB): PASS, every planted bug
  caught.

## SHA-384/512: any sequence of Write, Sum and Reset

"SHA-384/512 proved against FIPS 180-4" proves the constructor, the writes
and one trailing `Sum`. This section extends it to every sequence of
`Write`, `Sum` and `Reset`, and to `Reset`, `Size` and `BlockSize` from any
state. Design: docs/design/specs/2026-11-04-phase2-sha512-design.md,
"Completion: the five open items", with its "Completion status". No trusted
file changed except in comments, and no existing statement, guard or known
answer changed.

### What is proved

* **`Reset`, `Size`, `BlockSize` from any state** (Gate/Sha512Reset.lean).
  `reset_eq`: for a digest `digestValue H xs nx len a.size` in cell `cd` of
  any state, at any call depth, `Digest.Reset` returns nothing and the only
  change is that cell, which becomes `digestValue a.iv xs 0 0 a.size`: the
  variant's initial hash value (size 48 gives SHA-384's, 28 SHA-512/224's, 32
  SHA-512/256's, 64 SHA-512's), `nx` and `len` zero, and **the buffer `x`
  left as it was**, as Go leaves it (it never clears it). `reset_streaming`
  says the result is on the streaming model of the empty message, for any
  buffer of 128 bytes. `size_eq` and `blockSize_eq`: `Size` returns
  `Int64.ofNat size` and `BlockSize` 128, the state unchanged. None of the
  three calls `RecordApproved`, so none takes the indicator hypothesis. The
  proof is by statement lemmas, not kernel evaluation: Reset's eight word
  stores per branch are one instance of `storesH_run` (any list of stores
  `d.h[k] = uint64(w)` by induction on the list), the two zero stores are
  `store_field_eq`, and the `if` chain on `d.size` takes the branch of the
  size (`chain_run`). The seven pins (`digestSizeFn_eq`, `digestBlockSizeFn_eq`,
  `lookup_size`, `lookup_blockSize` and the three `_distinct`) are `kernel_rfl`s, each after a `#guard` of the same claim.
* **The reference for a sequence** (Gate/Sha512Steps.lean): `refSteps a pre
  steps` is what Go's `hash.Hash` contract says a sequence returns: `Write`
  appends to the message; `Sum` returns the hash of the message and, in the
  interface's words, "does not change the underlying hash state"; `Reset`
  "resets the Hash to its initial state", the empty message. The sequencing
  is the interface's documentation, not Go code; every value is the FIPS
  180-4 reference's `Spec.SHA512.hash`. It is in Gate/ and not Spec/ for
  that reason (Spec/SHA512.lean is written from the standard alone and was
  not changed).
* **The bounds** (`StepsOK n steps`, from a message of `n` bytes): every
  `Write` at most 2^39 bytes (the model's loop fuel, as in theorem 4), and
  fewer than 2^61 bytes in the message at each `Sum` (Go's `len <<= 3`).
  **The count starts again at each `Reset`**, because `Reset` sets `len` to
  zero: after a `Reset`, what was written before it no longer counts, and
  `refSteps` empties the message there too. A `StepsOK` that did not restart
  would make the theorems weaker, a `refSteps` that did not empty the
  message would make them false; the guards of Gate/Sha512Steps.lean compare
  `shaRun` with `refSteps` on sequences with a `Reset` after a block and
  after a `Sum`, and `sha_reset`'s statement pins the rest.
* **The induction** (`steps_ref`): from any state with no frame below the
  call, `("_K", 0) :: g` as the globals, the `_K` table in cell 0 and a
  digest `digestValue H xs nx pre.length a.size` on the streaming model of
  the message `pre` in cell 1, the harness's steps return `refSteps a pre
  steps`, given `StepsOK pre.length steps` and `IndicatorNoop sha512Prog`.
  The frames (none below the call), the globals, cell 0 and the digest cell
  are the invariant. The `Write` case is `write_streaming` (the model of `pre
  ++ p`), the `Reset` case `reset_eq` and `reset_streaming` (the model of the
  empty message, the buffer kept, which `Streaming` allows for any buffer),
  and the `Sum` case **carries the digest, it does not re-derive it**:
  `sum_eq_of`'s cell-preservation conjunct gives the same `H`, `xs` and `nx`
  in the same cell to the rest of the steps, which is what a second `Sum` or
  a `Write` after a `Sum` needs. The three cases are the public lemmas
  `step_write`, `step_sum` and `step_reset`.
* **From the constructor** (`sha_steps_of`, `sha_steps`): for each variant
  and every sequence with `StepsOK 0 steps`, `shaRun v steps = some
  (refSteps v.alg [] steps)`; `sha384_steps`, `sha512_steps`,
  `sha512_224_steps` and `sha512_256_steps` name the four. `sha_hash` and its
  corollaries keep their statements.
* **The shapes**: `sha_sum_twice` (writes, then `Sum` twice: the same hash
  twice), `sha_write_after_sum` (writes `ps`, `Sum`, writes `qs`, `Sum`: the
  hash of `ps`, then of `ps` followed by `qs`), `sha_reset` (writes `ps`,
  `Reset`, writes `qs`, `Sum`: the hash of `qs` alone), with `refSteps_writes`
  and `stepsOK_writes` for the induction over pieces.
* **`StepsOK` is not vacuous.** It is decidable (`decStepsOK`), and
  `stepsOK_witness` proves it for a write of "abc", a `Sum`, a `Reset` and a
  `Sum` by `decide`, after a `#guard` of the same claim; further guards
  show that it fails for a `Sum` at 2^61 bytes and holds after a `Reset` at
  the same count.

### The declared `RecordApproved`, as a hypothesis

`Sum` calls `fips140.RecordApproved`, declared a no-op. The reliance is now
the hypothesis `Go.Gate.Indicator.IndicatorNoop prog`: a call of the
function returns nothing and leaves the state as it was, at every fuel. The
general forms (`sum_eq_of`, `steps_ref`, `sha_steps_of`) take it; the
program's entry for the name is stated by value (`lookup_recordApproved`: the
empty function), `indicatorNoop_of_lookup` proves the hypothesis for any
program whose entry is that, and `sum_eq`, `sha_hash` and `sha_steps`
discharge it through `recordApproved_eq`. No theorem statement names
`recordApprovedFn`, and the gate prints `except the 0 pair(s) in
ALLOW_DECLARED_USE`; the allowlist mechanism stays, empty. The gate's
`GATE-DECLARED-VIA` list over-approximates (every theorem about
`sha512Prog` reaches the program's entry), so it cannot tell the `_of`
forms apart. Tests/SHA512Indicator.lean does: it walks each proof's used
constants through theorems only and fails if `sum_eq_of`, `steps_ref` or
`sha_steps_of` reaches `lookup_recordApproved`, `recordApproved_eq`,
`indicatorNoop_of_lookup` or `recordApprovedFn`, and fails unless `sum_eq`
and `sha_steps` reach `recordApproved_eq`, so the walk is shown able to find
what it looks for. The `_of` forms are still about `sha512Prog`, whose entry is the
declared one, and `IndicatorNoop sha512Prog` is a closed true proposition, so they
are logically equivalent to the discharged forms: what they give is a proof that
does not use the entry, not a theorem about any indicator implementation. The
walk follows theorems only, so a Prop-valued definition or instance wrapping
`recordApproved_eq` would hide the reliance from it; there is none today. A walk that runs out of fuel is an error and not a pass
(the walks need 123 000 to 126 000 steps of the million allowed).

### Known answers and planted bugs

Tests/SHA512KAT.lean gained 48 vectors with `Reset` (see "Known answers"
above): all pass, and the harness (`Step.reset`, `shaReset`) runs them. Two
planted bugs (tools/sha512-mutations.sh), in a copy of the repository as
before: `reset-nx` (`Reset` loses `d.nx = 0`) and `reset-len` (it loses `d.len
= 0`). The constructors call `Reset` on a zero digest, so the 1428 older
vectors cannot see either; of the known answers, only the reset vectors see either (SHA512Prog.lean's two
`Reset` guards are not run for them); each is caught by exactly one guard, `failures
resetVectors = []`, and none of the 23 `failures vectorsNN`.

### Nil slices, and the open follow-up

The decision (C5) is above, under "Nil slices are not modelled": every source
of a nil slice in translated code is refused by name, none approximated, and
`Sum(nil)` is pinned against `Sum([]byte{})` and `Sum(make([]byte, 0))` on Go's
side by the generator.

**Open follow-up.** Two forms are accepted by lowering and refused only by
the evaluator, at run time: `s == nil` for a slice `s` (lowered to a
comparison with the nil error, which the evaluator never answers) and
`new(T)` for a struct `T` with a slice field (the evaluator has no zero
value for the slice). Both are pinned in Tests/SemanticsStmt.lean, section
"Nil slices are refused by the evaluator", and Tests/Rejection.lean pins
the tree lowering gives. So they are never approximated, but a program using
one lowers and fails when run. Refusing them at lowering time is a possible
later change; it would move two pins from the evaluator's tests to the
rejection tests.

### Measurements

Gate/Sha512Reset.lean: the whole module 3.46 s and 1.62 GB under `lake env
lean -M 6000` (import baseline 1.85 s, 1.38 GB), 3.5 s as `lake build`; the
design measurement of Reset's stores over a symbolic digest, before the
proof, was 0.1 s and 30 MB over the import. Gate/Sha512Steps.lean: 6.6 s and
1.72 GB (the heaviest declaration 1.25 s to elaborate and 1.06 s to
type-check; each `#guard` 0.15 to 0.9 s), 6.1 s as `lake build`. No
`kernel_rfl` or `decide` is in the second module except the witness's `decide`.
Tests/SHA512KAT.lean takes about 115 s as a whole module, 39 guards of which 32 run the program; every single `#guard`, `kernel_rfl` and `decide` is far under the 60 s and 4 GB bounds.

### The gate

From the warm build, every Lean step under the watchdog, one at a time:

- `SERIAL_BUILD=1 tools/check-axioms.sh`: PASS, 2837 library and 118
  `Tests/` theorems, `ALLOW_NATIVE` empty, the eight trusted files at their
  recorded sha256, 143 modules on disk and loaded, 2 declared definitions
  named by no theorem statement except the 0 pairs in `ALLOW_DECLARED_USE`
  (80 theorems rest on a declared definition through the constants they use,
  listed as information).
- `normalize-go.py --check`, `--selftest` and `--check-scope
  tools/phase1-set.tsv`, `shallow-go.py`, `gen-elem-any.py`,
  `gen-p521-rows.py`, `gen-formula-kat.py`, `gen-certs.py`,
  `gen-sha512-kernel.py`, `gen-aes-tables.py` and `gen-aes-round.py`
  (all with `--check`): pass.
- `tools/gen-sha512-kat.sh` with go1.24.7 regenerates the table (1428
  vectors and 48 reset vectors, the three `Sum(nil)` forms agreeing for
  every one) and it is identical, byte for byte, to the block of
  Tests/SHA512KAT.lean.
- With go1.24.7: the inventory reproduces tools/phase1-set.tsv;
  `tools/oracle-check.sh bodies` (1547 functions), `mutation-bodies`, `asts`
  (364 functions, 249 signatures; 360 originals compared, 4 skipped) and
  `mutation-asts` (also with `PRINT_ASTS_MUTATE_FN=nistec/fiat.p256Mul`):
  PASS.
- All 61 `Tests/` modules built by name, one at a time, then `lake test`:
  exit 0.
- tools/sha512-mutations.sh: the unchanged copy passes, and all eleven bugs
  are caught (peak 1.49 GB).
- The search of the tracked files outside docs/design for wording about how
  the work was organised finds nothing.

### What this does not cover

* State marshalling (`MarshalBinary`, `AppendBinary`, `UnmarshalBinary`).
* The FIPS service indicator itself: the theorems rest on
  `fips140.RecordApproved` being a no-op, as declared.
* A message of 2^61 bytes or more at a `Sum` (Go's bit length wraps), and a
  single `Write` of more than 2^39 bytes (the model's loop fuel, not a limit
  of Go).
* Constant-time behaviour, as everywhere.

## The AES block cipher path, translated and run

The fifteen functions of the block cipher path of crypto/internal/fips140/aes
at go1.24.7 under `purego` (`New`, `newOutlined`, `newBlock`,
`newBlockExpanded`, `expandKeyGeneric`, `subw`, `rotw`,
`blockExpanded.roundKeysSize`, `encryptBlock`, `decryptBlock`,
`encryptBlockGeneric`, `decryptBlockGeneric`, `checkGenericIsExpected`,
`EncryptBlockInternal`, `Block.BlockSize`) are translated from the pinned
source (GoFips140Lean/Phase1/AesSrc.lean) and linked into one program with
`byteorder.BEUint32` and `byteorder.BEPutUint32`, translated from their
pinned source (GoFips140Lean/Phase2/AESProg.lean). `BlockSize` is a whole
function; the other fourteen are link functions of an unnamed package, so
every function keeps its unqualified name. const.go is pinned
(reference/go1.24.7/aes/const.go) and contributes the package variables:
eleven tables, `powx`, `sbox0`, `sbox1`, `te0` to `te3` and `td0` to `td3`
(2576 elements), and the seven constants, 18 declarations in all.

### The call path

```
New(key) -> newOutlined(&Block{}, key)
  len(key) not 16, 24, 32: return nil, KeySizeError(len(key))
  -> newBlock(b, key) -> newBlockExpanded(&c.blockExpanded, key)
     -> expandKeyGeneric(c, key)     (BEUint32, roundKeysSize, subw, rotw, powx, sbox0, td0-td3)
EncryptBlockInternal(c, dst, src) -> encryptBlock -> encryptBlockGeneric(&c.blockExpanded, ...)
decryptBlock -> decryptBlockGeneric
```

`Block.Encrypt` and `Block.Decrypt` stay refused. They check
`alias.InexactOverlap` (through `unsafe.Pointer`) and call
`fips140.RecordNonApproved`; both are manifest functions with the refusal
line `exprStmt` in tools/refusals.tsv (what `Go.lower` reports at
`fips140.RecordNonApproved()`), checked by a generated `#guard`, and
`--check-scope` accepts them only as refused (`SCOPE_AES_REFUSED` in
tools/normalize-go.py). The harness drives `encryptBlock` and
`decryptBlock`, which the public methods end in, and
`EncryptBlockInternal`, which is how the GCM code will reach the cipher. The
six functions outside the Phase 1 set (`New`, `newOutlined`,
`newBlockExpanded`, `encryptBlockGeneric`, `decryptBlockGeneric`,
`expandKeyGeneric`) are accepted by name, whole (`SCOPE_AES_PATH`).

### The eight refusals found, and what closed each

Translating the path with the fragment as it stood stopped eight times.
Each was closed by a form, never by approximating the Go:

1. `func New(key []byte) (*Block, error)`: no parenthesized list of unnamed
   results in the signature grammar. Closed by unnamed result lists.
2. `type Block struct { block }`: no embedded field. Closed by embedded
   fields in the declaration grammar (a bare identifier `T` is the field
   `T T`, as in Go; `*T`, `pkg.T` and a tag are refused).
3. `for i = 0; i < nk; i++` and `for ; i < c.roundKeysSize(); i++`: not a
   statement of the grammar (only the counted loop was). Closed by the
   three-clause `for` in general, with `forCount` kept for the counted
   loop.
4. `&c.blockExpanded` on a `*Block`: a selector through two levels of
   embedded fields (`newBlock`, `encryptBlock`, `decryptBlock`). Closed by
   promoted selectors.
5. `return newOutlined(&Block{}, key)`: a call with several results in
   expression position (`New`). Closed by the returned multi-result call.
6. `for r := 0; r < c.rounds-1; r++` whose body ends in the four-way
   assignment `s0, s1, s2, s3 = t0, t1, t2, t3` (`encryptBlockGeneric`,
   `decryptBlockGeneric`): "a loop whose body may write memory its bound
   reads", because every `storeN` counted as a store write. Closed by the
   loop-bound rule for `storeN` with variable places.
7. A method call in a loop bound (`expandKeyGeneric`). Closed by the
   three-clause loop as a condition loop, whose condition is re-evaluated
   before every iteration.
8. The normalizer did not collect `type block struct { blockExpanded }`
   (aes_noasm.go has link functions, not whole ones) and const.go's tables
   did not reach the package declarations. Closed in the normalizer
   (`package_decls`, `TYPED_PKGS`, const.go with `out` and no functions).

At run time one more stop: `uint8(x)` of a `uint32` (`te0[uint8(s0>>24)]`,
`byteorder.BEPutUint32`'s `byte(v >> 24)`) was no conversion of the
evaluator.

### The two lowering acceptances that were not Go

Translating `newOutlined` gave a tree, but the wrong one: `return nil,
KeySizeError(len(key))` lowered to `ret {errNil, conv int (len key)}`, the
pointer `nil` as the nil `error` and the typed error as a plain `int`. That
was an acceptance of non-Go meaning in the existing lowering. It is closed
before either value is modelled: a `nil` where a value of a type other than
`error` is wanted, and an integer-typed value where an `error` is wanted,
are refused wherever a type is given (assignments, `var`, composite
fields, call arguments, returns). Every route into an error slot is
checked, a call whose callee is missing from the signature table is
refused (a partial table must not let a value through unchecked), `append`
onto a slice of unknown element type is refused (the spread form too), and
a declaration that redeclares a predeclared identifier (`type int8 int`,
`func min`) is refused. The fingerprint of every derived tree (320
definitions, taken before and after each change) is identical outside aes.

### The evaluator's three additions, and the Go probes behind them

Each is checked against go1.24.7 (darwin/arm64, the only platform the
toolchain is installed on here; the probe headers say so). None depends on
the platform.

* **`uint8(x)` and `byte(x)` of a `uint32`** is the low byte
  (`Go.u32_to_u8`, Prelude A4, the twenty-third conversion). Probe
  tools/goprobe-shift, `check7`, over 0, 0x100, 0x00102030, 0xa1b2c3d4 and
  0xffffffff, each bare and shifted by 8, 16 and 24; guards in
  Tests/Prelude.lean and Tests/SemanticsExpr.lean. Two existing guards
  pinned the old refusal of exactly this conversion and were re-pinned
  (`uint8(int32)` stays refused).
* **`GoValue.nilPtr`** (from `GoExpr.nilPtr`): lowering writes it only
  where `nil` is a result of pointer type. It may be returned and compared
  with `nil` (`p == nil` and `p != nil` for a pointer lower and evaluate;
  `nil == nil` and an integer against `nil` are refused), and a
  dereference or a store through it stops the run (Go panics).
* **`GoValue.errVal t v`** (from `GoExpr.errOf t e`): an error of a
  declared integer type, written only for `T(a)` in an `error` slot.
  `== nil` is false and `!= nil` true, either way round; any other
  comparison of an `errVal` is refused. Probe tools/goprobe-nil: `f(n)`
  returning `(nil, E(n))` for `n != 1` and `(new(T), nil)` otherwise,
  checked for `p == nil`, `err == nil`, `err.(E)`, the value and the
  dereference panic; guards in Tests/SemanticsStmt.lean and
  Tests/Lower.lean, section `NilErr`.

Re-pinned in tools/check-axioms.sh, each with a history line: Prelude,
Semantics, Value, Analysis, Lower; and Syntax.lean joined the pinned files,
so eight files are trusted (Prelude, Semantics, Program, Bits, Value,
Analysis, Lower, Syntax). Syntax.lean carries the constructors the
evaluator interprets.

### The lowering forms

* **Embedded fields with promoted selectors**: a field not among a
  struct's own is looked for through its embedded fields, depth by depth,
  the shallowest depth winning; the place is spelled out one direct field
  per step. Two candidates at one depth are refused. Promotion through an
  embedded field whose type is a defined or alias type name, or not a
  struct, is refused (a counterexample, `S{A; C}` with `type A B`, takes
  `s.A.f` in Go): nothing is skipped silently. Methods are ignored.
* **Unnamed result lists**, with and without parameters.
* **The three-clause `for` as `forCond`**: `init; for c { body; post }`
  under a block, so the condition is tested before each iteration, the post
  statement runs after the body, and a variable declared outside keeps its
  final value. A condition with a call is lifted into the body behind
  `if c {} else {break}`, so the call runs every iteration. `continue` is
  refused (which keeps `body; post` exact), as are a body that declares a
  name the post statement reads and taking the address of a variable the
  init declares (Go 1.22 gives each iteration its own copy).
* **A returned multi-result call** (`return f(...)` in a function with two
  or more results of the callee's types) through a temporary.
* **`storeN` with variable places** in `loopBoundSafe` (Analysis.lean): it
  rebinds names only, so it is not a store write; any `storeN` with another
  place still is.
* **`nilPtr` and `errOf` in return slots**, and `p == nil` for pointers.

The miniature packages of tools/goprobe-lowering (`emb`) run the loop
forms, promotion two levels deep and `return build(&Outer{}, n)` under
go1.24.7; their output is pasted in the header and pinned by the guards of
Tests/Lower.lean (namespace `Emb`).

### The harness, the known answers

GoFips140Lean/Phase2/AESProg.lean: `aesProg`, `aesGlobals` (the eleven
tables), `startState` (eleven heap cells in declaration order, `powx`
first), `aesNew`, `aesEncrypt`, `aesDecrypt`, `aesEncryptInternal`,
`aesBlockSize`, `aesRoundKeys`, `aesFuel = 7` (`New` needs 6; with 5 the run
stops with `outOfFuel`). Its guards: FIPS 197 C.1, C.2, C.3, the expanded
key words of AES-128, the ten bad key lengths, `BlockSize`,
`EncryptBlockInternal` equal to `encryptBlock`.

Tests/AESKAT.lean holds 1089 vectors generated by tools/gen-aes-kat.sh
under go1.24.7 with the `purego` tag (the script refuses any other
toolchain and any source whose sha256 differs from its pin, recomputes
C.1 to C.3 from FIPS 197 and with openssl, and `--check` regenerates the
table): FIPS 197 C.1 to C.3 (3), varying plaintext (384: 128 bit positions
for each key size, zero key), varying key (576: 128 + 192 + 256, zero
plaintext), pattern keys and plaintexts (96), expanded keys (15: the C.1 to
C.3 keys and four pattern keys of each size, the first `4 * (rounds + 1)`
words of `enc` and `dec`), bad key lengths 0, 1, 8, 15, 17, 23, 25, 31, 33
and 48 (10: the nil pointer and `KeySizeError(len)`), `BlockSize` (1) and
`EncryptBlockInternal` (4). Every ciphertext is also decrypted. 18 chunk
guards (one per 64 vectors, 1089 in all) and the count guards pin the table; focus
guards pin the key-length error (16, 24 and 32 give a block), the AES-256
key expansion (`nk > 6 && i%nk == 4`, `subw` without `rotw`: the five
AES-256 expanded keys and every 256-bit block vector), and the decryption
schedule's boundaries (`i > 0 && i+4 < n`: the first and last round-key
sets are copies, the others pass through `td0` to `td3`: the decryption
set's first four words are the encryption set's last four and the reverse,
the middle sets are not copies, from the table and from the evaluated
block). Vector values do not depend on the architecture: `purego` compiles
the generic functions everywhere.

### Kernel probes, and why no cipher is kernel-checked

Measured with `/usr/bin/time -l lake env lean -M 6000`, import baseline
1.9 to 2.2 s and 1.37 to 1.39 GB:

| probe | time | peak |
|---|---|---|
| a whole AES-128 block (C.1) by `decide +kernel` through the program | 14.5 s | 5.61 GB |
| one round, concrete words, the same setting | 13.2 s | 5.20 GB |
| one round, concrete words, tables and body as literals | 2.47 s | 1.51 GB |
| one round over free words, tables and body literal | stuck: the kernel refuses (symbolic table index) | 1.40 GB |
| the two 256-byte table identities (`te0[b]` from `sbox0` and `xtime`, `te1` as `te0` rotated) by `decide +kernel` | 5.07 s | 2.00 GB |

The whole block is over the 4 GB budget because the kernel redoes the
translation and the allocation of the eleven tables, not the cipher. So no
cipher is kernel-checked: the known answers are `#guard`s, and the proof of the cipher must pin the
bodies and the state as literals and prove the rounds by statement lemmas.

The kernel cost of AesSrc itself: each link function's
`decide +kernel` was 10.4 s and 4.6 GB, over the budget, because the
grammar's comma lists were `n - 1` left-nested `List.append`s per table.
`appendK` (GoFips140Lean/Go/StmtBuilders.lean, not a trusted file) is
`xs ++ ys` through `List.rec`, with `@[csimp] appendK_eq_append :
@appendK = @List.append` proved, so compiled code is unchanged and
nothing is added to the trust. Now the largest is `decryptBlockGeneric`,
6.24 s and 2.76 GB, and the whole module builds in 60 s and 2.88 GB (it
was 164 s and 4.93 GB). The parsed trees do not change.

### Over-refusals that remain

* The evaluator never compares two typed errors.
* `nil` against an operand of unknown type lowers and stops at run time.
* Appends to struct-field slices are refused until the field's element
  type is known to lowering.

### The planted bugs for AES

tools/aes-mutations.sh plants each bug alone in a copy of the repository
with its build directory, never in the repository (and never in its trusted
files), rebuilds what AESProg.lean imports there (each module under `-M
6000`, given by `weakLeanArgs` in the copy's lakefile only), and elaborates
the catching files with `lake env lean -M 6000`. A bug is caught when every
error of a run is a failing `#guard`. The unchanged copy passes all of them
first (and AesSrc.lean elaborates).

* `rcon-index` (the pinned aes_generic.go, re-normalized in the copy):
  `powx[i/nk-1]` becomes `powx[i/nk]`.
* `dec-boundary` (the same): `i+4 < n` becomes `i+4 <= n`.
* `td-swap` (the same): `td1[uint8(s3>>16)]` and `td3[uint8(s1)]` swap
  their operands in the decryption round.
* `u8-conv` (Prelude.lean, trusted, in the copy): `u32_to_u8` takes the
  second byte.
* `post-first` (Lower.lean, trusted, in the copy): a three-clause loop runs
  its post statement before its body.
* `promoted-depth` (Lower.lean, in the copy): the depth bound of the
  promoted-field search is 0, one short of the one level of embedded fields
  that `c.blockExpanded` on a `*Block` needs, so every selector through an
  embedded field is refused. It is caught at the elaboration of
  AesSrc.lean, which counts as caught only if every error lies in the
  translation of `newBlock`, `encryptBlock` or `decryptBlock` (the
  functions that select one).

Measured (failing `#guard`s per file; each file's peak is its own `lean`
process, and the rebuild of AesSrc, which every bug but the last repeats,
peaked at 2.87 to 2.89 GB in 68 to 71 s):

| bug | AESProg.lean | Tests/AESKAT.lean | other | peak |
|---|---|---|---|---|
| `rcon-index` | 4 | 22 | not run | 2.88 GB (AesSrc rebuild) |
| `dec-boundary` | 3 | 16 | not run | 2.89 GB |
| `td-swap` | 3 | 18 | not run | 2.88 GB |
| `u8-conv` | 4 | 19 | Tests/Prelude.lean: 10 | 2.88 GB |
| `post-first` | 8 | 24 | Tests/Lower.lean: 12 | 2.88 GB (Tests/Lower.lean 2.79 GB) |
| `promoted-depth` | not run | not run | AesSrc.lean: 3 errors, in `newBlockFn`, `encryptBlockFn`, `decryptBlockFn` | 2.88 GB |

The unchanged copy: every file passes (AESProg.lean 3 s and 1.40 GB,
AesSrc.lean 67 s and 2.87 GB, Tests/AESKAT.lean 55 s and 1.49 GB,
Tests/Prelude.lean 1 s, Tests/Lower.lean 27 s and 2.78 GB). The whole
script took 818 s from a warm build, and every run peaked under
2.9 GB. The copies are deleted afterwards and nothing in the repository
changes.

### The gate at the end of the piece

From the warm build, every step under the watchdog (16 GB, 20 minutes, 45
for the axiom gate; 90 for the mutation scripts), one at a time:

- `SERIAL_BUILD=1 tools/check-axioms.sh`: PASS, 2301 library and 118
  `Tests/` theorems, `ALLOW_NATIVE` empty, the eight trusted files at their
  recorded sha256, 124 modules on disk and loaded, 2 declared definitions
  named by no theorem statement but the one listed pair; 713 s.
- `normalize-go.py --check` (8 s), `--selftest` (276 s then; about 6 min 40 s
  since the GCM cases, with 63 manifest files, 382 functions, 382 fragments
  and AST table entries and 271 signatures) and `--check-scope
  tools/phase1-set.tsv` (11 s; 323 functions), `shallow-go.py`,
  `gen-elem-any.py`, `gen-p521-rows.py`, `gen-formula-kat.py`,
  `gen-certs.py` and `gen-sha512-kernel.py --check` (2 s each), and with
  go1.24.7 `gen-aes-kat.sh --check` (1089 vectors, up to date),
  `gen-nistec-kat.sh`, `gen-nistec-lower.sh`, `gen-nistec-vars.sh`,
  `gen-points-kat.sh`, `gen-points-vars.sh`, `gen-sha512-deps-kat.sh`,
  `gen-slices-kat.sh` and `gen-tables-kat.sh --check` (2 to 4 s each): pass;
  `gen-sha512-kat.sh` reproduces Tests/SHA512KAT.lean's table (4 s).
- With go1.24.7: `tools/oracle-check.sh asts` (364 functions, 249
  signatures, 360 originals compared; 14 s; now 382 and 271, 378 compared), `mutation-asts` (60 s, and
  with `PRINT_ASTS_MUTATE_FN=nistec/fiat.p256Mul`, 59 s), `bodies` (1547
  functions; 4 s) and `mutation-bodies` (4 s): PASS.
- All 58 `Tests/` modules built by name, one at a time (2 or 3 s each: the
  axiom gate had just built them), then `lake test`: exit 0.
- tools/aes-mutations.sh (818 s, peak 2.89 GB), tools/sha512-mutations.sh
  (806 s), tools/points-mutations.sh (565 s), tools/nistec-mutations.sh
  (164 s) and tools/formula-mutations.sh (275 s): PASS, every planted bug
  caught.

## AES proved against FIPS 197

The translated block cipher path of "The AES block cipher path, translated
and run" (GoFips140Lean/Phase2/AESProg.lean) is proved equal to a reference
written from FIPS 197 alone, for 128-, 192- and 256-bit keys: the key
expansion, encryption, decryption, and `New` followed by `encryptBlock`,
`decryptBlock` or `EncryptBlockInternal` from the harness's start state.
Design: docs/design/specs/2026-11-06-phase2-aes-design.md, the part on the
proofs against FIPS 197, with its status section and amendments. No
trusted file under `Go/` changed (`TRUSTED_SHA256` is as it was), no
definition was declared (`DECLARED_COUNT` stays 2, `ALLOW_DECLARED_USE`
unchanged), and no existing statement, guard or known answer changed. The
library gained 491 theorems (2301 before, 2792 after); `Tests/` is
unchanged at 118.

### What is proved

* **The reference** (GoFips140Lean/Spec/AES.lean, namespace
  `Go.Spec.AES`): GF(2^8) (`xtime`, `gmul`, `ginv` as `a^254` by repeated
  squaring), the S-box by the inverse and the affine map, `subBytes`,
  `shiftRows`, `mixColumns`, `addRoundKey` and their inverses,
  `keyExpansion` with `rcon`, `cipher`, `invCipher`, the Equivalent Inverse
  Cipher `eqInvCipher` with its schedule `dwOf`/`keyExpansionEIC`, and
  `encrypt`/`decrypt` on a key and a 16-byte block. Definitions and
  `#guard`s only: the S-box and inverse S-box tables, §4.2's example, Rcon
  1 to 10, Appendix A.1 to A.3 (all 44, 52 and 60 words), Appendix B round
  by round, Appendix C.1 to C.3 (from the 2001 text; the 2023 update moved
  them to NIST's example-values page) and C.1's equivalent-inverse schedule
  `ik_sch`. The Appendix data were compared string for string with the text
  of both editions of the standard. Tests/AESSpec.lean checks the reference
  against the 1078 go1.24.7 known answers it can be compared on (the other
  11 are the ten bad key lengths and `BlockSize`), as a check only.
* **The reference's own theorems** (Spec/AESSbox.lean, Spec/AESInv.lean):
  `invSbox_sbox`, `sbox_invSbox`; `invMixColumns_mixColumns`;
  `eqInvCipher_dwOf` (FIPS 197 §5.3.5: the Equivalent Inverse Cipher with
  `dwOf Nr w` is `invCipher Nr w`, for every `Nr` and every `w`);
  `invCipher_cipher` (`invCipher Nr w (cipher Nr w inp) = inp` for every
  16-byte `inp`, every `Nr` and `w`) and `decrypt_encrypt`.
* **Theorem 1, the key expansion** (`expandKeyGeneric_fips`,
  Gate/AesSchedule.lean; `new_ok`, Gate/AesNew.lean; `aesNew_ok`,
  Gate/AesHarness.lean). `expandKeyGeneric` on a block at any heap pointer
  `.hptr cb q` and a key at any cell, path and offset writes, as `enc`,
  FIPS 197's `KeyExpansion(key)` packed big-endian, and, as `dec`, the
  Equivalent Inverse Cipher's round keys with the sets in reverse order
  (`revKeys`); the words from `4(Nr+1)` on keep what the array held. From
  the harness, `aesNew key = some (.block (.hptr 12 []), keyedSt key)`,
  `keyedSt key` being the tables, the key and the block holding
  `encWords key`/`decWords key` (those words, then zeros up to sixty).
  `expandEncRef_spec`, `expandDecRef_spec` carry the Go-shaped schedules
  to FIPS 197; `rcon_pack` is Go's `powx[i/nk-1] << 24` as `Rcon[i/nk]`.
* **Theorem 2, encryption** (`encryptBlockGeneric_eq`, `encryptBlock_eq`,
  `encryptBlockInternal_eq`, `encryptBlock_cipher`,
  `encryptBlockInternal_cipher`, Gate/AesCipher.lean): from any state whose
  tables are in place (`TablesOK`), a block with any 60 round-key words
  `ks` and `2 ≤ Nr ≤ 14`, a source of at least 16 bytes and a destination
  of at least 16 (any cell, path, offset; `dst` may be `src` or overlap
  it), the call returns `none` and changes exactly the 16 destination bytes,
  to `encRef Nr ks src`; when `ks` is `KeyExpansion` packed, that is
  `Cipher` (`encRef_spec`). `encryptBlock_frame`: after the call the tables
  are still in place and every other cell reads as before.
* **Theorem 3, decryption** (`decryptBlockGeneric_eq`, `decryptBlock_eq`,
  `decRef_invCipher`, `decryptBlockGeneric_invCipher`,
  `decryptBlock_invCipher`, `decryptBlock_frame`): the same with `dec`,
  giving `decRef Nr ks src`, the table form of the Equivalent Inverse
  Cipher, which is `InvCipher` when `dec` holds `revKeys Nr (dwOf Nr w)`.
  go1.24.7 has no decryption counterpart of `EncryptBlockInternal` (only
  `EncryptBlockInternal` exists, for GCM), so decryption has the two entry
  points.
* **The bounds stops.** `src[15]` and `dst[15]` are Go's bounds checks; a
  slice shorter than 16 bytes ends the call in `.error .typeError`, the
  evaluator's stand-in for the index panic, and an error carries no state,
  so nothing is written: `encryptBlockGeneric_short_src`,
  `encryptBlock_short_src`, `encryptBlockInternal_short_src`, the three
  `_short_dst`, and `decryptBlockGeneric_short_src`,
  `decryptBlock_short_src`, `decryptBlockGeneric_short_dst`,
  `decryptBlock_short_dst`. The source check comes before any round; the
  destination check comes after the last round and the final key, so the
  short-destination theorems run the whole cipher and keep the source and
  `Nr` hypotheses.
* **Theorem 4, from the harness** (Gate/AesHarness.lean), for a key of 16,
  24 or 32 bytes and a 16-byte source: `aesEncrypt_ok` and
  `aesEncryptInternal_ok` give `Spec.AES.encrypt key src`, `aesDecrypt_ok`
  gives `Spec.AES.decrypt key src`, `aes_roundTrip` gives back `src`;
  `aesNew_encrypt`, `aesNew_encryptInternal` and `aesNew_decrypt` state
  `New` then encryption (through `encryptBlock` or `EncryptBlockInternal`)
  or decryption from the real start state, equal to `Cipher`/`InvCipher`
  under `KeyExpansion`, in one statement; `aesNew_roundTrip` states `New`,
  then encryption, then decryption of its output, giving back the source.
  `aesNew_bad`: any other key length below 2^63 gives `KeySizeError(len)`
  and leaves a zero block in cell 12.
  `aesEncrypt_short`, `aesEncryptInternal_short`, `aesDecrypt_short`: a
  source shorter than 16 bytes gives no result. `aesBlockSize_ok`:
  `BlockSize` is 16. `aesRoundKeys_ok` reads back the schedules
  `keyedSt` holds. `aes_encrypt_decrypt_seq` runs `encryptBlock` then
  `decryptBlock` on the state the first call left.

### The hypotheses, and what each is for

* `2 ≤ Nr` (theorems 2 and 3): Go's last round reads `t0`–`t3`, which hold
  the state only after at least one middle round; with `Nr = 1` Go would
  encrypt zeros (a guard runs that case and finds the last round of the
  zero state). Every key size has `Nr ≥ 10`.
* `Nr ≤ 14` and `ks.length = 60`: the round keys `4 Nr .. 4 Nr + 3` lie
  inside the block's 60-word arrays.
* `16 ≤ len` and `16 ≤ cap` of both slices, `off + len ≤` the cell's
  length: Go's bounds checks pass; the stop theorems cover the rest.
* `ck ≠ cb` (the key expansion): `expandKeyGeneric` reads the key between
  writes to the block, so the key must not share the block's cell. The
  ciphers need nothing like it: every read happens before the first
  `BEPutUint32`, so `dst` may alias `src`.
* `11 ≤ cb` (the key expansion; `11 ≤ cd` in the frame lemmas): the block
  (the destination) is not one of the eleven table cells, so the writes
  keep `TablesOK`.
* `len < 2^63` (`aesNew_bad`, `new_badKey`): the key length is an `int`.
* The zero block a bad key leaves: `New` allocates `&Block{}` before
  `newOutlined` tests the length, so the heap after a bad key holds a block
  with `rounds = 0` and zero arrays; `aesNew_bad` states it.
* `src.length = 16` at the harness: Go accepts a longer source and reads its
  first 16 bytes (a guard checks a 19-byte source); the function-level
  theorems take any length of at least 16, so only the harness statements
  are narrower.

### How it is proved

* **No cipher statement is a kernel check.** Every statement of the two
  ciphers and of the key expansion reads the heap at a symbolic place (a
  round key through `xk`, a table at a symbolic index, `c.enc[i-1]`), which
  is stuck in the kernel; a whole block through the program was 14.5 s and
  5.61 GB in the earlier probe. So the ciphers and the key expansion are
  tactic proofs by statement lemmas over a symbolic state, and the kernel
  checks of this work are the table identities, the body pins, the program
  lookups, the canonical state and a few closed side conditions (below).
* **A state normal form** (Compose/StateForm.lean). Compose/Slices.lean's
  statement lemmas give `{ st with env := … }`; applied to a state that is
  itself such a term, each step copies the previous state once per field,
  so the goal grows about fivefold per statement and the third statement
  of a round already printed hundreds of lines. With the state written
  `mkSt env store frames heap globals` and each lemma restated to return a
  `mkSt` (`define_global_S`, `define_val_S`, `assign_S`, `compound_S`,
  `store_S`, `storeN_S`, `call_S`, `callTo_fresh_S`, `ifElse_*_S`, `ret_S`,
  `define_newObj_S`, `invoke_S`, each a one-line corollary), the goal stays
  flat: a whole 38-statement middle round elaborates in about 1.2 s above
  the file's baseline. StateForm also holds the field reads through a
  pointer at any path (`evalExpr_load_field_at` and the like): the block
  arrives as `&c.block.blockExpanded`, a pointer with a field path.
* **The environment has a concrete spine.** `invoke` replaces the frame by
  the callee's parameters, so inside a body the environment is a literal
  list of names with symbolic values (`cipherEnv`, `rEnv`, `expandEnv`);
  `List.lookup` walks it and `envSet` on it computes. `cipherEnv` is
  `#guard`ed against the environment the evaluator builds at loop entry.
* **The tables are an invariant**, `TablesOK hp g` (Gate/AesBody.lean): the
  eleven names look up to cells 0 to 10 and `hp.take 11` is the eleven
  literal cells (generated from const.go by tools/gen-aes-tables.py). It is
  what a table read needs, holds in the canonical state (`tablesOK_canon`,
  `tablesOK_start`), and is kept by an append and by any write to a cell
  from 11 on, so it is carried through every call.
* **The bodies and the state pinned.** All 17 functions' lowered bodies are
  pinned as literals by `kernel_rfl` (`encryptBlockGenericFn_eq` and the
  rest), with their program lookups, and `startState_eq` pins the canonical
  state; no later proof reduces the translation or the allocation. The
  body slices (`encPre`, `encLoop`, `encLast`, `encPost`) are tied to the
  translation through those pins.
* **Calls by call lemmas**, not stubs (Gate/AesDeps.lean): `subw`, `rotw`,
  `roundKeysSize`, `byteorder.BEUint32` and `byteorder.BEPutUint32` each
  have a lemma `invoke aesProg (callWith aesProg n) f args st = .ok (…)`
  from any state, used through `call_S` and `callTo_fresh_S`.
* **The rounds** (Gate/AesRound.lean): one lemma per middle round
  (`encRound_free`, 38 statements), the last round with its four stores
  (`encTail_free`, 36 + 9) and the first part (`encPre_eq`, 20), each one
  chain of the S-form lemmas, stated with the tables and the round keys
  free and wrapped for `TablesOK`/`cipherEnv` (`encRound_step`,
  `encTail_eq`); the same for decryption. The six chains and the two
  short-destination chains of Gate/AesCipher.lean are generated by
  tools/gen-aes-round.py, whose `--check` CI runs.
* **The loops.** The round loop is a counted loop folded by an indexed
  variant of `forCount_pure_eq_foldl_calls` (Compose/LoopBreak.lean), with
  the iteration number in the invariant (Gate/AesLoops.lean). The key
  expansion's first and third loops are condition loops; the second,
  `for ; i < c.roundKeysSize(); i++`, lowers to `forCond true [call; if i
  < %t1 {} else {break}; …]`, a loop whose condition is always true and
  which ends by `break`, so it needs its own lemma (`forCond_break_eq`,
  `forCond_break_idx`: `N` full iterations, one that breaks, `N < fuel`,
  inside a call `defaultLoopFuel = 2^32`). Because the heap after a write
  exists only through `modP`, the key expansion's loops use existential
  forms indexed by the iteration (`forCond_pure_idx`, `forCount_exists_idx`).
* **Go-shaped references, then FIPS 197.** Each Go piece is first proved
  equal to a function written in Go's shape over `UInt32` (`encRoundRef`,
  `encRef`, `decRef`, `expandEncRef`, `expandDecRef`; Gate/AesWords.lean,
  Gate/AesExpand.lean), then carried to FIPS 197 through `packW` (four bytes
  as a big-endian word): `packW` is a homomorphism for XOR (core's
  `UInt32.shiftLeft_xor`, `UInt8.toUInt32_xor`, `UInt32.toUInt8_xor`,
  `UInt32.shiftRight_or`), OR of disjoint bytes is XOR (`or4_eq_xor4`), and
  the table identities give `te0`–`te3` and `td0`–`td3` as MixColumns and
  InvMixColumns of the S-boxes. `xtime_xor` is proved generically from
  `UInt8.shiftLeft_xor` and a split on the top bit (a 65536-case check
  measured 16.2 s and 3.12 GB, too close to the cap to keep).
* **Small integers by `decide`.** Every `int` on the path is below 64, so
  the `Int64` facts the evaluator needs (`+ - * / % < > ==` on `Int64.ofNat
  a`, `Int64.ofNat b`) are a finite table, `i64_small`, checked in four
  16-row kernel checks (the whole table in one check peaked at 3.90 GB).

### Kernel checks and their cost

Measured on scratch copies with `/usr/bin/time -l lake env lean -M 6000`
and the profiler, import baseline about 2.3 s and 1.41 GB. Each `decide`,
`decide +kernel` and `kernel_rfl` is preceded by a `#guard` of the same
claim.

| check | kernel time | note |
|---|---|---|
| `sbox0n_all`, `sbox1n_all` (Go's S-boxes against the reference's, 256 bytes) | 5.95 s, 5.9 s | Gate/AesTables.lean, module peak 2.76 GB |
| the eight `te`/`td` identities, 256 bytes each | 1.9 to 2.3 s each | stated over `gmul` and the S-boxes |
| the eleven table lengths, `powxn_rcon_all` | under 0.5 s | `decide +kernel` (plain `decide` hit the recursion limit) |
| `invSbox_sbox_all`, `sbox_invSbox_all` | about 9 s each | Spec/AESSbox.lean, 18.9 s and 2.26 GB together |
| the 17 body pins and 17 lookups (`kernel_rfl`), `startState_eq` | 3.6 to 5.1 s each, the largest 8.3 s | Gate/AesBody.lean, 66 s and 3.04 GB for the module |
| `i64_small_r0/16/32/48` | 3.13 to 3.42 s each | Compose/StateForm.lean |
| the single-byte facts of Gate/AesWords.lean (masks, shifts) | under 0.06 s each | |
| `rotwP_all` | under 0.43 s | Gate/AesSchedule.lean |
| `invMix_d0_all` to `invMix_d3_all` | 0.82 to 0.94 s each | Spec/AESInv.lean; four by the circulant symmetry instead of sixteen |

The design's measurements before the proofs (scratch files, the same
command):

| measured | time | peak |
|---|---|---|
| imports and helpers | 2.61 s | 1.44 GB |
| with the round literals and their guards | 2.71 s | 1.46 GB |
| a whole middle round, one theorem (38 statements) | 3.93 s | 1.53 GB |
| the round in four quarters and a tail, composed | 3.76 s | 1.52 GB |
| the last round, one theorem (36 statements) | 3.30 s | 1.50 GB |
| `xtime (a ^^^ b) = xtime a ^^^ xtime b`, 65536 cases | 16.0 s kernel | 3.13 GB |
| `te0` from the S-box, 256 cases | 1.93 s kernel | 1.14 GB |
| `sbox0` against the computed S-box (`ginv` by squaring) | 6.5 s kernel | 1.78 GB |
| OR of four shifted bytes is their XOR, free bytes | under 0.1 s | 0.45 GB |

Without the normal form the goal grew about fivefold per statement; with it
the per-statement cost is flat (the quarters cost 0.2 to 0.4 s each), so
each round is one lemma. The `storeN` step of a round is the slowest
single step, about 0.5 s.

Module builds (`lake build` by name, one at a time, each figure the
module's own time and peak):

| module | time | peak |
|---|---|---|
| Spec/AES | 1.8 s | 0.44 GB |
| Spec/AESSbox | 19 s | 2.26 GB |
| Spec/AESInv | 7.4 s | 0.68 GB |
| Compose/StateForm | 14.7 s | 1.45 GB |
| Compose/LoopBreak | 2.3 s | 1.42 GB |
| Gate/AesTables | 31.5 s | 2.76 GB |
| Gate/AesBody | 66 s | 3.04 GB |
| Gate/AesWords | 3.0 s | 1.43 GB |
| Gate/AesDeps | 4.8 s | 1.53 GB |
| Gate/AesRound | 8.7 s | 1.86 GB |
| Gate/AesLoops | 2.8 s | 1.43 GB |
| Gate/AesExpand | 8.6 s | 1.59 GB |
| Gate/AesSchedule | 2.8 s | 1.47 GB |
| Gate/AesCipher | 20.8 s | 1.61 GB |
| Gate/AesNew | 3.4 s | 1.47 GB |
| Gate/AesHarness | 16.2 s | 1.51 GB |
| Tests/AESSpec | 62 to 72 s | 1.37 GB |
| Tests/AESSchedule | 2.4 s | 1.41 GB |

No theorem's tactic elaboration reached 3 s (the largest single entry,
in Gate/AesRound.lean, is 2.74 s), and outside the table above no kernel
check was reported at the profiler thresholds used (100 to 500 ms). Every
check is far under the 60 s and 4 GB of a kernel check and the 90 s and
4 GB of one theorem's elaboration. The first version of
`aesNew_ok` took 5.4 s in the kernel (and `aesBlockSize_ok` 9.4 s, the
file 3.95 GB) because a `simp` unfolded `bind` around `startState`; the
proofs rewrite with `startState_eq` first, and the pattern is worth keeping
for any proof about `aesNew`.

### Tests

* Every statement was first checked on concrete data by `#guard` before it
  was proved. The guards run the real evaluator: FIPS 197 A.1 to A.3
  through `New` and through `expandKeyGeneric` alone (the arrays filled
  with `0xdeadbeef` first, the words above `4(nk+7)` left as they were,
  each loop's fuel exact: one unit less gives `outOfFuel`); C.1 to C.3
  through `encryptBlock`, `encryptBlockGeneric`, `EncryptBlockInternal`,
  `decryptBlock` and `decryptBlockGeneric`, with the block inside a larger
  struct, `dst` equal to `src`, `dst` and `src` overlapping by one byte both
  ways round, 15- and 0-byte slices, and `rounds = 1`; the harness on C.1
  to C.3, other keys, the ten bad lengths and sources of 0, 1, 15 and 19
  bytes; `New` with the key at an offset and the block inside a struct.
* Tests/AESSchedule.lean checks `expandEncRef_spec` and `expandDecRef_spec`
  on the fifteen expanded keys of Tests/AESKAT.lean (go1.24.7's `enc` and
  `dec` arrays).
* The break loop's fuel: guards on a small loop (fuel `μ + 1` breaks, `μ`
  runs out) and on the key expansion's second loop.

### The planted bugs for the proofs

tools/aes-mutations.sh gains four bugs in the reference, beside the six of
the translation (each in a copy of the repository, as before). Each is
caught by the reference's own guards, and by Tests/AESSpec.lean's known
answers built on a copy of the reference with its guards deleted:

| bug | planted | Spec/AES.lean | Tests/AESSpec.lean |
|---|---|---|---|
| `spec-rcon` | `rcon j` is `Nat.repeat xtime j 1`, one power of x too many | 30 failing guards (Rcon, Appendix A, and everything after) | 18 |
| `spec-sbox` | `sbox` returns 0xee at 0x53 (the reference has no table to edit) | 4 (the S-box table, Appendix B and C) | 17 |
| `spec-eic-last` | `dwOf` applies `invMixColumn` to the last round key too | 4 (`decryptEIC` on C.1 to C.3, `ik_sch`) | 17 |
| `spec-shiftrows` | row 2 of `shiftRows` moves left by 1, not 2 | 18 (Appendix B's round-1 ShiftRows, Appendix C) | 18 |

Each run of Spec/AES.lean took 2 s and 0.43 GB; Tests/AESSpec.lean 22 to 66
s and 1.37 GB. The six earlier bugs are caught as before.

### What this does not cover

* `Block.Encrypt` and `Block.Decrypt` stay refused (design Decision 4):
  their own length and overlap checks (`alias.InexactOverlap`) and
  `fips140.RecordNonApproved` are not translated, and nothing here is
  about them. The theorems are about `encryptBlock`, `decryptBlock` and
  `EncryptBlockInternal`, which the public methods end in.
* CBC, CTR and GCM; `KeySizeError.Error`; the CAST self-test; the
  assembly; constant-time behaviour, as everywhere. The proofs are about
  the generic Go functions that the `purego` build compiles (aes_generic.go,
  aes_noasm.go), not the assembly path a default build takes on amd64,
  arm64 and other architectures with AES instructions.
* **For GCM, later.** `aes_encrypt_decrypt_seq` is a demonstration of two
  calls in a row from the harness. GCM calls `EncryptBlockInternal` many
  times, often in place, with the `Block` at a struct-field path; the frame
  lemma (`encryptBlock_frame`) covers only a destination in a different
  cell from the block, and the cipher lemmas take heap slices only (no
  frame-local arrays). GCM will need a frame lemma for a destination in the
  block's own cell, or at a path beside it, and the lemmas over frame
  arrays if its buffers live there.
* The harness theorems take a 16-byte source; the function-level theorems
  cover any length of at least 16.
* `Nr = 1` and `Nr > 14` are outside theorems 2 and 3 (no key size gives
  them).
* The probes of the evaluator's `uint8(uint32)` conversion and nil/typed
  errors ran on darwin/arm64, the only platform go1.24.7 is installed on
  here. Re-running them on linux/amd64 stays open; the proofs rest on the
  evaluator's definitions, not on the probes.

### The gate at the end of the piece

From the warm build, every Lean step under the watchdog (16 GB, 20
minutes, 45 for the axiom gate, 90 for the mutation script), one at a
time:

- `python3 tools/gen-aes-round.py --check` (8 blocks current),
  `gen-aes-tables.py --check`, `gen-sha512-kernel.py --check`,
  `normalize-go.py --check` and `--check-scope tools/phase1-set.tsv` (323
  functions), and with go1.24.7 `tools/gen-aes-kat.sh --check` (1089
  vectors, up to date): pass.
- `lake build GoFips140Lean`: exit 0 (168 s, 2.89 GB, rebuilding every AES
  module from Spec/AES on).
- Tests/AESKAT, Tests/AESSpec (72 s, 1.38 GB) and Tests/AESSchedule built by
  name, one at a time, then `lake test`: exit 0.
- `SERIAL_BUILD=1 tools/check-axioms.sh`: PASS, 2792 library and 118
  `Tests/` theorems, `ALLOW_NATIVE` empty, the eight trusted files at their
  recorded sha256, 140 modules on disk and loaded, 2 declared definitions
  named by no theorem statement but the one listed pair; 737 s, 1.52 GB.
- tools/aes-mutations.sh: PASS, all ten bugs caught (the six of the
  translation with the counts of "The planted bugs for AES", the four in
  the reference with the counts above), the baseline copy clean
  (Tests/AESSpec 68 s, 1.37 GB); 1050 s, peak 2.90 GB (the AesSrc
  rebuilds). The working tree is unchanged afterwards. A first run was
  stopped by the watchdog's machine-wide limit while another build was
  running on the machine; the rerun passed.


## The GCM core, translated and run

The 21 functions of the generic AES-GCM of crypto/internal/fips140/aes/gcm at
go1.24.7 under `purego` (`New`, `newGCM`, `GCM.NonceSize`, `GCM.Overhead`,
`seal`, `open`, `sealGeneric`, `openGeneric`, `deriveCounterGeneric`,
`gcmCounterCryptGeneric`, `gcmInc32`, `gcmAuthGeneric`,
`checkGenericIsExpected`, `initGCM`, `ghash`, `reverseBits`, `ghashAdd`,
`ghashDouble`, `ghashMul`, `updateBlocks`, `ghashUpdate`) are translated
from the pinned source (GoFips140Lean/Phase1/AesGcmSrc.lean) and linked with
the AES block cipher into one program, `gcmProg` (GoFips140Lean/Phase2/
GCMProg.lean). `NonceSize` and `Overhead` are whole functions; the other 19
are link functions of an unnamed package linked `link_with` aes, as the
edwards25519 points are with the field, so every function keeps its
unqualified name and `aesProg` is a prefix of `gcmProg`. Design:
docs/design/specs/2026-11-11-phase2-gcm-design.md, with its section on
status and amendments. The proofs against SP 800-38D are a later piece; this one
runs the code and checks it against known answers, and proves no theorem
about the cipher mode (the one theorem it adds, `gcm_readOnlyLinked`, is a
check on the lowering, below).

### The call path

```
New(key) [aes]  -> a *Block, as in the AES piece
gcmNew(block, nonceSize, tagSize) -> newGCM(&GCM{}, block, nonceSize, tagSize)
  tagSize < 12 || tagSize > 16: nil, "cipher: incorrect tag size given to GCM"
  nonceSize <= 0:               nil, "cipher: the nonce can't have zero length"
  g.cipher = *cipher; g.nonceSize, g.tagSize set; initGCM(g) (empty)
gcmSeal(out, g, nonce, pt, aad) -> sealGeneric
  EncryptBlockInternal(&g.cipher, H[:], H[:])        H = E(K, 0)
  deriveCounterGeneric(&H, &counter, nonce)           J0 (12 bytes: nonce||1; else GHASH)
  gcmCounterCryptGeneric(.., tagMask[:], tagMask[:], &counter)   E(K, J0)
  gcmCounterCryptGeneric(.., out, pt, &counter)       CTR with a 32-bit wrap (gcmInc32)
  gcmAuthGeneric(tag[:], &H, &tagMask, ct, aad)       GHASH(aad, ct, lengths) ^ tagMask
    -> ghash: the table of multiples of H (reverseBits, ghashDouble, ghashAdd),
       then ghashUpdate -> updateBlocks -> ghashMul (the reduction table)
gcmOpen(out, g, nonce, ct, aad) -> openGeneric
  the same up to the tag, then ConstantTimeCompare(expectedTag[:tagSize], tag);
  on a mismatch: errOpen, before a byte of out is written; else gcmCounterCryptGeneric(out)
```

`GCM.Seal`, `GCM.sealAfterIndicator`, `GCM.Open`, `sliceForAppend`, `GHASH`,
`SealWithRandomNonce`, the nonce wrappers (`NewGCMWithCounterNonce`,
`NewGCMForTLS12`, `NewGCMForTLS13`, `NewGCMForSSH`) and `cmac.go`,
`ctrkdf.go` and `cast.go` stay refused or out of scope, each with the reason
in the spec's Decision 2. `GCM.Seal`, `GCM.sealAfterIndicator` and `GHASH`
have their refusal line in tools/refusals.tsv (`exprStmt` at
`fips140.RecordNonApproved()`, `sel` at `.nonceSize`, `exprStmt`), pinned by
a generated `#guard`, and `--check-scope` accepts them only as refused
(`SCOPE_GCM_REFUSED`); `GCM.Open` and `sliceForAppend` do not parse (named
results of slice type, `clear`, a nil slice returned for `[]byte`) and are
recorded here only. The 14 functions outside the Phase 1 set are accepted by
name, whole (`SCOPE_GCM_PATH`). The harness makes the checks that
`sealAfterIndicator` and `Open` make before the generic code: the nonce
length, and `alias.InexactOverlap`/`alias.AnyOverlap` on the output buffer
(`gcmSealSlices`, `gcmOpenSlices`, on heap slices, in Lean).

### The thirteen refusals found, and what closed each

Translating the core with the fragment as it stood stopped thirteen times
(spec, "What the fragment refuses today"). Each was closed by a form, never
by approximating the Go:

1. A string outside `panic` (`return nil, errors.New("…")`, `var errOpen =
   errors.New("…")`): `errors.New("…")` is an operand of the grammar, as a
   one-string-argument call (lowering refuses every callee but
   `errors.New`).
2. `make([]T, k)`: a rule of its own (`make` is a grammar atom now, so no
   identifier or selector `make`).
3. `seal` and `open` are tokens of Lean: renamed `gcmSeal` and `gcmOpen` (the
   `rename` rewrite, across the files of the package).
4. `[gcmBlockSize]byte`, a constant as an array length: the `const-len`
   rewrite, which reads the constants of every file of the package.
5. `uint16`, for `ghashReductionTable`: a type, a value and a zero value, and
   one conversion, `uint64(x)` (the twenty-fourth, `u16_to_u64`, zero
   extension). Nothing else of `uint16`.
6. `var ghashReductionTable = []uint16{…}`: a package table may be a slice
   literal of constants (the cell holds the array; only `x[i]` is lowered).
7. `tagSize < gcmMinimumTagSize || tagSize > gcmBlockSize`: `||` on two bools.
8. `if … != 1 { return errOpen }`: a guarded return whose value needs a lift,
   as a block `if` with the lift inside it. An error variable is read
   through its cell.
9. `productTable[reverseBits(i)] = …`: a call in the index of a target,
   lifted before the value's calls.
10. `t := productTable[word&0xf]; t.low`: the element type of an indexed
    array, pointer to array or slice of structs reaches the name.
11. `y.low ^= byteorder.BEUint64(blocks)`: an operand read next to a call, in
    Go's unspecified order, accepted when the callee is read-only.
12. `aes.Block` and `aes.EncryptBlockInternal`: linking with the AES program
    under unqualified names (the qualifier rewrite `field-qual`, extended to
    one function name) and four renames (`New` → `gcmNew`,
    `checkGenericIsExpected` → `gcmCheckGenericIsExpected`, and the two
    above).
13. gcm_generic.go was not pinned (and xor_generic.go, the purego core of
    `XORBytes`, is pinned too, for the generator); `byteorder.BEUint64` was
    not a link function; `subtle.XORBytes` had no linkable form.

### The evaluator's two additions, and the Go probes behind them

* **`uint16`, read and widened.** `GoType.uint16`, `GoValue.u16`, the zero
  value, typed constants below 2^16 and `convVal .uint64 (.u16 x)`. Probe
  tools/goprobe-shift, `check8`: `uint64(x)` and `uint64(x) << 48` for 0,
  0x1c20, 0xe100 and 0xffff (0xe100 shifted is 0xe100000000000000, as the
  reduction constant). Guards in Tests/Prelude.lean and
  Tests/SemanticsExpr.lean. Every other use is refused, each pinned:
  arithmetic, comparison, shifts, other conversions to or from it. Lowering
  refuses `uint16(e)` too, and `x == nil` for a `uint16`.
* **`||` on two bools.** `binVal .or (.bool a) (.bool b)` is `a || b`, both
  operands evaluated, as `&&` is (an operand that stops, stops the run: an
  over-refusal, never a wrong value); lowering refuses a call, `new(T)` or
  package variable in the right operand. Probe tools/goprobe-control:
  the four-row table, `true || panics()` (Go does not call it; this
  evaluator would, which is why lowering refuses a call there) and a range
  test `a < 12 || a > 16` on 11, 12, 16 and 17. Guards in
  Tests/SemanticsExpr.lean, Tests/Lower.lean and Tests/Rejection.lean.

Re-pinned in tools/check-axioms.sh, each with a history line: Prelude,
Semantics, Value, Syntax, Analysis, Lower. Program and Bits did not change.
Compose/Reloc.lean and Compose/RelocAlloc.lean (not trusted) gained the
arms the new constructors force. The fingerprint of every `GoFunc` and
`List GoStmt` constant (363 at the start; 384 now, 21 gcm `Fn`, the
read-only copy of `reverseBits`, `byteorderBEUint64Fn` and `xorBytesFn`
added, the three `Ast`s gone) was taken before the first trusted change and
compared after each: nothing outside aes/gcm, byteorder and Phase2/XorBytes
moved.

### The lowering forms

* **A slice-literal package table** `var x = []T{c0, …}` of integer or
  `uint16` constants: an array cell, only `x[i]` lowered; a table of
  structs, a keyed or empty one, a non-constant element and an out-of-range
  constant are refused, and so is every use but the index (`tab[0] = 1`,
  `tab[:2]`, `x := tab`).
* **An error variable** `var x = errors.New("…")`: a cell holding
  `.err (some "…")`, read as a package variable, never by address.
* **A guarded return that needs a lift** (`guardedRet`).
* **A call in a target's index**, `a[f(i)] = v` and `a[f(i)] op= v`, lifted
  before the value's calls.
* **The element type of `t := a[i]`** for a struct element of an array, a
  pointer to one or a slice.
* **Read-only callees.** `Pkg.readOnly` is a list of names with their lowered
  bodies. When every call lifted before an operand read is of a listed name,
  the read is accepted; lowering checks each listed body with
  `Analysis.readOnly` (no store through a pointer, slice element or heap
  place, no `copy`, no `append`, no call, no heap local) and refuses the
  package otherwise. Go leaves the order of the read and the call
  unspecified; with a callee that writes nothing the orders agree on every
  run that completes (when both can stop the run, the stop reported is the
  call's). The gcm package lists `byteorder.BEUint64` and its own
  `reverseBits`. `Lower.readOnlyLinked pk prog` is the check that the program
  links each listed name to a read-only body, and the theorem
  `gcm_readOnlyLinked` (GCMProg.lean, in THEOREMS, `propext` only) states it
  for `aesGcmLinkPkg` and `gcmProg`: the rule is sound only for a program
  that satisfies it. Tests/Lower.lean pins the pair of cases: the same
  statement with a callee that writes stays refused.

The miniature package `gcmmini` of tools/goprobe-lowering runs each form
under go1.24.7; its output is pasted in the header and pinned by the guards
of Tests/Lower.lean (namespace `Gcm`), with the refusals in
Tests/Rejection.lean (`GcmRefusals`).

### The functions refused, and why

See "The call path" above and the spec's Decision 2: `GCM.Seal`
(`fips140.RecordNonApproved`), `GCM.sealAfterIndicator` and `GCM.Open` (the
two `alias` checks through `unsafe.Pointer`; a nil slice; `clear`),
`sliceForAppend` (named slice results; `make` with a length that is not a
constant), `GHASH` (`RecordNonApproved`), `SealWithRandomNonce` (`drbg.Read`),
the four counter-nonce constructors and their methods, CMAC, the counter KDF
and the CAST. Nothing is approximated: none of them is in `gcmProg`.

### The declared stand-in

`subtle.XORBytes` (GoFips140Lean/Phase2/XorBytes.lean): Go's function
without the overlap panic and with `xorBytes` written as the byte loop of
its doc comment (`n := min(len(x), len(y))`; return 0 if `n == 0`; panic
"subtle.XORBytes: dst too short" if `n > len(dst)`; `dst[i] = x[i] ^ y[i]`),
parsed and lowered like a translated function. The `GOFIPS: declared` marker
moved to it from `XORBytes.result`, so `DECLARED_COUNT` is 2 and
`ALLOW_DECLARED_USE` is empty; no theorem statement names it, and the gate
lists `gcm_readOnlyLinked` in its informational line (it rests on `xorBytesFn`
through `gcmProg`'s lookup). **Precondition** (the doc comment's): dst and x or
y overlap exactly or not at all. The stand-in agrees with Go on every call
that meets it and, on one that does not, does what the byte loop does and
does not panic. No call in the gcm package reaches it so: the three call
sites are gcm_generic.go lines 76 and 84 (`gcmCounterCryptGeneric`: `mask[:]`
is a fresh local and `out`, `src` are one local slice twice, the exact
overlap of `tagMask[:]`, or the caller's buffers, which the harness refuses
to run on an inexact overlap, as gcm.go:80 and :111 do) and 104
(`gcmAuthGeneric`: the caller's `out` and the locals `S` and `tagMask`). It
is checked against go1.24.7's `XORBytes` vectors (eight, exact overlaps with
`x` and with `y` among them), against `XORBytes.result`, and by the guards of
Phase2/XorBytes.lean. The inexact overlap is not modelled.

### The harness

GoFips140Lean/Phase2/GCMProg.lean: `gcmFns`, `gcmDeps`, `gcmProg` (43
functions: the 17 of `aesProg`, the 21, then `subtle.XORBytes`,
`subtle.ConstantTimeCompare`, `subtle.ConstantTimeByteEq`,
`byteorder.BEUint64`, `byteorder.BEPutUint64`), `gcmGlobals` and
`startState` (thirteen heap cells: the eleven AES tables, then `errOpen`,
cell 11, and `ghashReductionTable`, cell 12), `gcmFuel = 8` (the deepest
chain is seven functions; 7 run, 6 stop with `outOfFuel`), `gcmNew` (aes's
`New` and then `gcmNew`, both through `runProg gcmProg` from the start state),
`gcmSeal`, `gcmOpen` with a buffer layout (separate cells or in place),
`gcmSealSlices`, `gcmOpenSlices` on heap slices, and entry points for the
internal functions (`inc32Run`, `ctrRun`, `j0Run`, `ghashRun`,
`reverseBitsRun`, `doubleRun`, `addRun`, `hRun`). Not modelled, stated in the
header: Go's panic for a plaintext longer than (2^32 - 2) * 16 bytes (about
6.9e10, out of reach), and that Go's `Open` clears `out` on failure (the
harness leaves `out` as `gcmOpen` itself did). The nonce length is checked on
hand-built slices too.

### Known answers, and the CAVP selection

Tests/GCMKAT.lean holds 178 vectors generated by tools/gen-gcm-kat.sh under
go1.24.7 with the `purego` tag (the script refuses any other toolchain and
any source whose sha256 differs from its pin; xor_generic.go among them;
`--check` regenerates all four tables): the specification's test cases 1, 2,
4, 6 and 16 (5), lengths around the block boundaries (63 and 1 long), nonce
lengths 1 to 255 (14), tag sizes 12 to 16 (10), in place (8), the
constructor's errors (7), authentication failures (22: a flipped bit in each
tag byte, the ciphertext, the additional data and the nonce, a truncated
ciphertext, with the output buffer as `open` leaves it), `gcmInc32` at the
wrap (6), counter mode across it (3), `deriveCounterGeneric` (12), `ghash`
(10), `reverseBits`, `ghashDouble` and `ghashAdd` (7), `subtle.XORBytes`
(8) and `NonceSize`/`Overhead` (2). 6 chunk guards of 32 and the count
guards pin the table. The generator runs every vector of the CAVP selection
through go1.24.7's `seal` and `open` and the public `Seal` and `Open`, and
refuses a table unless all three agree with NIST's output.

tools/kat/gcm-cavp.tsv is the selection from NIST's `gcmtestvectors.zip`
("CAVS 14.0"; the archive and its six members are checked by sha256, never
re-baselined; the archive is not committed): for each key size and each
parameter group (`IVlen` 8, 96, 1024; `PTlen` 0, 104, 128, 256, 408; `AADlen`
0, 128, 160, 384, 720; `Taglen` 96 and 128),
`Count = 0` of the encrypt file and the first `FAIL` of the decrypt file.
Tests/GCMCavp128.lean, GCMCavp192.lean and GCMCavp256.lean hold 300 entries each
(half sealed and opened, half failing; AES-256 was cut from 750, see "Build time"). Tag lengths of 32 and 64
bits are refused by Go's `New`. The values do not depend on the
architecture: `purego` compiles the generic code everywhere.

### Why nothing is kernel-checked

As for AES: a table read at a symbolic index is stuck in the kernel, and a
concrete run through the program reduces the translation and the allocation
of the tables first. Every known answer is a `#guard`. The only kernel checks
the module adds are the generated module's `decide +kernel` that each
function lowers (each under 1 s and 1.7 GB; the whole module 15.7 s and
1.66 GB) and `gcm_readOnlyLinked`.

### Measurements

With `/usr/bin/time -l lake env lean -M 6000`, from the warm build:

| what | time | peak |
|---|---|---|
| Phase1/AesGcmSrc.lean (regenerated) | 15.3 s | 1.67 GB |
| Phase2/XorBytes.lean | 2.1 s | 1.41 GB |
| Phase2/GCMProg.lean | 4.8 s (12 s to build) | 1.56 GB |
| `gcm_readOnlyLinked` alone | 4.3 s | 1.52 GB |
| Tests/GCMKAT.lean (178 vectors) | 24 s | 1.42 GB |
| Tests/GCMCavp128.lean (300 entries) | 31 s | 1.42 GB |
| Tests/GCMCavp192.lean (300 entries) | 33 s | 1.42 GB |
| Tests/GCMCavp256.lean (300 entries; 79 s with 750) | 36 s | 1.42 GB |

These are below the estimates of the design (40, 10, 20, 45, 50, 50 and 120
s); no module is near 4 GB, so tools/build-heavy.sh's lists did not change.
Each trusted change of this piece ended in one full serial rebuild through
the watchdog (`SERIAL_BUILD=1 tools/build-heavy.sh && lake build`, 162 jobs),
inside the figures of "Build time". `--selftest` takes about 6 min 40 s (4 min 20 s before the
cases for the gcm paths were added), `--check` 8 s, `--check-scope` 11 s.

### The planted bugs for GCM

tools/gcm-mutations.sh plants each bug alone in a copy of the repository
with its build directory, never in the repository (and never in its trusted
files), rebuilds what GCMProg.lean imports there (each module under `-M
6000`, given by `weakLeanArgs` in the copy's lakefile only), and elaborates
the catching files with `lake env lean -M 6000`. A bug is caught when every
error of a run is a failing `#guard`; the guards of GCMProg.lean and of the
declared function are deleted in the copy, after their own run, so that
Tests/GCMKAT.lean runs on the changed program. The unchanged copy passes all
of them first (and AesGcmSrc.lean elaborates).

* `inc-carry` (gcm_generic.go, re-normalized in the copy): `gcmInc32`
  increments the last 8 bytes as a `uint64`.
* `reduction-const` (ghash.go): `0xe100000000000000` becomes
  `0xe000000000000000` in `ghashDouble`.
* `reduction-table` (ghash.go): `0xe100` becomes `0xe101` in
  `ghashReductionTable`.
* `tag-short` (gcm_generic.go): `openGeneric` compares `tagSize-1` bytes.
* `len-swap`: `gcmAuthGeneric` writes the two bit lengths in the other order.
* `j0-bits`: `deriveCounterGeneric` writes the nonce length in bytes.
* `open-order`: `openGeneric` writes `out` before it authenticates.
* `xor-len` (Phase2/XorBytes.lean): `n := min(len(dst), len(x))`.
* `u16-conv` (Prelude.lean, trusted, in the copy): `u16_to_u64` keeps the low
  byte.
* `or-as-and` (Semantics.lean, trusted, in the copy): `.or` on bools is `&&`.

For `inc-carry`, `tag-short` and `j0-bits` the script also asserts which
guards fail: in Tests/GCMKAT.lean only the blocks of vectors holding the
`inc32` and `ctr` vectors, the `fail` vectors, and the `nonce` and `j0`
vectors and test case 6 may fail (and at least one must).

Measured (failing `#guard`s per file; each file's peak is its own `lean`
process):

| bug | Phase2/GCMProg.lean | Tests/GCMKAT.lean | other | peak |
|---|---|---|---|---|
| `inc-carry` | 1 | 1 (block 04: the `inc32`, `ctr` vectors) | not run | 1.66 GB (AesGcmSrc rebuild) |
| `reduction-const` | 3 | 6 | not run | 1.67 GB |
| `reduction-table` | 8 | 6 | not run | 1.66 GB |
| `tag-short` | 1 | 2 (blocks 03, 04: the `fail` vectors) | not run | 1.66 GB |
| `len-swap` | 6 | 4 | not run | 1.66 GB |
| `j0-bits` | 2 | 3 (blocks 00, 02, 04: test case 6, `nonce`, `j0`) | not run | 1.67 GB |
| `open-order` | 2 | 3 | not run | 1.66 GB |
| `xor-len` | 5 | 5 | Phase2/XorBytes.lean: 3 | 1.66 GB |
| `u16-conv` | 8 | 6 | Tests/Prelude.lean: 6 | 3.80 GB (AesGcmSrc rebuild; AesSrc 2.86 GB) |
| `or-as-and` | 3 | 1 | Tests/SemanticsExpr.lean: 4 | 2.89 GB (AesSrc rebuild) |

The unchanged copy: every file passes (AesGcmSrc.lean 13 s and 1.66 GB,
Phase2/XorBytes.lean 2 s and 1.40 GB, Phase2/GCMProg.lean 4 s and 1.56 GB,
Tests/GCMKAT.lean 21 s and 1.42 GB, Tests/Prelude.lean 0.41 GB,
Tests/SemanticsExpr.lean 0.43 GB). The whole script took 1344 s (22 min 24
s) from a warm build, and the largest peak of any step was 3.80 GB, the
rebuild of AesGcmSrc.lean after the change to Prelude.lean (AesSrc.lean,
rebuilt on a trusted change, 2.86 to 2.89 GB). The copies are deleted
afterwards and nothing in the repository changes. In Phase2/XorBytes.lean `xor-len` is
caught by the three guards on the `dst too short` panic (`runXor [] [1] [2]`,
the panic read from `runProg`, and `runXor [0, 0] [1, 2, 3] [4, 5, 6, 7]`),
not by the eight vectors (none has `y` shorter than `x`, the case where
`min(len(dst), len(x))` and `min(len(x), len(y))` differ with a long enough
`dst`): with `n` taken from `dst` and `x` the stand-in no longer stops where
Go does, and it reads past a shorter `y` (which stops the counter-mode run
in GCMProg.lean and Tests/GCMKAT.lean). In the build this is the first thing to fail,
because AesGcmSrc.lean imports XorBytes, so the script runs XorBytes.lean's
own guards and then builds the module without them.

### Known open items

Done before the merge, and no longer open: `tools/normalize-go.py --emit` now
writes a concrete `#guard (…).isOk` of the exact claim before every form the
kernel decides (`Go.lowered`, `Go.typeTabled`, `Go.sigTabled`,
`Go.extTabled`, `Go.pkgOfd`, `Go.loweredFn`, `Go.loweredProgFn`), so a
refusal fails at the guard and not as a long kernel evaluation (before the
read-only list was complete, `ghashFn` needed 13 GB and more than two
minutes to fail). Thirteen generated modules changed and were each built by
name; `normalize-go.py --check`, `--selftest` and `--check-scope` pass.
`build`'s `files` argument is required.

* `readOnlyLinked` is an obligation held by convention: a package that sets
  `read_only` needs a `readOnlyLinked` theorem listed in
  tools/check-axioms.sh, and nothing makes the gate fail if a later package
  omits it. For gcm it exists.
* `||` and `&&` between two operands not known to be bools lower to the
  bitwise operator (`fexpr`, `isBoolE`). Go's type checker rejects that
  source, so no pinned file holds it and no pinned result depends on it;
  lowering does not check the types of source that does not compile.
* CI cannot re-derive the CAVP rows (that needs NIST's archive) or the tables
  from Go (`gen-gcm-kat.sh --check` needs a go1.24.7 with a writable GOROOT).
  `gen-gcm-cavp.py --check` without an archive now ties the committed
  selection to the three tables (their sha256 line and every row, in order);
  that the selection is NIST's is a local check (`--check ZIP`).
* Every self-test case that needs the gcm build builds it again; sharing one
  build across the cases would shorten `--selftest` (6 min 40 s) and is left
  until CI needs it.
* gen-bits-kat.sh and gen-sha512-kat.sh have no `--check`: they ignore the
  argument and regenerate their tables. (gen-ed25519-kat.sh, gen-fiat-kat.sh
  and gen-kat.sh gained one when their emitters changed.)
* The watchdog's memory cap sums the resident size of every `lean` and `lake`
  process on the machine, not only its own tree: a build of another project
  running at the same time can stop a run at 16 GB (it stopped
  tools/gcm-mutations.sh once at `open-order`; run alone, every bug was
  caught).
* `SERIAL_BUILD=1 tools/check-axioms.sh` (2838 library and 118 Tests
  theorems) took 797 s, peak 1.5 GB, on a built tree, and 4155 s (69 min),
  peak 9.7 GB, from an empty `.lake/build`. The watchdog's 2700 s default
  suits a built tree; a cold tree, or the first run after a generator change
  that rebuilds most modules, needs `WD_SECS=7200`.
* A `decide +kernel` or `kernel_rfl` over limb variables is backed by a
  `#guard` of concrete instances, not of the quantified claim; the points and
  tables known answers hold a `#guard` of the `withoutInvert` form only,
  because a guard on the real program needs more than 16 GB. The `by decide`
  default argument of `lx` in Tests/Lower.lean is not preceded by a guard.
* `aesGcmLinkReadOnlyReverseBitsFn` is a second lowering of `reverseBits`,
  held equal to `reverseBitsFn` by a `#guard`, not by a theorem; the theorem
  `gcm_readOnlyLinked` covers the linked body.
* The public layer (`Seal`, `Open`, the nonce wrappers), nil slices and the
  overlap checks as declared predicates remain out of scope.

### The gate at the end of the piece

All steps ran one at a time, each through the watchdog, with go1.24.7 first on the path.

| Step | Result |
|---|---|
| `SERIAL_BUILD=1 tools/check-axioms.sh` | PASS, 796 s when everything was built (a cold serial rebuild after the generator change needs more than the 45 minutes the watchdog gives it; it is then run again on the built tree): the eight trusted files at their recorded sha256, 2838 library and 118 Tests theorems, `[declared] 2` (no statement names one, 0 pairs), `ALLOW_NATIVE has 0 entries`; `gcm_readOnlyLinked` rests on `propext` alone |
| `normalize-go.py --check`, `--check-scope tools/phase1-set.tsv` | pass, 8 s each |
| `normalize-go.py --selftest` | pass, 414 s |
| `--check` of gen-gcm-cavp.py, gen-gcm-kat.sh, gen-aes-kat.sh, gen-aes-round.py, gen-aes-tables.py, gen-certs.py, gen-elem-any.py, gen-formula-kat.py, gen-nistec-kat.sh, gen-nistec-lower.sh, gen-nistec-vars.sh, gen-p521-rows.py, gen-points-kat.sh, gen-points-vars.sh, gen-sha512-deps-kat.sh, gen-sha512-kernel.py, gen-slices-kat.sh, gen-tables-kat.sh, shallow-go.py | pass, 2 to 4 s each |
| `tools/oracle-check.sh asts`, `mutation-asts`, `bodies`, `mutation-bodies` | pass (17, 59, 4 and 4 s) |
| every `Tests` module by name (65), then `lake test` | pass |
| tools/gcm-mutations.sh | pass, 22 min 24 s from a cold build and 11 min 6 s when warm (11 min 58 s on the last run), the same failing-guard counts each time; largest peak 3.80 GB |
| tools/aes-mutations.sh, tools/sha512-mutations.sh | pass, 17 min and 19 min (`promoted-depth` of the first was re-run alone after the change described below) |

A generated `#guard` of a lowering now fails beside the `decide` that follows
it, so a refused lowering shows two errors, the first at the guard, which
stands before the `def` it guards. tools/aes-mutations.sh, which expects the
errors of `promoted-depth` inside the three refused `def`s, now counts an
error at a `#guard` line towards the `def` after it.

tools/gen-bits-kat.sh, gen-ed25519-kat.sh, gen-fiat-kat.sh, gen-kat.sh and
gen-sha512-kat.sh have no `--check`: the first four ignore the argument and
regenerate their tables (only the `GOARCH` line of the provenance differed on
this machine, `arm64` for `amd64`, and the four files were restored), and
gen-sha512-kat.sh wants a GOROOT. The points, nistec and formula mutation
scripts were not run, since the guards they exercise pass unchanged.



## AES-GCM proved against SP 800-38D

The translated GCM core of "The GCM core, translated and run" (the 21
functions of GoFips140Lean/Phase2/GCMProg.lean, linked with `aesProg`) is
proved equal to a reference written from NIST SP 800-38D alone, for the three
AES key sizes, every nonce length, tag sizes 12 to 16 bytes, sealing and
opening in place or not: the field, GHASH, counter mode, `J0`, `seal`, `open`
and the harness's `gcmNew`, `gcmSeal` and `gcmOpen` from the start state.
Design: docs/design/specs/2026-11-11-phase2-gcm-design.md, the part on the
proofs against SP 800-38D, with its status section and amendments. No trusted
file under `Go/` changed (`TRUSTED_SHA256` is as it was), no definition was
declared (`DECLARED_COUNT` stays 2, `ALLOW_DECLARED_USE` and `ALLOW_NATIVE`
stay empty), and no existing statement, guard or known answer changed.
The library gained 611 theorems (2838 before, 3449 after); `Tests/` is
unchanged at 118 (the two new test files hold guards and no theorem).

### What is proved

* **The reference** (GoFips140Lean/Spec/GCM.lean, namespace `Go.Spec.GCM`):
  definitions and `#guard`s only. `inc32` (§6.2), `mul` (§6.3, Algorithm 1,
  over `BitVec 128`, bit 0 the leftmost bit of the first byte, `R =
  11100001 ‖ 0^120`), `ghash` (Algorithm 2), `gctr` (Algorithm 3), `j0`,
  `gcmAE` (Algorithm 4), `gcmAD` (Algorithm 5), `Supported` (§5.2.1's length
  and tag limits), and `gcmEncrypt`/`gcmDecrypt`, which instantiate the block
  cipher `CIPH_K` with `Spec.AES.cipher` of the expanded key, so the key
  schedule is computed once per message. The block cipher is a parameter
  (`ciph : List UInt8 → List UInt8`), as SP 800-38D defines GCM over any
  approved block cipher. Its guards are the GCM specification's twelve test
  cases (1 to 6 for AES-128, 10 and 12 for AES-192, 13, 14, 16 and 18 for
  AES-256: `H`, `Y0`, GHASH, `C`, `T` and the intermediate values of cases
  2 to 5), `mul` by the unit `0x80 ‖ 0^120` as the identity, `inc32` at
  `…0bffffffff`, `J0` for nonces of 12, 8, 60 and 1 bytes, and the length
  block with `len(A) ≠ len(C)`. Tests/GCMSpec.lean checks it against the
  154 of the 178 go1.24.7 known answers it can be compared on and the 900 CAVP vectors
  (a check only; Spec/ cannot import Tests/). The reference was written
  without the Go source; the one value it could not be given from the
  standard's text is test case 18's `Y0` (the excerpt was garbled there), so
  that value is checked only through the values computed from it.
* **The reference's own theorems** (Spec/GCMField.lean): `vstep_xor`,
  `dblN_xor`, `dblN_add`, `mul_closed` (Algorithm 1 as the XOR over the set
  bits `x_i` of `X` of `Y` doubled `i` times), `mul_xor_left`, `mul_zero_left`,
  `mul_eq_xorSum`, `mul_nib` (`mul` by a nibble polynomial), `dbl4_shift` (four
  doublings of a block whose bottom four bits are clear are a right shift by
  four), `dbl4_nib` (the sixteen reduction values, `decide` after a `#guard`),
  `mul_shr4`, `horner_inv` and `mul_horner` (`mul X Y` is the 32-step
  four-bit Horner fold), and for the harness `gctr_eq`, `gctr_gctr` (GCTR is
  its own inverse) and `gcmAD_gcmAE` (`open (seal P) = P` in the reference).
  `redVal`, the reduction values, is computed from `R` in the reference and
  tied to Go's `ghashReductionTable` in Gate/GcmField.lean (`redTable_redVal`).
* **Theorem 1, the field** (Gate/GcmField.lean). `ghashDouble_call`:
  `ghashDouble` of a field element behind any pointer returns `dblRef x`, with
  `feBlock (dblRef x) = vstep (feBlock x)` (`dblRef_spec`), where `feBlock
  (lo, hi) := lo.toBitVec ++ hi.toBitVec` is the bridge from Go's two
  `UInt64` words (`x^0` is the top bit of `low`) to the standard's block.
  `ghashAdd_call`: XOR (`feBlock_xor`). `ghashMul_call`: from any state whose
  `GcmOK` invariant holds, with `y` behind any pointer, a frame pointer
  included, and the product table at any heap pointer with `ProdTableOK tab h`
  (sixteen entries `mul (nibPoly j) h`), the call writes `mulRef tab y`, and
  `mulRef_spec` says `feBlock (mulRef tab y) = mul (feBlock y) (feBlock h)`.
  Also `reverseBits_call` (the four-bit reversal of the table index),
  `beUint64_call` and `bePutUint64_call`.
* **Theorem 2, GHASH** (Gate/GcmGhash.lean). `ghash_call`: `ghash(out, H, in_1,
  …, in_n)` writes `ghash (toBlock H) (zpad in_1 ‖ … ‖ zpad in_n)` to the 16
  bytes of `out`, whatever the number of inputs. `tableRef_ok`: the product
  table it builds is `ProdTableOK` for every `H`. `updateBlocks_call` and
  `ghashUpdate_call` are the two loops' call lemmas (`ghashFrom`, the fold
  from an arbitrary accumulator, with `ghashFrom_append` and `ghashFrom_zpad`).
* **Theorem 3, counter mode** (Gate/GcmCtr.lean). `gcmCounterCrypt_call`:
  `gcmCounterCryptGeneric(b, out, src, counter)` writes `gctr (cipher Nr w)
  (toBlock icb) src` to `out[:len(src)]` (spliced into `out`'s cell at its
  offset) and leaves `inc32^⌈len/16⌉(ICB)` in `counter`; in place is the
  instance with `src` at `out`'s cell, path and offset. `gcmInc32_call`:
  `gcmInc32` is `inc32` (`inc32_bytes`: the first twelve bytes kept, the last
  four incremented modulo 2^32). `xorBytesSpec_of_lookup` and
  `xorBytesSpec_gcm` discharge `XorBytesSpec` (below).
* **Theorem 4, `J0` and the tag** (Gate/GcmAuth.lean). `deriveCounter_call`:
  `deriveCounterGeneric` writes `ofBlock (j0 H iv)` to the counter, for the
  12-byte branch and the GHASH branch alike, and for the empty nonce too
  (`j0` of `[]` and Go's `ghash` agree; guarded at length 0). `gcmAuth_call`:
  `gcmAuthGeneric` writes `MSB(GCTR(J0, GHASH(A ‖ pad ‖ C ‖ pad ‖ [len A]_64 ‖
  [len C]_64)))`'s 16 bytes, with `len(A) ≠ len(C)` allowed. `byteEq_call` and
  `constantTimeCompare_call`: `ConstantTimeCompare` returns 1 exactly when the
  two byte strings are equal, any lengths, the state unchanged.
* **Theorem 5, seal** (Gate/GcmSeal.lean). `sealGeneric_eq`, `gcmSeal_eq`: on a
  keyed `GCM` (the block read at `g.cipher`), `out` receives `C ‖ T = gcmAE …`
  at its offset, the other bytes of its cell kept, in place or not.
* **Theorem 6, open** (Gate/GcmSeal.lean). `openGeneric_ok`, `gcmOpen_ok`: when
  `gcmAD … = some P` the call returns nil and `out` holds `P`.
  `openGeneric_fail`, `gcmOpen_fail`: when it is `none` the call returns the
  value of `errOpen`, and every cell that existed before the call reads as
  before (`Grows st.heap hp'`: the heap only grows by the call's fresh
  cells), so an in-place open leaves the ciphertext in place. `out` is any
  value in the failing case: nothing reads it. `gcmAD_eq` shows `gcmAD`'s
  case split is exactly the comparison of `MSB_t(GCTR(J0, S))` with the
  received tag.
* **Theorem 7, from the harness** (Gate/GcmHarness.lean), for a key of 16, 24
  or 32 bytes: `gcmNew_ok` (a nonce size in 1 to 2^63 − 1 and a tag size 12 to
  16 give `.gcm (.hptr 15 [])` and the state `gcmKeyedSt key ns ts`: the key
  in cell 13, `aes.New`'s `Block` in 14, the `GCM` in 15), `gcmNew_badTag`,
  `gcmNew_badNonce` and `gcmNew_badKey` (`KeySizeError(len)`); `gcmSeal_ok`:
  `gcmSeal` returns `gcmEncrypt`'s `C ‖ T`; `gcmOpen_ok'`: with the input `C ‖
  Tg` and `gcmDecrypt … = some P`, the harness returns `.plaintext P`;
  `gcmOpen_fail'`: it returns `.failed "cipher: message authentication
  failed"` with `out` as it was (zeros when separate, the ciphertext when in
  place); `gcm_roundTrip`: `gcmSeal` then `gcmOpen` returns the plaintext,
  with independent layouts.

### The program extension, and the AES theorems on `gcmProg`

`gcmProg` is `aesProg ++ gcmFns ++ gcmDeps`, and the AES theorems of the
previous piece are stated over `invoke aesProg (callWith aesProg n)`.
`invoke` finds the callee by `prog.lookup` (the first entry wins), `callWith`
is structural on the call fuel, and `evalStmt` hands `calls` to two
statements only (`.call`, `.callTo`), so programs that agree on the lookups
of a set of names whose bodies call only names in the set have equal
`callWith` there. Compose/ProgExt.lean proves that as an equality
(`callWith_ext`, `invoke_ext`, and for `P ++ Q` `ProgClosed.lookup_append`
and `invoke_append`), by a mutual structural recursion over the 26 statement
forms (`evalStmt_congr_calls`, `evalStmtList_congr_calls`) that Lean accepted
as written. The closure of the 17 AES bodies is 17 `decide +kernel` checks
over the pinned literal bodies (`aesProg_closed`, Gate/GcmBody.lean, each
after a `#guard`; the largest 47 ms), so every AES theorem is used on
`gcmProg` by one rewrite with no success hypothesis
(`encryptBlockInternal_gcmProg`, with exactly `encryptBlockInternal_cipher`'s
binders). The alternative the design named, restating the AES call lemmas
over a program variable, was not needed.

### How it is proved

* **Frame pointers by theorems, the lowering unchanged** (Compose/FramePtr.lean).
  `ghash`'s `x` and `y` are frame variables (`x := …` is a `define`, `var y
  gcmFieldElement` a `varDecl`), so `&x`, `&y` are `.ptr ⟨k, "x", []⟩` with
  `k` ghash's frame number, and `ghashMul`'s `*y = z`, three calls below, lands
  in `frames[k]` and is back in ghash's environment after the calls. The
  earlier relocation (Compose/Reloc.lean) keeps the canonical caller frame
  empty and cannot carry a pointer into a caller's frame. The route taken:
  lemmas over a `Loc` (`readLoc`/`writeLoc` treat `.frame p` and `.heap c q`
  alike; `ptrLoc` turns a pointer into one), `readLoc_frame_below/cur`,
  `writeLoc_frame_below/cur`, an `invoke` lemma whose callee changes the
  frames below it (`invoke_F`, `invoke_SF`, `call_SF`), and the loads and
  stores through any pointer (`evalExpr_load_fld_ptr`, `store_fld_ptr`,
  `store_deref_ptr`). The call lemmas of the field and GHASH are stated for
  any pointer whose location reads a field element, so `&productTable[j]`
  (`.hptr c [.idx j]`) and `&x`, `&y` are one case; `readLoc_caller` and
  `writeLoc_caller` (Gate/GcmField.lean) say a callee's write through any
  location is the caller's write once `invoke` pops the frame. The
  alternative, a change to Lower.lean so that an address-taken struct local
  is declared on the heap (`varDeclHeap`), would have needed a re-pin of
  `TRUSTED_SHA256`, a regenerated Phase1/AesGcmSrc.lean, new Tests/Lower.lean
  guards and one full serial rebuild (about 1916 s cold, peak 6.4 GB). It was
  measured first, not taken.
* **The variadic call** passes a fresh cell of slice headers: `ghash(&S, H,
  aad, ct, lenBlock)` gets `.sliceLit (.slice .byte) [aad, ct, lenBlock]` and
  `evalRhs` puts the headers in a fresh cell and passes `.hslice c [] 0 3 3`.
  `forRange` fixes the count once and reads header `k` afresh, and no
  iteration writes that cell. `forRange_iterate`, `rangeStep_hslice` and
  `forRange_hslice_idx` (Compose/FramePtr.lean) handle any number of headers
  with an indexed invariant; `rangeStep` is a verbatim copy of the evaluator's
  lambda, because a differently written `do` block is not reachable after
  `simp`. `ghash` has two callers, with two inputs and with three; the general
  lemma serves both (unrolling `iterate` was as cheap and was not taken).
* **Every AES call site is an instance of `encryptBlockInternal_cipher`**, which
  takes the block at any `.hptr cb q`, the source by `readRange` and the
  destination by `readPath`, with no condition between them (every read
  precedes the first store). `(&g.cipher, H[:], H[:])`, `(b, mask[:],
  counter[:])` and the block at `gp ++ [.fld "cipher"]` are instances
  (`encryptBlockInternal_gcm`, `encryptBlockInternal_inPlace`, Gate/GcmBody.lean).
  Every destination is a cell the running function allocated (`varDeclHeap`,
  or `make`'s `lenBlock`), so it differs from the block's cell.
* **The invariant `GcmOK`** (Gate/GcmBody.lean): the tables of the AES package
  (`TablesOK`), `errOpen` at cell 11 and `ghashReductionTable` at cell 12.
  `GcmOK.append`, `GcmOK.write` (a write to a cell from 13 on), `GcmOK.of_take`
  and `grows_gcm` keep it across every call of the core; the start state
  satisfies it (`gcmOK_start`).
* **The heap after a call is "its writes, then fresh cells".** Every call
  theorem concludes `∃ hp0 hp', modP … = some (.arr hp0) ∧ Grows hp0 hp' ∧
  GcmOK hp' st.globals ∧ invoke … = .ok (…, { st with heap := hp' })`: the
  named places written (`modP`), cells appended (`Grows`), every other cell
  below the caller's heap length as before. Heaps are kept as the caller's
  cells followed by fresh cells, and every change at a fresh cell is `modP_at`
  or `modP_last`, so no `simp` runs over a heap with the cipher's output in it.
* **Condition loops.** A three-clause loop with the post statement `x += e`
  lowers to `ifElse (boolLit true) [define j 0, forCond (j < 64) (body ++
  [compound .add j 4])] []`; `ghashMul`'s inner loop and `ghash`'s table loop,
  like `for len(src) >= gcmBlockSize` and `for len(blocks) > 0`, are condition
  loops with `defaultLoopFuel = 2^32` inside a call. `ghashMul`'s outer `for i
  := 0; i < 2; i++` and `XORBytes`' byte loop are counted. Compose/LoopBreak.lean's
  indexed forms (`forCond_pure_idx`, `forCount_exists_idx`) cover both.
* **The two-word bridge and the closed form of Algorithm 1.** `feBlock`
  reaches the standard's bit `i` as `getMsbD i`, `V >> 1` as `>>> 1` and
  `LSB_1(V)` as `getLsbD 0`, so `ghashDouble` is Algorithm 1's `V` step
  (`dblRef_spec`, by `BitVec.eq_of_getLsbD_eq`, core's `getLsbD_append`,
  `getLsbD_ushiftRight`, `getLsbD_shiftLeft`, `getLsbD_or`, `getLsbD_xor` and a
  case split on the index with `omega`). `mul X Y` is proved the XOR over the
  set bits of `X` of `Y` doubled `i` times; doubling is linear for XOR; four
  doublings of a block whose bottom four bits are clear are a right shift by
  four. So `ghashMul`'s four-bit Horner step (`z >>= 4`, then `z.low ^=
  uint64(ghashReductionTable[msw]) << 48`, then the table entry) is four
  doublings plus `mul` by a nibble, the sixteen reduction values sixteen
  closed `decide`s (`redTable_redVal`, `dbl4_nib`). `nibStep_spec`,
  `nibRep_fold` and `mulRef_spec` carry the Go-shaped `nibStep`/`mulRef` to
  `mul`, as AES's `encRoundRef` carried the rounds to FIPS 197.
* **No kernel check runs the program.** A table read at a symbolic index is
  stuck, and a concrete run reduces the translation first (5.6 GB for one AES
  block). The kernel checks are the body pins and lookups (`kernel_rfl`), the
  start state, the closure checks over literal bodies, sixteen-case facts
  (`reverseBits`, the reduction table) and small `Int64` facts (`i64_small`;
  symbolic lengths go through `toInt_ofNat_of_lt`). The proofs are tactic
  proofs by statement lemmas over a symbolic state in Compose/StateForm.lean's
  normal form. No `rfl` or `decide` runs on an `evalStmt`, `evalStmtList`,
  `evalStmts` or `invoke` term; `rfl` closes only lookups, `evalExpr` values and
  list or struct equalities.
* **Counter mode and `inc32`.** `gcmCounterCrypt_call` folds the loop one block at
  a time (`ctr_step`, `gstep`, `gpre`) with the counter and the output window as
  the invariant; `gpre_fst` is `Nat.repeat inc32 j ICB` (core has no `f^[n]`).
  `inc32_bytes` is sixteen `omega` calls over the bytes (5.5 s).

### The hypotheses, and what each is for

* `XorBytesSpec prog` (Gate/GcmCtr.lean), a hypothesis of the theorems that
  reach `subtle.XORBytes` (`gcmCounterCrypt_call`, `gcmAuth_call`, and through
  them seal and open), stated in Go's terms over heap slices: when each of `x`
  and `y` lies in another cell or at a path that parts from `dst`'s
  (`disj`), or starts at `dst`'s first element (exact overlap), or misses its
  first `n = min(len x, len y) ≤ len dst` elements (`XorOk`), the call
  returns `n` and writes `x[i] ^ y[i]` to `dst[i]`, `i < n`. It is discharged
  for `gcmProg` (`xorBytesSpec_gcm`) from `gcmProg.lookup "subtle.XORBytes" =
  some { params := xorParams, body := xorBytesBody }` (`lookup_xorBytes`), the
  literal pinned to the declared `xorBytesFn` by `kernel_rfl`. There is no
  `xorBytesFn_eq`: a theorem whose statement named the declared definition
  would need an `ALLOW_DECLARED_USE` pair, and the lookup is all the
  discharge needs. No statement names `xorBytesFn`. No theorem carries an
  indicator hypothesis: the core never calls `RecordApproved`.
* `XorOk` / `inexactOverlap` / `anyOverlap` and `hq`: the destination overlaps
  the input exactly or not at all. `hq : cp = co → qp = qo` (and likewise for
  the additional data and, in open, the ciphertext) says that two slices in
  one cell have one path: the harness's overlap tests see only slices with
  equal cell and path, while the reads need different paths of one cell to
  be `disj`, and a path that is a proper prefix of another is not excluded by
  them (an empty slice whose path is a prefix of `out`'s is the degenerate
  case). Every harness slice has path `[]`.
* `len < 2^36` for each input hashed or encrypted (the text, the additional
  data and the nonce). A loop inside a callee runs `defaultLoopFuel = 2^32`
  iterations, and `updateBlocks` and the counter loop iterate `⌊len/16⌋`
  times, so a longer input stops with `.outOfFuel`, never a wrong value.
  SP 800-38D's limit on the text, `2^39 − 256` bits (`2^36 − 32` bytes), is
  below it, so the bound is up to 31 bytes looser for the text; its `2^64 − 1`
  bits for `A` and `IV` is not met, so this is stricter than the standard for
  those two.
  `Supported` carries the bound at seal and open.
* `12 ≤ ts ≤ 16`: not a separate hypothesis in seal and open; it follows from
  `Supported`'s tag lengths (`sup_ts`). The harness's `gcmNew_ok` states it.
* `len ≤ cap` for every slice that is re-sliced or put in a header
  (`blocks[16:len(blocks)]`, `data[0:fullBlocks]`, `out[16:len(out)]` check it;
  with `cap < len` the reslice fails): `hcap`, `hcs`, `hcct`, `hca`, `hcn`,
  `lo ≤ capo`, and `l ≤ cp` for every header of `ghash`.
* `YSafe ly ct cb` (`updateBlocks_call`, `ghashUpdate_call`): `y` is a frame
  variable, or a heap cell from 13 on that is neither the table's cell nor the
  data's. If `y` pointed into the table or the data the loop would change what
  it reads, and into cells 0 to 12 it would break `GcmOK`. In `ghash`, `y` is
  a frame variable and `YSafe` is true.
* `ins.length < 2^63` (the range loop's count), `ld`, `lx`, `ly`, `lo < 2^63`
  (`len` of a longer slice is refused), `oo + lo ≤ os.length` and `hout`
  (`out`'s window exists and holds bytes), `16 ≤ lo` in `gcmAuth_call`
  (`XORBytes` writes `min(16,16)` bytes and requires `n ≤ len(dst)`).
* Cell disjointness: `13 ≤ co` and `13 ≤ cc` (the output and the counter are
  not among the thirteen start cells, so `GcmOK` is kept), `gc ≠ co` (the
  `GCM` is not the output buffer), `cc ≠ cs` and `cc ≠ co` in counter mode. Of
  the disjointness conditions the first draft of the statements carried, `cc ≠
  ch`, `cc ≠ cn`, `1 ≤ ln` and `13 ≤ gc` were dropped as unneeded (every read
  of `H` and of the inputs precedes the stores to `out`; the copy reads the
  nonce before writing; the `GCM` is only read), and `hcells`, "`co` is none
  of the input cells", was dropped from `ghash_call`.
* `hks : (w.map packW ++ pad).length = 60` and `hNr : 2 ≤ Nr ∧ Nr ≤ 14`, `hw :
  w.length = 4 * (Nr + 1)`: what `encryptBlockInternal_cipher` needs of the
  block; the harness derives them from the block `aesNew` builds
  (`AesHarness.encWords_length`, all three key sizes).
* `hG : GcmOK st.heap st.globals` in `ghashMul_call` (it needs the reduction
  table at cell 12) and in `ghash_call`, `deriveCounter_call`, `gcmAuth_call`,
  `gcmCounterCrypt_call` and the seal and open theorems. `reverseBits_call`,
  `ghashDouble_call`, `ghashAdd_call` and the two `byteorder` lemmas do not take
  it: an unused hypothesis draws the unused-variable lint.
* `hTg : Tg.length = ts` and the input `C ++ Tg` (open): Go splits the
  ciphertext at `len − tagSize`, so the split must be the tag size. `lo =
  C.length` (`out` has exactly the plaintext's length in the harness).
* `hk : key.length = 16 ∨ 24 ∨ 32` at the harness; any other length below
  2^63 is `gcmNew_badKey`.
* The empty nonce is proved in `J0` (`deriveCounter_call` takes no `1 ≤ ln`),
  though the harness refuses a nonce size of zero before any Go call
  (`gcmNew_badNonce`); the standard requires `1 ≤ len(IV)` and `Supported`
  carries it at seal and open.

### Kernel checks and their cost

Measured on scratch copies with `/usr/bin/time -l lake env lean -M 6000` and
the profiler; import baselines 1.6 to 2.0 s and 1.36 to 1.40 GB for the
modules that import the AES proofs (0.4 GB and 0.56 s for the core-only
reference). Each `decide`, `decide +kernel` and `kernel_rfl` is preceded by a
`#guard` of the same claim. Every kernel check stays under 60 s and 4 GB and
every theorem's elaboration under 90 s and 4 GB; no module was split.

| check | kernel time | note |
|---|---|---|
| `gcmStartState_eq` (the allocation of the 13 package variables, tables included) | 5.09 s | Gate/GcmBody.lean, the largest in the module |
| the 25 body pins (`ghashFn_eq` 0.73 s, `openGenericFn_eq` 0.72 s, `gcmCounterCryptGenericFn_eq` 0.68 s, `sealGenericFn_eq` 0.66 s, `gcmAuthGenericFn_eq` 0.63 s) | 0.10 to 0.73 s each | `kernel_rfl`; `lookup_xorBytes` 0.11 s |
| the 17 AES closure checks (`c_decryptBlockGeneric` 46.8 ms, `c_encryptBlockGeneric` 45.6 ms, `c_expandKeyGeneric` 44.0 ms) and the 26 own ones | under 50 ms each | `decide +kernel`; `gcmProg_closed` assembled from them |
| `evalStmt_congr_calls` | 12.5 ms kernel, 58.8 ms simp | Compose/ProgExt.lean; whole module 2.36 s |
| `mulInner_body` (the 12 lowered statements of `ghashMul`'s inner loop, one chain) | 29 to 30 ms | Gate/GcmField.lean |
| the sixteen reduction values (`redTable_redVal`, `dbl4_nib`) | 14 to 24 ms | `decide` over sixteen cases |
| `tab_entries` (`rfl` unfolding `tableRef x` for a symbolic `x`) | 5.92 s elaboration | Gate/GcmGhash.lean, the slowest declaration there |
| `ghashTable_eq` | 3.20 s | the table loop |
| `inc32_bytes` (sixteen `omega` calls) | 5.53 s | Gate/GcmCtr.lean |
| `ofBlock_toBlock` | 2.66 s | |
| `sealGeneric_eq`, `open_mid` | 1.31 s, 1.14 s | Gate/GcmSeal.lean |
| the six harness kernel checks | 4.0 to 5.9 s each | Gate/GcmHarness.lean; the terms carry the harness's unfolded `gcmSeal`/`gcmOpen` |

Module builds (`lake env lean -M 6000` of the module, import included, each
figure the module's own time and peak):

| module | time | peak |
|---|---|---|
| Spec/GCM | 12 to 14 s | 0.43 GB |
| Spec/GCMField | 1.1 s | 0.45 GB |
| Compose/ProgExt | 2.4 s | 1.42 GB |
| Compose/FramePtr | 2.0 s | 1.43 GB |
| Gate/GcmBody | 21.7 s | 3.14 GB |
| Gate/GcmField | 2.9 s | 1.52 GB |
| Gate/GcmGhash | 15.0 s | 2.27 GB |
| Gate/GcmCtr | 11.7 s | 1.88 GB |
| Gate/GcmAuth | 4.1 s | 1.53 GB |
| Gate/GcmSeal | 45.5 s (34 s after the last change; 31 s of it guards) | 1.61 GB |
| Gate/GcmHarness | 39.9 s | 3.24 GB |
| Tests/GCMSpec | 108 to 110 s | 1.39 GB |
| Tests/GCMXorDeclared | 17 s | |

The first `simp [evalExpr, …]` for `reverseBits`' `Int64` expressions took 6.7
s; the `rw` chain (`evalExpr_bin_plain`, `evalExpr_bin_litr`, `rd_shl_lit`,
`rd_shr_lit`, then `rfl`) takes under 10 ms. Three traps are worth keeping:
a `simp` that closes a list equation with `Spec.AES.cipher Nr w C` in it gave
a kernel deterministic timeout (about 45 s), and a `rw` chain does it at once
(no `simp` closes a goal containing `Spec.AES.cipher`; the reference side goes
by `rw`); `simp`-unfolding `binVal` realizes its match splitter (6.7 s, a
`decide` over `UInt8`), which `binVal_i64 := rfl` avoids; and `gcmProg` must
be opened from `Go.Phase2.GCM`, because with `autoImplicit` on an unqualified
`gcmProg` in a statement becomes an auto-bound variable (the Gate modules set
`autoImplicit false`).

### Tests

* Every statement was first checked on concrete data by `#guard` before it was
  proved, with the real evaluator. The claims of the call lemmas are
  guarded as stated: `ghashMul`'s on `y` in a frame below the running
  function and in a heap cell; `updateBlocks` on 0, 16 and 48 bytes and
  `ghashUpdate` on 0, 15, 16, 17 and 33; `ghash` on all ten known-answer
  vectors and on test case 2's GHASH; `XORBytes` on go1.24.7's eight vectors,
  the two exact-overlap ones included; `gcmInc32` at `…0bffffffff`; counter
  mode on go1.24.7's three vectors (across the wrap) and on 0, 1, 15, 16, 17
  and 33 bytes in three layouts, one of them in place at byte 16 of a cell
  (a nonzero offset); `deriveCounterGeneric` on nonces of 0, 1, 8, 11, 12, 13,
  15, 16, 17, 32, 33 and 60 bytes, both branches; `gcmAuthGeneric` on test
  case 4 (`|A| = 20 ≠ |C| = 60`) at offsets 0 and 5; `ConstantTimeCompare` and
  `ConstantTimeByteEq` (256 × 6 pairs); `sealGeneric`, `openGeneric`, `gcmSeal`
  and `gcmOpen` on test cases 1, 2, 4, 6, 16 (AES-128), 10 and 12 (AES-192),
  13, 14 and 18 (AES-256), 12- and 16-byte tags, separate and in place, right
  and last-byte-flipped tags; the harness for keys of 16, 24 and 32 bytes,
  tag sizes 0, 11, 17 and 100, nonce sizes 0, −1, −12 and key lengths 0, 1, 15,
  17, 33. Each loop's fuel is exact: one call fuel less gives `.outOfFuel` (the
  eleven `depthExact` guards of Gate/GcmBody.lean).
* The open-failure property is guarded on test case 4 opened in place with the
  last tag byte flipped: the cell still holds the ciphertext, and the harness
  returns `.failed "cipher: message authentication failed" ct`.
* Tests/GCMSpec.lean checks the reference against every go1.24.7 known answer
  it can be compared on (154 of the 178: the spec, length, nonce, tag, in-place
  seal and open, 22 failing opens, `inc32`, counter, `J0` and GHASH vectors;
  the 7 `newErr`, 7 `field`, 8 `xor` and 2 `size` vectors are counted and
  skipped) and against the 900 CAVP vectors (300 for each key size; sealed and
  opened, the failing rows `none`), in blocks of at most 32 or 30 vectors.
* Tests/GCMXorDeclared.lean walks the constants each theorem uses, as
  Tests/SHA512Indicator.lean does for the indicator, and asserts which proofs
  reach the declared `XORBytes` body: none of `gcmCounterCrypt_call`,
  `gcmAuth_call`, `gcmSeal_eq`, `gcmOpen_ok`, `gcmOpen_fail` reaches
  `lookup_xorBytes`, `xorBytesSpec_of_lookup`, `xorBytesSpec_gcm` or
  `xorBytesFn` (they take `XorBytesSpec gcmProg` as a hypothesis), and each of
  `gcmSeal_ok`, `gcmOpen_ok'`, `gcmOpen_fail'` and `gcm_roundTrip` reaches
  `xorBytesSpec_gcm`. It fails if a listed theorem is missing from the
  environment. It does not assert that `xorBytesSpec_gcm` itself reaches the
  lookup.
* Negative controls (scratch files, `lake env lean -M 6000`): a wrong known
  answer, `ghashUpdate` without padding, one unit less fuel, one counter
  increment more or fewer, a source one byte after `out` in the same array,
  the tag with the length fields swapped, the open claim with the wrong
  case's tag all evaluate to false or stop with `.outOfFuel`.

### The planted bugs for the proofs

tools/gcm-spec-mutations.sh, a script of its own, plants four bugs in the
reference. It is separate from tools/gcm-mutations.sh because that script's
sequence for each bug normalizes a Go source file and rebuilds
AesGcmSrc, the lowering, GCMProg and XorBytes (11 to 22 minutes a run), and
these bugs touch only Spec/GCM.lean. Each bug is planted alone in a fresh copy
of the repository with its build directory; Spec/GCM.lean is elaborated, its
`#guard`s deleted in the copy, the module built, and Tests/GCMSpec.lean run on
the changed reference. A file catches the bug when its run ends in errors, every
error is a failing `#guard`, and there is no sign of the memory cap. A summary
appended to the copy's Tests/GCMSpec.lean asserts which vectors fail:

| bug | planted | Spec/GCM.lean | Tests/GCMSpec.lean | vectors |
|---|---|---|---|---|
| `spec-r` | `R` is `0xe0 ‖ 0^120` | 14 failing guards | 21 | KAT 115 of 178 fail, CAVP 148 of 300 per file; every vector with a nonempty input and a nonzero `H` fails |
| `spec-len-swap` | `authBlock`'s two lengths exchanged | 2 | 19 | KAT 79, CAVP 138 per file; no vector with `|A| = |C|` fails and none with `|A| ≠ |C|` passes |
| `spec-inc-carry` | `inc32` modulus 2^64, the carry reaches bit 32 | 3 | 1 | KAT 3, all of kind `inc32` or `ctr`; no CAVP vector reaches the wrap |
| `spec-j0` | `J0` for 96 bits ends in `0^32` | 3 | 11 | KAT 87, CAVP 50 per file; none with a nonce of another length fails |

Two exemptions are asserted, not hidden. A GHASH of an all-zero input, or with
`H = 0`, is zero for any `R`, so `spec-r` cannot fail the `ghash` rows with an
empty input (`ghash-none`, `ghash-empty`) or `H = 0` (`ghash-h0`); the script
requires the seven `ghash` vectors with a nonzero input and a nonzero `H` to
fail. Likewise the vectors that seal and open and still pass under `spec-r` (4 of
KAT, 2 of each CAVP file) all have an empty message, empty additional data and
a 12-byte nonce. The script exits 2 unless `WD_SECS` is set (5400): `WD_SECS=5400
/tmp/wd.sh LOG zsh -c tools/gcm-spec-mutations.sh`. Peaks: Spec/GCM.lean 0.43
GB, 12 to 14 s; Tests/GCMSpec.lean 1.40 GB, 110 to 239 s. The four bugs
are the four places a reader is most likely to get SP 800-38D wrong: the bit
order and `R`, the length block (`len(A)` first, in bits), `inc32`'s wrap and
`J0`. That `open` leaves `out` untouched and authenticates before it decrypts
is the statement of `gcmOpen_fail` and its in-place guard, not a planted
bug.

### What this does not cover

* The public `GCM.Seal` and `GCM.Open`, the four nonce-enforcing wrappers
  (`SealWithRandomNonce` and the DRBG), `GHASH` as a service, CMAC, the counter
  KDF, the CAST self-test and the service indicator stay refused or out of
  scope, as in "The GCM core, translated and run". The theorems are about the
  generic functions that the `purego` build compiles, not the assembly path.
* The length limits. A longer input stops with `.outOfFuel`: `len < 2^36` bytes
  for the text, the additional data and the nonce (stricter than SP 800-38D for
  the last two, whose limit is `2^64 − 1` bits). The standard's own limit on
  the text, `2^39 − 256` bits, is `2^36 − 32` bytes, so `Supported`'s bound of
  `2^36` admits lengths up to 31 bytes past it. In that range the 32-bit
  counter wraps in Go and in the reference alike, so the theorems still hold,
  but the result is outside what the standard defines (its comment in
  Spec/GCM.lean says the same, in the comment on `Supported`).
* Go's public `Open` clears `out` on an authentication failure. The harness
  does not model the public layer, and its `gcmOpen_fail'` leaves `out` as it
  was, as the generic `open` does.
* Constant-time behaviour (the generic GHASH is variable-time by its own
  comment) and nonce uniqueness, which SP 800-38D requires of the caller and no
  function of the core can check.

### Known open items

* No theorem covers the harness's early return for a ciphertext shorter than
  the tag (`.failed … []`, no Go call): the harness refuses before any call,
  and Go's own length check lives in the public `Open`.
* A negative `Int64` tag size is in no `gcmNew` theorem: `gcmNew_badTag` takes
  `ts < 2^63` as a natural number, and `gcmNew_ok` a natural `ts` in 12 to 16.
  Only the nonce size is taken as any `Int64` (`gcmNew_badNonce`).
* Tests/GCMXorDeclared.lean asserts which proofs reach the declared body of
  `XORBytes` but does not assert that `xorBytesSpec_gcm` reaches
  `lookup_xorBytes`, so a proof of `xorBytesSpec_gcm` that stopped using the
  lookup would not be noticed by it.
* The harness's failed open leaves `out` unchanged, where Go's public `Open`
  clears it (above).
* The Spec modules (Spec/GCM.lean, Spec/GCMField.lean) do not set
  `autoImplicit false`, nor do Compose/ProgExt.lean, Compose/FramePtr.lean and
  Gate/GcmBody.lean, which were written before the module that showed the
  danger (an unqualified `gcmProg` in a statement became an auto-bound
  variable, in Gate/GcmField.lean's first draft); Gate/GcmField.lean and every
  Gate module after it set it. Nothing enforces it in the others.
* The reference was checked against only excerpts of SP 800-38D: the
  standard's full text was not available. It agrees with all 900
  CAVP vectors, the go1.24.7 vectors it can be compared on, and the twelve
  test cases of the GCM specification, and the four
  planted bugs are caught. The one transcribed value that could not be
  obtained is test case 18's `Y0` (checked only through the values computed
  from it).
* `ghash_call`, `updateBlocks_call` and the other loop lemmas assume the
  iteration body keeps the frames below the loop (`rangeStep_hslice`); a body
  that writes a caller's frame would need a variant. `ghash`'s does not.
* `tools/check-axioms.sh` run times, from main: `SERIAL_BUILD=1
  tools/check-axioms.sh` took 797 s on a built tree and 4155 s (69 min) from an
  empty `.lake/build`; the default watchdog (2700 s) suits a built tree, and a
  cold tree, or a run after a change that rebuilds most modules, needs
  `WD_SECS=7200`.
* The watchdog's memory cap sums every `lean` and `lake` process on the
  machine, as noted for the GCM core: a build of another project can stop a
  run; run it alone again.

### The gate at the end of the piece

All steps ran one at a time, each through the watchdog, with go1.24.7 first on
the path and no other `lean` or `lake` process running.

| Step | Result |
|---|---|
| `SERIAL_BUILD=1 tools/check-axioms.sh` | PASS, 772 s (default watchdog): the eight trusted files at their recorded sha256, 3449 library theorems (611 more than before) and 118 Tests theorems, 156 of 156 modules, `[declared] 2` (no statement names one, 0 pairs), `ALLOW_NATIVE has 0 entries` |
| `normalize-go.py --check`, `--check-scope tools/phase1-set.tsv` | pass, 7 and 8 s |
| `normalize-go.py --selftest` | pass, 390 s |
| `--check` of gen-gcm-cavp.py, gen-gcm-kat.sh, gen-aes-kat.sh, gen-aes-round.py, gen-aes-tables.py, gen-certs.py, gen-elem-any.py, gen-formula-kat.py, gen-nistec-kat.sh, gen-nistec-lower.sh, gen-nistec-vars.sh, gen-p521-rows.py, gen-points-kat.sh, gen-points-vars.sh, gen-sha512-deps-kat.sh, gen-sha512-kernel.py, gen-slices-kat.sh, gen-tables-kat.sh, shallow-go.py | pass, 0 to 3 s each |
| `tools/oracle-check.sh asts`, `mutation-asts`, `bodies`, `mutation-bodies` | pass (13, 53, 2 and 3 s) |
| every `Tests` module by name (67), then `lake test` | pass (already built by the axiom check, so 17 s in all and not a timing) |
| tools/gcm-spec-mutations.sh | pass, 883 s, 4 of 4 caught |
| tools/gcm-mutations.sh | pass, 661 s, 10 of 10 caught |
| tools/aes-mutations.sh | pass, 951 s, 10 of 10 caught |
| tools/sha512-mutations.sh | pass, 1040 s, 11 of 11 caught |
| tools/points-mutations.sh, nistec-mutations.sh, formula-mutations.sh | pass, 518, 147 and 233 s |

As a timing for the Tests modules, each file was also elaborated alone with
`lake env lean -M 6000`: 62 files pass, 1027 s in all (Tests/GCMSpec.lean
112 s and 1.29 GB, Tests/GCMXorDeclared.lean 4 s, Tests/GCMKAT.lean 21 s, each
CAVP file about 30 s). Tests/FiatKAT, NistecKAT, NistecVars, PointVars and
PointsKAT exceed a 6 GB cap (6 to 16.5 GB); they pass under `lake build` and
`lake test`, and nothing here changes them.

## CI time limits

The limits in .github/workflows/lean_action_ci.yml were raised after the
AES-GCM proofs, from a cold run of `SERIAL_BUILD=1 tools/check-axioms.sh` in a
fresh clone with an empty `.lake/build` (only `.lake/packages` copied), on the
development Mac with nothing else building: 3667 s in all (61 min), peak
9.8 GB, PASS with 3449 library and 118 Tests theorems. One module was built at
a time, so the gaps between consecutive `.olean` times give each module's
build time; summed by directory they are 1890 s for the library, 1054 s for
the test modules and 16 s for DSLean, and the theorem check on the built tree
took the remaining 700 s (772 and 797 s in earlier runs). The slowest modules
were Gate/P384Any (176 s), Phase1/NistecFiatSrc (163 s), Tests/NistecKAT
(149 s), Tests/SHA512KAT (113 s) and Tests/GCMSpec (112 s).

Each step's limit is the smallest multiple of 5 minutes at least 1.5 times
twice the local serial time (the factor 2 for the runner is assumed, not
measured; the serial time bounds the parallel build):

| Step | Local | Limit (was) |
|---|---|---|
| Build the library | 1890 s | 95 min (50) |
| Build and run the tests | 1054 s | 55 min (25) |
| Axiom gate | 800 s | 40 min (none) |
| The other steps (self-test 390 s, oracle checks, inventory) | about 550 s | 30 min, in the job's limit |
| The job | | 220 min (100) |

GitHub's hosted runners stop a job at 360 minutes. A run that restores the
`.lake` cache rebuilds only what changed and takes far less.
