# go-fips140-lean

A Lean 4 embedding of Go's FIPS 140 module, `crypto/internal/fips140`, with
machine-checked functional-correctness theorems about parts of it.

Pinned go1.24.7 source is normalized by checked-in code, parsed into a
Go-shaped syntax tree that matches `go/parser`'s, lowered, and run by an
evaluator written in Lean. Of the 323 functions of the coverage roadmap's
Phase 1, 216 run in the evaluator: `subtle`, the `nistec/fiat` field
arithmetic, `edwards25519` and its field, 31 point functions of `nistec`,
`sha512`'s seven, which with five more functions of its file and two
callees outside the module make the SHA-384/512 hashing path run,
`aes`'s nine, which with six more functions of its package and two callees
outside it make the AES block cipher path run, and `aes/gcm`'s seven,
which with fourteen more functions of its package and five callees outside
it make the GCM core run. Each is
checked against known answers computed by the real standard library.

The AES-GCM core runs: `New`, `newGCM`, `NonceSize`, `Overhead`, `seal`,
`open` and the generic code under them (`sealGeneric`, `openGeneric`,
`deriveCounterGeneric`, `gcmCounterCryptGeneric`, `gcmInc32`,
`gcmAuthGeneric`, `ghash`, `ghashMul`, `ghashAdd`, `ghashDouble`,
`ghashUpdate`, `updateBlocks`, `reverseBits`, `checkGenericIsExpected`,
`initGCM`) are translated from the pinned source and linked with the AES
block cipher into one program, for the three key sizes, every nonce length
(the 96-bit path and the GHASH-derived counter), tag sizes 12 to 16, sealing
and opening in place, and the authentication failure (an error before a
byte of the output is written). It agrees with go1.24.7 on 178 generated
known answers and with 900 vectors of NIST's CAVP for GCM (all three key
sizes; sealed, opened and failing), all by evaluation (`#guard`) with the
`purego` tag. And it is proved equal to a reference written from NIST SP
800-38D (below, and NOTES.md, "AES-GCM proved against SP 800-38D"). No GCM
known answer is re-checked in the kernel (a table read at a symbolic index
is stuck there, and a concrete run reduces the translation and the
allocation of the tables first); the proofs are checked by the kernel as
proof terms, rewriting over a symbolic state, with the pinned bodies and the
sixteen-case field facts discharged by kernel evaluation; see NOTES.md, "The
GCM core, translated and run". `GCM.Seal`,
`GCM.Open`, `GHASH` and the nonce wrappers are refused (they call
`alias.InexactOverlap`, `fips140.RecordNonApproved` and the DRBG, return a
nil slice, or use `clear`); the harness makes the checks they make.
`subtle.XORBytes` is a declared stand-in: Go's function without the overlap
panic and with its `xorBytes` written as the byte loop its doc comment
states, checked against go1.24.7 and against the declared model.

The AES block cipher path runs and is proved: `New` for 128-, 192- and
256-bit keys (the key expansion), `encryptBlock` and `decryptBlock` on one
block, `EncryptBlockInternal`, `Block.BlockSize`, and the error for any
other key length (a nil pointer and `KeySizeError`). It agrees with
go1.24.7 on 1089 known answers (FIPS 197 C.1 to C.3, varying plaintexts and
keys, pattern keys, the expanded keys, ten bad key lengths), checked by
evaluation (`#guard`), with the `purego` tag. And it is proved equal to a
reference written from FIPS 197 (below, and NOTES.md, "AES proved against
FIPS 197"). No known answer is re-checked in the kernel (a whole block
through the program is over the project's 4 GB budget); the proofs are
checked by the kernel as proof terms, rewriting over a symbolic state, with
the table identities and the pinned bodies discharged by kernel
evaluation. `Block.Encrypt` and `Block.Decrypt` are refused (they call
`alias.InexactOverlap` and `fips140.RecordNonApproved`); see NOTES.md, "The
AES block cipher path, translated and run".

SHA-384, SHA-512, SHA-512/224 and SHA-512/256 run and are proved. They
agree with go1.24.7 on 1476 known answers (every length 0 to 300, messages
written in pieces, `Sum` twice, and 48 with `Reset`), checked by evaluation (`#guard`); the
vectors were generated on arm64 with the `purego` tag, which compiles the
generic block function on every architecture, so their values do not
depend on it. And they are proved equal to a reference written from FIPS
180-4 (below, and NOTES.md, "SHA-384/512 proved against FIPS 180-4"). No
known-answer hash is re-checked in the kernel (a whole hash is over the
project's 4 GB budget). Every proof is checked by the kernel as a proof
term; the message schedule and the eighty rounds, over free words, are
discharged by kernel evaluation (`kernel_rfl`), the rest by ordinary
proofs.

Proved for all inputs:

- the six `subtle` functions `ConstantTimeByteEq`, `Eq`, `Select`,
  `LessOrEq`, `Compare` and `Copy`, against an independent hand-written
  model (`XORBytes` is **declared, not modelled**: a stand-in for its
  contract, `Go.Phase2.XorBytes.xorBytesFn`, with no overlap panic; no
  theorem statement names it);
- the fiat field methods (`Mul`, `Square`, `Add`, `Sub`, `Select`) of P-224,
  P-256, P-384 and P-521, equal to generic Montgomery and modular
  arithmetic;
- the `nistec` point functions `Add`, `Double` and `Select` of P-224, P-256,
  P-384 and P-521, and P-256's `Negate`, `Projective` and `AddAffine`:
  decoded out of the Montgomery domain, each result is what the complete
  formulas of Renes, Costello and Batina (eprint 2015/1060) give, for points
  laid out as the known-answer harness lays them out;
- for coordinates below p and inputs on the curve, laid out as the
  known-answer harness lays them out, `Add` and `Double` of the four curves
  and P-256's `AddAffine` return a point on the curve that is the
  chord-and-tangent (affine) sum of the inputs. This rests on a generic
  theorem that the complete formulas agree with affine addition over any
  prime p > 3 for which the curve's cubic has no root, and on certificates,
  checked in the kernel, that the four NIST primes are prime and their
  cubics root-free. Associativity of the addition (that the points form a
  group) is not proved;
- those point functions called from any state, with other frames below the
  call, the points anywhere in the heap (table entries included) and other
  package variables bound: stubs proved sound for every state give the
  limb-level results the theorems above are about, and exactly the cells
  the body makes, whenever all of these hold: every point argument is
  reached by a heap pointer (not a pointer into a frame) to a point of the
  expected kind; the points, their coordinate cells and the b cell overlap
  only as one of the aliasing patterns above (`p.Add(p, t)` and the like);
  `_pNNNB` is bound to a cell holding b; the call has at least the
  canonical run's fuel (3); a condition argument (`Select`, `Negate`,
  `AddAffine`) is 0 or 1; and the operands are below p (the full list is in
  NOTES.md, "nistec point calls from any state").
  Other calls run the function's body, and nothing is claimed about them.
  Scalar multiplication has no theorem;
- SHA-384, SHA-512, SHA-512/224 and SHA-512/256: from the known-answer
  harness's starting state, the constructor and then any sequence of writes
  (each of at most 2^39 bytes), sums and resets return, at each `Sum`, the
  FIPS 180-4 hash (GoFips140Lean/Spec/SHA512.lean, written from the
  standard and checked against its examples) of the message written since
  the constructor or the last `Reset`, as long as that message is shorter
  than 2^61 bytes (`sha_steps` and the four variants' corollaries in
  GoFips140Lean/Gate/Sha512Steps.lean; `sha_sum_twice`,
  `sha_write_after_sum` and `sha_reset` state the three shapes; `sha_hash`
  and its corollaries `sha384_hash`, `sha512_hash`, `sha512_224_hash` and
  `sha512_256_hash` in GoFips140Lean/Gate/Sha512Hash.lean are the special
  case of writes then one `Sum`). `Reset` (the variant's initial hash value,
  the buffer left as it was), `Size` and `BlockSize` are proved from any
  state (`reset_eq`, `size_eq`, `blockSize_eq`, GoFips140Lean/Gate/Sha512Reset.lean).
  The 2^61 bound is Go's: it counts bytes in a `uint64` and shifts the count
  left by 3. The 2^39 bound is the model's loop fuel (2^32 blocks per
  `Write`). On the way, `blockGeneric` on one block and on many from any
  state, and `Write` on the streaming model, are proved; Go's rotation is
  FIPS 180-4's at every count the block uses, and `byteorder.BEPutUint64`
  writes the big-endian bytes at any offset and length. `Sum` calls the
  declared `fips140.RecordApproved`, so these theorems rest on it being a
  no-op (the general forms take that as a hypothesis, `IndicatorNoop`).
  State marshalling has no theorem;
- AES-128, AES-192 and AES-256: from the known-answer harness's starting
  state, `New(key)` for a key of 16, 24 or 32 bytes leaves a block whose
  encryption schedule is FIPS 197's `KeyExpansion` and whose decryption
  schedule is that of the Equivalent Inverse Cipher (`aesNew_ok`); then
  `encryptBlock` and `EncryptBlockInternal` on a 16-byte block return FIPS
  197's `Cipher` and `decryptBlock` its `InvCipher`, so decryption undoes
  encryption (`aesEncrypt_ok`, `aesEncryptInternal_ok`, `aesDecrypt_ok`,
  `aesNew_encrypt`, `aesNew_encryptInternal`, `aesNew_decrypt`,
  `aes_roundTrip`, `aesNew_roundTrip`); any other key length
  below 2^63 returns `KeySizeError(len)` (`aesNew_bad`); `BlockSize` is 16
  (`aesBlockSize_ok`), all in GoFips140Lean/Gate/AesHarness.lean, against
  GoFips140Lean/Spec/AES.lean, written from the standard and checked against
  its appendices. On the way, the key expansion and both ciphers are proved
  from any state, with the block and the slices anywhere in the heap, the
  destination allowed to alias the source, and a slice shorter than 16
  bytes stopping the call (Go's index panic) before anything is written.
  The block cipher theorems need at least two rounds (every key size has
  ten or more; Go's last round reads words a middle round sets). CBC and CTR,
  and the public `Block.Encrypt` and `Block.Decrypt`, have no theorem;
- AES-GCM (the `purego` core, the generic functions): from the known-answer
  harness's starting state, `gcmNew` for a key of 16, 24 or 32 bytes, a
  positive nonce size and a tag size of 12 to 16 builds a `GCM` (any other
  key length, a tag size from 0 to 2^63 − 1 outside 12 to 16, or a
  non-positive nonce size gives the error Go gives; a negative tag size has
  no theorem), and then `gcmSeal` returns, for a non-empty nonce and a
  plaintext and additional data (possibly empty) of fewer than 2^36 bytes
  each, SP 800-38D's `GCM-AE`, the ciphertext
  followed by the tag, in place or not; `gcmOpen` returns `GCM-AD`'s
  plaintext when the tag agrees, and otherwise the authentication error with
  the output untouched; and opening what was sealed gives the plaintext back
  (`gcmNew_ok`, `gcmSeal_ok`, `gcmOpen_ok'`, `gcmOpen_fail'`,
  `gcm_roundTrip`, GoFips140Lean/Gate/GcmHarness.lean), against
  GoFips140Lean/Spec/GCM.lean, written from the standard and checked against
  the GCM specification's test cases, NIST's CAVP vectors and every
  go1.24.7 known answer. Under them, from any state, with the slices anywhere
  in the heap: the field (`ghashDouble`, `ghashAdd`, `ghashMul` are `mul` by
  `x`, XOR and `mul` by `H`), GHASH (`ghash` over any number of inputs, each
  zero-padded), counter mode (`gcmCounterCryptGeneric`, in place or not, with
  the 32-bit increment), `J0` for every nonce length, `sealGeneric` and
  `openGeneric`, and `ConstantTimeCompare`. They rest on `subtle.XORBytes`,
  the declared stand-in, in Go's terms (`XorBytesSpec`: the destination
  overlaps an input exactly or not at all), discharged for the linked
  program; no theorem statement names the declared body. The 2^36 bound is
  the model's loop fuel; it is stricter than the standard's for the additional
  data and the nonce, and up to 31 bytes looser for the plaintext. The public `Seal` and `Open`, the nonce wrappers and
  `GHASH` have no theorem, and neither has the harness's early return for a
  ciphertext shorter than the tag.

The theorems are about functional correctness only; constant-time behaviour
is out of scope. The other functions of the Phase 1 set are refused or
translated as syntax only.

The Go version of record is **go1.24.7**. The pinned source this project models
is in `reference/go1.24.7/`, and the derivation reads only that. Two things
need a live go1.24.7 toolchain: regenerating the KAT vectors (`tools/gen-kat.sh`,
which refuses any other stdlib by sha) and the bodies oracle
(`tools/oracle-check.sh bodies GOROOT`, see "The Go oracles"). The AST oracle
needs only a Go on `PATH`.

Lean 4.35.0 (`lean-toolchain`), core only, no Mathlib.

## Where to read

- `NOTES.md` is the place to start: what is covered, what is not, what is
  derived versus hand-written versus declared, and the trusted surface.
  Read "Status" and "What this does not cover" before relying on anything.
- `reference/go1.24.7/` holds the pinned Go source and its sha256s.
- `tools/check-axioms.sh` is the axiom gate (see below).
- `docs/design/` holds the design documents.

## Build, test, check

    lake build                                # the library, DSLean, and what they depend on
    lake test                                 # elaborates Tests/ (its #guards are the tests)
    python3 tools/normalize-go.py --check     # the generated Go source text is current
    python3 tools/normalize-go.py --selftest  # the normalizer's scanner
    python3 tools/normalize-go.py --check-scope tools/phase1-set.tsv
                                              # the manifest is the Phase 1 set
    tools/check-axioms.sh                     # the axiom gate

`lake build` does not run the tests; `lake test` does. CI runs all of these
(`.github/workflows/lean_action_ci.yml`).

The axiom gate prints the axiom footprint of every named theorem and fails if any
depends on something outside `propext`, `Classical.choice` and `Quot.sound`, or
on `sorry`. The one exception is a native-code axiom (`bv_decide`,
`native_decide`) on a theorem listed by name in `ALLOW_NATIVE`; such a theorem
rests on Lean's compiler as well as its kernel. `ALLOW_NATIVE` is empty today.
The gate also fails if a named theorem exists that is not on its list, so the
list cannot silently go stale, and it checks the sha256 of the eight trusted
files under `Go/` (`Prelude`, `Semantics`, `Program`, `Bits`, `Value`,
`Analysis`, `Lower`, `Syntax`; the GCM run changed six of them, `Prelude`,
`Semantics`, `Value`, `Syntax`, `Analysis` and `Lower`, each re-pinned with a
history line, and left `Program` and `Bits` as they were). Finally it counts the definitions
marked `GOFIPS: declared` (hand-written from documented behaviour, not derived
from Go; today `Go.Phase2.XorBytes.xorBytesFn` (`subtle.XORBytes`) and `fips140.RecordApproved`, a no-op on the
modelled state) against `DECLARED_COUNT`, and fails if any theorem's
statement names one, except a theorem and constant listed as a pair in
`ALLOW_DECLARED_USE` (today empty: the SHA-384/512 theorems carry
`RecordApproved` as the hypothesis `IndicatorNoop` or discharge it through
`recordApproved_eq`); a listed pair that no statement contains any more fails
too. `xorBytesFn` is Go's `XORBytes` without the overlap panic: the program
that links it is checked, by `#guard`, against go1.24.7's vectors and against
`XORBytes.result`, the earlier declared model, which stays as the reference
and no longer carries the marker, and the GCM harness
refuses a call whose output overlaps an input inexactly before it can reach
it.

`tools/gen-kat.sh` regenerates the known-answer vectors. It needs a go1.24.7
toolchain with a writable GOROOT and refuses any other stdlib.

## The Go oracles

Go's toolchain never produces a derived definition. It is used only as a test
oracle, by `tools/oracle-check.sh`, which compares what the project computes
with what `go/parser` sees. Exit 0 is agreement, 1 is a disagreement (or a
refusal), 2 is that the check could not run.

    tools/oracle-check.sh asts                # each parsed <name>Surface, printed by
                                              # `lake exe print-asts`, equals the AST
                                              # go/parser gives the normalized fragment,
                                              # and that fragment's AST equals the AST of
                                              # the ORIGINAL body (the normalization pass
                                              # is checked, not trusted)
    tools/oracle-check.sh mutation-asts       # proves that comparison can fail, in the
                                              # derived functions, in the fixtures and in
                                              # the originals comparison;
                                              # PRINT_ASTS_MUTATE_FN=<name> plants the
                                              # change in that function
    tools/oracle-check.sh bodies GOROOT       # the normalizer's function-body byte ranges
                                              # equal go/parser's, over the purego tree
    tools/oracle-check.sh mutation-bodies GOROOT

`asts` and `mutation-asts` read only the normalized fragments
(`tools/normalize-go.py --fragments`), so they take no GOROOT and run with any Go
on `PATH` (the version used is printed on stderr). `asts` also checks
`tools/oracle-fixtures/asts-fixtures.json`, fragments covering grammar forms
the derived functions do not use, parsed by both sides. For every manifest
function without fragment rewrites it renders the original body (byte-exact
from the pinned file, carried by `--fragments`) and the normalized fragment
with go/parser, each in the function's real signature, and requires the two to
be equal; this checks comment stripping, `;` insertion, dedent and slash-minus
spacing against Go's own reading. A function with any other rewrite would be
skipped and named; none is today. A function whose only rewrite is
`const-len` (the fiat encoders `Bytes` and `bytes`, whose array length is a
package constant written as its number) is compared too, with the pinned
file's integer constants resolved, so every original is compared (0
skipped). `bodies` and
`mutation-bodies` read the real standard library and need a go1.24.7 GOROOT.

The manifest (`tools/manifest.toml`) holds exactly the Phase 1 function set
the inventory computes (`tools/fips-inventory/run.sh`), plus the Phase 0
derivation `ConstantTimeCopy`, the callees the translated functions need,
the five functions of the SHA-384/512 hashing path outside the set
(`Reset`, `Write`, `Sum`, `checkSum`, `blockGeneric`, accepted by name),
and the six of the AES block cipher path outside it (`New`, `newOutlined`,
`newBlockExpanded`, `encryptBlockGeneric`, `decryptBlockGeneric`,
`expandKeyGeneric`, accepted by name, with `Block.Encrypt` and
`Block.Decrypt` accepted as refused), and the fourteen of the GCM core
(`New`, `newGCM`, `open`, `sealGeneric`, `openGeneric`,
`deriveCounterGeneric`, `gcmCounterCryptGeneric`, `gcmInc32`,
`gcmAuthGeneric`, `ghash`, `ghashDouble`, `ghashMul`, `updateBlocks`,
`ghashUpdate`, accepted by name, with `GCM.Seal`, `GCM.sealAfterIndicator`
and `GHASH` accepted as refused);
`python3 tools/normalize-go.py --check-scope
tools/phase1-set.tsv` checks that, and CI re-runs the inventory on go1.24.7
and compares its set with the committed `tools/phase1-set.tsv`. Every
manifest function parses; 15 of the Phase 1 functions that translate are
translations of the syntax only (see `NOTES.md`).

### The s-expression format

Both sides of `asts` print the Go-shaped surface tree the grammar parses into
(`GoFips140Lean/Go/Surface.lean`), one line per function:
`<GoName> TAB (stmt ...)`. Names, operators and strings are JSON-quoted;
operators are Go's own spellings; a conversion is a call, as go/parser reads
it. For example `return int((uint32(x^y) - 1) >> 31)` prints as

    ((ret ((call (ident "int") ((binop ">>" (binop "-" (call (ident "uint32")
      ((binop "^" (ident "x") (ident "y")))) (lit 1)) (lit 31)))))))

(on one line). Statements are `(vardecl "x" type)`, `(define ("x" ...) (e ...))`,
`(assign (e ...) (e ...))`, `(compound "op=" e e)`, `(incdec e "++")`,
`(expr e)`, `(ifreturn c (e ...))`, `(ifpanic c "msg")`,
`(forcount "i" bound (stmt ...))` and `(ret (e ...))`;
the full grammar is in the header of `GoFips140Lean/Go/Sexp.lean`. `Go.lower`
(`GoFips140Lean/Go/Lower.lean`) then translates the surface tree onto the
evaluated forms each derived `<name>Ast` holds.

## Licence

`DSLean/` is vendored from TWISTED-lean under CC BY 4.0; see
`DSLean/LICENSE.md`.
