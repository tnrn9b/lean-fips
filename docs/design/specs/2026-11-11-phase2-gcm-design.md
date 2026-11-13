# Phase 2: AES-GCM, run and proved

Date: 2026-11-11
Status: design. The run plan (docs/design/plans/2026-11-11-phase2-gcm-run.md)
is written with this document; the proofs plan is written after the run plan
is merged.

## Why

The agreed order is SHA-512 → AES → GCM → SHA-3 → ML-KEM, towards
AES-256-GCM. SHA-384/512 and the AES block cipher are done (run against
go1.24.7, then proved against FIPS 180-4 and FIPS 197). GCM comes next and
reaches the cipher through `aes.EncryptBlockInternal`, which
`encryptBlockInternal_cipher` already proves equal to FIPS 197's `Cipher`.

As the two pieces before it, GCM is taken in two steps: first the real Go
code of crypto/internal/fips140/aes/gcm at go1.24.7 (the purego path,
`gcm_noasm.go` and `gcm_generic.go`) runs in the evaluator and agrees with
go1.24.7's known answers and with NIST's CAVP vectors; then it is proved
equal to a reference written from NIST SP 800-38D. This document covers
both; the run plan is written now.

Today the package's Phase 1 view (GoFips140Lean/Phase1/AesGcmSrc.lean) has
`reverseBits`, `checkGenericIsExpected`, `initGCM` and the eight
`NonceSize`/`Overhead` methods of the nonce wrappers as syntax-only
translations and six functions refused; `gcm_generic.go`, which holds the
whole of the purego algorithm, is not pinned at all.

## The purego call path, as investigated

Pinned source: ~/sdk/go1.24.7/src/crypto/internal/fips140/aes/gcm/ (gcm.go,
gcm_generic.go, gcm_noasm.go, ghash.go, gcm_nonces.go). With `purego`,
`gcm_noasm.go`'s `seal` and `open` call the generic implementations,
`initGCM` and `checkGenericIsExpected` are empty and `gcmPlatformData` is
`struct{}`.

```
New(cipher, nonceSize, tagSize) → newGCM(&GCM{}, cipher, nonceSize, tagSize)   gcm.go
  tagSize < 12 || tagSize > 16:  return nil, errors.New("cipher: incorrect tag size given to GCM")
  nonceSize <= 0:                return nil, errors.New("cipher: the nonce can't have zero length")
  cipher.BlockSize() != 16:      return nil, errors.New("cipher: NewGCM requires 128-bit block cipher")
  g.cipher = *cipher; g.nonceSize = …; g.tagSize = …; initGCM(g); return g, nil
(g *GCM) Seal → fips140.RecordNonApproved(); g.sealAfterIndicator(…)           gcm.go
(g *GCM) sealAfterIndicator: three length panics; sliceForAppend;
  alias.InexactOverlap(out, plaintext); alias.AnyOverlap(out, data); seal(out, g, …); return ret
(g *GCM) Open: two panics; two early `return nil, errOpen`; sliceForAppend; the two overlap
  checks; fips140.RecordApproved(); open(out, g, …); on error clear(out); return nil, err
seal(out, g, nonce, plaintext, data) → sealGeneric(…)                           gcm_noasm.go, gcm_generic.go
  var H, counter, tagMask [16]byte
  aes.EncryptBlockInternal(&g.cipher, H[:], H[:])            in place, the Block at a field path
  deriveCounterGeneric(&H, &counter, nonce)                  12 bytes: nonce ‖ 0^31 ‖ 1; else ghash(nonce, lenBlock)
  gcmCounterCryptGeneric(&g.cipher, tagMask[:], tagMask[:], &counter)
  gcmCounterCryptGeneric(&g.cipher, out, plaintext, &counter)
      per block: aes.EncryptBlockInternal(b, mask[:], counter[:]); gcmInc32(counter); subtle.XORBytes(out, src, mask[:])
  gcmAuthGeneric(tag[:], &H, &tagMask, out[:len(plaintext)], additionalData)
      lenBlock := make([]byte, 16); BEPutUint64 of the two bit lengths; ghash(&S, H, aad, ciphertext, lenBlock);
      subtle.XORBytes(out, S[:], tagMask[:])
  copy(out[len(plaintext):], tag[:])
open(out, g, nonce, ciphertext, data) → openGeneric(…): the same H, counter and tagMask; the tag
  split off; gcmAuthGeneric into expectedTag; subtle.ConstantTimeCompare(expectedTag[:g.tagSize], tag) != 1
  → return errOpen (nothing written to out); else gcmCounterCryptGeneric(&g.cipher, out, ciphertext, &counter)
ghash(out, H, inputs ...[]byte)                                                  ghash.go
  productTable[reverseBits(i)] for i = 1..15 by ghashDouble and ghashAdd from BEUint64(H[:8]), BEUint64(H[8:])
  for each input: ghashUpdate → updateBlocks (y ^= block; ghashMul) with a zero-padded last block
  ghashMul: 2 × 16 four-bit steps, ghashReductionTable[msw] << 48, productTable[word & 0xf]
```

Calls outside the package: `aes.EncryptBlockInternal` and `(*aes.Block).BlockSize`
(both translated and proved); `byteorder.BEUint32`, `BEPutUint32`, `BEPutUint64`
(translated) and `BEUint64` (in the pinned internal/byteorder file, not yet a
link function); `subtle.ConstantTimeCompare` (translated from source);
`subtle.XORBytes` (see Decision 4); `errors.New`; from the public methods only,
`alias.InexactOverlap`, `alias.AnyOverlap`, `fips140.RecordApproved` and
`fips140.RecordNonApproved`; from gcm_nonces.go only, `drbg.Read` and
`math.MaxUint64`. `cast.go`'s `init` registers the CounterKDF self-test; package
initialisation is not modelled.

Package variables: `errOpen = errors.New("cipher: message authentication failed")`
and `ghashReductionTable = []uint16{…}` (16 entries). Constants:
`gcmBlockSize = 16`, `gcmTagSize = 16`, `gcmMinimumTagSize = 12`,
`gcmStandardNonceSize = 12`. Types: `GCM struct { cipher aes.Block; nonceSize int;
tagSize int; gcmPlatformData }`, `gcmPlatformData struct{}`, `gcmFieldElement
struct { low, high uint64 }`, and the four nonce wrappers.

### What the fragment refuses today

Each item was found by normalizing the pinned bodies with the functions of
tools/normalize-go.py and giving them to the `go` grammar and to
`Go.lowerProgFn` in a scratch file (workspace `scratch/gen_probe2.py`,
`GcmProbe2.lean`; the refusals are quoted). On the core path:

1. The grammar has no string outside `panic`: `return nil, errors.New("…")`
   and `var errOpen = errors.New("…")` fail to parse ("failed to synthesize
   Surface.CallArgs Surface.PanicMsg"). The lowering already has
   `errors.New` of a constant string (`errNew`); only the rule is missing.
2. The grammar has no `make([]T, k)` (tests build it directly): `lenBlock :=
   make([]byte, 16)` fails to parse ("expected '{'").
3. `seal` and `open` are tokens of Lean (`seal`, `open` commands), so
   `seal(out, g)` and `func open(…)` fail to parse ("expected go").
4. `[gcmBlockSize]byte`: a constant as an array length. The normalizer's
   existing `const-len` rewrite covers it.
5. `uint16` is not a type: "basic: type uint16 (want one of the eight basic
   types)", for `ghashReductionTable`.
6. `var ghashReductionTable = []uint16{…}`: "varInit: the package variable
   ghashReductionTable (want `var ghashReductionTable = &T{…}` for a struct
   type T)". A package table must be an array `[N]T{…}` today.
7. `tagSize < gcmMinimumTagSize || tagSize > gcmBlockSize`: "binop: operator
   ||".
8. `if … != 1 { return errOpen }`: "ifReturn: a call, new(T) or package
   variable in a guarded return's value".
9. `productTable[reverseBits(i)] = …`: "call of reverseBits in expression
   position": a call in the index of an assignment's target is not lifted.
10. `t := productTable[word&0xf]` then `t.low`: "sel: selector .low as a
    value (want t a struct or a pointer to one)": the element type of an
    indexed pointer to an array of structs does not reach the name.
11. `y.low ^= byteorder.BEUint64(blocks)`: "func: an operand read next to a
    call in the same statement, which a call could change (Go leaves the
    order of the two unspecified)".
12. `aes.Block` as a field and parameter type, and `aes.EncryptBlockInternal`:
    the AES program is linked under unqualified names, and `New` and
    `checkGenericIsExpected` exist in both packages.
13. `gcm_generic.go` is not pinned; `byteorder.BEUint64` is not a link
    function; `subtle.XORBytes` has no linkable form.

On the public methods and the nonce wrappers, beyond those: `alias.*`
(addresses through `unsafe.Pointer`); `return nil, errOpen` where a `[]byte`
is wanted (a nil slice; "ret: nil or an error where a value of a type other
than error is wanted"); `sliceForAppend`'s named slice results and `make`
with a length that is not a constant; `if x := f(); c {` (no `if` with an
init statement); `clear`; `!g.ready` ("unop: operator !");
`math.MaxUint64`; `fips140.RecordNonApproved`; `drbg.Read`.

Everything else on the core path lowers and runs as it is: the variadic
call (`ghash(&S, H, additionalData, ciphertext, lenBlock)` passes a fresh
slice of slices), `range` over it, `for len(src) >= 16 { … }`, the
three-clause loops, struct values copied in and out of an array through a
pointer, `*y = z`, a named struct result with a bare `return`, `g.cipher =
*cipher`, `copy`, re-slicing, `&g.cipher`, and frame pointers (`&x`, `&y`)
passed three calls down.

**The path runs.** With each of the thirteen items worked around in the
scratch copy's text (the workarounds are listed in `scratch/gen_run.py`;
none is the design), the 21 functions of the core, linked with the real
`aesProg`, give in the evaluator: the tags and ciphertexts of test cases 1,
2, 4 and 6 (AES-128; 6 has a 60-byte nonce) and 16 (AES-256) of the GCM
specification, each also checked against go1.24.7 here; the same
ciphertext sealed in place; the plaintext back from `open`; and a stop at
the tag comparison for a ciphertext with one tag bit flipped. So the
evaluator needs nothing at run time beyond what items 5 and 7 name.

**Where the buffers live.** Lowering already moves every local array that
is sliced or whose address is passed to the heap (`varDeclHeap`): `H`,
`counter`, `tagMask`, `tag`, `expectedTag`, `mask`, `S`, `partialBlock` and
`productTable` are fresh heap cells, and `lenBlock` is `make`'s. `&g.cipher`
is the heap pointer `.hptr gc [.fld "cipher"]`. The only frame places
passed down are the two struct locals of `ghash`, `x` and `y`
(`addr (var "x")`, `addr (var "y")`), read and written from `ghashAdd`,
`ghashUpdate`, `updateBlocks` and `ghashMul`.

## Decisions

Each decision gives its reason and what it costs if it turns out wrong.

1. **Two plans.** The run plan runs the real code in the evaluator against
   known answers; the proofs plan proves it against a reference written
   from SP 800-38D alone. *Reason:* the order that worked twice; the run
   plan finds every lowering and evaluator gap before a proof depends on
   one. *Cost if wrong:* none beyond the two-step overhead.

2. **Scope: the GCM core, 21 functions.** In: the constructor (`New`,
   `newGCM`, with its three errors), `GCM.NonceSize`, `GCM.Overhead`,
   `seal`, `open`, `sealGeneric`, `openGeneric`, `deriveCounterGeneric`,
   `gcmCounterCryptGeneric`, `gcmInc32`, `gcmAuthGeneric`,
   `checkGenericIsExpected`, `initGCM`, `ghash`, `reverseBits`, `ghashAdd`,
   `ghashDouble`, `ghashMul`, `updateBlocks`, `ghashUpdate`; all three AES
   key sizes, every nonce length (the 96-bit path and the GHASH-derived
   `J0`), tag sizes 12 to 16, sealing and opening in place, and the
   authentication failure. Refused, each by name and with its reason
   recorded (NOTES.md, and tools/refusals.tsv for the ones the manifest can
   list):

   | function | why it is refused |
   |---|---|
   | `GCM.Seal` | `fips140.RecordNonApproved` (no declared stand-in is added for it), then `sealAfterIndicator` |
   | `GCM.sealAfterIndicator` | `alias.InexactOverlap`, `alias.AnyOverlap` (addresses through `unsafe.Pointer`); `sliceForAppend` |
   | `GCM.Open` | the two `alias` checks; `return nil, errOpen` returns a nil slice (nil slices are not modelled and stay refused); `sliceForAppend`; `clear` |
   | `sliceForAppend` | named results of slice type (their zero value is nil); `make` with a length that is not a constant |
   | `GHASH` | `fips140.RecordNonApproved`; not an approved stand-alone service |
   | `SealWithRandomNonce` | `drbg.Read` (the DRBG and the entropy source), the `alias` checks |
   | `NewGCMWithCounterNonce`, `NewGCMForTLS12`, `NewGCMForTLS13`, `NewGCMForSSH` and their `Seal`/`Open` | they end in `sealAfterIndicator` and `GCM.Open`; the counter checks themselves (`!g.ready`, `math.MaxUint64`) are a later piece with those two |
   | `cmac.go`, `ctrkdf.go`, `cast.go` | CMAC and the counter KDF are separate algorithms (SP 800-38B, SP 800-108); the CAST is package initialisation |
   | the assembly (`gcm_asm.go`, `*.s`, ppc64x, s390x) | excluded by `purego` |

   The harness runs what `sealAfterIndicator` and `Open` run after their
   checks, and makes those checks itself in Lean (lengths, and the overlap
   rule on heap slices), as the AES harness does for `Block.Encrypt`. The
   service indicator is not touched by the core: `seal` and `open` do not
   call `RecordApproved`, so no theorem of this piece needs
   `IndicatorNoop`. *Reason:* everything the standard specifies (GCM-AE,
   GCM-AD, GHASH, GCTR, `J0`) is in the 21 functions; the public methods
   add only argument checks, the output-buffer allocation and the
   indicator, and each needs something this project has decided not to
   approximate (pointer comparison, nil slices). *Cost if wrong:* the
   theorems speak of `seal`/`open`, one call below the API. Taking the
   public methods later needs the two `alias` functions as declared
   predicates on the heap-slice model (raising `DECLARED_COUNT`), nil
   slices or a refusal-preserving treatment of `return nil, errOpen`, and
   `make` with a variable length; none of it changes what the run plan
   builds.

3. **GCM is linked with the AES program under unqualified names, and
   `aesProg` is a prefix of `gcmProg`.** The gcm package's link functions
   are linked `link_with` aes, as the edwards25519 points are with the
   field: `aes.Block` is written `Block` and `aes.EncryptBlockInternal`
   `EncryptBlockInternal` (a qualifier rewrite, the existing `field-qual`
   extended to one function name), and four functions are renamed with the
   existing `rename` rewrite: `New` → `gcmNew` and `checkGenericIsExpected`
   → `gcmCheckGenericIsExpected` (both names exist in aes), `seal` →
   `gcmSeal` and `open` → `gcmOpen` (Lean tokens). `gcmProg` is `aesProg ++
   gcmFns ++ gcmDeps` and its globals `aesGlobals ++ aesGcmLinkGlobals`, so the
   eleven AES tables keep cells 0 to 10 and every function of `aesProg` is
   found first under its own name. *Reason:* the AES theorems are stated
   for `aesProg`, its names and its table cells (`TablesOK`); keeping
   `aesProg` literally inside lets the proofs plan carry them over by one
   program-extension lemma instead of restating 245 uses. Naming aes `aes`
   for this program would change every AES function's body (calls by
   qualified name) and with it every pinned body and proof. *Cost if
   wrong:* if the extension lemma proves hard, the proofs plan restates the
   AES call lemmas over a program variable (mechanical, large). The
   renames and the qualifier rewrite are checked by the AST oracle against
   go/parser's reading of the pinned files with the same rewrites made.

4. **`subtle.XORBytes` is a declared stand-in, and `DECLARED_COUNT` stays
   2.** `XORBytes` (reference/go1.24.7/xor.go) calls `alias.InexactOverlap`
   and the arch-specific `xorBytes`, which under `purego` is
   xor_generic.go: `unsafe.Slice`, a cast of the bytes to `[]uintptr` and a
   generic loop. None of it is in the fragment and none can be without
   modelling `unsafe`. The project already holds a declared model of it,
   `XORBytes.result` (GoFips140Lean/Fips140/SubtleDerived.lean), one of the
   two definitions `DECLARED_COUNT` counts, with the documented
   precondition `XORBytes.Pre` (exact overlap or none). The run plan gives
   that declared model a form a program can link: `xorBytesFn`, written in
   the Go fragment and lowered,

   ```go
   n := min(len(x), len(y))
   if n == 0 { return 0 }
   if n > len(dst) { panic("subtle.XORBytes: dst too short") }
   for i := 0; i < n; i++ { dst[i] = x[i] ^ y[i] }
   return n
   ```

   that is, Go's own `XORBytes` with the overlap panic left out and
   `xorBytes` written as the byte loop its doc comment states. The
   `GOFIPS: declared` marker moves from `XORBytes.result` to `xorBytesFn`;
   `XORBytes.result` stays as the reference the stand-in is checked against
   (by `#guard` in the run plan, by a theorem in the proofs plan).
   `ALLOW_DECLARED_USE` stays empty: no theorem statement names
   `xorBytesFn`; the proofs plan states its theorems with a hypothesis
   `XorBytesSpec prog` in Go's terms ("a call of `subtle.XORBytes` on heap
   slices that overlap exactly or not at all writes the XOR of the first
   `n` bytes to `dst` and returns `n`") and discharges it from the lookup
   by value, exactly as `IndicatorNoop` is. *What is not modelled:* Go
   panics on an inexact overlap; the stand-in does not. No call can reach
   it so: of the three call sites, gcmAuthGeneric's (gcm_generic.go:104) is
   always called on fresh local arrays (`tag[:]`, `expectedTag[:]`, `S[:]`,
   `tagMask[:]`), and the two of gcmCounterCryptGeneric (:76, :84) take
   `mask[:]` as `y` (fresh) and `out`, `src` either as one local slice twice
   (`tagMask[:]`, exact overlap by construction) or from the harness, which
   refuses to run on an inexact overlap (as gcm.go:80 and :111 do); the proofs
   plan's theorems carry the no-inexact-overlap condition as a hypothesis.
   *Reason:* without a body nothing runs; a second declared definition for
   the same Go function would count one function twice. *Cost if wrong:*
   if moving the marker is judged a change of what `DECLARED_COUNT` means,
   the alternative is `DECLARED_COUNT = 3` with both definitions marked;
   nothing else in the design changes. This is the one point of the design
   left for the owner to confirm.

5. **Fragment growth, with six trusted files changed.** Out-of-fragment Go
   is refused, never approximated; each form below is Go's own meaning.

   *Evaluator (trusted; each probed against go1.24.7):*
   - `uint16`: `GoType.uint16` (Syntax.lean), `GoValue.u16` (Value.lean),
     its zero value, typed constants, `sameKind`, and the conversion
     `uint64(x)` of a `uint16` (Prelude rule `u16_to_u64`, zero extension,
     the twenty-fourth conversion; Semantics.lean). Nothing else of
     `uint16` (no arithmetic, no other conversion): `ghashReductionTable`
     is only read and widened.
   - `||` on two bools, `.or` in `binVal`, both operands evaluated, as `&&`
     is: an operand that stops, stops the run (an over-refusal, never a
     wrong value), and lowering refuses a call, `new(T)` or package
     variable in the right operand, as for `&&`.

   *Lowering (Lower.lean, Analysis.lean; trusted):*
   - a package variable `var x = []T{c0, …}` of constants as a package
     table (the cell holds the array; only `x[i]` is lowered; every other
     use is refused, so the slice is never re-sliced, assigned or written);
   - a package variable `var x = errors.New("…")`, a cell holding
     `.err (some "…")`, read as any package variable;
   - a guarded return whose value needs a lift (`if c { return errOpen }`),
     as a block `if` with the lift inside it, so the variable is read only
     when the guard holds;
   - a call in the index of an assignment's target, lifted before the
     value's calls, in Go's left-to-right order of calls;
   - the element type for `t := a[i]` when `a` is an array, a pointer to
     one or a slice of structs, so `t.f` resolves;
   - **read-only callees**: an operand read next to a call (`y.low ^=
     byteorder.BEUint64(blocks)`) is accepted when every call lifted before
     the read is of a function in `Pkg.readOnly`, a list of names with
     their lowered bodies, and lowering itself checks each listed body with
     `Analysis.readOnly` (no store through a pointer or slice, no `copy`,
     no call) and refuses the package otherwise. Go leaves the order of the
     read and the call unspecified; when the callee writes nothing the two
     orders agree, so nothing is chosen. The gcm package lists two:
     `byteorder.BEUint64`, for `y.low ^= byteorder.BEUint64(blocks)`, and
     its own `reverseBits`, because `ghash` writes `productTable[reverseBits(1)]
     = x` while `x`'s address is taken later in the body (`ghashAdd(…, &x)`),
     so the read of `x` stands next to the lifted call of `reverseBits`.

   *Grammar and normalizer (not trusted):* `errors.New("…")` as an
   expression; `make([]T, k)`; `uint16`; gcm_generic.go pinned; the
   qualifier rewrite and renames of Decision 3; `const-len` on the gcm
   files; `byteorder.BEUint64` as a link function; the read-only list
   (`read_only`: `byteorder.BEUint64` and the package's own `reverseBits`);
   scope sets for the functions outside the Phase 1 set.

   Trusted files changed: Prelude, Semantics, Value, Syntax, Analysis,
   Lower, each re-pinned in `TRUSTED_SHA256` with a history line. Program
   and Bits are unchanged. *Reason:* each item is forced by a line of the
   21 functions (the list above maps one to one onto the refusals found),
   and the alternative to each is a text rewrite that would pick a meaning
   Go does not fix or hide a type. *Cost if wrong:* each form has guards, a
   go1.24.7 probe where it is evaluator behaviour, and known answers that a
   wrong form fails; the fingerprint of every derived tree outside
   aes/gcm, byteorder and subtle must not move.

6. **Known answers from two sources, both through go1.24.7.**
   (a) NIST CAVP's GCM vectors (`gcmtestvectors.zip`, "CAVS 14.0", from
   csrc.nist.gov; the archive's and its six `.rsp` files' sha256 are in the
   run plan), a fixed selection of which is committed as
   tools/kat/gcm-cavp.tsv: for each key size and each parameter group
   (`IVlen` 8, 96, 1024 bits; `PTlen` 0, 104, 128, 256, 408; `AADlen` 0,
   128, 160, 384, 720; `Taglen` 96 to 128 for AES-256, 96 and 128 for
   AES-128 and AES-192), `Count = 0` of the encrypt file and the first
   `FAIL` of the decrypt file. Tag lengths of 32 and 64 bits are refused
   by Go's `New` and appear only as constructor errors. (b) Vectors made
   by a generator compiled inside the package for one run with `-tags
   purego` (tools/gen-gcm-kat.sh, tools/kat/zz_gcm_kat_gen_test.go, as
   tools/gen-aes-kat.sh): the GCM specification's test cases 1, 2, 4, 6
   and 16; plaintext and additional-data lengths around the block
   boundaries; nonce lengths 1 to 255; tag sizes 12 to 16; sealing and
   opening in place; the constructor's errors; authentication failures (a
   flipped bit in each tag byte, in the ciphertext, the additional data and
   the nonce, and a truncated ciphertext), with the output buffer as `open`
   leaves it; and the internal functions directly (`gcmInc32` at the
   32-bit wrap, `gcmCounterCryptGeneric` across it, `deriveCounterGeneric`,
   `ghash`, `ghashMul`, `ghashDouble`, `ghashAdd`, `reverseBits`,
   `subtle.XORBytes`). The generator runs every CAVP vector of the
   selection through go1.24.7's `seal`/`open` and through the public
   `Seal`/`Open`, and refuses to write a table unless all three agree with
   NIST's expected output. The gate's `--check` regenerates both tables and
   compares; it needs go1.24.7 and no network (the selection file is
   committed; re-deriving it from the archive is a separate, pinned step).
   *Reason:* the CAVP files are the standard's own vectors and include
   failing decryptions; the generated ones reach what CAVP does not
   (in place, the wrap, the internals). *Cost if wrong:* a selection too
   thin misses a branch; the planted bugs (Decision 8) measure that.

7. **No kernel check of GCM in the run plan.** As for AES, a table read at
   a symbolic index is stuck in the kernel and a concrete run through the
   program reduces the translation and the allocation of the tables first
   (5.6 GB for one AES block). Every known answer is a `#guard`. The only
   kernel checks the run plan adds are the generated module's
   `decide +kernel` that each function lowers (measured below).

8. **Planted bugs**, tools/gcm-mutations.sh, on the pattern of
   tools/aes-mutations.sh (a copy of the repository per bug, the catching
   files under `lake env lean -M 6000`, caught only when every error is a
   failing `#guard`):

   | bug | where | what must catch it |
   |---|---|---|
   | `inc-carry` | `gcmInc32` increments the last 8 bytes as a `uint64` | only the wrap vectors (`gcmInc32`, the counter-mode run across `ffffffff`) |
   | `reduction-const` | `ghashDouble`: `0xe1…` becomes `0xe0…` | every tag |
   | `reduction-table` | `ghashReductionTable[8]`: `0xe100` becomes `0xe101` | every tag, `ghashMul` |
   | `tag-short` | `openGeneric` compares `tagSize-1` bytes | only the failure vectors that flip the last tag byte |
   | `len-swap` | `gcmAuthGeneric` writes the two bit lengths in the other order | every tag with `len(A) ≠ len(C)` |
   | `j0-bits` | `deriveCounterGeneric` writes the nonce length in bytes | only the vectors with a nonce that is not 12 bytes |
   | `open-order` | `openGeneric` decrypts before it authenticates | opening in place, and the output buffer after a failure |
   | `xor-len` | the stand-in takes `n` from `len(dst)` and `len(x)` | partial blocks, the `XORBytes` vectors |
   | `u16-conv` | Prelude's `u16_to_u64` keeps the low byte (in the copy) | every tag, Tests/Prelude.lean |
   | `or-as-and` | `binVal`'s `.or` on bools is `&&` (in the copy) | the tag-size errors of `New`, Tests/SemanticsExpr.lean |

9. **The reference for the proofs plan is written from SP 800-38D only**,
   never from the Go source (sketch below). The run plan does not add it:
   Go's known answers and the CAVP vectors are the oracle, and a reference
   written before the proofs need it would only be tested, not used.

10. **Rules carried over.** Core Lean only; no `bv_decide`,
    `native_decide`, `sorry` or axioms; `ALLOW_NATIVE` empty; every
    `decide`, `decide +kernel` and `kernel_rfl` preceded by a `#guard` of
    the same claim; each kernel check under 4 GB and 60 s and one theorem's
    elaboration under 90 s and 4 GB; trusted changes re-pinned with a
    history line; `DECLARED_COUNT` 2 and `ALLOW_DECLARED_USE` empty; new
    theorems listed in the gate; new modules imported by GoFips140Lean.lean.

## Plan 1: running the GCM core

### Pinning and known-answer inputs

- Pin `aes/gcm/gcm_generic.go` (sha256
  `def1fd72eb31bd265956d1c1cc7212a0debdb0349f6edef349a5901ab3576b00`) in
  reference/go1.24.7/aes/gcm/ with a manifest entry sharing
  AesGcmSrc.lean's `out`. gcm.go, gcm_noasm.go and ghash.go are pinned
  already. internal/byteorder's entry gains `BEUint64` as a link function.
- tools/kat/gcm-cavp.tsv, the CAVP selection, written by
  tools/gen-gcm-cavp.py from the archive (sha256 checked) and committed;
  the archive itself is not committed.
- tools/gen-gcm-kat.sh and tools/kat/zz_gcm_kat_gen_test.go, refusing any
  toolchain but go1.24.7 and any pinned file whose sha256 differs.

### Evaluator core (trusted)

- `uint16`: the type, the value, the zero value, a typed constant, and
  `convVal .uint64 (.u16 x)` (`u16_to_u64`). Probe: tools/goprobe-shift
  gains `uint64(x)` and `uint64(x) << 48` for `uint16` values 0, 0x1c20,
  0xe100 and 0xffff. Guards in Tests/Prelude.lean and
  Tests/SemanticsExpr.lean. Any other conversion to or from `uint16`, and
  any arithmetic on it, stays refused, each pinned by a guard.
- `||`: `binVal .or (.bool a) (.bool b) = some (.bool (a || b))`. Probe:
  the four cases in tools/goprobe-control. Guards in
  Tests/SemanticsExpr.lean; the rejection corpus keeps a call in the right
  operand refused.

### Grammar and lowering

- `go`: `errors.New("…")` as an operand (`SExpr.call (.sel (.ident
  "errors") "New") [.str m]`, the tree lowering already reads; a literal
  with a backslash stays refused); `make([]T, k)` (`SExpr.call (.ident
  "make") [.typeExpr (.slice T), k]`). Sexp, go-oracle and the rejection
  corpus follow.
- `lower`: the six forms of Decision 5, each with guards on a miniature
  package in Tests/Lower.lean (namespace `Gcm`) whose go1.24.7 output
  tools/goprobe-lowering prints: a `[]uint16` table read and widened; an
  error variable returned under a guard that holds and one that does not;
  `a[f(i)] = g(&a[f(j)])` with `f` counting its calls, so the order is
  visible; `t := a[i]; t.f`; `y.f ^= ro(b)` with a read-only `ro`, and the
  same with a callee that writes `y.f`, which must stay refused.
- The normalizer: gcm as a program package linked with aes (`link_with`,
  the qualifier rewrite, the four renames, `const-len`), type declarations
  and package declarations of gcm.go and ghash.go, `SCOPE_GCM_PATH` for
  the fourteen functions outside the Phase 1 set, `SCOPE_GCM_REFUSED` for
  `GCM.Seal`, `GCM.sealAfterIndicator` and `GHASH` (listed, refused, each
  with its line in refusals.tsv pinned by a generated guard; `GCM.Open`
  and `sliceForAppend` do not parse and are recorded in NOTES.md only),
  refusals.tsv updated (the lines of `GCM.NonceSize`, `GCM.Overhead`,
  `seal` and `ghashAdd` go).

### The declared stand-in

GoFips140Lean/Phase2/XorBytes.lean: `xorBytesSig`, `xorBytesFn` (the body
of Decision 4, parsed and lowered, marked `GOFIPS: declared`),
`subtleXorImports` and `subtleXorPkg` for linking, as Phase2/Indicator.lean is
built. `XORBytes.result` loses the marker and its docstring says what it
now is. Guards: the stand-in's run equals `XORBytes.result` on the
generator's `XORBytes` vectors, the exact-overlap ones included.

### The harness and known answers

GoFips140Lean/Phase2/GCMProg.lean: `gcmFns` (the 21 functions), `gcmDeps`
(`subtle.XORBytes`, `subtle.ConstantTimeCompare`,
`subtle.ConstantTimeByteEq`, `byteorder.BEUint64`,
`byteorder.BEPutUint64`), `gcmProg`, `gcmGlobals`, `startState` (thirteen
cells: the eleven AES tables, then `errOpen` and `ghashReductionTable`),
`gcmFuel = 8` (the deepest chain, `seal` → `sealGeneric` → `gcmAuthGeneric`
→ `ghash` → `ghashUpdate` → `updateBlocks` → `ghashMul`, is seven; measured:
7 units run, 6 stop with `outOfFuel`), `gcmNew`, `gcmSeal`, `gcmOpen` with a
buffer layout (separate cells, or the input as the head of the output's
cell), the overlap rule on heap slices that `sealAfterIndicator` and `Open`
check (`inexactOverlap`, `anyOverlap`, in Lean, in the harness only), and
entry points for the internal functions. Tests/GCMKAT.lean (the generated
vectors) and Tests/GCMCavp128.lean, GCMCavp192.lean, GCMCavp256.lean (the
CAVP selection), all by `#guard`.

## Cost

Measured on the development Mac with `/usr/bin/time -l lake env lean -M
6000` on scratch files under the workspace (`scratch/`), from the warm
build of main; the import baseline of these files is about 8 s and 1.38 GB.

| what | measured | file |
|---|---|---|
| parse and lower-check of the 33 gcm functions (no kernel) | 8.6 s, 1.38 GB | GcmProbe1/2.lean |
| the 21 core functions, each `loweredProgFn … (by decide +kernel)` | 28.6 s (13.7 s CPU), 1.60 GB | GcmKernel.lean |
| the core linked with `aesProg`: two constructors, six seals, one in place, two opens | 15.3 s (2.4 s CPU), 1.42 GB | GcmRun.lean |
| 128 round trips (`aes.New`, `gcm.New`, `seal`, `open`; 0 to 127 bytes, AES-256) | 35.2 s (23.0 s CPU), 1.42 GB | GcmBatch_a.lean |
| 512 such round trips | 92.2 s (88.0 s CPU), 1.42 GB | GcmBatch_c.lean |
| one round trip of 4096 bytes | 19.9 s (18.0 s CPU), 1.42 GB | GcmBatch_b.lean |

So a round trip costs about 0.17 s at 64 bytes and about 4 ms per byte for
long messages (each block is one AES block and one `ghashMul`, twice), and
memory does not grow with the number of vectors. Estimates for the new
modules, each against the limits (a kernel check under 4 GB and 60 s; a
module built alone under the 16 GB, 20-minute watchdog):

| module | estimate | basis |
|---|---|---|
| Phase1/AesGcmSrc.lean (regenerated) | 40 s, 1.7 GB; the largest single `decide +kernel` (`ghash` or `ghashMul`) under 5 s | GcmKernel.lean, plus the module's present content |
| Phase1/ByteorderSrc.lean (+ `BEUint64`) | + 2 s | one function of four statements |
| Phase2/XorBytes.lean | 10 s, 1.4 GB | one lowering, a dozen guards |
| Phase2/GCMProg.lean | 20 s, 1.5 GB | GcmRun.lean |
| Tests/GCMKAT.lean (178 vectors, none over 256 bytes but one of 1024) | 45 s, 1.5 GB | 0.17 s per round trip |
| Tests/GCMCavp256.lean (750 entries: 375 sealed and opened, 375 failing) | 120 s, 1.6 GB | about 0.1 s per operation; 128-byte nonces cost nine `ghashMul`s |
| Tests/GCMCavp128.lean, GCMCavp192.lean (300 entries each) | 50 s each | the same |
| tools/gcm-mutations.sh | 30 to 40 minutes, under 3 GB | ten bugs; aes-mutations.sh took 818 s for six, two of them in trusted files |

None reaches 4 GB, so tools/build-heavy.sh's lists do not change. The
trusted changes rebuild the whole library (1916 s serial from a cold cache,
peak 6.4 GB, NOTES.md "Build time"): the run plan orders its three trusted
tasks so that each ends in one such rebuild, run in the background through
the watchdog with `WD_SECS=3600`.

**CI.** "Build the library" (limit 50 minutes; estimated at 30.2 minutes
on the runner) gains AesGcmSrc's growth, XorBytes and GCMProg: about 70 s
locally, 2.5 minutes at the runner's assumed factor of two, in parallel
with other modules; the estimate stays under 35 minutes. "Build and run
the tests" (limit 25 minutes) gains about 4.5 minutes of serial work
locally, at most 9 on the runner if nothing ran beside it. That step has
not been timed on the runner, so the run plan's last task measures the
`Tests` build locally and, if the local serial time of all `Tests`
modules is over 10 minutes, halves the CAVP selection for AES-256 (to
`Taglen` 96 and 128) rather than raising the limit.

## Plan 1 status and amendments

Plan 1 is done: the 21 functions of the core are translated from the pinned
source, linked with the AES block cipher, and run by the evaluator against
178 generated known answers and 900 NIST CAVP entries (150 + 150 sealed and
failing for each of AES-128, AES-192 and AES-256), all by
`#guard`; the ten planted bugs of Decision 8 are caught by
tools/gcm-mutations.sh. The run plan changed no theorem statement, guard or
known answer that existed before it, except the guards that pinned a refusal
it lifted (each re-pinned with a comment recording the old value), and the
fingerprint of every derived tree outside aes/gcm, byteorder and
Phase2/XorBytes is unchanged. `DECLARED_COUNT` is 2 and `ALLOW_DECLARED_USE`
is empty. Every departure from the text above follows.

**Evaluator and lowering (trusted files).** Six trusted files changed as
Decision 5 lists, each re-pinned with a history line; Program and Bits did
not. Beyond the text of Decision 5:

- The read-only list of the gcm package holds `reverseBits` as well as
  `byteorder.BEUint64`: `ghash` writes `productTable[reverseBits(1)] = x`
  while the address of `x` is taken later in the body, so the read of `x`
  stands next to the lifted call. The list names a function of the package
  itself, unqualified; the manifest key `read_only` accepts both kinds, and
  the normalizer lowers `reverseBits` once against the package without the
  list (`aesGcmLinkReadOnlyReverseBitsFn`) and holds the result equal to
  the translated `reverseBitsFn` by `#guard`. The module therefore has 22
  lowerings, not 21.
- A listed name is checked against the body the program links, not only
  against the body lowering was given. `Lower.readOnlyLinked pk prog` holds
  when `prog.lookup` finds, for every listed name, a body for which
  `Analysis.readOnly` holds (a name `prog` does not link makes it false),
  and the theorem `gcm_readOnlyLinked : Lower.readOnlyLinked aesGcmLinkPkg
  gcmProg = true`, in Phase2/GCMProg.lean and listed in THEOREMS, is the
  gate for the gcm package. The rule is sound only for a program that
  satisfies it.
- `Analysis.readOnly` also refuses `append` (in place it can write the
  backing array), which the text above does not list. The statement-level
  analysis is in Analysis.lean (`GoStmt.readOnly`); `readOnly : GoFunc →
  Bool` is stated in Lower.lean, because GoFunc is defined in Program.lean,
  which imports Semantics, which imports Analysis. Where an operand read and
  a read-only call can both stop the run, the stop reported is the call's;
  only values and the state of runs that complete are pinned.
- Conversions to `uint16` are refused at lowering as well as in the
  evaluator (the text above says only that nothing but `uint64(x)` of a
  `uint16` is accepted); accepting them in `expr` would have moved the three
  pinned mlkem refusals. `x == nil` for a `uint16` is refused.
- The grammar reads any call with one string-literal argument as
  `SExpr.call f [.str m]`, as go/parser does, and lowering refuses every
  callee but `errors.New`; `make` is a grammar atom, so an identifier or a
  selector named `make` no longer parses (no pinned body has one).
  `make([]T, k)` takes an element type written as a name, `pkg.T` or a
  pointer to one.
- Two non-nil errors are not compared: `binVal` compares an error with `nil`
  only and refuses two non-nil errors, since Go compares them by pointer.
  The core never compares two errors, and no guard depends on it.
- Compose/Reloc.lean and Compose/RelocAlloc.lean gained the arms the new
  `GoType` and `GoValue` constructors force; no statement changed.

**Normalizer.** Beyond Decision 3 and the pinning list:

- `ghash` is variadic and whole, and two link functions call it, so
  `VARIADIC_LOWERED` gains it.
- `LINK_IMPORT_ON_CALL` makes `byteorder.BEUint64` a link function that
  enters a package table only for the packages that call it, so that
  `aesLinkImports` and AesSrc.lean stay as they were.
- `subtle` is mapped to the declared `subtleXorImports` for the gcm package
  only (`DECLARED_LINK_PKGS_FOR`).
- The `var` split is limited to the point files: gcm's `var H, counter,
  tagMask [gcmBlockSize]byte` is kept as written.
- Constants are read across all the manifest files of a package, in the
  normalizer and in go-oracle (gcm_generic.go uses `gcmBlockSize` of
  gcm.go); a constant two files give different values is refused.
- A rename applies across the files of a package, with the declaration, the
  calls in listed functions (`calls`) and the calls in functions not listed
  (`calls_unlisted`, for `SealWithRandomNonce`'s call of `seal`) counted
  separately and any other occurrence refused. Each fragment's docstring
  names only the renames that apply to it.
- `link_with` may be combined with `link_imports` (and `read_only`), on a
  package with a `whole` list only.
- subtle/xor_generic.go, the purego core of `XORBytes`, is pinned too
  (sha256 `048d123df7306a2e0cff4ab2ab26992bdca3bebe8352b468485851dcbd56c6f3`,
  no `out`), so the known-answer generator checks every file it compiles.
- Three functions of the Phase 1 set lose their `<prefix>Ast`
  (`checkGenericIsExpected`, `initGCM` and `reverseBits` are link functions
  now, run in the program, so `translate = []` for them): 15 of the Phase 1
  functions are translations of the syntax only, not 18. The lines of
  `GCM.NonceSize`, `GCM.Overhead`, `seal` and `ghashAdd` leave
  tools/refusals.tsv, and `GCM.Seal`, `GCM.sealAfterIndicator` and `GHASH`
  join it.
- Self-test: 63 manifest files, 382 functions, 382 fragments and AST table
  entries, 271 signatures; it takes about 6 min 40 s, not the 4 min 20 s it
  took before the gcm cases (NOTES.md says 276 s of an earlier count).

**The declared stand-in and its call sites.** Of the three call sites of
`XORBytes` in gcm_generic.go (lines 76, 84 and 104), the one in
`gcmAuthGeneric` has a caller-supplied `out` and local `S` and `tagMask`;
the two in `gcmCounterCryptGeneric` take `out` and `src` from the caller
(one local slice twice, or the harness's buffers) and `mask[:]` fresh. The
text of Decision 4 now says so; the earlier wording ("two pass fresh local
arrays") was wrong. The stand-in's guard that `runXor [] [1] [2] none`
returns `(0, [])` was false (n is 1, greater than the length of `dst`, and
Go panics); it is replaced by a guard on an empty `x` and a guard that this
call stops.

**The harness.** The slice-level entry points `gcmSealSlices` and
`gcmOpenSlices` check the nonce length (read through the translated
`NonceSize`) as well as the overlap rule, because they take hand-built heap
slices; Go's `Open` clears `out` on failure and the harness does not (the
vectors read `out` as `gcmOpen` itself leaves it); the limit of
(2^32 - 2) * 16 bytes on a message is not modelled (about 6.9e10 bytes, out
of reach for a byte array held as a list of values). The J0 value of test
case 6 that GCMProg.lean pins is not from the specification's text (which
gives the tag only) but from an independent reference written from the
standard's definitions with the AES blocks taken from OpenSSL, which also
reproduces the published tag of test case 6; the counter after test case
2's block (3) is derived the same way and pinned independently by the `ctr`
vectors of go1.24.7.

**Known answers.** The generator compiles also subtle/xor_generic.go and
checks its pin; the CAVP tables' first lines name NIST CAVP as their source;
the checks refuse an empty `field` row. The counts are as Decision 6 gives
them: GCMKAT 178 vectors, the CAVP tables 150 + 150 for each key size (AES-256 was
cut from 375 + 375, see "Test time" below). The known answers were generated
on darwin/arm64; the generic path they run (`purego`) does not depend on the
architecture, and the same go1.24.7 sources are pinned by sha256.

**Planted bugs.** tools/gcm-mutations.sh plants the ten bugs of Decision 8
in copies and catches all ten by failing `#guard`s only. Two details differ
from the table. `xor-len` is caught in Phase2/XorBytes.lean by the stand-in's
guards on the `dst too short` panic and not by its eight vectors (none has a
`y` shorter than `x`), and in GCMProg.lean and Tests/GCMKAT.lean by the
counter-mode runs, which read past the 16 bytes of `mask`; it is run first,
because AesGcmSrc.lean imports XorBytes. For `u16-conv` and `or-as-and` the
catching files are GCMProg.lean, Tests/GCMKAT.lean and, respectively,
Tests/Prelude.lean and Tests/SemanticsExpr.lean. For `inc-carry`,
`tag-short` and `j0-bits` the script also asserts which blocks of
Tests/GCMKAT.lean fail: only the one holding the `inc32` and `ctr` vectors
(block 04), the two holding the `fail` vectors (03, 04), and the three
holding test case 6, the `nonce` vectors and the `j0` vectors (00, 02, 04);
it failed none outside them.

**Cost, measured.** Against the estimates above: AesGcmSrc.lean 15.3 s and
1.67 GB (estimated 40 s, 1.7 GB), the largest single `decide +kernel`
under 1 s; Phase2/XorBytes.lean 2.1 s; Phase2/GCMProg.lean 4.8 s and
1.56 GB (12 s to build); Tests/GCMKAT.lean 24 s and 1.42 GB; GCMCavp128 31
s, GCMCavp192 33 s, GCMCavp256 36 s (79 s before the cut), each under 1.5 GB; `gcm_readOnlyLinked`
4.3 s and 1.52 GB; tools/gcm-mutations.sh 22 min 24 s with a largest peak of 3.80 GB (estimated 30 to 40 minutes and under 3 GB; the peak is the rebuild of AesGcmSrc.lean after the change to Prelude.lean in `u16-conv`, and the other steps stay under 2.9 GB).
No module reaches 4 GB, so tools/build-heavy.sh's lists did not change.
**Test time, and the cut.** Each module of `Tests` was elaborated alone
(`lake env lean`, one at a time, 65 modules, none failing): the serial sum
was 966 s (16 min 6 s), over the 10 minutes the decision allows. (Building
the modules by name when they are already built takes 22 s in all, which
measures nothing.) The AES-256 selection was therefore halved to `Taglen` 96
and 128, as Decision 6 provides: tools/gen-gcm-cavp.py now selects 150 + 150
entries for each key size, tools/kat/gcm-cavp.tsv and the four tables were
regenerated, and Tests/GCMCavp256.lean went from 79 s to 36 s, so the serial
sum is about 920 s (15 min 20 s). It is still over 10 minutes: the other
modules of `Tests` that exist before this work already take about 13
minutes (the largest are NistecKAT 148 s, SHA512KAT 111 s and TablesKAT 79
s), so the cut cannot bring the sum under the limit, and the limit of the
"Build and run the tests" step is not raised. That step is still untimed on
the runner.

**Known open items.**

- Done before the merge, and no longer open: tools/normalize-go.py
  `--emit` now writes a concrete `#guard (…).isOk` of the exact claim before
  every form the kernel decides (`Go.lowered`, `Go.typeTabled`,
  `Go.sigTabled`, `Go.extTabled`, `Go.pkgOfd`, `Go.loweredFn`,
  `Go.loweredProgFn`), so a refused lowering fails at the guard and not as a
  long kernel evaluation (`ghashFn`, before the read-only list was complete,
  needed 13 GB and over two minutes to fail). Thirteen generated modules were
  regenerated and each built by name. `build`'s `files` argument is now
  required.
- `readOnlyLinked` is an obligation held by convention: a package that sets
  `read_only` needs a `readOnlyLinked` theorem in the gate's list, and
  nothing makes tools/check-axioms.sh fail if a later package omits it. For
  gcm it exists (`gcm_readOnlyLinked`).
- `||` (and `&&`) between two operands not known to be bools lowers to the
  bitwise operator. Go's type checker rejects that source, so no pinned file
  holds it and no pinned result depends on it; lowering does not check types
  of Go that does not compile.
- CI cannot re-derive the CAVP rows (that needs NIST's archive) or the four
  tables from Go (`gen-gcm-kat.sh --check` needs a go1.24.7 with a writable
  GOROOT). Without either, `gen-gcm-cavp.py --check` now ties the committed
  selection to the three CAVP tables (their sha256 line and every row); that
  the selection is NIST's remains a local check (`--check ZIP`).
- Every self-test case that needs the gcm build builds it again; sharing one
  build across the cases would shorten `--selftest` (6 min 40 s), and is left
  until CI needs it.
- Four older generators (gen-bits-kat.sh, gen-ed25519-kat.sh, gen-fiat-kat.sh,
  gen-kat.sh) have no `--check`: they ignore the argument and regenerate
  their tables.
- The generators of the nistec, points, slices and tables known answers
  (`gen-nistec-lower.sh`, `gen-nistec-kat.sh`, `gen-points-kat.sh`,
  `gen-slices-kat.sh`, `gen-tables-kat.sh`, `gen-ed25519-kat.sh`) and
  `gen-p521-rows.py` write `decide +kernel` theorems of their own, which this
  change does not touch; that each follows a guard of its claim was not
  audited here.

## Plan 2: proved against SP 800-38D

### The reference, `Spec/GCM.lean`

Written from NIST SP 800-38D (November 2007) only, over bit strings as
byte lists with the standard's bit order (bit 0 is the most significant
bit of the first byte), using `Spec.AES.cipher` for `CIPH_K`:

- §6.2 `inc32`: the increment of the rightmost 32 bits modulo 2^32.
- §6.3, Algorithm 1 `mul X Y`: the 128-step shift-and-add with `R =
  11100001 ‖ 0^120`; blocks as `BitVec 128`.
- §6.4, Algorithm 2 `ghash H X` for `X` a whole number of blocks.
- §6.5, Algorithm 3 `gctr K ICB X`, the last block partial.
- §7.1, Algorithm 4 `gcmAE K IV P A t`: `H = CIPH_K(0^128)`; `J0` (the
  96-bit case, and `GHASH_H(IV ‖ 0^(s+64) ‖ [len(IV)]_64)` otherwise); `C =
  GCTR_K(inc32(J0), P)`; `S = GHASH_H(A ‖ 0^v ‖ C ‖ 0^u ‖ [len(A)]_64 ‖
  [len(C)]_64)`; `T = MSB_t(GCTR_K(J0, S))`.
- §7.2, Algorithm 5 `gcmAD K IV C A T`: `FAIL` or the plaintext.
- §5.2.1.1's length limits as hypotheses (`len(P) ≤ 2^39 − 256` bits,
  `len(A)`, `len(IV)` below 2^64 bits, `1 ≤ len(IV)`), and §5.2.1.2's tag
  lengths.

`#guard`s check it against the CAVP selection and the GCM specification's
test cases; Tests/GCMSpec.lean checks it against every go1.24.7 known
answer (a check only).

### Theorems

1. **The field.** `ghashDouble`, `ghashAdd` and `ghashMul` on the
   bit-reflected two-word form are `mul` by `x`, XOR, and `mul` by `H` when
   `productTable[reverseBits(i)] = i·H`; the sixteen reduction-table
   entries are a `decide`.
2. **GHASH.** `ghash(out, H, in_1, …, in_n)` writes `ghash H (pad in_1 ‖ …
   ‖ pad in_n)`, each input zero-padded to whole blocks.
3. **Counter mode.** `gcmCounterCryptGeneric(b, out, src, counter)` writes
   `gctr K ICB src` to `out[:len(src)]` and leaves `inc32^⌈len/16⌉(ICB)` in
   `counter`; `gcmInc32` is `inc32`.
4. **`J0`.** `deriveCounterGeneric` writes `J0` for every nonce length.
5. **Seal.** `seal` on a keyed `GCM` writes `C ‖ T = gcmAE …` to `out`,
   in place or not, under the length limits.
6. **Open.** `open` returns nil and writes `gcmAD`'s plaintext when the
   tags agree, and returns the error of `errOpen` with `out` untouched
   when they do not.
7. **From the harness.** `gcmNew` (a `GCM` for tag sizes 12 to 16 and a
   positive nonce size, the two errors otherwise), then `gcmSeal` and
   `gcmOpen` from the start state; `open (seal P) = P` as a corollary.

Hypotheses: `XorBytesSpec gcmProg` (Decision 4; discharged for `gcmProg`
by a by-value lookup lemma, with a check in `Tests/` of which proofs use
the declared body, as Tests/SHA512Indicator.lean), the no-inexact-overlap
condition on `out` and the input, the length limits, and loop fuel bounds
(2^32 iterations: 64 GiB of data per call, which the standard's limit of
2^36 − 32 bytes also meets). No indicator hypothesis.

### What it builds on, and the gap carried forward from AES

- **The AES theorems on `gcmProg`.** `encryptBlockInternal_cipher`,
  `aesNew_ok` and the rest are stated for `invoke aesProg (callWith aesProg
  …)`. The proofs plan's first step is a program-extension lemma: a call
  that succeeds in `P` gives the same result in `P ++ Q` (lookup finds
  `P`'s entry first; a successful run never calls a name outside `P`), by
  induction on the call fuel through the evaluator. Measured first; the
  fallback is to restate the AES call lemmas over a program variable.
- **In place, at a struct-field path.** `encryptBlockInternal_cipher`
  already takes the block at any heap path (`.hptr cb q`) and puts no
  condition between the source and the destination slices, so `H[:], H[:]`
  and `tagMask[:], tagMask[:]` are instances (`cs = cd`, the source bytes a
  window of the destination's cell); what is new is the corollary that
  says so, and its use with the block read through `g.cipher`
  (`q = [.fld "cipher"]`) after `g.cipher = *cipher`.
- **The frame variant.** `encryptBlock_frame` covers a destination in a
  different cell from the block. In GCM the block is in the `GCM`'s cell
  and every destination is a cell allocated by `varDeclHeap` in the
  running function, so the cells differ; the variant needed is for
  allocation: `TablesOK` and the block's readback are kept when a cell is
  appended, and a `GcmOK` invariant (the two gcm globals at cells 11 and
  12, the `GCM` struct readable, the tables) is kept by every call of the
  core.
- **Frame pointers.** `ghash`'s `x` and `y` are frame variables written
  from up to three calls below. AES and SHA-512 kept frames symbolic
  because nothing wrote through one. The proofs plan needs load and store
  lemmas through a frame pointer across calls (the fiat proofs relocated
  such calls to a canonical state, Compose/Reloc.lean), or a lowering that
  moves a `:=`-declared struct whose address is taken to the heap
  (`heapStructs` refuses it today: "a local whose address is taken that no
  `var` declares"). To be measured before either is promised.
- **The variadic slice.** `ghash`'s inputs are a fresh cell holding slice
  headers, ranged over; a lemma for `forRange` over such a literal.

The run plan shows all of these run (guards in GCMProg.lean call
`EncryptBlockInternal` in place on a block at `[.fld "cipher"]`, and the
known answers exercise the rest); it proves none of them.

### Planted bugs for the proofs

Each fails a `#guard` before any false check: `R` with a wrong bit; the
length block's halves exchanged; `inc32` carrying into the 33rd bit; `J0`
for 96 bits ending in `0^32`.

## Plan 2 status and amendments

Plan 2 is done: the seven theorems above are proved for the three AES key
sizes, every nonce length, tag sizes 12 to 16, in place or not, against a
reference written from SP 800-38D (Spec/GCM.lean, Spec/GCMField.lean), in
Compose/ProgExt.lean, Compose/FramePtr.lean and Gate/GcmBody.lean,
GcmField.lean, GcmGhash.lean, GcmCtr.lean, GcmAuth.lean, GcmSeal.lean and
GcmHarness.lean, with Tests/GCMSpec.lean and Tests/GCMXorDeclared.lean and
tools/gcm-spec-mutations.sh beside them. No trusted file changed
(`TRUSTED_SHA256` as it was; the frame-pointer route was the theorem route,
so the lowering is unchanged), `DECLARED_COUNT` is 2, `ALLOW_DECLARED_USE`
and `ALLOW_NATIVE` are empty, no statement names `xorBytesFn`, and no
existing statement, guard or known answer changed. NOTES.md, "AES-GCM proved
against SP 800-38D", holds the theorems by name, the measurements and the
gate. Every departure from the text above follows.

**The eight amendments the proofs plan made.**

1. The program extension is an equality under call closure (`callWith_ext`,
   Compose/ProgExt.lean): programs that agree on the lookups of a set of
   names whose bodies call only names in the set have equal `callWith` there.
   It replaces "a successful call in `P` gives the same result in `P ++ Q`";
   restating the AES call lemmas over a program variable stayed the fallback
   and was not needed. Measured: the whole module 2.36 s against a 1.85 s
   import baseline, the 17 AES closure checks 47 ms at most.
2. The reference takes the block cipher as a function `ciph : List UInt8 →
   List UInt8` (SP 800-38D §5.1: GCM is defined over an approved block cipher
   `CIPH_K`); `gcmEncrypt key` and `gcmDecrypt key` instantiate it with
   `Spec.AES.cipher` of the expanded key, which `Spec.AES.encrypt key`
   unfolds to, so the key schedule is computed once per message.
3. `XorBytesSpec prog` is over heap slices: each of `x`, `y` is in another
   cell or path than `dst`, or starts at `dst`'s first element (exact
   overlap), or misses `dst`'s first `n = min(len x, len y) ≤ len dst`
   elements; the call returns `n` and writes `x[i] ^ y[i]` to `dst[i]`, `i <
   n`. It is discharged for `gcmProg` from `gcmProg.lookup
   "subtle.XORBytes" = some { params := xorParams, body := xorBytesBody }`,
   the literal pinned to `xorBytesFn` by `kernel_rfl`.
4. The heap after a call is "its writes, then fresh cells": the named places
   written (`modP`), fresh cells appended (`Grows`), every other cell below
   the caller's heap length as before. Theorem 6's "out untouched" is this
   with nothing written.
5. Fuel bounds, stricter than the standard for `A` and `IV`. A loop in a
   callee has `2^32` iterations of loop fuel, so each theorem reaching
   `updateBlocks` or the counter loop carries `len < 2^36` bytes for the
   text, the additional data and the nonce. A longer input stops with
   `.outOfFuel`, never a wrong value.
6. `ghash`'s frame pointers by theorems (Compose/FramePtr.lean), the
   lowering unchanged. Measured first: the `invoke` lemma whose callee
   changes the frames below it, `outer` from any state, `ghashMul`'s inner
   loop body as one chain (29 ms kernel) and `*y = z` through the frame
   pointer (30 ms) all went through, so the fallback, a change to Lower.lean
   that declares an address-taken struct local on the heap (a re-pin of
   `TRUSTED_SHA256`, a regenerated Phase1/AesGcmSrc.lean, new Tests/Lower.lean
   guards and one full serial rebuild, about 1916 s cold at 6.4 GB), was not
   taken.
7. Theorem 7's cells. The start state has thirteen cells; `gcmNew` puts the
   key in cell 13, aes's `New` the `Block` in 14 and `&GCM{}` in 15 (pinned
   by guard); the `GCM` holds a copy of the block (`g.cipher = *cipher`),
   read at `[.fld "cipher"]`.
8. Where the reference is checked. Spec/GCM.lean's own guards are the GCM
   specification's test cases; the checks against the CAVP selection and
   every go1.24.7 known answer are in Tests/GCMSpec.lean (Spec/ cannot
   import Tests/).

**Further departures from the text above.**

- **Hypotheses added to the theorems' statements**, each needed (the
  statement is false, or not provable, without it), each met by the callers
  that need it, and each stated in NOTES.md with what it is for:
  - `len ≤ cap` of every slice that is re-sliced or put in a header
    (`blocks[16:len(blocks)]`, `data[0:fullBlocks]`, `out[16:len(out)]` check
    it), in `updateBlocks_call`, `ghashUpdate_call`, `ghash_call` (per
    header), `gcmCounterCrypt_call`, `deriveCounter_call`, `gcmAuth_call` and
    the seal and open theorems;
  - `YSafe ly ct cb` in `updateBlocks_call` and `ghashUpdate_call`: `y` is a
    frame variable, or a heap cell from 13 on that is neither the table's nor
    the data's;
  - `len < 2^63` bounds (the range loop's count, `len` of a slice), and the
    window and cell facts (`oo + lo ≤ os.length`, `out`'s cell holds bytes,
    `16 ≤ lo` for the tag);
  - cell disjointness: `13 ≤ co`, `13 ≤ cc`, `gc ≠ co`, `cc ≠ co`, `cc ≠ cs`,
    so that `GcmOK` is kept and the output is neither the `GCM` nor the
    counter;
  - `hks : (w.map packW ++ pad).length = 60` (the block cipher lemma needs it;
    the harness derives it for all three key sizes);
  - `hq`: slices in one cell have one path (`cp = co → qp = qo`, likewise the
    additional data and, in open, the ciphertext). The overlap tests see only
    slices with equal cell and path, while `XorOk` and the reads need
    different paths of one cell to be disjoint, and a path that is a proper
    prefix of another is not excluded; every harness slice has path `[]`;
  - open's input is `C ++ Tg` with `Tg.length = ts`, and `lo = C.length`;
  - `GcmOK` is a hypothesis (and a conclusion) of the theorems that reach
    the reduction table or `ghash`.
- **Hypotheses of the text that were dropped**, as unneeded: `hcells` ("`out`
  is none of the input cells") in `ghash_call`, every read of `H` and the
  inputs preceding the two stores into `out`; `1 ≤ ln`, `cc ≠ ch` and `cc ≠
  cn` in `deriveCounter_call`; `13 ≤ gc`; `12 ≤ ts ≤ 16` as a separate
  hypothesis (it follows from `Supported`'s tag lengths, `sup_ts`) and `hts`
  from the harness theorems; for open, `out` does not overlap the additional
  data (it is read before `out` is written: Go authenticates first), and for
  the failing open every hypothesis on `out`, which is any value.
- **The empty nonce is proved in `J0`.** `deriveCounter_call` takes no `1 ≤
  ln`: `j0` of `[]` and Go's `ghash` agree (guarded at length 0). The harness
  refuses a nonce size of zero before any Go call, and `Supported` carries `1
  ≤ len(IV)` at seal and open.
- **No `xorBytesFn_eq`.** `xorBytesFn` is the declared definition, and a
  theorem whose statement named it would fail the `[declared]` check unless
  listed in `ALLOW_DECLARED_USE`, which stays empty. `lookup_xorBytes` is a
  `kernel_rfl` straight from `gcmProg.lookup "subtle.XORBytes"` to the
  literal, so the kernel still pins the literal to `xorBytesFn` and no
  statement names it, as `lookup_recordApproved` does for the indicator.
  Tests/GCMXorDeclared.lean shows which proofs use `xorBytesSpec_gcm`
  (the harness theorems) and which take `XorBytesSpec gcmProg` as a
  hypothesis (the function-level ones).
- **Conclusion shapes.** Theorems 2 to 6 conclude `∃ hp0 hp', modP … ∧ Grows
  hp0 hp' ∧ GcmOK hp' st.globals ∧ invoke … = .ok (…)` (Amendment 4), where
  the text said "out holds … and the heap grows beyond it"; `ghashUpdate_call`
  is existential in the written element, the written state and the appended
  cells; the failing open is `Grows st.heap hp'` (every cell below the
  caller's length as before); the three error theorems of the constructor are
  `∃ st`; `gcm_roundTrip` is the bind of the harness's seal into its open with
  independent layouts.
- **The AES theorems on `gcmProg`** are two corollaries, not one:
  `encryptBlockInternal_gcmProg` with exactly the cipher theorem's binders
  (the block at any `.hptr cb q`), and `encryptBlockInternal_gcm` /
  `encryptBlockInternal_inPlace` taking the `GCM` read (`gc gp ns ts`)
  instead.
- **Frame lemmas.** The location-generic write lemmas (`writeLoc_*`,
  `updVar_*`, `wr`/`cv`) live in Gate/GcmGhash.lean and `readLoc_caller`/
  `writeLoc_caller` in Gate/GcmField.lean rather than in Compose/FramePtr.lean,
  to avoid rebuilding Gate/GcmBody.lean; they do not depend on GCM except for
  the field element's `feVal` form. `rangeStep_hslice` needs the loop body to
  keep the frames below it, which `ghash`'s does.
- **The reduction values are restated, not imported.** Spec/ must not import
  Gate/, so `redVal` is computed from `R` in Spec/GCMField.lean and tied to
  `ghashReductionTable` in Gate/GcmField.lean (`redTable_redVal`).
- **The reference** returns `none` from `gcmAD` for a tag of the wrong length
  and for a mismatch, and does not model Algorithm 5's "unsupported length"
  FAIL (that is `Supported`); `authBlock` is a helper beyond the list; `toBlock`
  and `blocksOf` pad or drop silently, so the lemmas about them carry length
  hypotheses. `Supported` admits `len(P) < 2^36` bytes, and the standard's
  limit `2^39 − 256` bits is `2^36 − 32` bytes: the bound is up to 31 bytes past the
  standard's, as the comment on `Supported` now says. Past the
  standard's limit the 32-bit counter wraps in Go and in the reference alike,
  so the theorems hold there, though the standard does not define it.
- **The planted bugs of the reference are a script of their own**,
  tools/gcm-spec-mutations.sh, not additions to tools/gcm-mutations.sh. That
  script's sequence for each bug normalizes a Go source file and rebuilds
  AesGcmSrc, the lowering, GCMProg and XorBytes (11 to 22 minutes a run); the
  four bugs (`spec-r`, `spec-len-swap`, `spec-inc-carry`, `spec-j0`) touch
  only Spec/GCM.lean, so the new script plants each in a copy, elaborates
  the reference, strips its guards, builds it and runs Tests/GCMSpec.lean,
  asserting which vectors fail. `spec-r` cannot fail a GHASH with an empty
  input or `H = 0`, which is zero for any `R`; the script requires the
  vectors with a nonzero input and a nonzero `H` to fail. No change to
  `.github/workflows` was needed.
- **Tests.** Tests/GCMSpec.lean and Tests/GCMXorDeclared.lean are new;
  `TEST_THEOREMS` is unchanged (neither file has a theorem).

**Known open items.**

- No theorem covers the harness's early return for a ciphertext shorter than
  the tag (it refuses before any Go call; Go's length check is in the
  public `Open`).
- A negative `Int64` tag size is in no `gcmNew` theorem (`gcmNew_badTag` takes
  a natural number below `2^63`).
- Tests/GCMXorDeclared.lean does not assert that `xorBytesSpec_gcm` reaches
  `lookup_xorBytes`.
- The harness leaves `out` unchanged on a failed open, where Go's public
  `Open` clears it.
- Spec/GCM.lean, Spec/GCMField.lean, Compose/ProgExt.lean,
  Compose/FramePtr.lean and Gate/GcmBody.lean do not set `autoImplicit
  false`; the Gate modules from GcmField on do.
- The reference's reader could check it only against excerpts of SP 800-38D.
  It agrees with all 900 CAVP vectors, the go1.24.7 vectors it can be
  compared on and the twelve test cases of the GCM specification, and the
  four planted bugs are caught.
- The `2^36` bound is up to 31 bytes past the standard's limit on the text (above).
- tools/check-axioms.sh from main: 797 s on a built tree, 4155 s cold;
  `WD_SECS=7200` for a cold tree.

## Testing and the gate

Both plans end with the full gate: `SERIAL_BUILD=1 tools/check-axioms.sh`
(the eight trusted files at their re-pinned sha256, `DECLARED_COUNT` 2,
`ALLOW_DECLARED_USE` and `ALLOW_NATIVE` empty), `normalize-go.py --check`,
`--selftest` and `--check-scope`, every generator `--check`
(`gen-gcm-kat.sh --check` and `gen-gcm-cavp.py --check` among them),
`lake test` (Tests modules built one at a time first), the AST and bodies
oracles with go1.24.7, and every planted-bug script.

## Risks

- **Trusted-base growth.** A value kind, a type, a conversion, an operator
  case and six lowering forms, in six of the eight trusted files; the
  largest step since the slices. Each has guards and, where it is
  evaluator behaviour, a go1.24.7 probe; the read-only rule is checked by
  lowering itself, not taken from a list.
- **The declared stand-in.** `xorBytesFn` agrees with Go only under
  `XORBytes`' documented precondition; outside it Go panics and the
  stand-in does not. The harness's overlap check and the proofs plan's
  hypothesis keep every use inside it; a later caller that is not the
  harness must make the same check.
- **The frame pointers of `ghash`** are the proofs plan's main unknown;
  nothing proved so far writes through one from a callee's callee.
- **The normalizer's `link_with`** was written for the point files; gcm is
  the first package linked with one that also has tables, whole functions
  and a constructor. If it does not stretch, the fallback is a link
  section of its own kind for gcm.
- **The Lean tokens `seal` and `open`.** The renames need the rename
  discipline to count calls in functions the manifest does not list
  (`Open`, `SealWithRandomNonce`); if that is not wanted, `seal` and `open`
  are left out and the harness enters at `sealGeneric` and `openGeneric`,
  one forwarding call lower.
- **The tests step in CI** has not been timed on the runner.
- **go1.24.7** is installed only as darwin/arm64; `purego` makes the
  vectors platform-independent (on arm64 xor_generic.go takes its
  alignment branch, on amd64 the word branch; both compute the same bytes).

## Out of scope

The public `Seal` and `Open` and the four nonce-enforcing wrappers
(Decision 2); `SealWithRandomNonce` and the DRBG; `GHASH` as a service;
CMAC and the counter KDF; the CAST and package initialisation; the
assembly; the service indicator; constant-time behaviour (the generic
GHASH is variable-time by its own comment); nonce uniqueness, which SP
800-38D requires of the caller and no function of the core can check.
