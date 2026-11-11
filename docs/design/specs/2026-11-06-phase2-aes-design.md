# Phase 2: AES, run and proved

Date: 2026-11-06
Status: plan 1 (docs/design/plans/2026-11-06-phase2-aes-run.md) done, see
"Plan 1 status and amendments" below, where it departs from this text; plan 2
to be planned after plan 1 is merged.

## Why

The agreed order is SHA-512 → AES → GCM → SHA-3 → ML-KEM, towards
AES-256-GCM. SHA-384/512 is done (run against go1.24.7, then proved against
FIPS 180-4). AES comes next, as its own piece; GCM is a later piece and
reaches the cipher through `aes.EncryptBlockInternal`.

As SHA-512 was, AES is taken in two steps: first the real Go code of
crypto/internal/fips140/aes at go1.24.7 (the purego path, `aes_noasm.go`)
runs in the evaluator and agrees with go1.24.7's known answers; then it is
proved equal to a reference written from FIPS 197. This spec covers both;
plan 1 is written now, plan 2 after plan 1 is merged.

Today the package's Phase 1 view (GoFips140Lean/Phase1/AesSrc.lean) has
`subw`, `rotw`, `BlockSize` and `checkGenericIsExpected` as syntax-only
translations, five functions refused, and the cipher, the key expansion,
`New` and the tables (const.go) not pinned at all.

## The purego call path, as investigated

Pinned source: ~/sdk/go1.24.7/src/crypto/internal/fips140/aes/ (aes.go,
aes_generic.go, aes_noasm.go, const.go). With `purego`, `aes_noasm.go`'s
`block` is `blockExpanded` and `newBlock`, `encryptBlock`, `decryptBlock`
call the generic implementations.

```
New(key) → newOutlined(&Block{}, key)          aes.go
  switch len(key) {16, 24, 32: ; default: return nil, KeySizeError(len(key))}
  → newBlock(b, key)                            aes_noasm.go
    → newBlockExpanded(&c.blockExpanded, key)   aes.go   (rounds := 10 | 12 | 14)
      → expandKeyGeneric(c, key)                aes_generic.go
          byteorder.BEUint32, c.roundKeysSize(), subw, rotw, powx, sbox0, td0–td3
EncryptBlockInternal(c, dst, src) → encryptBlock(c, dst, src)   aes.go, aes_noasm.go
  → encryptBlockGeneric(&c.blockExpanded, dst, src)             aes_generic.go
      checkGenericIsExpected, byteorder.BEUint32/BEPutUint32, te0–te3, sbox0
decryptBlock → decryptBlockGeneric: the same shape with td0–td3, sbox1
Block.BlockSize() = 16
Block.Encrypt / Block.Decrypt: fips140.RecordNonApproved(); two length panics;
  alias.InexactOverlap(dst[:16], src[:16]); then encryptBlock / decryptBlock
```

Calls outside the package: `byteorder.BEUint32` and `byteorder.BEPutUint32`
(crypto/internal/fips140deps/byteorder, forwarding to internal/byteorder,
whose file is already pinned); `fips140.RecordNonApproved` and
`alias.InexactOverlap` (only from `Encrypt`/`Decrypt`); `strconv.Itoa` (only
from `KeySizeError.Error`). `cast.go`'s `init` registers the AES-CBC
self-test through `fips140.CAST` with a closure; no function of the path
calls it, and package initialisation is not modelled.

Package tables (const.go): `powx [16]byte`; `sbox0`, `sbox1 [256]byte`;
`te0`–`te3`, `td0`–`td3 [256]uint32`. `poly` is a constant no function
reads. Types: `Block struct { block }`, `block struct { blockExpanded }`,
`blockExpanded struct { rounds int; enc [60]uint32; dec [60]uint32 }`,
`KeySizeError int`. Constants: `BlockSize`, the three key sizes and round
counts.

What the fragment refuses today, each found by lowering the pinned bodies
with the existing tools (normalize-go.py --emit on a scratch manifest, then
`Go.lowerProgFn` on each body; the refusals are quoted):

1. The type-declaration grammar has no embedded field: `struct { block }`
   fails to parse.
2. The signature grammar has no unnamed result list: `(*Block, error)` fails
   to parse (`New`, `newOutlined`).
3. The statement grammar accepts only the counted loop header:
   `for i = 0; i < nk; i++` (an assignment, `i` declared by `var i int`
   before and read by the next loop), `for ; i < c.roundKeysSize(); i++`
   (no init, a method call in the condition) and
   `for i := 0; i < n; i += 4` are refused.
4. Lowering refuses the promoted field `&c.blockExpanded` in `newBlock`,
   `encryptBlock`, `decryptBlock`: "addrOf: address of c.blockExpanded,
   which is not a field".
5. Lowering refuses `return newOutlined(&Block{}, key)`: "call: a call of
   newOutlined, which returns several values, in expression position".
6. The loop-bound analysis refuses `for r := 0; r < c.rounds-1; r++` in
   both ciphers: "forCount: a loop whose body may write memory its bound
   reads" (the bound loads through a pointer; the body's `s0, s1, s2, s3 =
   t0, t1, t2, t3`, a `storeN`, counts as a store write).
7. The evaluator has no `uint8(x)` or `byte(x)` of a `uint32` (`convVal`):
   `te0[uint8(s0>>24)]` and `BEPutUint32`'s `byte(v >> 24)` stop with
   `typeError` at run time (the lowering accepts them).
8. The normalizer takes a program package's type declarations from its
   files with `whole` functions only (`block`, in aes_noasm.go, is dropped)
   and const.go is not pinned (no table reaches the declarations).

Everything else on the path lowers and runs as it is: the `switch` with an
empty case body, `else if`, `&&`, `/` and `%` by a variable, nested table
reads `td0[sbox0[x>>24]]`, a table read with a `uint32` index, calls in
element assignments and nested calls `subw(rotw(t))`, `c.enc[:]`, `_ =
src[15]`, `var t0, t1, t2, t3 uint32`, the four-way assignment, and both
byteorder functions. With the eight items worked around in a scratch copy,
the translated `encryptBlockGeneric` gives FIPS 197 Appendix C.1's
ciphertext for its key and plaintext.

Two findings about lowering that are not about AES: `newOutlined`'s
`return nil, KeySizeError(len(key))` is ACCEPTED today, as the struct
`{%r0 := errNil, %r1 := int(len(key))}`: `nil` where a `*Block` is expected
becomes the nil `error`, and a conversion to the declared type
`KeySizeError` where an `error` is expected becomes a plain `int`. Neither
value is Go's; both must be refused (plan 1, Task 4) before anything is
modelled.

## Decisions

1. **Two plans.** Plan 1 runs the real code in the evaluator against
   go1.24.7 known answers; plan 2 proves it against a reference written
   from FIPS 197 alone. This document covers both; plan 1 is written now.
2. **Scope: the block cipher path.** Constructing a `Block` from a 16-, 24-
   or 32-byte key (`New`, `newOutlined`, `newBlock`, `newBlockExpanded`,
   `expandKeyGeneric`, `subw`, `rotw`, `blockExpanded.roundKeysSize`),
   one-block encryption and decryption (`encryptBlock`,
   `decryptBlock`, `encryptBlockGeneric`, `decryptBlockGeneric`,
   `checkGenericIsExpected`, `EncryptBlockInternal`), `Block.BlockSize`,
   and the key-length error (`New` on a key of any other length returns a
   nil `*Block` and `KeySizeError(len(key))`). All three key sizes run in
   plan 1; plan 2 proves AES-256 at least and all three when the proof is
   size-generic at no real cost (the loops are bounded by `c.rounds` and
   `nk`, so it is expected to be). Out of scope: CBC, CTR, GCM (a later
   piece), the assembly, the CAST registration, `KeySizeError.Error`
   (`strconv`), and `Block.Encrypt`/`Block.Decrypt` (see 4).
3. **Fragment growth: a small core plus lowering.** The evaluator gains
   only: the conversion `uint8(x)`/`byte(x)` of a `uint32` (a new Prelude
   conversion rule under A4, probed); a nil pointer value, allowed only as a returned result and
   never dereferenced (a dereference stops the run); and an error value of
   a declared integer type, `KeySizeError(n)`, carrying the type's name and
   its value. Everything else is lowering and grammar: an embedded field is
   the field named by its type (Go's own rule), and a selector not found in
   the struct is resolved through its embedded fields, the place spelled
   out (`c.block.blockExpanded`), ambiguity refused; a three-clause `for`
   that is not the counted loop becomes `init; for cond { body; post }`
   under a block (exact, since the fragment has no `continue`), and a
   condition holding a call becomes `for { calls; if !cond { break }; body;
   post }`; a call with several results may be returned directly; an
   unnamed result list parses; and the loop-bound analysis counts a
   `storeN` of bare variables as rebinding names, not as writing the store
   (as `assign` is counted). Out-of-fragment Go is refused, never
   approximated.
4. **Calls outside the package.** `byteorder.BEUint32` and
   `byteorder.BEPutUint32` are translated from the pinned
   internal/byteorder source and linked as the package `byteorder`, like
   `BEPutUint64`. `Block.Encrypt` and `Block.Decrypt` are not translated:
   `alias.InexactOverlap` compares addresses through `unsafe.Pointer`, which
   the heap-slice model has no counterpart for short of a declared
   built-in, and GCM reaches the cipher through `EncryptBlockInternal`, not
   `Encrypt`. The two methods stay in tools/refusals.tsv with that reason;
   their two length checks and `fips140.RecordNonApproved` (a no-op on the
   functional state, like `RecordApproved`) would be translatable. The
   harness runs what they run after their checks. If they are wanted later,
   `InexactOverlap` is declared on the heap-slice model (same cell and
   path, ranges intersecting, offsets different), counted in
   `DECLARED_COUNT`.
5. **Rules carried over.** Core Lean only; no `bv_decide`, `native_decide`,
   `sorry` or axioms; `ALLOW_NATIVE` empty; every `decide`, `decide +kernel`
   and `kernel_rfl` preceded by a `#guard` of the same claim; each kernel
   check under 4 GB and 60 s; every change to a trusted file under `Go/`
   re-pinned in tools/check-axioms.sh with a history line; declared
   definitions counted in `DECLARED_COUNT` and named by a theorem only if
   listed in `ALLOW_DECLARED_USE`; the plan-2 reference written from FIPS
   197 only.
6. **Known answers from go1.24.7, from inside the package.** `New` with a
   bad key is reachable only inside crypto/internal/fips140/aes
   (crypto/aes checks the length first), so the generator is a test file
   dropped into the package for one run with `-tags purego`, as
   tools/gen-sha512-deps-kat.sh does; it prints ciphertexts, plaintexts,
   the expanded keys (`enc` and `dec`) and the `KeySizeError` values as
   Lean data.
7. **No kernel check of the cipher in plan 1.** Measured (design report):
   `decide +kernel` of one AES-128 block through the scratch translation
   is 14.5 s and 5.61 GB, over the cap, most of it the kernel reducing the
   lowering and the allocation of the 2,600 table constants; with the
   tables and the body as literals one round is 2.47 s and 1.51 GB, but a
   round over free state words is refused by the kernel at once, because a
   table read with a symbolic index is stuck. So plan 1 checks every known
   answer by `#guard` only, and plan 2's kernel checks are the table
   identities and the body pins, not the rounds (below).

## Plan 1: running the block cipher path

### Pinning

- Pin `aes/const.go` in reference/go1.24.7/aes/ with its sha256 in the
  README and a manifest entry sharing AesSrc.lean's `out` (no functions:
  it contributes the tables to the package's declarations). aes.go,
  aes_generic.go and aes_noasm.go are pinned already. internal/byteorder's
  manifest entry gains `BEUint32` and `BEPutUint32` as link functions.
- The generator (tools/gen-aes-kat.sh, tools/kat/zz_aes_kat_gen_test.go)
  refuses any toolchain but go1.24.7 and any source whose sha256 differs
  from its pin, and checks FIPS 197 C.1–C.3 independently.

### Evaluator core (trusted)

- `convVal .uint8 (.u32 x)` and `.byte`: the low byte (Prelude rule
  `u32_to_u8`, A4), probed by tools/goprobe-shift and guarded in
  Tests/Prelude.lean.
- A nil pointer, `GoValue.nilPtr`, from `GoExpr.nilPtr`: lowering writes it
  only where `nil` stands for a result of pointer type; it may be returned
  and compared with `nil`, and a dereference or a store through it stops
  the run (Go's nil-dereference panic). Probe: a Go function returning
  `(nil, err)` and a caller testing `p == nil`.
- An error of a declared integer type, `GoValue.errVal t v`, from
  `GoExpr.errOf t e`: lowering writes it for a conversion to a declared
  type whose underlying type is an integer, where an `error` is wanted;
  `== nil` is false; the value is read back by the harness. Probe: Go's
  `err.(KeySizeError) == KeySizeError(n)`.
- Before either is modelled, the two existing acceptances (the `nil`
  pointer as `errNil`, the typed error as an `int`) are turned into
  refusals with guards, so that no translation ever carries them.

### Grammar and lowering

- `go_typedecl`: an embedded field `T` as the field `T T`; `go_sig`: a
  parenthesized list of unnamed results; `go`: the three-clause `for`
  header in general (init an assignment, a definition or empty; any
  condition; post `i++`, `i--`, `i += k`), the counted loop still parsed as
  `forCount`. Sexp, go-oracle (`asts`) and the rejection corpus follow.
- `lower`: promoted selectors through embedded fields; the general
  three-clause loop as a condition loop under a block, a condition with
  calls lifted into the loop body behind `if !c { break }`; `return f(…)`
  of a multi-result call through a temporary; `storeN` of bare variables
  in `loopBoundSafe` (Analysis.lean); the two refusals above and the two
  modelled forms.
- The normalizer: aes as a program package (`whole`/`link` lists,
  `TYPED_PKGS`), type declarations from every file with whole or link
  functions, const.go's tables in the declarations, a `SCOPE_AES_PATH` for
  the functions outside the Phase 1 set, refusals.tsv updated.

### The harness and known answers

GoFips140Lean/Phase2/AESProg.lean: `aesProg` (the fifteen functions and the
two byteorder functions), `aesGlobals` (the eleven tables), `startState`,
`aesNew key` (the pointer or the error value), `aesEncrypt`, `aesDecrypt`,
`aesEncryptInternal`, `aesBlockSize`, `aesRoundKeys` (the `enc` and `dec`
arrays of a block). Tests/AESKAT.lean: FIPS 197 C.1–C.3; AESAVS-style
varying-plaintext (128) and varying-key (128 + 192 + 256) vectors;
pattern keys and plaintexts for each size; decryption of every ciphertext;
the expanded keys for several keys of each size; bad key lengths 0, 1, 8,
15, 17, 23, 25, 31, 33, 48; `BlockSize`; `EncryptBlockInternal` and
`encryptBlock` on the same block. All by `#guard` (Decision 7).

## Plan 2: proved against FIPS 197

### The reference, `Spec/AES.lean`

Written from FIPS 197 only: the field GF(2^8) with `xtime` and `mul`
(§4.2); `SBox` by the inverse and the affine map (§5.1.1, with a `#guard`
against Figure 7's table transcribed from the standard) and `InvSBox`;
`SubBytes`, `ShiftRows`, `MixColumns`, `AddRoundKey` and their inverses
(§5.1, §5.3); `KeyExpansion` with `Rcon` (§5.2); `Cipher` (§5.1),
`InvCipher` (§5.3) and the Equivalent Inverse Cipher with its modified key
schedule `dw` (§5.3.5); as pure functions over 16-byte blocks and word
lists. `#guard`s check Appendix A's expanded keys, Appendix B's round-by-
round example and Appendix C's three vectors; Tests/AESSpec.lean checks it
against every go1.24.7 known answer (a check only).

### Theorems

1. **Key expansion.** After `New(key)` on a 16-, 24- or 32-byte key, the
   block's `enc[0 .. 4(Nr+1))` are FIPS 197's `KeyExpansion(key)` words
   (big-endian) and `dec` is the Equivalent Inverse Cipher's schedule
   (§5.3.5: round keys reversed, `InvMixColumns` applied to all but the
   first and last). Go's `powx[i/nk-1] << 24` is `Rcon[i/nk]`.
2. **Encrypt equals Cipher.** `encryptBlockGeneric` on any 16-byte block,
   from any block whose `enc` is `KeyExpansion(key)` and `rounds` is `Nr`,
   writes `Cipher(block, key)` to `dst`. Go's table form (`te0`–`te3`,
   `sbox0`) equals `SubBytes`, `ShiftRows`, `MixColumns`, `AddRoundKey` by
   the table lemmas below and one round lemma over free state words.
3. **Decrypt equals InvCipher.** `decryptBlockGeneric` computes the
   Equivalent Inverse Cipher with `td0`–`td3`, `sbox1` and `dec`; FIPS 197
   §5.3.5's equivalence (the EIC with `dw` equals `InvCipher`) is proved in
   the reference, so the theorem is stated against `InvCipher`.
4. **From the harness.** `New(key)` then `Encrypt`/`Decrypt` (as the harness
   calls `encryptBlock`/`decryptBlock` and `EncryptBlockInternal`) gives
   `Cipher`/`InvCipher`; a bad key length gives the nil pointer and
   `KeySizeError(len)`; `Decrypt (Encrypt p) = p` as a corollary.

### How, and the kernel-size estimate

- **Table lemmas by the kernel.** `te0[b] = [2·S[b], S[b], S[b], 3·S[b]]`
  for every byte, `te1`–`te3` its rotations, `td0`–`td3` from `InvSBox` and
  the `InvMixColumns` coefficients 14, 9, 13, 11, `sbox0`/`sbox1` against
  `SBox`/`InvSBox`: each a `decide +kernel` over 256 bytes after a
  `#guard`. Measured: two such identities (te0 from sbox0 and xtime; te1 as
  te0 rotated) in one file, 5.07 s and 2.00 GB including the guards.
- **The rounds by statement lemmas, not the kernel.** A table read with a
  symbolic index is stuck in the kernel (measured: one round over free
  state words, with the tables and the body as literals, is refused at
  once), as the message load was for SHA-512. So each round (38 lowered
  statements: sixteen table reads, four round-key reads, four XOR
  assignments, `k += 4`, the four-way move) is proved by rewriting with
  Compose/Slices.lean's statement lemmas over a symbolic state, plus a
  package-table read lemma (`evalExpr` of `load (idx (deref t) e)` is
  `nth?` of the literal table at the index's value) and the `uint8`
  conversion lemma, giving one generic round lemma; the loop by
  `forCount_pure_eq_foldl_calls` with the bound `c.rounds - 1`; the first
  and last rounds and the byteorder calls likewise. The key expansion's
  three loops (condition loops after lowering, `iterCond_pure_eq`) the
  same way, with the `subw`/`rotw` calls through stubs proved sound once.
  The elaboration cost of a 38-statement rewrite is the plan-2 risk to
  measure first; the fallback is per-statement lemmas, as Sha512Write did.
- **Bodies and state pinned** as literals by `kernel_rfl` (`encryptBlockGenericFn_eq`,
  …) and the canonical state with the eleven tables (`startState_eq`), so no
  later check reduces the translation or the allocation (that reduction is
  what cost 5 GB in the probe).
- **Call depths.** The cipher is reached at one depth from the harness
  (`encryptBlock` → `encryptBlockGeneric`) and the expansion at four
  (`New` → `newOutlined` → `newBlock` → `newBlockExpanded` →
  `expandKeyGeneric`); frame-array places do not occur (no local arrays),
  so the frames can stay symbolic.

### Planted bugs

Each fails a `#guard` before any false check: `Rcon` off by one in the
reference; one S-box entry; the EIC schedule applying `InvMixColumns` to
the last round key too; `ShiftRows` shifting row 2 by 1.

## Testing and the gate

Both plans end with the full gate: `SERIAL_BUILD=1 tools/check-axioms.sh`,
every generator `--check`, `lake test` (Tests modules built one at a time
first), the AST and bodies oracles with go1.24.7, the tamper test, and the
planted-bug scripts.

## Risks

- **Trusted-base growth.** Two value kinds (nil pointer, typed error), one
  conversion rule, one analysis refinement and the lowering forms above;
  each with a probe or a guard, listed in NOTES. The lowering of the
  three-clause loop is new control flow in trusted code; the miniature
  package of tools/goprobe-lowering pins it against go1.24.7.
- **The two existing acceptances** (`nil` as `errNil`, a typed error as
  `int`) are a soundness gap in today's lowering, closed first.
- **Promoted fields.** Resolution through embedded fields must match Go's
  shallowest-depth rule; the oracle checks the parse, the known answers the
  path; ambiguity is refused.
- **Plan 2's elaboration cost** of the round lemma (not kernel memory).
- **go1.24.7 toolchain**: installed at ~/sdk/go1.24.7; the generator refuses
  any other.

## Out of scope

CBC, CTR, GCM (later pieces); `Block.Encrypt`/`Block.Decrypt` (Decision 4);
`KeySizeError.Error`; the CAST self-test and package initialisation; the
assembly; constant-time behaviour; the service indicator.

## Plan 1 status and amendments

Plan 1 is done on branch feat/aes: the fifteen functions of the block cipher
path (`New`, `newOutlined`, `newBlock`, `newBlockExpanded`,
`expandKeyGeneric`, `subw`, `rotw`, `blockExpanded.roundKeysSize`,
`encryptBlock`, `decryptBlock`, `encryptBlockGeneric`,
`decryptBlockGeneric`, `checkGenericIsExpected`, `EncryptBlockInternal`,
`Block.BlockSize`) are translated from the pinned go1.24.7 source and run in
the evaluator, with `byteorder.BEUint32` and `byteorder.BEPutUint32`, for
the three key sizes. They agree with go1.24.7 on 1089 known answers
(FIPS 197 C.1 to C.3, varying plaintext, varying key, pattern keys, the
expanded keys, ten bad key lengths, `BlockSize`, `EncryptBlockInternal`).
The text above is the design; each departure from it is listed here, and
this section wins where they differ.

### Departures from the design

1. **Eleven tables, not nine.** const.go's `powx`, `sbox0`, `sbox1`,
   `te0`–`te3` and `td0`–`td3` are eleven package variables, and
   `aesLinkDecls` has eighteen declarations (these and the seven
   constants). `startState` holds eleven cells, `powx` first, in
   declaration order. The three "nine tables" of the design are corrected
   above; plan 2's `startState_eq` pins eleven.
2. **`Block.Encrypt` and `Block.Decrypt` stay refused**, as Decision 4 has
   it, but not in the way the design says. refusals.tsv holds only lines
   for manifest functions, so both are manifest functions with the line
   `exprStmt`, the construct `Go.lower` reports at their first statement,
   `fips140.RecordNonApproved()`; a generated `#guard` checks it. The real
   reasons are `alias.InexactOverlap` (through `unsafe.Pointer`) and
   `fips140.RecordNonApproved`. They are outside the Phase 1 set, so a
   second scope set, `SCOPE_AES_REFUSED`, accepts them only as refused
   functions. The harness drives `encryptBlock` and `decryptBlock`, the
   `noasm` functions the public methods end in; `aesEncrypt` and
   `aesDecrypt` call those.
3. **Eight files are pinned, not seven.** `Syntax.lean` now carries
   `GoExpr.nilPtr` and `GoExpr.errOf`, which the trusted evaluator
   interprets, so it is in `TRUSTED_SHA256` (like Value.lean), with a
   history line. Prelude, Semantics, Value, Analysis and Lower were
   re-pinned too; Program and Bits are unchanged.
4. **A change outside the design's file list: `appendK`.** The first
   translation of the fifteen functions put every link function's
   `decide +kernel` at about 10.4 s and 4.6 GB, over the 4 GB budget, even
   `rotw`. The cost was the grammar's comma lists (`joinItems` and
   `joinElems`): n-1 left-nested `List.append`s per table, quadratic in n,
   each step through `List.brecOn`. `Go/StmtBuilders.lean` (not a trusted
   file) gained `appendK`, `xs ++ ys` written with `List.rec`, with
   `@[csimp] appendK_eq_append : @appendK = @List.append` proved, so the
   compiled code is unchanged and nothing new is trusted. The parsed trees
   are unchanged (all 320 derived trees identical, and the AST oracle).
   Every AesSrc kernel check now costs at most 6.24 s and 2.76 GB (the
   largest, `decryptBlockGeneric`), against an import baseline of 1.82 s
   and 1.35 GB; before it was 4.6 to 4.8 GB. The whole module AesSrc
   builds in 60 s and 2.88 GB, was 164 s and 4.93 GB. `appendK_eq_append`
   is in the axiom gate's theorem list.
5. **The normalizer.** `TYPED_PKGS` gains `aes`; type declarations are read
   from every file with a `whole` list, or a `link` list without
   `link_with` (the exclusion keeps edwards25519's point files from
   pulling in types that name another package's `Element`); const.go
   contributes its tables through `prog_decls`; `emit_link_fns` writes
   `set_option maxRecDepth 100000 in` before `<pkg>LinkDecls` (the eleven
   tables, 2576 elements, overflowed the default); `SCOPE_AES_PATH` names
   the six functions outside the Phase 1 set (accepted only whole). The
   selftest counts move to 61 files, 364 functions and 249 signatures.
6. **An existing grammar guard flipped.** Tests/GrammarStmt.lean pinned
   `func f() (in int)` as a parse error ("unexpected trailing characters
   (in int)"). The refusal was not about `in`: a head with no parameters
   had no rule for a parenthesized result list at all. The grammar now
   parses parenthesized result lists on such a head (the AES block cipher
   path needs them), so the guard is re-pinned to the parse Go gives (`in`
   is not a Go keyword): one named result `in` of type `int`, with a
   comment recording the old value.

### The two acceptances, and the evaluator

The two acceptances the design names are closed first and everywhere, not
only in result slots: a `nil` where a value of a type other than `error` is
wanted, and an integer-typed value where an `error` is wanted, are refused
(assignments, `var`, composite fields, call arguments, returns). The two
forms that are translated are written only in a result slot: a pointer
result's `nil` is `nilPtr`, and `T(a)` for a declared integer type `T`, in
an `error` slot, is `errOf "T" (conv u a)`. Every route into an error slot
is checked (call arguments, local definitions, assignments, tuple unpacking,
range values, variadic arguments, appends, composite elements); a call whose
callee is missing from the signature table is refused, and so is `append`
onto a slice of unknown element type, the spread form included, and a
package declaration (func, var, const or type) that redeclares a predeclared
identifier. The evaluator gained three things, each probed against
go1.24.7 (darwin/arm64; the platform is in each probe's header):

* `uint8(x)` and `byte(x)` of a `uint32` is the low byte (`u32_to_u8`,
  Prelude A4; tools/goprobe-shift, `check7`). Two existing guards pinned
  the old refusal of exactly this conversion and were re-pinned
  (`uint8(int32)` stays refused).
* `GoValue.nilPtr`: returned, and compared with `nil` for a pointer
  (`p == nil`, `p != nil` lower and evaluate; `nil == nil` is refused as
  not Go); a dereference or a store through it stops the run.
* `GoValue.errVal t v`: `== nil` false, `!= nil` true, read back by the
  harness. The probe is tools/goprobe-nil.

### Lowering forms added

Embedded fields with promoted selectors (shallowest depth wins, two
candidates at one depth refused, promotion through a defined or alias
struct type or through a non-struct type refused, so nothing is skipped);
unnamed result lists; the three-clause `for` lowered as `forCond` under a
block (`continue` refused, a body that declares a name the post statement
reads refused, taking the address of an init-declared variable refused, a
condition with calls lifted into the body behind `if c {} else {break}`);
a returned multi-result call through a temporary; `storeN` with variable
places in `loopBoundSafe`; `nilPtr` and `errOf` in return slots. The
grammar, `Sexp`, go-oracle and the rejection corpus follow; go-oracle
refuses the explicit spelling `T T` of an embedded field. The miniature
packages of tools/goprobe-lowering (`emb`) pin the loop forms against
go1.24.7.

### Over-refusals that remain

* The evaluator never compares two typed errors (Go compares errors of one
  dynamic type by value); a comparison other than with the nil error stops.
* `nil` against an operand of unknown type lowers and stops at run time,
  never a wrong value.
* Appends to struct-field slices are refused until the field's element
  type is known to lowering.
* Methods are ignored by the promotion search; no pinned source has a
  selector that is a method where a field is read.

### Kernel probes, as measured

A whole AES-128 block (FIPS 197 C.1) by `decide +kernel` through the
program: 14.5 s and 5.61 GB, over the cap (the kernel redoes the translation
and the allocation of the eleven tables, not the cipher). One concrete round
with tables and body as literals: 2.47 s and 1.51 GB. One round over free
words: stuck in the kernel. The two 256-byte table identities by
`decide +kernel`: 5.07 s and 2.00 GB. So **no cipher is kernel-checked in
plan 1**: the known answers are `#guard`s. Plan 2 pins bodies and the state
as literals, proves the rounds by statement lemmas (the fallback the design
names, as the SHA-512 write was), and keeps the table identities as
`decide +kernel`, each preceded by a `#guard` of the same claim. If
`aesLinkPkg` or the globals are reduced inside a further kernel check, each
costs about 1.2 GB and 3.5 s above the baseline, even with `appendK`.

### Harness

`aesFuel = 7` (`New` needs 6; with 5 the run stops with `outOfFuel`).
`State.globals` lists names most recent first (`td3` .. `powx`). The block
layout `aesRoundKeys` reads is `block.blockExpanded.enc` and `.dec`.
`aesBlockSize` builds its own 16-byte-key block.

### Probe platform

go1.24.7 is installed only as darwin/arm64 here, so every probe records that
platform. The values probed (a `uint32` truncated to `uint8`, a nil
pointer, a typed error) do not depend on it; plan 2's CI should re-run
check7 and the nil probe on linux/amd64 before it relies on them.

### Parked for plan 2 or later

Methods in the promotion search; `T T` as a spelling in Lean-written tests;
Syntax.lean's constructors are now trusted by pin but still defined in an
untrusted-looking file; the Prelude header's platform sentence about
check5 and check6 (run on go1.24.13).

## Plan 2 status and amendments

Plan 2 is done on branch feat/aes-proofs (the proof plan is
docs/design/plans/2026-11-10-phase2-aes-proofs.md). The translated block
cipher path is proved equal to the reference of Spec/AES.lean, written
from FIPS 197 alone, for the three key sizes:

1. **Key expansion** (theorem 1): `expandKeyGeneric_fips` from any state;
   `new_ok` for `New`; from the harness `aesNew_ok`: `enc` is
   `KeyExpansion(key)` packed big-endian, `dec` the Equivalent Inverse
   Cipher's schedule with its round-key sets reversed (`revKeys`), zeros
   above `4(Nr+1)`.
2. **Encrypt equals Cipher** (theorem 2): `encryptBlockGeneric_eq`,
   `encryptBlock_eq`, `encryptBlockInternal_eq` (table form `encRef`) and
   `encryptBlock_cipher`, `encryptBlockInternal_cipher` (FIPS 197's
   `cipher`), from any state.
3. **Decrypt equals InvCipher** (theorem 3): `decryptBlockGeneric_eq`,
   `decryptBlock_eq`, `decRef_invCipher`, `decryptBlockGeneric_invCipher`,
   `decryptBlock_invCipher`, through `eqInvCipher_dwOf` (§5.3.5) in the
   reference.
4. **From the harness** (theorem 4): `aesEncrypt_ok`,
   `aesEncryptInternal_ok`, `aesDecrypt_ok`, `aesNew_encrypt`,
   `aesNew_encryptInternal`, `aesNew_decrypt`, `aes_roundTrip` and
   `aesNew_roundTrip` (`Decrypt (Encrypt p) = p`, through
   `invCipher_cipher`), `aesNew_bad` (the nil pointer and
   `KeySizeError(len)`), `aesBlockSize_ok`, and the short-source stops
   `aesEncrypt_short`, `aesEncryptInternal_short`, `aesDecrypt_short`.

The library gained 491 theorems (2792 in all, 118 in `Tests/`); no trusted
file changed, `DECLARED_COUNT` is 2 and `ALLOW_DECLARED_USE` unchanged.
NOTES.md, "AES proved against FIPS 197", has the theorems with their
hypotheses, the kernel checks and their cost, the module builds and the
planted bugs. The final gate ran the generator checks, the library build,
the AES Tests modules, `lake test`, `SERIAL_BUILD=1 tools/check-axioms.sh`
and tools/aes-mutations.sh; it did not run `normalize-go.py --selftest`,
the `oracle-check.sh` modes or the other planted-bug scripts, because the
branch changed no Go source, normalizer, lowering, trusted file or
Phase1/Phase2 module (CI runs those). The text above is the design; this
section wins where they differ.

### Amendments made by the proof plan

1. Theorems 2 and 3 are stated for any 60 round-key words and any `Nr`
   with `2 ≤ Nr ≤ 14`, against Go-shaped references `encRef`/`decRef`;
   `Cipher`/`InvCipher` enter when the words are `KeyExpansion(key)`. Go's
   last round reads `t0`–`t3`, which hold the state only after a middle
   round, so `Nr = 1` is excluded (a guard shows Go encrypts zeros there).
2. Theorem 1: `enc[4(Nr+1)..]` and `dec[4(Nr+1)..]` are not written; they
   are zero after `New` because the block is fresh. `dec` is the EIC
   schedule with its round-key sets in reverse order (`revKeys`).
3. A bad key length leaves a zero `Block` in a fresh heap cell (`New`
   allocates `&Block{}` before `newOutlined` tests the length), and the
   theorem needs `len < 2^63` (`len` is an `int`).
4. No stubs: call lemmas for `subw`, `rotw`, `roundKeysSize`,
   `byteorder.BEUint32` and `byteorder.BEPutUint32`, from any state.
5. Not `iterCond_pure_eq` for all three key-expansion loops: the second,
   `for ; i < c.roundKeysSize(); i++`, lowers to a loop whose condition is
   always true and which ends by `break`; it has its own lemmas
   (Compose/LoopBreak.lean).
6. The globals hypothesis is the invariant `TablesOK`, and `startState_eq`
   pins a state written with generated table literals
   (tools/gen-aes-tables.py from the pinned const.go).
7. The block-level theorems take the block at any heap pointer `.hptr cb q`
   and the slices at any cell, path and offset with `len ≥ 16`; the harness
   theorems are for 16-byte sources.
8. `Decrypt (Encrypt p) = p` needs `InvCipher ∘ Cipher = id` in the
   reference (the linearity of `MixColumns` over XOR and `InvMixColumns ∘
   MixColumns = id`), proved beside the EIC equivalence (Spec/AESInv.lean).
9. The planted S-box bug is a one-entry override of the computed reference
   S-box (the reference has no S-box table to edit).

### Further departures, found while proving

1. **No `DecryptBlockInternal`.** go1.24.7's aes.go has
   `EncryptBlockInternal` only (for GCM). Decryption has two entry points,
   `decryptBlockGeneric` and `decryptBlock`, and its theorems and stops are
   stated there.
2. **The bounds panics are theorems.** `src[15]` and `dst[15]` are proved
   as stop theorems (`*_short_src`, `*_short_dst` at each entry): a slice
   shorter than 16 bytes ends the call in `.error .typeError`, the
   evaluator's form of the index panic, with nothing written. The source
   check comes before any round; the destination check comes after the
   last round and the final key, so the short-destination theorems run the
   cipher and keep its hypotheses. The harness always allocates a 16-byte
   destination, so only the short-source stops are restated there.
3. **Decision 4 stands.** `Block.Encrypt` and `Block.Decrypt` stay
   refused; their own length and overlap checks (`alias.InexactOverlap`)
   and `RecordNonApproved` are out of scope, and no theorem is about them.
4. **The loops of the key expansion** use existential loop lemmas indexed
   by the iteration (`forCond_pure_idx`, `forCond_break_idx`,
   `forCount_exists_idx`): the heap after a write exists only through
   `modP`, so no state function `f` can be written for the fold lemmas.
   The round loops use an indexed fold (`forCount_pure_eq_foldl_calls_idx`)
   whose step is constant in the state. A loop inside a called function
   runs with `defaultLoopFuel` (2^32).
5. **Rounds as whole lemmas.** The measurement the proof plan asked for
   first found a whole 38-statement middle round at about 1.2 s and 0.07 GB
   above its file's baseline, with the state in normal form (`mkSt`), so
   each round is one lemma and the last round with its stores another. The
   statement chains are generated by tools/gen-aes-round.py (blocks between
   GENERATED markers in Gate/AesRound.lean and Gate/AesCipher.lean), whose
   `--check` runs in CI beside gen-aes-tables.py's.
6. **The word algebra without large case splits.** `xtime_xor` is proved
   from `UInt8.shiftLeft_xor` and a split on the top bit (the 65536-case
   check measured 16.2 s and 3.12 GB); `InvMixColumns ∘ MixColumns` uses
   four 256-case identities, one per offset of the circulant matrices,
   instead of sixteen; the `Int64` table of small integers is four 16-row
   kernel checks (the whole table peaked at 3.90 GB).
7. **Four end-to-end corollaries**, `aesNew_encrypt`,
   `aesNew_encryptInternal`, `aesNew_decrypt` and `aesNew_roundTrip`, state
   `New` then encryption, decryption, or encryption followed by decryption,
   from the real start state in one statement.
8. **FIPS 197 numbering** follows the 2023 update (upd1); the example
   vectors of Appendix C and C.1's equivalent-inverse schedule come from
   the 2001 text, since upd1 moved them to NIST's example-values page.

### Carried forward

* **For GCM.** `aes_encrypt_decrypt_seq` is a demonstration of two calls
  in a row from the harness. GCM calls `EncryptBlockInternal` repeatedly,
  often in place, with the `Block` at a struct-field path. The frame lemma
  (`encryptBlock_frame`) covers only a destination in a different cell
  from the block, and the cipher lemmas take heap slices only (no
  frame-local arrays): GCM needs the in-place / struct-path frame variant,
  and frame-array lemmas if its buffers are locals.
* **The harness's source length.** The harness theorems take
  `src.length = 16` exactly; Go accepts a longer source and reads its first
  16 bytes. The function-level theorems cover any length of at least 16,
  so only the harness statements are narrower.
* **The linux/amd64 re-run** of the `uint8(uint32)` and nil/typed-error
  probes stays parked while go1.24.7 is installed only as darwin/arm64; the
  proofs rest on the evaluator's definitions, not on the probes.
* Parked from plan 1 and unchanged: methods in the promotion search; `T T`
  as a spelling in Lean-written tests; Syntax.lean's constructors trusted
  by pin in an untrusted-looking file; the Prelude header's platform
  sentence about check5 and check6.
