# AES, plan 1: running the block cipher path

> Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** go1.24.7's AES block cipher path under `purego` (`New`, `newOutlined`, `newBlock`, `newBlockExpanded`, `expandKeyGeneric`, `subw`, `rotw`, `blockExpanded.roundKeysSize`, `encryptBlock`, `decryptBlock`, `encryptBlockGeneric`, `decryptBlockGeneric`, `checkGenericIsExpected`, `EncryptBlockInternal`, `Block.BlockSize`) translates from pinned source, runs in the evaluator for all three key sizes, returns the key-length error on every other length, and agrees with go1.24.7's known answers.

**Architecture:** Pin const.go (the eleven tables: powx, sbox0, sbox1, te0–te3, td0–td3) and the two byteorder functions; close two lowering acceptances that are not Go (`nil` as the nil error, a typed error as an `int`); add to the evaluator the `uint8` of a `uint32`, a nil pointer value and an error value of a declared integer type, each probed against go1.24.7; teach the grammar embedded fields, unnamed result lists and the general three-clause `for`, and `lower` promoted selectors, the three-clause loop as a condition loop, a returned multi-result call and the loop-bound rule for `storeN`; make aes a program package in the normalizer; translate the fifteen functions and check them against known answers generated inside the package.

**Tech Stack:** Lean 4.35.0 core, DSLean (vendored), Python 3 normalizer, Go (go1.24.7 at ~/sdk/go1.24.7 for known answers, probes and the bodies oracle; any Go for the AST oracle).

**Spec:** docs/design/specs/2026-11-06-phase2-aes-design.md

**Commands.** Every step runs from the worktree root `/Users/thomasreynolds/go-fips140-lean/.work/worktrees/aes`; "build `M`" means `/tmp/wd.sh /tmp/<name>.log zsh -c 'cd /Users/thomasreynolds/go-fips140-lean/.work/worktrees/aes && lake build <M>'`, and "passes" means the log ends in `EXIT 0` with no `error` line. Go probes run with `GOTOOLCHAIN=local ~/sdk/go1.24.7/bin/go`.

## Global Constraints

- Lean 4.35.0, core only, no Mathlib.
- Kernel-only proofs: no bv_decide, native_decide, sorry, axioms; ALLOW_NATIVE stays empty.
- Every decide, decide +kernel and kernel_rfl is preceded by a concrete #guard of the same claim.
- Never put Element.Invert, table FromP3, or Sqrt/SqrtCandidate under decide +kernel.
- Each new kernel check stays under 4 GB and 60 s.
- Every lake/lean run goes through `/tmp/wd.sh LOG zsh -c '…'` (16 GB / 20 min watchdog; 45 min for check-axioms; WD_SECS overrides; /tmp/wd6.sh is the 6 GB variant). One job at a time, never -j. Build modules by name; build Tests modules one at a time before `lake test`. Never run a deliberately false check without `lake env lean -M 6000`; the watchdog, not -M, is the memory cap relied on.
- Every change to a trusted Go/ file (Prelude, Semantics, Value, Bits, Analysis, Program, Lower) re-pins TRUSTED_SHA256 in tools/check-axioms.sh with a history line.
- Out-of-fragment Go is refused, never approximated. Pinned Go source is go1.24.7 only (~/sdk/go1.24.7); never the machine's go1.24.13 or go1.27.3.
- Tracked files and commit messages follow the wording rules for files shared with co-workers; no commit trailers.
- The plan-2 reference is written from FIPS 197 only, never from the Go source.
- Declared (hand-written) definitions are counted in DECLARED_COUNT; a theorem may name one only if listed in ALLOW_DECLARED_USE.
- No existing statement, guard or known answer changes; every derived `GoFunc` outside aes and byteorder keeps its tree (fingerprint before and after, as the SHA-512 run did).

## Review Focus

1. **The key-length error.** `New` on a key of length 0, 1, 8, 15, 17, 23, 25, 31, 33 or 48 returns the nil pointer and `KeySizeError(len)`, and on 16, 24, 32 a block; the two old acceptances (`nil` as `errNil`, the typed error as an `int`) are refused — pinned by Task 4's refusal guards and Task 7's known answers.
2. **The AES-256 branch of the key expansion** (`nk > 6 && i%nk == 4`, `subw` without `rotw`) — pinned by Task 7's AES-256 expanded keys and ciphertexts, which a wrong branch fails.
3. **The decryption schedule's boundaries** (`i > 0 && i+4 < n`: the first and last round-key sets are copied, the others pass through `td0..td3[sbox0[…]]`) and the last round's key index `k` — pinned by Task 7's `dec` arrays and decryptions for all three sizes.
4. **`uint8(x)` of a `uint32` is the low byte**, with and without a shift (`uint8(s0>>24)`, `uint8(s3)`) — pinned by Task 2's go1.24.7 probe and Tests/Prelude.lean guards.
5. **The three-clause loop lowering**: the condition is tested before each iteration, the post statement runs after the body, a loop variable declared outside keeps its final value (`i == nk` after the first loop of `expandKeyGeneric` starts the second), and a condition with a call re-evaluates the call every iteration — pinned by Task 3's miniature package in tools/goprobe-lowering run under go1.24.7 and by Task 7's expanded keys.

---

### Task 1: Pin const.go and the byteorder functions; the known-answer generator

**Files:**
- Create: `reference/go1.24.7/aes/const.go`, `tools/gen-aes-kat.sh`, `tools/kat/zz_aes_kat_gen_test.go`
- Modify: `reference/go1.24.7/README.md` (sha256 of const.go; the note on fips140deps/byteorder's `BEUint32`/`BEPutUint32`), `tools/manifest.toml` (const.go with AesSrc.lean's `out` and no functions; internal/byteorder `link` gains `BEUint32`, `BEPutUint32` with prefixes `byteorderBEUint32`, `byteorderBEPutUint32`)

**Interfaces:**
- Produces: `tools/gen-aes-kat.sh [--check]` dropping the test file into the go1.24.7 GOROOT's crypto/internal/fips140/aes for one run with `-tags purego` (as tools/gen-sha512-deps-kat.sh does), refusing any other toolchain or any pinned file whose sha256 differs, and writing Tests/AESKAT.lean's table (record type `AesVector`: key size, kind, hex key, hex plaintext, hex ciphertext, or the `enc`/`dec` words, or the bad length and `int(err.(KeySizeError))`). Vectors: FIPS 197 C.1–C.3; AESAVS-style varying plaintext (128, zero key, each size) and varying key (128 + 192 + 256, zero plaintext); 32 pattern vectors per size (`patternByte` keys and plaintexts); the expanded keys of C.1–C.3 and four pattern keys per size; bad lengths 0, 1, 8, 15, 17, 23, 25, 31, 33, 48; `BlockSize`; `EncryptBlockInternal` against `Encrypt` on four blocks. The script checks C.1–C.3's ciphertexts against the standard's values by itself.

- [ ] **Step 1:** Copy const.go from ~/sdk/go1.24.7, record its sha256 in the README, add the manifest entries; `python3 tools/normalize-go.py --check` still passes (const.go contributes nothing until aes has whole functions).
- [ ] **Step 2:** Write the generator and the script; run it; the table has the vector counts above and C.1 is `69c4e0d86a7b0430d8cdb78070b4c55a`.
- [ ] **Step 3:** Commit: `git commit -m "Pin go1.24.7 AES constants; AES known-answer generator"`

### Task 2: Evaluator — `uint8` of a `uint32`

**Files:**
- Modify: `GoFips140Lean/Go/Prelude.lean` (rule `u32_to_u8`, A4), `GoFips140Lean/Go/Semantics.lean` (`convVal` cases `.byte, .u32` and `.uint8, .u32`), `tools/goprobe-shift/main.go` (the new cases), `Tests/Prelude.lean`, `tools/check-axioms.sh` (re-pins)

**Interfaces:**
- Produces: `Go.u32_to_u8 : uint32 → uint8`, the low byte; `convVal .uint8 (.u32 x) = some (.u8 (u32_to_u8 x))` and the same for `.byte`.

- [ ] **Step 1 (test):** guards `u32_to_u8 0x00102030 = 0x30`, `u32_to_u8 0xffffffff = 0xff`, `u32_to_u8 0x100 = 0`, and `evalExpr` of `conv .uint8 (bin shr (lit-typed u32) 24)` giving the top byte; expected: unknown identifier / `none`.
- [ ] **Step 2 (probe):** goprobe-shift prints `uint8(x)` and `byte(x >> 24)` for the same words under go1.24.7; the guards' values are the probe's.
- [ ] **Step 3 (implement):** the rule, the cases, the probe's "Last run" line; re-pin Prelude and Semantics.
- [ ] **Step 4 (run):** build `GoFips140Lean.Go.Semantics`, then `Tests.Prelude` and every module importing Semantics one at a time; existing guards unchanged.
- [ ] **Step 5 (commit):** `git commit -m "Evaluator: uint8 of a uint32"`

### Task 3: Grammar and lowering — embedded fields, unnamed results, the three-clause `for`, returned multi-result calls, the loop-bound rule

**Files:**
- Modify: `GoFips140Lean/Go/Grammar.lean` (`go_typedecl`: an embedded field; `go_sig`: a parenthesized unnamed result list; `go`: the general three-clause header), `GoFips140Lean/Go/Surface.lean`, `GoFips140Lean/Go/StmtBuilders.lean` (`mkForCount` keeps the counted loop, anything else a new `SStmt.forThree init cond post body`), `GoFips140Lean/Go/Sexp.lean`, `tools/go-oracle` (asts: embedded field as the field named by its type, unnamed results, `forThree`), `tools/oracle-fixtures/asts-fixtures.json`, `GoFips140Lean/Go/Lower.lean`, `GoFips140Lean/Go/Analysis.lean` (`writesStore` of a `storeN` whose places are all `.var` is `false`), `tools/goprobe-lowering/main.go` and `Tests/Lower.lean` (namespace for the miniature package), `Tests/GrammarStmt.lean`, `Tests/Rejection.lean`, `tools/check-axioms.sh`

**Interfaces:**
- Produces: `lower` resolves a selector or `&x.f` not found in `x`'s struct through its embedded fields at the shallowest depth (the place spelled out, `c.block.blockExpanded`; two candidates at one depth refused); lowers `for init; c; post { body }` to `init` then `forCond c (body ++ [post])` inside a block (`ifElse (boolLit true) […] []`, so `init`'s names are gone after the loop while an outer variable assigned by `init` keeps its final value), a condition with a call to `forCond true [lifted calls, ifElse (not c) [brk] [], body, post]`; `return f(…)` of a multi-result `f` through a temporary; `loopBoundSafe` accepts `for r := 0; r < c.rounds-1; r++` over a body that assigns only bare variables.

- [ ] **Step 1 (test):** guards and AST-oracle fixtures: `type A struct { B }`, `func f() (*T, error)`, `for i = 0; i < n; i++`, `for ; i < n; i++`, `for i := 0; i < n; i += 4`, `for i := 0; i < g(); i++`; rejection entries for `continue` inside a three-clause loop, an embedded pointer field `*B`, a field tag; in tools/goprobe-lowering a miniature package with two embedded levels, the four loop shapes (the second loop continuing from the first's `i`, a call in a condition that changes value), `return pair()`, and a counted loop bounded by a field whose body ends in a four-way assignment, with its go1.24.7 output pasted into Tests/Lower.lean; the lowered run must equal every printed value.
- [ ] **Step 2 (run, red):** build `Tests.Lower`; the new guards fail (parse errors or refusals).
- [ ] **Step 3 (implement):** grammar, surface, s-expression, oracle, lowering, analysis; re-pin Lower and Analysis; `tools/oracle-check.sh asts` and `mutation-asts` pass; `normalize-go.py --check`, `--selftest`, `--check-scope tools/phase1-set.tsv` pass; every derived tree outside aes keeps its fingerprint.
- [ ] **Step 4 (run):** build the modules that import Lower one at a time, then `Tests.Lower`, `Tests.GrammarStmt`, `Tests.Rejection`.
- [ ] **Step 5 (commit):** `git commit -m "Grammar and lowering: embedded fields, unnamed result lists, three-clause loops as condition loops, returned multi-result calls"`

### Task 4: Evaluator and lowering — the nil pointer and the typed error

**Files:**
- Modify: `GoFips140Lean/Go/Value.lean` (`GoValue.nilPtr`, `GoValue.errVal (t : String) (v : GoValue)`, `eqDec`), `GoFips140Lean/Go/Syntax.lean` (`GoExpr.nilPtr`, `GoExpr.errOf (t : String) (e : GoExpr)`, `eqDec`), `GoFips140Lean/Go/Semantics.lean` (evaluation; `==`/`!=` against `errNil` and `nilPtr`; a dereference or store through `nilPtr` is `none`), `GoFips140Lean/Go/Analysis.lean` (the new constructors in every analysis), `GoFips140Lean/Go/Lower.lean` (refusals first, then the two forms), `GoFips140Lean/Go/Sexp.lean` if the s-expression prints lowered trees, `Tests/SemanticsStmt.lean`, `Tests/Lower.lean`, `tools/goprobe-control` or a new `tools/goprobe-nil`, `tools/check-axioms.sh`

**Interfaces:**
- Produces: in `lower`, `nil` where a result of pointer type is wanted is `.nilPtr`, and `T(e)` with `T` a declared type whose underlying type is an integer, where an `error` is wanted, is `.errOf "T" (.conv U e)`; `nil` and such a conversion anywhere else that today becomes `errNil` or a plain conversion is refused by name. In the evaluator, `.nilPtr` and `.errVal t v` are values that a `ret` may carry and `==`/`!=` may compare; `resolvePlace` on `.deref` of `.nilPtr` is `none`.

- [ ] **Step 1 (test, refusals):** guards that `lowerProgFn` on a miniature package refuses `return nil, 7` for `(*T, error)`-style results (before this task it gives `errNil`), and `return nil, E(len(key))` with `type E int` (before: `conv .int`); these guards must FAIL now (the acceptances are the bug).
- [ ] **Step 2 (implement the refusals):** result slots are checked against the result types; the two guards pass; re-pin Lower; build the modules that import Lower one at a time (no derived tree changes: fingerprint).
- [ ] **Step 3 (test, the values):** guards running a miniature function `f(n int) (*T, error) { if n == 0 { return nil, E(n) }; return new(T), nil }` through the evaluator: `f(5)` gives `.strct [("%r0", .nilPtr), ("%r1", .errVal "E" (.i64 5))]`, `f(1)` a heap pointer and `.err none`; a dereference of the returned nil stops with `.error .typeError`; `errVal == errNil` is `false`.
- [ ] **Step 4 (probe):** a Go program printing the same calls under go1.24.7 (`p == nil`, `err.(E) == E(5)`, the panic on `*p`).
- [ ] **Step 5 (implement):** the constructors, evaluation, lowering; re-pin Value, Syntax, Semantics, Analysis, Lower; build dependents one at a time.
- [ ] **Step 6 (commit):** `git commit -m "Evaluator and lowering: a nil pointer result and an error of a declared integer type; nil and typed conversions refused elsewhere"`

### Task 5: The normalizer — aes as a program package

**Files:**
- Modify: `tools/normalize-go.py` (`TYPED_PKGS` gains aes; type declarations from every file with whole or link functions; `SCOPE_AES_PATH` for `New`, `newOutlined`, `newBlockExpanded`, `encryptBlockGeneric`, `decryptBlockGeneric`, `expandKeyGeneric`; a file with `out` and no functions contributes its declarations), `tools/manifest.toml` (aes.go: `whole = ["Block.BlockSize"]`, `link = ["blockExpanded.roundKeysSize", "New", "newOutlined", "newBlockExpanded", "EncryptBlockInternal"]`; aes_generic.go: `link = ["encryptBlockGeneric", "decryptBlockGeneric", "subw", "rotw", "expandKeyGeneric"]`; aes_noasm.go: `link = ["newBlock", "encryptBlock", "decryptBlock", "checkGenericIsExpected"]`; `link_imports = ["byteorder"]`; function entries with prefixes `new`, `newOutlined`, `newBlockExpanded`, `encryptBlockGeneric`, `decryptBlockGeneric`, `expandKeyGeneric`), `tools/refusals.tsv` (the five aes.go/aes_noasm.go lines removed; `Block.Encrypt` and `Block.Decrypt` added with the reason `alias.InexactOverlap`, `fips140.RecordNonApproved`), `tools/phase1-set.tsv` only if the inventory changes, `GoFips140Lean/Phase1/AesSrc.lean` and `GoFips140Lean/Phase1/ByteorderSrc.lean` (regenerated), `GoFips140Lean/Generated/AstTable.lean`

**Interfaces:**
- Produces: `Go.Phase1.Aes.Src.aesTypes` with the four declarations (`block` included), `aesLinkDecls` with the seven constants and the eleven tables, `aesLinkPkg`, and `<prefix>Fn` for the fifteen functions, each `loweredProgFn … (by decide +kernel)`; `Go.Phase1.Byteorder.byteorderBEUint32Fn`, `byteorderBEPutUint32Fn`.

- [ ] **Step 1 (test):** `python3 tools/normalize-go.py --emit`; build `GoFips140Lean.Phase1.ByteorderSrc` then `GoFips140Lean.Phase1.AesSrc`: every `<prefix>Fn` elaborates (a refusal fails here, at the function named).
- [ ] **Step 2 (run):** `--check`, `--selftest`, `--check-scope tools/phase1-set.tsv`; `tools/oracle-check.sh asts`, `mutation-asts`, `bodies ~/sdk/go1.24.7`, `mutation-bodies ~/sdk/go1.24.7` pass; the fingerprint of every derived tree outside aes and byteorder is unchanged.
- [ ] **Step 3 (commit):** `git commit -m "AES block cipher path translated whole from go1.24.7; BEUint32 and BEPutUint32 from source"`

### Task 6: The harness

**Files:**
- Create: `GoFips140Lean/Phase2/AESProg.lean`
- Modify: `GoFips140Lean.lean` (import)

**Interfaces:**
- Produces, in `namespace Go.Phase2.AES`: `aesProg : Program` (the fifteen functions under their `Go.Program` keys, then `byteorder.BEUint32`, `byteorder.BEPutUint32` through `linkFuncs`); `aesGlobals := aesLinkGlobals` (the eleven tables: powx, sbox0, sbox1, te0–te3, td0–td3); `startState : Option State` (`allocGlobals`, as `runProgWith` does); `aesFuel : Nat := 7` (`New` → `newOutlined` → `newBlock` → `newBlockExpanded` → `expandKeyGeneric` → `subw`, plus the harness and one spare); `aesNew (key : List UInt8) : Option (NewResult × State)` with `inductive NewResult | block (p : GoValue) | keySize (n : Int64)` read off the result struct (`%r0`, `%r1`); `aesEncrypt`, `aesDecrypt`, `aesEncryptInternal (b : GoValue) (src : List UInt8) (st : State) : Option (List UInt8)` (`src` and a zeroed `dst` in fresh heap cells, the 16 bytes of `dst` read back); `aesBlockSize`; `aesRoundKeys (b : GoValue) (st : State) : Option (List UInt32 × List UInt32)` (the `enc` and `dec` arrays of the block's cell); `hexOf`.

- [ ] **Step 1 (test):** guards: the canonical state holds the eleven tables in cells 0–10 in declaration order (`powx` first, `te0[0] = 0xc66363a5`); `aesNew` on FIPS 197 C.1's key then `aesEncrypt` gives `69c4e0d86a7b0430d8cdb78070b4c55a` and `aesDecrypt` of it the plaintext; C.2 and C.3 likewise; `aesNew` on 15 bytes gives `.keySize 15`; `aesBlockSize = 16`; `aesEncryptInternal` equals `aesEncrypt`; the call fuel: 6 levels are enough for `New` and 5 are not (`outOfFuel`).
- [ ] **Step 2 (run):** build `GoFips140Lean.Phase2.AESProg`; the guards pass.
- [ ] **Step 3 (commit):** `git commit -m "AES: the block cipher path as one program with a harness"`

### Task 7: Known answers

**Files:**
- Create: `Tests/AESKAT.lean` (the generator's table between BEGIN/END markers, one `#guard` per 64-vector block; focus guards for Review Focus 1–3)
- Modify: `tools/check-axioms.sh` if the gate lists Tests modules, `lakefile.toml` if Tests modules are listed

- [ ] **Step 1 (test):** `tools/gen-aes-kat.sh` writes the table; the file's guards run against a `aesProg` with `encryptBlockGeneric` replaced by `decryptBlockGeneric` in a scratch copy and fail (the vectors are live).
- [ ] **Step 2 (run):** build `Tests.AESKAT`: every vector passes — ciphertexts, decryptions, expanded `enc` and `dec` keys for all three sizes, every bad length as `.keySize n`, `BlockSize`, `EncryptBlockInternal`; `tools/gen-aes-kat.sh --check` reproduces the table byte for byte; record the module's build time.
- [ ] **Step 3 (commit):** `git commit -m "AES block cipher path checked against go1.24.7 known answers for all three key sizes"`

### Task 8: Planted bugs, documentation, full gate

**Files:**
- Create: `tools/aes-mutations.sh` (a copy of the repository per bug, as tools/sha512-mutations.sh does)
- Modify: `NOTES.md` (a section "The AES block cipher path, translated and run": the call path, the eight refusals found and what closed each, the two lowering acceptances closed, the evaluator's three additions with their probes, the lowering forms, the harness, the known answers, the measured kernel probes and why no cipher is kernel-checked, the planted bugs, the gate), `README.md` (status), `docs/design/specs/2026-11-06-phase2-aes-design.md` ("Plan 1 status and amendments")

- [ ] **Step 1 (test):** the planted bugs, each caught by a failing `#guard` only: `rcon-index` (in the copy's aes_generic.go, `powx[i/nk-1]` becomes `powx[i/nk]`, re-normalized), caught by every expanded key and ciphertext; `dec-boundary` (`i+4 < n` becomes `i+4 <= n`), caught by the `dec` arrays and every decryption; `td-swap` (`td1[uint8(s3>>16)]` and `td3[uint8(s1)]` exchange their operands in the copy's decryption), caught by every decryption; `u8-conv` (Prelude's `u32_to_u8` takes the second byte), caught by every encryption and the Prelude guards; `post-first` (Lower.lean runs the three-clause loop's post statement before its body), caught by the expanded keys and Tests/Lower.lean; `promoted-depth` (Lower.lean resolves a promoted field one level short), caught at elaboration of AesSrc.lean, which the script counts as caught only if every error is a refusal of the named functions.
- [ ] **Step 2 (run):** `WD_SECS=5400 /tmp/wd.sh /tmp/aes-mut.log zsh -c '… tools/aes-mutations.sh'`: the unchanged copy passes, every bug is caught, exit 0; the peak of each run recorded.
- [ ] **Step 3 (docs):** NOTES, README, the spec's status and amendments (every departure from the spec, including any further lowering form the path needed).
- [ ] **Step 4 (gate):** from the warm cache, each through the watchdog: `SERIAL_BUILD=1 tools/check-axioms.sh`; `normalize-go.py --check`, `--selftest`, `--check-scope tools/phase1-set.tsv`; every generator `--check` (`gen-aes-kat.sh --check` among them); `tools/oracle-check.sh asts`, `mutation-asts`, `bodies ~/sdk/go1.24.7`, `mutation-bodies ~/sdk/go1.24.7`; every Tests module built by name, then `lake test`; every mutation script exits 0.
- [ ] **Step 5 (commit):** `git commit -m "AES run: planted bugs, NOTES and spec status"`
