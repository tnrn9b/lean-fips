# Phase 0: Foundations Implementation Plan

> Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Make the derivation pipeline manifest-driven and checked from outside by a `go/parser` oracle, answer the three grammar questions Decision 1 rests on, and make the trusted-surface and policy changes Phase 1 needs.

**Architecture:** The derivation path (pinned Go → `normalize-go.py` → `<Pkg>Src.lean` → DSLean grammar → `<name>Ast` → derived definitions) is unchanged. A manifest replaces the normalizer's constants, a tokenizer replaces its brace matcher, and a Go oracle checks body bytes and ASTs independently in CI. Grammar work happens only on throwaway `spike/` branches.

**Tech Stack:** Lean 4.35.0 (Lake, core only), Python 3.11+ (`tomllib`), Go 1.24.7 (`go/parser`, CI and container only), bash 3.2+.

**Spec:** `docs/design/specs/2026-10-29-phase0-foundations-design.md`

## Global Constraints

- Lean 4.35.0; Mathlib-free.
- Version of record is go1.24.7; the target is its `purego` build for linux/amd64.
- Pins: `constant_time.go` `2ff54c8bc9a2c9279df784a255a64d32d298c16d714deedd0457726487fa7aed`; `xor.go` `7ee3aa840d46884e788f1fa42fc9d276dd8272fc44f9df3f57bf6467291f13c0`.
- `Go/Prelude.lean` and `Go/Semantics.lean` change only through the sha-pin ceremony in `tools/check-axioms.sh`. Only Task 8 changes `Prelude.lean`; nothing in Phase 0 changes `Semantics.lean`.
- `tools/check-axioms.sh` passes after every task: every theorem listed, every footprint inside `ALLOW_AXIOMS` or listed in `ALLOW_NATIVE`. `ALLOW_NATIVE` stays empty in Phase 0.
- Go's toolchain never produces a derived definition. It appears only as a CI and local test oracle.
- No grammar change is kept: grammar work happens only on `spike/` branches, which are never merged.
- Refuse loudly: no code path skips a function and continues.
- Functional correctness only.
- Stage files explicitly (`git add GoFips140Lean` does not pick up the sibling `GoFips140Lean.lean`). Commit messages carry no tool-attribution or co-author trailers.

## Review Focus

Input classes the spec implies that the 800-function comparison may not happen to contain, each pinned by a fixture in the task that owns the code:

1. **Non-ASCII bytes before a function** (a `©` or `≤` in a comment): offsets must be UTF-8 byte offsets to agree with the oracle. Test in Task 2, `selftest_utf8_offsets`.
2. **Braces in a signature** (`func f(h func() hash.Hash, x interface{}) struct{ a int } {`): the body is the brace after the signature, not one inside it. Test in Task 3, fixture `sig_braces.go`.
3. **Bodyless declarations** (`//go:linkname` stubs, assembly-backed `func f(p []byte)`): skipped, never sliced into the next function. Test in Task 3, fixture `bodyless.go`.
4. **Generic functions and methods on generic types** (`func (p *Point[P]) Add(...)`, `func New[H hash.Hash](...)`): receiver recorded as the base type `Point`. Test in Task 3, fixture `generics.go`.
5. **The word `func` inside a comment or string, and CRLF line endings**: not taken for a declaration; offsets still bytes. Tests in Task 2 (`selftest_func_in_literal`, `selftest_crlf`).

---

### Task 1: Drive the normalizer from a manifest

**Files:**
- Create: `tools/manifest.toml`, `tools/manifest.py`
- Modify: `tools/normalize-go.py` (remove `SRC`, `OUT`, `PINNED_SHA256`, `FUNCTIONS`, `FRAGMENT_REWRITES`; `build()`, `emit()`, `--emit`, `--check`, `--print` iterate over the manifest)

**Interfaces:**
- Produces, in `tools/manifest.py`:
  - `@dataclass(frozen=True) class Rewrite: tag: str; needle: str; replacement: str; why: str`
  - `@dataclass(frozen=True) class Function: name: str; prefix: str; params: list[str]; rewrites: list[Rewrite]`
  - `@dataclass(frozen=True) class PinnedFile: path: str; sha256: str; package: str; out: str | None; lean_module: str | None; lean_namespace: str | None; functions: list[Function]`
  - `class ManifestError(Exception)`
  - `load_manifest(path: str) -> list[PinnedFile]` — raises `ManifestError` naming the entry and key on a missing or mistyped key.
  - `verify_pins(files: list[PinnedFile], root: str) -> None` — raises `ManifestError` naming the file, the expected and the actual sha256.

Manifest shape (TOML), with today's content moved verbatim from `normalize-go.py`:

```toml
[[file]]
path = "reference/go1.24.7/constant_time.go"
sha256 = "2ff54c8bc9a2c9279df784a255a64d32d298c16d714deedd0457726487fa7aed"
package = "subtle"
out = "GoFips140Lean/Fips140/SubtleSrc.lean"
lean_module = "GoFips140Lean.Fips140.SubtleSrc"
lean_namespace = "Go.Fips140.Subtle.Src"

[[file.function]]
name = "ConstantTimeCompare"
prefix = "compare"
params = ["x", "y"]

[[file.function.rewrite]]
tag = "inline-call"
needle = "return ConstantTimeByteEq(v, 0)"
replacement = "return int((uint32(v^0) - 1) >> 31)"
why = "…moved verbatim…"

# …the other five functions, and the typed-zero rewrite, in today's order…

[[file]]
path = "reference/go1.24.7/xor.go"
sha256 = "7ee3aa840d46884e788f1fa42fc9d276dd8272fc44f9df3f57bf6467291f13c0"
package = "subtle"
# no out, no functions: pinned, not derived
```

- [ ] **Step 1: Write failing selftest cases** in `normalize-go.py`'s `selftest()`: `selftest_manifest_missing_sha` (a temp manifest without `sha256` raises `ManifestError` whose message contains `sha256`), `selftest_manifest_bad_pin` (a temp pinned file whose bytes differ raises `ManifestError` whose message contains both shas), `selftest_manifest_roundtrip` (loading `tools/manifest.toml` yields 2 files, 6 functions in the first, in the order Compare, Select, ByteEq, Eq, Copy, LessOrEq, and 2 rewrites on Compare), `selftest_manifest_missing_function` (a temp manifest naming `ConstantTimeNope` in `constant_time.go` makes `build()` fail with a message containing `ConstantTimeNope` and the file's path).
- [ ] **Step 2: Run** `python3 tools/normalize-go.py --selftest` — expected FAIL (`manifest` module missing).
- [ ] **Step 3: Implement** `tools/manifest.py` and `tools/manifest.toml`; make `normalize-go.py` load the manifest at the repo root, verify every pin (including `xor.go`'s) before doing anything else, and loop over files with an `out`.
- [ ] **Step 4: Run** `python3 tools/normalize-go.py --selftest` and `python3 tools/normalize-go.py --check` — expected: both PASS; `--check` reports `SubtleSrc.lean` matches with no diff, so the generated file is byte-identical.
- [ ] **Step 5: Run** the full suite on the Mac: `lake build`, `lake test`, `tools/check-axioms.sh` — expected all green, gate at 117 + 10.
- [ ] **Step 6: Commit** `tools/manifest.toml tools/manifest.py tools/normalize-go.py` — "Drive the normalizer from tools/manifest.toml".

### Task 2: A Go tokenizer for the normalizer

**Files:**
- Create: `tools/goscan.py`
- Modify: `tools/normalize-go.py` (`extract_body`, `check_fragment_safe`, `net_depth`, `insert_separators` use `goscan`; the old regex rune scanner is removed)

**Interfaces:**
- Produces, in `tools/goscan.py` (all offsets are **UTF-8 byte offsets** into the file's bytes):
  - `@dataclass(frozen=True) class Region: kind: str; start: int; end: int` — `kind` ∈ `"line_comment" | "block_comment" | "string" | "raw_string" | "rune"`; `end` exclusive.
  - `class GoScanError(Exception)` — message names the byte offset and what is unterminated or refused.
  - `scan_regions(src: bytes) -> list[Region]` — every comment and literal, in order.
  - `strip_comments(src: bytes) -> bytes` — a line comment is removed up to (not including) its newline; a block comment containing a newline becomes `b"\n"`, otherwise `b" "` (Go's rule for how comments act on semicolon insertion).
  - `refuse_literals(src: bytes, where: str) -> None` — raises `GoScanError` naming `where`, the token kind and the offset for any `string` or `raw_string` region.
  - `brace_depth_outside_literals(src: bytes) -> int` — net `{` minus `}` count, ignoring regions.

The normalized form (`<name>Src`) now has comments stripped before separators are inserted. `<name>GoSrc` is unchanged: every byte between the outer braces.

- [ ] **Step 1: Write failing selftest cases**, each asserting exact regions or the exact error: `selftest_line_comment_brace` (`// {` is one `line_comment` region), `selftest_block_comment_brace` (`/* } */`), `selftest_string_brace` (`"{"`), `selftest_raw_string_comment` (`` `/* not a comment */` `` is one `raw_string`), `selftest_rune_brace` (`'{'`), `selftest_rune_escape` (`'\''`), `selftest_unterminated_block` / `_string` / `_raw` / `_rune` (each raises `GoScanError` whose message contains the start offset), `selftest_strip_comments` (`b"a // x\nb /* y */ c /* \n */ d"` → `b"a \nb   c \n d"`), `selftest_utf8_offsets` (a `©` in a comment before a `"x"` string puts that string's region at the byte offset, 1 greater than the code-point index), `selftest_func_in_literal` (`"func f() {"` and `// func g() {` produce only literal and comment regions), `selftest_crlf` (a `\r\n` file gives byte offsets counting both bytes).
- [ ] **Step 2: Run** `python3 tools/normalize-go.py --selftest` — expected FAIL.
- [ ] **Step 3: Implement** `tools/goscan.py` and switch the normalizer over. Keep refusing string and raw-string tokens inside manifest bodies through `refuse_literals`; comments are no longer refused.
- [ ] **Step 4: Run** `--selftest` and `--check` — expected PASS; `SubtleSrc.lean` byte-identical (the six bodies contain no comments).
- [ ] **Step 5: Commit** `tools/goscan.py tools/normalize-go.py` — "Replace the normalizer's brace matcher with a Go tokenizer".

### Task 3: The bodies oracle, across the whole `purego` tree

**Files:**
- Create: `tools/go-oracle/go.mod` (`module go-oracle`, `go 1.24`), `tools/go-oracle/main.go`, `tools/purego-files.sh`, `tools/oracle-check.sh`, `tools/oracle-fixtures/{sig_braces,bodyless,generics}.go`
- Modify: `tools/normalize-go.py` (new `--bodies FILE...` mode; test-only `NORMALIZE_GO_MUTATE=bodies-off-by-one`), `tools/fips-inventory/run.sh` (use `tools/purego-files.sh`), `.github/workflows/lean_action_ci.yml`

**Interfaces:**
- `go-oracle bodies FILE...` and `normalize-go.py --bodies FILE...` both print, for every top-level function **with a body**, one line, sorted by file then `func` offset:
  `<file>\t<func_offset>\t<recv>\t<name>\t<body_start>\t<body_end>` — offsets are UTF-8 byte offsets; `body_start` is just after `{`, `body_end` is the offset of the matching `}`; `<recv>` is the receiver's base type name with `*` and type arguments removed, or `-`.
- `tools/purego-files.sh GOROOT` prints absolute paths of every `.go` file in the go1.24.7 `purego` linux/amd64 build of `crypto/internal/fips140/...`, minus `checktest`, after checking both pins (exit 1 naming the shas otherwise). `GOTOOLCHAIN=local`.
- `tools/oracle-check.sh bodies GOROOT` — runs both producers over the `purego-files.sh` list plus every manifest file, diffs, exits 1 printing the first 20 differing lines; on success prints `oracle-check: bodies PASS (<n> functions)`.
- `tools/oracle-check.sh mutation-bodies GOROOT` — reruns `bodies` with `NORMALIZE_GO_MUTATE=bodies-off-by-one` (every `body_end` minus 1) and exits 0 only if that run FAILS.

- [ ] **Step 1: Write the fixtures and their expected records.** `sig_braces.go`: `func f(h func() hash.Hash, x interface{}) struct{ a int } { return struct{ a int }{} }`. `bodyless.go`: a `//go:linkname`-annotated `func fatal(string)` and `func g(p []byte)` with no bodies, followed by `func h() int { return 1 }` — only `h` is printed. `generics.go`: `func (p *Point[P]) Add(q *Point[P]) *Point[P] { return p }` (recv `Point`) and `func New[H any](h func() H) H { return h() }` (recv `-`). Commit the expected output as `tools/oracle-fixtures/expected-bodies.txt`, produced by `go-oracle` and checked by hand against the source.
- [ ] **Step 2: Run** `python3 tools/normalize-go.py --bodies tools/oracle-fixtures/*.go | diff - tools/oracle-fixtures/expected-bodies.txt` — expected FAIL (mode missing).
- [ ] **Step 3: Implement** `go-oracle bodies` (via `go/parser` with `parser.ParseComments`, offsets from `token.FileSet`), the normalizer's `--bodies` mode on `goscan`, `purego-files.sh`, and `oracle-check.sh` (`bodies`, `mutation-bodies`). Switch `fips-inventory/run.sh` to `purego-files.sh`.
- [ ] **Step 4: Run in the container**, where go1.24.7 lives: the fixture diff is empty; `tools/oracle-check.sh bodies /usr/local/go1.24.7` prints `bodies PASS (807 functions)` (the 800 in scope plus the seven bodied functions of the two pinned reference files: six in `constant_time.go`, `XORBytes` in `xor.go`); `tools/oracle-check.sh mutation-bodies /usr/local/go1.24.7` exits 0; `tools/fips-inventory/run.sh /usr/local/go1.24.7` still prints 800 functions, 9 fit, and Phase totals 323 / 712 / 790 / 800.
- [ ] **Step 5: Add CI steps**, before the Lean build: `actions/setup-go@v7` with `go-version: '1.24.7'`, then `tools/oracle-check.sh bodies "$(go env GOROOT)"` and `tools/oracle-check.sh mutation-bodies "$(go env GOROOT)"`.
- [ ] **Step 6: Commit** the files above — "Check the normalizer's body extraction against go/parser across the purego tree".

### Task 4: The AST oracle

**Files:**
- Create: `GoFips140Lean/Go/Sexp.lean`, `PrintAsts.lean`, `GoFips140Lean/Generated/AstTable.lean` (generated)
- Modify: `GoFips140Lean.lean` (import `Go.Sexp`, `Generated.AstTable`), `lakefile.toml` (`[[lean_exe]] name = "print-asts"`, `root = "PrintAsts"`), `tools/normalize-go.py` (emit and `--check` `AstTable.lean`; new `--fragments` mode), `tools/go-oracle/main.go` (`asts` mode), `tools/oracle-check.sh` (`asts`, `mutation-asts`), `.github/workflows/lean_action_ci.yml`, `README.md` (how to run `oracle-check.sh`)

**Interfaces:**
- The s-expression format, shared by both sides (names and strings JSON-quoted, numbers decimal, single spaces):
  ```
  type ::= byte | uint8 | uint32 | uint64 | int32 | int64 | int | (slice type)
  op   ::= xor | and | or | andnot | add | sub | mul | shl | shr | eq | ne | lt | le | gt | ge
  expr ::= (lit N) | (var "x") | (bnot e) | (neg e) | (bin op e e) | (conv type e)
         | (index e e) | (len e) | (min e e)
  stmt ::= (vardecl "x" type) | (define "x" e) | (assign "x" e) | (assignidx e e e)
         | (compound op "x" e) | (ifreturn e e) | (ifpanic e "msg")
         | (forcount "i" e (stmt ...)) | (ret e) | (retvoid)
  line ::= <GoName> TAB (stmt ...)
  ```
- `GoFips140Lean/Go/Sexp.lean`: `def GoType.toSexp : GoType → String`, `def GoBinOp.toSexp : GoBinOp → String`, `def GoExpr.toSexp : GoExpr → String`, `def GoStmt.toSexp : GoStmt → String`, `def stmtsToSexp : List GoStmt → String`, all in `namespace Go`. No theorems.
- `AstTable.lean` (generated by `normalize-go.py`): `def Go.Generated.astTable : List (String × List Go.GoStmt)`, one entry per manifest function in manifest order, each `(<GoName>, <lean_namespace>.<prefix>Ast)`.
- `lake exe print-asts` prints one `line` per `astTable` entry. With `PRINT_ASTS_MUTATE=1` it replaces the first `(lit 1)` it prints with `(lit 2)` (test hook).
- `normalize-go.py --fragments` prints a JSON array of `{"name", "signature", "fragment"}`, where `signature` is the source text from the function name's end to the body's `{` (exclusive), e.g. `(x, y []byte) int`.
- `go-oracle asts FRAGMENTS.json` parses each `package p; func F<signature> { <fragment> }` and prints `line`s in input order. Mapping (anything else exits 1 naming the construct and position):

  | Go | s-expression |
  | --- | --- |
  | `var x T`, one name, `T` among the seven types | `(vardecl "x" T)` |
  | `x := e` / `x = e` / `s[i] = e` | `(define "x" e)` / `(assign "x" e)` / `(assignidx s i e)` |
  | `x op= e` for `\|= ^= &= &^= += -= *= <<= >>=` | `(compound op "x" e)` |
  | `if c { return e }` (no init, no else) | `(ifreturn c e)` |
  | `if c { panic("msg") }` | `(ifpanic c "msg")` |
  | `for i := 0; i < b; i++ { … }` | `(forcount "i" b (…))` |
  | `return e` / `return` | `(ret e)` / `(retvoid)` |
  | binary `^ & \| &^ + - * << >> == != < <= > >=` | `(bin op a b)` |
  | unary `^` / unary `-` (also on literals: `-1` → `(neg (lit 1))`) | `(bnot e)` / `(neg e)` |
  | `T(e)` for the seven types, `len(e)`, `min(a, b)` | `(conv T e)`, `(len e)`, `(min a b)` |
  | `s[i]`, identifier, integer literal (any base, printed decimal), parentheses | `(index s i)`, `(var "x")`, `(lit N)`, transparent |

- [ ] **Step 1: Write the failing tests.** In `Tests/Sexp.lean`: `#guard (Go.stmtsToSexp Go.Fips140.Subtle.Src.byteEqAst) = "((ret (conv int (bin shr (bin sub (conv uint32 (bin xor (var \"x\") (var \"y\"))) (lit 1)) (lit 31)))))"` and one `#guard` per remaining `subtle` function, written by hand from its `#guard` in `Tests/Derived.lean`.
- [ ] **Step 2: Run** `lake test` — expected FAIL (`Go.stmtsToSexp` unknown).
- [ ] **Step 3: Implement** `Sexp.lean`, the generated `AstTable.lean`, `PrintAsts.lean`, the lakefile target, the normalizer's `--fragments` mode and `AstTable.lean` emission, and `go-oracle asts`.
- [ ] **Step 4: Implement** `oracle-check.sh asts` (runs `lake exe print-asts` and `go-oracle asts` on `--fragments` output, diffs, prints `oracle-check: asts PASS (6 functions)`) and `mutation-asts` (reruns with `PRINT_ASTS_MUTATE=1`, exits 0 only if that run FAILS).
- [ ] **Step 5: Run** on the Mac: `lake build`, `lake test`, `python3 tools/normalize-go.py --check` (covers `AstTable.lean`), `tools/check-axioms.sh` (module check now 17 on disk, 17 loaded; theorem counts unchanged), then `tools/oracle-check.sh asts` (prints `asts PASS (6 functions)`) and `tools/oracle-check.sh mutation-asts` (exit 0). The `asts` mode reads only fragments, never a GOROOT, so the Mac's go1.27.3 can build and run the oracle for it; only the `bodies` mode needs the go1.24.7 tree.
- [ ] **Step 6: Add CI steps** after `lean-action`: `tools/oracle-check.sh asts` and `tools/oracle-check.sh mutation-asts`.
- [ ] **Step 7: Commit** the files above — "Check every derived AST against go/parser".

---

The three spikes share a procedure. Each starts a branch `spike/<name>` from `main` after Task 4, may change anything on that branch (grammar, `GoExpr`/`GoStmt`, the oracle's mapping, the manifest, `reference/`), and is never merged. Each ends by committing, **on `main`**, a findings note `docs/design/spikes/2026-10-29-<name>.md` with exactly these headings: **Question**, **What was tried** (the branch name and its head commit), **Evidence** (commands and their output, including the oracle diff), **Verdict** (one of: feasible / feasible with the stated change / infeasible), **What the owning phase must rebuild**. If the verdict is infeasible, stop after committing the note: Phase 0 halts for a revisit of Decision 1 (spec, stop rule). Spike (c) runs first because its timing bar can end the bet outright.

### Task 5: Spike (c) — calls and multiple values, and fiat-scale timing

**Files (on `spike/calls`):** `GoFips140Lean/Go/Syntax.lean`, `GoFips140Lean/Go/Grammar.lean`, `tools/go-oracle/main.go`, `reference/go1.24.7/p256_fiat64.go`, `reference/go1.24.7/p521_fiat64.go`, a probe file `Spike/Calls.lean`. **On `main`:** `docs/design/spikes/2026-10-29-calls.md`.

- [ ] **Step 1:** Branch, pin the two fiat files from the go1.24.7 tree with their sha256, and add branch-local constructors: `GoExpr.call (f : GoExpr) (args : List GoExpr)`, `GoExpr.sel (x : GoExpr) (name : String)`, `GoType.named (n : String)` (for `var x23 p256Uint1`), and `GoStmt.assignMulti (targets : List String) (e : GoExpr)`, with grammar rules for argument lists, selectors and comma-separated targets, and the matching oracle mappings (`(call f (args…))`, `(sel x "n")`, `(named "T")`, `(assignmulti ("a" "b") e)`).
- [ ] **Step 2:** Parse the first 60 lines of `p256Mul`'s body (cut at a statement boundary) through `fromExternal go`; run the oracle on the same text — expected: identical s-expressions.
- [ ] **Step 3:** Parse all of `p521Mul`'s body (1,512 lines). On the Mac, time `lake env lean Spike/Calls.lean` with `/usr/bin/time -l`; record wall time and peak memory. Pass: identical s-expressions **and** under 15 minutes.
- [ ] **Step 4:** Run `lake test` on the branch — today's grammar and rejection tests still pass.
- [ ] **Step 5:** Commit the branch; write and commit the findings note on `main`.

### Task 6: Spike (b) — composite literals and the `if T{}` ambiguity

**Files (on `spike/composite-literals`):** `Syntax.lean`, `Grammar.lean`, `tools/go-oracle/main.go`, a probe file `Spike/Composite.lean`. **On `main`:** `docs/design/spikes/2026-10-29-composite-literals.md`.

- [ ] **Step 1:** Branch and add branch-local `GoExpr.composite (t : GoExpr) (elems : List (Option String × GoExpr))` and `GoExpr.addrOf (e : GoExpr)`, grammar rules for positional and keyed elements and `&T{…}`, and oracle mappings.
- [ ] **Step 2:** Parse `&Modulus{nat: n}` and `[4]uint64{0x1, 0x2, 0x3, 0x4}`; oracle agrees.
- [ ] **Step 3:** Parse `if x == (T{}) { return 1 }` — accepted, oracle agrees. Parse `if x == T{} { return 1 }` — Go's parser reads `{` after `T` as the block and fails; the grammar must also refuse it. Record both error messages.
- [ ] **Step 4:** `lake test` on the branch passes; commit the branch; write and commit the findings note on `main`.

### Task 7: Spike (a) — multi-statement loop bodies

**Files (on `spike/loop-bodies`):** `DSLean/ExternalToLean/Parsing.lean` (a fifth `-- GOFIPS` change), `Grammar.lean`, a probe file `Spike/Loops.lean`. **On `main`:** `docs/design/spikes/2026-10-29-loop-bodies.md`.

- [ ] **Step 1:** Branch and change the delimited-argument floor (the `-- GOFIPS` sites at `Parsing.lean:30`, `:73`, `:83`) so a `for` body accepts a `;`-separated sequence.
- [ ] **Step 2:** Parse SHA-256 `blockGeneric`'s first message-schedule loop exactly (`for i := 0; i < 16; i++ { j := i * 4; w[i] = … }`) and AES `encryptBlockGeneric`'s round loop with its final multi-assignment removed (record the removal in the note); oracle agrees with both.
- [ ] **Step 3:** Run `lake test` on the branch — every existing grammar and rejection test passes unchanged. A precedence regression anywhere is a failed spike.
- [ ] **Step 4:** Commit the branch; write and commit the findings note on `main`.

---

### Task 8: Unfreeze `Prelude.lean` once

**Files:**
- Modify: `GoFips140Lean/Go/Prelude.lean`, `tools/check-axioms.sh` (`TRUSTED_SHA256` entry for `Prelude.lean`), `tools/goprobe-shift/main.go`, `NOTES.md`
- Test: `Tests/Prelude.lean`

**Interfaces:**
- Produces in `namespace Go`: `abbrev uint := UInt64` (covered by A1), `abbrev uint16 := UInt16`, `abbrev bool := Bool`, and assumption **(A5)**: for a nonzero divisor, Go's `/` and `%` on each fragment integer type agree with Lean's `/` and `%` on the corresponding `IntN`/`UIntN` — truncation toward zero, the remainder taking the dividend's sign, and `MinInt / -1 = MinInt`, `MinInt % -1 = 0`. A zero divisor panics in Go; that is `Semantics.lean`'s concern and A5 says so.

- [ ] **Step 1: Write failing tests** in `Tests/Prelude.lean`, one `#guard` per probed value: `(-7 : Go.int) / 2 = -3`, `(-7 : Go.int) % 2 = -1`, `(7 : Go.int) / -2 = -3`, `(7 : Go.int) % -2 = 1`, `(-9223372036854775808 : Go.int) / -1 = -9223372036854775808`, `(-9223372036854775808 : Go.int) % -1 = 0`, the same four sign cases and the `MinInt` pair (`-2147483648`) for `Go.int32`, `(7 : Go.uint32) / 2 = 3`, `(7 : Go.uint16) % 4 = 3`, `(7 : Go.uint) / 2 = 3`.
- [ ] **Step 2: Run** `lake test` — expected FAIL (`Go.uint` and friends unknown).
- [ ] **Step 3: Extend the probe.** Add to `goprobe-shift` a line per value in Step 1 (same `fmt.Println("<expr> =", …)` style). Run it in the container with `/usr/local/go1.24.7/bin/go run .` and confirm every printed value equals its `#guard`.
- [ ] **Step 4: Edit `Prelude.lean`.** Add the aliases and A5; change the citation to `tools/goprobe-shift`; state the platforms actually probed (go1.24.7 linux/amd64 for the probe's present cases; record that darwin-arm64 was not re-probed at go1.24.7); correct the "NOT MODELLED … aliasing, the heap" paragraph to point at the store model in `Go/Value.lean`. Update the probe's header "Last run" line.
- [ ] **Step 5: Run** `lake test` (PASS) and `tools/check-axioms.sh` — expected FAIL naming `Prelude.lean`'s new sha. Record the new sha in `TRUSTED_SHA256`, rerun — PASS.
- [ ] **Step 6:** Update `NOTES.md`'s trusted-surface section (the stale-citation note is now resolved; A5 added).
- [ ] **Step 7: Commit**, with a message stating what changed in the trusted file and why.

### Task 9: Decision 2 in the documents, and the declared-definition count

**Files:**
- Modify: `tools/check-axioms.sh` (header; the `ALLOW_NATIVE` comment; new `DECLARED_COUNT=1` and a `[declared]` check), `NOTES.md`, `README.md`, `GoFips140Lean/Go/Decide.lean` and `GoFips140Lean/Go/Idioms.lean` (headers that state the old policy), `docs/design/specs/2026-10-28-dslean-derived-go-embedding-design.md` (Amendment 4)

**Interfaces:**
- The `[declared]` check, run inside the library check file: a declared definition is any constant from a `GoFips140Lean` module whose docstring contains `GOFIPS: declared`. The gate fails, naming the constants, if their number differs from `DECLARED_COUNT`; and fails, naming the theorem and the constant, if any theorem's type mentions one. On success it prints `axiom gate: [declared] 1 declared definition, named by no theorem`.

- [ ] **Step 1: Prove the check bites.** In a scratch copy outside the repo, after implementing: (a) add a second definition with `GOFIPS: declared` in its docstring — gate FAILS on the count; (b) add `theorem t : XORBytes.result #[] #[] #[] 0 = #[] := rfl`, listed in `THEOREMS` — gate FAILS naming `t`. Record both outputs in the commit message body.
- [ ] **Step 2: Implement** the `[declared]` check and `DECLARED_COUNT`.
- [ ] **Step 3: Rewrite the policy text.** Native tactics are allowed for theorems listed in `ALLOW_NATIVE`, and such a theorem rests on Lean's compiler as well as its kernel. Add Amendment 4 to the 2026-10-28 design recording the change and pointing at the 2026-10-29 design.
- [ ] **Step 4: Verify no stale statement survives.** Run `grep -rn -e 'bv_decide' -e 'native_decide' -e 'standard axioms' -e 'ALLOW_NATIVE' --include='*.lean' --include='*.md' --include='*.sh' . | grep -v '^./.lake'` and read every hit; each must be historical (dated, or describing past measurements) or consistent with the new policy. List the hits you kept, with a reason each, in the commit message body.
- [ ] **Step 5: Run** the full suite — green; gate prints the `[declared]` line.
- [ ] **Step 6: Commit** — "Allow listed native-tactic theorems; count declared definitions".

### Task 10: Put `forCount_eq_foldl` to work in `ConstantTimeCopy`'s bridge

**Files:**
- Modify: `GoFips140Lean/Fips140/SubtleDerived.lean` (`cpy_loop` restated over the fold; `iterate_cpy` deleted; `foldl_cpy` added), `tools/check-axioms.sh` (`THEOREMS`), `NOTES.md`

**Interfaces:**
- Consumes: `Go.forCount_eq_foldl (st : State) (i : String) (bound : GoExpr) (body : List GoStmt) (bv : GoValue) (n : Nat) (hsafe : loopBoundSafe i bound body = true) (hbv : evalExpr st bound = some bv) (hn : loopBound bv = some n) : evalStmt st (.forCount i bound body) = (List.range n).foldl (stepFold (loopStep i body)) (.ok (st, .fallthrough))`.
- Produces: `cpy_loop` (same name and hypotheses, conclusion now a `List.foldl` over `List.range x.size`), and `foldl_cpy`, relating that fold to `partialCopy` with the hypotheses `iterate_cpy` had. `partialCopy_size`, `partialCopy_get?` and `partialCopy_succ` stay: the specification proofs use them.

The spec's exit criterion says the theorem list changes only by removals. Relating the fold to `partialCopy` still takes an induction, so the change is one removal (`iterate_cpy`) and one named replacement (`foldl_cpy`).

- [ ] **Step 1:** Restate `cpy_loop` through `forCount_eq_foldl`; prove `foldl_cpy`; delete `iterate_cpy`; update `copy_derived_eq`'s proof.
- [ ] **Step 2: Run** `lake build` — warning-free; `copy_derived_eq`, `copy_derived_kat` and `constantTimeCopy_spec` unchanged in statement.
- [ ] **Step 3:** In `THEOREMS`, remove `Go.Fips140.Subtle.Derived.iterate_cpy` and add `Go.Fips140.Subtle.Derived.foldl_cpy`. Run `tools/check-axioms.sh` — PASS, 117 library theorems.
- [ ] **Step 4:** Note in `NOTES.md` that the general loop theorem now carries a real bridge.
- [ ] **Step 5: Commit** — "Carry ConstantTimeCopy's loop through forCount_eq_foldl".

If Step 1 cannot be done cleanly, revert it, write `docs/design/spikes/2026-10-29-loop-bridge.md` with the spike headings, and commit that instead: the reason is a finding for Phase 1's evaluator, and the existing bridge stays.

---

## Exit check

Run on `main` after Task 10: the eight exit criteria in the spec, each with the command that shows it: `python3 tools/normalize-go.py --check` and `--selftest`; `tools/oracle-check.sh bodies /usr/local/go1.24.7` and `mutation-bodies` (container); `tools/oracle-check.sh asts` and `mutation-asts` (Mac); `lake build` (no warnings), `lake test`, `tools/check-axioms.sh` (`ALLOW_NATIVE` 0 entries, declared count 1); the three findings notes and their verdicts.
