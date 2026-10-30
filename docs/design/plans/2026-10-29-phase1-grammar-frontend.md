# Phase 1 piece 1: grammar and front end — implementation plan

Steps use checkbox (`- [ ]`) syntax for tracking. Tasks run in order; each
ends green and committed.

**Goal:** Every function the inventory places in Phase 1 is pinned, parses
through the DSLean grammar into a Go-shaped surface tree, and matches
go/parser's syntax tree, while everything Phase 0 proved stays unchanged.

**Architecture:** A new surface syntax tree (`Go/Surface.lean`) shaped like
Go's own. The grammar targets it. A total translation `lower`
(`Go/Lower.lean`) maps it onto today's `GoStmt`/`GoExpr`, refusing anything
those forms cannot express. Derived definitions are the translation of the
parse, so `Go/Semantics.lean` is untouched. The front end places separators
from goscan tokens, pins every Phase 1 file through the manifest, and the AST
oracle covers every surface form.

**Tech stack:** Lean 4.35.0 with the vendored DSLean; Python 3.11+
(normalize-go, goscan, manifest); Go (go-oracle, fips-inventory; go1.24.7 for
anything that reads the GOROOT); bash.

**Spec:** `docs/design/specs/2026-10-29-phase1-grammar-frontend-design.md`

## Global Constraints

- Lean 4.35.0; Mathlib-free.
- Version of record go1.24.7; target its `purego` build for linux/amd64.
- `Go/Prelude.lean` (sha256 `1ee57defdcc3f0b66956f60720e79ea87ae373acb086610d68f4f0e4d3d035f6`) and `Go/Semantics.lean` (sha256 `360ad512f4f3dcb95d09ff86075c38717eb0dac825d47f8670b2aa69a4720155`) do not change in this piece. Neither pin moves.
- `tools/check-axioms.sh` passes after every task. `ALLOW_NATIVE` stays empty. `DECLARED_COUNT` stays 1. The theorem list grows only by the six translation equalities (Task 1), each listed by name.
- The six `subtle` ASTs (`Go.Fips140.Subtle.Src.<prefix>Ast` for prefixes `compare`, `select`, `byteEq`, `eq`, `copy`, `lessOrEq`) are unchanged in value. `Tests/Derived.lean`'s exact-AST guards pass unedited.
- Go's toolchain never produces a derived definition; it is a test oracle only.
- Refuse loudly: no path skips a function and continues. `tools/oracle-check.sh` exits 1 for a disagreement or refusal and 2 when a check cannot run.
- Every DSLean change is marked `-- GOFIPS` at its site and described in `NOTES.md`.
- `lake build` warning-free (`lake build 2>&1 | grep -i warning` prints nothing); `lake test`, `python3 tools/normalize-go.py --selftest` and `--check` pass after every task.
- Files are shared with co-workers: files and commit messages must not describe how they were produced; no co-author or attribution trailers. Stage files explicitly by path.
- go1.24.7 runs only where it is installed (the CI runner, or a machine with `/usr/local/go1.24.7`). The asts oracle may run on any Go; the bodies oracle and the inventory need the go1.24.7 tree.

## Decisions the plan makes where the spec is silent

- **Bodies only.** The grammar parses function bodies, as today. Signatures and package-level declarations (constant tables, initialised globals) are not parsed in this piece; they carry types and initialisation order and belong with piece 2's model.
- **Conversions are calls.** The surface tree has no conversion node: `uint32(x)` parses as a call of the identifier `uint32`, as go/parser reads it. `lower` turns a one-argument call of one of today's seven basic type names into `GoExpr.conv`.
- **Rewrites stay.** The two fragment rewrites on `ConstantTimeCompare` (`inline-call`, `typed-zero`) stay, because today's tree has no call. Piece 2 removes them.
- **Reference layout.** New pinned files go under `reference/go1.24.7/<package path below crypto/internal/fips140>/<file>.go`. The two existing pins keep their flat paths.
- **`if` forms.** The inventory places `if-general-body`, `else` and `if-init` in Phase 2 (`CONTROL-FLOW`). So the `if` forms stay those the grammar has today, `if c { return e… }` and `if c { panic(…) }`, generalised only to `return` with any number of results.
- **Grammar breadth follows the set.** A surface form that no Phase 1 function uses (checked in Task 9) may be dropped, and the drop is recorded in `NOTES.md`.

## Review Focus

1. **Multi-line composite literals and gofmt line breaks.** A literal or argument list spread over lines, with a trailing comma, must get no separator inside it. Pinned by `selftest_sep_multiline_literal` and `selftest_sep_trailing_operator` in Task 3.
2. **Statement count beyond 1,000.** A 1,600-statement body must elaborate with DSLean's depth cap left at 1000. Pinned by `Tests/GrammarScale.lean` in Task 2.
3. **Literal spellings.** `0x_FF`, `0o17`, `017`, `0b1010` and `1_000` must decode as Go does (255, 15, 15, 10, 1000), and `08` must be refused. Pinned in Task 2.
4. **A dotted name used as a variable.** `c.f := e` must fail to parse, and `return c.f` must parse as a selector, never as one identifier. Pinned in Task 4.
5. **A header-position composite.** `if x == T{} {` must be refused as go/parser refuses it, while `(T{a: U{}})` inside a header and `len([4]uint64{1,2,3,4})` in a `for` condition must parse. Pinned in Task 6.

---

### Task 1: The surface tree and the translation, on today's fragment

**Files:**
- Create: `GoFips140Lean/Go/Surface.lean`, `GoFips140Lean/Go/Lower.lean`, `Tests/Lower.lean`
- Modify: `GoFips140Lean/Go/Grammar.lean` (targets the surface tree), `GoFips140Lean/Go/StmtBuilders.lean` (surface builders), `GoFips140Lean/Go/Sexp.lean` (a surface printer beside the core one), `PrintAsts.lean`, `tools/normalize-go.py` (generated text), `GoFips140Lean/Fips140/SubtleSrc.lean` (regenerated), `GoFips140Lean/Generated/AstTable.lean` (regenerated), `GoFips140Lean.lean`, `lakefile.toml` (test module), `tools/check-axioms.sh` (`THEOREMS`, module list), `tools/go-oracle/main.go` (`asts` emits the surface format)

**Interfaces:**
- Produces, in `namespace Go.Surface`:
  - `inductive SType` with `basic (n : String)`, `named (pkg : Option String) (n : String)`, `array (len : Nat) (t : SType)`, `ptr (t : SType)`, `slice (t : SType)`;
  - `inductive SExpr` with `lit (n : Nat)`, `ident (x : String)`, `sel (x : SExpr) (f : String)`, `call (f : SExpr) (args : List SExpr)`, `index (s i : SExpr)`, `unop (op : String) (e : SExpr)`, `binop (op : String) (l r : SExpr)`, `composite (t : Option SType) (elems : List (Option SExpr × SExpr))`, `addrOf (e : SExpr)`, `typeExpr (t : SType)`;
  - `inductive SStmt` with `varDecl (x : String) (t : SType)`, `define (lhs : List String) (rhs : List SExpr)`, `assign (lhs rhs : List SExpr)`, `compound (op : String) (lhs rhs : SExpr)`, `incDec (lhs : SExpr) (inc : Bool)`, `exprStmt (e : SExpr)`, `ifReturn (c : SExpr) (es : List SExpr)`, `ifPanic (c : SExpr) (msg : String)`, `forCount (i : String) (bound : SExpr) (body : List SStmt)`, `ret (es : List SExpr)`;
  - `DecidableEq` for all three (hand-written if `deriving` cannot reach the nested lists, as `Go/Syntax.lean` does today).
  Operator strings are Go's own spellings (`"^"`, `"&^"`, `"&&"`, …), so the printer and the oracle share them.
- Produces, in `namespace Go`:
  - `structure Refusal where construct : String; detail : String`;
  - `def lower : List Surface.SStmt → Except Refusal (List GoStmt)`;
  - `def lowered (s : List Surface.SStmt) (h : (lower s).isOk = true) : List GoStmt`, the value when `lower` succeeds;
  - `def Surface.stmtsToSexp : List Surface.SStmt → String`.
- Produces, in each generated `<Pkg>Src.lean`: `<prefix>Surface : List Go.Surface.SStmt := fromExternal go "<fragment>"` for every manifest function. For the functions that translate (today, the six), it also produces `<prefix>Ast : List Go.GoStmt := Go.lowered <prefix>Surface (by decide)`. A refused translation makes `by decide` fail at elaboration, naming the function.
- Produces six theorems `Go.Fips140.Subtle.Src.<prefix>_lower_eq : Go.lower <prefix>Surface = .ok <the existing literal tree>`, proved by `decide` or `rfl`, one per prefix above.

- [ ] **Step 1: Write the failing tests.** In `Tests/Lower.lean`, write `#guard Go.lower Go.Fips140.Subtle.Src.byteEqSurface == .ok Go.Fips140.Subtle.Src.byteEqAst` for each of the six prefixes. Add a refusal guard: `#guard (Go.lower [Go.Surface.SStmt.exprStmt (.call (.ident "f") [])]).isOk == false`. Add `#guard Go.Surface.stmtsToSexp Go.Fips140.Subtle.Src.byteEqSurface = "<the line go-oracle asts prints for ConstantTimeByteEq after Step 6>"`.
- [ ] **Step 2: Run** `lake build Tests.Lower`. Expected: FAIL (`Go.lower` unknown).
- [ ] **Step 3: Implement** `Surface.lean`, `Lower.lean` and the surface printer. Retarget every existing grammar rule to the surface constructors with identical coverage: the seven conversions become `call (ident T) [e]`, `len` and `min` become calls, statement lists keep the same sequencing levels, and `mkVarDecl`, `mkDefine`, `mkAssign` and `mkCompound` move to surface builders. `lower` maps each surface form back to the exact core constructor the old rule produced, and refuses everything else with `construct` set to the surface constructor's name.
- [ ] **Step 4: Regenerate.** Update `normalize-go.py`'s emitter to the `<prefix>Surface` / `<prefix>Ast` shape above and run `--emit`. `PrintAsts.lean` prints `Surface.stmtsToSexp` of each `<prefix>Surface`. `AstTable.lean` lists `(<GoName>, <prefix>Surface)`.
- [ ] **Step 5: Add the six `_lower_eq` theorems** next to the generated file, in a hand-written `GoFips140Lean/Fips140/SubtleLower.lean` that imports `SubtleSrc`. Add them to `THEOREMS` and the module to the gate's module list.
- [ ] **Step 6: Move `go-oracle asts` to the surface format.** Identifiers become `(ident "x")`; calls become `(call f (args…))`; conversions are calls; `(define ("x") (e))` and `(assign (lhs…) (rhs…))` take lists; `(ret (es…))` takes a list. Update the grammar comment in `Sexp.lean` and the README's s-expression section to the new format.
- [ ] **Step 7: Verify.**
  - `lake test` passes, including `Tests/Derived.lean` and `Tests/Lower.lean`.
  - `tools/oracle-check.sh asts` prints `asts PASS (6 functions)`.
  - `mutation-asts` exits 0.
  - `tools/check-axioms.sh` passes with 123 library theorems (117 + 6) and 10 Tests theorems, `ALLOW_NATIVE` empty and the `[declared]` line unchanged.
  - `normalize-go.py --check` and `--selftest` pass.
  - `git diff --stat` shows `Go/Semantics.lean` and `Go/Prelude.lean` untouched.
- [ ] **Step 8: Commit.** Message: "Parse into a Go-shaped surface tree and lower it onto the evaluated forms".

### Task 2: Depth and numerals in DSLean

**Files:**
- Modify: `DSLean/ExternalToLean/Main.lean` and/or `Parsing.lean` (two `-- GOFIPS` changes), `GoFips140Lean/Go/Grammar.lean` (sequencing rule shape), `NOTES.md`
- Create: `Tests/GrammarScale.lean`, `Tests/Numerals.lean`

**Interfaces:**
- Consumes: Task 1's grammar and surface tree.
- Produces: statement sequencing whose elaboration depth does not grow with statement count; integer literals decoded by Go's rules into `SExpr.lit`.

- [ ] **Step 1: Write the failing tests.**
  - `Tests/GrammarScale.lean` builds a 1,600-statement body string (`x = x ^ 1;` repeated) with a `macro` or a `#eval`-generated `def`. It checks `(fromExternal go "<that string>" : List Go.Surface.SStmt).length = 1600` with `#guard`.
  - `Tests/Numerals.lean` has one `#guard` per literal spelling: `0x_FF` → `lit 255`, `0o17` → 15, `017` → 15, `0b1010` → 10, `1_000` → 1000, `0` → 0. It also has `#guard_msgs` showing that `08` fails to parse.
- [ ] **Step 2: Run** `lake build Tests.GrammarScale Tests.Numerals`. Expected: FAIL (depth 1001; `0x_FF` not decoded).
- [ ] **Step 3: Implement sequencing so depth is bounded.** Make the sequence rule right-nested, or flattened in the elaborator, so `elabExternal`'s depth cap of 1000 is never reached by statement count. Leave the cap at 1000.
  - If DSLean cannot express this, raise the cap instead, as a `-- GOFIPS` change.
  - In that case, `NOTES.md` must state the cost (a looping specification recurses to the new cap before its diagnostic) and the measured reason the right-nested form failed.
- [ ] **Step 4: Implement numerals.** Decode them in `elabExternal`'s `num` branch with `Syntax.decodeNatLitVal?`, plus a legacy-octal pass. Lean's decoder reads `017` as decimal 17, so a literal with a leading `0`, more than one digit and no base prefix is decoded as octal, and refused if it contains `8` or `9`.
- [ ] **Step 5: Verify.**
  - Both test files pass.
  - Every existing grammar and rejection test passes unchanged.
  - `asts PASS (6 functions)`.
  - `NOTES.md` describes both `-- GOFIPS` changes.
- [ ] **Step 6: Commit.** Message: "DSLean: bounded sequencing depth and Go numeral decoding".

### Task 3: Statement separators from tokens

**Files:**
- Modify: `tools/normalize-go.py` (`insert_separators`), `tools/goscan.py` (export of the token stream, if not already public)

**Interfaces:**
- Consumes: `goscan._tokens` (rename to the public `goscan.tokens(src: bytes) -> list[Token]` if it is still private), which carries `nl_before` and `ends_stmt`.
- Produces: `insert_separators(body: str) -> str` with the same signature, now placing `;` exactly where Go's automatic-semicolon rule puts one.

- [ ] **Step 1: Write the failing selftests** in `normalize-go.py`. Each gives the input and the exact expected output.
  - `selftest_sep_multiline_literal`: `x := T{\n\ta: 1,\n\tb: 2,\n}\ny = x` gets a single `;` after `}`.
  - `selftest_sep_trailing_operator`: `a := b +\n\tc\nd = a` gets a `;` after `c` only.
  - `selftest_sep_multiline_call`: `f(a,\n\tb)\ng()` gets a `;` after `)`.
  - `selftest_sep_comment_between`: a line comment between two statements still yields one `;`.
  - `selftest_sep_existing_bodies`: the six `subtle` bodies give byte-identical output to the old function.
- [ ] **Step 2: Run** `python3 tools/normalize-go.py --selftest`. Expected: FAIL on the first three.
- [ ] **Step 3: Rewrite `insert_separators`** over the token stream. A `;` goes after a token with `ends_stmt` when the next token has `nl_before`, and never inside `(` `)` or `[` `]`. Inside `{` `}`, it goes in only when the brace opens a block, not a composite literal; use the previous token, as Go's parser does. Leave the recursion into blocks to the token walk.
- [ ] **Step 4: Verify.**
  - `--selftest` passes.
  - `--check` passes: `SubtleSrc.lean` is unchanged.
  - The bodies oracle fixtures still match.
  - The module docstring no longer says separators are placed by line.
- [ ] **Step 5: Commit.** Message: "Place statement separators from goscan tokens".

### Task 4: Calls, selectors and the remaining operators

**Files:**
- Modify: `GoFips140Lean/Go/Grammar.lean`, `GoFips140Lean/Go/StmtBuilders.lean`, `GoFips140Lean/Go/Lower.lean` (refusals only), `tools/go-oracle/main.go`, `GoFips140Lean/Go/Sexp.lean`, `Tests/GrammarExpr.lean`, `Tests/Rejection.lean`, `Tests/Lower.lean`

**Interfaces:**
- Consumes: Task 1's `SExpr.call`, `sel`, `unop`, `binop`, `addrOf`.
- Produces: grammar rules for calls of any arity (zero, one, and comma-separated lists), selector `e "." f`, unary `!`, `&e`, and binary `/`, `%`, `&&`, `||` at Go's levels. `andAndLevel` and `orOrLevel` stop being vacant. `identCast` refuses an identifier containing `.`, so a dotted name only ever reaches the tree as `sel`.

- [ ] **Step 1: Write the failing tests.**
  - In `Tests/GrammarExpr.lean`, write `#guard` exact trees for:
    - `f()`;
    - `bits.Mul64(x, y)` → `call (sel (ident "bits") "Mul64") [ident "x", ident "y"]`;
    - `a.b.c`;
    - `!p`;
    - `&x`;
    - `a / b % c` (left-associative at level 5);
    - `a || b && c` → `binop "||" a (binop "&&" b c)`;
    - `a == b && c < d`;
    - `uint64(p256Uint1(x))`.
  - In `Tests/Rejection.lean`, write guards that:
    - `c.f := e` fails to parse;
    - `_` as a value (`return _`) fails to parse;
    - every rule the spikes re-pinned for calls and `&` is re-pinned here to its new behaviour, with the old and new outcome in a comment.
- [ ] **Step 2: Run** `lake build Tests.GrammarExpr Tests.Rejection`. Expected: FAIL.
- [ ] **Step 3: Implement the rules and the `identCast` check.** Calls are a single rule over a comma-separated argument category, not one rule per arity. Re-measure the spike (c) failure (`y = e` swallowed by a delimited slot, the argument-list error) against these rules, and extend the precedence note in `Grammar.lean` with what was measured.
- [ ] **Step 4: Extend `go-oracle asts`** for `CallExpr` with any function expression, `SelectorExpr`, unary `!` and `&`, and binary `/ % && ||`.
- [ ] **Step 5: Verify.**
  - The tests pass.
  - `asts PASS (6 functions)`.
  - A fragments JSON of the Step 1 expressions, run through both printers, gives an empty diff. Keep it as `tools/oracle-fixtures/asts-exprs.json` and check it in `oracle-check.sh asts`.
- [ ] **Step 6: Commit.** Message: "Grammar: calls, selectors and the remaining Phase 1 operators".

### Task 5: Phase 1 statements

**Files:**
- Modify: `GoFips140Lean/Go/Grammar.lean`, `GoFips140Lean/Go/StmtBuilders.lean`, `tools/go-oracle/main.go`, `GoFips140Lean/Go/Sexp.lean`, `Tests/GrammarStmt.lean`, `Tests/Rejection.lean`

**Interfaces:**
- Consumes: Task 4's expressions.
- Produces: rules for
  - `a, b, … = e1, e2, …` and `a, b, … = f(…)`;
  - `a, b, … := …`, with `_` allowed as a target only;
  - `x++` and `x--`;
  - a call as a statement;
  - `var x T` for any surface type (from Task 6 for array, pointer and named types; Task 5 covers basic types, including `bool`, `uint`, `uint16`, `int8`, `int16`, `uintptr` and `rune`);
  - `return e1, e2, …`;
  - `if c { return e1, e2, … }`.

- [ ] **Step 1: Write the failing tests** in `Tests/GrammarStmt.lean`, each an exact tree:
  - `x6, x5 = bits.Mul64(x4, y)`;
  - `s0, s1, s2, s3 = t0, t1, t2, t3`;
  - `_, c := bits.Add64(a, b, 0)`;
  - `i++`;
  - `p256CmovznzU64(&x, c, a, b)` as a statement;
  - `var b bool`;
  - `return x, y`;
  - `if c { return 0, false }`.
  In `Tests/Rejection.lean`, `_ := e` (no non-blank target) and `var _ uint64` fail to parse.
- [ ] **Step 2: Run** and confirm FAIL.
- [ ] **Step 3: Implement.** Use one rule per statement shape over comma-separated lists.
- [ ] **Step 4: Extend `go-oracle asts`** for `AssignStmt` with any number of targets and values, `IncDecStmt`, `ExprStmt`, `ReturnStmt` with any number of results, and `DeclStmt` for any type. Extend `asts-exprs.json`, renamed `asts-fixtures.json`, with the Step 1 statements.
- [ ] **Step 5: Verify.**
  - The tests pass.
  - `asts PASS (6 functions)`.
  - The fixture diff is empty.
  - The gate passes.
- [ ] **Step 6: Commit.** Message: "Grammar: multi-value assignment, increments, call statements and multi-result return".

### Task 6: Types, composite literals and the header rule

**Files:**
- Modify: `DSLean/ExternalToLean/Basic.lean` and `Parsing.lean` (forbidden-token scopes, a `-- GOFIPS` change), `GoFips140Lean/Go/Grammar.lean`, `GoFips140Lean/Go/StmtBuilders.lean`, `tools/go-oracle/main.go`, `GoFips140Lean/Go/Sexp.lean`, `Tests/GrammarExpr.lean`, `Tests/Rejection.lean`, `NOTES.md`

**Interfaces:**
- Consumes: Tasks 4 and 5.
- Produces:
  - types: `T`, `pkg.T`, `[N]T`, `*T` and `[]T`;
  - composite literals: `T{…}`, `pkg.T{…}`, `[N]T{…}` and `&T{…}`, with positional elements, identifier keys, index keys, nested literals, elided inner types, and an optional trailing comma;
  - the header rule: the `if` and `for` header slots are parsed with `{` forbidden, and the reset applies only inside bracket pairs.

- [ ] **Step 1: Write the failing tests.**
  - Exact trees for:
    - `&Modulus{nat: n}`;
    - `[4]uint64{0x1, 0x2, 0x3, 0x4}`;
    - `[4]uint64{0: x}`;
    - `T{{1}, {2}}`;
    - `T{a: 1,}`;
    - `fiat.P256Element{}`;
    - `var x [4]uint64`;
    - `var p *T`.
  - Header cases:
    - `if x == (T{}) { return 1 }` parses;
    - `if x == (T{a: U{}}) { return 1 }` parses;
    - `for i := 0; i < len([4]uint64{1, 2, 3, 4}); i++ { n = n }` parses;
    - `if x == T{} { return 1 }` fails to parse, with its message pinned by `#guard_msgs`.
  - Rejection guards:
    - `(T){}` fails to parse;
    - `select{}` and `func{}` fail to parse;
    - each guard spike (b) re-pinned is rebuilt with its old and new behaviour in a comment.
- [ ] **Step 2: Run** and confirm FAIL.
- [ ] **Step 3: Implement the forbidden-token scopes in DSLean.** Add the `header` and `resetForbidden` options. Header slots are parsed `withForbidden "{"`. Restrict `withoutForbidden` to slots that sit inside a bracket pair (`(`…`)`, `[`…`]`, `{`…`}`), including `,`-separated slots within one. Describe the mechanism in `NOTES.md` and in a note in `Grammar.lean`.
- [ ] **Step 4: Implement** the type rules and composite rules. Composite heads accept a type, never a keyword or a parenthesised expression. Elided inner types are allowed only inside an outer literal.
- [ ] **Step 5: Extend `go-oracle asts`** for `CompositeLit` with element keys, `KeyValueExpr`, `ArrayType` with a length, `StarExpr` in type position, and `SelectorExpr` in type position. Extend `asts-fixtures.json`.
- [ ] **Step 6: Verify.**
  - The tests pass.
  - `asts PASS (6 functions)`.
  - The fixture diff is empty.
  - The derived `constant_time.go` `if` guards still parse, so `Tests/Derived.lean` passes.
- [ ] **Step 7: Commit.** Message: "Grammar and DSLean: types, composite literals and Go's header rule".

### Task 7: The Phase 1 set and its files

**Files:**
- Modify: `tools/fips-inventory/report.py` (a `--phase1-set` mode), `tools/fips-inventory/run.sh` (writes the set to `out/phase1-set.tsv`), `tools/manifest.py` (an optional per-file `translate` list), `tools/manifest.toml`, `tools/normalize-go.py` (`--check-scope` mode; per-package output), `tools/oracle-check.sh` (asts and bodies over the manifest), `.github/workflows/lean_action_ci.yml`
- Create: `reference/go1.24.7/<pkg>/<file>.go` for every file holding a Phase 1 function, `tools/phase1-set.tsv` (committed copy of the scanner's output), `tools/refusals.tsv`

**Interfaces:**
- Produces:
  - `out/phase1-set.tsv`: one line per Phase 1 function, `<file path below crypto/internal/>\t<receiver or ->\t<name>`, sorted.
  - `normalize-go.py --check-scope tools/phase1-set.tsv`: exits 1, listing the differences, unless the manifest's functions equal the set.
  - Manifest file entries for each new file: `path`, `sha256`, `package`, `out = "GoFips140Lean/Phase1/<Pkg>Src.lean"`, `lean_module`, `lean_namespace = "Go.Phase1.<Pkg>.Src"`, and the functions with Lean prefixes. The prefix rule is the Go name with its first letter lowered; for a method, the receiver base type is prefixed in the same way, e.g. `p256ElementAdd`.
  - `tools/refusals.tsv`: `<GoName>\t<construct>`, one line per manifest function whose `lower` is refused. `normalize-go.py --check` compares it with what `lower` reports, and any difference fails.

- [ ] **Step 1: On a go1.24.7 machine**, run `tools/fips-inventory/run.sh /usr/local/go1.24.7` with the new mode. Commit `tools/phase1-set.tsv`. Its line count must equal the Phase 1 total the report prints (323 today).
- [ ] **Step 2: Write the failing check.** `normalize-go.py --check-scope tools/phase1-set.tsv` exits 1 and lists every function missing from the manifest.
- [ ] **Step 3: Pin the files.** Copy each file from the go1.24.7 tree into `reference/go1.24.7/<pkg>/`. Record each file's sha256 in the manifest, list its Phase 1 functions, and add the fips140 license notice to `reference/go1.24.7/README` if it is not already there.
- [ ] **Step 4: Make `--emit` write one `<Pkg>Src.lean` per package** under `GoFips140Lean/Phase1/`, with `<prefix>Surface` only for each function. Import them from `GoFips140Lean.lean`.
- [ ] **Step 5: Build, then fix or record.** Run `lake build`. For each function that fails to parse, do one of two things. Either fix the grammar in the task that owns that form (reopen Tasks 4–6 by a new commit here, with a test), or record the function as a finding in `NOTES.md` and remove it from `tools/phase1-set.tsv` by a commit whose message names the function and the reason. If more than five functions are recorded this way, stop and report.
- [ ] **Step 6: Run both oracles over the manifest.**
  - `tools/oracle-check.sh asts` prints `asts PASS (<n> functions)`, where `<n>` is the manifest's function count.
  - On go1.24.7, `tools/oracle-check.sh bodies` passes with the larger file set.
  - Each disagreement is fixed on the side that is wrong, with a test.
- [ ] **Step 7: Write `tools/refusals.tsv`** from `lower`'s results, and check it with `--check`.
- [ ] **Step 8: Verify.**
  - `--check-scope` exits 0.
  - `--check` and `--selftest` pass.
  - The gate passes. The module check counts the new modules; if they hold no theorems, the theorem counts are unchanged.
  - `lake build` is warning-free.
  - CI runs `--check-scope` and both oracles over the manifest.
- [ ] **Step 9: Commit.** Commit in several commits if that helps review, for example one per package group. The last commit's message is "Pin and parse every Phase 1 function".

### Task 8: Multi-statement loop bodies

**Files:**
- Modify: `DSLean/ExternalToLean/Parsing.lean` (block-body slot, a `-- GOFIPS` change), `GoFips140Lean/Go/Grammar.lean`, `Tests/GrammarStmt.lean`, `Tests/Rejection.lean`, `NOTES.md`

**Interfaces:**
- Consumes: the final rule set from Tasks 4–7.
- Produces: `"{" x "}"` slots parse as `atomic(x:0 lookahead("}")) <|> x:60`, so a `for` body holds any number of statements.

- [ ] **Step 1: Write the failing tests.**
  - `for i := 0; i < n; i++ { v |= q; w = r }` parses to a two-statement body.
  - In `Tests/Rejection.lean`, the newline-separated body, the empty body `{ }` and `for … { v = q; }` keep their messages.
  - The guard that pinned the `;`-separated refusal is re-pinned, with its old and new behaviour in a comment.
  - Per-iteration `:=` shadowing and expression items in a body (`{ a + b; c = d }`) are tested as spike (a)'s rebuild item 10 lists.
- [ ] **Step 2: Run** and confirm FAIL.
- [ ] **Step 3: Implement** the slot change.
- [ ] **Step 4: Re-derive the argument.** The argument is that no previously accepted tree changes. Re-derive it against the final rule set: list every rule below the delimited floor (60) and every `"{" x "}"` slot in the table, and show that the `x:0` alternative only adds sequences before a `}`. Write the argument in `NOTES.md` and in the note above `stmtLevel`. Rewrite the stale one-statement prose in `Grammar.lean`, `Tests/GrammarStmt.lean` and `Tests/Rejection.lean`.
- [ ] **Step 5: Verify.**
  - Every other grammar and rejection test passes unchanged; show `git diff` of `Tests/`.
  - `asts PASS (<n> functions)` over the manifest.
- [ ] **Step 6: Commit.** Message: "DSLean: multi-statement block bodies".

### Task 9: CI budget, timing, tamper test and accounting

**Files:**
- Modify: `.github/workflows/lean_action_ci.yml`, `tools/oracle-check.sh` (`mutation-asts`), `NOTES.md`, `README.md`, `docs/design/specs/2026-10-29-phase1-grammar-frontend-design.md` (status line and Amendments), `tools/fips-inventory/blockers.py` (fragment copy brought up to date)

**Interfaces:**
- Consumes: everything above.

- [ ] **Step 1: Extend `mutation-asts`.** It takes an optional function name (`PRINT_ASTS_MUTATE_FN`) and mutates the first `(lit` in that function's line, so the planted change can land outside `subtle`. CI runs it once on a fiat function.
- [ ] **Step 2: Time the build.**
  - Measure per-function elaboration: one `lake env lean` run per generated file, plus `set_option profiler true` on the largest functions.
  - Write a table of the 20 slowest functions, with their line counts, into `NOTES.md`.
  - Add `timeout-minutes: 15` to the CI build step.
- [ ] **Step 3: Check grammar breadth.** List every surface rule no Phase 1 function uses. Drop each, or keep it with a reason, and record the list in `NOTES.md`.
- [ ] **Step 4: Account for the rebuild lists.** Add a table to `NOTES.md` covering every item on the three spike notes' "What the owning phase must rebuild" lists. Each item is either marked done, citing the commit, or assigned to piece 2, piece 3 or Phase 2 with a reason.
- [ ] **Step 5: Update `blockers.py`'s fragment copy** to the new grammar, so the inventory's "fits today" reflects parsing.
- [ ] **Step 6: Amend the spec.** Set the status line to implemented. Add an Amendments section recording the plan's "Decisions the plan makes where the spec is silent", and any finding from Task 7 Step 5.
- [ ] **Step 7: Verify every exit criterion in the spec.**
  - `--check-scope` exits 0.
  - Both oracles pass over the manifest (the bodies oracle on go1.24.7).
  - The refusal table matches.
  - The gate passes with 123 library and 10 Tests theorems, `ALLOW_NATIVE` empty, a declared count of 1 and both pins unmoved.
  - `lake build` is warning-free.
  - `lake test`, `--check` and `--selftest` pass.
  - The CI build finishes inside the budget.
  - The `017`, dotted-name, `_` and `(T){}` tests exist and pass.
- [ ] **Step 8: Commit.** Message: "Record the Phase 1 grammar's timing, breadth and rebuild accounting".
