# Spike (b): composite literals and the `if T{}` ambiguity

## Question

Can the DSLean-derived `go` grammar (`external go`, `fromExternal go`) parse
Go composite literals (positional, keyed, and `&T{…}`) into ASTs that agree
with Go's own parser, and can it apply Go's rule for an unparenthesized
`T{…}` between `if`, `for` or `switch` and its block, where Go reads the `{`
as the start of the block?

Pass criteria (plan, Task 6): `&Modulus{nat: n}` and
`[4]uint64{0x1, 0x2, 0x3, 0x4}` parse and the oracle agrees;
`if x == (T{}) { return 1 }` parses and the oracle agrees;
`if x == T{} { return 1 }` is handled as Go handles it.

"The oracle agrees" means: the s-expression that `Go/Sexp.lean`'s printer
gives for the grammar's parse equals the s-expression that
`tools/go-oracle asts` gives for go/parser's parse of the same text, with an
empty `diff`.

## What was tried

Branch `spike/composite-literals`, forked from `sdd/phase0-foundations` at
`6be9156`. Head commit: `9c0d6d308f25519e6c05ee0ac4168ac83aa8fee3`.

| commit | content |
|---|---|
| `2063aa0` | AST constructors, DSLean changes, grammar rules, builders |
| `81b4779` | oracle mappings, probe generator, printer |
| `22c183a` | re-pin three rejection guards; branch test file for the header rule and the gaps |
| `9c0d6d3` | numeral-spelling probe for the oracle |

### Input preparation

`tools/spike-composite.py` holds one table of fragment texts. From it, it
writes `Spike/Composite.lean` (one `def <name>Ast : List Go.GoStmt :=
fromExternal go "<text>"` per entry) and `Spike/fragments.json` (the same
texts in the `go-oracle asts` format, each with signature `()`). Both sides
therefore parse the same string. `asts` mode parses and does not type-check,
so `T`, `Modulus` and the other names need no declarations. The same script
writes the probes for the refused headers (`Spike/fragments-if-bare.json`,
`Spike/fragments-for-bare.json`, `Spike/go/*.go`) and for numeral spellings
(`Spike/fragments-numerals.json`).

There are 29 accepted probes: the two plan inputs; the accepted header forms
under `if` and `for`; headers Go accepts without parentheses (an array-typed
literal, a literal inside `min(…)` arguments, inside an index); one probe per
composite rule (positional and keyed, 0 to 4 elements, for named types and
for `[N]uint64`); a nested literal; `&x`; a literal under indexing and
conversion; and a literal as an index and as the right side of `s[i] = e`.
The full list is the first line of Evidence 1's `cut` output.

### Every addition on the branch

AST (`GoFips140Lean/Go/Syntax.lean`):

- `GoExpr.composite (t : GoExpr) (elems : List (Option String × GoExpr))`.
  `t` is a `var` for a named type or an `arrayType`. An element is
  `(none, e)` if positional and `(some "f", e)` if keyed by the identifier
  `f`.
- `GoExpr.addrOf (e : GoExpr)`.
- `GoExpr.arrayType (n : GoExpr) (t : GoType)`, the type `[n]t`. It is
  produced only as the type of a composite.
- `GoExpr.rejectExpr (why : String)`, which the composite builders give for
  a shape the grammar parses but the AST cannot represent.
- `composite` makes `GoExpr` a nested inductive, so `deriving DecidableEq`
  no longer applies. `DecidableEq GoExpr` is written by hand in the style of
  `GoStmt.eqDec`.

Uses of the AST that must cover every constructor:

- `Go/Semantics.lean`: `evalExpr` returns `none` for all four new
  constructors. No meaning is given to any of them.
- `Go/Analysis.lean`: `vars` collects every name mentioned; `readsStore`
  returns `true` (conservative: a loop guard refuses sooner).
- `Go/Sexp.lean`: `(composite T (ELEM …))` with `ELEM` = `(pos e)` or
  `(key "f" e)`; `(addr e)`; `(arraytype N type)`; `(reject "why")`.

Builders (`GoFips140Lean/Go/StmtBuilders.lean`):

- `mkComposite t [e1, …]` gives `composite t [(none, e1), …]` when `t` is a
  `var` or an `arrayType`, and `rejectExpr "composite literal type"`
  otherwise.
- `mkCompositeKeyed t [k1, …] [e1, …]` gives `composite t [(some k1, e1), …]`
  when every key is a `var`, `rejectExpr "composite literal key"` if a key is
  anything else, and `rejectExpr "composite literal type"` for a bad type.

Grammar (`GoFips140Lean/Go/Grammar.lean`):

- Named-type literals: trailing rules `t "{" … "}"` at `primaryLevel`, one
  per arity, positional 0 to 4 elements and keyed 1 to 4 elements, targeting
  the builders. One rule per arity because a single rule cannot fill a list
  slot from a comma-separated run.
- Array literals: leading rules `"[" n "]" "uint64" "{" … "}"`, positional 0
  to 4 elements and keyed 1 to 2, each with the new `resetForbidden` option
  (below). Element type `uint64` only.
- `"&" e` maps to `addrOf`, at `unaryLevel`.
- Both `if` rules and the `for` rule carry the new `header := true` option
  (below).

DSLean (vendored), two changes:

1. **Forbidden-token scopes** (`DSLean/ExternalToLean/Basic.lean`,
   `DSLean/ExternalToLean/Parsing.lean`). This is the change the header rule
   needs. Lean's parser has a "forbidden token" mechanism, used for
   `for x in arr do`: inside `withForbidden "do" p`, the token `do` fails
   wherever `p` would read it, unless a `withoutForbidden` lies in between;
   and a trailing parser that would start with a forbidden token is not tried
   at all, so parsing stops without consuming anything. The change uses it as
   follows:
   - A rule option `header : Bool`. With `header := true`, every category
     slot before the rule's first `"{"` atom is parsed with `{` forbidden.
   - Every other delimited slot is parsed with `withoutForbidden`. The test
     is the one the earlier DSLean change uses for precedence: any
     non-leading category slot with an atom on each side, **whatever the
     atoms are**. It does not check that the atoms are a bracket pair. So
     besides the slots Go's rule covers (inside parentheses, brackets,
     argument lists and composite braces), it also resets slots such as the
     name in `"var" x "byte"`, the key slots `"{" k ":"` and `"," k ":"`,
     and `min`'s `"(" a ","` and `"," b ")"`. When nothing is forbidden,
     `withoutForbidden` has no effect, so a rule table that never sets
     `header` parses exactly as before.
   - The wider reset is harmless on this branch. The expression rules
     reachable from a header slot are the operators, `(…)`, `x[…]`, `len`,
     `min`, the conversions, the composite rules and `&`. The only slots
     among them whose atoms are not a bracket pair are `min`'s two
     arguments and the composite keys and values, and all of these already
     sit inside parentheses or braces, where Go lifts the restriction too.
     The statement rules the `for` init slot can reach add `"var" x T`,
     whose slot `mkVarDecl` accepts only as an identifier. The review of
     the spike probed these positions and found no divergence from
     go/parser. A future rule with a slot between two non-bracket atoms
     that is reachable from a header would lift the restriction there,
     with no error; see rebuild item 1.
   - A rule option `resetForbidden : Bool`, which parses the whole rule with
     `withoutForbidden`. The `[N]uint64{…}` rules use it, because Go accepts
     an array-typed literal inside a header.
   - Lean has a parser alias for `withoutForbidden` but none for
     `withForbidden`, which takes a token argument. DSLean registers a unary
     alias `withForbiddenLBrace` (`withForbidden "{"`) in an `initialize`
     block, with identity formatter and parenthesizer aliases. The wrappers
     add no syntax node, so the elaborator's slot lookup is unchanged.
   - The first element of a pattern is never wrapped, because a leading
     category slot is how `toParserDescr` recognises a trailing rule.
2. **Hex numerals** (`DSLean/ExternalToLean/Main.lean`): numerals are decoded
   with `Lean.Syntax.decodeNatLitVal?` instead of `String.toNat?`, so
   `0x1` is read as 1. Without it, `[4]uint64{0x1, 0x2, 0x3, 0x4}` fails with
   "malformed num syntax" (Evidence 6). spike/calls makes the same change.

Oracle (`tools/go-oracle/main.go`, `asts` mode): `CompositeLit` maps to
`(composite …)`, with a named type as `(var "T")` and `[N]T` (T one of the
seven types) as `(arraytype N T)`; any other type (slice, map, struct,
selector, generic instantiation, `[...]T`, an elided type) is refused.
`KeyValueExpr` with an identifier key maps to `(key "f" e)`; any other key is
refused. Other elements map to `(pos e)`. Unary `&` maps to `(addr e)`.

Printer: `lake exe print-spike-asts` (`Spike/PrintComposite.lean`) prints
every probe with `Go.stmtsToSexp`, the printer `lake exe print-asts` uses, in
the oracle's `<name>TAB(stmt …)` format.

Tests: three guards in `Tests/Rejection.lean` are re-pinned (Evidence 5).
`Tests/SpikeComposite.lean` is new on the branch. It pins the two plan
inputs, the header cases under `if` and `for` with their messages, the
evaluator's refusal of the new constructors, and each gap listed under
"What the owning phase must rebuild", whether it is accepted or refused.

## Evidence

Lean 4.35.0. The oracle was built with go1.24.13 under `GOTOOLCHAIN=local`;
`asts` mode parses only the fragment text it is given, so the toolchain
version does not select any source. `gofmt` is the same go1.24.13.

The commands were run by a small shell script that prints `$ ` and each
command before running it with `eval`, from the repository root on
`spike/composite-literals` at `9c0d6d3` unless a `cd` is shown. The `$`
lines below are the commands exactly as run, and the output is verbatim.
Scratch files went to `/tmp/spike6/ev/`, outside the repository.

### 1. Oracle comparison: 29 probes, identical

```
$ git rev-parse HEAD
9c0d6d308f25519e6c05ee0ac4168ac83aa8fee3
$ go version
go version go1.24.13 darwin/arm64
$ rm -rf /tmp/spike6/ev && mkdir -p /tmp/spike6/ev
$ python3 tools/spike-composite.py && git status --short
$ (cd tools/go-oracle && GOTOOLCHAIN=local go build -o /tmp/go-oracle .)
$ rm -f .lake/build/bin/print-spike-asts && lake build print-spike-asts 2>&1 | tail -1
Build completed successfully (43 jobs).
$ /tmp/go-oracle asts Spike/fragments.json > /tmp/spike6/ev/oracle.txt; echo "oracle exit $?"
oracle exit 0
$ .lake/build/bin/print-spike-asts > /tmp/spike6/ev/lean.txt; echo "printer exit $?"
printer exit 0
$ diff /tmp/spike6/ev/oracle.txt /tmp/spike6/ev/lean.txt; echo "diff exit $?"
diff exit 0
$ wc -l /tmp/spike6/ev/oracle.txt /tmp/spike6/ev/lean.txt
      29 /tmp/spike6/ev/oracle.txt
      29 /tmp/spike6/ev/lean.txt
      58 total
$ shasum -a 256 /tmp/spike6/ev/oracle.txt /tmp/spike6/ev/lean.txt
0656baba39ba6cc61d0fb974e8d203a19093a6c7ebee7d75c591ef0484a5acae  /tmp/spike6/ev/oracle.txt
0656baba39ba6cc61d0fb974e8d203a19093a6c7ebee7d75c591ef0484a5acae  /tmp/spike6/ev/lean.txt
$ cut -f1 /tmp/spike6/ev/lean.txt | tr "\n" " "; echo
modulus array4 ifParen forParen ifArray ifMinArg ifIndex ifParenKeyed ifAddrParen pos0 pos1 pos2 pos3 pos4 key1 key2 key3 key4 arr0 arr1 arr2 arr3 arr4 arrKey1 arrKey2 nested addrVar inExpr assignIdx 
$ grep -E "^(modulus|array4|ifParen|forParen|ifArray|ifMinArg)\t" /tmp/spike6/ev/lean.txt
modulus	((ret (addr (composite (var "Modulus") ((key "nat" (var "n")))))))
array4	((ret (composite (arraytype (lit 4) uint64) ((pos (lit 1)) (pos (lit 2)) (pos (lit 3)) (pos (lit 4))))))
ifParen	((ifreturn (bin eq (var "x") (composite (var "T") ())) (lit 1)))
forParen	((forcount "i" (composite (var "T") ()) ((assign "n" (var "n")))))
ifArray	((ifreturn (bin eq (var "x") (composite (arraytype (lit 2) uint64) ((pos (lit 1)) (pos (lit 2))))) (lit 1)))
ifMinArg	((ifreturn (bin eq (var "x") (min (composite (var "T") ()) (var "y"))) (lit 1)))
```

**The diff output is empty.** The generator left the tree clean (empty
`git status --short`), so the probes compared are the committed ones. The
fragment texts are `return &Modulus{nat: n}`,
`return [4]uint64{0x1, 0x2, 0x3, 0x4}`, `if x == (T{}) { return 1 }` and
`for i := 0; i < (T{}); i++ { n = n }` for the first four lines; the rest
are in `tools/spike-composite.py`.

### 2. The comparison fails when one side's input changes

One literal was changed on the oracle side only, in a copy of
`Spike/fragments.json`. `Spike/Composite.lean` and `lean.txt` were left as
they were.

```
$ grep -c "0x4" Spike/fragments.json
1
$ perl -pe "s/0x4\\}/0x5}/" Spike/fragments.json > /tmp/spike6/ev/fragments-mut.json
$ diff Spike/fragments.json /tmp/spike6/ev/fragments-mut.json
10c10
<   "fragment": "return [4]uint64{0x1, 0x2, 0x3, 0x4}"
---
>   "fragment": "return [4]uint64{0x1, 0x2, 0x3, 0x5}"
$ /tmp/go-oracle asts /tmp/spike6/ev/fragments-mut.json > /tmp/spike6/ev/oracle-mut.txt; echo "oracle exit $?"
oracle exit 0
$ diff /tmp/spike6/ev/oracle-mut.txt /tmp/spike6/ev/lean.txt; echo "input-mutated diff exit $?"
2c2
< array4	((ret (composite (arraytype (lit 4) uint64) ((pos (lit 1)) (pos (lit 2)) (pos (lit 3)) (pos (lit 5))))))
---
> array4	((ret (composite (arraytype (lit 4) uint64) ((pos (lit 1)) (pos (lit 2)) (pos (lit 3)) (pos (lit 4))))))
input-mutated diff exit 1
```

Only line 2 (`array4`) differs.

### 3. What Go's parser does with the unparenthesized header

`go-oracle asts` builds `package p\nfunc F() {\n<fragment>\n}\n`, so the
fragment is on line 3, inside a function body, and the message is
go/parser's (`ParseFile` mode 0, first error and a count).
`Spike/go/*.go` put the same header in a whole file, at line 4 after a tab,
for `gofmt -e`, which prints every error.

```
$ /tmp/go-oracle asts Spike/fragments-if-bare.json; echo "exit $?"
go-oracle: asts: ifBare: does not parse: ifBare.go:3:13: expected ';', found '{' (and 1 more errors)
exit 1
$ /tmp/go-oracle asts Spike/fragments-for-bare.json; echo "exit $?"
go-oracle: asts: forBare: does not parse: forBare.go:3:18: expected ';', found '{' (and 1 more errors)
exit 1
$ gofmt -e Spike/go/if_bare.go; echo "exit $?"
Spike/go/if_bare.go:4:14: expected ';', found '{'
Spike/go/if_bare.go:5:2: expected declaration, found 'return'
exit 2
$ gofmt -e Spike/go/for_bare.go; echo "exit $?"
Spike/go/for_bare.go:4:19: expected ';', found '{'
Spike/go/for_bare.go:5:2: expected '{', found 'return'
Spike/go/for_bare.go:5:2: expected operand, found 'return'
Spike/go/for_bare.go:6:3: expected ';', found 'EOF'
Spike/go/for_bare.go:6:3: expected '}', found 'EOF'
exit 2
$ gofmt -e Spike/go/switch_bare.go; echo "exit $?"
Spike/go/switch_bare.go:4:18: expected ';', found '{'
Spike/go/switch_bare.go:5:2: expected declaration, found 'return'
exit 2
```

The fragments are `if x == T{} { return 1 }` and
`for i := 0; i < T{}; i++ { n = n }`. **go/parser fails on both**, as the
plan predicted. In the `if` case it reads `if x == T` as the header and `{}`
as the (empty) block, and fails at column 13, the second `{`. In the `for`
case it reads `i < T` as the condition and fails at column 18, the `{` after
`T`, where it wants the `;` before the post statement. `switch` fails in the
same way; the branch grammar has no `switch` rule (below).

### 4. What the grammar does with the same headers

```
$ cat > /tmp/spike6/ev/Bare.lean <<'EOF'
import GoFips140Lean.Go.Grammar
#check (fromExternal go "if x == T{} { return 1 }" : List Go.GoStmt)
#check (fromExternal go "for i := 0; i < T{}; i++ { n = n }" : List Go.GoStmt)
#check (fromExternal go "if p == &T{} { return 1 }" : List Go.GoStmt)
#eval (fromExternal go "(T){}" : Go.GoExpr)
EOF
$ lake env lean /tmp/spike6/ev/Bare.lean; echo "exit $?"
/tmp/spike6/ev/Bare.lean:2:8: error: Syntax error in input: some (expected 'panic' or 'return')
/tmp/spike6/ev/Bare.lean:3:8: error: Syntax error in input: some (expected ';')
/tmp/spike6/ev/Bare.lean:4:8: error: Syntax error in input: some (expected 'panic' or 'return')
Go.GoExpr.composite (Go.GoExpr.var "T") []
exit 1
```

**The grammar refuses both headers at parse time, as go/parser does.** It
reads the header as `x == T` (resp. `i < T`), as Go does, and fails at the
next token it cannot use. The messages differ from Go's, and so does the
failing token in the `if` case: the grammar's `if` rules require `return`
or `panic` right after the `{`, so, as the message says, it stops at the `}`
of `T{}`, where Go accepts `{}` as an empty block and fails one token later.
DSLean's message carries no position. `&T{}` in a header is refused
in the same way. `Tests/SpikeComposite.lean` pins all three messages with
`#guard_msgs`, and also pins the accepted forms: `(T{})` under `if` and
`for`, `[2]uint64{1, 2}` in an `if` header (Go accepts it), and the
unchanged parse of `if x == y { return 1 }`. Evidence 1 shows the oracle
agreeing on the accepted forms.

The last line is a gap: `(T){}` parses as `T{}`, while go/parser rejects
it:

```
$ gofmt -e Spike/go/paren_type.go; echo "exit $?"
Spike/go/paren_type.go:4:8: cannot parenthesize type in composite literal
exit 2
```

The grammar erases parentheses (`"(" e ")" <==> e`), so the builder cannot
tell the two apart. `evalExpr` refuses the result, as it refuses every
composite on this branch, but the parser does not.

**`switch`.** The grammar on this branch has no `switch` rule, before or
after the spike (`Tests/Rejection.lean` pins `switch v { … }` as a parse
failure, unchanged). The rule does not apply until a `switch` rule exists.
When one is added, its tag slot needs `header := true` like the `if` and
`for` rules.

### 5. Without the header rule, the composite rules break `if` and `for`

To show that the DSLean change is needed, the three `(header := true)`
options were removed in a throwaway worktree of the branch head, outside the
repository:

```
$ git worktree add --detach /tmp/spike6/nohdr HEAD 2>&1 | tail -1
HEAD is now at 9c0d6d3 spike/composite-literals: add the numeral-spelling probe for the oracle
$ cp -R .lake /tmp/spike6/nohdr/ && cd /tmp/spike6/nohdr
$ sed -i '' 's/ (header := true)$//' GoFips140Lean/Go/Grammar.lean && git diff --stat
 GoFips140Lean/Go/Grammar.lean | 6 +++---
 1 file changed, 3 insertions(+), 3 deletions(-)
$ cat > /tmp/spike6/ev/Control.lean <<'EOF'
import GoFips140Lean.Go.Grammar
#eval (fromExternal go "if x == y { return 1 }" : List Go.GoStmt)
#eval (fromExternal go "if x == T{} { return 1 }" : List Go.GoStmt)
#eval (fromExternal go "for i := 0; i < n; i++ { n = n }" : List Go.GoStmt)
#eval (fromExternal go "for i := 0; i < T{}; i++ { n = n }" : List Go.GoStmt)
EOF
$ lake build GoFips140Lean.Go.Grammar 2>&1 | tail -1
Build completed successfully (19 jobs).
$ lake env lean /tmp/spike6/ev/Control.lean; echo "exit $?"
/tmp/spike6/ev/Control.lean:2:7: error: Syntax error in input: some (unexpected end of input; expected '{')
/tmp/spike6/ev/Control.lean:3:7: error: Syntax error in input: some (unexpected end of input; expected '{')
[Go.GoStmt.forCount "i" (Go.GoExpr.var "n") [Go.GoStmt.assign "n" (Go.GoExpr.var "n")]]
[Go.GoStmt.forCount "i" (Go.GoExpr.composite (Go.GoExpr.var "T") []) [Go.GoStmt.assign "n" (Go.GoExpr.var "n")]]
exit 1
$ lake test > /tmp/spike6/ev/nohdr-test.txt 2>&1; echo "lake test exit $?"
lake test exit 1
$ grep "^✖" /tmp/spike6/ev/nohdr-test.txt
✖ [35/46] Building Tests.SpikeComposite (3.5s)
✖ [36/46] Building GoFips140Lean.Fips140.SubtleSrc (3.5s)
✖ [43/46] Building Tests.GrammarStmt (3.7s)
✖ [45/46] Building Tests.Rejection (3.7s)
$ grep -c "^error: " /tmp/spike6/ev/nohdr-test.txt
52
$ grep "^error: GoFips140Lean" /tmp/spike6/ev/nohdr-test.txt
error: GoFips140Lean/Fips140/SubtleSrc.lean:79:2: Syntax error in input: some (expected '{')
error: GoFips140Lean/Fips140/SubtleSrc.lean:203:2: Syntax error in input: some (expected '}' or go)
$ cd /Users/thomasreynolds/go-fips140-lean && git worktree remove --force /tmp/spike6/nohdr && git worktree list && git status --short
/Users/thomasreynolds/go-fips140-lean  9c0d6d3 [spike/composite-literals]
```

Without the rule, the trailing composite rule takes the `{` of every
`if c { … }`: `y { return 1 }` is parsed as a one-element literal of type
`y`, and the `if` rule then finds no `{`. The ordinary guard
`if x == y { return 1 }` fails, the derived `constant_time.go` bodies in
`SubtleSrc.lean` fail, and `for i := 0; i < T{}; i++ { … }` is accepted,
which Go rejects. (The `for` body is not affected only because `i++` comes
before its `{`.) The header rule is therefore not optional once composite
literals exist.

### 6. Numerals: what the DSLean numeral change makes parse

At the branch head:

```
$ cat > /tmp/spike6/ev/Nums.lean <<'EOF'
import GoFips140Lean.Go.Grammar
import GoFips140Lean.Go.Sexp
#eval IO.println (Go.stmtsToSexp (fromExternal go "a := 0x1F; b := 0o17; c := 0b101; d := 1_000; e := 017"))
EOF
$ lake env lean /tmp/spike6/ev/Nums.lean; echo "exit $?"
((define "a" (lit 31)) (define "b" (lit 15)) (define "c" (lit 5)) (define "d" (lit 1000)) (define "e" (lit 17)))
exit 0
$ /tmp/go-oracle asts Spike/fragments-numerals.json; echo "exit $?"
numerals	((define "a" (lit 31)) (define "b" (lit 15)) (define "c" (lit 5)) (define "d" (lit 1000)) (define "e" (lit 15)))
exit 0
```

One literal at a time, at the branch head and then at `6be9156` (before the
spike) in a throwaway worktree:

```
$ cat > /tmp/spike6/ev/Nums1.lean <<'EOF'
import GoFips140Lean.Go.Grammar
#eval (fromExternal go "0x1F" : Go.GoExpr)
#eval (fromExternal go "0o17" : Go.GoExpr)
#eval (fromExternal go "0b101" : Go.GoExpr)
#eval (fromExternal go "1_000" : Go.GoExpr)
#eval (fromExternal go "017" : Go.GoExpr)
EOF
$ lake env lean /tmp/spike6/ev/Nums1.lean; echo "exit $?"
Go.GoExpr.lit 31
Go.GoExpr.lit 15
Go.GoExpr.lit 5
Go.GoExpr.lit 1000
Go.GoExpr.lit 17
exit 0
$ git worktree add --detach /tmp/spike6/base 6be9156 2>&1 | tail -1
HEAD is now at 6be9156 Check every derived AST against go/parser
$ cp -R .lake /tmp/spike6/base/ && cd /tmp/spike6/base
$ lake build GoFips140Lean.Go.Grammar 2>&1 | tail -1
Build completed successfully (19 jobs).
$ lake env lean /tmp/spike6/ev/Nums1.lean; echo "exit $?"
/tmp/spike6/ev/Nums1.lean:2:7: error: Internal assertion failed: malformed num syntax
/tmp/spike6/ev/Nums1.lean:3:7: error: Internal assertion failed: malformed num syntax
/tmp/spike6/ev/Nums1.lean:4:7: error: Internal assertion failed: malformed num syntax
Go.GoExpr.lit 1000
Go.GoExpr.lit 17
exit 1
$ cd /Users/thomasreynolds/go-fips140-lean && git worktree remove --force /tmp/spike6/base && git worktree list
/Users/thomasreynolds/go-fips140-lean  9c0d6d3 [spike/composite-literals]
```

The change makes `0x…`, `0o…` and `0b…` parse; they were refused before,
at elaboration. All three agree with go/parser. **`017` disagrees, before
and after the spike:** Go reads a leading-zero literal as octal (15), and
both DSLean decoders read it as decimal (17). The oracle comparison catches
it, as the line above shows, but the grammar accepts it. This is
pre-existing, not introduced by the spike; it is listed for the rebuild.

### 7. `lake test` on the branch

The first run, after the grammar changes (at `81b4779`) and before any test
edit, failed in `Tests/Rejection.lean` only. Shortened: the command filtered
out the progress (`✔`, `ℹ`), `info:` and `trace` lines; nothing else was
cut.

```
$ cd /Users/thomasreynolds/go-fips140-lean && lake test 2>&1 | grep -v "^✔\|^ℹ\|^info:\|^trace" > /tmp/spike6/lake-test-1.txt; echo "exit ${pipestatus[1]}"; wc -l /tmp/spike6/lake-test-1.txt; cut -c1-400 /tmp/spike6/lake-test-1.txt | head -80
exit 1
      28 /tmp/spike6/lake-test-1.txt
✖ [43/45] Building Tests.Rejection (6.0s)
error: Tests/Rejection.lean:479:8: Syntax error in input: some (expected forbidden token)
error: Tests/Rejection.lean:478:0: ❌️ Docstring on `#guard_msgs` does not match generated message:

- error: Syntax error in input: some (expected go)
+ error: Syntax error in input: some (expected forbidden token)
error: Tests/Rejection.lean:518:7: Type mismatch
  mkComposite (GoExpr.var "select") []
has type
  GoExpr
but is expected to have type
  List GoStmt
error: Tests/Rejection.lean:517:0: ❌️ Docstring on `#guard_msgs` does not match generated message:

- error: Syntax error in input: unexpected trailing characters { }
+ error: Type mismatch
+   mkComposite (GoExpr.var "select") []
+ has type
+   GoExpr
+ but is expected to have type
+   List GoStmt
error: Tests/Rejection.lean:579:0: ❌️ Docstring on `#guard_msgs` does not match generated message:

- error: Syntax error in input: some (expected go)
+
Some required targets logged failures:
- Tests.Rejection
error: build failed
```

(This command was typed directly, not run through the script. What is shown
is its whole output; no line reached the 400-character cut.)

Commit `22c183a` re-pins these three guards. Each re-pin, with its old and
new behaviour:

| input | old behaviour (at `6be9156`) | new behaviour (on the branch) |
|---|---|---|
| `for { v = q }` | parse failure, `some (expected go)` | parse failure, `some (expected forbidden token)`: the `for` rule's init slot is now a header slot, and the parser stops at the forbidden `{` |
| `select { }` as a statement list | parse failure, `unexpected trailing characters { }` | **parses**, as the empty composite literal `select{}` (a `GoExpr`), and is refused at elaboration with the type mismatch above. As a `GoExpr` it is accepted by the parser, and `evalExpr` returns `none` (new guard) |
| `&b` | parse failure, `some (expected go)` | **parses**, to `addrOf (var "b")`; `evalExpr` returns `none` (new guard). The refusal has moved from the parser to the evaluator |

Every other guard in `Tests/` passed unchanged, including the slicing guard
`x[1:2]` (still `some (expected ']')`) and `[]byte{1, 2}` (still
`some (expected go)`). After the re-pin, with the test build products
removed so that every test module is elaborated again:

```
$ git rev-parse HEAD
9c0d6d308f25519e6c05ee0ac4168ac83aa8fee3
$ rm -rf .lake/build/lib/lean/Tests .lake/build/ir/Tests
$ lake test > /tmp/spike6/ev/lake-test-fresh.txt 2>&1; echo "lake test exit $?"
lake test exit 0
$ grep -c "Built Tests\." /tmp/spike6/ev/lake-test-fresh.txt
13
$ grep -E "Built Tests\.(Rejection|SpikeComposite|GrammarStmt|GrammarExpr)|^error|✖" /tmp/spike6/ev/lake-test-fresh.txt
✔ [38/46] Built Tests.SpikeComposite (6.5s)
✔ [43/46] Built Tests.GrammarStmt (6.7s)
✔ [44/46] Built Tests.Rejection (6.7s)
✔ [45/46] Built Tests.GrammarExpr (6.8s)
```

All 13 test modules (the 12 on `sdd/phase0-foundations` and
`Tests/SpikeComposite.lean`) were rebuilt; there is no error. The existing
AST oracle also still passes on the branch:

```
$ tools/oracle-check.sh asts 2>&1 | tail -1
oracle-check: asts PASS (6 functions)
```

### 8. The axiom gate on the branch

```
$ tools/check-axioms.sh 2>&1 | grep FAIL
axiom gate: FAIL — [trusted] GoFips140Lean/Go/Semantics.lean has sha256 c6f8796509b8d445e94befae13451c5819f78ab40a6d58ab64c863c86811e0b1, recorded 360ad512f4f3dcb95d09ff86075c38717eb0dac825d47f8670b2aa69a4720155.
axiom gate: FAIL
```

Expected: the new constructors force new `evalExpr` cases, all refusals.
The branch is not merged, and nothing on `sdd/phase0-foundations` changes
`Semantics.lean`.

### 9. Constructs that newly parse on the branch

| construct | example | refused by | measured in |
|---|---|---|---|
| composite literal with a named type | `T{1}`, `Modulus{nat: n}` | `evalExpr` (`none`) | `Tests/SpikeComposite.lean` |
| array literal, `[N]uint64` only | `[4]uint64{1}` | `evalExpr` | same |
| address-of | `&x`, `&T{}` | `evalExpr` | same; `Tests/Rejection.lean` |
| any identifier as a type, including Go keywords | `select{}` | `evalExpr`; as a statement, elaboration | `Tests/Rejection.lean` |
| a parenthesized type | `(T){}`, parsed as `T{}` | `evalExpr` only. **Not refused by the parser; go/parser rejects it** | Evidence 4 |
| a dotted type name | `big.Int{}`, parsed as `composite (var "big.Int") []` | `evalExpr`; the oracle refuses a selector type | `Tests/SpikeComposite.lean` |
| a non-identifier key | `[4]uint64{0: x}` | builder gives `rejectExpr`; `evalExpr` | same |
| a non-name type | `len(x){}` | builder gives `rejectExpr`; `evalExpr` | same |
| hex, octal `0o`, binary `0b` numerals | `0x1F` | not refused: legal Go, and the oracle agrees | Evidence 6 |

As with every expression, a composite or `&` in a position that is never
evaluated (dead code, a zero-iteration loop body) is not refused at all.
`containsReject` looks only for `rejectStmt` and does not see `rejectExpr`.

## Verdict

**Feasible with the stated change.**

The stated change is DSLean change 1, forbidden-token scopes: the `header`
rule option (slots before a rule's first `{` are parsed with `{`
forbidden), `withoutForbidden` on every other delimited slot, the
`resetForbidden` rule option, and the `withForbiddenLBrace` parser alias
that DSLean registers. DSLean change 2, hex numerals, is a precondition for
the plan's array input and for every hex literal in fips140.

With these and the grammar rules listed above:

- `&Modulus{nat: n}` and `[4]uint64{0x1, 0x2, 0x3, 0x4}` parse, and the
  printed ASTs are identical to go/parser's (Evidence 1), as are those of
  27 further probes covering every composite rule, nesting, and literals in
  operand, index and assignment positions.
- `if x == (T{}) { return 1 }` parses, and the oracle agrees (Evidence 1).
  So does the same under `for`.
- `if x == T{} { return 1 }` is refused by the parser, as go/parser refuses
  it, with the header read the same way (`x == T`). The messages and the
  reported position differ (Evidence 3 and 4). The same holds under `for`.
  The branch grammar has no `switch`.
- go/parser: `ifBare.go:3:13: expected ';', found '{' (and 1 more errors)`.
- grammar: `Syntax error in input: some (expected 'panic' or 'return')`.

Without the header rule, adding composite literals breaks every `if` guard
and the derived `constant_time.go` bodies (Evidence 5), so the change is
not optional.

The branch also leaves gaps, listed below. One of them matters for
fidelity: `(T){}` parses as `T{}`, where go/parser rejects it. The
evaluator refuses it today only because it refuses every composite.

## What the owning phase must rebuild

Nothing from `spike/composite-literals` is merged. The phase that adopts
composite literals must rebuild the following on its own branch, under
review:

1. **DSLean change 1, forbidden-token scopes**, as a recorded `-- GOFIPS`
   change in `DSLean/ExternalToLean/Basic.lean` (the `header` and
   `resetForbidden` options) and `DSLean/ExternalToLean/Parsing.lean`
   (`addForbiddenScopes`, `wrapInAlias`, and the `initialize` block that
   registers `withForbiddenLBrace` with its formatter and parenthesizer
   aliases). The note in `Go/Grammar.lean` and `NOTES.md` should describe
   the mechanism. **Restrict the `withoutForbidden` reset to slots inside a
   bracket pair** (`(`…`)`, `[`…`]`, `{`…`}`, including slots separated by
   `,` within one), rather than every slot with an atom on each side, as on
   the branch. Without that, a future rule with a slot between two
   non-bracket atoms, reachable from a header, would lift the header
   restriction there with no error.
2. **DSLean change 2, numerals**: `Syntax.decodeNatLitVal?` in
   `elabExternal`'s `num` branch. Also on spike/calls's list.
3. **Legacy octal literals**: `017` is 15 in Go and 17 here, before and
   after the spike (Evidence 6). Either refuse a leading-zero literal of
   more than one digit or decode it as octal. Add a rejection or grammar
   guard.
4. **The AST constructors** `composite`, `addrOf`, `arrayType`,
   `rejectExpr`, and the hand-written `DecidableEq GoExpr`. `Semantics.lean`
   changes with them, so the work goes through the sha-pin ceremony. No
   meaning is given to any of them on the branch. (spike/calls adds `addrOf`
   too; the two should be merged into one constructor.)
5. **The grammar rules**: the named-type composite rules, the
   `[N]uint64{…}` rules with `resetForbidden`, `"&" e`, and
   `header := true` on both `if` rules and the `for` rule. A future
   `switch` rule needs `header := true` on its tag slot.
6. **The builders** `mkComposite`, `mkCompositeKeyed`, `keyNames` and
   `isCompositeType`, and `containsReject` extended to find `rejectExpr` at
   any depth, so a refused composite in dead code is seen.
7. **The oracle mappings** for `CompositeLit`, identifier-keyed
   `KeyValueExpr`, `[N]T` array types and unary `&`, and the three re-pinned
   `Tests/Rejection.lean` guards (Evidence 7).
8. **Known gaps in the spike grammar** that real fips140 code will hit:
   - **Parenthesized types are not refused**: `(T){}` parses as `T{}`;
     go/parser rejects it ("cannot parenthesize type in composite
     literal"). Fixing it needs the grammar to keep a parenthesis marker on
     a parenthesized primary, or a separate rule.
   - **Element forms**: fixed arity, 0 to 4 elements for named types, 0 to
     4 positional and 1 to 2 keyed for arrays. No trailing comma (`T{1,}`
     fails), which gofmt writes in every multi-line literal. Multi-line
     literals will also need the normalizer not to insert `;` inside braces
     (not measured).
   - **Key kinds**: only identifier keys (struct fields). An index key
     (`[4]uint64{0: x}`) gives `rejectExpr`; map keys are not supported.
     Mixed keyed and positional elements do not parse.
   - **Nesting**: nested literals with an explicit type work (probe
     `nested`). An elided inner type does not parse (measured: `T{{1}}`).
   - **Types**: named types and `[N]uint64` only. Other array element
     types (measured: `[4]uint32{1}`), slice types (measured: `[]uint64{1}`),
     map types, struct types, `[...]T` and generic instantiations have no
     rule. A generic instantiation `T[P]{}` would reach the builder as an
     `index` and get `rejectExpr`, as `len(x){}` does (not measured
     separately). A dotted name such as `big.Int{}`
     parses to `composite (var "big.Int") []` (Lean's identifier absorbs the
     dot), where go/parser has a selector; the branch oracle refuses a
     selector type, so the two cannot agree silently.
   - **Keywords as types**: any identifier can head a literal, including a
     Go keyword the grammar does not reserve (measured: `select{}`).
9. **Input preparation**: the probe texts are hand-written single-line
   fragments. `tools/spike-composite.py` shows the shape; the owning phase
   should take real fips140 bodies through `tools/manifest.toml` and
   `normalize-go.py --emit` instead.
