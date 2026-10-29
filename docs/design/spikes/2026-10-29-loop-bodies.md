# Spike (a): multi-statement loop bodies

## Question

Can a fifth local change to DSLean let the `go` grammar (`external go`,
`fromExternal go`) accept a `for` loop whose body is a `;`-separated
sequence, `for … { s1; s2 }`, without a precedence regression anywhere?

On `sdd/phase0-foundations` the `for` rule's body slot sits between the atoms
`"{"` and `"}"`, so DSLean gives it the delimited-slot floor of 60, and the
sequencing rule `a ";" b` has node precedence 59 (`seqLevel = -1`). The body
slot therefore refuses a sequence and a loop body holds one statement
(`Go/Grammar.lean`, the note above `stmtLevel`).

Pass criteria (plan, Task 7):

1. SHA-256 `blockGeneric`'s first message-schedule loop
   (`for i := 0; i < 16; i++ { j := i * 4; w[i] = … }`) and AES
   `encryptBlockGeneric`'s round loop, with its final multi-assignment
   removed, parse, and the oracle agrees with both.
2. `lake test` passes on the branch with every existing grammar test and
   rejection guard unchanged. A precedence regression anywhere fails the
   spike. The one permitted exception is a guard whose only purpose was to
   pin the multi-statement braced-sequence refusal that the change removes;
   it may be re-pinned, and is listed below with its old and new behaviour.

"The oracle agrees" means: the s-expression that `Go/Sexp.lean`'s printer
gives for the grammar's parse equals the s-expression that
`tools/go-oracle asts` gives for go/parser's parse of the same text, with an
empty `diff`.

Inputs, byte-exact from go1.24.7, checked in on the branch under
`reference/go1.24.7/`:

| file | go1.24.7 path | sha256 |
|---|---|---|
| `sha256block.go` | `src/crypto/internal/fips140/sha256/` | `06593b9923133e79710f4ea86f4c2f127acfee7009f0fe6a0e742a58e2966401` |
| `aes_generic.go` | `src/crypto/internal/fips140/aes/` | `a33d0a61c315c185f168987c7a2f4035d78b1059e9981cf750b7bdf15f91af08` |

## What was tried

Branch `spike/loop-bodies`, forked from `sdd/phase0-foundations` at
`6be9156`. Head commit: `f3ba5145575bfed85334e8879075eb0be976166d`.

| commit | content |
|---|---|
| `d180879` | the DSLean change (the loop-body change), and a comment in `Go/Grammar.lean` |
| `c5896cf` | the two pinned inputs, the input generator, probes, printer, oracle selector mapping |
| `f3ba514` | re-pin the one rejection guard that pinned the `;`-separated loop-body refusal |

### The loop-body change (the change that answers the question)

`DSLean/ExternalToLean/Parsing.lean`, in `addPrecedences`, marked
`-- GOFIPS (spike/loop-bodies)`. A category slot whose atom before is exactly
`"{"` and whose atom after is exactly `"}"` (`isBlockBody`) is no longer
given the plain delimited floor `x:60`. It is parsed as

```
atomic(x:0 lookahead("}")) <|> x:60
```

- The first alternative parses the slot at precedence 0, which admits the
  sequencing node (59), and is kept only if the next token is the closing
  `}`.
- If the first alternative fails in any way (a failure after consuming
  input, a failure at the start, or a stop before a token other than `}`),
  `atomic` resets the position and the second alternative runs. The second
  alternative is the slot exactly as it was before the change, `x:60`. The
  rule then parses, or fails, as it did before.
- `atomic`, `lookahead` and `<|>` add no node to the parsed tree, so
  DSLean's positional slot lookup in the elaborator is unchanged.
- The check is on the two atoms' text, not only on "an atom on each side".
  In the whole project (the `go` table, `DSLean/Examples.lean`,
  `Tests/DSLeanSmoke.lean`, `Tests/InductiveTarget.lean`), the `for` rule's
  `body` is the only slot between `"{"` and `"}"`. The `if` rules'
  `"{" "return" e "}"` slot has `"return"` before it and is not affected.

Why the first alternative cannot change a tree that parsed before. In the
`go` table every leading rule has node precedence 1024 (DSLean's
`declareExternalSyntax`), and every trailing rule has `60 + k` with
`k ∈ {0, 4, 6, 8, 12}` (statements, comparisons, `+ - | ^`, `* << >> & &^`,
indexing), except the sequencing rule at `60 + (-1) = 59`.
Lowering the slot's minimum precedence from 60 to 0 therefore admits exactly
one more rule, `a ";" b`. A body with no `;` at its own level parses to the
same tree at 0 as at 60. A body that parsed before reaches `}` with no `;`
left at its level, so the first alternative gives the old tree. Every input
the first alternative does not accept goes to the old parser. When both
alternatives fail at the slot's first token they fail with the same parser
on the same token, so the merged message is the old one (Evidence 3 shows
`for … { }` still gives `some (expected go)`).

Why the `<|>` fallback is needed: the plain change, the slot as `x:0` alone,
changes one guard that has nothing to do with multi-statement bodies
(Evidence 5).

`Go/Grammar.lean`: a comment above the `for` rule says that its `body` is
the only slot the change applies to. No grammar rule is added or changed.

### Supporting additions (not part of the loop-body change)

1. **Oracle selector mapping** (`tools/go-oracle/main.go`, `asts` mode). The
   AES loop header is `for r := 0; r < c.rounds-1; r++`. Lean's identifier
   token absorbs the dot, so the grammar reads `c.rounds` as
   `var "c.rounds"`; this is the behaviour on `6be9156` and is not changed
   by the spike. go/parser gives a `SelectorExpr`, which the oracle refused.
   The branch maps a `SelectorExpr` whose operand is an identifier to
   `(var "x.f")`, and still refuses any other selector. A Go identifier
   cannot contain a dot, so `(var "c.rounds")` from the oracle can only come
   from a selector; the mapping loses no information. The mapping gives
   `c.rounds` no meaning, but the evaluator does not refuse dotted names
   either: it treats `c.rounds` as an ordinary variable name. On `6be9156`,
   `c.f := uint32(3); return c.f` evaluates to `ok (u32 3)`, although Go
   rejects that program; a read of an unbound `c.f` gives `typeError`
   (Evidence 7). This is pre-existing on the kept grammar, not introduced by
   the spike. The evaluator refuses the AES loop (Evidence 6), but the cause
   of that refusal was not measured, so it is not evidence that the dotted
   name is refused.
2. **Pinned inputs** under `reference/go1.24.7/`, with a README entry.
3. **Input generator** `tools/spike-loops.py`. It checks both shas, takes
   each function body with `tools/normalize-go.py`'s `extract_body`, cuts the
   loop from its exact header line to the line whose `}` closes it (brace
   depth from `normalize-go.py`'s `net_depth`), applies the one removal below
   to the AES loop, and passes the result through `normalize-go.py`'s
   `mechanical` (comment removal, tab expansion, dedent, `;` between
   statements) and nothing else. It writes `Spike/Loops.lean` (one
   `def <name>Ast : List Go.GoStmt := fromExternal go "<text>"` per entry)
   and `Spike/fragments.json` (the same texts for `go-oracle asts`, each
   with signature `()`). Both sides parse the same Python string. `asts`
   mode parses and does not type-check, so `w`, `p`, `te0`, `xk` and the
   rest need no declarations.
4. **Probes** in the same table: 10 precedence-sensitive single statements
   (`x = a | b << 3`, `x = a + b & c`, `x = a ^ b | c`, `x = a - b - c`,
   `if a == b & c { return 1 }`, `if a + 1 < b << 2 { return a }`,
   `s[i + 1] = ^a & b | c`, `x = -a * b`, `j := i * 4`, `k += 4`), four
   single-statement loops (one with an index body, one between two
   statements, one nested), and four multi-statement loops (two and three
   statements, one with an `if` guard in the body, one nested with
   multi-statement bodies at both levels).
5. **Printer** `lake exe print-spike-asts` (`Spike/PrintLoops.lean`), which
   prints every entry with `Go.stmtsToSexp`, the printer
   `lake exe print-asts` uses, in the oracle's `<name>TAB(stmt …)` format.
   `lakefile.toml` gains the `Spike` library and this executable.

No AST constructor, builder, grammar rule or `Semantics.lean` line is added
or changed. The two inputs need no construct the grammar lacks on `6be9156`:
neither loop contains a hex literal, and the byte-to-`uint32` and
`uint8` conversions, shifts, index expressions, `j := i * 4` and `k += 4`
all have rules already. So no hex-numeral change was made.

### The one edit to the inputs

The AES round loop's last statement is removed. In `tools/spike-loops.py`
the removed text is this line, newline included, and it must occur exactly
once in the loop:

```
REMOVED_LINE = "\t\ts0, s1, s2, s3 = t0, t1, t2, t3\n"
```

That is line 67 of `aes_generic.go`: two tabs, then
`s0, s1, s2, s3 = t0, t1, t2, t3`. Nothing else in either input is changed.
The SHA-256 loop is taken whole.

### The one re-pinned guard

- Guard: `Tests/Rejection.lean`, lines 715 to 718 at `6be9156`, input
  `for i := 0; i < n; i++ { v |= q; w = r }`.
- Old behaviour (at `6be9156`): parse failure,
  `Syntax error in input: some (expected '}')`, pinned with `#guard_msgs`.
- New behaviour (on the branch): **parses**, to
  `[forCount "i" (var "n") [compound .or "v" (var "q"), assign "w" (var "r")]]`,
  pinned with `#guard`.

This guard pinned exactly the refusal the spike removes and nothing else.
It sits under the heading "A loop body holds exactly one statement", its
comment reads "A `;` separator inside the braces does not rescue it
either", and its input is a two-statement `;`-separated loop body with no
other construct in it: a counted header that `mkForCount` accepts, a
compound assignment and a plain assignment, all of which the grammar
accepted before the change. The guards next to it, the newline-separated body and the empty
body `{ }`, still fail with their old messages and are unchanged. The
section's prose, which says both forms fail, is left as it was. `git diff`
of `Tests/` is in Evidence 3.

## Evidence

Lean 4.35.0. The oracle was built with go1.24.13 under `GOTOOLCHAIN=local`;
`asts` mode parses only the fragment text it is given, which comes from the
pinned go1.24.7 files, so the toolchain version does not select any source.

The commands were run by a small shell script that prints `$ ` and each
command before running it with `eval`, from the repository root on
`spike/loop-bodies` at `f3ba514` unless a `cd` is shown. The `$` lines below
are the commands exactly as run, and the output is verbatim. Scratch files
went to `/tmp/spike7/`, outside the repository.

### 1. Oracle comparison: both inputs and 18 probes, identical

```
$ git rev-parse HEAD
f3ba5145575bfed85334e8879075eb0be976166d
$ git status --short
$ go version
go version go1.24.13 darwin/arm64
$ shasum -a 256 reference/go1.24.7/sha256block.go reference/go1.24.7/aes_generic.go
06593b9923133e79710f4ea86f4c2f127acfee7009f0fe6a0e742a58e2966401  reference/go1.24.7/sha256block.go
a33d0a61c315c185f168987c7a2f4035d78b1059e9981cf750b7bdf15f91af08  reference/go1.24.7/aes_generic.go
$ python3 tools/spike-loops.py && git status --short
$ (cd tools/go-oracle && GOTOOLCHAIN=local go build -o /tmp/go-oracle .)
$ rm -f .lake/build/bin/print-spike-asts && lake build print-spike-asts 2>&1 | tail -1
Build completed successfully (43 jobs).
$ /tmp/go-oracle asts Spike/fragments.json > /tmp/spike7/ev/oracle.txt; echo "oracle exit $?"
oracle exit 0
$ .lake/build/bin/print-spike-asts > /tmp/spike7/ev/lean.txt; echo "printer exit $?"
printer exit 0
$ diff /tmp/spike7/ev/oracle.txt /tmp/spike7/ev/lean.txt; echo "diff exit $?"
diff exit 0
$ wc -l /tmp/spike7/ev/oracle.txt /tmp/spike7/ev/lean.txt
      20 /tmp/spike7/ev/oracle.txt
      20 /tmp/spike7/ev/lean.txt
      40 total
$ shasum -a 256 /tmp/spike7/ev/oracle.txt /tmp/spike7/ev/lean.txt
8d4501b56b8415e987947ab07ee03fc4e5317a2c8315b4570b4fea1f06e7433f  /tmp/spike7/ev/oracle.txt
8d4501b56b8415e987947ab07ee03fc4e5317a2c8315b4570b4fea1f06e7433f  /tmp/spike7/ev/lean.txt
$ cat /tmp/spike7/ev/lean.txt
sha256W16	((forcount "i" (lit 16) ((define "j" (bin mul (var "i") (lit 4))) (assignidx (var "w") (var "i") (bin or (bin or (bin or (bin shl (conv uint32 (index (var "p") (var "j"))) (lit 24)) (bin shl (conv uint32 (index (var "p") (bin add (var "j") (lit 1)))) (lit 16))) (bin shl (conv uint32 (index (var "p") (bin add (var "j") (lit 2)))) (lit 8))) (conv uint32 (index (var "p") (bin add (var "j") (lit 3)))))))))
aesRounds	((forcount "r" (bin sub (var "c.rounds") (lit 1)) ((assign "t0" (bin xor (bin xor (bin xor (bin xor (index (var "xk") (bin add (var "k") (lit 0))) (index (var "te0") (conv uint8 (bin shr (var "s0") (lit 24))))) (index (var "te1") (conv uint8 (bin shr (var "s1") (lit 16))))) (index (var "te2") (conv uint8 (bin shr (var "s2") (lit 8))))) (index (var "te3") (conv uint8 (var "s3"))))) (assign "t1" (bin xor (bin xor (bin xor (bin xor (index (var "xk") (bin add (var "k") (lit 1))) (index (var "te0") (conv uint8 (bin shr (var "s1") (lit 24))))) (index (var "te1") (conv uint8 (bin shr (var "s2") (lit 16))))) (index (var "te2") (conv uint8 (bin shr (var "s3") (lit 8))))) (index (var "te3") (conv uint8 (var "s0"))))) (assign "t2" (bin xor (bin xor (bin xor (bin xor (index (var "xk") (bin add (var "k") (lit 2))) (index (var "te0") (conv uint8 (bin shr (var "s2") (lit 24))))) (index (var "te1") (conv uint8 (bin shr (var "s3") (lit 16))))) (index (var "te2") (conv uint8 (bin shr (var "s0") (lit 8))))) (index (var "te3") (conv uint8 (var "s1"))))) (assign "t3" (bin xor (bin xor (bin xor (bin xor (index (var "xk") (bin add (var "k") (lit 3))) (index (var "te0") (conv uint8 (bin shr (var "s3") (lit 24))))) (index (var "te1") (conv uint8 (bin shr (var "s0") (lit 16))))) (index (var "te2") (conv uint8 (bin shr (var "s1") (lit 8))))) (index (var "te3") (conv uint8 (var "s2"))))) (compound add "k" (lit 4)))))
orShl	((assign "x" (bin or (var "a") (bin shl (var "b") (lit 3)))))
addAnd	((assign "x" (bin add (var "a") (bin and (var "b") (var "c")))))
xorOr	((assign "x" (bin or (bin xor (var "a") (var "b")) (var "c"))))
subSub	((assign "x" (bin sub (bin sub (var "a") (var "b")) (var "c"))))
cmpAnd	((ifreturn (bin eq (var "a") (bin and (var "b") (var "c"))) (lit 1)))
cmpAdd	((ifreturn (bin lt (bin add (var "a") (lit 1)) (bin shl (var "b") (lit 2))) (var "a")))
idxAssign	((assignidx (var "s") (bin add (var "i") (lit 1)) (bin or (bin and (bnot (var "a")) (var "b")) (var "c"))))
unaryMul	((assign "x" (bin mul (neg (var "a")) (var "b"))))
defineMul	((define "j" (bin mul (var "i") (lit 4))))
compoundAdd	((compound add "k" (lit 4)))
for1	((forcount "i" (var "n") ((assign "x" (bin or (var "a") (bin shl (var "b") (lit 3)))))))
for1Idx	((forcount "i" (len (var "s")) ((assignidx (var "s") (var "i") (bin xor (index (var "s") (var "i")) (bin and (index (var "t") (var "i")) (var "m")))))))
forSeq	((assign "a" (var "b")) (forcount "i" (var "n") ((assign "x" (bin or (var "a") (bin shl (var "b") (lit 3)))))) (assign "c" (var "d")))
for2	((forcount "i" (var "n") ((assign "x" (bin or (var "a") (bin shl (var "b") (lit 3)))) (assign "y" (bin add (var "a") (bin and (var "b") (var "c")))))))
for3	((forcount "i" (var "n") ((define "j" (bin mul (var "i") (lit 4))) (assignidx (var "s") (var "j") (bnot (var "a"))) (compound add "k" (lit 4)))))
forIf	((forcount "i" (var "n") ((ifreturn (bin eq (var "a") (bin and (var "b") (var "c"))) (lit 1)) (assign "x" (bin sub (bin sub (var "a") (var "b")) (var "c"))))))
forNested	((forcount "i" (var "n") ((assign "a" (var "b")) (forcount "j" (var "m") ((assign "c" (var "d")) (assign "e" (var "f")))) (assign "g" (var "h")))))
forNested1	((forcount "i" (var "n") ((forcount "j" (var "m") ((assign "c" (bin or (var "d") (var "e"))))))))
```

**The diff output is empty.** The generator left the tree clean (empty
`git status --short`), so the texts compared are the committed ones. The two
input texts, as the generator writes them (`Spike/fragments.json`, with
`\n` shown as line breaks):

```
for i := 0; i < 16; i++ {
    j := i * 4;
    w[i] = uint32(p[j])<<24 | uint32(p[j+1])<<16 | uint32(p[j+2])<<8 | uint32(p[j+3])
}
```

```
for r := 0; r < c.rounds-1; r++ {
    t0 = xk[k+0] ^ te0[uint8(s0>>24)] ^ te1[uint8(s1>>16)] ^ te2[uint8(s2>>8)] ^ te3[uint8(s3)];
    t1 = xk[k+1] ^ te0[uint8(s1>>24)] ^ te1[uint8(s2>>16)] ^ te2[uint8(s3>>8)] ^ te3[uint8(s0)];
    t2 = xk[k+2] ^ te0[uint8(s2>>24)] ^ te1[uint8(s3>>16)] ^ te2[uint8(s0>>8)] ^ te3[uint8(s1)];
    t3 = xk[k+3] ^ te0[uint8(s3>>24)] ^ te1[uint8(s0>>16)] ^ te2[uint8(s1>>8)] ^ te3[uint8(s2)];
    k += 4
}
```

The precedence-sensitive forms come out as Go's precedence requires:
`a | b << 3` is `a | (b << 3)`, `a + b & c` is `a + (b & c)`, `a ^ b | c` is
`(a ^ b) | c`, `a == b & c` is `a == (b & c)`, and the SHA-256 right-hand
side is a left-nested chain of `|` over four `<<` operands. go/parser gives
the same trees.

### 2. The comparison fails when one side's input changes

`j := i * 4;` was changed to `j := i * 5;` on the oracle side only, in a copy
of `Spike/fragments.json`. `Spike/Loops.lean` and `lean.txt` were left as
they were. The pattern occurs in two entries, the SHA-256 input and the
probe `for3`, so two lines change.

```
$ grep -c "j := i \* 4" Spike/fragments.json
3
$ perl -pe 's/j := i \* 4;/j := i * 5;/' Spike/fragments.json > /tmp/spike7/ev/fragments-mut.json
$ diff Spike/fragments.json /tmp/spike7/ev/fragments-mut.json
5c5
<     "fragment": "for i := 0; i < 16; i++ {\n    j := i * 4;\n    w[i] = uint32(p[j])<<24 | uint32(p[j+1])<<16 | uint32(p[j+2])<<8 | uint32(p[j+3])\n}"
---
>     "fragment": "for i := 0; i < 16; i++ {\n    j := i * 5;\n    w[i] = uint32(p[j])<<24 | uint32(p[j+1])<<16 | uint32(p[j+2])<<8 | uint32(p[j+3])\n}"
85c85
<     "fragment": "for i := 0; i < n; i++ { j := i * 4; s[j] = ^a; k += 4 }"
---
>     "fragment": "for i := 0; i < n; i++ { j := i * 5; s[j] = ^a; k += 4 }"
$ /tmp/go-oracle asts /tmp/spike7/ev/fragments-mut.json > /tmp/spike7/ev/oracle-mut.txt; echo "oracle exit $?"
oracle exit 0
$ diff /tmp/spike7/ev/oracle-mut.txt /tmp/spike7/ev/lean.txt > /tmp/spike7/ev/diff-mut.txt; echo "input-mutated diff exit $?"
input-mutated diff exit 1
$ grep -c "^[<>]" /tmp/spike7/ev/diff-mut.txt
4
$ cut -f1 /tmp/spike7/ev/diff-mut.txt | cut -c1-12
1c1
< sha256W16
---
> sha256W16
17c17
< for3
---
> for3
$ grep -o 'define "j" (bin mul (var "i") (lit [45]))' /tmp/spike7/ev/oracle-mut.txt /tmp/spike7/ev/lean.txt
/tmp/spike7/ev/oracle-mut.txt:define "j" (bin mul (var "i") (lit 5))
/tmp/spike7/ev/oracle-mut.txt:define "j" (bin mul (var "i") (lit 4))
/tmp/spike7/ev/oracle-mut.txt:define "j" (bin mul (var "i") (lit 5))
/tmp/spike7/ev/lean.txt:define "j" (bin mul (var "i") (lit 4))
/tmp/spike7/ev/lean.txt:define "j" (bin mul (var "i") (lit 4))
/tmp/spike7/ev/lean.txt:define "j" (bin mul (var "i") (lit 4))
```

Lines 1 (`sha256W16`) and 17 (`for3`) differ, and no other line does. (The
third occurrence of `j := i * 4` is the probe `defineMul`, which has no `;`
and so is not matched by the substitution.)

### 3. `lake test`, the existing AST oracle, the axiom gate, and `Tests/`

With the test build products removed, so that every test module is
elaborated again:

```
$ rm -rf .lake/build/lib/lean/Tests .lake/build/ir/Tests
$ lake test > /tmp/spike7/ev/lake-test-fresh.txt 2>&1; echo "lake test exit $?"
lake test exit 0
$ grep -c "Built Tests\." /tmp/spike7/ev/lake-test-fresh.txt
12
$ grep -E "Built Tests\.(Rejection|GrammarStmt|GrammarExpr|Derived)|^error|✖" /tmp/spike7/ev/lake-test-fresh.txt
✔ [41/45] Built Tests.GrammarStmt (6.0s)
✔ [43/45] Built Tests.Rejection (6.0s)
✔ [44/45] Built Tests.GrammarExpr (6.2s)
✔ [45/45] Built Tests.Derived (1.7s)
$ tools/oracle-check.sh asts 2>&1 | tail -1
oracle-check: asts PASS (6 functions)
$ tools/check-axioms.sh 2>&1 | tail -1
axiom gate: PASS (117 library + 10 Tests theorems; ALLOW_NATIVE has 0 entries)
$ git diff --stat 6be9156 -- Tests/
 Tests/Rejection.lean | 8 ++++----
 1 file changed, 4 insertions(+), 4 deletions(-)
$ git diff 6be9156 -- Tests/
diff --git a/Tests/Rejection.lean b/Tests/Rejection.lean
index 703238e..03b920e 100644
--- a/Tests/Rejection.lean
+++ b/Tests/Rejection.lean
@@ -712,10 +712,10 @@ def rGuardStore : Store :=
 #check (fromExternal go "for i := 0; i < n; i++ { v |= q
     w = r }" : List GoStmt)
 
--- A `;` separator inside the braces does not rescue it either.
-/-- error: Syntax error in input: some (expected '}') -/
-#guard_msgs(error) in
-#check (fromExternal go "for i := 0; i < n; i++ { v |= q; w = r }" : List GoStmt)
+-- spike/loop-bodies: re-pinned. Before the block-body change this input was
+-- refused with `some (expected '}')`; it now parses to a two-statement body.
+#guard (fromExternal go "for i := 0; i < n; i++ { v |= q; w = r }" : List GoStmt)
+  = [.forCount "i" (.var "n") [.compound .or "v" (.var "q"), .assign "w" (.var "r")]]
 
 /-- error: Syntax error in input: some (expected go) -/
 #guard_msgs(error) in
```

All 12 test modules were rebuilt and there is no error. The only change
under `Tests/` is the re-pinned guard. Every other grammar test and
rejection guard, including every message, is unchanged and passes; among
them the guards next to the re-pinned one (the newline-separated body,
`some (expected '}')`, and the empty body, `some (expected go)`), Go's
trailing-separator positions (`a = b; c = d;`,
`for i := 0; i < n; i++ { v = q; }`, `if a < b { return int(0); }`), and all
of `Tests/GrammarExpr.lean`. The existing AST oracle, which compares the six
derived `constant_time.go` bodies with go/parser, passes. The axiom gate
passes: `Semantics.lean` is unchanged on the branch.

### 4. Precedence: the same trees as before the change

The 14 single-statement forms and single-statement loops, and two
multi-statement loops, were parsed and printed with `Go.stmtsToSexp` on the
branch and at `6be9156` (in a throwaway worktree, outside the repository),
and the outputs compared:

```
$ git rev-parse HEAD
f3ba5145575bfed85334e8879075eb0be976166d
$ lake env lean /tmp/spike7/ev/Single.lean > /tmp/spike7/ev/single-branch.txt 2>&1; echo "exit $?"
exit 0
$ git worktree add --detach /tmp/spike7/base 6be9156 2>&1 | tail -1
HEAD is now at 6be9156 Check every derived AST against go/parser
$ cp -R .lake /tmp/spike7/base/ && cd /tmp/spike7/base
$ lake build GoFips140Lean.Go.Grammar GoFips140Lean.Go.Sexp 2>&1 | tail -1
Build completed successfully (20 jobs).
$ lake env lean /tmp/spike7/ev/Single.lean > /tmp/spike7/ev/single-base.txt 2>&1; echo "exit $?"
exit 1
$ diff /tmp/spike7/ev/single-base.txt /tmp/spike7/ev/single-branch.txt; echo "diff exit $?"
15,16c15,16
< /tmp/spike7/ev/Single.lean:17:34: error: Syntax error in input: some (expected '}')
< /tmp/spike7/ev/Single.lean:18:34: error: Syntax error in input: some (expected '}')
---
> ((forcount "i" (var "n") ((assign "x" (bin or (var "a") (bin shl (var "b") (lit 3)))) (assign "y" (bin add (var "a") (bin and (var "b") (var "c")))))))
> ((forcount "i" (var "n") ((define "j" (bin mul (var "i") (lit 4))) (assignidx (var "s") (var "j") (bnot (var "a"))) (compound add "k" (lit 4)))))
diff exit 1
$ cd /Users/thomasreynolds/go-fips140-lean && git worktree remove --force /tmp/spike7/base && git worktree list
/Users/thomasreynolds/go-fips140-lean  f3ba514 [spike/loop-bodies]
```

`Single.lean` holds 16 lines of the form
`#eval IO.println (Go.stmtsToSexp (fromExternal go "<text>"))`, one per
text, in this order: `x = a | b << 3`, `x = a + b & c`, `x = a ^ b | c`,
`x = a - b - c`, `if a == b & c { return 1 }`,
`if a + 1 < b << 2 { return a }`, `s[i + 1] = ^a & b | c`, `x = -a * b`,
`j := i * 4`, `k += 4`, `for i := 0; i < n; i++ { x = a | b << 3 }`,
`for i := 0; i < len(s); i++ { s[i] = s[i] ^ t[i] & m }`,
`a = b; for i := 0; i < n; i++ { x = a | b << 3 }; c = d`,
`for i := 0; i < n; i++ { for j := 0; j < m; j++ { c = d | e } }`,
`for i := 0; i < n; i++ { x = a | b << 3; y = a + b & c }`,
`for i := 0; i < n; i++ { j := i * 4; s[j] = ^a; k += 4 }`.

**The first 14 lines are identical before and after the change.** Only the
two multi-statement loops differ: refused at `6be9156` with
`some (expected '}')`, parsed on the branch. The same 16 texts are in the
oracle comparison of Evidence 1, which agrees with go/parser on every one.

The two real inputs, and the four multi-statement probes, are refused at
`6be9156`. `Spike/Loops.lean` from the branch was copied out and elaborated
against the `6be9156` grammar:

```
$ cp Spike/Loops.lean /tmp/spike7/ev/Loops.lean
$ git worktree add --detach /tmp/spike7/base 6be9156 2>&1 | tail -1
HEAD is now at 6be9156 Check every derived AST against go/parser
$ cp -R .lake /tmp/spike7/base/ && cd /tmp/spike7/base
$ lake build GoFips140Lean.Go.Grammar 2>&1 | tail -1
Build completed successfully (19 jobs).
$ lake env lean /tmp/spike7/ev/Loops.lean; echo "exit $?"
/tmp/spike7/ev/Loops.lean:8:2: error: Syntax error in input: some (expected '}')
/tmp/spike7/ev/Loops.lean:11:2: error: Syntax error in input: some (expected '}')
/tmp/spike7/ev/Loops.lean:53:2: error: Syntax error in input: some (expected '}')
/tmp/spike7/ev/Loops.lean:56:2: error: Syntax error in input: some (expected '}')
/tmp/spike7/ev/Loops.lean:59:2: error: Syntax error in input: some (expected '}')
/tmp/spike7/ev/Loops.lean:62:2: error: Syntax error in input: some (expected '}')
exit 1
$ cd /Users/thomasreynolds/go-fips140-lean && git worktree remove --force /tmp/spike7/base
```

Lines 8 and 11 are `sha256W16Ast` and `aesRoundsAst`; lines 53 to 62 are
`for2`, `for3`, `forIf` and `forNested`. Every single-statement entry
elaborates at `6be9156` too.

### 5. Which guards the change moves, with and without the fallback

**With the change as committed, before the re-pin.** `lake test` in a
throwaway worktree at `c5896cf` (the DSLean change and the probes, without
the re-pin). The `grep -v` in the last command drops the progress lines and
every line starting with `info:`; the two indented lines after the `✖` line
are the continuation of one such `info:` message (the `#check` output of the
now-successful parse), whose first line the filter removed.

```
$ git worktree add --detach /tmp/spike7/prerepin c5896cf 2>&1 | tail -1
HEAD is now at c5896cf spike/loop-bodies: pin the two go1.24.7 inputs; generator, probes, printer, oracle selector mapping
$ cp -R .lake /tmp/spike7/prerepin/ && cd /tmp/spike7/prerepin
$ rm -rf .lake/build/lib/lean/Tests .lake/build/ir/Tests
$ lake test > /tmp/spike7/ev/prerepin-test.txt 2>&1; echo "lake test exit $?"
lake test exit 1
$ grep -c "Built Tests\." /tmp/spike7/ev/prerepin-test.txt
11
$ grep -v "^✔\|^ℹ\|^info:\|^trace" /tmp/spike7/ev/prerepin-test.txt
✖ [43/45] Building Tests.Rejection (6.1s)
  (GoExpr.var "i")
  (mkCompound GoBinOp.or (GoExpr.var "v") (GoExpr.var "q") ++ mkAssign (GoExpr.var "w") (GoExpr.var "r")) : List GoStmt
error: Tests/Rejection.lean:717:0: ❌️ Docstring on `#guard_msgs` does not match generated message:

- error: Syntax error in input: some (expected '}')
+
Some required targets logged failures:
- Tests.Rejection
error: build failed
$ cd /Users/thomasreynolds/go-fips140-lean && git worktree remove --force /tmp/spike7/prerepin
```

Exactly one guard fails: the one at line 717, which `f3ba514` re-pins. The
other 11 test modules build.

**Without the fallback.** In a throwaway worktree of the branch head, the
block-body slot was reduced to the plain change, `x:0` with no `atomic`,
`lookahead` or `<|>`:

```
$ git worktree add --detach /tmp/spike7/plain HEAD 2>&1 | tail -1
HEAD is now at f3ba514 spike/loop-bodies: re-pin the one guard that pinned the ;-separated loop-body refusal
$ cp -R .lake /tmp/spike7/plain/ && cd /tmp/spike7/plain
$ perl -0pi -e 's/orelseAlias #\[wide\] #\[\.node info k \(args\.push \(precNode 60\)\)\]/.node info k (args.push (precNode 0))/' DSLean/ExternalToLean/Parsing.lean && git diff
diff --git a/DSLean/ExternalToLean/Parsing.lean b/DSLean/ExternalToLean/Parsing.lean
index 45d6591..04d3c73 100644
--- a/DSLean/ExternalToLean/Parsing.lean
+++ b/DSLean/ExternalToLean/Parsing.lean
@@ -105,7 +105,7 @@ def addPrecedences (syntaxPatterns : Array Syntax) (options : ExternalEquivalenc
         else if isBlockBody i then -- GOFIPS (spike/loop-bodies): see `isBlockBody`
           let close := syntaxPatterns[i + 1]!
           let wide := unaryAlias `atomic #[.node info k (args.push (precNode 0)), unaryAlias `lookahead #[close]]
-          orelseAlias #[wide] #[.node info k (args.push (precNode 60))]
+          .node info k (args.push (precNode 0))
         else if isDelimited i then -- GOFIPS: atoms on both sides, same 60 as below
           let newArgs := args.push
             (Lean.Syntax.node default `null #[(Lean.Syntax.node default `Lean.Parser.precedence #[(Lean.Syntax.atom default ":"), (Lean.Syntax.node default `num #[(Lean.Syntax.atom default "60")])])])
$ lake build 2>&1 | tail -1
Build completed successfully (36 jobs).
$ rm -rf .lake/build/lib/lean/Tests .lake/build/ir/Tests
$ lake test > /tmp/spike7/ev/plain-test.txt 2>&1; echo "lake test exit $?"
lake test exit 1
$ grep -v "^✔\|^ℹ\|^info:\|^trace" /tmp/spike7/ev/plain-test.txt
⚠ [12/45] Replayed DSLean.ExternalToLean.Parsing
warning: DSLean/ExternalToLean/Parsing.lean:92:6: Variable name `orelseAlias` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _orelseAlias

Note: This linter can be disabled with `set_option linter.unusedVariables false`
warning: DSLean/ExternalToLean/Parsing.lean:107:14: Variable name `wide` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _wide

Note: This linter can be disabled with `set_option linter.unusedVariables false`
✖ [43/45] Building Tests.Rejection (6.0s)
error: Tests/Rejection.lean:744:8: Syntax error in input: some (expected go)
error: Tests/Rejection.lean:743:0: ❌️ Docstring on `#guard_msgs` does not match generated message:

- error: Syntax error in input: some (expected '}')
+ error: Syntax error in input: some (expected go)
Some required targets logged failures:
- Tests.Rejection
error: build failed
$ cd /Users/thomasreynolds/go-fips140-lean && git worktree remove --force /tmp/spike7/plain && git worktree list && git status --short
/Users/thomasreynolds/go-fips140-lean  f3ba514 [spike/loop-bodies]
```

(The two warnings are the unused bindings the `perl` edit leaves behind.)
The guard at line 743 to 744 is `for i := 0; i < n; i++ { v = q; }`, in the
section "Go's automatic semicolon insertion is NOT what this grammar
accepts". It pins that a `;` before a closing `}` is refused. The plain
change still refuses it, but the message changes from
`some (expected '}')` to `some (expected go)`: the sequencing rule now
consumes the `;` and fails on the `}` where it wants a statement. That guard
does not pin the multi-statement refusal, so under the spike's pass rule
the plain change fails. With the fallback, the first alternative fails, the
old `x:60` parse runs, and the message is the old one (Evidence 3).

### 6. What newly parses, and what the evaluator does with it

What parses on the branch and not at `6be9156` is: a `for` body containing
`;` at its own level, that is, two or more `;`-separated items before the
closing `}`. (Evidence 4 shows that every other probed input parses to the
same tree as before; the argument under "What was tried" says why no other
input can change.) The items must still elaborate as statements. An
expression in a body item is refused at elaboration, as a one-item
expression body already was:

```
$ cat /tmp/spike7/ev/Expr.lean
import GoFips140Lean.Go.Grammar
#check (fromExternal go "for i := 0; i < n; i++ { a + b; c = d }" : List Go.GoStmt)
#check (fromExternal go "for i := 0; i < n; i++ { c = d; a + b }" : List Go.GoStmt)
#check (fromExternal go "for i := 0; i < n; i++ { a + b }" : List Go.GoStmt)
$ lake env lean /tmp/spike7/ev/Expr.lean 2>&1 | cut -c1-200; echo "exit ${pipestatus[1]}"
/tmp/spike7/ev/Expr.lean:2:8: error: Type mismatch when filling in blank 'body': Type mismatch when filling in blank 'a': Type mismatch when filling in blank 'a': expected to unify with ?m.9, got Go.G
  Go.GoBinOp.add (Go.GoExpr.var "a") (Go.GoExpr.var "b").
/tmp/spike7/ev/Expr.lean:3:8: error: Type mismatch when filling in blank 'body': Type mismatch when filling in blank 'b': Type mismatch when filling in blank 'b': expected to unify with ?m.10, got Go.
  Go.GoBinOp.add (Go.GoExpr.var "a") (Go.GoExpr.var "b").
/tmp/spike7/ev/Expr.lean:4:8: error: Type mismatch when filling in blank 'body': Type mismatch when filling in blank 'body': expected to unify with ?m.4, got Go.GoExpr.bin
  Go.GoBinOp.add (Go.GoExpr.var "a") (Go.GoExpr.var "b").
exit 1
```

(The `cut -c1-200` in the command truncates each line at 200 characters.)

**The new construct is NOT refused by the evaluator, by design.** A
multi-statement body becomes the `List GoStmt` of an ordinary `forCount`,
which `evalStmts` already executes statement by statement. The branch
gives it no new meaning. Measured against Go on small programs (the Go
program, listed after the output, has one function for each of the first
four Lean programs):

```
$ git rev-parse HEAD
f3ba5145575bfed85334e8879075eb0be976166d
$ cat /tmp/spike7/Eval.lean
import GoFips140Lean.Go.Grammar
import GoFips140Lean.Go.Semantics
import GoFips140Lean.Go.StmtBuilders
import Spike.Loops
open Go
def st0 : State := { env := [], store := { arrays := fun _ => #[] } }
def outcome (r : Except GoPanic (State × Option GoValue)) : String :=
  match r with
  | .ok (_, some v) => s!"ok ({repr v})"
  | .ok (_, none) => "ok (no value)"
  | .error e => s!"error {repr e}"
#eval outcome (evalStmts st0 (fromExternal go "var s uint32; var t uint32; for i := 0; i < int(5); i++ { s += uint32(3); t ^= s << 1 }; return s ^ t"))
#eval outcome (evalStmts st0 (fromExternal go "var s uint32; for i := 0; i < int(3); i++ { j := uint32(i) * uint32(4); s += j }; return s"))
#eval outcome (evalStmts st0 (fromExternal go "var s uint32; x := uint32(1); for i := 0; i < int(2); i++ { x := x + uint32(1); s = x }; return s"))
#eval outcome (evalStmts st0 (fromExternal go "var s uint32; x := uint32(1); for i := 0; i < int(2); i++ { x := x + uint32(1); s = x }; return x"))
#eval outcome (evalStmts st0 Spike.Loops.sha256W16Ast)
#eval outcome (evalStmts st0 Spike.Loops.aesRoundsAst)
#eval Spike.Loops.all.map (fun (n, a) => (n, Go.containsRejectList a))
$ lake env lean /tmp/spike7/Eval.lean; echo "exit $?"
"ok (Go.GoValue.u32 17)"
"error Go.GoPanic.typeError"
"ok (Go.GoValue.u32 2)"
"ok (Go.GoValue.u32 1)"
"error Go.GoPanic.typeError"
"error Go.GoPanic.typeError"
[("sha256W16", false), ("aesRounds", false), ("orShl", false), ("addAnd", false), ("xorOr", false), ("subSub", false),
  ("cmpAnd", false), ("cmpAdd", false), ("idxAssign", false), ("unaryMul", false), ("defineMul", false),
  ("compoundAdd", false), ("for1", false), ("for1Idx", false), ("forSeq", false), ("for2", false), ("for3", false),
  ("forIf", false), ("forNested", false), ("forNested1", false)]
exit 0
$ (cd /tmp/spike7/evalgo && GOTOOLCHAIN=local GO111MODULE=off go run main.go)
17 12 2 1
$ cat /tmp/spike7/Eval3.lean
import GoFips140Lean.Go.Grammar
import GoFips140Lean.Go.Semantics
open Go
def st0 : State := { env := [], store := { arrays := fun _ => #[] } }
def outcome (r : Except GoPanic (State × Option GoValue)) : String :=
  match r with
  | .ok (_, some v) => s!"ok ({repr v})"
  | .ok (_, none) => "ok (no value)"
  | .error e => s!"error {repr e}"
#eval outcome (evalStmts st0 (fromExternal go "var s uint32; for i := 0; i < int(3); i++ { j := uint32(4); s += j }; return s"))
#eval outcome (evalStmts st0 (fromExternal go "var s uint32; for i := 0; i < int(3); i++ { s += uint32(i) }; return s"))
#eval outcome (evalStmts st0 (fromExternal go "x := int(2); return uint32(x)"))
$ lake env lean /tmp/spike7/Eval3.lean; echo "exit $?"
"ok (Go.GoValue.u32 12)"
"error Go.GoPanic.typeError"
"error Go.GoPanic.typeError"
exit 0
```

- Programs 1, 3 and 4 give the same values as Go (17, 2, 1). Program 3 and
  4 check that a `:=` inside a multi-statement body shadows the outer `x`
  for that iteration only, as in Go: the outer `x` is still 1 after the
  loop.
- Program 2 is refused with `typeError`, where Go gives 12. The cause is not
  the body: `uint32(i)` of a non-literal `int` is refused on its own
  (the second and third `#eval` of `Eval3.lean`), and the same loop with
  `j := uint32(4)` gives 12 (the first). This is the existing fragment's conversion rule, not a
  disagreement with Go on an accepted program.
- Both real inputs parse with no `rejectStmt` anywhere (`containsRejectList`
  is `false` for every entry), and `evalStmts` refuses both with
  `typeError` from an empty state. Running either needs `w`, `p`, `xk`, the
  tables and `c.rounds` bound to values, and array types the fragment does
  not have; that is outside this spike. Which subterm raises the
  `typeError` was not measured. (The probe programs write their loop bounds
  as `int(5)`, `int(3)` and `int(2)` because the fragment types only typed
  leaves; the SHA-256 loop's bound is the untyped literal `16`.)

The Go program run above, `/tmp/spike7/evalgo/main.go` (functions `p1` to
`p4` are the first four Lean programs, one statement per line):

```go
package main

import "fmt"

func p1() uint32 {
	var s uint32
	var t uint32
	for i := 0; i < int(5); i++ {
		s += uint32(3)
		t ^= s << 1
	}
	return s ^ t
}

func p2() uint32 {
	var s uint32
	for i := 0; i < int(3); i++ {
		j := uint32(i) * uint32(4)
		s += j
	}
	return s
}

func p3() uint32 {
	var s uint32
	x := uint32(1)
	for i := 0; i < int(2); i++ {
		x := x + uint32(1)
		s = x
	}
	return s
}

func p4() uint32 {
	var s uint32
	x := uint32(1)
	for i := 0; i < int(2); i++ {
		x := x + uint32(1)
		s = x
	}
	_ = s
	return x
}

func main() {
	fmt.Println(p1(), p2(), p3(), p4())
}
```

`p4` has `_ = s`, which the Lean program does not, because Go rejects an
unused local; it does not affect the value returned.

### 7. Dotted names on `6be9156`: an ordinary variable, not refused

Run with the same script, from the repository root on
`sdd/phase0-foundations` at `02df573`, against `6be9156` in a throwaway
worktree outside the repository:

```
$ git worktree add --detach /tmp/spike7/base 6be9156 2>&1 | tail -1
HEAD is now at 6be9156 Check every derived AST against go/parser
$ cp -R .lake /tmp/spike7/base/ && cd /tmp/spike7/base
$ lake build GoFips140Lean.Go.Grammar GoFips140Lean.Go.Semantics 2>&1 | tail -1
Build completed successfully (23 jobs).
$ cat /tmp/spike7/ev/Dotted.lean
import GoFips140Lean.Go.Grammar
import GoFips140Lean.Go.Semantics
open Go
def st0 : State := { env := [], store := { arrays := fun _ => #[] } }
def outcome (r : Except GoPanic (State × Option GoValue)) : String :=
  match r with
  | .ok (_, some v) => s!"ok ({repr v})"
  | .ok (_, none) => "ok (no value)"
  | .error e => s!"error {repr e}"
#eval (fromExternal go "c.f := uint32(3); return c.f" : List GoStmt)
#eval outcome (evalStmts st0 (fromExternal go "c.f := uint32(3); return c.f"))
#eval outcome (evalStmts st0 (fromExternal go "return c.f"))
$ lake env lean /tmp/spike7/ev/Dotted.lean; echo "exit $?"
[Go.GoStmt.define "c.f" (Go.GoExpr.conv (Go.GoType.uint32) (Go.GoExpr.lit 3)), Go.GoStmt.ret (Go.GoExpr.var "c.f")]
"ok (Go.GoValue.u32 3)"
"error Go.GoPanic.typeError"
exit 0
$ cd /Users/thomasreynolds/go-fips140-lean && git worktree remove --force /tmp/spike7/base && git worktree list && git status --short
/Users/thomasreynolds/go-fips140-lean  02df573 [sdd/phase0-foundations]
```

The same program as Go, checked with the go1.24.13 toolchain:

```
$ cat /tmp/spike7/ev/dotted.go
package p

func F() uint32 {
	c.f := uint32(3)
	return c.f
}
$ gofmt -e /tmp/spike7/ev/dotted.go > /dev/null; echo "gofmt exit $?"
gofmt exit 0
$ (cd /tmp/spike7/ev && GOTOOLCHAIN=local GO111MODULE=off go vet dotted.go); echo "go vet exit $?"
# command-line-arguments
vet: ./dotted.go:4:2: undefined: c
go vet exit 1
```

`c.f := uint32(3); return c.f` parses to a `define` of the name `"c.f"` and
evaluates to `ok (u32 3)`. Go rejects this program: go/parser accepts its
syntax (`gofmt -e` exits 0), and the type checker refuses it
(`undefined: c`). A read of an unbound `c.f` gives `typeError`.
So the evaluator treats a dotted name as an ordinary variable and refuses
it only when it is unbound. This is pre-existing on the kept grammar
(`6be9156`); the spike does not change it. The cause of the AES loop's
`typeError` in Evidence 6 was not measured.

## Verdict

**Feasible with the stated change.**

The stated change is the one DSLean change in `addPrecedences`
(`DSLean/ExternalToLean/Parsing.lean`): a slot between the atoms `"{"` and
`"}"` is parsed as `atomic(x:0 lookahead("}")) <|> x:60` instead of `x:60`.
No grammar rule, AST constructor, builder or semantics changes. The one
supporting change, the oracle's selector mapping, is needed only because the
AES loop's bound is `c.rounds-1`; it does not affect the grammar.

With it:

- SHA-256 `blockGeneric`'s first message-schedule loop, taken whole, and
  AES `encryptBlockGeneric`'s round loop, with only the line
  `s0, s1, s2, s3 = t0, t1, t2, t3` removed, parse, and the printed ASTs are
  identical to go/parser's (Evidence 1). So are those of 18 probes. The
  comparison fails when one side's input changes (Evidence 2).
- `lake test` passes with every existing test unchanged except one
  re-pinned guard, `for i := 0; i < n; i++ { v |= q; w = r }`, which pinned
  exactly the refusal this change removes (Evidence 3 and 5). The existing
  AST oracle over the six derived `constant_time.go` bodies passes, and the
  axiom gate passes (Evidence 3).
- No precedence regression was found: 14 precedence-sensitive single
  statements and single-statement loops print the same trees before and
  after the change (Evidence 4), and all agree with go/parser (Evidence 1).
  The argument under "What was tried" shows why no input that parsed before
  can change tree: lowering the slot's minimum precedence admits only the
  sequencing rule, and any input the new alternative does not take goes to
  the old parser.

The plain version of the change (the slot as `x:0` alone) fails the pass
rule: it changes the message of the trailing-separator guard
`for i := 0; i < n; i++ { v = q; }` from `some (expected '}')` to
`some (expected go)` (Evidence 5). The fallback alternative is what keeps
that guard, and every other refusal, unchanged.

Multi-statement bodies are not refused by the evaluator; they run as
ordinary `forCount` bodies, and on the programs measured they give Go's
values or a refusal, never a different value (Evidence 6).

## What the owning phase must rebuild

Nothing from `spike/loop-bodies` is merged. The phase that adopts
multi-statement loop bodies must rebuild the following on its own branch,
under review:

1. **The block-body change**, as a recorded `-- GOFIPS` change in
   `DSLean/ExternalToLean/Parsing.lean`'s `addPrecedences`: `isBlockBody`
   (atom before is `"{"` and atom after is `"}"`, compared by text) and the
   slot `atomic(x:0 lookahead("}")) <|> x:60`, built from the `atomic`,
   `lookahead` and `orelse` parser aliases. Keep the fallback alternative:
   without it the trailing-separator guard's message changes (Evidence 5).
   `NOTES.md` and the note above `stmtLevel` in `Go/Grammar.lean` (the
   "one known limitation" paragraph, which says the conflict needs a third
   DSLean change) and the matching paragraphs in `Tests/GrammarStmt.lean`
   (constraint 4) and `Tests/Rejection.lean` ("A loop body holds exactly one
   statement") must be rewritten to describe it. On the branch only a
   comment above the `for` rule was added; that prose was left as it was.
2. **The re-pinned guard** in `Tests/Rejection.lean` (old and new behaviour
   under "What was tried"), and a guard that the change admits nothing
   else: the newline-separated body, the empty body `{ }`, and
   `for … { v = q; }` must keep their messages, as they do on the branch.
3. **Its scope if more brace rules are added.** The change applies to every
   slot written `"{" x "}"` in any `external` table. Today that is only the
   `for` body. A future rule of that shape gets the wider parse
   automatically. The argument that no old tree changes relies on the
   sequencing rule being the only rule below the delimited floor of 60; a
   future rule below 60 must re-check it.
4. **Statement separation.** The body still needs `;` between statements,
   and the normalizer already inserts them (`normalize-go.py`'s
   `insert_separators`, which recurses into blocks). A newline-separated
   body and an empty body `{ }` are still refused.
5. **The oracle selector mapping** (`tools/go-oracle`, `asts` mode:
   `SelectorExpr` on an identifier printed as `(var "x.f")`), or a real
   selector constructor if the owning phase adds one. spike/calls added
   `GoExpr.sel` for callees only, and both spike/calls and
   spike/composite-literals note that a dotted name elsewhere parses to one
   `var`. The two approaches must be reconciled into one. **Dotted names
   must be refused, or else become `sel`** (reconciled with spike (c)'s
   `GoExpr.sel`). Today a dotted name is an ordinary variable to the
   evaluator (measured on `6be9156`; the branch changes neither `identCast`
   nor `Semantics.lean`): `c.f := uint32(3); return c.f`
   evaluates to `ok (u32 3)` although Go rejects it, and only a read of an
   unbound dotted name is refused, with `typeError` (Evidence 7). Add
   rejection guards for both programs. The cause of the AES loop's
   `typeError` was not measured.
6. **What the inputs still need to evaluate.** Both inputs parse but
   `evalStmts` refuses both (Evidence 6). Running them needs typed loop
   bounds (`16` is untyped), a meaning for `c.rounds`, fixed-size arrays
   (`var w [64]uint32`, the AES tables), and conversions of non-literal
   operands (measured: `uint32(i)` with `i` an `int` is refused; the
   `uint32(p[j])` and `uint8(s0>>24)` forms in the inputs were not measured
   separately). None of this is part of the loop-body question.
7. **The AES multi-assignment.** The removed line
   `s0, s1, s2, s3 = t0, t1, t2, t3` is a four-target assignment.
   spike/calls adds two-target assignment from a call only; a four-target
   assignment of four expressions has no rule on any branch.
8. **Input preparation.** `tools/spike-loops.py` cuts the loops out of the
   function bodies with `normalize-go.py`'s own functions. The owning phase
   should take whole bodies through `tools/manifest.toml` and
   `normalize-go.py --emit` instead.
9. **Spike scaffolding that must not be carried over as is.** The `Spike`
   library and the `print-spike-asts` executable, with their
   `lakefile.toml` entries; `Spike/Loops.lean`, `Spike/PrintLoops.lean` and
   `Spike/fragments.json`; and the `reference/go1.24.7/sha256block.go` and
   `reference/go1.24.7/aes_generic.go` pins with their README entry. If the
   owning phase needs the two files, it pins them through
   `tools/manifest.toml` and its own sha check, under review.
10. **The Evidence 6 evaluator checks as tests.** They exist only as
    scratch files outside the repository (`/tmp/spike7/Eval.lean`,
    `/tmp/spike7/ev/Expr.lean`). The adopting phase should add them to
    `Tests/`: per-iteration `:=` shadowing in a multi-statement body (the
    outer `x` is still 1 after the loop, as in Go), and expression items in
    a body (`{ a + b; c = d }`, `{ c = d; a + b }`) being refused.
