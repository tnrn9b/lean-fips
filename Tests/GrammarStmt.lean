import GoFips140Lean.Go.Grammar
import GoFips140Lean.Go.Semantics
import Tests.Lower

/-! # Statement grammar

**Since Phase 1 the grammar parses into the surface tree** (`Go/Surface.lean`).
Every parse below is read through `GoTest.lx` or `GoTest.ls`
(`Tests/Lower.lean`), which lower it onto the evaluated tree, so the trees
pinned here are the ones pinned before. Where a note says a text parses to
`Go.rejectStmt`, it now parses to a surface statement that `Go.lower`
refuses, and `GoTest.ls` marks that statement `Go.rejectStmt`; the derivation
itself (`Go.lowered`) refuses the whole body instead.

The `go` category now parses Go STATEMENT text into `List Go.GoStmt`. The
headline check is the one the design asks for: the full body of
`ConstantTimeCompare`, parsed from its own source text, against the
`compareBody` fixture built by hand. Two independent routes to the same
AST — one a transliteration, one a parse — and they agree exactly.

## Four constraints on the input text, all forced and all pinned

Read these before the checks: each is a constraint on the Go text the
fragment accepts, not a detail of the test. The first three are deviations
from the stdlib text; the fourth is a limit on what can be embedded at all.

**1. Statements are separated by `;`.** A semicolon goes BETWEEN consecutive
statements at the same nesting level — never before a closing `}`, never
after the final statement. That exact rule, and not a looser one.

**It is NOT Go's automatic semicolon insertion.** Go's ASI puts a semicolon at
every statement end, including the last one in a block, and this grammar
rejects precisely that. Measured, all three positions:

| text | result |
|---|---|
| `a = b; c = d;` (trailing) | `some (unexpected end of input)` |
| `for i := 0; i < n; i++ { v = q; }` (before `}`) | `some (expected '}')` |
| `if a < b { return int(0); }` (before `}`) | `some (expected '}')` |

So "apply Go's own lexer rule" is the wrong description of what the normalizer must
do, and acting on it would fail on every block in the file.

**The justification is not that it is Go's rule, but that both forms are
legal Go and mean the same thing.** Checked directly with a Go toolchain
(go1.27.3) rather than argued: the separator-form `ConstantTimeCompare` body
compiles (`go build ./...` clean), passes `go vet ./...` clean, and a
differential test over six input pairs — empty, equal, unequal, and a length
mismatch — gives identical results to the stdlib form. `gofmt -d` on it emits
a diff removing exactly those semicolons, which is the same fact from the
other side: gofmt considers them redundant, not wrong.

The separator was forced. A bare juxtaposition rule makes the EXPRESSION
grammar ambiguous — `1 - 2 ^ 3` acquires a second reading, `1 - 2` then unary
`^ 3`, and 37 guards in `Tests/GrammarExpr.lean` break, the own
among them. A newline atom is not available (`invalid atom`). The note on the
sequencing rule in `Go/Grammar.lean` has the measurements.

**For the normalizer** this means the embedded source cannot be byte-identical to the
stdlib file. The design is that the input is the stdlib text
under a normalization of exactly two steps — `;` as a separator between
consecutive statements at the same nesting level, and tab expansion — with
the normalization performed by checked-in code that is APPLIED rather than
done by hand, and the sha256 check still taken against the ORIGINAL stdlib
file. See NOTES.md.

**2. Tabs cannot appear in the input.** Lean's tokeniser refuses a tab inside
the string literal it is parsing ("tabs are not allowed; please configure your
editor to expand them"), and the stdlib file indents with tabs. The text below
uses spaces. `Tests/Rejection.lean` pins the refusal.

**3. `ConstantTimeByteEq(v, 0)` is inlined.** `GoExpr` has no call
constructor, so the call is replaced by its own body
`int((uint32(v^0) - 1) >> 31)`. the `compareBody` made the same
substitution for the same reason, so the two agree on it.

**4. A loop body holds `;`-separated statements, and cannot be empty.** Not
a deviation but a LIMIT on the empty body: `for … { }` is ordinary Go and
does not parse, since there is no statement for it to produce. A body of
several statements parses since Phase 1, separated by `;` exactly as
constraint 1 says (between statements, never before the `}`); a
newline-separated body is refused like any other newline-separated list.
Until Phase 1 a body held exactly one statement: the sequencing rule must sit
below the delimited-slot floor of 60 or `var v byte` mis-parses, and the
`for` body slot is delimited. DSLean change 10, the block-body slot, lets
that one slot take a sequence when the closing `}` follows and leaves it
otherwise as it was; see the note above `Go.Precedence.stmtLevel` for the
argument that no previously accepted tree changes, and
`Tests/Rejection.lean` for the refusals that stay.

And one constraint that is not a deviation: `return 0` is spelled
`return int(0)`, because a bare `.lit` has no type (the
leaf-determined-types rule) and `evalStmts` refuses it. the fixture has
`.conv .int (.lit 0)` for the same reason. The untyped spelling parses to the
untyped tree and is refused on evaluation — checked below, so the rule is
visible rather than worked around. -/

open Go

/-! ## Fixtures, matching `Tests/SemanticsStmt.lean` -/

def tStore : Store :=
  { arrays := fun i =>
      if i = 0 then #[1, 2, 3, 4]
      else if i = 1 then #[1, 2, 3, 4]
      else if i = 2 then #[9, 9, 9, 9]
      else #[] }

def tFullA : GoValue := .sl ⟨0, 0, 4⟩
def tFullB : GoValue := .sl ⟨1, 0, 4⟩
def tFullC : GoValue := .sl ⟨2, 0, 4⟩
def tEmpty : GoValue := .sl ⟨0, 0, 0⟩

def tRet (r : Except GoPanic (Option GoValue × Store)) : Option (Option GoValue) :=
  match r with
  | .ok (v, _) => some v
  | .error _ => none

def tArr (r : Except GoPanic (Option GoValue × Store)) (b : Nat) : Option (Array UInt8) :=
  match r with
  | .ok (_, s) => some (s.arrays b)
  | .error _ => none

def tPan (r : Except GoPanic (Option GoValue × Store)) : Option GoPanic :=
  match r with
  | .ok _ => none
  | .error p => some p

/-! ## the hand-built `compareBody`, restated

  Copied from `Tests/SemanticsStmt.lean` rather than imported, so this file
  states independently what it expects and an edit to one cannot silently
  move the other. If the two ever disagree, that is the finding. -/

def compareBodyHand : List GoStmt :=
  [ .ifReturn (.bin .ne (.len (.var "x")) (.len (.var "y"))) (.conv .int (.lit 0))
  , .varDecl "v" .byte
  , .forCount "i" (.len (.var "x"))
      [ .compound .or "v"
          (.bin .xor (.index (.var "x") (.var "i")) (.index (.var "y") (.var "i"))) ]
  , .ret (.conv .int
      (.bin .shr
        (.bin .sub (.conv .uint32 (.bin .xor (.var "v") (.lit 0))) (.lit 1))
        (.lit 31))) ]

/-! ## The headline check: `ConstantTimeCompare`'s full body

  ```go
  func ConstantTimeCompare(x, y []byte) int {
      if len(x) != len(y) {
          return 0
      }

      var v byte

      for i := 0; i < len(x); i++ {
          v |= x[i] ^ y[i]
      }

      return ConstantTimeByteEq(v, 0)
  }
  ```

  The source text is parsed ONCE, into `compareParsed` below, and every check
  in this section uses that. An earlier draft repeated the text at four call
  sites in slightly different reflows, which is four chances for one of them
  to drift away from the others unnoticed. `fromExternal` needs a literal
  string, so the text cannot be lifted into a `def` and shared — but the
  PARSE can, which gets the same protection. -/

#guard (Go.lower (fromExternal go "if len(x) != len(y) {
        return int(0)
    };

    var v byte;

    for i := 0; i < len(x); i++ {
        v |= x[i] ^ y[i]
    };

    return int((uint32(v^0) - 1) >> 31)")).isOk
/-- `ConstantTimeCompare`'s body, parsed. The single source of truth for this
    section; see the note above for why it is the parse and not the text. -/
def compareParsed : List GoStmt :=
  Go.lowered (fromExternal go "if len(x) != len(y) {
        return int(0)
    };

    var v byte;

    for i := 0; i < len(x); i++ {
        v |= x[i] ^ y[i]
    };

    return int((uint32(v^0) - 1) >> 31)") (by decide)

-- **The parse equals the hand-built fixture exactly** — constructor for
-- constructor, including the `.conv .int (.lit 0)` on the guard's return and
-- the inlined `ByteEq` tail. This is the headline assertion.
#guard compareParsed = compareBodyHand

-- No `rejectStmt` anywhere in it, reachable or not. The AST equality above
-- would catch one, but only because the fixture happens to be spelled out;
-- this says it directly. See `Tests/Rejection.lean` for why an unreachable
-- refusal is not caught by running the body.
#guard Go.containsRejectList compareParsed = false

/-! ### … and the parse RUNS, giving the answers

  The AST equality above is the real assertion. These re-derive the own
  results THROUGH the parsed body, so a tree that matched but behaved
  differently could not slip past. -/

#guard tRet (runFn compareParsed ["x", "y"] [tFullA, tFullB] tStore)
  = some (some (GoValue.i64 1))

-- the empty-slice case, through the parse: two empty slices give 1, because the
-- loop runs zero times. A loop that ran once would index `x[0]` and be
-- refused, so this answer can only come from zero iterations.
#guard tRet (runFn compareParsed ["x", "y"] [tEmpty, tEmpty] tStore)
  = some (some (GoValue.i64 1))
-- Unequal contents give 0.
#guard tRet (runFn compareBodyHand ["x", "y"] [tFullA, tFullC] tStore)
  = some (some (GoValue.i64 0))
-- A length mismatch gives 0 WITHOUT panicking: the `ifReturn` guard fires.
#guard tRet (runFn compareBodyHand ["x", "y"] [.sl ⟨0, 0, 2⟩, tFullB] tStore)
  = some (some (GoValue.i64 0))
#guard tPan (runFn compareBodyHand ["x", "y"] [.sl ⟨0, 0, 2⟩, tFullB] tStore) = none

/-! ## `ConstantTimeCopy`'s full body, likewise

  ```go
  func ConstantTimeCopy(v int, x, y []byte) {
      if len(x) != len(y) {
          panic("subtle: slices have different lengths")
      }

      xmask := byte(v - 1)
      ymask := byte(^(v - 1))
      for i := 0; i < len(x); i++ {
          x[i] = x[i]&xmask | y[i]&ymask
      }
  }
  ```

  the `copyBody` ends with a `.retVoid` that has no source text — Go's
  function body simply ends — so the parse is that fixture without it. Stated
  explicitly so the difference is deliberate rather than a surprise. -/

def copyBodyHandNoVoid : List GoStmt :=
  [ .ifPanic (.bin .ne (.len (.var "x")) (.len (.var "y")))
      "subtle: slices have different lengths"
  , .define "xmask" (.conv .byte (.bin .sub (.var "v") (.lit 1)))
  , .define "ymask" (.conv .byte (.bnot (.bin .sub (.var "v") (.lit 1))))
  , .forCount "i" (.len (.var "x"))
      [ .assignIdx (.var "x") (.var "i")
          (.bin .or
            (.bin .and (.index (.var "x") (.var "i")) (.var "xmask"))
            (.bin .and (.index (.var "y") (.var "i")) (.var "ymask"))) ] ]

#guard (Go.lower (fromExternal go "if len(x) != len(y) {
        panic(\"subtle: slices have different lengths\")
    };

    xmask := byte(v - 1);
    ymask := byte(^(v - 1));
    for i := 0; i < len(x); i++ {
        x[i] = x[i]&xmask | y[i]&ymask
    }")).isOk
/-- `ConstantTimeCopy`'s body, parsed. Parsed once for the same reason
    `compareParsed` is. -/
def copyParsed : List GoStmt :=
  Go.lowered (fromExternal go "if len(x) != len(y) {
        panic(\"subtle: slices have different lengths\")
    };

    xmask := byte(v - 1);
    ymask := byte(^(v - 1));
    for i := 0; i < len(x); i++ {
        x[i] = x[i]&xmask | y[i]&ymask
    }") (by decide)

#guard copyParsed = copyBodyHandNoVoid
#guard Go.containsRejectList copyParsed = false

-- The trailing `.retVoid` really is the only difference from the
-- `copyBody`: append it and the two agree.
#guard copyParsed ++ [GoStmt.retVoid] = copyBodyHandNoVoid ++ [GoStmt.retVoid]

-- and it runs: Go's doc says "copies y into x iff v == 1".
#guard tArr (runFn copyBodyHandNoVoid ["v", "x", "y"]
    [.i64 1, tFullA, tFullC] tStore) 0 = some #[9, 9, 9, 9]
#guard tArr (runFn copyBodyHandNoVoid ["v", "x", "y"]
    [.i64 0, tFullA, tFullC] tStore) 0 = some #[1, 2, 3, 4]
-- a length mismatch panics, with the Go source's own message
#guard tPan (runFn copyBodyHandNoVoid ["v", "x", "y"]
    [.i64 1, .sl ⟨0, 0, 2⟩, tFullB] tStore)
  = some (GoPanic.msg "subtle: slices have different lengths")

/-! ## One check per statement rule -/

#guard (GoTest.ls (fromExternal go "var v byte")) = [.varDecl "v" .byte]
#guard (GoTest.ls (fromExternal go "var v uint8")) = [.varDecl "v" .uint8]
#guard (GoTest.ls (fromExternal go "var v uint32")) = [.varDecl "v" .uint32]
#guard (GoTest.ls (fromExternal go "var v uint64")) = [.varDecl "v" .uint64]
#guard (GoTest.ls (fromExternal go "var v int32")) = [.varDecl "v" .int32]
#guard (GoTest.ls (fromExternal go "var v int64")) = [.varDecl "v" .int64]
#guard (GoTest.ls (fromExternal go "var v int")) = [.varDecl "v" .int]
-- `byte` and `uint8` stay distinct here too, as they do in `GoType`.
#guard (GoTest.ls (fromExternal go "var v byte"))
  ≠ (GoTest.ls (fromExternal go "var v uint8"))

#guard (GoTest.ls (fromExternal go "a := b")) = [.define "a" (.var "b")]
#guard (GoTest.ls (fromExternal go "a = b")) = [.assign "a" (.var "b")]
-- `:=` and `=` are different statements, not one spelling of the other.
#guard (GoTest.ls (fromExternal go "a := b")) ≠ (GoTest.ls (fromExternal go "a = b"))
-- a compound right-hand side reaches the operand slot whole, which is what
-- `stmtLevel` is chosen for
#guard (GoTest.ls (fromExternal go "a = b ^ c"))
  = [.assign "a" (.bin .xor (.var "b") (.var "c"))]
#guard (GoTest.ls (fromExternal go "a = ^(b - 1) & c | (b - 1) & d"))
  = [.assign "a"
      (.bin .or (.bin .and (.bnot (.bin .sub (.var "b") (.lit 1))) (.var "c"))
                (.bin .and (.bin .sub (.var "b") (.lit 1)) (.var "d")))]

#guard (GoTest.ls (fromExternal go "x[i] = q"))
  = [.assignIdx (.var "x") (.var "i") (.var "q")]
-- a computed index and a computed right-hand side
#guard (GoTest.ls (fromExternal go "x[i - 1] = y[i] ^ q"))
  = [.assignIdx (.var "x") (.bin .sub (.var "i") (.lit 1))
      (.bin .xor (.index (.var "y") (.var "i")) (.var "q"))]

/-! ### Compound assignment, one per operator Go spells

  Go has `+= -= *= |= ^= &= &^= <<= >>=` and no others. There is no
  comparison-assignment, so `GoBinOp`'s six comparisons get no compound rule —
  which is why `Tests/SemanticsStmt.lean`'s refusal of `.compound .lt` cannot
  arise from real source text. -/

#guard (GoTest.ls (fromExternal go "v |= q")) = [.compound .or "v" (.var "q")]
#guard (GoTest.ls (fromExternal go "v ^= q")) = [.compound .xor "v" (.var "q")]
#guard (GoTest.ls (fromExternal go "v &= q")) = [.compound .and "v" (.var "q")]
#guard (GoTest.ls (fromExternal go "v &^= q")) = [.compound .andNot "v" (.var "q")]
#guard (GoTest.ls (fromExternal go "v += q")) = [.compound .add "v" (.var "q")]
#guard (GoTest.ls (fromExternal go "v -= q")) = [.compound .sub "v" (.var "q")]
#guard (GoTest.ls (fromExternal go "v *= q")) = [.compound .mul "v" (.var "q")]
#guard (GoTest.ls (fromExternal go "v <<= q")) = [.compound .shl "v" (.var "q")]
#guard (GoTest.ls (fromExternal go "v >>= q")) = [.compound .shr "v" (.var "q")]
-- `&^=` is one token, not `&` then `^=`.
#guard (GoTest.ls (fromExternal go "v &^= q")) ≠ (GoTest.ls (fromExternal go "v &= q"))
-- the real accumulator from `ConstantTimeCompare`
#guard (GoTest.ls (fromExternal go "v |= x[i] ^ y[i]"))
  = [.compound .or "v"
      (.bin .xor (.index (.var "x") (.var "i")) (.index (.var "y") (.var "i")))]

#guard (GoTest.ls (fromExternal go "return q")) = [.ret (.var "q")]
#guard (GoTest.ls (fromExternal go "return int(0)")) = [.ret (.conv .int (.lit 0))]
-- A bare literal parses to the UNTYPED tree, which `evalStmts` then refuses.
-- The grammar is a parser; the refusal is the semantics' business. This is
-- Leaf-determined typing (fail, do not default) seen through the grammar.
#guard (GoTest.ls (fromExternal go "return 0")) = [.ret (.lit 0)]
#guard (match evalStmts { env := [], store := tStore }
    (GoTest.ls (fromExternal go "return 0")) with
  | .error p => some p | .ok _ => none) = some GoPanic.typeError
-- and the typed spelling runs
#guard (match evalStmts { env := [], store := tStore }
    (GoTest.ls (fromExternal go "return int(0)")) with
  | .ok (_, v) => some v | .error _ => none) = some (some (GoValue.i64 0))

#guard (GoTest.ls (fromExternal go "return")) = [.retVoid]
-- `return` with no operand is `retVoid`, a different statement from `ret`.
#guard (GoTest.ls (fromExternal go "return")) ≠ (GoTest.ls (fromExternal go "return q"))

#guard (GoTest.ls (fromExternal go "if q != r { return int(0) }"))
  = [.ifReturn (.bin .ne (.var "q") (.var "r")) (.conv .int (.lit 0))]
-- the real guard from `ConstantTimeCompare`
#guard (GoTest.ls (fromExternal go "if len(x) != len(y) { return int(0) }"))
  = [.ifReturn (.bin .ne (.len (.var "x")) (.len (.var "y"))) (.conv .int (.lit 0))]
-- `ifReturn` carries a VALUE and has no void form, so `if c { return }` is
-- outside the fragment. Pinned in `Tests/Rejection.lean`.

#guard (GoTest.ls (fromExternal go "if q != r { panic(\"subtle: slices have different lengths\") }"))
  = [.ifPanic (.bin .ne (.var "q") (.var "r")) "subtle: slices have different lengths"]

#guard (GoTest.ls (fromExternal go "for i := 0; i < len(x); i++ { v |= q }"))
  = [.forCount "i" (.len (.var "x")) [.compound .or "v" (.var "q")]]
-- nested loops
#guard (GoTest.ls (fromExternal go "for i := 0; i < n; i++ { for j := 0; j < m; j++ { v |= q } }"))
  = [.forCount "i" (.var "n") [.forCount "j" (.var "m") [.compound .or "v" (.var "q")]]]
-- A loop body may hold several `;`-separated statements (Phase 1,
-- the block-body slot; checked at the end of this file) and cannot be
-- empty; the empty body is legal Go and is REFUSED here, pinned in
-- `Tests/Rejection.lean`. See the note above `Precedence.stmtLevel`.

/-! ## Sequencing

  A statement list is a sequence, separated by `;` (see deviation 1 in the
  header). Order is preserved and the list is FLAT, not right-nested. -/

#guard (GoTest.ls (fromExternal go "a := b; c = d"))
  = [.define "a" (.var "b"), .assign "c" (.var "d")]
#guard (GoTest.ls (fromExternal go "a := b; c = d; e = f"))
  = [.define "a" (.var "b"), .assign "c" (.var "d"), .assign "e" (.var "f")]
-- four, so the flatness is not an artefact of two or three
#guard (GoTest.ls (fromExternal go "a := b; c = d; e = f; g = h"))
  = [.define "a" (.var "b"), .assign "c" (.var "d"), .assign "e" (.var "f"),
     .assign "g" (.var "h")]
-- order matters, so a reversed list is a different parse
#guard (GoTest.ls (fromExternal go "a := b; c = d"))
  ≠ (GoTest.ls (fromExternal go "c = d; a := b"))
-- a `return` in the middle still parses; that it STOPS execution is the
-- semantics' business, pinned in `Tests/SemanticsStmt.lean`.
#guard (GoTest.ls (fromExternal go "return q; w = r"))
  = [.ret (.var "q"), .assign "w" (.var "r")]
-- mixed statement kinds in one list
#guard (GoTest.ls (fromExternal go "var v byte; v |= q; return v"))
  = [.varDecl "v" .byte, .compound .or "v" (.var "q"), .ret (.var "v")]

/-! ## Whitespace is not significant

  The same statements with different line breaks and indentation give the same
  tree — except for tabs, which Lean's tokeniser refuses outright (deviation 2
  in the header). -/

#guard (GoTest.ls (fromExternal go "a := b; c = d"))
  = (GoTest.ls (fromExternal go "a := b;
        c = d"))
#guard (GoTest.ls (fromExternal go "for i := 0; i < n; i++ { v |= q }"))
  = (GoTest.ls (fromExternal go "for i := 0;
        i < n;
        i++ {
            v |= q
        }"))
#guard (GoTest.ls (fromExternal go "v|=x[i]^y[i]"))
  = (GoTest.ls (fromExternal go "v |= x[i] ^ y[i]"))

/-! ## Expressions still parse as expressions

  Adding the statement rules must not disturb the table — and the first
  attempt at the sequencing rule DID, in 37 places (see the header). These are
  a spot check in this file; `Tests/GrammarExpr.lean` is the real guard and
  passes in full. -/

#guard (GoTest.lx (fromExternal go "a + b")) = .bin .add (.var "a") (.var "b")
-- operator precedence, the case the juxtaposition rule broke
#guard (GoTest.lx (fromExternal go "^(v-1)&x | (v-1)&y"))
  = .bin .or (.bin .and (.bnot (.bin .sub (.var "v") (.lit 1))) (.var "x"))
             (.bin .and (.bin .sub (.var "v") (.lit 1)) (.var "y"))
-- the two shapes whose ambiguity killed juxtaposition: a binary operator that
-- could also be read as the unary one starting a new statement
#guard (GoTest.lx (fromExternal go "1 - 2 ^ 3"))
  = .bin .xor (.bin .sub (.lit 1) (.lit 2)) (.lit 3)
#guard (GoTest.lx (fromExternal go "1 & 2 | 3 & 4"))
  = .bin .or (.bin .and (.lit 1) (.lit 2)) (.bin .and (.lit 3) (.lit 4))
#guard (GoTest.lx (fromExternal go "^a ^ a")) = .bin .xor (.bnot (.var "a")) (.var "a")
#guard (GoTest.lx (fromExternal go "int((uint32(x^y) - 1) >> 31)"))
  = .conv .int
      (.bin .shr
        (.bin .sub (.conv .uint32 (.bin .xor (.var "x") (.var "y"))) (.lit 1))
        (.lit 31))
#guard (GoTest.lx (fromExternal go "x[i]")) = .index (.var "x") (.var "i")
#guard (GoTest.lx (fromExternal go "min(a, b)")) = .min2 (.var "a") (.var "b")
#guard (GoTest.lx (fromExternal go "len(s)")) = .len (.var "s")
#guard (GoTest.lx (fromExternal go "x")) = .var "x"
#guard (GoTest.lx (fromExternal go "1")) = .lit 1

/-! ## Phase 1 statements (Phase 1)

  These guards pin the SURFACE tree, the tree `go-oracle asts` prints, as
  the call and selector guards in `Tests/GrammarExpr.lean` do: `Go.lower`
  refuses every form in this section except `return` with at most one result
  and `var x T` at one of the eight basic types, because the evaluated tree has
  no multi-value assignment, increment, expression statement or multi-result
  return. The refusals are pinned in `Tests/Lower.lean` and below.

  `tools/oracle-fixtures/asts-fixtures.json` holds every statement in this
  section, and `tools/oracle-check.sh asts` checks that go/parser reads each
  one as this grammar does. -/

section StmtTrees
open Go.Surface

-- Eight statement trees.
#guard (fromExternal go "x6, x5 = bits.Mul64(x4, y)" : List SStmt)
  = [.assign [.ident "x6", .ident "x5"]
      [.call (.sel (.ident "bits") "Mul64") [.ident "x4", .ident "y"]]]
#guard (fromExternal go "s0, s1, s2, s3 = t0, t1, t2, t3" : List SStmt)
  = [.assign [.ident "s0", .ident "s1", .ident "s2", .ident "s3"]
      [.ident "t0", .ident "t1", .ident "t2", .ident "t3"]]
#guard (fromExternal go "_, c := bits.Add64(a, b, 0)" : List SStmt)
  = [.define ["_", "c"] [.call (.sel (.ident "bits") "Add64") [.ident "a", .ident "b", .lit 0]]]
#guard (fromExternal go "i++" : List SStmt) = [.incDec (.ident "i") true]
#guard (fromExternal go "p256CmovznzU64(&x, c, a, b)" : List SStmt)
  = [.exprStmt (.call (.ident "p256CmovznzU64")
      [.addrOf (.ident "x"), .ident "c", .ident "a", .ident "b"])]
#guard (fromExternal go "var b bool" : List SStmt) = [.varDecl "b" (.basic "bool")]
#guard (fromExternal go "return x, y" : List SStmt) = [.ret [.ident "x", .ident "y"]]
#guard (fromExternal go "if c { return 0, false }" : List SStmt)
  = [.ifReturn (.ident "c") [.lit 0, .ident "false"]]

-- Multi-value assignment and define: any number of targets and values.
#guard (fromExternal go "a, b = c, d" : List SStmt)
  = [.assign [.ident "a", .ident "b"] [.ident "c", .ident "d"]]
#guard (fromExternal go "a, b := c, d" : List SStmt)
  = [.define ["a", "b"] [.ident "c", .ident "d"]]
#guard (fromExternal go "a, b, c := f(x)" : List SStmt)
  = [.define ["a", "b", "c"] [.call (.ident "f") [.ident "x"]]]
-- Targets may be indexed or selected (`=` only), and values any expression.
#guard (fromExternal go "x[0], c.f = a + b, g(y)" : List SStmt)
  = [.assign [.index (.ident "x") (.lit 0), .sel (.ident "c") "f"]
      [.binop "+" (.ident "a") (.ident "b"), .call (.ident "g") [.ident "y"]]]
-- One target, several values, and the reverse, parse as go/parser reads
-- them (and are refused by Go's type checker, and by `lower`).
#guard (fromExternal go "a = b, c" : List SStmt)
  = [.assign [.ident "a"] [.ident "b", .ident "c"]]
#guard (fromExternal go "a, b = c" : List SStmt)
  = [.assign [.ident "a", .ident "b"] [.ident "c"]]

-- The blank identifier, as a target in any position (spec Amendment 15).
#guard (fromExternal go "x, _ = bits.Sub64(a, b, 0)" : List SStmt)
  = [.assign [.ident "x", .ident "_"] [.call (.sel (.ident "bits") "Sub64") [.ident "a", .ident "b", .lit 0]]]
#guard (fromExternal go "_, x = f()" : List SStmt)
  = [.assign [.ident "_", .ident "x"] [.call (.ident "f") []]]
#guard (fromExternal go "_, _ = f()" : List SStmt)
  = [.assign [.ident "_", .ident "_"] [.call (.ident "f") []]]
#guard (fromExternal go "_ = e" : List SStmt) = [.assign [.ident "_"] [.ident "e"]]
#guard (fromExternal go "a, _, c := f()" : List SStmt)
  = [.define ["a", "_", "c"] [.call (.ident "f") []]]
#guard (fromExternal go "_, _, c := f()" : List SStmt)
  = [.define ["_", "_", "c"] [.call (.ident "f") []]]
#guard (fromExternal go "c, _ := f()" : List SStmt)
  = [.define ["c", "_"] [.call (.ident "f") []]]

-- Increment and decrement. `--` reaches the grammar as `~-~` (the Go lexical
-- pre-scan; see NOTES.md, DSLean change 8).
#guard (fromExternal go "i--" : List SStmt) = [.incDec (.ident "i") false]
#guard (fromExternal go "x[i]++" : List SStmt) = [.incDec (.index (.ident "x") (.ident "i")) true]
#guard (fromExternal go "c.n--" : List SStmt) = [.incDec (.sel (.ident "c") "n") false]

-- A call as a statement, of any callee and arity.
#guard (fromExternal go "f()" : List SStmt) = [.exprStmt (.call (.ident "f") [])]
#guard (fromExternal go "c.f(x)" : List SStmt)
  = [.exprStmt (.call (.sel (.ident "c") "f") [.ident "x"])]

-- `var x T` for every predeclared integer type and `bool`.
#guard (fromExternal go "var v uint" : List SStmt) = [.varDecl "v" (.basic "uint")]
#guard (fromExternal go "var v uint16" : List SStmt) = [.varDecl "v" (.basic "uint16")]
#guard (fromExternal go "var v int8" : List SStmt) = [.varDecl "v" (.basic "int8")]
#guard (fromExternal go "var v int16" : List SStmt) = [.varDecl "v" (.basic "int16")]
#guard (fromExternal go "var v uintptr" : List SStmt) = [.varDecl "v" (.basic "uintptr")]
#guard (fromExternal go "var v rune" : List SStmt) = [.varDecl "v" (.basic "rune")]
#guard (fromExternal go "var v uint64" : List SStmt) = [.varDecl "v" (.basic "uint64")]

-- Multi-result `return`, and the guarded form with any number of results.
#guard (fromExternal go "return a, b, c" : List SStmt)
  = [.ret [.ident "a", .ident "b", .ident "c"]]
#guard (fromExternal go "return f(a, b), c" : List SStmt)
  = [.ret [.call (.ident "f") [.ident "a", .ident "b"], .ident "c"]]
#guard (fromExternal go "if a < b { return x }" : List SStmt)
  = [.ifReturn (.binop "<" (.ident "a") (.ident "b")) [.ident "x"]]
#guard (fromExternal go "if a == 0 { return x, y, z }" : List SStmt)
  = [.ifReturn (.binop "==" (.ident "a") (.lit 0)) [.ident "x", .ident "y", .ident "z"]]

-- In a sequence, in each position, and in a loop body.
#guard (fromExternal go "x6, x5 = bits.Mul64(x4, y); p256CmovznzU64(&x, c, a, b); i++" : List SStmt)
  = [.assign [.ident "x6", .ident "x5"]
      [.call (.sel (.ident "bits") "Mul64") [.ident "x4", .ident "y"]],
     .exprStmt (.call (.ident "p256CmovznzU64")
      [.addrOf (.ident "x"), .ident "c", .ident "a", .ident "b"]),
     .incDec (.ident "i") true]
#guard (fromExternal go "f(); g(); return a, b" : List SStmt)
  = [.exprStmt (.call (.ident "f") []), .exprStmt (.call (.ident "g") []),
     .ret [.ident "a", .ident "b"]]
#guard (fromExternal go "for i := 0; i < n; i++ { f(i) }" : List SStmt)
  = [.forCount "i" (.ident "n") [.exprStmt (.call (.ident "f") [.ident "i"])]]
#guard (fromExternal go "for i := 0; i < n; i++ { x[i]++ }" : List SStmt)
  = [.forCount "i" (.ident "n") [.incDec (.index (.ident "x") (.ident "i")) true]]

-- The real loop header still parses as `forCount`, and the existing
-- single-value forms are unchanged.
#guard (fromExternal go "for i := 0; i < len(x); i++ { v |= q }" : List SStmt)
  = [.forCount "i" (.call (.ident "len") [.ident "x"]) [.compound "|=" (.ident "v") (.ident "q")]]
#guard (fromExternal go "x = f(a, b)" : List SStmt)
  = [.assign [.ident "x"] [.call (.ident "f") [.ident "a", .ident "b"]]]
#guard (fromExternal go "return" : List SStmt) = [.ret []]

-- The call statement in derivation position: `Go.lowered` takes the
-- statement list, and `lower` refuses the expression statement by name.
#guard refusedAs (fromExternal go "p256CmovznzU64(&x, c, a, b)") "exprStmt"
#guard refusedAs (fromExternal go "x6, x5 = bits.Mul64(x4, y)") "assign"
#guard refusedAs (fromExternal go "_, c := bits.Add64(a, b, 0)") "define"
#guard refusedAs (fromExternal go "i++") "incDec"
#guard refusedAs (fromExternal go "return x, y") "ret"
#guard refusedAs (fromExternal go "if c { return 0, false }") "ifReturn"
#guard refusedAs (fromExternal go "var b bool") "varDecl"
#guard refusedAs (fromExternal go "_ = e") "assign"

end StmtTrees

/-! ## Forms the Phase 1 functions need (Phase 1)

  Parsing every Phase 1 function (`tools/phase1-set.tsv`) found four forms
  the grammar did not read, all accepted by go/parser:

  * a dereference `*e`, in an expression and as an assignment target
    (`*v = *u`, `ret := *d`, `*NewCMAC(b)`), and the conversion of a
    parenthesized pointer type, `(*[4]uint64)(&diff)` and `(*T)(&x)`;
  * a generic type instantiated in a composite literal,
    `&Curve[*nistec.P224Point]{…}` (ecdh);
  * `var` with several names, `var a, b, c field.Element` (edwards25519),
    and with a value, `var mask uint32 = (1 << d) - 1` (mlkem);
  * `in` as an identifier (nistec's `boothW5(in uint64)`), a keyword to
    Lean's tokenizer.

  Each tree below is the one go/parser gives: the same fragments are in
  `tools/oracle-fixtures/asts-fixtures.json`, which `tools/oracle-check.sh
  asts` checks against `go-oracle asts`. `lower` refuses every new form by
  name. -/

section CallsAndResults
open Go.Surface

-- Dereference.
#guard (fromExternal go "*v = *u" : List SStmt)
  = [.assign [.deref (.ident "v")] [.deref (.ident "u")]]
#guard (fromExternal go "ret := *d" : List SStmt) = [.define ["ret"] [.deref (.ident "d")]]
#guard (fromExternal go "*out1 = x2" : List SStmt) = [.assign [.deref (.ident "out1")] [.ident "x2"]]
-- The operand is a unary operand, as for `-` and `^`: a call, a selector and
-- an index bind tighter than `*`.
#guard (fromExternal go "return &CounterKDF{mac: *NewCMAC(b)}" : List SStmt)
  = [.ret [.addrOf (.composite (some (.named none "CounterKDF"))
      [(some (.ident "mac"), .deref (.call (.ident "NewCMAC") [.ident "b"]))])]]
#guard (fromExternal go "*dest = v.points[x/2]" : List SStmt)
  = [.assign [.deref (.ident "dest")]
      [.index (.sel (.ident "v") "points") (.binop "/" (.ident "x") (.lit 2))]]
#guard (fromExternal go "x = *v.p" : List SStmt) = [.assign [.ident "x"] [.deref (.sel (.ident "v") "p")]]
#guard (fromExternal go "x = *a[i]" : List SStmt)
  = [.assign [.ident "x"] [.deref (.index (.ident "a") (.ident "i"))]]
-- Binary `*` before a dereference.
#guard (fromExternal go "x = a * *b" : List SStmt)
  = [.assign [.ident "x"] [.binop "*" (.ident "a") (.deref (.ident "b"))]]
-- A pointer type where a type is wanted keeps the tree it had.
#guard (fromExternal go "var p *T" : List SStmt) = [.varDecl "p" (.ptr (.named none "T"))]
#guard (fromExternal go "var p *nistec.P256Point" : List SStmt)
  = [.varDecl "p" (.ptr (.named (some "nistec") "P256Point"))]
#guard (fromExternal go "x := []*T{a}" : List SStmt)
  = [.define ["x"] [.composite (some (.slice (.ptr (.named none "T")))) [(none, .ident "a")]]]
-- Conversions to a pointer type: a call of a parenthesized type. A named type
-- reads as a dereference, as go/parser reads `(*T)`; `*[4]uint64` has no
-- expression reading, so in parentheses it is a type in expression position.
#guard (fromExternal go "f((*T)(&x))" : List SStmt)
  = [.exprStmt (.call (.ident "f") [.call (.deref (.ident "T")) [.addrOf (.ident "x")]])]
#guard (fromExternal go "fiatScalarNonzero(&nonzero, (*[4]uint64)(&diff))" : List SStmt)
  = [.exprStmt (.call (.ident "fiatScalarNonzero")
      [.addrOf (.ident "nonzero"),
       .call (.typeExpr (.ptr (.array 4 (.basic "uint64")))) [.addrOf (.ident "diff")]])]
#guard refusedAs (fromExternal go "*v = *u") "assign"
#guard refusedAs (fromExternal go "ret := *d") "deref"

-- A generic type in a composite literal.
#guard (fromExternal go "return &Curve[*nistec.P224Point]{curve: p224, N: p224Order,}" : List SStmt)
  = [.ret [.addrOf (.composite
      (some (.generic (.named none "Curve") (.ptr (.named (some "nistec") "P224Point"))))
      [(some (.ident "curve"), .ident "p224"), (some (.ident "N"), .ident "p224Order")])]]

-- `var` with several names, and with a value. `var x T` is still `varDecl`.
#guard (fromExternal go "var YplusX, YminusX, PP field.Element" : List SStmt)
  = [.varSpec ["YplusX", "YminusX", "PP"] (.named (some "field") "Element") []]
#guard (fromExternal go "var t1, t2 [4]uint64" : List SStmt)
  = [.varSpec ["t1", "t2"] (.array 4 (.basic "uint64")) []]
#guard (fromExternal go "var mask uint32 = (1 << d) - 1" : List SStmt)
  = [.varSpec ["mask"] (.basic "uint32")
      [.binop "-" (.binop "<<" (.lit 1) (.ident "d")) (.lit 1)]]
#guard (fromExternal go "var x [4]uint64; var a, b T; x = a" : List SStmt)
  = [.varDecl "x" (.array 4 (.basic "uint64")), .varSpec ["a", "b"] (.named none "T") [],
     .assign [.ident "x"] [.ident "a"]]
#guard refusedAs (fromExternal go "var a, b T") "varSpec"
#guard refusedAs (fromExternal go "var x uint32 = 1") "varSpec"

-- `in` as an identifier.
#guard (fromExternal go "s := ^((in >> 5) - 1)" : List SStmt)
  = [.define ["s"] [.unop "^" (.binop "-" (.binop ">>" (.ident "in") (.lit 5)) (.lit 1))]]
#guard (fromExternal go "return uint8(d), int(s & 1)" : List SStmt)
  = [.ret [.call (.ident "uint8") [.ident "d"],
           .call (.ident "int") [.binop "&" (.ident "s") (.lit 1)]]]

end CallsAndResults

/-! ## Multi-statement loop bodies (Phase 1)

  A `for` body holds any number of `;`-separated statements since the
  block-body slot (DSLean change 10, `(blockBody := true)` on the `for` rule;
  see NOTES.md and the note above `Go.Precedence.stmtLevel`). The separator
  rule is the one in constraint 1 above: between statements, never before
  the closing `}`. The trees below are the ones go/parser gives; the same
  fragments are in `tools/oracle-fixtures/asts-fixtures.json`. -/

section LoopBlockBodies
open Go.Surface

-- Two statements, on the surface tree and lowered.
#guard (fromExternal go "for i := 0; i < n; i++ { v |= q; w = r }" : List SStmt)
  = [.forCount "i" (.ident "n")
      [.compound "|=" (.ident "v") (.ident "q"), .assign [.ident "w"] [.ident "r"]]]
#guard (GoTest.ls (fromExternal go "for i := 0; i < n; i++ { v |= q; w = r }"))
  = [.forCount "i" (.var "n") [.compound .or "v" (.var "q"), .assign "w" (.var "r")]]
-- Three, with a `:=`, an index assignment and a compound assignment.
#guard (GoTest.ls (fromExternal go "for i := 0; i < n; i++ { j := i * 4; s[j] = ^a; k += 4 }"))
  = [.forCount "i" (.var "n")
      [.define "j" (.bin .mul (.var "i") (.lit 4)),
       .assignIdx (.var "s") (.var "j") (.bnot (.var "a")),
       .compound .add "k" (.lit 4)]]
-- A guard inside the body, then an assignment; precedence inside each item
-- is the expression table's (`a == b & c` is `a == (b & c)`).
#guard (GoTest.ls (fromExternal go "for i := 0; i < n; i++ { if a == b & c { return int(1) }; x = a - b - c }"))
  = [.forCount "i" (.var "n")
      [.ifReturn (.bin .eq (.var "a") (.bin .and (.var "b") (.var "c"))) (.conv .int (.lit 1)),
       .assign "x" (.bin .sub (.bin .sub (.var "a") (.var "b")) (.var "c"))]]
-- Nested, with several statements at both levels; the outer list is flat.
#guard (GoTest.ls (fromExternal go "for i := 0; i < n; i++ { a = b; for j := 0; j < m; j++ { c = d; e = f }; g = h }"))
  = [.forCount "i" (.var "n")
      [.assign "a" (.var "b"),
       .forCount "j" (.var "m") [.assign "c" (.var "d"), .assign "e" (.var "f")],
       .assign "g" (.var "h")]]
-- A loop between two statements: the `;` after the `}` belongs to the outer
-- list, not to the body.
#guard (GoTest.ls (fromExternal go "a = b; for i := 0; i < n; i++ { x = y; z = w }; c = d"))
  = [.assign "a" (.var "b"),
     .forCount "i" (.var "n") [.assign "x" (.var "y"), .assign "z" (.var "w")],
     .assign "c" (.var "d")]
-- Call statements and composite literals in a body.
#guard (fromExternal go "for i := 0; i < n; i++ { f(i); x = T{a, b} }" : List SStmt)
  = [.forCount "i" (.ident "n")
      [.exprStmt (.call (.ident "f") [.ident "i"]),
       .assign [.ident "x"] [.composite (some (.named none "T")) [(none, .ident "a"), (none, .ident "b")]]]]
-- Line breaks inside the body are not significant (the `;` still is).
#guard (GoTest.ls (fromExternal go "for i := 0; i < n; i++ { v |= q; w = r }"))
  = (GoTest.ls (fromExternal go "for i := 0; i < n; i++ {
            v |= q;
            w = r
        }"))

/-! ### Evaluating a multi-statement body (spike (a), Evidence 6)

  The body is the `List GoStmt` of an ordinary `forCount`, which `evalStmts`
  runs statement by statement; the change gives it no new meaning. These are
  the spike's programs, run through `Go.lower` (which refuses nothing in
  them) and `evalStmts`. The values are Go's, measured on the spike with a Go
  toolchain: 17, 12, 2, 1. -/

/-- Lower a parse and run it from an empty environment: `none` if `lower`
    refuses, else `evalStmts`' result with the store dropped. -/
def t8Run (ss : List SStmt) : Option (Except GoPanic (Option GoValue)) :=
  match Go.lower ss with
  | .error _ => none
  | .ok g => some (match evalStmts { env := [], store := tStore } g with
      | .ok (_, v) => .ok v
      | .error p => .error p)

def t8Ok (r : Option (Except GoPanic (Option GoValue))) : Option GoValue :=
  match r with
  | some (.ok (some v)) => some v
  | _ => none

def t8Err (r : Option (Except GoPanic (Option GoValue))) : Option GoPanic :=
  match r with
  | some (.error p) => some p
  | _ => none

-- Program 1: two compound assignments per iteration. Go: 17.
#guard t8Ok (t8Run (fromExternal go "var s uint32; var t uint32; for i := 0; i < int(5); i++ { s += uint32(3); t ^= s << 1 }; return s ^ t"))
  = some (.u32 17)
-- Programs 3 and 4: a `:=` in a multi-statement body shadows the outer `x`
-- for that iteration only, as in Go. Each iteration reads the OUTER `x`
-- (1), so `s` is 2 after the loop, and the outer `x` is still 1.
#guard t8Ok (t8Run (fromExternal go "var s uint32; x := uint32(1); for i := 0; i < int(2); i++ { x := x + uint32(1); s = x }; return s"))
  = some (.u32 2)
#guard t8Ok (t8Run (fromExternal go "var s uint32; x := uint32(1); for i := 0; i < int(2); i++ { x := x + uint32(1); s = x }; return x"))
  = some (.u32 1)
-- Program 2 (Go: 12) is REFUSED, and not because of the body: the
-- conversion `uint32(i)` of a non-literal `int` is refused on its own
-- (`evalExpr` converts typed leaves only), as the spike measured. With the
-- conversion replaced by a typed constant, the same two-statement body runs
-- and gives Go's value for that program, 12.
#guard t8Err (t8Run (fromExternal go "var s uint32; for i := 0; i < int(3); i++ { j := uint32(i) * uint32(4); s += j }; return s"))
  = some .typeError
#guard t8Err (t8Run (fromExternal go "var s uint32; for i := 0; i < int(3); i++ { s += uint32(i) }; return s"))
  = some .typeError
#guard t8Ok (t8Run (fromExternal go "var s uint32; for i := 0; i < int(3); i++ { j := uint32(4); s += j }; return s"))
  = some (.u32 12)

end LoopBlockBodies

/-! ## The general `if`, `switch`, the condition loop, n-way assignment and `append`

  The surface trees of the forms the grammar gained for SHA-384/512's
  hashing path, each as go/parser reads it (the same texts are fixtures of
  `tools/oracle-check.sh asts`, tools/oracle-fixtures/asts-fixtures.json).
  `Tests/Lower.lean` ("The general `if`, `switch`, …") lowers and runs
  them; `Tests/Rejection.lean` pins the near misses that stay refused. -/

section GeneralControl
open Go.Surface

-- The guard bodies keep the trees they had before the general `if`: one
-- `return` with results is `ifReturn`, one `panic("msg")` is `ifPanic`,
-- `break` is `ifThen`.
#guard (fromExternal go "if a < b { return x, y }" : List SStmt)
  = [.ifReturn (.binop "<" (.ident "a") (.ident "b")) [.ident "x", .ident "y"]]
#guard (fromExternal go "if a < b { panic(\"m\") }" : List SStmt)
  = [.ifPanic (.binop "<" (.ident "a") (.ident "b")) "m"]
#guard (fromExternal go "if a < b { break }" : List SStmt)
  = [.ifThen (.binop "<" (.ident "a") (.ident "b")) [.brk none]]
-- Any other body is `ifThen`, a bare `return` included.
#guard (fromExternal go "if a { x = 1; y = 2 }" : List SStmt)
  = [.ifThen (.ident "a") [.assign [.ident "x"] [.lit 1], .assign [.ident "y"] [.lit 2]]]
#guard (fromExternal go "if a { return }" : List SStmt) = [.ifThen (.ident "a") [.ret []]]
#guard (fromExternal go "if a { f(x) }" : List SStmt)
  = [.ifThen (.ident "a") [.exprStmt (.call (.ident "f") [.ident "x"])]]
-- `else` and `else if`, and a statement after the `if`.
#guard (fromExternal go "if a < b {\n    x = 1\n} else {\n    y = 2\n};\nz = 3" : List SStmt)
  = [.ifElse (.binop "<" (.ident "a") (.ident "b")) [.assign [.ident "x"] [.lit 1]]
      [.assign [.ident "y"] [.lit 2]],
     .assign [.ident "z"] [.lit 3]]
#guard (fromExternal go "if a { x = 1 } else if b { return d } else { y = 2; z = 3 }" : List SStmt)
  = [.ifElse (.ident "a") [.assign [.ident "x"] [.lit 1]]
      [.ifElse (.ident "b") [.ret [.ident "d"]]
        [.assign [.ident "y"] [.lit 2], .assign [.ident "z"] [.lit 3]]]]
#guard (fromExternal go "if a { x = 1 } else if b { return d }" : List SStmt)
  = [.ifElse (.ident "a") [.assign [.ident "x"] [.lit 1]] [.ifReturn (.ident "b") [.ident "d"]]]
-- A one-statement `else` block is the block, not an elided composite
-- (DSLean change 14).
#guard (fromExternal go "if a { x = 1 } else { x = 2 }" : List SStmt)
  = [.ifElse (.ident "a") [.assign [.ident "x"] [.lit 1]] [.assign [.ident "x"] [.lit 2]]]
-- After `else`, a statement that is not an `if` gives `rejectStmt`.
#guard (fromExternal go "if a { x = 1 } else return" : List SStmt) = [Go.Surface.rejectStmt]

-- `for c { body }`.
#guard (fromExternal go "for len(p) >= chunk { p = p[chunk:] }" : List SStmt)
  = [.forCond (.binop ">=" (.call (.ident "len") [.ident "p"]) (.ident "chunk"))
      [.assign [.ident "p"] [.sliceExpr (.ident "p") (some (.ident "chunk")) none]]]
-- The range and counted loops are as before.
#guard (fromExternal go "for i := range x { y = i }" : List SStmt)
  = [.forRange "i" none (.ident "x") [.assign [.ident "y"] [.ident "i"]]]

-- `switch`: the clauses in order, each its expressions and statements; a
-- clause with no statement; `default` anywhere.
#guard (fromExternal go "switch d.size {\ncase 1:\n    x = 1;\n    y = 2;\ncase 2, 3:\n    x = 3;\ndefault:\n    panic(\"unknown size\")\n};\nd.nx = 0" : List SStmt)
  = [.switch (.sel (.ident "d") "size")
      [.caseOf [.lit 1] [.assign [.ident "x"] [.lit 1], .assign [.ident "y"] [.lit 2]],
       .caseOf [.lit 2, .lit 3] [.assign [.ident "x"] [.lit 3]],
       .dflt [.panic "unknown size"]],
     .assign [.sel (.ident "d") "nx"] [.lit 0]]
#guard (fromExternal go "switch x {\ncase 1:\ncase 2:\n    y = 1\n}" : List SStmt)
  = [.switch (.ident "x") [.caseOf [.lit 1] [], .caseOf [.lit 2] [.assign [.ident "y"] [.lit 1]]]]
#guard (fromExternal go "switch x {\ndefault:\n    y = 0;\ncase 1:\n    y = 1\n}" : List SStmt)
  = [.switch (.ident "x") [.dflt [.assign [.ident "y"] [.lit 0]], .caseOf [.lit 1] [.assign [.ident "y"] [.lit 1]]]]
#guard (fromExternal go "switch x {\ncase 1:\n    y = 1;\ndefault:\n}" : List SStmt)
  = [.switch (.ident "x") [.caseOf [.lit 1] [.assign [.ident "y"] [.lit 1]], .dflt []]]
-- A statement before the first clause gives `rejectStmt`.
#guard (fromExternal go "switch x {\ny = 0;\ncase 1:\n    y = 1\n}" : List SStmt) = [Go.Surface.rejectStmt]
-- `panic("msg")` alone.
#guard (fromExternal go "panic(\"boom\")" : List SStmt) = [.panic "boom"]

-- n-way `:=` and `=`, and the keyed `&T{f: v}`.
#guard (fromExternal go "a, b, c := e1, e2, e3" : List SStmt)
  = [.define ["a", "b", "c"] [.ident "e1", .ident "e2", .ident "e3"]]
#guard (fromExternal go "a, b, c = e1, e2, e3" : List SStmt)
  = [.assign [.ident "a", .ident "b", .ident "c"] [.ident "e1", .ident "e2", .ident "e3"]]
#guard (fromExternal go "d := &Digest{size: size512}" : List SStmt)
  = [.define ["d"] [.addrOf (.composite (some (.named none "Digest")) [(some (.ident "size"), .ident "size512")])]]

-- `append`, listed and spread.
#guard (fromExternal go "x = append(s, x, y)" : List SStmt)
  = [.assign [.ident "x"] [.call (.ident "append") [.ident "s", .ident "x", .ident "y"]]]
#guard (fromExternal go "return append(in, hash[:d.size]...)" : List SStmt)
  = [.ret [.callSpread (.ident "append")
      [.ident "in", .sliceExpr (.ident "hash") none (some (.sel (.ident "d") "size"))]]]
#guard (fromExternal go "f(a, xs...)" : List SStmt)
  = [SStmt.exprStmt (.callSpread (.ident "f") [.ident "a", .ident "xs"])]

-- Named results with a bare `return`: the signature and the body.
#guard (fromExternal go_sig "func (d *Digest) Write(p []byte) (nn int, err error)" : SSig).namedResults
  = [{ names := ["nn"], ty := .basic "int" }, { names := ["err"], ty := .named none "error" }]
#guard (fromExternal go "nn = len(p);\nif nn == 0 {\n    return\n};\nreturn" : List SStmt)
  = [.assign [.ident "nn"] [.call (.ident "len") [.ident "p"]],
     .ifThen (.binop "==" (.ident "nn") (.lit 0)) [.ret []], .ret []]
-- `in` as a parameter name, as `Sum(in []byte)` declares it.
#guard (fromExternal go_sig "func (d *Digest) Sum(in []byte) []byte" : SSig).params
  = [{ names := ["in"], ty := .slice (.basic "byte") }]
-- A named result called `in`. RE-PINNED for parenthesized result lists on a
-- head with no parameters (the AES block cipher path). Before: "Syntax error
-- in input: unexpected trailing characters (in int)", because such a head had
-- no result-list rule at all, not because of `in`. Now it parses, as Go reads
-- it (`in` is not a Go keyword).
#guard (fromExternal go_sig "func f() (in int)" : SSig).namedResults
  = [{ names := ["in"], ty := .basic "int" }]

-- `lower`, which knows no names in scope, refuses each new form by name;
-- `lowerFn` and `lowerProgFn` translate them (Tests/Lower.lean).
#guard GoTest.ls (fromExternal go "if a { x = 1 } else { x = 2 }") = [Go.rejectStmt]
#guard GoTest.ls (fromExternal go "for a { x = 1 }") = [Go.rejectStmt]
#guard GoTest.ls (fromExternal go "switch x {\ncase 1:\n    y = 1\n}") = [Go.rejectStmt]
#guard GoTest.ls (fromExternal go "panic(\"boom\")") = [Go.rejectStmt]

end GeneralControl

/-! ## The three-clause loop

  The surface trees of the loop headers `expandKeyGeneric` (crypto/internal/
  fips140/aes at go1.24.7) writes, and their near relations, each as
  go/parser reads it (the same texts are fixtures of `tools/oracle-check.sh
  asts`). A header that is the counted loop keeps its tree (`forCount`,
  `forFrom`); any other header whose clauses `SStmt.forThree` holds is
  `forThree` (`Go.Surface.mkForThree`). `Tests/Lower.lean` ("Embedded
  fields, unnamed results, three-clause loops …") lowers and runs them;
  `Tests/Rejection.lean` pins the headers that stay refused. -/

section ThreeClause
open Go.Surface

-- An init that assigns a variable declared before the loop.
#guard (fromExternal go "for i = 0; i < nk; i++ { x = 1 }" : List SStmt)
  = [.forThree [.assign [.ident "i"] [.lit 0]] (.binop "<" (.ident "i") (.ident "nk"))
      [.incDec (.ident "i") true] [.assign [.ident "x"] [.lit 1]]]
-- No init, a method call in the condition.
#guard (fromExternal go "for ; i < c.roundKeysSize(); i++ { x = 1 }" : List SStmt)
  = [.forThree [] (.binop "<" (.ident "i") (.call (.sel (.ident "c") "roundKeysSize") []))
      [.incDec (.ident "i") true] [.assign [.ident "x"] [.lit 1]]]
-- A step of 4.
#guard (fromExternal go "for i := 0; i < n; i += 4 { x = 1 }" : List SStmt)
  = [.forThree [.define ["i"] [.lit 0]] (.binop "<" (.ident "i") (.ident "n"))
      [.compound "+=" (.ident "i") (.lit 4)] [.assign [.ident "x"] [.lit 1]]]
-- A call in the bound of the counted loop is still the counted loop's tree;
-- `Go.lowerProgFn` translates it as a three-clause loop (the bound is
-- evaluated before every iteration).
#guard (fromExternal go "for i := 0; i < g(); i++ { x = 1 }" : List SStmt)
  = [.forCount "i" (.call (.ident "g") []) [.assign [.ident "x"] [.lit 1]]]
-- A decrement, another condition, a typed start.
#guard (fromExternal go "for i := n; i > 0; i-- { x = 1 }" : List SStmt)
  = [.forThree [.define ["i"] [.ident "n"]] (.binop ">" (.ident "i") (.lit 0))
      [.incDec (.ident "i") false] [.assign [.ident "x"] [.lit 1]]]
#guard (fromExternal go "for i := 0; j < n; i++ { x = 1 }" : List SStmt)
  = [.forThree [.define ["i"] [.lit 0]] (.binop "<" (.ident "j") (.ident "n"))
      [.incDec (.ident "i") true] [.assign [.ident "x"] [.lit 1]]]
#guard (fromExternal go "for i := int(0); i < n; i++ { x = 1 }" : List SStmt)
  = [.forThree [.define ["i"] [.call (.ident "int") [.lit 0]]] (.binop "<" (.ident "i") (.ident "n"))
      [.incDec (.ident "i") true] [.assign [.ident "x"] [.lit 1]]]
-- The counted loops keep their trees.
#guard (fromExternal go "for i := 0; i < n; i++ { x = 1 }" : List SStmt)
  = [.forCount "i" (.ident "n") [.assign [.ident "x"] [.lit 1]]]
#guard (fromExternal go "for i := 1; i < n; i++ { x = 1 }" : List SStmt)
  = [.forFrom "i" 1 (.ident "n") [.assign [.ident "x"] [.lit 1]]]
-- A post statement or an init outside what `forThree` holds is still
-- `rejectStmt`.
#guard (fromExternal go "for i := 0; i < n; i = i + 1 { x = 1 }" : List SStmt) = [Go.Surface.rejectStmt]
#guard (fromExternal go "for i := 0; i < n; i -= 1 { x = 1 }" : List SStmt) = [Go.Surface.rejectStmt]
#guard (fromExternal go "for i, j := 0, 0; i < n; i++ { x = 1 }" : List SStmt) = [Go.Surface.rejectStmt]
#guard (fromExternal go "for x[0] = 0; i < n; i++ { x = 1 }" : List SStmt) = [Go.Surface.rejectStmt]
-- `Go.lower`, which knows no names in scope, refuses it by name.
#guard GoTest.ls (fromExternal go "for i := 0; i < n; i += 4 { x = 1 }") = [Go.rejectStmt]

end ThreeClause

/-! ## `errors.New`, `make` and a `[]uint16` table in statements

  The statement shapes of AES-GCM's core that use the two expression forms
  of `Tests/GrammarExpr.lean` ("`errors.New("…")` and `make([]T, k)`"), and
  the package declarations `var errOpen = errors.New("…")` and `var
  ghashReductionTable = []uint16{…}` written with `:=`. -/

section ErrorsMakeStmt
open Go.Surface

#guard (fromExternal go "lenBlock := make([]byte, 16)" : List SStmt)
  = [.define ["lenBlock"] [.call (.ident "make") [.typeExpr (.slice (.basic "byte")), .lit 16]]]
#guard (fromExternal go "if n != 1 {\n    return errOpen\n}" : List SStmt)
  = [.ifReturn (.binop "!=" (.ident "n") (.lit 1)) [.ident "errOpen"]]
#guard (fromExternal go "if a < 12 || a > 16 {\n    return nil, errors.New(\"bad\")\n}" : List SStmt)
  = [.ifReturn (.binop "||" (.binop "<" (.ident "a") (.lit 12)) (.binop ">" (.ident "a") (.lit 16)))
      [.ident "nil", .call (.sel (.ident "errors") "New") [.str "bad"]]]
#guard (fromExternal go "errOpen := errors.New(\"cipher: message authentication failed\")" : List SStmt)
  = [.define ["errOpen"] [.call (.sel (.ident "errors") "New") [.str "cipher: message authentication failed"]]]
#guard (fromExternal go "tab := []uint16{\n    0x0000, 0x1c20,\n    0xe100,\n}" : List SStmt)
  = [.define ["tab"] [.composite (some (.slice (.basic "uint16")))
      [(none, .lit 0), (none, .lit 0x1c20), (none, .lit 0xe100)]]]

end ErrorsMakeStmt
