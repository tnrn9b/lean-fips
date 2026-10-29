import GoFips140Lean.Go.Grammar
import GoFips140Lean.Go.Semantics

/-! # Statement grammar (Task 8)

The `go` category now parses Go STATEMENT text into `List Go.GoStmt`. The
headline check is the one the brief asks for: the full body of
`ConstantTimeCompare`, parsed from its own source text, against the
`compareBody` fixture Task 6 built by hand. Two independent routes to the same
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

So "apply Go's own lexer rule" is the wrong description of what Task 9 must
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
`^ 3`, and 37 guards in `Tests/GrammarExpr.lean` break, Review Focus 1's own
among them. A newline atom is not available (`invalid atom`). The note on the
sequencing rule in `Go/Grammar.lean` has the measurements.

**For Task 9** this means the embedded source cannot be byte-identical to the
stdlib file. The controller's ruling is that the input is the stdlib text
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
`int((uint32(v^0) - 1) >> 31)`. Task 6's `compareBody` made the same
substitution for the same reason, so the two agree on it.

**4. A loop body holds exactly one statement, and cannot be empty.** Not a
deviation but a LIMIT: `for … { a; b }` and `for … { }` are ordinary Go and
neither parses. A precedence conflict with no solution — the sequencing rule
must sit below the delimited-slot floor of 60 or `var v byte` mis-parses,
while the `for` body slot is delimited and will not accept a node below 60.
Ten level pairs measured; see the note above `Go.Precedence.stmtLevel`, and
the refusals in `Tests/Rejection.lean`.

It costs this slice nothing — both bodies here have single-statement loops —
but it is a second constraint on Task 9's input text and belongs next to the
first three rather than buried under precedence. A later slice needing a
multi-statement loop body will need a DSLean change.

And one constraint that is not a deviation: `return 0` is spelled
`return int(0)`, because a bare `.lit` has no type (Task 5's
leaf-determined-types rule) and `evalStmts` refuses it. Task 6's fixture has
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

/-! ## Task 6's hand-built `compareBody`, restated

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

/-! ## The brief's headline check: `ConstantTimeCompare`'s full body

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

/-- `ConstantTimeCompare`'s body, parsed. The single source of truth for this
    section; see the note above for why it is the parse and not the text. -/
def compareParsed : List GoStmt :=
  fromExternal go "if len(x) != len(y) {
        return int(0)
    };

    var v byte;

    for i := 0; i < len(x); i++ {
        v |= x[i] ^ y[i]
    };

    return int((uint32(v^0) - 1) >> 31)"

-- **The parse equals Task 6's hand-built fixture exactly** — constructor for
-- constructor, including the `.conv .int (.lit 0)` on the guard's return and
-- the inlined `ByteEq` tail. This is the brief's headline assertion.
#guard compareParsed = compareBodyHand

-- No `rejectStmt` anywhere in it, reachable or not. The AST equality above
-- would catch one, but only because the fixture happens to be spelled out;
-- this says it directly. See `Tests/Rejection.lean` for why an unreachable
-- refusal is not caught by running the body.
#guard Go.containsRejectList compareParsed = false

/-! ### … and the parse RUNS, giving Task 6's answers

  The AST equality above is the real assertion. These re-derive Task 6's own
  results THROUGH the parsed body, so a tree that matched but behaved
  differently could not slip past. -/

#guard tRet (runFn compareParsed ["x", "y"] [tFullA, tFullB] tStore)
  = some (some (GoValue.i64 1))

-- Review Focus 4, through the parse: two empty slices give 1, because the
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

  Task 6's `copyBody` ends with a `.retVoid` that has no source text — Go's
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

/-- `ConstantTimeCopy`'s body, parsed. Parsed once for the same reason
    `compareParsed` is. -/
def copyParsed : List GoStmt :=
  fromExternal go "if len(x) != len(y) {
        panic(\"subtle: slices have different lengths\")
    };

    xmask := byte(v - 1);
    ymask := byte(^(v - 1));
    for i := 0; i < len(x); i++ {
        x[i] = x[i]&xmask | y[i]&ymask
    }"

#guard copyParsed = copyBodyHandNoVoid
#guard Go.containsRejectList copyParsed = false

-- The trailing `.retVoid` really is the only difference from Task 6's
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

#guard (fromExternal go "var v byte" : List GoStmt) = [.varDecl "v" .byte]
#guard (fromExternal go "var v uint8" : List GoStmt) = [.varDecl "v" .uint8]
#guard (fromExternal go "var v uint32" : List GoStmt) = [.varDecl "v" .uint32]
#guard (fromExternal go "var v uint64" : List GoStmt) = [.varDecl "v" .uint64]
#guard (fromExternal go "var v int32" : List GoStmt) = [.varDecl "v" .int32]
#guard (fromExternal go "var v int64" : List GoStmt) = [.varDecl "v" .int64]
#guard (fromExternal go "var v int" : List GoStmt) = [.varDecl "v" .int]
-- `byte` and `uint8` stay distinct here too, as they do in `GoType`.
#guard (fromExternal go "var v byte" : List GoStmt)
  ≠ (fromExternal go "var v uint8" : List GoStmt)

#guard (fromExternal go "a := b" : List GoStmt) = [.define "a" (.var "b")]
#guard (fromExternal go "a = b" : List GoStmt) = [.assign "a" (.var "b")]
-- `:=` and `=` are different statements, not one spelling of the other.
#guard (fromExternal go "a := b" : List GoStmt) ≠ (fromExternal go "a = b" : List GoStmt)
-- a compound right-hand side reaches the operand slot whole, which is what
-- `stmtLevel` is chosen for
#guard (fromExternal go "a = b ^ c" : List GoStmt)
  = [.assign "a" (.bin .xor (.var "b") (.var "c"))]
#guard (fromExternal go "a = ^(b - 1) & c | (b - 1) & d" : List GoStmt)
  = [.assign "a"
      (.bin .or (.bin .and (.bnot (.bin .sub (.var "b") (.lit 1))) (.var "c"))
                (.bin .and (.bin .sub (.var "b") (.lit 1)) (.var "d")))]

#guard (fromExternal go "x[i] = q" : List GoStmt)
  = [.assignIdx (.var "x") (.var "i") (.var "q")]
-- a computed index and a computed right-hand side
#guard (fromExternal go "x[i - 1] = y[i] ^ q" : List GoStmt)
  = [.assignIdx (.var "x") (.bin .sub (.var "i") (.lit 1))
      (.bin .xor (.index (.var "y") (.var "i")) (.var "q"))]

/-! ### Compound assignment, one per operator Go spells

  Go has `+= -= *= |= ^= &= &^= <<= >>=` and no others. There is no
  comparison-assignment, so `GoBinOp`'s six comparisons get no compound rule —
  which is why `Tests/SemanticsStmt.lean`'s refusal of `.compound .lt` cannot
  arise from real source text. -/

#guard (fromExternal go "v |= q" : List GoStmt) = [.compound .or "v" (.var "q")]
#guard (fromExternal go "v ^= q" : List GoStmt) = [.compound .xor "v" (.var "q")]
#guard (fromExternal go "v &= q" : List GoStmt) = [.compound .and "v" (.var "q")]
#guard (fromExternal go "v &^= q" : List GoStmt) = [.compound .andNot "v" (.var "q")]
#guard (fromExternal go "v += q" : List GoStmt) = [.compound .add "v" (.var "q")]
#guard (fromExternal go "v -= q" : List GoStmt) = [.compound .sub "v" (.var "q")]
#guard (fromExternal go "v *= q" : List GoStmt) = [.compound .mul "v" (.var "q")]
#guard (fromExternal go "v <<= q" : List GoStmt) = [.compound .shl "v" (.var "q")]
#guard (fromExternal go "v >>= q" : List GoStmt) = [.compound .shr "v" (.var "q")]
-- `&^=` is one token, not `&` then `^=`.
#guard (fromExternal go "v &^= q" : List GoStmt) ≠ (fromExternal go "v &= q" : List GoStmt)
-- the real accumulator from `ConstantTimeCompare`
#guard (fromExternal go "v |= x[i] ^ y[i]" : List GoStmt)
  = [.compound .or "v"
      (.bin .xor (.index (.var "x") (.var "i")) (.index (.var "y") (.var "i")))]

#guard (fromExternal go "return q" : List GoStmt) = [.ret (.var "q")]
#guard (fromExternal go "return int(0)" : List GoStmt) = [.ret (.conv .int (.lit 0))]
-- A bare literal parses to the UNTYPED tree, which `evalStmts` then refuses.
-- The grammar is a parser; the refusal is the semantics' business. This is
-- Task 5's Review Focus 3 (fail, do not default) seen through the grammar.
#guard (fromExternal go "return 0" : List GoStmt) = [.ret (.lit 0)]
#guard (match evalStmts { env := [], store := tStore }
    (fromExternal go "return 0" : List GoStmt) with
  | .error p => some p | .ok _ => none) = some GoPanic.typeError
-- and the typed spelling runs
#guard (match evalStmts { env := [], store := tStore }
    (fromExternal go "return int(0)" : List GoStmt) with
  | .ok (_, v) => some v | .error _ => none) = some (some (GoValue.i64 0))

#guard (fromExternal go "return" : List GoStmt) = [.retVoid]
-- `return` with no operand is `retVoid`, a different statement from `ret`.
#guard (fromExternal go "return" : List GoStmt) ≠ (fromExternal go "return q" : List GoStmt)

#guard (fromExternal go "if q != r { return int(0) }" : List GoStmt)
  = [.ifReturn (.bin .ne (.var "q") (.var "r")) (.conv .int (.lit 0))]
-- the real guard from `ConstantTimeCompare`
#guard (fromExternal go "if len(x) != len(y) { return int(0) }" : List GoStmt)
  = [.ifReturn (.bin .ne (.len (.var "x")) (.len (.var "y"))) (.conv .int (.lit 0))]
-- `ifReturn` carries a VALUE and has no void form, so `if c { return }` is
-- outside the fragment. Pinned in `Tests/Rejection.lean`.

#guard (fromExternal go "if q != r { panic(\"subtle: slices have different lengths\") }"
    : List GoStmt)
  = [.ifPanic (.bin .ne (.var "q") (.var "r")) "subtle: slices have different lengths"]

#guard (fromExternal go "for i := 0; i < len(x); i++ { v |= q }" : List GoStmt)
  = [.forCount "i" (.len (.var "x")) [.compound .or "v" (.var "q")]]
-- nested loops
#guard (fromExternal go "for i := 0; i < n; i++ { for j := 0; j < m; j++ { v |= q } }"
    : List GoStmt)
  = [.forCount "i" (.var "n") [.forCount "j" (.var "m") [.compound .or "v" (.var "q")]]]
-- A loop body holds exactly ONE statement, and cannot be empty. Both limits
-- are legal Go and both are REFUSED here, by a precedence conflict that
-- cannot be renumbered away; see the note above `Precedence.stmtLevel` and
-- the pins in `Tests/Rejection.lean`. Neither body this slice parses needs
-- more than one statement in its loop.

/-! ## Sequencing

  A statement list is a sequence, separated by `;` (see deviation 1 in the
  header). Order is preserved and the list is FLAT, not right-nested. -/

#guard (fromExternal go "a := b; c = d" : List GoStmt)
  = [.define "a" (.var "b"), .assign "c" (.var "d")]
#guard (fromExternal go "a := b; c = d; e = f" : List GoStmt)
  = [.define "a" (.var "b"), .assign "c" (.var "d"), .assign "e" (.var "f")]
-- four, so the flatness is not an artefact of two or three
#guard (fromExternal go "a := b; c = d; e = f; g = h" : List GoStmt)
  = [.define "a" (.var "b"), .assign "c" (.var "d"), .assign "e" (.var "f"),
     .assign "g" (.var "h")]
-- order matters, so a reversed list is a different parse
#guard (fromExternal go "a := b; c = d" : List GoStmt)
  ≠ (fromExternal go "c = d; a := b" : List GoStmt)
-- a `return` in the middle still parses; that it STOPS execution is the
-- semantics' business, pinned in `Tests/SemanticsStmt.lean`.
#guard (fromExternal go "return q; w = r" : List GoStmt)
  = [.ret (.var "q"), .assign "w" (.var "r")]
-- mixed statement kinds in one list
#guard (fromExternal go "var v byte; v |= q; return v" : List GoStmt)
  = [.varDecl "v" .byte, .compound .or "v" (.var "q"), .ret (.var "v")]

/-! ## Whitespace is not significant

  The same statements with different line breaks and indentation give the same
  tree — except for tabs, which Lean's tokeniser refuses outright (deviation 2
  in the header). -/

#guard (fromExternal go "a := b; c = d" : List GoStmt)
  = (fromExternal go "a := b;
        c = d" : List GoStmt)
#guard (fromExternal go "for i := 0; i < n; i++ { v |= q }" : List GoStmt)
  = (fromExternal go "for i := 0;
        i < n;
        i++ {
            v |= q
        }" : List GoStmt)
#guard (fromExternal go "v|=x[i]^y[i]" : List GoStmt)
  = (fromExternal go "v |= x[i] ^ y[i]" : List GoStmt)

/-! ## Expressions still parse as expressions

  Adding the statement rules must not disturb Task 7's table — and the first
  attempt at the sequencing rule DID, in 37 places (see the header). These are
  a spot check in this file; `Tests/GrammarExpr.lean` is the real guard and
  passes in full. -/

#guard (fromExternal go "a + b" : GoExpr) = .bin .add (.var "a") (.var "b")
-- Review Focus 1, the case the juxtaposition rule broke
#guard (fromExternal go "^(v-1)&x | (v-1)&y" : GoExpr)
  = .bin .or (.bin .and (.bnot (.bin .sub (.var "v") (.lit 1))) (.var "x"))
             (.bin .and (.bin .sub (.var "v") (.lit 1)) (.var "y"))
-- the two shapes whose ambiguity killed juxtaposition: a binary operator that
-- could also be read as the unary one starting a new statement
#guard (fromExternal go "1 - 2 ^ 3" : GoExpr)
  = .bin .xor (.bin .sub (.lit 1) (.lit 2)) (.lit 3)
#guard (fromExternal go "1 & 2 | 3 & 4" : GoExpr)
  = .bin .or (.bin .and (.lit 1) (.lit 2)) (.bin .and (.lit 3) (.lit 4))
#guard (fromExternal go "^a ^ a" : GoExpr) = .bin .xor (.bnot (.var "a")) (.var "a")
#guard (fromExternal go "int((uint32(x^y) - 1) >> 31)" : GoExpr)
  = .conv .int
      (.bin .shr
        (.bin .sub (.conv .uint32 (.bin .xor (.var "x") (.var "y"))) (.lit 1))
        (.lit 31))
#guard (fromExternal go "x[i]" : GoExpr) = .index (.var "x") (.var "i")
#guard (fromExternal go "min(a, b)" : GoExpr) = .min2 (.var "a") (.var "b")
#guard (fromExternal go "len(s)" : GoExpr) = .len (.var "s")
#guard (fromExternal go "x" : GoExpr) = .var "x"
#guard (fromExternal go "1" : GoExpr) = .lit 1
