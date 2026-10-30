import GoFips140Lean.Go.Grammar

/-! # Integer literal spellings

Go's `int_lit` (go1.24 spec, "Integer literals") has four forms: decimal,
binary (`0b`/`0B`), octal (`0o`/`0O`, or the legacy form, a bare leading
`0`) and hexadecimal (`0x`/`0X`). An `_` may stand between two digits, or
between the base prefix and the first digit, and nowhere else.

`elabExternal`'s numeral branch decodes them by those rules (`-- GOFIPS`,
see `NOTES.md`) for a DSL that declares `(numberSyntax := "go")`, as
`Go/Grammar.lean` does. Two cases are where Lean's own decoder and Go
disagree, and they are why the decoder is one of its own:

* **Legacy octal.** Lean reads `017` as decimal 17; Go reads it as octal 15.
  A legacy-octal literal containing `8` or `9` (`08`) is not a Go literal at
  all, and is refused. `0` alone is decimal zero.
* **Misplaced `_`.** Lean accepts `1__0` as 10; Go refuses it.

A DSL that does not declare the clause keeps upstream's decoding exactly;
`plainNums` below pins that. -/

-- A DSL with no `numberSyntax` clause. Its one rule exists only because an
-- `external` declaration needs at least one; the checks use its numerals.
-- Declared at the top level, as every `external` must be.
external plainNums (numberCast := Go.Surface.SExpr.lit) where
  "plainNumsRule" <==> Go.Surface.SExpr.lit 0

namespace GoTest.Numerals

open Go.Surface

#guard (fromExternal go "0x_FF" : SExpr) == .lit 255
#guard (fromExternal go "0o17" : SExpr) == .lit 15
#guard (fromExternal go "017" : SExpr) == .lit 15
#guard (fromExternal go "0b1010" : SExpr) == .lit 10
#guard (fromExternal go "1_000" : SExpr) == .lit 1000
#guard (fromExternal go "0" : SExpr) == .lit 0

-- Further spellings Go admits: upper-case prefixes, and `_` after the
-- legacy-octal `0`.
#guard (fromExternal go "0X1F" : SExpr) == .lit 31
#guard (fromExternal go "0O17" : SExpr) == .lit 15
#guard (fromExternal go "0B11" : SExpr) == .lit 3
#guard (fromExternal go "0_17" : SExpr) == .lit 15
#guard (fromExternal go "00" : SExpr) == .lit 0

-- A literal in an operand position decodes the same way.
#guard (fromExternal go "x = 017 + 0x_FF" : List SStmt)
  == [.assign [.ident "x"] [.binop "+" (.lit 15) (.lit 255)]]

/-! ## Refused: not Go integer literals -/

/--
error: Type mismatch when filling in blank 'e': Go integer literal '08': a literal with a leading 0 is octal, and 8 is not an octal digit
-/
#guard_msgs(error) in
#check (fromExternal go "x = 08" : List SStmt)

/--
error: Go integer literal '09': a literal with a leading 0 is octal, and 9 is not an octal digit
-/
#guard_msgs(error) in
#check (fromExternal go "09" : SExpr)

/--
error: Go integer literal '1__0': '_' may stand only between two digits or after a base prefix
-/
#guard_msgs(error) in
#check (fromExternal go "1__0" : SExpr)

/-! ## Without `(numberSyntax := "go")`: upstream's decoding, unchanged

`String.toNat?`: decimal digits and `_` only, so `017` is 17, `08` is 8,
and a prefixed literal is not decoded at all. -/

#guard (fromExternal plainNums "017" : SExpr) == .lit 17
#guard (fromExternal plainNums "08" : SExpr) == .lit 8
#guard (fromExternal plainNums "1_000" : SExpr) == .lit 1000

/--
error: Internal assertion failed: malformed num syntax
-/
#guard_msgs(error) in
#check (fromExternal plainNums "0x1F" : SExpr)

end GoTest.Numerals
