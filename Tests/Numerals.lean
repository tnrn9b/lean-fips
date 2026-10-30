import GoFips140Lean.Go.Grammar

/-! # Integer literal spellings

Go's `int_lit` (go1.24 spec, "Integer literals") has four forms: decimal,
binary (`0b`/`0B`), octal (`0o`/`0O`, or the legacy form, a bare leading
`0`) and hexadecimal (`0x`/`0X`). An `_` may stand between two digits, or
between the base prefix and the first digit, and nowhere else.

`elabExternal`'s numeral branch decodes them by those rules (`-- GOFIPS`,
see `NOTES.md`). Two cases are where Lean's own decoder and Go disagree,
and they are why the branch has a pass of its own before it:

* **Legacy octal.** Lean reads `017` as decimal 17; Go reads it as octal 15.
  A legacy-octal literal containing `8` or `9` (`08`) is not a Go literal at
  all, and is refused. `0` alone is decimal zero.
* **Misplaced `_`.** Lean accepts `1__0` as 10; Go refuses it. -/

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

end GoTest.Numerals
