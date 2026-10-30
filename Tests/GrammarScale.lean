import GoFips140Lean.Go.Grammar

/-! # Statement count beyond DSLean's depth cap

A statement list parses as a chain of sequencing nodes, one per `;`. Before
the bounded-depth change in `elabExternal` (`-- GOFIPS`, see `NOTES.md`),
each link of that chain cost one level of elaboration depth, so any body of
more than about 1,000 statements was refused with "exceeded maximum
recursion depth" although nothing in it loops. The fiat-generated bodies in
`crypto/internal/fips140/nistec/fiat` run to about 1,500 statements.

The check below elaborates a 1,600-statement body with the depth cap left
at 1000. The text is generated at elaboration time by `goRepeatedBody%`, a
small macro that writes `x = x ^ 1` `n` times joined by `; ` and hands the
resulting string literal to `fromExternal go`, exactly as a hand-written
`fromExternal go "…"` would be. Nothing outside this file is read. -/

namespace GoTest.Scale

open Lean in
/-- `goRepeatedBody% n` is `fromExternal go "x = x ^ 1; x = x ^ 1; …"` with
    `n` statements. -/
macro "goRepeatedBody% " n:num : term => do
  let text := "; ".intercalate (List.replicate n.getNat "x = x ^ 1")
  `(fromExternal $(mkIdent `go) $(Syntax.mkStrLit text))

/-- The 1,600-statement body. -/
def body1600 : List Go.Surface.SStmt := goRepeatedBody% 1600

/-- One statement, parsed on its own. -/
def one : List Go.Surface.SStmt := fromExternal go "x = x ^ 1"

#guard body1600.length = 1600
-- Every statement is the same tree the single statement parses to, in order.
#guard body1600 == (List.replicate 1600 one).flatten

end GoTest.Scale
