import GoFips140Lean.Go.Grammar

/-! # The block-body slot (DSLean change 10)

A rule declared with `(blockBody := true)` parses a category slot that sits
between the atoms `"{"` and `"}"` as `atomic(x:0 lookahead("}")) <|> x:60`
instead of the plain delimited `x:60`: the first alternative admits a node
below the delimited floor (here, a `;` sequence at 59) and is kept only when
the closing `}` follows; otherwise the slot is parsed exactly as before. A
rule without the option is unchanged. This file pins the mechanism on a
scratch DSL with two otherwise identical brace rules, one with the option
and one without. See `NOTES.md`, "The block-body slot".

Declared at the top level, as every `external` must be. -/

external blkScratch (identCast := Go.Surface.SExpr.ident) where
  x "=" e <==> [Go.Surface.SStmt.assign [x] [e]] ; (precedence := 0)
  a ";" b <==> (a ++ b : List Go.Surface.SStmt) ; (precedence := -1)
  "loop" "{" b "}" <==> [Go.Surface.SStmt.forCount "i" (Go.Surface.SExpr.ident "n") b]
    ; (blockBody := true)
  "blk" "{" b "}" <==> [Go.Surface.SStmt.forCount "j" (Go.Surface.SExpr.ident "n") b]

namespace GoTest.BlockBody

open Go.Surface

-- One statement: the same tree with and without the option.
#guard (fromExternal blkScratch "loop { a = b }" : List SStmt)
  = [.forCount "i" (.ident "n") [.assign [.ident "a"] [.ident "b"]]]
#guard (fromExternal blkScratch "blk { a = b }" : List SStmt)
  = [.forCount "j" (.ident "n") [.assign [.ident "a"] [.ident "b"]]]

-- A sequence: accepted by the opted-in rule only.
#guard (fromExternal blkScratch "loop { a = b; c = d }" : List SStmt)
  = [.forCount "i" (.ident "n") [.assign [.ident "a"] [.ident "b"], .assign [.ident "c"] [.ident "d"]]]

/-- error: Syntax error in input: some (expected '}') -/
#guard_msgs(error) in
#check (fromExternal blkScratch "blk { a = b; c = d }" : List SStmt)

-- A `;` before the `}`, and an empty body: both rules fail, with the same
-- message, because the opted-in rule falls back to the plain slot.
/-- error: Syntax error in input: some (expected '}') -/
#guard_msgs(error) in
#check (fromExternal blkScratch "loop { a = b; }" : List SStmt)

/-- error: Syntax error in input: some (expected '}') -/
#guard_msgs(error) in
#check (fromExternal blkScratch "blk { a = b; }" : List SStmt)

/-- error: Syntax error in input: some (expected blkScratch) -/
#guard_msgs(error) in
#check (fromExternal blkScratch "loop { }" : List SStmt)

/-- error: Syntax error in input: some (expected blkScratch) -/
#guard_msgs(error) in
#check (fromExternal blkScratch "blk { }" : List SStmt)

-- A sequence after the loop belongs to the outer list.
#guard (fromExternal blkScratch "loop { a = b; c = d }; e = f" : List SStmt)
  = [.forCount "i" (.ident "n") [.assign [.ident "a"] [.ident "b"], .assign [.ident "c"] [.ident "d"]],
     .assign [.ident "e"] [.ident "f"]]

end GoTest.BlockBody
