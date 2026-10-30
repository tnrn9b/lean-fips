import GoFips140Lean.Go.Grammar

/-! # Forbidden-token scopes (DSLean change 9)

A rule declared with `(header := true)` parses every category slot before
its first `"{"` atom with `{` forbidden, which is Lean's own mechanism for
`for x in arr do`: a trailing rule that would start with the forbidden token
is not tried, so the `{` is left for the header rule. A slot that sits
inside a bracket pair, `(`…`)`, `[`…`]` or `{`…`}`, including a slot between
two `,` within one, is parsed with nothing forbidden, as Go's parser lifts
the restriction inside parentheses, brackets and braces. NO other slot lifts
it, whatever atoms surround it. `Go/Grammar.lean` relies on all of this for
Go's header rule; this file pins the mechanism on a scratch DSL, so that the
distinction between a bracket pair and any other pair of atoms is tested
directly. See `NOTES.md`, "Forbidden-token scopes".

Declared at the top level, as every `external` must be. -/

external hdrScratch (identCast := Go.Surface.SExpr.ident) where
  -- A header rule: `c` is parsed with `{` forbidden.
  "when" c "{" "}" <==> [Go.Surface.SStmt.exprStmt c] ; (header := true)
  -- A trailing rule that starts with `{`, like a composite literal.
  x "{" "}" <==> Go.Surface.SExpr.call x [] ; (precedence := 14)
  -- A bracket pair, and a `,`-separated pair of slots within one.
  "(" e ")" <==> (e : Go.Surface.SExpr)
  "pair" "(" a "," b ")" <==> Go.Surface.SExpr.binop "pair" a b
  -- A slot between two atoms that are NOT a bracket pair.
  "lt" e "gt" <==> Go.Surface.SExpr.unop "lt" e

namespace GoTest.Forbidden

open Go.Surface

-- Outside a header nothing is forbidden: `x { }` is the trailing rule.
#guard (fromExternal hdrScratch "x { }" : SExpr) = .call (.ident "x") []
#guard (fromExternal hdrScratch "lt x { } gt" : SExpr) = .unop "lt" (.call (.ident "x") [])

-- In the header the `{` after `x` is the header rule's own.
#guard (fromExternal hdrScratch "when x { }" : List SStmt) = [.exprStmt (.ident "x")]

-- A bracket pair lifts the restriction, and so does each slot of a
-- `,`-separated run inside one.
#guard (fromExternal hdrScratch "when ( x { } ) { }" : List SStmt)
  = [.exprStmt (.call (.ident "x") [])]
#guard (fromExternal hdrScratch "when pair ( x { } , y { } ) { }" : List SStmt)
  = [.exprStmt (.binop "pair" (.call (.ident "x") []) (.call (.ident "y") []))]

-- A slot between two atoms that are not a bracket pair does NOT lift it:
-- `lt x gt` parses in the header, and `lt x { } gt` does not, because the
-- `{` after `x` is still forbidden there. (Before the reset was restricted
-- to bracket pairs, any slot with an atom on each side lifted it, and this
-- parsed as `unop "lt" (call x [])`.)
#guard (fromExternal hdrScratch "when lt x gt { }" : List SStmt) = [.exprStmt (.unop "lt" (.ident "x"))]

/-- error: Syntax error in input: some (expected forbidden token) -/
#guard_msgs(error) in
#check (fromExternal hdrScratch "when lt x { } gt { }" : List SStmt)

-- Inside brackets within that slot, it is lifted again.
#guard (fromExternal hdrScratch "when lt ( x { } ) gt { }" : List SStmt)
  = [.exprStmt (.unop "lt" (.call (.ident "x") []))]

end GoTest.Forbidden
