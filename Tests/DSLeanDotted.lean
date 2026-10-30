import GoFips140Lean.Go.Grammar

/-! # A dotted identifier is never handed to `identCast` (DSLean change 7)

Lean's tokenizer reads `c.f` as ONE identifier. For a DSL that declares
`identCast`, `elabExternal` therefore re-parses the parts, separated by
" . ", in the DSL's own category, and elaborates that parse instead of
handing `"c.f"` to `identCast` (`-- GOFIPS`, see `NOTES.md`). The Go
grammar's selector rule reads the parts as a selector, which
`Tests/GrammarExpr.lean` pins. This file pins the other two outcomes: a DSL
with no rule for the parts refuses the identifier, and a single-part name
that still holds a `.` is refused. -/

-- A DSL with `identCast` and no rule for `.`. Its one rule exists only
-- because an `external` declaration needs at least one. Declared at the top
-- level, as every `external` must be.
external noDots (identCast := Go.Surface.SExpr.ident) where
  "noDotsRule" <==> Go.Surface.SExpr.lit 0

namespace GoTest.Dotted

open Go.Surface

-- An undotted identifier reaches `identCast` as before.
#guard (fromExternal noDots "x" : SExpr) == .ident "x"

/-- error: identifier 'c.f' contains '.', and its parts 'c . f' do not parse in this language -/
#guard_msgs(error) in
#check (fromExternal noDots "c.f" : SExpr)

/-- error: identifier '«a.b»' contains '.' and is not one name -/
#guard_msgs(error) in
#check (fromExternal noDots "«a.b»" : SExpr)

-- In the Go grammar the same text is a selector, of any depth.
#guard (fromExternal go "c.f" : SExpr) == .sel (.ident "c") "f"
#guard (fromExternal go "a.b.c.d" : SExpr) == .sel (.sel (.sel (.ident "a") "b") "c") "d"

/-! ## The Go lexical pre-scan is opt-in (DSLean change 8)

`noDots` does not declare `(lexicalSyntax := "go")`, so its input reaches
Lean's tokenizer unchanged, exactly as upstream: after the first token, `--`
still opens a Lean comment. (In the `go` DSL the same text is refused; see
`Tests/Rejection.lean`.) -/

#guard (fromExternal noDots "x --y" : SExpr) == .ident "x"

end GoTest.Dotted
