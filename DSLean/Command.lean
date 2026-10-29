/- Defines core commands for creating external DSLs and interfacing with DSLean -/
import DSLean.ExternalToLean.Main
import DSLean.LeanToExternal.Main

open Lean Meta Elab Meta Term Expr Command
open Qq




-- GOFIPS: one configuration clause of an `external` declaration, e.g.
-- `(numberCast := f)` or `(identCast := g)`. Upstream spelled `numberCast`
-- inline as an optional group; it is factored out here because two adjacent
-- optional groups that both open with `(` cannot be parsed — the parser
-- commits on `(` and then demands `numberCast`, so `(identCast := g)` alone
-- fails with "unexpected token ')'". Putting the choice INSIDE the parens
-- moves it to a position where no input has been consumed yet, so it
-- backtracks. `*` rather than `?` lets the two clauses appear in either
-- order, or not at all; zero clauses is the upstream `external c where` form.
declare_syntax_cat externalCastClause
syntax (name := externalCastClauseNumber) "(" "numberCast" ":=" term ")" : externalCastClause
syntax (name := externalCastClauseIdent) "(" "identCast" ":=" term ")" : externalCastClause

/-- GOFIPS: read the `numberCast` / `identCast` clauses off an `external`
    declaration, elaborating each one's function. Returns them in that order.
    A clause given twice is an error rather than a silent last-wins.

    Note the locals are not called `numberCast`/`identCast`: both are reserved
    tokens once the syntax above declares them, so neither can be a Lean
    identifier in this file. -/
def elabExternalCastClauses (clauses : Array Syntax) :
    CommandElabM (Option Expr × Option Expr) := do
  let mut numFn : Option Expr := none
  let mut idFn : Option Expr := none
  for c in clauses do
    let fnStx : TSyntax `term := ⟨c.getArg 3⟩
    let fn ← liftTermElabM <| elabTerm fnStx none
    match c.getKind with
    | ``externalCastClauseNumber =>
      if numFn.isSome then throwErrorAt c "duplicate `numberCast` clause"
      numFn := some fn
    | ``externalCastClauseIdent =>
      if idFn.isSome then throwErrorAt c "duplicate `identCast` clause"
      idFn := some fn
    | k => throwErrorAt c m!"Unsupported external cast clause kind: {k}"
  return (numFn, idFn)


declare_syntax_cat bijectiveDSLline
syntax (stx+) "<==>" term (";" Parser.Tactic.optConfig)? : bijectiveDSLline

def lineParser : Parser.Parser :=
  Lean.Parser.many1Indent (Lean.Parser.categoryParser `bijectiveDSLline 1)

/-- Declare an external DSL. Lines that follow describe one-to-one correspondences (using `<==>`) between Lean types and external syntax.  -/
-- GOFIPS: the `(identCast := f)` clause is new, mirroring the existing
-- `(numberCast := f)`. It makes a parsed identifier elaborate to `f "name"`
-- rather than being resolved as a Lean identifier in the ambient local context,
-- which is what a DSL whose variable names are data needs. Both clauses are
-- optional and independent; omitting `identCast` leaves upstream behaviour.
syntax (name := bijectiveDSL) "external" ident externalCastClause* "where" ppLine lineParser : command

@[command_elab bijectiveDSL]
def bijectiveDSLImpl : CommandElab := fun stx => do
  let (name, castFn, identCastFn, lines) ←
    match stx with
    | `(external $name:ident $clauses:externalCastClause* where $lines:bijectiveDSLline*) => do
      let (castFn, identCastFn) ← elabExternalCastClauses (clauses.map (·.raw))
      pure (name, castFn, identCastFn, lines)
    | _ => throwUnsupportedSyntax
  if lines.size == 0 then throwUnsupportedSyntax

  initializeExternalCategory name true true castFn identCastFn

  let name := name.getId
  for line in lines do
    match line.raw.getArgs.toList with
    | [syntaxPat, _, targetExpr, opts?] =>
      let syntaxPats := syntaxPat.getArgs.map .mk
      let target : TSyntax `term := ⟨targetExpr⟩
      let parsedOptions : ExternalEquivalenceOptions ←
        match opts?.getArgs.toList with
        | [_, options] => elabExternalEquivalenceOptions options
        | _ => pure {}
      declareExternal name syntaxPats target true true parsedOptions
    | _ => throwError m!"Unsupported syntax: {line}"



declare_syntax_cat surjectiveDSLline
syntax (stx+) "==>" term (";" Parser.Tactic.optConfig)? : surjectiveDSLline

def lineParserSurj : Parser.Parser :=
  Lean.Parser.many1Indent (Lean.Parser.categoryParser `surjectiveDSLline 1)

/-- Declare an external DSL. Lines that follow describe translations from an external language into Lean (using `==>`).  -/
-- GOFIPS: `(identCast := f)` added here too, same meaning as on the bijective
-- form, so a one-way DSL can also treat identifiers as data.
syntax (name := surjectiveDSL) "external" ident externalCastClause* "where" ppLine lineParserSurj : command

@[command_elab surjectiveDSL]
def surjectiveDSLImpl : CommandElab := fun stx => do
  let (name, castFn, identCastFn, lines) ←
    match stx with
    | `(external $name:ident $clauses:externalCastClause* where $lines:surjectiveDSLline*) => do
      let (castFn, identCastFn) ← elabExternalCastClauses (clauses.map (·.raw))
      pure (name, castFn, identCastFn, lines)
    | _ => throwUnsupportedSyntax
  if lines.size == 0 then throwUnsupportedSyntax

  initializeExternalCategory name false true castFn identCastFn

  let name := name.getId
  for line in lines do
    match line.raw.getArgs.toList with
    | [syntaxPat, _, targetExpr, opts?] =>
      let syntaxPats := syntaxPat.getArgs.map .mk
      let target : TSyntax `term := ⟨targetExpr⟩
      let parsedOptions : ExternalEquivalenceOptions ←
        match opts?.getArgs.toList with
        | [_, options] => elabExternalEquivalenceOptions options
        | _ => pure {}

      declareExternal name syntaxPats target false true parsedOptions
    | _ => throwError m!"Unsupported syntax: {line}"




declare_syntax_cat injectiveDSLline
syntax (stx+) "<==" term (";" Parser.Tactic.optConfig)? : injectiveDSLline

def lineParserInj : Parser.Parser :=
  Lean.Parser.many1Indent (Lean.Parser.categoryParser `injectiveDSLline 1)

/-- Declare an external DSL. Lines that follow describe translations from Lean to an external language (using `<==`).  -/
syntax (name := injectiveDSL) "external" ident "where" ppLine lineParserInj : command
@[command_elab injectiveDSL]
def injectiveDSLImpl : CommandElab := fun stx => do
  let `(external $name where $lines:injectiveDSLline*) := stx | throwUnsupportedSyntax
  if lines.size == 0 then throwUnsupportedSyntax

  initializeExternalCategory name true false none

  let name := name.getId
  for line in lines do
    match line.raw.getArgs.toList with
    | [syntaxPat, _, targetExpr, opts?] =>
      let syntaxPats := syntaxPat.getArgs.map .mk
      let target : TSyntax `term := ⟨targetExpr⟩
      let parsedOptions : ExternalEquivalenceOptions ←
        match opts?.getArgs.toList with
        | [_, options] => elabExternalEquivalenceOptions options
        | _ => pure {}
      declareExternal name syntaxPats target true false parsedOptions
    | _ => throwError m!"Unsupported syntax: {line}"
