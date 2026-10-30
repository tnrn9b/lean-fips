import Lean
import Std.Internal.Parsec
import Std.Internal.Parsec.Basic
import Std.Internal.Parsec.String
import Qq.Macro
import Lean.Elab.Command
import DSLean.Utils.Pattern
import Lean.Parser.Command
import Lean.Parser.Syntax
import Lean.Parser.Term
import Lean.Meta

open Lean Meta Tactic Elab Meta Term Tactic Expr Command
open Qq
open Std.Internal.Parsec Std.Internal.Parsec.String
open Std.Internal Parser Command Syntax Quote

/-- Carries user-defined additional options for external equivalences (each line of the DSL). -/
structure ExternalEquivalenceOptions where
  rightAssociative : Bool := false
  precedence : Int := 0
  priority : Int := 0
  -- GOFIPS: forbidden-token scopes (see `addForbiddenScopes` in
  -- `ExternalToLean/Parsing.lean`, and NOTES.md, "Forbidden-token scopes").
  -- With `header := true`, every category slot before the pattern's first
  -- `"{"` atom that is not inside a bracket pair is parsed with `{` as a
  -- forbidden token (Lean's `withForbidden "{"`, the mechanism Lean uses for
  -- `for x in arr do`). Go's `if` and `for` headers need it: Go reads the
  -- `{` after `T` in `if x == T{} {` as the start of the block.
  header : Bool := false
  -- GOFIPS: parse the whole rule with no token forbidden (Lean's
  -- `withoutForbidden`), for a rule whose own `{` must be accepted inside a
  -- header, such as Go's `[N]T{…}`.
  resetForbidden : Bool := false
  -- GOFIPS: the token this rule's bracket-pair slots are parsed with
  -- forbidden, instead of with none (every token in force is cleared
  -- first, as for any bracket-pair slot). `""` (none) or `":"`. Go's index rule
  -- uses `":"`, so that a keyed element `k: v` is never read inside `x[…]`
  -- (`x[1:2]`, a slice expression, stays a parse failure).
  bracketForbids : String := ""
  -- GOFIPS: the block-body slot (see `addBlockBodies` in
  -- `ExternalToLean/Parsing.lean`, and NOTES.md, "The block-body slot").
  -- With `blockBody := true`, a category slot written `"{" x "}"` (the atom
  -- before it is exactly `{` and the atom after it exactly `}`) is parsed as
  -- `atomic(x:0 lookahead("}")) <|> x:60` instead of `x:60`, so it also
  -- takes a node below the delimited floor of 60 when the closing `}`
  -- follows. Go's `for` body needs it, for a `;`-separated statement list.
  blockBody : Bool := false
deriving Inhabited, Repr
declare_command_config_elab elabExternalEquivalenceOptions ExternalEquivalenceOptions

/-- Namespace in which to store parser declarations for the DSL `cat` -/
def externalNamespace (cat : Name) := `_DSLean_internal ++ cat
