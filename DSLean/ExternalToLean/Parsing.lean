/- Boilerplate for setting up parsing of external syntax -/
import Lean
import Qq.Macro
import Lean.Elab.Command
import DSLean.Utils.Pattern
import Lean.Parser.Command
import Lean.Parser.Syntax
import Lean.Parser.Term

import DSLean.ExternalToLean.Basic
import DSLean.Utils.Syntax

open Lean Meta Tactic Elab Term Expr Command
open Qq
open Std.Internal.Parsec Std.Internal.Parsec.String
open Std.Internal Parser Command Syntax Quote


/-- Automatically add/infer parser precedences for declared syntax. By default, we try to make everything as left-associative as possible, so defining things like function application doesn't interfere with other syntax that has two `Syntax.cat`s in a row. -/
def addPrecedences (syntaxPatterns : Array Syntax) (options : ExternalEquivalenceOptions) : (Array Syntax) :=
  let startsWithAtom := match syntaxPatterns[0]? with
    | some (.node _ `Lean.Parser.Syntax.atom _) => true
    | _ => false

  let hasSeparators := syntaxPatterns.size > 1 && syntaxPatterns[1:].any fun p =>
    match p with
    | .node _ `Lean.Parser.Syntax.atom _ => true
    | _ => false

  -- GOFIPS: extend upstream's own `60` path to a `cat` that has an atom
  -- immediately before it AND an atom immediately after it.
  --
  -- WHAT THE TEST ACTUALLY DOES: it fires on ANY category with an atom on each
  -- side — nothing here inspects the atoms, so it does not distinguish a
  -- bracket from any other separator. `s "[" i "]"` and the arguments of
  -- `"min" "(" a "," b ")"` are the cases this project needs, but a rule like
  -- `a "<" b ">" c` matches too and its middle operand is widened the same way.
  -- That widening is the patch's actual scope; see NOTES.md, which does not
  -- claim otherwise.
  --
  -- WHY: upstream already gives a cat precedence 60 rather than 60/61 when
  -- `startsWithAtom && hasSeparators` — a pattern "nicely interspersed with
  -- atoms" needs no precedence protection, because the atoms delimit it. That
  -- test looks at the whole pattern and so misses any pattern whose FIRST
  -- element is a cat, which is every infix and every postfix rule. A cat with
  -- atoms on both sides is interspersed in exactly the same sense regardless of
  -- what the pattern starts with, so it gets the same 60.
  --
  -- MEASURED, without this: the subscript of an index rule declared at
  -- `(precedence := k)` inherits `61 + k`, so with the Go grammar's
  -- `(precedence := 12)` it demanded 73 — `s[1]` and `s[(1 - 1)]` parsed but
  -- `s[1 - 1]` failed with "expected ']'", a parenthesis requirement found
  -- nowhere in Go. Lowering the index rule's own precedence is not a fix: at 0
  -- the subscript parses but `^s[1]` becomes `(^s)[1]` and `s[0] ^ s[1]` fails.
  --
  -- The value is 60, matching upstream's branch below, NOT 0. 60 was checked to
  -- suffice for every delimited position in the Go grammar, including operands
  -- at the loosest declared level (`s[1 == 2]`, `min(1 == 1, 2 < 2)`).
  let isDelimited : Nat → Bool := fun i =>
    let isAtomAt : Option Syntax → Bool := fun
      | some (.node _ `Lean.Parser.Syntax.atom _) => true
      | _ => false
    i > 0 && isAtomAt syntaxPatterns[i - 1]? && isAtomAt syntaxPatterns[i + 1]?

  syntaxPatterns.zipIdx.map fun (p, i) =>
    match p with
    | .node info k args =>
      match k with
      | `Lean.Parser.Syntax.cat =>
        let catDecl := args[0]?.getD (mkIdent .anonymous |>.raw)
        if [.anonymous, `ident, `num, `str].contains catDecl.getId then -- Don't add precedences to things that don't like them
          p
        else if isDelimited i then -- GOFIPS: atoms on both sides, same 60 as below
          let newArgs := args.push
            (Lean.Syntax.node default `null #[(Lean.Syntax.node default `Lean.Parser.precedence #[(Lean.Syntax.atom default ":"), (Lean.Syntax.node default `num #[(Lean.Syntax.atom default "60")])])])
          .node info k newArgs
        else
          let prec := if startsWithAtom && hasSeparators then (60:Int) else -- If it's nicely interspersed with atoms, just keep the precedences normal
            if !options.rightAssociative then -- If it's weird and (by default) left associative, then assign everything except the first to higher precedence, so that leading `Syntax.cat`s don't screw up other patterns
              if i == 0 then 60 else 61
            else
              if i == 0 then 61 else 60 -- If right associative, make it heterogenous the other way around
          -- GOFIPS: upstream has this line commented out, which pins every
          -- ARGUMENT precedence at 60/61 while the node's own precedence
          -- (`let prec := 60 + options.precedence`, in `declareExternalSyntax`
          -- further down this file) does move with
          -- `options.precedence`. The consequence is that only TWO precedence
          -- levels are reachable: any node at precedence > 61 satisfies every
          -- other node's hardcoded right-argument requirement of 61, so a
          -- looser operator can be absorbed as the right operand of a tighter
          -- one. Measured: with `+` at `(precedence := 3)` and `*` at
          -- `(precedence := 4)`, `1 * 2 + 3 * 4` parses as
          -- `mul 1 (add 2 (mul 3 4))`. Go's expression grammar has five binary
          -- levels, so two is not enough. Restoring the line makes the
          -- argument precedences track the level (60+k on the left, 61+k on
          -- the right), which is the standard precedence-climbing encoding and
          -- which `ExternalEquivalenceOptions.precedence` plainly exists for.
          let prec := prec + options.precedence
          let newArgs := args.push
            (Lean.Syntax.node default `null #[(Lean.Syntax.node default `Lean.Parser.precedence #[(Lean.Syntax.atom default ":"), (Lean.Syntax.node default `num #[(Lean.Syntax.atom default prec.toNat.repr)])])]) -- Add a precedence annotation to the end of the syntax pattern
          .node info k newArgs
      | _ => p
    | x => x


/-- From Lean/Elab/Syntax.lean -/
private partial def mkNameFromParserSyntax (catName : Name) (stx : Syntax) : MacroM Name := do
  mkUnusedBaseName <| Name.mkSimple <| appendCatName <| visit stx ""
where
  visit (stx : Syntax) (acc : String) : String :=
    match stx.isStrLit? with
    | some val => acc ++ (val.trimAscii.copy.map fun c => if c.isWhitespace then '_' else c).capitalize
    | none =>
      match stx with
      | Syntax.node _ k args =>
        if k == ``Lean.Parser.Syntax.cat then
          acc ++ "_"
        else if k == ``Lean.Parser.Syntax.unicodeAtom && args.size > 1 then
          -- in `unicode(" ≥ ", " >= ")` only visit `" ≥ "`.
          visit args[1]! acc
        else
          args.foldl (init := acc) fun acc arg => visit arg acc
      | Syntax.ident ..    => acc
      | Lean.Syntax.atom ..     => acc
      | Syntax.missing     => acc

  appendCatName (str : String) :=
    match catName with
    | .str _ s => s ++ str
    | _ => str

/--
Add macro scope to `name` if it does not already have them, and `attrKind` is `local`. From Lean/Elab/Syntax.lean
-/
private def addMacroScopeIfLocal [MonadQuotation m] [Monad m] (name : Name) (attrKind : Syntax) : m Name := do
  if isLocalAttrKind attrKind && !name.hasMacroScopes then
    MonadQuotation.addMacroScope name
  else
    return name



/-- Creates a custom syntax declaration based on the patterns given; identifiers are assumed to refer to bound variable names not syntax categories. Lots borrowed from `elabSyntax` function in `Lean.Elab.Syntax` -/
def declareExternalSyntax (cat : Name) (patterns : Array Syntax) (options : ExternalEquivalenceOptions) : CommandElabM (SyntaxNodeKind × List Name × List Name) := do
  Lean.Elab.Command.withNamespace (externalNamespace cat) do

    let mut syntaxParts : Array Syntax := #[]
    let mut variableNames : List Name := []
    let mut binderNames : List Name := []
    for p in patterns do
      let withoutParens := match p with
    | `(stx| ($s)) => s.raw
    | _ => p

      match withoutParens with
      | .node _ k args =>
        match k with
        | `Lean.Parser.Syntax.atom =>
          syntaxParts := syntaxParts.push withoutParens
        | `Lean.Parser.Syntax.cat =>
          match args.toList with
          | (.ident _ raw _ _ ) :: _ =>
            syntaxParts := syntaxParts.push (mkNode `Lean.Parser.Syntax.cat #[mkIdent cat])
            variableNames := (raw.toName) :: variableNames
          | _ => throwError m!"Unsupported cat args: {args}"
        | `stx.pseudo.antiquot =>
          match args.toList with
          | _ :: _ :: (.ident _ raw _ _ ) :: _ =>
            syntaxParts := syntaxParts.push (mkNode `Lean.Parser.Syntax.cat #[mkIdent `ident])
            binderNames := (raw.toName) :: binderNames
          | _ => throwError m!"Unsupported antiquot args: {args}"
        | _ => throwError m!"Unsupported syntax node kind: {k}"
      | x => throwError m!"Unsupported syntax part: {x}"

    syntaxParts := addPrecedences syntaxParts options
    let syntaxParser := mkNullNode syntaxParts
    let (val, lhsPrec?) ← runTermElabM fun _ => Term.toParserDescr syntaxParser cat

    let prio := 0
    let prec := 60 + options.precedence


    let name ← addMacroScopeIfLocal (← liftMacroM <| mkNameFromParserSyntax cat syntaxParser) default
    let idRef := mkIdentFrom (mkNullNode patterns) (cat.appendAfter "ParserDescr") (canonical := true)
    let stxNodeKind := (← getCurrNamespace) ++ name
    let catParserId := mkIdentFrom idRef (cat.appendAfter "_parser") (canonical := true)
    let declName := mkIdentFrom idRef name (canonical := true)

    let attrInstance ← `(Term.attrInstance| scoped $catParserId:ident $(quote prio):num)
    let attrInstances : TSepArray `Lean.Parser.Term.attrInstance "," := { elemsAndSeps := #[] }
    let attrInstances := attrInstances.push attrInstance

    let d ← if let some lhsPrec := lhsPrec? then
      `(command|@[$attrInstances,*] public meta def $declName:ident : Lean.TrailingParserDescr :=
          ParserDescr.trailingNode $(quote stxNodeKind) $(quote prec.toNat) $(quote lhsPrec) $val)
    else
      let prec := 1024
      `(command|@[$attrInstances,*] public meta def $declName:ident : Lean.ParserDescr :=
          ParserDescr.node $(quote stxNodeKind) $(quote prec) $val)

    elabCommand d
    return (stxNodeKind, variableNames, binderNames)
