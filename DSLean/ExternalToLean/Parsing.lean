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


/-! GOFIPS: forbidden-token scopes (NOTES.md, "Forbidden-token scopes").

  Inside `withForbidden tk p`, the token `tk` fails wherever `p` would read
  it, unless a `withoutForbidden` lies in between (a nested `withForbidden`
  adds its token to the set in force, it does not replace it); and a
  trailing parser that would start with the forbidden token is not tried at
  all, so the trailing loop stops without consuming it and the enclosing
  rule gets the token. Lean uses this for `for x in arr do`.

  Lean has a parser alias for `withoutForbidden` but none for
  `withForbidden`, which takes a token argument. `withForbiddenLBrace` and
  `withForbiddenColon` are registered here as unary aliases, so that a
  `syntax` pattern can name them. Their formatter and parenthesizer aliases
  are the identity: the wrapper changes what is accepted, not the shape of
  the tree. -/

/-- `withForbidden "{"`, as a unary parser for the alias table. -/
def withForbiddenLBrace (p : Parser.Parser) : Parser.Parser := Parser.withForbidden "{" p

/-- `withoutForbidden (withForbidden ":" p)`, as a unary parser for the alias
    table: a bracket-pair slot that lifts every forbidden token in force and
    then forbids `:` alone. The reset comes first because Lean 4.35's
    `withForbidden` ADDS its token to those already in force (the context
    holds a set, `forbiddenTks`); without it, `s[T{}]` in an `if` header
    would still have `{` forbidden inside the brackets. -/
def withForbiddenColon (p : Parser.Parser) : Parser.Parser :=
  Parser.withoutForbidden (Parser.withForbidden ":" p)

/-- GOFIPS (DSLean change 14): `notFollowedBy "{"`, then `p`, as a unary
    parser for the alias table: a slot that must not begin with `{`. It
    reads no token of its own and adds no node, so the slot's tree is
    unchanged. -/
def withoutLBraceStart (p : Parser.Parser) : Parser.Parser :=
  Parser.notSymbol "{" >> p

initialize
  Parser.registerAlias `withoutLBraceStart ``withoutLBraceStart
    (Parser.AliasValue.unary withoutLBraceStart) (info := { stackSz? := none })
  PrettyPrinter.Formatter.registerAlias `withoutLBraceStart
    (Parser.AliasValue.unary fun p => p)
  PrettyPrinter.Parenthesizer.registerAlias `withoutLBraceStart
    (Parser.AliasValue.unary fun p => p)
  Parser.registerAlias `withForbiddenLBrace ``withForbiddenLBrace
    (Parser.AliasValue.unary withForbiddenLBrace) (info := { stackSz? := none })
  PrettyPrinter.Formatter.registerAlias `withForbiddenLBrace
    (Parser.AliasValue.unary fun p => p)
  PrettyPrinter.Parenthesizer.registerAlias `withForbiddenLBrace
    (Parser.AliasValue.unary fun p => p)
  Parser.registerAlias `withForbiddenColon ``withForbiddenColon
    (Parser.AliasValue.unary withForbiddenColon) (info := { stackSz? := none })
  PrettyPrinter.Formatter.registerAlias `withForbiddenColon
    (Parser.AliasValue.unary fun p => p)
  PrettyPrinter.Parenthesizer.registerAlias `withForbiddenColon
    (Parser.AliasValue.unary fun p => p)

/-- GOFIPS: wrap one `syntax` category node in the unary parser alias
    `alias`. The alias adds no node of its own, so the parsed tree has the
    same shape and the elaborator's positional slot lookup is unaffected. -/
def wrapInAlias (alias : Name) (catNode : Syntax) : Syntax :=
  Syntax.node SourceInfo.none ``Lean.Parser.Syntax.unary
    #[mkIdent alias, Syntax.atom SourceInfo.none "(", mkNullNode #[catNode],
      Syntax.atom SourceInfo.none ")"]

/-- GOFIPS: is the pattern element at `i` inside a bracket pair? That is: the
    atoms on its left, read outwards through any `","`-separated run of
    category slots, end at an opening `(`, `[` or `{`; the atoms on its right
    end the same way at the matching closing bracket. So `"(" e ")"`,
    `s "[" i "]"` and both slots of `"(" a "," b ")"` qualify, and a slot
    between any other two atoms (`"lt" e "gt"`, `"{" k ":"`, `"if" c "{"`)
    does not.

    GOFIPS (DSLean change 11): with `colon`, a `":"` atom is stepped over
    as well, with the category slot beyond it if there is one, so both
    bounds of a slice rule `s "[" lo ":" hi "]"` qualify, and so do
    `s "[" ":" hi "]"` and `s "[" lo ":" "]"`. `addForbiddenScopes` passes
    `colon` only for a rule declared with `bracketForbids := ":"`, so every
    other rule is read exactly as before. -/
def insideBracketPair (syntaxPatterns : Array Syntax) (i : Nat) (colon : Bool := false) : Bool :=
  let atomAt : Int → Option String := fun j =>
    if j < 0 then none else
    match syntaxPatterns[j.toNat]? with
    | some (.node _ `Lean.Parser.Syntax.atom args) => args[0]?.bind (·.isStrLit?)
    | _ => none
  let isCatAt : Int → Bool := fun j =>
    if j < 0 then false else
    match syntaxPatterns[j.toNat]? with
    | some (.node _ `Lean.Parser.Syntax.cat _) => true
    | _ => false
  -- Walk outwards over `slot "," slot "," …` until a non-comma atom.
  let rec walk (fuel : Nat) (j : Int) (step : Int) : Option String :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      match atomAt j with
      | some "," => if isCatAt (j + step) then walk fuel (j + 2 * step) step else none
      | some ":" =>
          if colon then walk fuel (if isCatAt (j + step) then j + 2 * step else j + step) step
          else some ":"
      | a => a
  let n := syntaxPatterns.size
  match walk n ((i : Int) - 1) (-1), walk n ((i : Int) + 1) 1 with
  | some "(", some ")" => true
  | some "[", some "]" => true
  | some "{", some "}" => true
  | _, _ => false

/-- GOFIPS: place forbidden-token scopes on a rule's category slots. Runs
    after `addPrecedences`. For each category slot other than the first:

    * inside a bracket pair (`insideBracketPair`): wrapped in
      `withoutForbidden`, or in `withForbiddenColon` when
      `options.bracketForbids` is `":"`. This is Go's rule that parentheses,
      brackets, argument lists and braces lift the header restriction;
    * otherwise, with `options.elseTail`, the last category slot: wrapped in
      `withoutLBraceStart` (GOFIPS, DSLean change 14: Go's `else s`, where
      a `{` starts the other rule's block);
    * otherwise, with `options.caseHead`, before the first `":"` atom:
      wrapped in `withForbiddenColon` (GOFIPS, DSLean change 13: Go's
      `case e1, e2:` list, which must not read the keyed element `e2: s`);
    * otherwise, with `options.header`, before the first `"{"` atom: wrapped
      in `withForbiddenLBrace`;
    * otherwise: unchanged, so the slot inherits whatever its context
      forbids. In particular a slot between two atoms that are not a bracket
      pair does NOT lift a restriction in force around it.

    With no forbidden token in force `withoutForbidden` changes nothing, so a
    DSL that never sets `header` or `bracketForbids` parses exactly as before.
    The first element is never wrapped: a leading category slot is how
    `toParserDescr` recognises a trailing rule. -/
def addForbiddenScopes (syntaxPatterns : Array Syntax) (options : ExternalEquivalenceOptions) : Array Syntax :=
  let isLBrace : Syntax → Bool := fun
    | .node _ `Lean.Parser.Syntax.atom args => (args[0]?.bind (·.isStrLit?)) == some "{"
    | _ => false
  let firstBrace := (syntaxPatterns.findIdx? isLBrace).getD syntaxPatterns.size
  let isColon : Syntax → Bool := fun
    | .node _ `Lean.Parser.Syntax.atom args => (args[0]?.bind (·.isStrLit?)) == some ":"
    | _ => false
  let firstColon := (syntaxPatterns.findIdx? isColon).getD syntaxPatterns.size
  let isCat : Syntax → Bool := fun
    | .node _ `Lean.Parser.Syntax.cat _ => true
    | _ => false
  let lastCat := (syntaxPatterns.zipIdx.toList.filter (fun (p, _) => isCat p)).getLast?.map (·.2)
  let bracketAlias : Name := if options.bracketForbids == ":" then `withForbiddenColon else `withoutForbidden
  syntaxPatterns.zipIdx.map fun (p, i) =>
    match p with
    | .node _ `Lean.Parser.Syntax.cat args =>
      let catDecl := args[0]?.getD (mkIdent .anonymous |>.raw)
      if i == 0 || [.anonymous, `ident, `num, `str].contains catDecl.getId then p
      else if insideBracketPair syntaxPatterns i (options.bracketForbids == ":") then
        wrapInAlias bracketAlias p
      else if options.elseTail && lastCat == some i then wrapInAlias `withoutLBraceStart p
      else if options.caseHead && i < firstColon then wrapInAlias `withForbiddenColon p
      else if options.header && i < firstBrace then wrapInAlias `withForbiddenLBrace p
      else p
    | _ => p

/-! GOFIPS: the block-body slot (NOTES.md, "The block-body slot", DSLean
  change 10).

  WHY: a slot with an atom on each side takes the delimited floor of 60
  (`addPrecedences`), so it refuses any node below 60. The Go grammar's
  statement sequencing `a ";" b` is at 59, below that floor on purpose (a
  sequence must not fill other delimited slots), so a `for … { s1; s2 }`
  body could hold one statement only. With `(blockBody := true)` a slot
  written `"{" x "}"` is parsed as

      atomic(x:0 lookahead("}")) <|> x:60

  The first alternative parses the slot at precedence 0, which admits the
  nodes below 60, and is kept only if the very next token is the closing
  `}`. Otherwise (any failure, consuming or not, or a stop before some token
  other than `}`) `atomic` resets the position and the second alternative is
  exactly the slot as it was without the option, so the rule then behaves,
  and fails, as before. The fallback is needed: without it a `;` before the
  `}` (`{ v = q; }`) is consumed by the sequencing rule, which then fails on
  the `}` wanting a statement, and the refusal's message changes.

  `atomic`, `lookahead` and `<|>` add no node to the parsed tree, so the
  elaborator's positional slot lookup is unchanged. The pass runs after
  `addForbiddenScopes`, so both alternatives carry the slot's
  forbidden-token wrapper; only the precedence inside it differs. Rules
  without the option are untouched, so no other DSL, and no other rule of
  the Go grammar (composite-literal braces in particular), changes. -/

/-- GOFIPS: set the precedence of the one category node inside `p` (a
    category slot, possibly wrapped in a unary forbidden-token alias) to
    `n`. The precedence annotation is the last argument `addPrecedences`
    pushed. -/
partial def setCatPrec (n : Nat) : Syntax → Syntax
  | .node info `Lean.Parser.Syntax.cat args =>
    .node info `Lean.Parser.Syntax.cat (args.set! (args.size - 1)
      (Lean.Syntax.node default `null #[(Lean.Syntax.node default `Lean.Parser.precedence
        #[(Lean.Syntax.atom default ":"), (Lean.Syntax.node default `num #[(Lean.Syntax.atom default n.repr)])])]))
  | .node info k args => .node info k (args.map (setCatPrec n))
  | s => s

/-- GOFIPS: the indices of the block-body slots of a raw pattern (before
    `addPrecedences`): a category slot, not `ident`, `num` or `str`, whose
    atom before is exactly `"{"` and whose atom after is exactly `"}"`,
    compared by text. -/
def blockBodySlots (raw : Array Syntax) : List Nat :=
  let atomStr : Nat → Option String := fun j =>
    match raw[j]? with
    | some (.node _ `Lean.Parser.Syntax.atom xs) => xs[0]?.bind (·.isStrLit?)
    | _ => none
  let isCatSlot : Nat → Bool := fun i =>
    match raw[i]? with
    | some (.node _ `Lean.Parser.Syntax.cat args) =>
      !([.anonymous, `ident, `num, `str].contains (args[0]?.getD (mkIdent .anonymous |>.raw)).getId)
    | _ => false
  (List.range raw.size).filter fun i =>
    i > 0 && isCatSlot i && atomStr (i - 1) == some "{" && atomStr (i + 1) == some "}"

/-- GOFIPS: with `options.blockBody`, replace each block-body slot of `parts`
    (the pattern after `addPrecedences` and `addForbiddenScopes`; `raw` is
    the same pattern before them, index for index) by
    `atomic(x:0 lookahead("}")) <|> x:60`. Without the option, `parts` is
    returned unchanged. -/
def addBlockBodies (raw parts : Array Syntax) (options : ExternalEquivalenceOptions) : Array Syntax :=
  if !options.blockBody then parts else
  let slots := blockBodySlots raw
  let unaryAlias : Name → Array Syntax → Syntax := fun alias items =>
    Syntax.node SourceInfo.none ``Lean.Parser.Syntax.unary
      #[mkIdent alias, Syntax.atom SourceInfo.none "(", mkNullNode items, Syntax.atom SourceInfo.none ")"]
  let orelseAlias : Array Syntax → Array Syntax → Syntax := fun a b =>
    Syntax.node SourceInfo.none ``Lean.Parser.Syntax.binary
      #[mkIdent `orelse, Syntax.atom SourceInfo.none "(", mkNullNode a, Syntax.atom SourceInfo.none ",",
        mkNullNode b, Syntax.atom SourceInfo.none ")"]
  parts.zipIdx.map fun (p, i) =>
    if slots.contains i then
      let wide := unaryAlias `atomic #[setCatPrec 0 p, unaryAlias `lookahead #[raw[i + 1]!]]
      orelseAlias #[wide] #[p]
    else p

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

    let rawParts := syntaxParts -- GOFIPS: the pattern before precedences, for `addBlockBodies`
    syntaxParts := addPrecedences syntaxParts options
    syntaxParts := addForbiddenScopes syntaxParts options -- GOFIPS: forbidden-token scopes
    -- GOFIPS: the block-body slot. A rule that asks for it and has no
    -- `"{" x "}"` slot is refused, rather than silently getting nothing.
    if options.blockBody && (blockBodySlots rawParts).isEmpty then
      throwError m!"blockBody := true, but the pattern has no category slot between \"\{\" and \"}\""
    syntaxParts := addBlockBodies rawParts syntaxParts options
    let syntaxParser := mkNullNode syntaxParts
    let (val, lhsPrec?) ← runTermElabM fun _ => Term.toParserDescr syntaxParser cat
    -- GOFIPS: `resetForbidden` parses the whole rule body with no token
    -- forbidden. For a trailing rule this covers everything after the left
    -- operand. See `addForbiddenScopes`.
    let val ← if options.resetForbidden then
        `(Lean.ParserDescr.unary $(quote `withoutForbidden) $val)
      else pure val
    unless options.bracketForbids == "" || options.bracketForbids == ":" do
      throwError m!"bracketForbids must be \"\" or \":\", got {repr options.bracketForbids}"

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
