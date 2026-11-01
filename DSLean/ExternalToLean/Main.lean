/- Main algorithm for external syntax -> Lean (`parseExternal` and `elabExternal`) -/
import DSLean.ExternalToLean.Elaboration
import DSLean.ExternalToLean.Parsing

open Lean Meta Tactic Elab Term Expr Command Qq



/-- Set up an external parser category for a DSL with this name, and add some default elaborators that are a part of every DSL. -/
-- GOFIPS: `identCastFn`, `goIntLits`, `goLexical` and `strCastFn` threaded through; see `declareDefaultElaborators`.
def initializeExternalCategory (cat : TSyntax `ident) (checkInjective? : Bool) (checkSujective? : Bool) (castFn : Option Expr) (identCastFn : Option Expr := none) (goIntLits : Bool := false) (goLexical : Bool := false) (strCastFn : Option Expr := none) : CommandElabM Unit := do
  elabCommand (← `(declare_syntax_cat $cat))

  declareDefaultElaborators cat checkInjective? checkSujective? castFn identCastFn goIntLits goLexical strCastFn



/-- Set up parsing/elaboration rules for a specific external syntax pattern. -/
def declareExternal (cat : Name) (patterns : Array (TSyntax `stx)) (target : TSyntax `term) (checkInjective? : Bool) (checkSujective? : Bool) (options : ExternalEquivalenceOptions) : CommandElabM Unit := do
  let ⟨k, variableNames, binderNames⟩ ← declareExternalSyntax cat patterns options -- Look through the external pattern, gather all the necessary variables, and declare a syntax node that parses that pattern

  let targetPat ← liftTermElabM <| target.toPattern none variableNames.toArray binderNames.toArray checkInjective? checkSujective? -- Make an ExprPattern from the target expression. This checks to make sure the variable names line up with those in the syntax patterns.

  addExternalEquivalence k cat k targetPat patterns checkInjective? checkSujective? options.priority -- Add information about this equivalence to the environment

  declareExternalElaborator k cat patterns ⟨k⟩ -- Declare an elaborator for this external syntax
  pure ()

/-- GOFIPS: the spelling `goLexicalScan` gives Go's decrement token `--`.
A rule for `x--` must be written against this atom, as the Go grammar's
decrement rule `x "~-~"` is (Phase 1). `~` is not a Go operator
outside type constraints, so `~-~` never occurs in a Go function body, and
the scan refuses an input that already contains it. It neither begins nor
ends with `-`, so no rewrite can leave a `--` behind: Go's `---` becomes
`~-~-`. In a DSL with no rule naming it, Lean's tokenizer cannot read it as
any token of that DSL, so a mapped `--` fails to parse. -/
def goLexicalDecrement : String := "~-~"

/-- GOFIPS (spec Amendment 8): a character Lean's
identifier reader accepts after the first but no Go identifier contains.
`Lean.isIdRest` (Init/Meta/Defs.lean) admits `'`, `!` and `?`; Go's
identifiers are letters, digits and `_` only. -/
def goLexicalNonGoIdChar (c : Char) : Bool :=
  c == '\'' || c == '!' || c == '?'

/-- GOFIPS: Go's lexical pre-scan, run by `parseExternal` for a DSL that
declares `(lexicalSyntax := "go")`, before Lean's tokenizer sees the input.

Lean's whitespace reader treats two minus signs as the start of a line
comment, and a slash followed by a minus sign as the start of a block
comment, wherever they occur. Go has neither: the first is its decrement
token and the second is `/` followed by unary `-`. Unscanned, `x = a--b`
parsed silently as `x = a`, and a slash-minus ... minus-slash span was
silently dropped as a comment (measured; NOTES.md, "DSLean changes Phase 1
needed", change 8). Outside interpreted string and rune literals ("…", '…'),
the scan

* refuses a slash immediately followed by a minus sign, naming its byte
  offset (the normalizer writes `a/ -b`, which Go reads identically);
* rewrites `--` to `goLexicalDecrement`, left to right, as Go's lexer reads
  `---` as `--` then `-`;
* refuses an input already containing `goLexicalDecrement`, so the rewrite
  cannot be confused with input text;
* reads each identifier exactly as Lean's tokenizer does, from a character
  satisfying `Lean.isIdFirst` through every following character satisfying
  `Lean.isIdRest` (the predicates Lean's `identFn` uses), and refuses one
  that contains `'`, `!` or `?` (`goLexicalNonGoIdChar`), naming the byte
  offset of that character (spec Amendment 8);
* refuses `«`, which opens a Lean escaped identifier (read up to `»`);
* opens a rune literal only at a quote that is not inside an identifier;
* refuses a backquote, naming its byte offset. Go's raw string literal is
  backquoted, but Lean's tokenizer has no such literal: it reads a backquote
  as the opener of a name literal or a quotation, inside which two minus
  signs are again a comment. So the scan cannot say where Lean's reading of
  the text differs from Go's, and refuses the text. The normalizer already
  refuses a body holding a raw string.

Why the identifier rule. Before it, the scan opened a rune literal at every
quote, while Lean reads a quote (and `!` and `?`) after an identifier
character as part of the identifier. From such a quote on the two disagreed:
the scan believed it was inside a rune literal and stopped looking for
comment openers, while Lean went on reading Go text. Measured: `x = a'`, two
minus signs, ` b; y = c` parsed as `x = a'`, silently dropping `y = c`, and
so did `x = a!'` and `x = a.b!'` with the same tail; `x = a?'` followed by a
slash-minus ... minus-slash span and ` + 1` parsed as `x = a?' + 1`. A Go
identifier never contains these characters, so the scan refuses them. The
cost is that unspaced `a!=b`, which is valid Go, is refused; gofmt always
writes `a != b`. A letter inside a number (`0xab`) also starts an identifier
for the scan, which only ever refuses more: Go allows none of the three
characters there either.

Offsets are UTF-8 byte offsets into the input as given. (This comment spells
the slash-minus pair out in words because, written as two characters, it
would open a nested Lean comment here too.) -/
def goLexicalScan (input : String) : Except String String := Id.run do
  let cs := input.toList.toArray
  let mut out : String := ""
  let mut i := 0
  let mut off := 0
  let mut quote : Option Char := none
  while i < cs.size do
    let c := cs[i]!
    let next := cs[i + 1]?
    match quote with
    | some q =>
      out := out.push c
      if c == '\\' then
        if let some n := next then
          out := out.push n
          off := off + c.utf8Size + n.utf8Size
          i := i + 2
          continue
      else if c == q then
        quote := none
      off := off + c.utf8Size
      i := i + 1
    | none =>
      -- GOFIPS (spec Amendment 8): an identifier, read
      -- as Lean's tokenizer reads it, so that a quote inside one never
      -- opens a rune literal here. See the comment above.
      if Lean.isIdFirst c then
        let mut j := i
        let mut o := off
        while j < cs.size do
          let d := cs[j]!
          if !Lean.isIdRest d then break
          if goLexicalNonGoIdChar d then
            return .error s!"Go lexical scan: `{d}` at byte {o} is inside the identifier starting at byte {off}; Lean reads it as part of the identifier, and a Go identifier never contains it"
          out := out.push d
          o := o + d.utf8Size
          j := j + 1
        off := o
        i := j
      else if Lean.isIdBeginEscape c then
        return .error s!"Go lexical scan: `«` at byte {off} would open a Lean escaped identifier, and Go does not allow it there"
      else if c == '`' then
        return .error s!"Go lexical scan: a backquote at byte {off} would not open a raw string for Lean's tokenizer (it reads a name literal or a quotation there, and `--` inside is a comment again); raw strings are not accepted"
      else if c == '"' || c == '\'' then
        quote := some c
        out := out.push c
        off := off + 1
        i := i + 1
      else if c == '/' && next == some '-' then
        return .error s!"Go lexical scan: '/' followed by '-' at byte {off} would open a Lean comment; write '/ -'"
      else if c == '~' && next == some '-' && cs[i + 2]? == some '~' then
        return .error s!"Go lexical scan: '{goLexicalDecrement}' at byte {off} is reserved for Go's '--'"
      else if c == '-' && next == some '-' then
        out := out ++ goLexicalDecrement
        off := off + 2
        i := i + 2
      else
        out := out.push c
        off := off + c.utf8Size
        i := i + 1
  return .ok out

/-- Parse an input string according to the external syntax category `cat`, returning the corresponding `Syntax` object. Additionally makes sure there's no extra stuff hanging out at the end. TODO: ascii character byte vs character length (`runParserCategory`) -/
-- GOFIPS: a DSL that declared `(lexicalSyntax := "go")` has its input run
-- through `goLexicalScan` first; see there. Every other DSL is parsed exactly
-- as upstream parses it.
def parseExternal (cat : Name) (input : String) : CommandElabM Syntax := do
  let numEquiv? ← getExternalEquivalence ⟨externalNumKind (mkIdent cat)⟩
  let input ← if numEquiv?.any (·.goLexical) then
      match goLexicalScan input with
      | .ok s => pure s
      | .error why => throwError m!"Syntax error in input: {why}"
    else pure input
  let p := Parser.categoryParser cat 0 |>.fn -- Process the syntax with our custom parser
  let e ← getEnv
  let ctx := Parser.mkInputContext input "<input>"
  let out := p.run ctx {env := e, options := default} (Parser.getTokenTable e) {cache := Parser.initCacheForInput input, pos := 0} -- TokenTable here might allow for non-unicode characters
  if out.hasError then
    throwError m!"Syntax error in input: {out.errorMsg}"
  if !(out.pos.atEnd input) then
    throwError m!"Syntax error in input: unexpected trailing characters {input.drop out.pos.byteIdx}"
  return out.stxStack.back

/-- Parse an input string according to the external syntax category `cat`, within the namespace for that category. -/
def parseExternalWithNamespace (cat : Name) (input : String) : CommandElabM Syntax := do
  withNamespace (externalNamespace cat) do
    return ← parseExternal cat input

/-- Try to synthesize and assign every typeclass metavariable occurring in `e`. Have to do this manually, since unsynthesized typeclasses aren't recorded in `pendingMVars` for some reason (likely because of the various stages of abstraction and other tomfoolery) -/
partial def synthTCMVarsIn (e : Expr) : MetaM Expr := do
  let mvars ← Meta.getMVars e
  for mvarId in mvars do
    if !(← mvarId.isAssigned) then
      mvarId.withContext do
        let decl ← mvarId.getDecl
        if (← Meta.isClass? decl.type).isSome then
          let inst ← Meta.synthInstance decl.type
          mvarId.assign inst
  instantiateMVars e


/-- GOFIPS: decode the text of a parsed `num` token by Go's `int_lit` rules
(go1.24 spec, "Integer literals"), or say why it is not a Go integer literal.

Used only by a DSL that declares `(numberSyntax := "go")`; every other DSL
keeps upstream's `String.toNat?`, which reads decimal digits only, so there
every hex, binary or `0o` literal elaborates to "malformed num syntax".

All four of Go's bases are read: decimal, `0x`/`0X`, `0o`/`0O`, `0b`/`0B`,
and the legacy octal form, a leading `0` with more than one character and no
base letter (`017` is 15). Two places where Lean's own
`Syntax.decodeNatLitVal?` would disagree with Go are why this is a decoder of
its own: Lean reads `017` as 17 and admits `1__0` as 10.

* A legacy-octal literal containing `8` or `9` (`08`) is refused, since it
  is not a Go literal at all.
* `_` may stand only between two digits or between a base prefix and the
  first digit; anything else (`1__0`) is refused.
* A digit outside the literal's base is refused.

`0` alone is decimal zero. -/
def decodeGoIntLit (val : String) : Except String Nat := do
  let fail {α} (why : String) : Except String α :=
    throw s!"Go integer literal '{val}': {why}"
  -- base, the text after the prefix, whether there is a prefix, legacy octal?
  let (base, body, prefixed, legacy) : Nat × List Char × Bool × Bool :=
    match val.toList with
    | '0' :: c :: rest =>
      if c == 'x' || c == 'X' then (16, rest, true, false)
      else if c == 'o' || c == 'O' then (8, rest, true, false)
      else if c == 'b' || c == 'B' then (2, rest, true, false)
      else (8, c :: rest, true, true)
    | cs => (10, cs, false, false)
  if body.all (· == '_') then fail "no digits"
  let misplaced := (body.head? == some '_' && !prefixed) || body.getLast? == some '_'
    || (body.zip body.tail).any (fun (a, b) => a == '_' && b == '_')
  if misplaced then fail "'_' may stand only between two digits or after a base prefix"
  let digitVal? (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
    else none
  let mut n := 0
  for c in body do
    if c == '_' then continue
    match digitVal? c with
    | some d =>
      if d < base then n := n * base + d
      else if legacy then fail s!"a literal with a leading 0 is octal, and {c} is not an octal digit"
      else fail s!"{c} is not a base-{base} digit"
    | none => fail s!"{c} is not a base-{base} digit"
  return n

/-- Elaborate a set of parsed external syntax, recursively filling in blanks. TODO: `elabContinuation` currently pretty simplistic: might want to add type filtration (requires delaboration/backtracking?), interface with state, and maybe make it a parameter -/
partial def elabExternal (cat : Name) (input : Syntax) (expectedType? : Option Expr := none) (depth := 0) : TermElabM Expr := do
  if depth > 1000 then throwError "Elaboration failed: exceeded maximum recursion depth while elaborating. There is likely an infinite loop in the specification for this DSL."

  -- logInfo m!"ElabExternal: expected type is {expectedType?}, input is {input}"

  -- GOFIPS: the `identCast` route. Upstream has exactly one way to elaborate a
  -- parsed identifier: as a Lean identifier resolved in the ambient local
  -- context (the `.fvar` branch of `ExprPattern.unify`). When the DSL declares
  -- an `identCast` function, a parsed identifier instead becomes that function
  -- applied to the identifier's name as a `String`, so an external language
  -- whose variable names are DATA can reach its own AST. Shaped on the `num`
  -- branch immediately below, which does the same for numerals via
  -- `numberCast`. No `identCast` declared means `identCastFn` is `none`, the
  -- `postprocess` field is `none`, and this branch does not fire at all, so
  -- every existing DSL keeps upstream behaviour exactly.
  --
  -- GOFIPS: a DOTTED identifier is never handed to `identCastFn`. Lean's
  -- tokenizer reads `a.b.c` as ONE identifier (it continues an identifier
  -- across any `.` followed by an identifier character), so a DSL whose
  -- identifiers are data would otherwise receive the string "a.b.c" as a
  -- single name, and the DSL's own rule for `.` could never see it. Instead
  -- the parts are re-parsed, separated by " . ", in the DSL's own category,
  -- and that parse is elaborated: so `a.b.c` means exactly what the DSL's
  -- `.` rule makes of `a . b . c`, and each part reaches `identCastFn` on its
  -- own. A DSL with no rule that parses the parts refuses the identifier. A
  -- single-part name that still contains `.` (only spellable as `«a.b»`) is
  -- refused too. Measured without this: the Go grammar parsed `c.f` as the
  -- identifier "c.f", so `c.f := e` defined a variable of that name (see
  -- NOTES.md).
  if input.getKind == (externalIdentKind (mkIdent cat)) then
    if let some e ← liftCommandElabM <| getExternalEquivalence ⟨externalIdentKind (mkIdent cat)⟩ then
      if let some identCastFn := e.postprocess then
        match input.getArg 0 with
        | .ident _ _ name _ =>
          match name.components with
          | [] | [_] =>
            if (name.toString (escape := false)).contains '.' then
              throwError m!"identifier '{name}' contains '.' and is not one name"
            return mkApp identCastFn (mkStrLit name.toString)
          | parts =>
            let text := " . ".intercalate (parts.map (·.toString))
            let stx ← try liftCommandElabM <| parseExternalWithNamespace cat text
              catch _ => throwError m!"identifier '{name}' contains '.', and its parts '{text}' do not parse in this language"
            return ← elabExternal cat stx expectedType? (depth + 1)
        | _ => throwError m!"Internal assertion failed: malformed ident syntax"

  if input.getKind == (externalNumKind (mkIdent cat)) then -- Hack: `num`s are processed separately since atoms don't play nice with numbers, so just manually translate them to `Nat`s
    match input.getArg 0 with
    | .node _ `num contents =>
      match contents.toList with
      | .atom _ val :: _ =>
        -- GOFIPS: a DSL that declared `(numberSyntax := "go")` decodes by
        -- `decodeGoIntLit` (above) instead of upstream's `val.toNat?`, which
        -- reads decimal digits only (so every hex, binary and `0o` literal is
        -- "malformed num syntax") and reads the legacy-octal `017` as 17. A
        -- spelling that is not a Go integer literal (`08`, `1__0`) is refused
        -- with the reason. Every other DSL takes upstream's `toNat?` exactly.
        let numEquiv? ← liftCommandElabM <| getExternalEquivalence ⟨externalNumKind (mkIdent cat)⟩
        let decoded? ← if numEquiv?.any (·.goIntLits) then
            match decodeGoIntLit val with
            | .error why => throwError why
            | .ok n => pure (some n)
          else pure val.toNat?
        match decoded? with
        | some n =>
          let some e ← liftCommandElabM <| getExternalEquivalence ⟨externalNumKind (mkIdent cat)⟩ | throwError m!"Internal assertion failed: no external equivalence found for key '{externalNumKind (mkIdent cat)}'"
          match e.postprocess with
          | some castFn => return mkApp castFn (mkNatLit n)
          | none =>
            match expectedType? with
            | some t =>
              try -- Try to cast the number (as a Nat) into the expected type
                let castInst ← synthInstance (mkApp (mkConst ``NatCast [0]) t)
                return mkApp3 (mkConst ``NatCast.natCast [0]) t castInst (mkNatLit n)
              catch _ => return Lean.mkNatLit n
            | none => return mkNatLit n
        | _ => throwError m!"Internal assertion failed: malformed num syntax"
      | _ => throwError m!"Internal assertion failed: malformed num syntax"
    | _ => throwError m!"Internal assertion failed: malformed num syntax"

  -- GOFIPS: the `stringCast` route (DSLean change 12). A DSL that declared
  -- `(stringCast := f)` has a string-literal leaf (`declareDefaultElaborators`),
  -- and a parsed literal elaborates to `f "text"`, its value as a `String`.
  -- Only a literal with no backslash is accepted: Lean's string-literal
  -- escapes and the external language's need not agree (Go's `\a`, `\ooo`
  -- and `\uXXXX` are not Lean's), and with no escape the text between the
  -- quotes is the value in both. No `stringCast` declared means no string
  -- leaf is declared at all, and this branch never fires.
  if input.getKind == (externalStrKind (mkIdent cat)) then
    let some e ← liftCommandElabM <| getExternalEquivalence ⟨externalStrKind (mkIdent cat)⟩
      | throwError m!"Internal assertion failed: no external equivalence found for key '{externalStrKind (mkIdent cat)}'"
    let some strCastFn := e.postprocess | throwError m!"Internal assertion failed: a string leaf with no cast"
    let lit := input.getArg 0
    match lit with
    | .node _ `str #[.atom _ raw] =>
      if raw.contains '\\' then
        throwError m!"string literal {raw}: a backslash escape is not accepted"
      match lit.isStrLit? with
      | some v => return mkApp strCastFn (mkStrLit v)
      | none => throwError m!"Internal assertion failed: malformed str syntax"
    | _ => throwError m!"Internal assertion failed: malformed str syntax"

  if input.getKind == (externalScientificKind (mkIdent cat)) then -- Hack: `scientific` numbers are processed separately since atoms don't play nice with numbers, so just manually translate them to `Real`s
    match input.getArg 0 with
    | .node _ `scientific contents =>
      match contents.toList with
      | .atom _ _ :: _ =>
        throwError "TODO: scientific syntax elaboration"
        -- match val.toFloat? with
        -- | some f =>
        --   let some e ← liftCommandElabM <| getExternalEquivalence ⟨externalScientificKind (mkIdent cat)⟩ | throwError m!"Internal assertion failed: no external equivalence found for key '{externalScientificKind (mkIdent cat)}'"
        --   let some castFn := e.postprocess | throwError m!"Internal assertion failed: no cast function found for scientific syntax"
        --   return mkApp castFn (mkFloatLit f)
        -- | _ => throwError m!"Internal assertion failed: malformed scientific syntax"
      | _ => throwError m!"Internal assertion failed: malformed scientific syntax"
    | _ => throwError m!"Internal assertion failed: malformed scientific syntax"

  -- GOFIPS: a chain of nodes of ONE kind, through a rule whose target has
  -- no binder, is elaborated bottom-up in a loop rather than by one level of
  -- recursion per link, so elaboration depth does not grow with the chain's
  -- length. Upstream recursed into every blank at `depth + 1`; a statement
  -- list is a left-nested chain of sequencing nodes (`a ";" b`), so a body of
  -- more than about 1,000 statements reached the cap of 1000 above and was
  -- refused as "an infinite loop in the specification" though nothing loops
  -- (measured: 1,600 statements refused). The cap is unchanged.
  --
  -- The SPINE is `input`, then its unique blank of the same syntax kind,
  -- then that node's, and so on, stopping at a node with zero or several
  -- same-kind blanks. Same kind means same rule. It is followed only when
  -- that rule's target is `.eager` and contains no binder (`fun`, `∀`,
  -- `let`) and no binder variable (`chainable`). Otherwise, and for a chain
  -- of one node, this is upstream's path unchanged.
  --
  -- WHEN THE RESULT IS IDENTICAL TO UPSTREAM'S. `ExprPattern.unify` ignores
  -- its expected type for an `.eager` target, so a spine node's elaborated
  -- value does not depend on the type its parent asks of it; and with no
  -- binder in the target, the parent elaborates that blank in the caller's
  -- own local context, which is where the loop elaborates it. So
  -- elaborating the innermost node first and handing each parent the value
  -- (`override` in `blankCont`) gives the parent's `unify` the same value to
  -- unify as upstream's recursion would, and every other blank is
  -- elaborated exactly as upstream does, at `depth + 1`. Without the binder
  -- condition this is false: a `let name := val; rest` target elaborates
  -- `rest` with `name` in scope, and reusing a `rest` elaborated outside it
  -- reads the wrong variable (`Tests/DSLeanChains.lean`).
  --
  -- WHAT DIFFERS, all on the error path or in ordering, none in a value:
  -- spine nodes are elaborated innermost first, so if a chain holds more
  -- than one error, the one reported can differ from upstream's (upstream
  -- reaches a parent's blanks BEFORE its spine blank when they precede it in
  -- the target); and messages and info-tree entries from different nodes
  -- may be emitted in a different order. An error inside a spine node is
  -- rewrapped with one "Type mismatch when filling in blank '…'" prefix per
  -- ancestor, as upstream's nested `unify` calls produce, though a
  -- metavariable printed in it may be numbered differently.
  let m ← matchRule input
  let some equiv ← liftCommandElabM <| getExternalEquivalence m.1
    | return ← elabRule input expectedType? depth m none
  let link? := fun (mm : ExternalEquivalenceKey × List (Name × Syntax) × List (Name × Syntax)) =>
    match mm.2.1.filter (fun (_, c) => c.getKind == input.getKind) with
    | [b] => some b
    | _ => none
  let chain := match link? m with
    | some (spineName, _) => chainable equiv.exprPattern spineName
    | none => false
  if !chain then
    return ← elabRule input expectedType? depth m none
  let mut spine : Array (Syntax × (ExternalEquivalenceKey × List (Name × Syntax) × List (Name × Syntax)) × Option (Name × Syntax)) := #[]
  let mut cur := input
  let mut curM := m
  repeat
    let link := link? curM
    spine := spine.push (cur, curM, link)
    match link with
    | some (_, child) =>
      cur := child
      curM ← matchRule child
    | none => break
  let mut result : Option Expr := none
  for i in [0:spine.size] do
    let k := spine.size - 1 - i
    let (node, nm, link) := spine[k]!
    let override := match link, result with
      | some (n, _), some r => some (n, r)
      | _, _ => none
    try
      result := some (← elabRule node expectedType? depth nm override)
    catch ex =>
      if k == 0 then throw ex
      let mut msg := ex.toMessageData
      for j' in [0:k] do
        let j := k - 1 - j'
        let some (n, _) := spine[j]!.2.2 | throw ex
        msg := m!"Type mismatch when filling in blank '{n}': {msg}"
      throwError msg
  let some r := result | throwError m!"Internal assertion failed: empty elaboration spine"
  return r

where
  /-- GOFIPS: the matched rule key and blank and binder contents of `stx`,
  as upstream computes them at the start of a rule node's elaboration. -/
  matchRule (stx : Syntax) : TermElabM (ExternalEquivalenceKey × List (Name × Syntax) × List (Name × Syntax)) := do
    match externalElabAttribute.getEntries (← getEnv) stx.getKind with
    | [] => throwError m!"Internal assertion failed: no elaborator found for external syntax of kind '{stx.getKind}'"
    | elab_fn :: _ => elab_fn.value stx none

  /-- GOFIPS: a rule a spine may pass through: an `.eager` target with no
  binder variable and no `fun`, `∀` or `let` anywhere in it, nor in the type
  of any of its metavariables. See the spine note above for why each
  condition is needed.

  `AbstractMVarsResult.expr` is the target closed over its `numMVars`
  metavariables by that many leading `fun`s (`openAbstractMVarsResult`
  peels them off again), so those are skipped, and their binder types, which
  are the metavariables' types, are checked instead.

  GOFIPS (Phase 1): and the spine blank `spine` must not sit under an
  `.mdata` node (an annotation, such as `no_index`). `ExprPattern.unify` does
  not descend into `.mdata`, so upstream never elaborates a blank there; the
  loop would elaborate it anyway, which could only change which error an
  already-broken DSL reports, but the condition keeps such a rule on
  upstream's path exactly. After `peel`, the metavariable at position `idx`
  of `p.expr.mvars` is the loose bound variable `numMVars - 1 - idx`
  (`abstractMVars` binds the first one outermost), and the body has no
  binder, so no index shifts. A spine blank not found among the
  metavariables is treated as unsafe. `Tests/DSLeanChains.lean` pins it. -/
  chainable (pat : ExprPattern) (spine : Name) : Bool :=
    match pat with
    | .eager p =>
      let hasBinder := fun (e : Expr) =>
        (e.find? (fun e => e.isLambda || e.isForall || e.isLet)).isSome
      let rec peel : Nat → Expr → Option Expr
        | 0, e => if hasBinder e then none else some e
        | n + 1, .lam _ t b _ => if hasBinder t then none else peel n b
        | _ + 1, _ => none
      let mvs : Array Expr := p.expr.mvars
      let spineIdx? := (List.range mvs.size).find? fun (idx : Nat) =>
        match mvs[idx]? with
        | some (Expr.mvar id) => p.varMap.get? id == some spine
        | _ => false
      let underMData := fun (body : Expr) =>
        match spineIdx? with
        | none => true
        | some idx =>
          let k := p.expr.numMVars - 1 - idx
          (body.find? fun e => match e with
            | .mdata _ b => b.hasLooseBVar k
            | _ => false).isSome
      p.binderVars.isEmpty && match peel p.expr.numMVars p.expr.expr with
        | some body => !underMData body
        | none => false
    | .postponed _ => false

  /-- Upstream's elaboration of one rule node, unchanged except (GOFIPS, see
  above) that the rule match `matched` is computed by the caller, so a spine
  node is matched once, and that `override` may supply one blank's value. -/
  elabRule (input : Syntax) (expectedType? : Option Expr) (depth : Nat)
      (matched : ExternalEquivalenceKey × List (Name × Syntax) × List (Name × Syntax))
      (override : Option (Name × Expr)) : TermElabM Expr := do
    match matched with
    | (key, blankContents, binderContents) =>
      let some e ← liftCommandElabM <| getExternalEquivalence key | throwError m!"Internal assertion failed: no external equivalence found for key '{key.name}'"

      unless e.isSurjective do
        throwError m!"Elaboration failed: external equivalence for syntax kind '{input.getKind}' is not surjective, cannot elaborate from external syntax to Lean expression"

      if !e.exprPattern.getVars.toList.isPerm (blankContents.map Prod.fst) then
        throwError m!"Internal assertion failed: variable names in external equivalence do not match provided values"

      let binderNames ← binderContents.mapM (fun ⟨n, stx⟩ => do
        match stx with
        | Lean.Syntax.ident _ name _ _ => return (n, name.toName)
        | _ => throwError m!"Internal assertion failed: binder syntax is not an identifier")
      if !e.exprPattern.getBinderVars.toList.isPerm (binderNames.map Prod.fst) then
        throwError m!"Internal assertion failed: binder names in external equivalence do not match provided binders"

      let binderNameCont := fun (n : Name) => match binderNames.find? (fun (bn, _) => bn == n) with
        | some (_, name) => return name
        | none => throwError m!"Unification failed: no value provided for binder blank '{n}'"
      let out ← instantiateMVars (← e.exprPattern.unify expectedType? (blankCont depth blankContents override) binderNameCont)
      synthTCMVarsIn out

  -- GOFIPS: `override` added: the spine blank's value, already elaborated by
  -- the loop above. It is returned as is, and the caller's `unify` checks it
  -- against the blank exactly as it checks a value upstream's recursion
  -- returns. There is no fallback path. See the spine note above.
  blankCont (depth : Nat) (blankContents : List (Name × Syntax)) (override : Option (Name × Expr)) (name : Name) (expectedType? : Option Expr) : TermElabM Expr := do
    -- logInfo m!"blankCont: expected type is {expectedType?}, looking for blank '{name}'"
    if let some (n, e) := override then
      if n == name then return e
    match blankContents.find? (fun (n, _) => n == name) with
    | some (_, stx) => elabExternal cat stx expectedType? (depth + 1)
    | none => throwError m!"Unification failed: no value provided for blank '{name}'"


/-- Process (parse and elaborate) an input string according to the external syntax category `cat`. -/
def fromExternal' (cat : Name) (input : String) (expectedType? : Option Expr := none) : TermElabM Expr := do
  let stx ← liftCommandElabM <| parseExternalWithNamespace cat input
  elabExternal cat stx expectedType?

-- TODO: how do I make these terms instead?
elab "fromExternal" cat:ident input:str : term => do
  let cat := cat.getId
  let input := input.raw.isStrLit?.get!
  let out ← fromExternal' cat input
  return out
