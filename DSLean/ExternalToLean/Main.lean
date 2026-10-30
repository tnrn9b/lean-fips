/- Main algorithm for external syntax -> Lean (`parseExternal` and `elabExternal`) -/
import DSLean.ExternalToLean.Elaboration
import DSLean.ExternalToLean.Parsing

open Lean Meta Tactic Elab Term Expr Command Qq



/-- Set up an external parser category for a DSL with this name, and add some default elaborators that are a part of every DSL. -/
-- GOFIPS: `identCastFn` threaded through; see `declareDefaultElaborators`.
def initializeExternalCategory (cat : TSyntax `ident) (checkInjective? : Bool) (checkSujective? : Bool) (castFn : Option Expr) (identCastFn : Option Expr := none) : CommandElabM Unit := do
  elabCommand (← `(declare_syntax_cat $cat))

  declareDefaultElaborators cat checkInjective? checkSujective? castFn identCastFn



/-- Set up parsing/elaboration rules for a specific external syntax pattern. -/
def declareExternal (cat : Name) (patterns : Array (TSyntax `stx)) (target : TSyntax `term) (checkInjective? : Bool) (checkSujective? : Bool) (options : ExternalEquivalenceOptions) : CommandElabM Unit := do
  let ⟨k, variableNames, binderNames⟩ ← declareExternalSyntax cat patterns options -- Look through the external pattern, gather all the necessary variables, and declare a syntax node that parses that pattern

  let targetPat ← liftTermElabM <| target.toPattern none variableNames.toArray binderNames.toArray checkInjective? checkSujective? -- Make an ExprPattern from the target expression. This checks to make sure the variable names line up with those in the syntax patterns.

  addExternalEquivalence k cat k targetPat patterns checkInjective? checkSujective? options.priority -- Add information about this equivalence to the environment

  declareExternalElaborator k cat patterns ⟨k⟩ -- Declare an elaborator for this external syntax
  pure ()

/-- Parse an input string according to the external syntax category `cat`, returning the corresponding `Syntax` object. Additionally makes sure there's no extra stuff hanging out at the end. TODO: ascii character byte vs character length (`runParserCategory`) -/
def parseExternal (cat : Name) (input : String) : CommandElabM Syntax := do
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

Upstream decoded with `String.toNat?`, which reads decimal digits only, so
every hex, binary or `0o` literal elaborated to "malformed num syntax". Lean's
own `Syntax.decodeNatLitVal?` reads all four prefixed bases, and is used for
the value, but it differs from Go in two places this pass covers first:

* **Legacy octal.** Go reads a literal with a leading `0`, more than one
  character and no base letter as octal (`017` is 15); Lean reads it as
  decimal (17). Such a literal is decoded here as octal, and one containing
  `8` or `9` is refused, since it is not a Go literal at all.
* **`_` placement.** Go admits `_` only between two digits or between a base
  prefix and the first digit. Lean also admits `1__0` and a trailing `_`;
  those are refused here.

A digit outside the literal's base is refused too. `0` alone is decimal. -/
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
  if legacy then return n
  match Lean.Syntax.decodeNatLitVal? val with
  | some m => return m
  | none => fail "not a numeral Lean's decoder reads"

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
  if input.getKind == (externalIdentKind (mkIdent cat)) then
    if let some e ← liftCommandElabM <| getExternalEquivalence ⟨externalIdentKind (mkIdent cat)⟩ then
      if let some identCastFn := e.postprocess then
        match input.getArg 0 with
        | .ident _ _ name _ => return mkApp identCastFn (mkStrLit name.toString)
        | _ => throwError m!"Internal assertion failed: malformed ident syntax"

  if input.getKind == (externalNumKind (mkIdent cat)) then -- Hack: `num`s are processed separately since atoms don't play nice with numbers, so just manually translate them to `Nat`s
    match input.getArg 0 with
    | .node _ `num contents =>
      match contents.toList with
      | .atom _ val :: _ =>
        -- GOFIPS: `decodeGoIntLit` (above) instead of upstream's
        -- `val.toNat?`, which read decimal digits only and so sent every hex,
        -- binary and `0o` literal to "malformed num syntax", and read the
        -- legacy-octal `017` as 17. A spelling that is not a Go integer
        -- literal (`08`, `1__0`) is refused with the reason, not decoded.
        match decodeGoIntLit val with
        | .error why => throwError why
        | .ok n =>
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

  -- GOFIPS: a chain of nodes of ONE kind is elaborated bottom-up in a loop,
  -- not by one level of recursion per link, so elaboration depth does not
  -- grow with the chain's length. Upstream recursed into every blank at
  -- `depth + 1`; a statement list is a left-nested chain of sequencing nodes
  -- (`a ";" b`), so a body of more than about 1,000 statements reached the
  -- cap of 1000 below and was refused as "an infinite loop in the
  -- specification" though nothing loops (measured: 1,600 statements refused).
  --
  -- The SPINE is `input`, then its unique blank of the same syntax kind,
  -- then that node's, and so on. It is followed only through a node with
  -- exactly one same-kind blank. The innermost node is elaborated first, as
  -- upstream would, and each node above it reuses the result for that blank
  -- instead of recursing (`override` in `blankCont`); every other blank is
  -- elaborated exactly as upstream does, at `depth + 1`. Each spine node is
  -- elaborated at this call's `depth` and with this call's expected type: the
  -- nodes share a kind and so share a rule. If the type the parent's pattern
  -- then asks of the reused result does not match it (`isDefEq`), the blank
  -- is elaborated by plain recursion instead, so the result is upstream's in
  -- every case. A chain of one node takes upstream's path unchanged. The cap
  -- stays 1000 and still stops a specification that really loops. See
  -- NOTES.md.
  let mut spine : Array (Syntax × Option (Name × Syntax)) := #[]
  let mut cur := input
  repeat
    let link ← sameKindBlank? cur
    spine := spine.push (cur, link)
    match link with
    | some (_, child) => cur := child
    | none => break
  if spine.size ≤ 1 then
    return ← elabRule input expectedType? depth none
  let mut result : Option Expr := none
  for (node, link) in spine.reverse do
    let override := match link, result with
      | some (n, child), some r => some (n, child, r)
      | _, _ => none
    result := some (← elabRule node expectedType? depth override)
  let some r := result | throwError m!"Internal assertion failed: empty elaboration spine"
  return r

where
  /-- GOFIPS: the unique blank of `stx` whose syntax has `stx`'s own kind, if
  there is exactly one. -/
  sameKindBlank? (stx : Syntax) : TermElabM (Option (Name × Syntax)) := do
    match externalElabAttribute.getEntries (← getEnv) stx.getKind with
    | [] => return none
    | elab_fn :: _ =>
      let (_, blankContents, _) ← elab_fn.value stx none
      match blankContents.filter (fun (_, c) => c.getKind == stx.getKind) with
      | [b] => return some b
      | _ => return none

  /-- Upstream's elaboration of one rule node, unchanged except that
  `override` (GOFIPS, see above) may supply one blank's elaborated value. -/
  elabRule (input : Syntax) (expectedType? : Option Expr) (depth : Nat)
      (override : Option (Name × Syntax × Expr)) : TermElabM Expr := do
    match externalElabAttribute.getEntries (← getEnv) input.getKind with
    | [] => throwError m!"Internal assertion failed: no elaborator found for external syntax of kind '{input.getKind}'"
    | elab_fn :: _ =>
      let (key, blankContents, binderContents) ← elab_fn.value input none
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

  -- GOFIPS: `override` added; see the spine note above.
  blankCont (depth : Nat) (blankContents : List (Name × Syntax)) (override : Option (Name × Syntax × Expr)) (name : Name) (expectedType? : Option Expr) : TermElabM Expr := do
    -- logInfo m!"blankCont: expected type is {expectedType?}, looking for blank '{name}'"
    if let some (n, child, e) := override then
      if n == name then
        let fits ← match expectedType? with
          | some t => isDefEq (← inferType e) t
          | none => pure true
        if fits then return e
        return ← elabExternal cat child expectedType? (depth + 1)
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
