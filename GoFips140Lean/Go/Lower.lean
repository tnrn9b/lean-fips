/-
  Go/Lower.lean — the translation from the surface tree (`Go/Surface.lean`)
  onto the evaluated forms (`Go/Syntax.lean`).

  The grammar parses Go text into the surface tree; `lower` turns that tree
  into the `GoStmt`/`GoExpr` that `Go/Semantics.lean` evaluates. It is on the
  derivation path, so it is trusted: each derived `<prefix>Ast` is
  `Go.lowered <prefix>Surface _`, and the `<prefix>_lower_eq` theorems in
  `Fips140/SubtleLower.lean` pin its effect on every function proved today.

  **It refuses rather than approximates.** Every surface form it does not map
  exactly onto an evaluated constructor yields a `Refusal` naming the surface
  constructor (`construct`) and what was wanted (`detail`). There is no
  catch-all and no default: a form the evaluated tree cannot express is never
  turned into a near neighbour. One construct name is not a constructor:
  the builders' refusal `Surface.rejectStmt` (an empty `define`) is reported
  as `"rejectStmt"`, so that it is never counted as a `define`.

  **Recognised by name.** `len`, `min` and the seven basic type names are
  ordinary identifiers in the surface tree, called like any function, as
  go/parser reads them. `lower` recognises them by identifier and arity:
  `len(e)` → `.len`, `min(a, b)` → `.min2`, and `T(e)` for one of the seven
  types → `.conv`. Any other call is refused. So a grammar that produces calls
  generically needs no change here.

  The recursion is structural (one function per nested list), so `lower`
  reduces in the kernel: `decide` and `rfl` evaluate it.
-/
import GoFips140Lean.Go.Syntax
import GoFips140Lean.Go.Surface

namespace Go

/-- Why `lower` refused: the surface constructor (`construct`, e.g. `"call"`)
    and what the translation wanted instead (`detail`). -/
structure Refusal where
  construct : String
  detail : String
  deriving DecidableEq, Repr

namespace Lower

open Surface

/-- One of the seven basic type names of today's fragment. -/
def basicType? : String → Option GoType
  | "byte" => some .byte
  | "uint8" => some .uint8
  | "uint32" => some .uint32
  | "uint64" => some .uint64
  | "int32" => some .int32
  | "int64" => some .int64
  | "int" => some .int
  | _ => none

/-- A binary operator, by Go's spelling. `/`, `%`, `&&` and `||` are absent:
    `GoBinOp` has none of them. -/
def binOp? : String → Option GoBinOp
  | "^" => some .xor
  | "&" => some .and
  | "|" => some .or
  | "&^" => some .andNot
  | "+" => some .add
  | "-" => some .sub
  | "*" => some .mul
  | "<<" => some .shl
  | ">>" => some .shr
  | "==" => some .eq
  | "!=" => some .ne
  | "<" => some .lt
  | "<=" => some .le
  | ">" => some .gt
  | ">=" => some .ge
  | _ => none

/-- A compound-assignment operator, by Go's spelling (`"|="`, ...). Go has no
    compound comparison, so only the nine arithmetic and bitwise ones map. -/
def compoundOp? : String → Option GoBinOp
  | "|=" => some .or
  | "^=" => some .xor
  | "&=" => some .and
  | "&^=" => some .andNot
  | "+=" => some .add
  | "-=" => some .sub
  | "*=" => some .mul
  | "<<=" => some .shl
  | ">>=" => some .shr
  | _ => none

/-- Refuse, naming the surface constructor. -/
def refuse {α : Type} (construct detail : String) : Except Refusal α :=
  .error { construct, detail }

/-- A `var x T` type: one of the seven basic types. -/
def varType : SType → Except Refusal GoType
  | .basic n =>
      match basicType? n with
      | some t => .ok t
      | none => refuse "varDecl" s!"type {n} (want one of the seven basic types)"
  | _ => refuse "varDecl" "type (want one of the seven basic types)"

mutual

/-- An expression. -/
def expr : SExpr → Except Refusal GoExpr
  | .lit n => .ok (.lit n)
  | .ident x =>
      if x == "_" then refuse "ident" "the blank identifier as a value"
      else .ok (.var x)
  | .unop op e =>
      match op with
      | "^" => return .bnot (← expr e)
      | "-" => return .neg (← expr e)
      | _ => refuse "unop" s!"operator {op}"
  | .binop op l r =>
      match binOp? op with
      | some o => return .bin o (← expr l) (← expr r)
      | none => refuse "binop" s!"operator {op}"
  | .index s i => return .index (← expr s) (← expr i)
  | .call f args => do
      let as ← exprs args
      match f, as with
      | .ident "len", [a] => return .len a
      | .ident "min", [a, b] => return .min2 a b
      | .ident n, [a] =>
          match basicType? n with
          | some t => return .conv t a
          | none => refuse "call" s!"call of {n} (want len, min or a conversion)"
      | _, _ => refuse "call" "callee or arity (want len(e), min(a, b) or T(e))"
  | .sel _ f => refuse "sel" s!"selector .{f}"
  | .composite _ _ => refuse "composite" "composite literal"
  | .addrOf _ => refuse "addrOf" "address-of"
  | .typeExpr _ => refuse "typeExpr" "type in expression position"
  | .deref _ => refuse "deref" "dereference (the evaluated tree has no pointers)"

/-- A list of expressions, each translated. -/
def exprs : List SExpr → Except Refusal (List GoExpr)
  | [] => .ok []
  | e :: es => return (← expr e) :: (← exprs es)

end

mutual

/-- A statement. Each surface statement becomes exactly one evaluated one. -/
def stmt : SStmt → Except Refusal GoStmt
  | .varDecl x t =>
      if x == "_" then refuse "varDecl" "the blank identifier as a var name"
      else return .varDecl x (← varType t)
  | .define [x] [e] =>
      if x == "_" then refuse "define" "the blank identifier as the only name (no new variable)"
      else return .define x (← expr e)
  -- `Surface.rejectStmt`, the builders' refusal: an empty `define`, which no
  -- Go text spells (go/parser requires a name left of `:=`). Named apart
  -- from `define` so that a table of refusals does not count it as one. The
  -- tree does not record which builder refused, so the detail lists them.
  | .varSpec _ _ _ => refuse "varSpec"
      "a var declaration other than `var x T` (several names, or initial values)"
  | .define [] [] => refuse "rejectStmt"
      "a statement the grammar's builders refused: a `for` header that is not the counted loop, an expression statement that is not a call, a `:=` name that is not an identifier, or a `var` type that is not a basic type name"
  | .define _ _ => refuse "define" "one name and one value"
  | .assign [.ident x] [e] =>
      if x == "_" then
        refuse "assign" "assignment to the blank identifier (the evaluated tree has no discard)"
      else return .assign x (← expr e)
  | .assign [.index s i] [e] => return .assignIdx (← expr s) (← expr i) (← expr e)
  | .assign _ _ => refuse "assign" "one target (a name or x[i]) and one value"
  | .compound op (.ident x) e =>
      match compoundOp? op with
      | some o => return .compound o x (← expr e)
      | none => refuse "compound" s!"operator {op}"
  | .compound _ _ _ => refuse "compound" "target (want a name)"
  | .incDec _ _ => refuse "incDec" "increment or decrement statement"
  | .exprStmt _ => refuse "exprStmt" "expression statement"
  | .ifReturn c [e] => return .ifReturn (← expr c) (← expr e)
  | .ifReturn _ _ => refuse "ifReturn" "one result"
  | .ifPanic c msg => return .ifPanic (← expr c) msg
  | .forCount i bound body =>
      if i == "_" then refuse "forCount" "the blank identifier as the loop counter"
      else return .forCount i (← expr bound) (← stmts body)
  | .ret [] => .ok .retVoid
  | .ret [e] => return .ret (← expr e)
  | .ret _ => refuse "ret" "at most one result"

/-- A statement list, each translated. -/
def stmts : List SStmt → Except Refusal (List GoStmt)
  | [] => .ok []
  | s :: ss => return (← stmt s) :: (← stmts ss)

end

end Lower

/-- Translate a surface statement list onto the evaluated forms, or refuse. -/
def lower (s : List Surface.SStmt) : Except Refusal (List GoStmt) :=
  Lower.stmts s

/-- The value of `lower s` when it succeeds. The proof is `by decide` at each
    use: a refused translation fails there, at elaboration. -/
def lowered (s : List Surface.SStmt) (h : (lower s).isOk = true) : List GoStmt :=
  match hl : lower s with
  | .ok v => v
  | .error _ => absurd h (by rw [hl]; simp [Except.isOk, Except.toBool])

end Go
