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
import GoFips140Lean.Go.Analysis
import GoFips140Lean.Go.Program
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

/-! ## Whole functions

  `lower` translates a statement list knowing nothing about the names in it.
  `lowerFn` translates a signature and its body together, so it knows each
  name's type: a parameter's from the signature, a `var x T`'s from the
  declaration, each resolved against the package's type table. The types
  choose the evaluated form where the surface tree has one spelling for
  several meanings:

  * `x[i]` is `load (idx (deref x) i)` when `x : *[n]T` (Go indexes through
    the pointer implicitly), `load (idx x i)` for a local `[n]T`, and the
    slice `index x i` for a slice; `x[i] = e` is the matching `store`, or
    `assignIdx` for a slice. Any other type is refused.
  * `&x` is `addr (var x)`; `&e.f` is `addr (fld (deref e) f)` for
    `e : *S`, and `addr (fld e f)` for a local struct.
  * `T(e)` for a named integer type is the conversion to `T`'s underlying
    type: the evaluator's values carry no type names. `(*T)(e)`, a pointer
    conversion, is `e` itself when `e` points to a value of `T`'s underlying
    type, which is when Go converts without changing anything; otherwise it is
    refused. The comparison is between resolved `GoType`s, which erase the
    names of nested types, so it is weaker than Go's rule (Go also compares
    the names inside the underlying types, e.g. of an array's element type).
    It admits no conversion that changes a value: the evaluator's values carry
    no type names either.
  * `x, y = bits.F(…)` is `tuple`, with `_` as `none`.
  * `f(args)` as a statement is `call "f"`, and `r.M(args)` with `r : *S` is
    `call "S.M"` with `r` first, the receiver being the first parameter of a
    method (`Go/Program.lean`).
  * A bare untyped constant takes the type of where it goes, as Go converts
    it implicitly: `out1[1] = 0xffffffff00000000` on `out1 : *[4]uint64`
    stores `conv uint64 (lit …)`, a constant argument is converted to its
    parameter's type (from the package's signature table), a constant
    result to the result type, and `x := 5` gets Go's default type `int`.
    The evaluator gives a bare constant no value of its own; only a sibling
    operand or a conversion types it.

  Names are checked too: an identifier that is neither a parameter nor a
  local declared before it is a package-level name (a named constant, a
  table), which is refused.

  For pointers and addresses it refuses what the evaluator would refuse,
  rather than emit it: a pointer stored in a variable or returned from a
  local's address, a pointer or slice `var` (no `nil`), and a body that takes
  the address of a name it declares twice (`addrShadowFree`, a defensive
  check the evaluator makes too; see Go/Analysis.lean). It also
  refuses loops, a user call in expression position, `bits.F` outside a tuple
  assignment, several results, and any type the table does not hold. It
  refuses a constant out of range for its type where it gives the constant
  that type: a store, `:=`, a call argument and a result. A constant operand
  of an operator is left to the evaluator, which refuses it when out of
  range, as it does an operand of the wrong type or an index out of
  bounds.

  Like `lower`, it recurses structurally, so `decide` and `rfl` evaluate
  it in the kernel. -/

/-- A package's type names, each with the type it denotes. A defined type
    `type T U` and an alias `type T = U` both resolve to `U`'s type: the
    evaluator's values carry no type names, so the distinction is not needed
    after translation. -/
abbrev TypeTable := List (String × GoType)

/-- A package's functions, each keyed as `Program` keys it (`"p256Mul"`,
    `"P256Element.Add"`), with its parameter types, the receiver first. A
    call needs them for one thing: an untyped constant argument takes the
    type of its parameter, as in fiat's `p256CmovznzU64(&x9, p256Uint1(x8),
    uint64(0x0), 0xffffffffffffffff)`. -/
abbrev SigTable := List (String × List GoType)

namespace Lower

open Surface

/-- One of the seven basic types: the targets of a named integer conversion. -/
def isIntType : GoType → Bool
  | .byte | .uint8 | .uint32 | .uint64 | .int32 | .int64 | .int => true
  | _ => false

/-- The refusal for a type name that is neither basic nor declared. -/
def unknownType {α : Type} : Option String → String → Except Refusal α
  | none, n => refuse "named" s!"type {n} (not in the package's type table)"
  | some p, n => refuse "named" s!"type {p}.{n} (from another package, not in the type table)"

mutual

/-- A surface type, resolved against a type table. -/
def resolve (tt : TypeTable) : SType → Except Refusal GoType
  | .basic n =>
      match basicType? n with
      | some t => .ok t
      | none => refuse "basic" s!"type {n} (want one of the seven basic types)"
  | .named p n =>
      match p, basicType? n with
      | none, some t => .ok t
      | none, none =>
          match tt.lookup n with
          | some t => .ok t
          | none => unknownType none n
      | some q, _ => unknownType (some q) n
  | .array k t => return .array k (← resolve tt t)
  | .ptr t => return .ptr (← resolve tt t)
  | .slice t => return .slice (← resolve tt t)
  | .generic _ _ => refuse "generic" "an instantiated generic type"
  | .strct fs => return .strct (← resolveFields tt fs)
termination_by structural t => t

/-- A struct's fields, each type resolved. -/
def resolveFields (tt : TypeTable) : List (String × SType) → Except Refusal (List (String × GoType))
  | [] => .ok []
  | (f, t) :: rest => return (f, ← resolve tt t) :: (← resolveFields tt rest)
termination_by structural fs => fs

end

/-- The type a declaration list gives the name `n`, unresolved. -/
def declOf : List STypeDecl → String → Option SType
  | [], _ => none
  | .defn m t :: ds, n | .alias m t :: ds, n => if m == n then some t else declOf ds n

mutual

/-- A surface type, resolved against a package's declarations, which may
    refer to one another in any order. `k` bounds the work, so a cyclic
    declaration is refused instead of looping. -/
def resolveDecl (ds : List STypeDecl) : Nat → SType → Except Refusal GoType
  | 0, _ => refuse "named" "type declarations nested deeper than the bound (a cycle?)"
  | _ + 1, .basic n =>
      match basicType? n with
      | some t => .ok t
      | none => refuse "basic" s!"type {n} (want one of the seven basic types)"
  | k + 1, .named p n =>
      match p, basicType? n with
      | none, some t => .ok t
      | none, none =>
          match declOf ds n with
          | some t => resolveDecl ds k t
          | none => unknownType none n
      | some q, _ => unknownType (some q) n
  | k + 1, .array m t => return .array m (← resolveDecl ds k t)
  | k + 1, .ptr t => return .ptr (← resolveDecl ds k t)
  | k + 1, .slice t => return .slice (← resolveDecl ds k t)
  | _ + 1, .generic _ _ => refuse "generic" "an instantiated generic type"
  | k + 1, .strct fs => return .strct (← resolveDeclFields ds k fs)
termination_by structural k _ => k

/-- A struct's fields, resolved against the declarations. -/
def resolveDeclFields (ds : List STypeDecl) :
    Nat → List (String × SType) → Except Refusal (List (String × GoType))
  | _, [] => .ok []
  | 0, _ :: _ => refuse "named" "type declarations nested deeper than the bound (a cycle?)"
  | k + 1, (f, t) :: rest =>
      return (f, ← resolveDecl ds k t) :: (← resolveDeclFields ds k rest)
termination_by structural k _ => k

end

/-- The bound on `resolveDecl`'s work: ample for any package's declarations
    (fiat's deepest is a struct of a named array of `uint64`, four steps). -/
def typeFuel : Nat := 256

/-- The table for a declaration list from position `ds` on, each name with
    its resolved type. `all` is the whole list, which names may refer to. -/
def typeTableFrom (all : List STypeDecl) : List STypeDecl → Except Refusal TypeTable
  | [] => .ok []
  | d :: ds => do
      let (c, n, t) := match d with
        | .defn n t => ("defn", n, t)
        | .alias n t => ("alias", n, t)
      if (declOf ds n).isSome then refuse c s!"type {n} declared more than once"
      else return (n, ← resolveDecl all typeFuel t) :: (← typeTableFrom all ds)

/-- The names in scope in a function body: the parameters, each with its
    surface type, and the locals declared so far, each with its declared
    surface type or `none` for a `:=` local, whose type is not inferred; the
    most recent local first.

    The body is one block (`lowerFn` refuses loops, and the guard forms hold
    no declarations), so in Go no local may redeclare a parameter, and
    `fstmt` refuses one that does. So a name is looked up among the few
    parameters first, and no lookup depends on the order of the two lists.
    Every lookup costs a scan when `decide` evaluates the translation in the
    kernel, which is why the parameters, read throughout a fiat body, are
    kept apart from its thousand-odd locals. -/
structure Scope where
  params : List (String × SType)
  locals : List (String × Option SType)

/-- The declared type of `x` (`some none` for a `:=` local), or `none` when
    `x` is not in scope. -/
def Scope.find (sc : Scope) (x : String) : Option (Option SType) :=
  match sc.params.lookup x with
  | some t => some (some t)
  | none => sc.locals.lookup x

/-- Is `x` in scope? -/
def Scope.has (sc : Scope) (x : String) : Bool := (sc.find x).isSome

/-- The scope with the local `x` declared. -/
def Scope.declare (sc : Scope) (x : String) (t : Option SType) : Scope :=
  { sc with locals := (x, t) :: sc.locals }

/-- The resolved type of the name `x`, when it is in scope with a declared
    type that resolves. -/
def nameType (tt : TypeTable) (sc : Scope) (x : String) : Option GoType :=
  match sc.find x with
  | some (some t) =>
      match resolve tt t with
      | .ok g => some g
      | .error _ => none
  | _ => none

/-- Is the name a type: basic, or in the table? -/
def isTypeName (tt : TypeTable) (n : String) : Bool :=
  (basicType? n).isSome || (tt.lookup n).isSome

/-- May a parameter or a local be called `x`? Not `_`, not a type name and
    not `bits`, and for a local not a parameter's name. A local named like a
    type or like the `bits` package would shadow it, which Go allows; it is
    refused instead, so that a conversion `T(e)` and a call `bits.F(…)` are
    recognised without a scan of the scope. -/
def nameOk (tt : TypeTable) (sc : Scope) (construct x : String) : Except Refusal Unit :=
  if x == "_" then refuse construct "the blank identifier as a declared name"
  else if isTypeName tt x || x == "bits" then
    refuse construct s!"a name, {x}, that shadows a type or the bits package"
  else if (sc.params.lookup x).isSome then
    refuse construct s!"a local, {x}, that redeclares a parameter"
  else .ok ()

/-- The type a pointer-valued surface expression points to, for the forms
    a pointer conversion takes: `&x`, `&e.f` and a pointer-typed name. -/
def pointee (tt : TypeTable) (sc : Scope) : SExpr → Option GoType
  | .addrOf (.ident x) => nameType tt sc x
  | .addrOf (.sel (.ident e) f) =>
      match nameType tt sc e with
      | some (.ptr (.strct fs)) | some (.strct fs) => fs.lookup f
      | _ => none
  | .ident x =>
      match nameType tt sc x with
      | some (.ptr t) => some t
      | _ => none
  | _ => none

/-- The pointer conversion `(*T)(a)`, where `T` resolves to `t` and `s` is
    the surface argument: `a` itself when `s` points to a `t`. -/
def ptrConv (tt : TypeTable) (sc : Scope) (name : String) (t : GoType) (s : SExpr)
    (a : GoExpr) : Except Refusal GoExpr :=
  if pointee tt sc s == some t then .ok a
  else refuse "call" s!"pointer conversion to *{name} from a pointer to a different underlying type"

/-- The conversion `n(a)` for a type name `n`: to the underlying integer type. -/
def namedConv (tt : TypeTable) (n : String) (a : GoExpr) : Except Refusal GoExpr :=
  match basicType? n, tt.lookup n with
  | some t, _ => .ok (.conv t a)
  | none, some t =>
      if isIntType t then .ok (.conv t a)
      else refuse "call" s!"conversion to {n} (want an integer type)"
  | none, none => refuse "call" s!"call of {n} in expression position (a call's result is not lowered; want it as a statement)"

mutual

/-- An expression of a function body in scope `sc`. -/
def fexpr (tt : TypeTable) (sc : Scope) : SExpr → Except Refusal GoExpr
  | .lit n => .ok (.lit n)
  | .ident x =>
      if x == "_" then refuse "ident" "the blank identifier as a value"
      else if sc.has x then .ok (.var x)
      else refuse "ident" s!"{x} is not a parameter or a local (a package-level name, such as a named constant, is not lowered)"
  | .unop op e =>
      match op with
      | "^" => return .bnot (← fexpr tt sc e)
      | "-" => return .neg (← fexpr tt sc e)
      | _ => refuse "unop" s!"operator {op}"
  | .binop op l r =>
      match binOp? op with
      | some o => return .bin o (← fexpr tt sc l) (← fexpr tt sc r)
      | none => refuse "binop" s!"operator {op}"
  | .index s i => do
      let i' ← fexpr tt sc i
      match s with
      | .ident x =>
          match nameType tt sc x with
          | some (.ptr (.array _ _)) => return .load (.idx (.deref (.var x)) i')
          | some (.array _ _) => return .load (.idx (.var x) i')
          | some (.slice _) => return .index (.var x) i'
          | _ => refuse "index" s!"index of {x} (want a pointer to an array, an array or a slice)"
      | _ => refuse "index" "indexed operand (want a name)"
  | .call f args => do
      let as ← fexprs tt sc args
      match f, as, args with
      | .ident "len", [a], _ => return .len a
      | .ident "min", [a, b], _ => return .min2 a b
      -- No local is named like a type (`nameOk`), so a type name here is
      -- the type.
      | .ident n, [a], _ => namedConv tt n a
      | .deref (.ident n), [a], [s] =>
          match tt.lookup n with
          | some t => ptrConv tt sc n t s a
          | none => refuse "call" s!"call through *{n} (want a pointer conversion to a declared type)"
      | .typeExpr (.ptr t), [a], [s] => do
          let g ← resolve tt t
          if pointee tt sc s == some g then return a
          else refuse "call" "pointer conversion from a pointer to a different underlying type"
      | .sel (.ident "bits") F, _, _ =>
          refuse "call" s!"bits.{F} in expression position (want `x, y = bits.{F}(…)`)"
      | .ident n, _, _ =>
          refuse "call" s!"call of {n} in expression position (a call's result is not lowered; want it as a statement)"
      | _, _, _ => refuse "call" "callee (want a conversion, len or min; a call is lowered only as a statement)"
  | .sel _ f => refuse "sel" s!"selector .{f} as a value (only `&e.{f}` is lowered)"
  | .addrOf e =>
      match e with
      | .ident x =>
          if sc.has x then .ok (.addr (.var x))
          else refuse "addrOf" s!"address of {x}, which is not a parameter or a local"
      | .sel (.ident r) f =>
          match nameType tt sc r with
          | some (.ptr (.strct fs)) =>
              if (fs.lookup f).isSome then .ok (.addr (.fld (.deref (.var r)) f))
              else refuse "addrOf" s!"address of {r}.{f}, which is not a field"
          | some (.strct fs) =>
              if (fs.lookup f).isSome then .ok (.addr (.fld (.var r) f))
              else refuse "addrOf" s!"address of {r}.{f}, which is not a field"
          | _ => refuse "addrOf" s!"address of {r}.{f} (want {r} a struct or a pointer to one)"
      | _ => refuse "addrOf" "address of (want &x or &e.f)"
  | .composite _ _ => refuse "composite" "composite literal"
  | .typeExpr _ => refuse "typeExpr" "type in expression position"
  | .deref _ => refuse "deref" "dereference as a value (only a store through *p is lowered)"
termination_by structural e => e

/-- A list of expressions, each translated in scope `sc`. -/
def fexprs (tt : TypeTable) (sc : Scope) : List SExpr → Except Refusal (List GoExpr)
  | [] => .ok []
  | e :: es => return (← fexpr tt sc e) :: (← fexprs tt sc es)
termination_by structural es => es

end

/-- Does the translated expression evaluate to a pointer? The evaluator
    refuses one as the value of `define`, `assign` and `store`. -/
def ptrValued (tt : TypeTable) (sc : Scope) : GoExpr → Bool
  | .addr _ => true
  | .var x =>
      match nameType tt sc x with
      | some (.ptr _) => true
      | _ => false
  | _ => false

/-- Is the place rooted at a local of the current frame, rather than reached
    through a pointer? -/
def placeLocal : GoPlace → Bool
  | .var _ => true
  | .idx p _ => placeLocal p
  | .fld p _ => placeLocal p
  | .deref _ => false

mutual

/-- Does the type have a zero value in the evaluator? A pointer or a slice,
    anywhere in it, does not: their zero value is `nil`. -/
def zeroable : GoType → Bool
  | .ptr _ | .slice _ => false
  | .array _ t => zeroable t
  | .strct fs => zeroableFields fs
  | _ => true
termination_by structural t => t

/-- `zeroable` over a struct's fields. -/
def zeroableFields : List (String × GoType) → Bool
  | [] => true
  | (_, t) :: rest => zeroable t && zeroableFields rest
termination_by structural fs => fs

end

/-- The value of an assignment: refused when it is a pointer. -/
def fvalue (tt : TypeTable) (sc : Scope) (construct : String) (e : SExpr) :
    Except Refusal GoExpr := do
  let g ← fexpr tt sc e
  if ptrValued tt sc g then refuse construct "a pointer as the value (no pointer is held in a variable)"
  else return g

/-- The location an assignment target names, with its type when known, by
    the target's type: a local (refused for a name of pointer type, which is
    never assigned; its type is unknown for a `:=` local), an element through
    a pointer to an array or of a local array, or the target of a pointer. A
    slice element is not a location; see `fstmt`. -/
def target (tt : TypeTable) (sc : Scope) : SExpr → Except Refusal (GoPlace × Option GoType)
  | .ident x =>
      if !sc.has x then refuse "assign" s!"{x} is not a parameter or a local"
      else match nameType tt sc x with
        | some (.ptr _) => refuse "assign" s!"assignment to the pointer {x}"
        | t => .ok (.var x, t)
  | .index (.ident x) i => do
      let i' ← fexpr tt sc i
      match nameType tt sc x with
      | some (.ptr (.array _ t)) => return (.idx (.deref (.var x)) i', some t)
      | some (.array _ t) => return (.idx (.var x) i', some t)
      | _ => refuse "assign" s!"element of {x} (want a pointer to an array or an array)"
  | .deref (.ident p) =>
      match nameType tt sc p with
      | some (.ptr t) => .ok (.deref (.var p), some t)
      | _ => refuse "assign" s!"store through {p}, which is not a pointer"
  | _ => refuse "assign" "target (want a name, x[i] or *p)"

/-- A tuple target: `_` is `none`. -/
def tupleTarget (tt : TypeTable) (sc : Scope) : SExpr → Except Refusal (Option GoPlace)
  | .ident "_" => .ok none
  | e => return some (← target tt sc e).1

/-- Is the translated expression a bare untyped constant? -/
def isLit : GoExpr → Bool
  | .lit _ => true
  | _ => false

/-- Is the constant `n` representable in the integer type `t`? The bounds
    of the evaluator's `coerceLit`, which Go applies at compile time. -/
def litFits (t : GoType) (n : Nat) : Bool :=
  match t with
  | .byte | .uint8 => n < 2 ^ 8
  | .uint32 => n < 2 ^ 32
  | .uint64 => n < 2 ^ 64
  | .int32 => n < 2 ^ 31
  | .int64 | .int => n < 2 ^ 63
  | _ => false

/-- A value given the type `t` of where it goes: a bare untyped constant is
    converted to `t`, as Go converts it implicitly, since the evaluator gives
    a bare constant no value of its own (only a sibling operand or a
    conversion types it). A constant out of range for `t` is refused, as Go
    refuses it at compile time. Any other value is unchanged. -/
def typedLit (construct : String) (t : GoType) (g : GoExpr) : Except Refusal GoExpr :=
  match g with
  | .lit n =>
      if !isIntType t then
        refuse construct "an untyped constant where a value of a non-integer type is wanted"
      else if litFits t n then .ok (.conv t g)
      else refuse construct s!"the constant {n} is out of range for its type"
  | _ => .ok g

/-- `typedLit` where the type may be unknown; a bare constant then refuses. -/
def typedLitOpt (construct : String) : Option GoType → GoExpr → Except Refusal GoExpr
  | some t, g => typedLit construct t g
  | none, g =>
      if isLit g then refuse construct "an untyped constant where the type wanted is not known"
      else .ok g

/-- Call arguments, each a bare constant given its parameter's type. -/
def typedArgs (f : String) : List GoType → List GoExpr → Except Refusal (List GoExpr)
  | [], [] => .ok []
  | t :: ts, g :: gs => return (← typedLit "exprStmt" t g) :: (← typedArgs f ts gs)
  | _, _ => refuse "exprStmt" s!"call of {f} with the wrong number of arguments"

/-- The arguments of a call of `f`, translated. When one is a bare constant,
    `f`'s parameter types from the signature table type it; without them it
    is refused. -/
def callArgs (st : SigTable) (f : String) (as : List GoExpr) : Except Refusal (List GoExpr) :=
  if as.any isLit then
    match st.lookup f with
    | some ts => typedArgs f ts as
    | none => refuse "exprStmt"
        s!"an untyped constant argument to {f}, whose signature is not in the signature table"
  else .ok as

/-- The `math/bits` function `bits.F` and its arity. -/
def builtin? : String → Option (Builtin × Nat)
  | "Mul64" => some (.mul64, 2)
  | "Add64" => some (.add64, 3)
  | "Sub64" => some (.sub64, 3)
  | _ => none

/-- A returned value: refused when it is the address of a local, which would
    outlive the call. A pointer reached through a parameter, such as the
    receiver, may be returned. -/
def retValue (tt : TypeTable) (sc : Scope) (e : SExpr) : Except Refusal GoExpr := do
  let g ← fexpr tt sc e
  match g with
  | .addr p =>
      if placeLocal p then refuse "ret" "the address of a local (it would outlive the call)"
      else return g
  | _ => return g

/-- A statement of a function body in scope `sc`, and the scope after it.
    `rt` is the function's result type, if it has one. -/
def fstmt (tt : TypeTable) (st : SigTable) (rt : Option GoType) (sc : Scope) :
    SStmt → Except Refusal (GoStmt × Scope)
  | .varDecl x t => do
      if x == "_" then refuse "varDecl" "the blank identifier as a var name"
      else
        nameOk tt sc "varDecl" x
        let g ← resolve tt t
        if zeroable g then return (.varDecl x g, sc.declare x (some t))
        else refuse "varDecl" "a type whose zero value is nil (a pointer or a slice)"
  | .varSpec _ _ _ => refuse "varSpec"
      "a var declaration other than `var x T` (several names, or initial values)"
  | .define [] [] => refuse "rejectStmt"
      "a statement the grammar's builders refused: a `for` header that is not the counted loop, an expression statement that is not a call, a `:=` name that is not an identifier, or a `var` type that is not a basic type name"
  | .define [x] [e] => do
      if x == "_" then refuse "define" "the blank identifier as the only name (no new variable)"
      else
        nameOk tt sc "define" x
        -- A bare constant gets Go's default type for an integer constant.
        let v ← typedLit "define" .int (← fvalue tt sc "define" e)
        return (.define x v, sc.declare x none)
  | .define _ _ => refuse "define" "one name and one value"
  | .assign [l] [e] => do
      let v ← fvalue tt sc "assign" e
      match l with
      | .ident "_" =>
          refuse "assign" "assignment to the blank identifier (the evaluated tree has no discard)"
      | .index (.ident x) i =>
          match nameType tt sc x with
          | some (.slice t) =>
              return (.assignIdx (.var x) (← fexpr tt sc i) (← typedLit "assign" t v), sc)
          | _ => do
              let (p, t) ← target tt sc l
              return (.store p (← typedLitOpt "assign" t v), sc)
      | _ => do
          let (p, t) ← target tt sc l
          let v' ← typedLitOpt "assign" t v
          match p with
          | .var x => return (.assign x v', sc)
          | p => return (.store p v', sc)
  -- No local is named `bits` (`nameOk`), so `bits` is the package.
  | .assign [l1, l2] [.call (.sel (.ident "bits") F) args] => do
      match builtin? F with
        | some (b, n) =>
            if args.length != n then
              refuse "assign" s!"bits.{F} with {args.length} arguments (want {n})"
            else return (.tuple [← tupleTarget tt sc l1, ← tupleTarget tt sc l2] b
              (← fexprs tt sc args), sc)
        | none => refuse "assign" s!"bits.{F} (want Mul64, Add64 or Sub64)"
  | .assign _ _ =>
      refuse "assign" "one target and one value, or two targets and bits.Mul64, Add64 or Sub64"
  | .compound op (.ident x) e =>
      match compoundOp? op with
      | some o => do
          match nameType tt sc x with
          | some (.ptr _) => refuse "compound" s!"compound assignment to the pointer {x}"
          | _ => do
              let _ ← target tt sc (.ident x)
              return (.compound o x (← fvalue tt sc "compound" e), sc)
      | none => refuse "compound" s!"operator {op}"
  | .compound _ _ _ => refuse "compound" "target (want a name)"
  | .incDec _ _ => refuse "incDec" "increment or decrement statement"
  -- A name in scope never holds a function: `fexpr` refuses a function's
  -- name as a value, and `resolve` has no function types. So a called name
  -- that is not a type or a builtin is a function of the package.
  | .exprStmt (.call (.ident f) args) => do
      if isTypeName tt f || f == "len" || f == "min" then
        refuse "exprStmt" s!"{f}(…) as a statement (want a call of a function)"
      else return (.call f (← callArgs st f (← fexprs tt sc args)), sc)
  | .exprStmt (.call (.sel (.ident r) m) args) => do
      match sc.find r with
      | some (some (.ptr (.named none s))) =>
          -- The receiver is passed as the pointer `r`, so the method must
          -- take its receiver by pointer; its signature says whether it does.
          let k := s!"{s}.{m}"
          match st.lookup k with
          | some (.ptr _ :: _) =>
              return (.call k (← callArgs st k (.var r :: (← fexprs tt sc args))), sc)
          | some _ => refuse "exprStmt" s!"method {k}, whose receiver is not a pointer"
          | none => refuse "exprStmt" s!"method {k}, whose signature is not in the signature table"
      | some _ => refuse "exprStmt" s!"method call on {r} (want a pointer to a named type)"
      | none => refuse "exprStmt" s!"{r}.{m}(…) as a statement (want a function or a method call)"
  | .exprStmt _ => refuse "exprStmt" "expression statement (want a call)"
  | .ifReturn c [e] =>
      return (.ifReturn (← fexpr tt sc c) (← typedLitOpt "ifReturn" rt (← retValue tt sc e)), sc)
  | .ifReturn _ _ => refuse "ifReturn" "one result"
  | .ifPanic c msg => return (.ifPanic (← fexpr tt sc c) msg, sc)
  | .forCount _ _ _ => refuse "forCount" "a loop (lowerFn does not translate loops)"
  | .ret [] => .ok (.retVoid, sc)
  | .ret [e] => return (.ret (← typedLitOpt "ret" rt (← retValue tt sc e)), sc)
  | .ret _ => refuse "ret" "at most one result"

/-- A function body, statement by statement, each in the scope the ones
    before it leave. -/
def fstmts (tt : TypeTable) (st : SigTable) (rt : Option GoType) :
    Scope → List SStmt → Except Refusal (List GoStmt)
  | _, [] => .ok []
  | sc, s :: ss => do
      let (g, sc') ← fstmt tt st rt sc s
      return g :: (← fstmts tt st rt sc' ss)

/-- Each name passes `nameOk` as a parameter. -/
def paramNamesOk (tt : TypeTable) : List String → Except Refusal Unit
  | [] => .ok ()
  | x :: xs => do
      nameOk tt ⟨[], []⟩ "param" x
      paramNamesOk tt xs

/-- A signature's parameter groups, flattened in order: each name with its
    resolved type, and with its surface type for the scope. -/
def params (tt : TypeTable) :
    List SParam → Except Refusal (List (String × GoType) × List (String × SType))
  | [] => .ok ([], [])
  | p :: ps => do
      let g ← resolve tt p.ty
      paramNamesOk tt p.names
      let (rest, sc) ← params tt ps
      return (p.names.map (·, g) ++ rest, p.names.map (·, p.ty) ++ sc)

/-- Are the names pairwise distinct? -/
def distinct : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

/-- The receiver and parameter groups of a signature, the receiver first. -/
def sigParams (sig : SSig) : List SParam :=
  match sig.recv with
  | some (r, t) => { names := [r], ty := t } :: sig.params
  | none => sig.params

/-- How `Program` keys a function: its name, or `"S.M"` for a method on `*S`
    or `S`. -/
def sigKey (sig : SSig) : Except Refusal String :=
  match sig.recv with
  | none => .ok sig.name
  | some (_, .ptr (.named none s)) | some (_, .named none s) => .ok s!"{s}.{sig.name}"
  | some _ => refuse "recv" s!"the receiver of {sig.name} (want T or *T for a type T)"

/-- The signature table of a list of signatures. -/
def sigTableOf (tt : TypeTable) : List SSig → Except Refusal SigTable
  | [] => .ok []
  | sig :: sigs => do
      let (ps, _) ← params tt (sigParams sig)
      return (← sigKey sig, ps.map Prod.snd) :: (← sigTableOf tt sigs)

end Lower

/-- The package's type table: every declared name with the type it denotes,
    or a refusal for a type outside it (another package's, a generic, a
    cycle) or a name declared twice. -/
def typeTable (ds : List Surface.STypeDecl) : Except Refusal TypeTable :=
  Lower.typeTableFrom ds ds

/-- The value of `typeTable ds` when it succeeds; the proof is `by decide`. -/
def typeTabled (ds : List Surface.STypeDecl) (h : (typeTable ds).isOk = true) : TypeTable :=
  match hl : typeTable ds with
  | .ok v => v
  | .error _ => absurd h (by rw [hl]; simp [Except.isOk, Except.toBool])

/-- The signature table of a package's functions, from their signatures,
    or a refusal for a type outside the type table. -/
def sigTable (tt : TypeTable) (sigs : List Surface.SSig) : Except Refusal SigTable :=
  Lower.sigTableOf tt sigs

/-- The value of `sigTable tt sigs` when it succeeds; the proof is `by decide`. -/
def sigTabled (tt : TypeTable) (sigs : List Surface.SSig) (h : (sigTable tt sigs).isOk = true) :
    SigTable :=
  match hl : sigTable tt sigs with
  | .ok v => v
  | .error _ => absurd h (by rw [hl]; simp [Except.isOk, Except.toBool])

/-- Translate a function, its signature and its body, onto a `GoFunc`, or
    refuse. The receiver, when there is one, is the first parameter. `st`
    gives the parameter types of the functions it calls, for an untyped
    constant argument. -/
def lowerFn (tt : TypeTable) (st : SigTable) (sig : Surface.SSig) (body : List Surface.SStmt) :
    Except Refusal GoFunc := do
  let (ps, pts) ← Lower.params tt (Lower.sigParams sig)
  let sc : Lower.Scope := { params := pts, locals := [] }
  match sig.results with
  | _ :: _ :: _ => Lower.refuse "results" "at most one result"
  | rs => do
    let rt : Option GoType ← match rs with
      | [r] => some <$> Lower.resolve tt r
      | _ => pure none
    let b ← Lower.fstmts tt st rt sc body
    let names := ps.map Prod.fst
    if Lower.distinct names && addrShadowFree names b then
      return { params := ps, body := b }
    else
      Lower.refuse "func" ("a name whose address is taken is declared more than once, " ++
        "or two parameters share a name")

/-- The value of `lowerFn tt st sig body` when it succeeds. The proof is
    `by decide` (or `decide +kernel`) at each use: a refused translation fails
    there, at elaboration. -/
def loweredFn (tt : TypeTable) (st : SigTable) (sig : Surface.SSig) (body : List Surface.SStmt)
    (h : (lowerFn tt st sig body).isOk = true) : GoFunc :=
  match hl : lowerFn tt st sig body with
  | .ok v => v
  | .error _ => absurd h (by rw [hl]; simp [Except.isOk, Except.toBool])

/-- `lowerFn tt st sig body` when it succeeds, and the function with no
    parameters and no body when it refuses. For a body too long for `decide`
    to check within the memory budget (`FN_DECIDE_MAX_STMTS` in
    tools/normalize-go.py), whose success a `#guard` checks instead. Unlike
    `loweredFn` it carries no proof that `lowerFn` succeeds, so a theorem
    about such a function must establish that itself. -/
def lowerFnOrEmpty (tt : TypeTable) (st : SigTable) (sig : Surface.SSig)
    (body : List Surface.SStmt) : GoFunc :=
  match lowerFn tt st sig body with
  | .ok v => v
  | .error _ => { params := [], body := [] }

end Go
