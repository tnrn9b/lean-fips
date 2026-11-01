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
  | .constDecl _ _ => refuse "constDecl"
      "a local constant (only `lowerFn`, which knows the names in scope, folds one)"
  | .typedConst _ _ _ => refuse "typedConst"
      "a typed constant (only `lowerFn`, which knows the names in scope, folds one)"
  | .varInit _ _ => refuse "varInit"
      "`var x = e` (only `lowerFn`, which knows the types in scope, translates one)"
  | .forFrom _ _ _ _ => refuse "forFrom"
      "a loop whose counter starts at a constant other than 0 (only `lowerFn` translates one)"
  | .define [] [] => refuse "rejectStmt"
      "a statement the grammar's builders refused: a `for` header that is not the counted loop, an expression statement that is not a call, a `:=` name that is not an identifier, a `var` type that is not a basic type name, or a `const` that is not `const x = e`"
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
    `e : *S`, and `addr (fld e f)` for a local struct. `e.f` as a value is
    the matching `load`, and `*p` as a value is `load (deref p)`.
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
    method (`Go/Program.lean`); with `r : S`, an addressable local, the
    receiver passed is `&r`, as Go passes it to a method on `*S`.
  * A bare untyped constant takes the type of where it goes, as Go converts
    it implicitly: `out1[1] = 0xffffffff00000000` on `out1 : *[4]uint64`
    stores `conv uint64 (lit …)`, a constant argument is converted to its
    parameter's type (from the package's signature table), a constant
    result to the result type, and `x := 5` gets Go's default type `int`.
    The evaluator gives a bare constant no value of its own; only a sibling
    operand or a conversion types it. An operator on two untyped constants
    is folded, as Go folds a constant expression, when the result is a
    natural number.
  * Named results are locals declared at the start of the body, and a bare
    `return` is a plain return; see `lowerFn`.
  * A local `const x = e` is folded to an integer at translation, and each
    use of `x` becomes that untyped constant; see "Local constants". A
    typed `const x T = e` is folded the same way and each use is
    `conv T (lit k)`.
  * A struct literal `T{…}`, positional or keyed, is `strctLit` with every
    field present and in declaration order.

  **Calls, allocation and package variables** (see "Lifting"). A call that
  returns a value, `new(T)`, `&T{…}` and a package variable are lifted out
  of the expression they occur in into fresh temporaries, which the
  evaluator then reads as ordinary locals. Only `lowerProgFn`, which is given
  the package's result types and variables (`Pkg`), can lower them; with no
  package (`lowerFn`) each is refused as before.

  Names are checked too: an identifier that is neither a parameter, a local,
  a local constant declared before it, nor a name of the package's `Pkg`, is
  a package-level name the translation does not know, which is refused.

  For pointers and addresses it refuses what the evaluator would refuse,
  rather than emit it: a frame pointer stored in a variable or returned from
  a local's address, a pointer or slice `var` (no `nil`), and a body that
  takes the address of a name it declares twice (`addrShadowFree`, a
  defensive check the evaluator makes too; see Go/Analysis.lean). It refuses
  a loop the evaluator's bound check would refuse, each case by name; `bits.F`
  outside a tuple assignment; and any type the table does not hold. It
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

/-- What a function body sees of its package besides types and parameter
    types, for `lowerProgFn`:

    * `results`: each function's result types, keyed as `Program` keys it.
      A lifted call's temporary takes its callee's result type, and a call
      with several results is unpacked by position.
    * `globals`: each package variable with its declared type. A use of one
      is `global x`, the variable's own value (a pointer to its cell for
      `var x = &T{…}`).
    * `consts`: each package constant with its folded value, and its type
      when it is typed. A use is `lit k`, or `conv T (lit k)` when typed.
    * `inits`: each package variable's initialiser, in declaration order, as
      `runProgWith` takes them.

    `pkgOf` builds one from a package's signatures and declarations. -/
structure Pkg where
  results : List (String × List Surface.SType) := []
  globals : List (String × Surface.SType) := []
  consts : List (String × Nat × Option GoType) := []
  inits : List (String × GoExpr) := []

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
    surface type or `none` for a `:=` local whose type is not known; the
    most recent local first.

    No local may redeclare a parameter: `fstmt` refuses one that does, as
    Go refuses it in the function's own block (and, conservatively, in a
    loop body too). So a name is looked up among the few parameters first,
    and no lookup depends on the order of the two lists. Every lookup costs
    a scan when `decide` evaluates the translation in the kernel, which is
    why the parameters, read throughout a fiat body, are kept apart from its
    thousand-odd locals.

    `consts` holds the local constants declared so far, each with its folded
    value (`foldConst`), the most recent first. A constant is not a variable:
    `find` and `has` do not see it, so it is never assigned or addressed,
    and `fexpr` replaces each use with its value.

    The other fields serve the lifting of calls (see "Lifting"): `pkg` is the
    package (`Pkg`, empty for `lowerFn`), with the typed local constants
    added to its `consts`; `next` numbers the next temporary; `temps` lists
    the temporaries made so far; `outer` is how many entries of `locals`
    belong to enclosing blocks, so that a `:=` with several names can tell a
    name of the current block (assigned) from a new one (declared); `late`
    collects the operands read after a lifted call in the same statement,
    which `lowerFnCore` checks no call could have changed; `prog` says
    whether several results are returned as one struct (`lowerProgFn`); and
    `resTypes` and `resNames` are the function's result types and the names
    of its named results. -/
structure Scope where
  params : List (String × SType)
  locals : List (String × Option SType)
  consts : List (String × Nat) := []
  pkg : Pkg := {}
  next : Nat := 0
  temps : List String := []
  outer : Nat := 0
  late : List GoExpr := []
  prog : Bool := false
  resTypes : List GoType := []
  resNames : List String := []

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

/-- The name of the `n`th temporary, which Go cannot spell. -/
def tempName (n : Nat) : String := "%t" ++ toString n

/-- A fresh temporary of type `t`, and the scope with it declared. -/
def Scope.fresh (sc : Scope) (t : SType) : String × Scope :=
  let x := tempName sc.next
  (x, { sc with locals := (x, some t) :: sc.locals, next := sc.next + 1,
                temps := x :: sc.temps })

/-- The type of `x` when it names a package variable here: not a local
    constant, a parameter or a local. The package's variables are looked up
    first, so that a name that is not one costs no scan of the scope. -/
def Scope.globalType (sc : Scope) (x : String) : Option SType :=
  match sc.pkg.globals.lookup x with
  | none => none
  | some t => if (sc.consts.lookup x).isSome || sc.has x then none else some t

/-- Was `x` declared in the current block? A parameter counts in the
    function's own block, where Go's parameters are. -/
def Scope.inBlock (sc : Scope) (x : String) : Bool :=
  ((sc.locals.take (sc.locals.length - sc.outer)).lookup x).isSome
    || (sc.outer == 0 && (sc.params.lookup x).isSome)

/-- The local and package constants' values, for `foldConst`. -/
def Scope.constVals (sc : Scope) : List (String × Nat) :=
  sc.consts ++ sc.pkg.consts.map (fun (x, k, _) => (x, k))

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
    recognised without a scan of the scope. Nor may any name be a local
    constant's, which Go refuses in one block, nor a package constant's or
    variable's, which Go allows and which is refused so that a package
    name always means the package's. -/
def nameOk (tt : TypeTable) (sc : Scope) (construct x : String) : Except Refusal Unit :=
  if x == "_" then refuse construct "the blank identifier as a declared name"
  else if isTypeName tt x || x == "bits" then
    refuse construct s!"a name, {x}, that shadows a type or the bits package"
  else if (sc.params.lookup x).isSome then
    refuse construct s!"a local, {x}, that redeclares a parameter"
  else if (sc.consts.lookup x).isSome then
    refuse construct s!"a name, {x}, already declared as a constant"
  else if (sc.pkg.consts.lookup x).isSome || (sc.pkg.globals.lookup x).isSome then
    refuse construct s!"a name, {x}, that shadows a package-level constant or variable"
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

/-! ### Local constants

  `const x = e` declares no variable: Go evaluates `e` at compile time, in
  its untyped integer arithmetic, and each use of `x` is that value, an
  untyped constant which the place it is used in types (`x & mask32` with
  `x : uint64` types `mask32` as `uint64`). So the translation folds `e` to
  an integer, binds `x` to it in the scope, and `fexpr` replaces each use
  with `lit k`, which the existing rules type where it is used. A typed
  constant `const x T = e` is folded the same way, checked to fit `T`, and
  each use is `conv T (lit k)`, a value of type `T` as Go gives it.

  The fold admits what Go's untyped integer constants admit and nothing
  else it would have to approximate: literals, earlier local constants,
  parentheses (which the surface tree does not keep) and the operators
  `+ - * << >> & | ^ &^`, computed over `Int`. Any other form is refused by
  name. Go allows a negative constant and the bitwise operators on negative
  operands, but `lit` holds a `Nat`, so a negative result, or a bitwise or
  shift operator on a negative operand, is refused rather than encoded.
  go/types' own limits are kept: a shift count above `constShiftBound` and
  an intermediate value of more than `constPrec` bits are refused, as Go
  refuses them. -/

/-- go/types' bound on a constant shift count (`shiftBound` in
    go/types/expr.go, 1023 - 1 + 52). -/
def constShiftBound : Nat := 1074

/-- go/types' precision for an untyped integer constant, in bits (`prec` in
    the overflow check of go/types/const.go): a larger value is a
    compile-time error. -/
def constPrec : Nat := 512

/-- A bitwise operator on non-negative constants, by Go's spelling. For
    `m, n ≥ 0`, `m &^ n` is `m - (m & n)`: it clears in `m` the bits set in
    both. -/
def constBitOp? : String → Option (Nat → Nat → Nat)
  | "&" => some (· &&& ·)
  | "|" => some (· ||| ·)
  | "^" => some (· ^^^ ·)
  | "&^" => some fun m n => m - (m &&& n)
  | _ => none

/-- `r` when it fits go/types' precision (`|r| < 2 ^ constPrec`, written as a
    shift so that no power is computed), in the value of the constant `x`. -/
def constFits (x : String) (r : Int) : Except Refusal Int :=
  if r.natAbs >>> constPrec == 0 then .ok r
  else refuse "constDecl" s!"the value of the constant {x} overflows {constPrec} bits (as go/types refuses it)"

/-- `a op b` in Go's untyped integer arithmetic, in the value of the
    constant `x`, or a refusal. -/
def constOp (x op : String) (a b : Int) : Except Refusal Int := do
  let r ← match op with
    | "+" => pure (a + b)
    | "-" => pure (a - b)
    | "*" => pure (a * b)
    | _ =>
        match a, b with
        | .ofNat m, .ofNat n =>
            if op == "<<" || op == ">>" then
              if n ≤ constShiftBound then
                pure (Int.ofNat (if op == "<<" then m <<< n else m >>> n))
              else refuse "constDecl" s!"the shift count {n} in the value of the constant {x} (go/types allows at most {constShiftBound})"
            else match constBitOp? op with
              | some f => pure (Int.ofNat (f m n))
              | none => refuse "constDecl" s!"the operator {op} in the value of the constant {x} (want + - * << >> & | ^ &^)"
        | _, _ => refuse "constDecl" s!"the operator {op} on a negative operand in the value of the constant {x}"
  constFits x r

/-- The value of the constant `x`'s expression, in Go's untyped integer
    arithmetic, given the earlier local constants `cs`. -/
def foldConst (x : String) (cs : List (String × Nat)) : SExpr → Except Refusal Int
  | .lit n => constFits x n
  | .ident y =>
      match cs.lookup y with
      | some k => .ok k
      | none => refuse "constDecl" s!"{y} in the value of the constant {x} (want literals and earlier local constants)"
  | .binop op l r => do constOp x op (← foldConst x cs l) (← foldConst x cs r)
  | _ => refuse "constDecl" s!"a form in the value of the constant {x} other than a literal, an earlier local constant or a binary operator"
termination_by structural e => e

/-- `op` on two untyped constants, folded as Go folds a constant
    expression, when the result is a natural number; `none` otherwise, and
    the operator is then left for the evaluator (which refuses it). -/
def foldLits (op : String) (a b : Nat) : Option Nat :=
  match constOp "" op a b with
  | .ok (.ofNat k) => some k
  | _ => none

/-- The scope after `const x = e`: `x` bound to `e`'s folded value. The
    name is checked as a local's is (`nameOk`), and may not redeclare a
    local. -/
def constStep (tt : TypeTable) (sc : Scope) (x : String) (e : SExpr) : Except Refusal Scope := do
  nameOk tt sc "constDecl" x
  if sc.has x then refuse "constDecl" s!"a constant, {x}, that redeclares a local"
  else match ← foldConst x sc.constVals e with
    | .ofNat k => return { sc with consts := (x, k) :: sc.consts }
    | k => refuse "constDecl" s!"the constant {x} is negative ({k})"

/-- The scope after `const x T = e`: `x` bound to `e`'s folded value, which
    must fit the integer type `T`, as a typed constant (added to the
    package constants the scope sees, which is where a typed constant's
    type is kept). -/
def typedConstStep (tt : TypeTable) (sc : Scope) (x : String) (t : SType) (e : SExpr) :
    Except Refusal Scope := do
  nameOk tt sc "constDecl" x
  if sc.has x then refuse "constDecl" s!"a constant, {x}, that redeclares a local"
  else
    let g ← resolve tt t
    if !isIntType g then refuse "constDecl" s!"the constant {x}, of a type that is not an integer type"
    else match ← foldConst x sc.constVals e with
      | .ofNat k =>
          if litFits g k then
            return { sc with pkg := { sc.pkg with consts := (x, k, some g) :: sc.pkg.consts } }
          else refuse "constDecl" s!"the constant {x} is out of range for its type"
      | k => refuse "constDecl" s!"the constant {x} is negative ({k})"

mutual

/-- An expression of a function body in scope `sc`. -/
def fexpr (tt : TypeTable) (sc : Scope) : SExpr → Except Refusal GoExpr
  | .lit n => .ok (.lit n)
  | .ident x =>
      if x == "_" then refuse "ident" "the blank identifier as a value"
      else match sc.consts.lookup x with
        -- A local constant is its folded value, an untyped constant that
        -- the place it is used in types, as Go types it.
        | some k => .ok (.lit k)
        | none =>
          if sc.has x then .ok (.var x)
          else match sc.pkg.consts.lookup x with
            -- A typed constant is a value of its type; an untyped one is
            -- typed where it is used, as a local constant is.
            | some (k, some t) => .ok (.conv t (.lit k))
            | some (k, none) => .ok (.lit k)
            | none =>
              refuse "ident" s!"{x} is not a parameter or a local (a package-level name, such as a named constant, is not lowered)"
  | .unop op e =>
      match op with
      | "^" => return .bnot (← fexpr tt sc e)
      | "-" => return .neg (← fexpr tt sc e)
      | _ => refuse "unop" s!"operator {op}"
  | .binop op l r =>
      match binOp? op with
      | some o => do
          let l' ← fexpr tt sc l
          let r' ← fexpr tt sc r
          -- Two untyped constants: a constant expression, which Go folds.
          match l', r' with
          | .lit a, .lit b =>
              match foldLits op a b with
              | some k => return .lit k
              | none => return .bin o l' r'
          | _, _ => return .bin o l' r'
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
  -- `e.f` reads the field, through the pointer when `e : *S`.
  | .sel e f =>
      match e with
      | .ident x =>
          match nameType tt sc x with
          | some (.ptr (.strct fs)) =>
              if (fs.lookup f).isSome then .ok (.load (.fld (.deref (.var x)) f))
              else refuse "sel" s!"{x}.{f}, which is not a field"
          | some (.strct fs) =>
              if (fs.lookup f).isSome then .ok (.load (.fld (.var x) f))
              else refuse "sel" s!"{x}.{f}, which is not a field"
          | _ => refuse "sel" s!"selector .{f} as a value (want {x} a struct or a pointer to one)"
      | _ => refuse "sel" s!"selector .{f} of an operand that is not a name"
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
  -- A struct literal, every field present and in declaration order.
  | .composite (some t) elems => do
      match ← resolve tt t with
      | .strct fs =>
          if elems.all (fun e => e.1.isNone) || elems.all (fun e => e.1.isSome) then
            return .strctLit (← ffields tt sc fs elems)
          else refuse "composite" "a struct literal that mixes keyed and positional elements"
      | _ =>
          refuse "composite"
            "a composite literal of a type that is not a struct (array and slice literals are not lowered)"
  | .composite none _ => refuse "composite" "a composite literal with its type elided"
  | .typeExpr _ => refuse "typeExpr" "type in expression position"
  -- `*p` reads the location `p` points to.
  | .deref e =>
      match e with
      | .ident p =>
          match nameType tt sc p with
          | some (.ptr _) => .ok (.load (.deref (.var p)))
          | _ => refuse "deref" s!"dereference of {p}, which is not a pointer"
      | _ => refuse "deref" "dereference of an operand that is not a name"
termination_by structural e => e

/-- A list of expressions, each translated in scope `sc`. -/
def fexprs (tt : TypeTable) (sc : Scope) : List SExpr → Except Refusal (List GoExpr)
  | [] => .ok []
  | e :: es => return (← fexpr tt sc e) :: (← fexprs tt sc es)
termination_by structural es => es

/-- A struct literal's elements against the struct's fields `fs`: one
    element per field, in order. -/
def ffields (tt : TypeTable) (sc : Scope) :
    List (String × GoType) → List (Option SExpr × SExpr) → Except Refusal (List (String × GoExpr))
  | [], [] => .ok []
  | (f, ft) :: fs, e :: es => return (f, ← ffield tt sc f ft e) :: (← ffields tt sc fs es)
  | (f, _) :: _, [] =>
      refuse "composite" s!"a struct literal without the field {f} (want every field, in declaration order)"
  | [], _ :: _ => refuse "composite" "a struct literal with more elements than the struct has fields"
termination_by structural _ es => es

/-- One struct literal element for the field `f` of type `ft`: a bare
    constant takes the field's type. A key must name `f`. -/
def ffield (tt : TypeTable) (sc : Scope) (f : String) (ft : GoType) :
    Option SExpr × SExpr → Except Refusal GoExpr
  | (none, v) => do typedLit "composite" ft (← fexpr tt sc v)
  | (some (.ident k), v) =>
      if k == f then do typedLit "composite" ft (← fexpr tt sc v)
      else refuse "composite" s!"the field {k} where {f} is wanted (want every field, in declaration order)"
  | (some _, _) => refuse "composite" "a key that is not a field name"
termination_by structural e => e

end

/-- Does the translated expression evaluate to a pointer? The evaluator
    refuses a frame pointer as the value of `define`, `assign` and `store`.
    A temporary is let through: it holds what a lifted call returned,
    `new(T)` or a package variable, usually a heap pointer, and the
    evaluator refuses it if it is a frame pointer. -/
def ptrValued (tt : TypeTable) (sc : Scope) : GoExpr → Bool
  | .addr _ => true
  | .var x =>
      match nameType tt sc x with
      | some (.ptr _) => !sc.temps.contains x
      | _ => false
  | _ => false

/-- Is the place rooted at a local of the current frame, rather than reached
    through a pointer? -/
def placeLocal : GoPlace → Bool
  | .var _ => true
  | .idx p _ => placeLocal p
  | .fld p _ => placeLocal p
  | .deref _ => false
  | .sliceIdx _ _ => false

/-- The value at a place: a local is read by name, any other place loaded. -/
def placeValue : GoPlace → GoExpr
  | .var x => .var x
  | p => .load p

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
    a pointer to an array or of a local array, a field of a struct or
    through a pointer to one, or the target of a pointer. A slice element is
    not a location; see `fstmt`. -/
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
  | .sel (.ident x) f =>
      match nameType tt sc x with
      | some (.ptr (.strct fs)) =>
          match fs.lookup f with
          | some t => .ok (.fld (.deref (.var x)) f, some t)
          | none => refuse "assign" s!"{x}.{f}, which is not a field"
      | some (.strct fs) =>
          match fs.lookup f with
          | some t => .ok (.fld (.var x) f, some t)
          | none => refuse "assign" s!"{x}.{f}, which is not a field"
      | _ => refuse "assign" s!"field {f} of {x} (want {x} a struct or a pointer to one)"
  | _ => refuse "assign" "target (want a name, x[i] or *p)"

/-- A tuple target: `_` is `none`. -/
def tupleTarget (tt : TypeTable) (sc : Scope) : SExpr → Except Refusal (Option GoPlace)
  | .ident "_" => .ok none
  | e => return some (← target tt sc e).1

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

/-! ### Lifting

  `evalExpr` is pure, so a call that returns a value, `new(T)` and a package
  variable cannot be evaluated inside an expression. `lift` takes each out
  of the expression it occurs in, into a fresh temporary `%tN` (a name Go
  cannot spell), and leaves the temporary's name in its place:

  * a call `f(…)` or `r.M(…)` becomes `callTo (some %tN) f args`, the
    temporary taking the callee's result type (`Pkg.results`);
  * `new(T)` becomes `define %tN (newObj T)`;
  * `&T{…}` becomes `define %tN (newObj T)` followed by a store of each
    field, `store (fld (deref %tN) f) e`;
  * a package variable `x` becomes `define %tN (global x)`.

  Where a whole argument of a call is `new(T)` or a package variable, it is
  passed as it is (`newObj T`, `global x`), since `callTo` evaluates such an
  argument itself; the receiver likewise.

  **Order.** `lift` walks an expression left to right and lifts the
  arguments of a call before the call itself (innermost first), so the
  calls run in Go's lexical left-to-right order, which is the order Go
  specifies for the calls in an expression. Go leaves unspecified the order
  of a call relative to the other operands' reads. Lifting moves some reads
  after a lifted call (an operand of an outer call, or of the statement) and
  some before one (a field of `&T{…}`, which is built where it stands, ahead
  of the calls lifted from later operands), while gc reads such a field
  after them. So when one statement lifts any call, every operand it reads
  other than the first call's own arguments is collected (`lateReads`), and
  `lowerFnCore` refuses the function unless no call could have changed it
  (`stable`): a read of a local whose address the function never takes, a
  temporary or a constant, never a load through a location. Then the order
  of those reads and the calls makes no difference. -/

/-- The surface type a type name denotes, as written. -/
def stypeName (n : String) : SType :=
  if (basicType? n).isSome then .basic n else .named none n

/-- The type `T` when the expression is `new(T)`, with `new` not shadowed. -/
def newType? (sc : Scope) : SExpr → Option SType
  | .call (.ident "new") [.ident n] => if sc.has "new" then none else some (stypeName n)
  | .call (.ident "new") [.typeExpr t] => if sc.has "new" then none else some t
  | _ => none

/-- Is the expression passed to a call as it is, rather than lifted:
    `new(T)` or a package variable? -/
def keepWhole (sc : Scope) (e : SExpr) : Bool :=
  (newType? sc e).isSome ||
    match e with
    | .ident x => (sc.globalType x).isSome
    | _ => false

/-- Is the name a function of the package: not `len`, `min`, `new`, a type
    or a name in scope? -/
def userFn (tt : TypeTable) (sc : Scope) (f : String) : Bool :=
  !(f == "len" || f == "min" || f == "new" || isTypeName tt f || sc.has f)

/-- A call argument, after lifting: `new(T)` is `newObj T`, a package
    variable `global x`, and anything else an expression. -/
def argExpr (tt : TypeTable) (sc : Scope) (e : SExpr) : Except Refusal GoExpr :=
  match newType? sc e with
  | some t => return .newObj (← resolve tt t)
  | none =>
      match e with
      | .ident x =>
          match sc.globalType x with
          | some _ => .ok (.global x)
          | none => fexpr tt sc e
      | _ => fexpr tt sc e

/-- `argExpr` over a list. -/
def argExprs (tt : TypeTable) (sc : Scope) : List SExpr → Except Refusal (List GoExpr)
  | [] => .ok []
  | e :: es => return (← argExpr tt sc e) :: (← argExprs tt sc es)

/-- The receiver a method call `r.m(…)` passes, after lifting, with the name
    of its type: a pointer `r : *S` itself, `&r` for an addressable local
    `r : S`, `newObj S` for `new(S)`, and `global r` for a package variable
    of type `*S`. -/
def recvOf (tt : TypeTable) (sc : Scope) (c m : String) : SExpr → Except Refusal (GoExpr × String)
  | .ident r =>
      match sc.find r with
      | some (some (.ptr (.named none s))) => .ok (.var r, s)
      | some (some (.named none s)) => .ok (.addr (.var r), s)
      | some _ => refuse c s!"method call on {r} (want a pointer to a named type)"
      | none =>
          match sc.globalType r with
          | some (.ptr (.named none s)) => .ok (.global r, s)
          | some _ => refuse c s!"method call on {r} (want a pointer to a named type)"
          | none => refuse c s!"{r}.{m}(…) as a statement (want a function or a method call)"
  | e =>
      match newType? sc e with
      | some (.named none s) => do return (.newObj (← resolve tt (.named none s)), s)
      | _ => refuse c s!"a method call .{m} on a receiver that is not a name, a call or new(T)"

/-- A method's key must have a signature with a pointer receiver: the
    receiver is passed as a pointer. -/
def methodKey (st : SigTable) (c k : String) : Except Refusal Unit :=
  match st.lookup k with
  | some (.ptr _ :: _) => .ok ()
  | some _ => refuse c s!"method {k}, whose receiver is not a pointer"
  | none => refuse c s!"method {k}, whose signature is not in the signature table"

/-- The one result type of the function `k`, for a call whose value is used. -/
def callResult (sc : Scope) (c k : String) : Except Refusal SType :=
  match sc.pkg.results.lookup k with
  | some [t] => .ok t
  | some [] => refuse c s!"a call of {k}, which returns no value, used as a value"
  | some _ => refuse c s!"a call of {k}, which returns several values, in expression position (want `a, b := {k}(…)`)"
  | none => refuse c s!"call of {k} in expression position (its result type is not in the package's result table)"

/-- The name of the `i`th result in the struct a function with several
    results returns. -/
def resField (i : Nat) : String := "%r" ++ toString i

/-- The fields of the struct of results with types `ts`, from the `i`th. -/
def resFields {α : Type} : Nat → List α → List (String × α)
  | _, [] => []
  | i, t :: ts => (resField i, t) :: resFields (i + 1) ts

mutual

/-- Lift the calls, allocations and package variables out of `e` (see the
    section header): the statements that compute them, in order, the scope
    with their temporaries declared, and what remains of `e`. -/
def lift (tt : TypeTable) (st : SigTable) (sc : Scope) :
    SExpr → Except Refusal (List GoStmt × Scope × SExpr)
  | .lit n => .ok ([], sc, .lit n)
  | .ident x =>
      match sc.globalType x with
      | some t =>
          let (tmp, sc') := sc.fresh t
          .ok ([.define tmp (.global x)], sc', .ident tmp)
      | none => .ok ([], sc, .ident x)
  | .unop op e => do
      let (s, sc, e) ← lift tt st sc e
      return (s, sc, .unop op e)
  | .binop op l r => do
      let (s1, sc, l) ← lift tt st sc l
      let (s2, sc, r) ← lift tt st sc r
      return (s1 ++ s2, sc, .binop op l r)
  | .index a i => do
      let (s1, sc, a) ← lift tt st sc a
      let (s2, sc, i) ← lift tt st sc i
      return (s1 ++ s2, sc, .index a i)
  | .sel e f => do
      let (s, sc, e) ← lift tt st sc e
      return (s, sc, .sel e f)
  | .deref e => do
      let (s, sc, e) ← lift tt st sc e
      return (s, sc, .deref e)
  | .typeExpr t => .ok ([], sc, .typeExpr t)
  | .composite t elems => do
      let (s, sc, elems) ← liftElems tt st sc elems
      return (s, sc, .composite t elems)
  -- `&T{…}`: a new cell, then each field stored into it.
  | .addrOf (.composite (some t) elems) => do
      let (s, sc, elems) ← liftElems tt st sc elems
      let g ← resolve tt t
      let (tmp, sc') := sc.fresh (.ptr t)
      let stores ← match elems with
        | [] => pure []
        | _ => do
            match ← fexpr tt sc' (.composite (some t) elems) with
            | .strctLit fs =>
                pure (fs.map fun (f, v) => GoStmt.store (.fld (.deref (.var tmp)) f) v)
            | _ => refuse "addrOf" "&T{…} for a type T that is not a struct"
      return (s ++ GoStmt.define tmp (.newObj g) :: stores, sc', .ident tmp)
  | .addrOf e => do
      let (s, sc, e) ← lift tt st sc e
      return (s, sc, .addrOf e)
  | .call (.ident "new") args =>
      match newType? sc (.call (.ident "new") args) with
      | some t => do
          let g ← resolve tt t
          let (tmp, sc') := sc.fresh (.ptr t)
          return ([.define tmp (.newObj g)], sc', .ident tmp)
      | none => do
          let (s, sc, as) ← liftEs tt st sc args
          return (s, sc, .call (.ident "new") as)
  | .call (.sel r m) args =>
      match r with
      | .ident "bits" => do
          let (s, sc, as) ← liftEs tt st sc args
          return (s, sc, .call (.sel r m) as)
      | _ => do
          let (s1, sc, r) ← if keepWhole sc r then pure ([], sc, r) else lift tt st sc r
          let (recv, s) ← recvOf tt sc "call" m r
          let k := s!"{s}.{m}"
          methodKey st "call" k
          let t ← callResult sc "call" k
          let (s2, sc, as) ← liftArgs tt st sc args
          let gs ← callArgs st k (recv :: (← argExprs tt sc as))
          let (tmp, sc') := sc.fresh t
          return (s1 ++ s2 ++ [.callTo (some (.var tmp)) k gs], sc', .ident tmp)
  | .call (.ident f) args =>
      if userFn tt sc f then do
        let t ← callResult sc "call" f
        let (s, sc, as) ← liftArgs tt st sc args
        let gs ← callArgs st f (← argExprs tt sc as)
        let (tmp, sc') := sc.fresh t
        return (s ++ [.callTo (some (.var tmp)) f gs], sc', .ident tmp)
      else do
        let (s, sc, as) ← liftEs tt st sc args
        return (s, sc, .call (.ident f) as)
  | .call f args => do
      let (s, sc, as) ← liftEs tt st sc args
      return (s, sc, .call f as)
termination_by structural e => e

/-- `lift` over a call's arguments, left to right, passing `new(T)` and a
    package variable as they are (`keepWhole`). -/
def liftArgs (tt : TypeTable) (st : SigTable) (sc : Scope) :
    List SExpr → Except Refusal (List GoStmt × Scope × List SExpr)
  | [] => .ok ([], sc, [])
  | e :: es => do
      let (s1, sc, e) ← if keepWhole sc e then pure ([], sc, e) else lift tt st sc e
      let (s2, sc, es) ← liftArgs tt st sc es
      return (s1 ++ s2, sc, e :: es)
termination_by structural es => es

/-- `lift` over a list of expressions, left to right. -/
def liftEs (tt : TypeTable) (st : SigTable) (sc : Scope) :
    List SExpr → Except Refusal (List GoStmt × Scope × List SExpr)
  | [] => .ok ([], sc, [])
  | e :: es => do
      let (s1, sc, e) ← lift tt st sc e
      let (s2, sc, es) ← liftEs tt st sc es
      return (s1 ++ s2, sc, e :: es)
termination_by structural es => es

/-- `lift` over a composite literal's elements, left to right. -/
def liftElems (tt : TypeTable) (st : SigTable) (sc : Scope) :
    List (Option SExpr × SExpr) → Except Refusal (List GoStmt × Scope × List (Option SExpr × SExpr))
  | [] => .ok ([], sc, [])
  | e :: es => do
      let (s1, sc, e) ← liftElem tt st sc e
      let (s2, sc, es) ← liftElems tt st sc es
      return (s1 ++ s2, sc, e :: es)
termination_by structural es => es

/-- `lift` over one element's value; a key is a field name and stays. -/
def liftElem (tt : TypeTable) (st : SigTable) (sc : Scope) :
    Option SExpr × SExpr → Except Refusal (List GoStmt × Scope × (Option SExpr × SExpr))
  | (k, v) => do
      let (s, sc, v) ← lift tt st sc v
      return (s, sc, (k, v))
termination_by structural e => e

end

mutual

/-- Could `lift` change `e`: does it hold a call `lift` lifts, `new(T)`,
    `&T{…}` or a package variable? When it does not, `lift` returns `e`
    itself and no statements, which `liftIf` uses to skip the rebuilding:
    the kernel reduces this translation, and most expressions (all of
    fiat's) hold nothing to lift. -/
def needsLift (tt : TypeTable) (sc : Scope) : SExpr → Bool
  | .lit _ | .typeExpr _ => false
  | .ident x => (sc.globalType x).isSome
  | .unop _ e | .sel e _ | .deref e => needsLift tt sc e
  | .binop _ l r | .index l r => needsLift tt sc l || needsLift tt sc r
  | .composite _ elems => needsLiftElems tt sc elems
  | .addrOf (.composite (some _) _) => true
  | .addrOf e => needsLift tt sc e
  | .call (.ident "new") args =>
      (newType? sc (.call (.ident "new") args)).isSome || needsLiftList tt sc args
  | .call (.sel (.ident "bits") _) args => needsLiftList tt sc args
  | .call (.sel _ _) _ => true
  | .call (.ident f) args => userFn tt sc f || needsLiftList tt sc args
  | .call _ args => needsLiftList tt sc args
termination_by structural e => e

/-- `needsLift` over a list. -/
def needsLiftList (tt : TypeTable) (sc : Scope) : List SExpr → Bool
  | [] => false
  | e :: es => needsLift tt sc e || needsLiftList tt sc es
termination_by structural es => es

/-- `needsLift` over a composite literal's elements. -/
def needsLiftElems (tt : TypeTable) (sc : Scope) : List (Option SExpr × SExpr) → Bool
  | [] => false
  | e :: es => needsLiftElem tt sc e || needsLiftElems tt sc es
termination_by structural es => es

/-- `needsLift` over one element's value. -/
def needsLiftElem (tt : TypeTable) (sc : Scope) : Option SExpr × SExpr → Bool
  | (_, v) => needsLift tt sc v
termination_by structural e => e

end

/-- `lift`, skipped when there is nothing to lift (`needsLift`), and always
    skipped by `lowerFn` (`prog` false), which knows no package: there a
    call used as a value, a nested `new(T)` and `&T{…}` reach `fexpr`,
    which refuses them, and the translation costs the kernel what it cost
    before lifting existed. -/
def liftIf (tt : TypeTable) (st : SigTable) (sc : Scope) (e : SExpr) :
    Except Refusal (List GoStmt × Scope × SExpr) :=
  if sc.prog && needsLift tt sc e then lift tt st sc e else .ok ([], sc, e)

/-- `liftArgs`, skipped when no argument needs lifting (a `new(T)` or a
    package variable passed whole needs none), and by `lowerFn`, as
    `liftIf` is. -/
def liftArgsIf (tt : TypeTable) (st : SigTable) (sc : Scope) (args : List SExpr) :
    Except Refusal (List GoStmt × Scope × List SExpr) :=
  if sc.prog && args.any (fun e => !keepWhole sc e && needsLift tt sc e) then
    liftArgs tt st sc args
  else .ok ([], sc, args)

/-- A user call at the top of an expression, its receiver and arguments
    lifted: the statements that lift them, the scope, the callee's key and
    the argument expressions. `none` when the expression is not a user
    call. -/
def topCall (tt : TypeTable) (st : SigTable) (sc : Scope) (c : String) :
    SExpr → Except Refusal (Option (List GoStmt × Scope × String × List GoExpr))
  | .call (.sel (.ident "bits") _) _ => .ok none
  | .call (.sel r m) args => do
      let (s1, sc, r) ← if keepWhole sc r then pure ([], sc, r) else liftIf tt st sc r
      let (recv, s) ← recvOf tt sc c m r
      let k := s!"{s}.{m}"
      methodKey st c k
      let (s2, sc, as) ← liftArgsIf tt st sc args
      let gs ← callArgs st k (recv :: (← argExprs tt sc as))
      return some (s1 ++ s2, sc, k, gs)
  | .call (.ident f) args =>
      if userFn tt sc f then do
        let (s, sc, as) ← liftArgsIf tt st sc args
        let gs ← callArgs st f (← argExprs tt sc as)
        return some (s, sc, f, gs)
      else .ok none
  | _ => .ok none

/-- A call statement: `call`, unless an argument is `newObj` or `global`,
    which only `callTo` evaluates. -/
def callStmt (k : String) (gs : List GoExpr) : GoStmt :=
  if gs.any (fun g => match g with | .newObj _ | .global _ => true | _ => false) then
    .callTo none k gs
  else .call k gs

/-- A right-hand side of `:=`, `=` or `var`, with what it needs computed
    first: `new(T)` and a package variable are the whole value, and anything
    else is lifted (a call into a temporary). Also the type it gives a name
    it declares, when known: `*T` for `new(T)`, a package variable's type,
    a temporary's, and `T` for a struct literal `T{…}`. -/
def rhs (tt : TypeTable) (st : SigTable) (sc : Scope) (c : String) (e : SExpr) :
    Except Refusal (List GoStmt × Scope × GoExpr × Option SType) :=
  match newType? sc e with
  | some t => do return ([], sc, .newObj (← resolve tt t), some (.ptr t))
  | none =>
      match e with
      | .ident x =>
          match sc.globalType x with
          | some t => .ok ([], sc, .global x, some t)
          | none => do return ([], sc, ← fvalue tt sc c e, none)
      | _ => do
          let (pre, sc1, e') ← liftIf tt st sc e
          let v ← fvalue tt sc1 c e'
          let ty := match e' with
            | .ident y => if sc1.temps.contains y then (sc1.find y).join else none
            | .composite (some t) _ => some t
            | _ => none
          return (pre, sc1, v, ty)

/-! ### Reads after a call

  The operands a statement reads, and those the statements one surface
  statement became read besides the first call's own operands. Together
  with `stable`, these let `lowerFnCore` check that lifting did not move a
  read across a call that could change it, in either direction. -/

/-- The expressions a simple statement reads (a place by its address,
    which reads just its operands). -/
def stmtReads : GoStmt → List GoExpr
  | .define _ e | .assign _ e | .ret e => [e]
  | .compound _ x e => [.var x, e]
  | .store p e => [.addr p, e]
  | .assignIdx s i e => [s, i, e]
  | .ifReturn c e => [c, e]
  | .ifPanic c _ => [c]
  | .call _ args => args
  | .callTo lhs _ args => (lhs.map GoExpr.addr).toList ++ args
  | .tuple lhs _ args => lhs.filterMap (fun t => t.map GoExpr.addr) ++ args
  | .varDecl _ _ | .forCount _ _ _ | .retVoid => []
  -- Forms lowering does not yet produce: every operand they hold. A range
  -- loop's operand is listed; its body is walked by `stmtMentions`.
  | .store2 p1 p2 e1 e2 => [.addr p1, .addr p2, e1, e2]
  | .copyTo lhs d s => (lhs.map GoExpr.addr).toList ++ [d, s]
  | .forRange _ _ e _ => [e]
  | .brkIf c => [c]
  | .brk | .varDeclHeap _ _ => []

/-- Is the statement a call? -/
def isCallStmt : GoStmt → Bool
  | .call _ _ | .callTo _ _ _ => true
  | _ => false

/-- The reads of the statements before the first call among them, and
    after it all reads of the rest; `none` when there is no call. -/
def lateReadsAux : List GoStmt → Option (List GoExpr)
  | [] => none
  | s :: ss =>
      if isCallStmt s then some (ss.flatMap stmtReads)
      else (lateReadsAux ss).map (stmtReads s ++ ·)

/-- What the statements one surface statement became read, other than the
    first call's own operands, when they hold a call at all: the reads
    before that call (the fields of an `&T{…}` built ahead of it) and every
    read after it. Empty when they hold no call. -/
def lateReads (ss : List GoStmt) : List GoExpr :=
  (lateReadsAux ss).getD []

mutual

/-- Can no call change the expression's value, given the locals `addr`
    whose address the function takes? A literal, a local not in `addr` (and
    a part of one, `x.f` or `x[i]`), an allocation and a package variable's
    pointer cannot; a load through a pointer and a slice element can. -/
def stable (addr : List String) : GoExpr → Bool
  | .lit _ | .newObj _ | .global _ => true
  | .var x => !addr.contains x
  | .bnot e | .neg e | .conv _ e | .len e => stable addr e
  | .bin _ l r | .min2 l r => stable addr l && stable addr r
  | .index _ _ => false
  | .load p => stableLocal addr p
  | .addr p => stablePlace addr p
  | .strctLit fs => stableFields addr fs
  -- Forms lowering does not yet produce: not stable, conservatively.
  | .slice _ _ _ | .cap _ | .makeSlice _ _ | .errNew _ | .errNil
  | .convPtr _ _ => false

/-- Is the place part of a local not in `addr`, reached through no pointer,
    with stable operands? -/
def stableLocal (addr : List String) : GoPlace → Bool
  | .var x => !addr.contains x
  | .idx p i => stableLocal addr p && stable addr i
  | .fld p _ => stableLocal addr p
  | .deref _ => false
  | .sliceIdx _ _ => false

/-- `stable` for a place's operands. -/
def stablePlace (addr : List String) : GoPlace → Bool
  | .var _ => true
  | .idx p i => stablePlace addr p && stable addr i
  | .fld p _ => stablePlace addr p
  | .deref e => stable addr e
  | .sliceIdx _ _ => false

/-- `stable` over a struct literal's fields. -/
def stableFields (addr : List String) : List (String × GoExpr) → Bool
  | [] => true
  | (_, e) :: fs => stable addr e && stableFields addr fs

end

mutual

/-- Does the statement read or write the name `x`? -/
def stmtMentions (x : String) : GoStmt → Bool
  | .forCount j b body => j == x || b.vars.contains x || stmtsMention x body
  | .forRange j y e body =>
      j == x || y == some x || e.vars.contains x || stmtsMention x body
  | s => (stmtReads s).any (fun e => e.vars.contains x) || s.assigned.contains x
      || s.declared.contains x

/-- `stmtMentions` over a list. -/
def stmtsMention (x : String) : List GoStmt → Bool
  | [] => false
  | s :: ss => stmtMentions x s || stmtsMention x ss

end

/-! ### Statement helpers -/

/-- `var a, b T`: a `varDecl` for each name. -/
def varDecls (tt : TypeTable) (t : SType) (g : GoType) :
    Scope → List String → Except Refusal (List GoStmt × Scope)
  | sc, [] => .ok ([], sc)
  | sc, x :: xs => do
      if x == "_" then refuse "varSpec" "the blank identifier as a var name"
      else
        nameOk tt sc "varSpec" x
        let (rest, sc') ← varDecls tt t g (sc.declare x (some t)) xs
        return (.varDecl x g :: rest, sc')

/-- The results of a call with several results, read out of the struct in
    the temporary `tmp` into the names of `a, b := f(…)`: `_` is skipped, a
    name of the current block is assigned, and any other name is declared
    with the result's type. -/
def unpackDefine (tt : TypeTable) (tmp : String) :
    Scope → List String → List SType → Nat → Except Refusal (List GoStmt × Scope)
  | sc, [], [], _ => .ok ([], sc)
  | sc, x :: xs, t :: ts, i => do
      let v := GoExpr.load (.fld (.var tmp) (resField i))
      if x == "_" then unpackDefine tt tmp sc xs ts (i + 1)
      else if sc.inBlock x then do
        let (p, _) ← target tt sc (.ident x)
        let g := match p with
          | .var y => GoStmt.assign y v
          | p => .store p v
        let (rest, sc') ← unpackDefine tt tmp sc xs ts (i + 1)
        return (g :: rest, sc')
      else do
        nameOk tt sc "define" x
        let (rest, sc') ← unpackDefine tt tmp (sc.declare x (some t)) xs ts (i + 1)
        return (.define x v :: rest, sc')
  | _, _, _, _ => refuse "define" "a number of names other than the call's number of results"

/-- The results of a call with several results, read out of the struct in
    the temporary `tmp` into the targets of `a, b = f(…)`; `_` is skipped. -/
def unpackAssign (tt : TypeTable) (sc : Scope) (tmp : String) :
    List SExpr → Nat → Except Refusal (List GoStmt)
  | [], _ => .ok []
  | .ident "_" :: ls, i => unpackAssign tt sc tmp ls (i + 1)
  | l :: ls, i => do
      let v := GoExpr.load (.fld (.var tmp) (resField i))
      let (p, _) ← target tt sc l
      let g := match p with
        | .var y => GoStmt.assign y v
        | p => .store p v
      return g :: (← unpackAssign tt sc tmp ls (i + 1))

/-- The result types of the function `k`, which must number `n`. -/
def resultsOf (sc : Scope) (c k : String) (n : Nat) : Except Refusal (List SType) :=
  match sc.pkg.results.lookup k with
  | some ts =>
      if ts.length == n then .ok ts
      else refuse c s!"{n} names or targets for the {ts.length} results of {k}"
  | none => refuse c s!"a call of {k}, whose result types are not in the package's result table"

/-- Values returned together, as the struct of results (`resFields`). -/
def packResults (vs : List GoExpr) : GoExpr :=
  .strctLit (resFields 0 vs)

/-- Several returned values, each lifted in turn, given its result type and
    checked as a returned value. -/
def retValues (tt : TypeTable) (st : SigTable) :
    Scope → List GoType → List SExpr → Except Refusal (List GoStmt × Scope × List GoExpr)
  | sc, [], [] => .ok ([], sc, [])
  | sc, t :: ts, e :: es => do
      let (s1, sc, e) ← liftIf tt st sc e
      let v ← typedLit "ret" t (← retValue tt sc e)
      let (s2, sc, vs) ← retValues tt st sc ts es
      return (s1 ++ s2, sc, v :: vs)
  | _, _, _ => refuse "ret" "a number of returned values other than the number of results"

/-- The head of a counted loop `for i := k; i < bound; i++`: the counter's
    name checked, the bound translated, and the body's scope, with the
    counter declared as an `int` in a block of its own. A constant bound
    `n` becomes the `int` constant `n - k`, the iteration count; with
    `k ≠ 0` the bound must be constant, and the body may not read the
    counter (checked by the caller), so that counting from 0 instead is the
    same loop. -/
def loopHead (tt : TypeTable) (sc : Scope) (c i : String) (k : Nat) (bound : SExpr) :
    Except Refusal (Scope × GoExpr) := do
  if i == "_" then refuse c "the blank identifier as the loop counter"
  else
    nameOk tt sc c i
    let b ← match ← fexpr tt sc bound with
      | .lit n =>
          if litFits .int n then pure (GoExpr.conv .int (.lit (n - k)))
          else refuse c s!"the loop bound {n} is out of range for int"
      | .conv .int (.lit n) => pure (GoExpr.conv .int (.lit (n - k)))
      | b => if k == 0 then pure b
             else refuse c "a loop from a constant other than 0 whose bound is not a constant"
    let sc' := sc.declare i (some (.basic "int"))
    return ({ sc' with outer := sc'.locals.length }, b)

/-- The counted loop `for i := 0; i < b; i++ { body }`, when the evaluator's
    bound check (`loopBoundSafe`) accepts it; each way it can fail is
    refused by name. -/
def loopStmt (c i : String) (b : GoExpr) (body : List GoStmt) : Except Refusal GoStmt :=
  if (GoStmt.assignedList body).any (fun y => b.vars.contains y || y == i) then
    refuse c "a loop body that assigns its counter or a variable its bound reads"
  else if b.readsStore && GoStmt.writesStoreList body then
    refuse c "a loop whose body may write memory its bound reads"
  else if GoStmt.writesIndirectList body && !b.isLitBound then
    refuse c "a loop body that makes a call or writes through a pointer, with a bound that is not a constant"
  else if GoStmt.writesIndirectList body && (GoStmt.addrRootsList body).contains i then
    refuse c "a loop body that takes the address of its counter"
  else if loopBoundSafe i b body then .ok (.forCount i b body)
  else refuse c "a loop the evaluator's bound check refuses"

mutual

/-- A statement of a function body in scope `sc`: the statements it
    becomes (the lifted ones first) and the scope after it. `rt` is the
    function's result type, if it has exactly one. -/
def fstmt (tt : TypeTable) (st : SigTable) (rt : Option GoType) (sc : Scope) :
    SStmt → Except Refusal (List GoStmt × Scope)
  | .varDecl x t => do
      if x == "_" then refuse "varDecl" "the blank identifier as a var name"
      else
        nameOk tt sc "varDecl" x
        let g ← resolve tt t
        if zeroable g then return ([.varDecl x g], sc.declare x (some t))
        else refuse "varDecl" "a type whose zero value is nil (a pointer or a slice)"
  -- `var a, b T`: one `varDecl` each.
  | .varSpec xs t [] => do
      let g ← resolve tt t
      if zeroable g then varDecls tt t g sc xs
      else refuse "varSpec" "a type whose zero value is nil (a pointer or a slice)"
  -- `var x T = e`: `x := e`, the value given the type `T`.
  | .varSpec [x] t [e] => do
      if x == "_" then refuse "varSpec" "the blank identifier as a var name"
      else
        nameOk tt sc "varSpec" x
        let g ← resolve tt t
        let (pre, sc1, v, _) ← rhs tt st sc "varSpec" e
        let v ← typedLit "varSpec" g v
        return (pre ++ [.define x v], sc1.declare x (some t))
  | .varSpec _ _ _ => refuse "varSpec"
      "several names with initial values (want one `var x T = e` for each name)"
  -- `var x = e`: `x := e`.
  | .varInit x e => do
      if x == "_" then refuse "varInit" "the blank identifier as a var name"
      else
        nameOk tt sc "varInit" x
        let (pre, sc1, v, ty) ← rhs tt st sc "varInit" e
        let v ← typedLit "varInit" .int v
        return (pre ++ [.define x v], sc1.declare x ty)
  -- A local constant yields no statement, so `fstmts` folds it before a
  -- statement reaches here; see `constStep`.
  | .constDecl _ _ => refuse "constDecl"
      "a local constant outside a statement list (`fstmts` folds one)"
  | .typedConst _ _ _ => refuse "constDecl"
      "a local constant outside a statement list (`fstmts` folds one)"
  | .define [] [] => refuse "rejectStmt"
      "a statement the grammar's builders refused: a `for` header that is not the counted loop, an expression statement that is not a call, a `:=` name that is not an identifier, a `var` type that is not a basic type name, or a `const` that is not `const x = e`"
  | .define [x] [e] => do
      if x == "_" then refuse "define" "the blank identifier as the only name (no new variable)"
      else
        nameOk tt sc "define" x
        -- A bare constant gets Go's default type for an integer constant.
        let (pre, sc1, v, ty) ← rhs tt st sc "define" e
        let v ← typedLit "define" .int v
        return (pre ++ [.define x v], sc1.declare x ty)
  -- `a, b := bits.F(…)`: the new names declared as `uint64`, then the tuple.
  | .define [x1, x2] [.call (.sel (.ident "bits") F) args] => do
      match builtin? F with
      | some (b, n) =>
          if args.length != n then
            refuse "define" s!"bits.{F} with {args.length} arguments (want {n})"
          else do
            let gs ← fexprs tt sc args
            let isNew := fun x => x != "_" && !sc.inBlock x
            if [x1, x2].any (fun x => isNew x && gs.any (fun g => g.vars.contains x)) then
              refuse "define" s!"a name declared by `:=` that bits.{F}'s arguments also read"
            else
              let decls := [x1, x2].filter isNew
              let (ds, sc1) ← varDecls tt (.basic "uint64") .uint64 sc decls
              return (ds ++ [.tuple [← tupleTarget tt sc1 (.ident x1), ← tupleTarget tt sc1 (.ident x2)]
                b gs], sc1)
      | none => refuse "define" s!"bits.{F} (want Mul64, Add64 or Sub64)"
  -- `a, b := f(…)` with several results: the call into a temporary holding
  -- the struct of results, then each result read out of it.
  | .define xs [e] => do
      match ← topCall tt st sc "define" e with
      | some (pre, sc1, k, gs) => do
          let ts ← resultsOf sc1 "define" k xs.length
          let (tmp, sc2) := sc1.fresh (.strct (resFields 0 ts))
          let (gs2, sc3) ← unpackDefine tt tmp sc2 xs ts 0
          return (pre ++ GoStmt.callTo (some (.var tmp)) k gs :: gs2, sc3)
      | none => refuse "define" "one name and one value"
  | .define _ _ => refuse "define" "one name and one value"
  | .assign [l] [e] => do
      let (pre, sc1, v, _) ← rhs tt st sc "assign" e
      match l with
      | .ident "_" =>
          refuse "assign" "assignment to the blank identifier (the evaluated tree has no discard)"
      | .index (.ident x) i =>
          match nameType tt sc1 x with
          | some (.slice t) =>
              return (pre ++ [.assignIdx (.var x) (← fexpr tt sc1 i) (← typedLit "assign" t v)], sc1)
          | _ => do
              let (p, t) ← target tt sc1 l
              return (pre ++ [.store p (← typedLitOpt "assign" t v)], sc1)
      | _ => do
          let (p, t) ← target tt sc1 l
          let v' ← typedLitOpt "assign" t v
          match p with
          | .var x => return (pre ++ [.assign x v'], sc1)
          | p => return (pre ++ [.store p v'], sc1)
  -- No local is named `bits` (`nameOk`), so `bits` is the package.
  | .assign [l1, l2] [.call (.sel (.ident "bits") F) args] => do
      match builtin? F with
        | some (b, n) =>
            if args.length != n then
              refuse "assign" s!"bits.{F} with {args.length} arguments (want {n})"
            else return ([.tuple [← tupleTarget tt sc l1, ← tupleTarget tt sc l2] b
              (← fexprs tt sc args)], sc)
        | none => refuse "assign" s!"bits.{F} (want Mul64, Add64 or Sub64)"
  -- `a, b = f(…)` with several results.
  | .assign ls [e] => do
      match ← topCall tt st sc "assign" e with
      | some (pre, sc1, k, gs) => do
          let ts ← resultsOf sc1 "assign" k ls.length
          let (tmp, sc2) := sc1.fresh (.strct (resFields 0 ts))
          let gs2 ← unpackAssign tt sc2 tmp ls 0
          return (pre ++ GoStmt.callTo (some (.var tmp)) k gs :: gs2, sc2)
      | none =>
          refuse "assign" "one target and one value, or two targets and bits.Mul64, Add64 or Sub64"
  | .assign _ _ =>
      refuse "assign" "one target and one value, or two targets and bits.Mul64, Add64 or Sub64"
  | .compound op (.ident x) e =>
      match compoundOp? op with
      | some o => do
          match nameType tt sc x with
          | some (.ptr _) => refuse "compound" s!"compound assignment to the pointer {x}"
          | _ => do
              let _ ← target tt sc (.ident x)
              let (pre, sc1, e') ← liftIf tt st sc e
              return (pre ++ [.compound o x (← fvalue tt sc1 "compound" e')], sc1)
      | none => refuse "compound" s!"operator {op}"
  -- `p op= e` for a location `p`: `p = p op e`, `p` read and written once
  -- each (its operands are pure reads).
  | .compound op l e =>
      match compoundOp? op with
      | some o => do
          let (p, _) ← target tt sc l
          let (pre, sc1, e') ← liftIf tt st sc e
          return (pre ++ [.store p (.bin o (placeValue p) (← fvalue tt sc1 "compound" e'))], sc1)
      | none => refuse "compound" s!"operator {op}"
  | .incDec _ _ => refuse "incDec" "increment or decrement statement"
  -- A name in scope never holds a function: `fexpr` refuses a function's
  -- name as a value, and `resolve` has no function types. So a called name
  -- that is not a type or a builtin is a function of the package.
  | .exprStmt (.call (.ident f) args) => do
      if isTypeName tt f || f == "len" || f == "min" || f == "new" then
        refuse "exprStmt" s!"{f}(…) as a statement (want a call of a function)"
      else
        let (pre, sc1, as) ← liftArgsIf tt st sc args
        return (pre ++ [callStmt f (← callArgs st f (← argExprs tt sc1 as))], sc1)
  | .exprStmt (.call (.sel (.ident "bits") F) _) =>
      refuse "exprStmt" s!"bits.{F}(…) as a statement (want a function or a method call)"
  | .exprStmt (.call (.sel r m) args) => do
      let (pre1, sc1, r') ← if keepWhole sc r then pure ([], sc, r) else liftIf tt st sc r
      let (recv, s) ← recvOf tt sc1 "exprStmt" m r'
      let k := s!"{s}.{m}"
      methodKey st "exprStmt" k
      let (pre2, sc2, as) ← liftArgsIf tt st sc1 args
      let gs ← callArgs st k (recv :: (← argExprs tt sc2 as))
      return (pre1 ++ pre2 ++ [callStmt k gs], sc2)
  | .exprStmt _ => refuse "exprStmt" "expression statement (want a call)"
  | .ifReturn c [e] => do
      let (pre, sc1, c') ← liftIf tt st sc c
      let (pre2, _, _) ← liftIf tt st sc1 e
      if !pre2.isEmpty then
        refuse "ifReturn" "a call, new(T) or package variable in a guarded return's value (it would be evaluated whether or not the guard holds)"
      else
        return (pre ++ [.ifReturn (← fexpr tt sc1 c')
          (← typedLitOpt "ifReturn" rt (← retValue tt sc1 e))], sc1)
  | .ifReturn c es => do
      if sc.prog && es.length == sc.resTypes.length && es.length ≥ 2 then do
        let (pre, sc1, c') ← liftIf tt st sc c
        let (pre2, _, vs) ← retValues tt st sc1 sc.resTypes es
        if !pre2.isEmpty then
          refuse "ifReturn" "a call, new(T) or package variable in a guarded return's value (it would be evaluated whether or not the guard holds)"
        else return (pre ++ [.ifReturn (← fexpr tt sc1 c') (packResults vs)], sc1)
      else refuse "ifReturn" "one result"
  | .ifPanic c msg => do
      let (pre, sc1, c') ← liftIf tt st sc c
      return (pre ++ [.ifPanic (← fexpr tt sc1 c') msg], sc1)
  | .forCount i bound body => do
      let (sc0, b) ← loopHead tt sc "forCount" i 0 bound
      let (body', scB) ← fstmts tt st rt sc0 body
      let g ← loopStmt "forCount" i b body'
      return ([g], { sc with next := scB.next, temps := scB.temps, late := scB.late })
  | .forFrom i k bound body => do
      let (sc0, b) ← loopHead tt sc "forFrom" i k bound
      let (body', scB) ← fstmts tt st rt sc0 body
      if stmtsMention i body' then
        refuse "forFrom" "a loop from a constant other than 0 whose body uses its counter"
      else
        let g ← loopStmt "forFrom" i b body'
        return ([g], { sc with next := scB.next, temps := scB.temps, late := scB.late })
  -- A bare `return`: with several named results under `lowerProgFn`, their
  -- values returned together; with one, its value.
  | .ret [] =>
      if sc.prog then
        match sc.resNames with
        | [] => .ok ([.retVoid], sc)
        | [r] => .ok ([.ret (.var r)], sc)
        | rs => .ok ([.ret (packResults (rs.map GoExpr.var))], sc)
      else .ok ([.retVoid], sc)
  | .ret [e] => do
      let (pre, sc1, e') ← liftIf tt st sc e
      return (pre ++ [.ret (← typedLitOpt "ret" rt (← retValue tt sc1 e'))], sc1)
  | .ret es => do
      if sc.prog && es.length == sc.resTypes.length then do
        let (pre, sc1, vs) ← retValues tt st sc sc.resTypes es
        return (pre ++ [.ret (packResults vs)], sc1)
      else refuse "ret" "at most one result"
termination_by structural s => s

/-- A function body, statement by statement, each in the scope the ones
    before it leave, and the scope after the last. A local constant yields
    no statement: it only extends the scope (`constStep`). The operands read
    after a call in one statement are collected in the scope's `late`. -/
def fstmts (tt : TypeTable) (st : SigTable) (rt : Option GoType) :
    Scope → List SStmt → Except Refusal (List GoStmt × Scope)
  | sc, [] => .ok ([], sc)
  | sc, .constDecl x e :: ss => do
      fstmts tt st rt (← constStep tt sc x e) ss
  | sc, .typedConst x t e :: ss => do
      fstmts tt st rt (← typedConstStep tt sc x t e) ss
  | sc, s :: ss => do
      let (gs, sc1) ← fstmt tt st rt sc s
      let sc1 := match lateReads gs with
        | [] => sc1
        | l => { sc1 with late := sc1.late ++ l }
      let (rest, sc2) ← fstmts tt st rt sc1 ss
      return (gs ++ rest, sc2)
termination_by structural _ ss => ss

end

/-- Each name passes `nameOk` as a parameter. -/
def paramNamesOk (tt : TypeTable) : List String → Except Refusal Unit
  | [] => .ok ()
  | x :: xs => do
      nameOk tt { params := [], locals := [] } "param" x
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

/-- A signature's result types, in order, a named group giving one per
    name. -/
def sigResults (sig : SSig) : List SType :=
  sig.results ++ sig.namedResults.flatMap (fun p => p.names.map (fun _ => p.ty))

/-- The result table of a list of signatures, keyed as `Program` keys them. -/
def resultTableOf : List SSig → Except Refusal (List (String × List SType))
  | [] => .ok []
  | sig :: sigs => return (← sigKey sig, sigResults sig) :: (← resultTableOf sigs)

/-- The declarations named results start as: `var r T` for each name, in
    order, `T` its group's type. Go's named results are locals initialised to
    their zero values, which is what `var r T` declares. -/
def resultDecls : List SParam → List SStmt
  | [] => []
  | p :: ps => p.names.map (fun r => SStmt.varDecl r p.ty) ++ resultDecls ps

/-- Does the statement return a value (`return e…` or `if c { return e… }`)?
    With named results only a bare `return` is lowered by `lowerFn`. -/
def returnsValue : SStmt → Bool
  | .ret (_ :: _) | .ifReturn _ (_ :: _) => true
  | _ => false

/-! ### Package declarations

  A package's constants and variables: `const x = e`, `const x T = e`
  (each folded as a local constant is) and `var x = &T{…}` (a package
  variable of type `*T`, whose cell starts as the struct literal `T{…}`,
  every field a constant). The grammar parses the constants; it has no rule
  for `var x = e`, so a variable is given as `SStmt.varInit` or as the
  statement `x := &T{…}`, which the grammar parses. Any other declaration
  is refused. A constant may use the constants declared before it. -/

/-- `pk` with the package variable `var x = e` added: `e` must be `&T{…}`
    for a struct type `T`, every field a constant. -/
def pkgVar (tt : TypeTable) (sc : Scope) (pk : Pkg) (x : String) (e : SExpr) :
    Except Refusal Pkg := do
  nameOk tt sc "varInit" x
  match e with
  | .addrOf (.composite (some t) elems) => do
      match ← fexpr tt sc (.composite (some t) elems) with
      | .strctLit fs =>
          return { pk with globals := (x, .ptr t) :: pk.globals,
                           inits := pk.inits ++ [(x, .strctLit fs)] }
      | _ => refuse "varInit" s!"the package variable {x} (want `var {x} = &T\{…}` for a struct type T)"
  | _ => refuse "varInit" s!"the package variable {x} (want `var {x} = &T\{…}` for a struct type T)"

/-- `pk` with the package declarations `ds` added, in order. -/
def pkgDeclsFrom (tt : TypeTable) : Pkg → List SStmt → Except Refusal Pkg
  | pk, [] => .ok pk
  | pk, d :: ds => do
      let sc : Scope := { params := [], locals := [], pkg := pk }
      let pk' ← match d with
        | .constDecl x e => do
            nameOk tt sc "constDecl" x
            match ← foldConst x sc.constVals e with
            | .ofNat k => pure { pk with consts := (x, k, none) :: pk.consts }
            | k => refuse "constDecl" s!"the constant {x} is negative ({k})"
        | .typedConst x t e => do
            let sc' ← typedConstStep tt sc x t e
            pure sc'.pkg
        | .varInit x e => pkgVar tt sc pk x e
        | .define [x] [e] => pkgVar tt sc pk x e
        | _ =>
            refuse "pkgDecl"
              "a package declaration other than `const x = e`, `const x T = e` or `var x = &T{…}`"
      pkgDeclsFrom tt pk' ds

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

/-- A package's `Pkg`: the result types of its functions, from their
    signatures, and its constants and variables, from its declarations
    (`Lower.pkgDeclsFrom`). -/
def pkgOf (tt : TypeTable) (sigs : List Surface.SSig) (ds : List Surface.SStmt) :
    Except Refusal Pkg := do
  Lower.pkgDeclsFrom tt { results := ← Lower.resultTableOf sigs } ds

/-- The value of `pkgOf tt sigs ds` when it succeeds; the proof is `by decide`. -/
def pkgOfd (tt : TypeTable) (sigs : List Surface.SSig) (ds : List Surface.SStmt)
    (h : (pkgOf tt sigs ds).isOk = true) : Pkg :=
  match hl : pkgOf tt sigs ds with
  | .ok v => v
  | .error _ => absurd h (by rw [hl]; simp [Except.isOk, Except.toBool])

/-- The names of a signature's named results, in order; empty when the
    results are unnamed. When the body ends, the results are the values of
    these locals. -/
def resultNames (sig : Surface.SSig) : List String :=
  sig.namedResults.flatMap (·.names)

/-- Translate a function, its signature and its body, onto a `GoFunc`, or
    refuse: `lowerFn` and `lowerProgFn` with the package `pk` and `prog`
    saying how results are returned.

    Named results (`func Add64(x, y, carry uint64) (sum, carryOut uint64)`)
    are locals: each becomes `varDecl r T` at the start of the body, in
    order (`Lower.resultDecls`), so it holds its zero value until assigned.
    Without `prog`, a bare `return` is `retVoid` and the results are read
    from those locals (`resultNames`); a `return e` in such a function, and
    several unnamed results, are refused. With `prog`, the function is for a
    `Program`, whose callers need its results: a bare `return` returns the
    named results, and several results are returned together as a struct
    with fields `%r0`, `%r1`, … (`Lower.resField`), which a caller's
    `a, b := f(…)` reads back by position.

    Last, every operand read next to a lifted call in the same statement
    (`Lower.lateReads`) must be one no call can change (`Lower.stable`), given the locals whose
    address the body takes; see "Lifting". -/
def lowerFnCore (pk : Pkg) (prog : Bool) (tt : TypeTable) (st : SigTable) (sig : Surface.SSig)
    (body : List Surface.SStmt) : Except Refusal GoFunc := do
  let (ps, pts) ← Lower.params tt (Lower.sigParams sig)
  let nrs := sig.namedResults
  if !prog && sig.results.length > 1 then Lower.refuse "results" "at most one result"
  else if !sig.results.isEmpty && !nrs.isEmpty then
    Lower.refuse "results" "unnamed and named results together"
  else if !Lower.distinct (resultNames sig) then
    Lower.refuse "results" "two named results share a name"
  else if !prog && !nrs.isEmpty && body.any Lower.returnsValue then
    Lower.refuse "ret" "a return with values in a function with named results (want a bare return)"
  else do
    let resTys ← (if prog then Lower.sigResults sig else sig.results).mapM (Lower.resolve tt)
    let rt : Option GoType := match resTys with
      | [r] => some r
      | _ => none
    let sc : Lower.Scope :=
      { params := pts, locals := [], pkg := pk, prog := prog, resTypes := resTys,
        resNames := resultNames sig }
    let (b, sc') ← Lower.fstmts tt st rt sc (Lower.resultDecls nrs ++ body)
    let names := ps.map Prod.fst
    if Lower.distinct names && addrShadowFree names b then
      if sc'.late.all (Lower.stable (GoStmt.addrRootsList b)) then
        return { params := ps, body := b }
      else
        Lower.refuse "func" ("an operand read next to a call in the same statement, which a call " ++
          "could change (Go leaves the order of the two unspecified)")
    else
      Lower.refuse "func" ("a name whose address is taken is declared more than once, " ++
        "or two parameters share a name")

/-- Translate a function, its signature and its body, onto a `GoFunc`, or
    refuse. The receiver, when there is one, is the first parameter. `st`
    gives the parameter types of the functions it calls, for an untyped
    constant argument. It knows no package names (`Pkg`), so a call used as
    a value, `new(T)`, `&T{…}` and a package name are refused, and several
    results are refused; see `lowerFnCore`. -/
def lowerFn (tt : TypeTable) (st : SigTable) (sig : Surface.SSig) (body : List Surface.SStmt) :
    Except Refusal GoFunc :=
  lowerFnCore {} false tt st sig body

/-- Translate a function of a program: `lowerFn` with the package's result
    types, constants and variables (`pk`, from `pkgOf`), so that calls used
    as values, `new(T)`, `&T{…}` and package names are lowered, and with
    several results returned together (see `lowerFnCore`). -/
def lowerProgFn (pk : Pkg) (tt : TypeTable) (st : SigTable) (sig : Surface.SSig)
    (body : List Surface.SStmt) : Except Refusal GoFunc :=
  lowerFnCore pk true tt st sig body

/-- The value of `lowerFn tt st sig body` when it succeeds. The proof is
    `by decide` (or `decide +kernel`) at each use: a refused translation fails
    there, at elaboration. -/
def loweredFn (tt : TypeTable) (st : SigTable) (sig : Surface.SSig) (body : List Surface.SStmt)
    (h : (lowerFn tt st sig body).isOk = true) : GoFunc :=
  match hl : lowerFn tt st sig body with
  | .ok v => v
  | .error _ => absurd h (by rw [hl]; simp [Except.isOk, Except.toBool])

/-- The value of `lowerProgFn pk tt st sig body` when it succeeds; the proof
    is `by decide` (or `decide +kernel`). -/
def loweredProgFn (pk : Pkg) (tt : TypeTable) (st : SigTable) (sig : Surface.SSig)
    (body : List Surface.SStmt) (h : (lowerProgFn pk tt st sig body).isOk = true) : GoFunc :=
  match hl : lowerProgFn pk tt st sig body with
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

/-- `lowerProgFn` when it succeeds, and the empty function when it refuses,
    as `lowerFnOrEmpty` is for `lowerFn`. -/
def lowerProgFnOrEmpty (pk : Pkg) (tt : TypeTable) (st : SigTable) (sig : Surface.SSig)
    (body : List Surface.SStmt) : GoFunc :=
  match lowerProgFn pk tt st sig body with
  | .ok v => v
  | .error _ => { params := [], body := [] }

end Go
