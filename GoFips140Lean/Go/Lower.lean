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

  **Recognised by name.** `len`, `min` and the eight basic type names are
  ordinary identifiers in the surface tree, called like any function, as
  go/parser reads them. `lower` recognises them by identifier and arity:
  `len(e)` → `.len`, `min(a, b)` → `.min2`, and `T(e)` for one of the eight
  types → `.conv`. Any other call is refused, `uint16(e)` among them (a
  `uint16` is a basic type, but one no conversion targets). So a grammar
  that produces calls generically needs no change here.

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

/-- One of the basic type names of today's fragment: the eight integer
    types the refusals below name, and `uint16`, which a value is read as
    and widened from (`uint64(x)`) and nothing else. No conversion to
    `uint16` is lowered: `expr` and `namedConv` refuse `uint16(e)`. -/
def basicType? : String → Option GoType
  | "byte" => some .byte
  | "uint8" => some .uint8
  | "uint16" => some .uint16
  | "uint32" => some .uint32
  | "uint64" => some .uint64
  | "int8" => some .int8
  | "int32" => some .int32
  | "int64" => some .int64
  | "int" => some .int
  | _ => none

/-- A predeclared type name, as a whole function sees it (`resolve`): the
    basic types, `uint`, which is `uint64` on the 64-bit target
    Prelude assumption (A1) fixes, `error` and `bool`. `lower`, which reads
    `var x T` without a type table, keeps to the basic ones (`basicType?`). -/
def typeName? (n : String) : Option GoType :=
  match basicType? n with
  | some t => some t
  | none =>
      if n == "uint" then some .uint64 else if n == "error" then some .error
      else if n == "bool" then some .bool else none

/-- A binary operator, by Go's spelling. `/`, `%`, `&&` and `||` are absent:
    `GoBinOp` had none of them when `lower` was written, and `lower` keeps
    refusing them; a whole function (`fBinOp?`) has all four. -/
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

/-- A `var x T` type: a basic type (`basicType?`), the eight integer types
    the refusal names or `uint16`, whose zero value `var x uint16` declares.
    (The refusal's text predates `uint16` and is kept as the tests pin it.) -/
def varType : SType → Except Refusal GoType
  | .basic n =>
      match basicType? n with
      | some t => .ok t
      | none => refuse "varDecl" s!"type {n} (want one of the eight basic types)"
  | _ => refuse "varDecl" "type (want one of the eight basic types)"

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
          -- No conversion to `uint16` is lowered (Go/Semantics.lean refuses
          -- every one too); the refusal is the one it had before `uint16`
          -- was a basic type.
          | some .uint16 => refuse "call" s!"call of {n} (want len, min or a conversion)"
          | some t => return .conv t a
          | none => refuse "call" s!"call of {n} (want len, min or a conversion)"
      | _, _ => refuse "call" "callee or arity (want len(e), min(a, b) or T(e))"
  | .sel _ f => refuse "sel" s!"selector .{f}"
  | .composite _ _ => refuse "composite" "composite literal"
  | .addrOf _ => refuse "addrOf" "address-of"
  | .typeExpr _ => refuse "typeExpr" "type in expression position"
  | .deref _ => refuse "deref" "dereference (the evaluated tree has no pointers)"
  | .sliceExpr _ _ _ =>
      refuse "sliceExpr" "a slice expression (only `lowerFn`, which knows the operand's type, translates one)"
  | .rangeOf _ => refuse "rangeOf" "`range` outside a `for` header"
  | .str _ => refuse "str" "a string constant (only `errors.New` takes one, in `lowerFn`)"
  | .callSpread _ _ => refuse "callSpread" "a call with a spread argument (only `lowerProgFn` translates `append(s, xs...)`)"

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
  | .forRange _ _ _ _ =>
      refuse "forRange" "a range loop (only `lowerFn`, which knows the operand's type, translates one)"
  | .brk _ => refuse "brk" "`break` (only `lowerFn`, which knows the enclosing loops, translates one)"
  | .cont _ => refuse "cont" "`continue` (only `break` leaves a loop early)"
  | .ifThen _ _ => refuse "ifThen" "an `if` block (only `lowerFn` translates `if c { break }`)"
  | .ifElse _ _ _ => refuse "ifElse" "an `if` with an `else` (only `lowerFn` translates one)"
  | .forCond _ _ => refuse "forCond" "a condition loop (only `lowerFn` translates one)"
  | .forThree _ _ _ _ =>
      refuse "forThree" "a three-clause loop that is not the counted loop (only `lowerFn` translates one)"
  | .switch _ _ => refuse "switch" "a `switch` (only `lowerFn` translates one)"
  | .caseOf _ _ => refuse "caseOf" "a `case` clause outside a `switch`"
  | .dflt _ => refuse "dflt" "a `default` clause outside a `switch`"
  | .panic _ => refuse "panic" "a `panic` statement (only `lowerFn` translates one)"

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
    for a slice `assignIdx` (the store slice) under `lowerFn` and a store
    to the heap-slice place `sliceIdx x i` under `lowerProgFn`. Any other
    type is refused.
  * `x[lo:hi]` is `slice x lo hi` for a slice or a pointer to an array, and
    `slice (addr x) lo hi` for a local array, which is then moved to the
    heap (see "Arrays on the heap"); an absent `lo` is 0 and an absent `hi`
    `len(x)` or the array's length. `len` of an array or of a pointer to
    one is that length, a constant `int`; `cap(s)` is `cap s`.
  * `make([]T, k)` with a constant `k`, as a whole right-hand side, is
    `makeSlice T k`; `copy(d, s)` as a statement, or as `n := copy(d, s)`,
    is `copyTo`. In a program, `x = append(…)`, `x := append(…)` and
    `return append(…)` are `appendTo` or `appendSpread`; see "`append`,
    n-way assignment, `switch` and a bare `return`".
  * `for k, v := range e { … }` and `for k := range e { … }` are `forRange`
    over an array, a slice or an array literal (built in a temporary first);
    `break` inside a loop is `brk`, and `if c { break }` is `brkIf c`.
    Any other `if` block, with or without `else`, is `ifElse`; `for c { … }`
    is `forCond`, nothing lifted out of its condition; `switch` is an
    `ifElse` chain; `panic("msg")` is `ifPanic` on `true`. `continue` and a
    label are refused.
  * `l1, l2 = e1, e2` is `store2`, its calls lifted in Go's order (the
    targets' index operands, then the values), and with three or more
    targets `storeN`; `a, b := e1, e2` binds the names after computing every
    value.
  * `/` and `%` are `div` and `mod`, signed or unsigned. `errors.New(s)`
    for a constant string is `errNew s`, and `nil` the nil `error`.
  * A slice whose element type lowering knows never goes where a slice of
    another element type is wanted (`sliceOk`, also for `copy` and
    `append`): the evaluator does not tell them apart. Lowering knows it for
    a name, a slice of a name, `make`, a slice literal, and a slice of a
    field or element, which is refused when its element type is not known
    (`slicedElem?`). A slice whose element type it does not know (a slice
    read out of a field, say) is not checked.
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
  * `x, y = bits.F(…)` is `tuple`, with `_` as `none`. In a package whose
    package table holds `bits` (its link function `RotateLeft64`), a call
    `bits.F(…)` used as a value is a call into that package, lifted like
    any other (`lift`); the tuple assignment is unchanged.
  * `f(args)` as a statement is `call "f"`, and `r.M(args)` with `r : *S` is
    `call "S.M"` with `r` first, the receiver being the first parameter of a
    method (`Go/Program.lean`); with `r : S`, an addressable local, the
    receiver passed is `&r`, as Go passes it to a method on `*S`.
  * A bare untyped constant takes the type of where it goes, as Go converts
    it implicitly: `out1[1] = 0xffffffff00000000` on `out1 : *[4]uint64`
    stores `conv uint64 (lit …)`, a constant argument is converted to its
    parameter's type (from the package's signature table, or for another
    package's function from the package table), a negated constant argument
    `-n` too, as `neg (conv T (lit n))`, refused when out of range for `T`
    (`typedArg`; `bits.RotateLeft64(v1, -19)` passes the `int` -19), a constant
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
    field present and in declaration order. `T{}` is `T`'s zero value,
    every field written out (`zeroLit`), and `x := T{}` is `var x T`.
  * In a program, given the package's type declarations (`Pkg.decls`), a
    place may be a field of a field or of an element (`&v.X.l0`,
    `v.X.l0`, `&a[i].f`, `&v.f[i]`), followed through the declared types
    (`splace`), and a method may be called on one (`v.X.M(…)` is
    `call "Element.M"` with `&v.X` first when `X : Element`).
  * `l == r` and `l != r` are refused on an operand whose type holds a
    slice (`cmpOk`); arrays, structs and pointers are compared by the
    evaluator. `a && b` is `bin and a b` on bools, both operands
    evaluated, and nothing is lifted out of `b`.
  * `for _, x := range e` ranges with a fresh temporary as the key.
  * A call of a variadic function (`Pkg.variadic`) passes its trailing
    arguments as one slice literal, a fresh array (`callArgsP`); a call of
    another function of the package must have one argument per parameter.
    In a package that asks for it (`Pkg.heapStructs`), struct locals whose
    address is taken live on the heap (see "Locals on the heap").

  **Calls, allocation and package variables** (see "Lifting"). A call that
  returns a value, `new(T)`, `&T{…}` and a package variable are lifted out
  of the expression they occur in into fresh temporaries, which the
  evaluator then reads as ordinary locals. Only `lowerProgFn`, which is given
  the package's result types and variables (`Pkg`), can lower them; with no
  package (`lowerFn`) each is refused as before. A call `p.F(…)` into another
  package resolves through the `Pkg`'s package table (`PkgTable`) to the
  function `p.F` of a program linked from several packages.

  Names are checked too: an identifier that is neither a parameter, a local,
  a local constant declared before it, nor a name of the package's `Pkg`, is
  a package-level name the translation does not know, which is refused.

  For pointers and addresses it refuses what the evaluator would refuse,
  rather than emit it: a frame pointer stored in a variable or returned from
  a local's address, a pointer or slice `var` (no `nil`), and a body that
  takes the address of a name it declares twice (`addrShadowFree`, a
  defensive check the evaluator makes too; see Go/Analysis.lean). It refuses
  a loop the evaluator's bound check would refuse, each case by name; `bits.F`
  outside a tuple assignment, in a package that does not import `bits`; and
  any type the table does not hold. It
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

/-- A function of another package as a caller sees it: its parameter types
    and its result types, resolved against that package's own type table
    (`extTable`). -/
abbrev ExtFn := List GoType × List GoType

/-- The packages a body may call into, by the name the body calls them by
    (`subtle`, `byteorder`), each with its functions keyed by unqualified
    name (`ConstantTimeCompare`) as a caller sees them (`ExtFn`). A call
    `p.F(…)`, where `p` is no parameter, local, constant or package variable,
    is a call of the function `p.F` of a program linked from several packages
    (`qualify` and `linkFuncs` in Go/Program.lean). The parameter types type
    a constant argument, as `SigTable` does for the package's own functions,
    and check a slice argument's element type; the result types type the
    temporary a call used as a value is lifted into. `math/bits` is in it
    only for its link functions (`RotateLeft64`), called as values:
    `x, y = bits.F(…)` keeps its own translation, the tuple assignment. -/
abbrev PkgTable := List (String × List (String × ExtFn))

/-- What a function body sees of its package besides types and parameter
    types, for `lowerProgFn`:

    * `results`: each function's result types, keyed as `Program` keys it.
      A lifted call's temporary takes its callee's result type, and a call
      with several results is unpacked by position.
    * `globals`: each package variable with its declared type. A use of one
      is `global x`, the variable's own value (a pointer to its cell for
      `var x = &T{…}`); for `var x = errors.New("…")`, of type `error`, the
      error is read out of the cell `global x` points to
      (`Scope.isErrVar`).
    * `consts`: each package constant with its folded value, and its type
      when it is typed. A use is `lit k`, or `conv T (lit k)` when typed.
    * `inits`: each package variable's initialiser, in declaration order, as
      `runProgWith` takes them.
    * `imports`: the other packages the body may call into (`PkgTable`).
    * `name`: the package's name, when the body is for a program linked
      from several packages (`runPkgs`). Linking qualifies every function
      and package variable with its package's name and does not rewrite
      bodies, so a body then calls its own package's functions and reads its
      package variables by their qualified names (`Pkg.qual`). With no name,
      the names are as `Program` keys a single package.
    * `variadic`: the package's variadic functions, keyed as `Program` keys
      them. A call of one passes its trailing arguments as a slice literal
      (`sliceLit`), as Go does; see `callArgsP`.
    * `decls`: the package's type declarations as written, for the
      selectors and receivers whose types lowering follows by name: a field
      of a field (`&v.X.l0`), and a method called on a field (`v.X.M(…)`,
      keyed by the field's declared type name). Empty, such a selector is
      refused.
    * `heapStructs`: whether the struct locals whose address the body takes
      live on the heap, as the arrays do (see `promoteLocals`).
    * `tables`: each package variable `var x = [N]T{…}` (an array of an
      integer type, every element a constant), or `var x = []T{…}` (the same
      for a slice literal, `T` an integer type or `uint16`), with its length
      and element type. Its cell holds the array (its initialiser in
      `inits` is the slice literal of its elements, which `allocGlobals`
      stores as the array). The only use lowered is an element read `x[i]`
      (`liftTable`); every other use is refused, so no translation writes
      the cell or lets its address out, and the array keeps its initial
      value for the whole run.
    * `readOnly`: functions the package's bodies call, each by the name a
      body calls it (`byteorder.BEUint64`) with its lowered body. Lowering
      checks each body with `Analysis.readOnly` and refuses the function
      being lowered if one is not read-only (`lowerFnCore`). An operand read
      next to calls in one statement is then left out of the order check
      when every call among that statement's lowered statements is of one
      of these names (`Lower.readOnlyCalls`): such a callee writes nothing its
      caller can see, so Go's two orders of the read and the call agree.
      They agree on the values and the state of a run that completes; when
      both the read and the call can stop the run, the stop reported is the
      call's. The rule is sound only for a program that links each listed
      name to a read-only body: lowering checks the listed bodies, and
      `Lower.readOnlyLinked` is the check, against the linked program, that
      establishes it. Empty, every translation is what it was before the
      field existed.

    `pkgOf` builds one from a package's signatures and declarations, with no
    imports and no name, and the variadic functions marked; `withImports`,
    `withName`, `withTypes`, `withHeapStructs` and `withReadOnly` add the
    rest. -/
structure Pkg where
  results : List (String × List Surface.SType) := []
  globals : List (String × Surface.SType) := []
  consts : List (String × Nat × Option GoType) := []
  inits : List (String × GoExpr) := []
  imports : PkgTable := []
  name : Option String := none
  variadic : List String := []
  decls : List Surface.STypeDecl := []
  heapStructs : Bool := false
  tables : List (String × Nat × GoType) := []
  readOnly : List (String × GoFunc) := []

/-- Is the function read-only: does its body write nothing its caller can
    see (`GoStmt.readOnlyList`, Go/Analysis.lean)? Stated here, where
    `GoFunc` is defined in scope. -/
def Analysis.readOnly (f : GoFunc) : Bool := GoStmt.readOnlyList f.body

/-- `pk` with the functions `fs` its bodies call listed as read-only, each
    by the name a body calls it with its lowered body. -/
def Pkg.withReadOnly (pk : Pkg) (fs : List (String × GoFunc)) : Pkg := { pk with readOnly := fs }

/-- `pk` with the packages `pt` it may call into. -/
def Pkg.withImports (pk : Pkg) (pt : PkgTable) : Pkg := { pk with imports := pt }

/-- `pk` for a program linked from several packages, as the package `n`. -/
def Pkg.withName (pk : Pkg) (n : String) : Pkg := { pk with name := some n }

/-- `pk` with its type declarations as written, `ds`. -/
def Pkg.withTypes (pk : Pkg) (ds : List Surface.STypeDecl) : Pkg := { pk with decls := ds }

/-- `pk` with its struct locals whose address the body takes on the heap. -/
def Pkg.withHeapStructs (pk : Pkg) : Pkg := { pk with heapStructs := true }

/-- The name a body uses for its own package's function or package variable
    `x`: qualified with the package's name when it has one. -/
def Pkg.qual (pk : Pkg) (x : String) : String :=
  match pk.name with
  | none => x
  | some p => qualify p x

namespace Lower

open Surface

/-- One of the eight basic types: the targets of a named integer conversion. -/
def isIntType : GoType → Bool
  | .byte | .uint8 | .uint32 | .uint64 | .int8 | .int32 | .int64 | .int => true
  | _ => false

/-- The refusal for a type name that is neither basic nor declared. -/
def unknownType {α : Type} : Option String → String → Except Refusal α
  | none, n => refuse "named" s!"type {n} (not in the package's type table)"
  | some p, n => refuse "named" s!"type {p}.{n} (from another package, not in the type table)"

mutual

/-- A surface type, resolved against a type table. `bool` is read as the
    grammar writes it, a basic type name. -/
def resolve (tt : TypeTable) : SType → Except Refusal GoType
  | .basic n =>
      match basicType? n with
      | some t => .ok t
      | none =>
          if n == "bool" then .ok .bool
          else refuse "basic" s!"type {n} (want one of the eight basic types)"
  | .named p n =>
      match p, basicType? n with
      | none, some t => .ok t
      | none, none =>
          match tt.lookup n with
          | some t => .ok t
          | none =>
              match typeName? n with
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

/-- The fields of the struct a surface type is, as written: a struct type
    written out, or a type name whose declaration in `pk.decls` is one. -/
def structFields? (pk : Pkg) : SType → Option (List (String × SType))
  | .strct fs => some fs
  | .named none n =>
      match declOf pk.decls n with
      | some (.strct fs) => some fs
      | _ => none
  | _ => none

/-- The element type of the array a surface type is, as written: an array
    type written out, or a type name whose declaration in `pk.decls` is
    one. -/
def arrayElem? (pk : Pkg) : SType → Option SType
  | .array _ t => some t
  | .named none n =>
      match declOf pk.decls n with
      | some (.array _ t) => some t
      | _ => none
  | _ => none

mutual

/-- A surface type, resolved against a package's declarations, which may
    refer to one another in any order. `k` bounds the work, so a cyclic
    declaration is refused instead of looping. -/
def resolveDecl (ds : List STypeDecl) : Nat → SType → Except Refusal GoType
  | 0, _ => refuse "named" "type declarations nested deeper than the bound (a cycle?)"
  | _ + 1, .basic n =>
      match basicType? n with
      | some t => .ok t
      | none =>
          if n == "bool" then .ok .bool
          else refuse "basic" s!"type {n} (want one of the eight basic types)"
  | k + 1, .named p n =>
      match p, basicType? n with
      | none, some t => .ok t
      | none, none =>
          match declOf ds n with
          | some t => resolveDecl ds k t
          | none =>
              match typeName? n with
              | some t => .ok t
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

/-- The type names of Go's universe block. A package may declare a type of
    one of these names, which then shadows the predeclared type throughout
    the package; `resolve` and `resolveDecl` read a basic name as the
    predeclared type without consulting the table, so such a declaration is
    refused (`typeTableFrom`) rather than silently ignored. -/
def predeclaredTypeName (n : String) : Bool :=
  ["bool", "byte", "rune", "string", "error",
   "int", "int8", "int16", "int32", "int64",
   "uint", "uint8", "uint16", "uint32", "uint64", "uintptr",
   "float32", "float64", "complex64", "complex128",
   "any", "comparable"].contains n

/-- The predeclared identifiers of go1.24.7's universe block: the type
    names (`predeclaredTypeName`), the constants `true`, `false`, `iota`
    and `nil`, and the builtin functions. A package-level declaration under
    any of them shadows the predeclared meaning throughout the package;
    lowering reads such a name as the predeclared type, constant or builtin
    without consulting the package, so every such declaration is refused by
    name (`declNameOk`). -/
def predeclaredIdent (n : String) : Bool :=
  predeclaredTypeName n ||
  ["true", "false", "iota", "nil",
   "append", "cap", "clear", "close", "complex", "copy", "delete", "imag", "len",
   "make", "max", "min", "new", "panic", "print", "println", "real", "recover"].contains n

/-- A package-level declaration of kind `kind` (`func`, `var`, `const`,
    `type`) may not be named `n` when `n` is a predeclared identifier. -/
def declNameOk (c kind n : String) : Except Refusal Unit :=
  if predeclaredIdent n then
    refuse c s!"{kind} {n}, which redeclares a predeclared identifier (lowering reads the name as the predeclared one)"
  else .ok ()

/-- The table for a declaration list from position `ds` on, each name with
    its resolved type. `all` is the whole list, which names may refer to. A
    declaration whose name is a predeclared type name
    (`predeclaredTypeName`), or any other predeclared identifier
    (`declNameOk`), is refused: lowering would keep reading the name as the
    predeclared one, and Go reads it as the declaration. -/
def typeTableFrom (all : List STypeDecl) : List STypeDecl → Except Refusal TypeTable
  | [] => .ok []
  | d :: ds => do
      let (c, n, t) := match d with
        | .defn n t => ("defn", n, t)
        | .alias n t => ("alias", n, t)
      if predeclaredTypeName n then
        refuse c s!"type {n}, which redeclares a predeclared type name (lowering reads the name as the predeclared type)"
      else do
        declNameOk c "type" n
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
    which `lowerFnCore` checks no call could have changed, each group with
    the statements that one statement became, whose calls `lowerFnCore`
    looks at (`readOnlyCalls`); `prog` says
    whether several results are returned as one struct (`lowerProgFn`); and
    `resTypes` and `resNames` are the function's result types and the names
    of its named results. `loop` says whether the statement being
    translated is inside a loop body, where `break` may stand. `bools`
    lists, in a program, the parameters and the locals declared with the
    type `bool`, so that arithmetic on one, or its conversion to an integer
    type, is refused by name, as Go's type checker refuses it (the evaluator
    refuses it too, and any other `bool` operand it meets: `binVal`,
    `convVal`). It is empty under `lowerFn` and in a function with no `bool`
    name, and costs that function nothing. -/
structure Scope where
  params : List (String × SType)
  locals : List (String × Option SType)
  consts : List (String × Nat) := []
  pkg : Pkg := {}
  next : Nat := 0
  temps : List String := []
  outer : Nat := 0
  late : List (List GoStmt × List GoExpr) := []
  prog : Bool := false
  resTypes : List GoType := []
  resNames : List String := []
  loop : Bool := false
  bools : List String := []

/-- The declared type of `x` (`some none` for a `:=` local), or `none` when
    `x` is not in scope. -/
def Scope.find (sc : Scope) (x : String) : Option (Option SType) :=
  match sc.params.lookup x with
  | some t => some (some t)
  | none => sc.locals.lookup x

/-- Is `x` in scope? -/
def Scope.has (sc : Scope) (x : String) : Bool := (sc.find x).isSome

/-- The scope with the names `xs` noted as `bool`s (`bools`) when their type
    `g` is `bool`, in a program; unchanged otherwise. Under `lowerFn` no name
    is noted, so its translations cost what they cost before; the evaluator
    refuses arithmetic on a `bool` and its conversion all the same. -/
def Scope.noteBools (sc : Scope) (g : GoType) (xs : List String) : Scope :=
  if sc.prog then
    match g with
    | .bool => { sc with bools := xs ++ sc.bools }
    | _ => sc
  else sc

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

/-- A fresh temporary whose type is not recorded, for a value that is
    only evaluated (`_ = e`). -/
def Scope.freshAny (sc : Scope) : String × Scope :=
  let x := tempName sc.next
  (x, { sc with locals := (x, none) :: sc.locals, next := sc.next + 1,
                temps := x :: sc.temps })

/-- The type of `x` when it names a package variable here: not a local
    constant, a parameter or a local. The package's variables are looked up
    first, so that a name that is not one costs no scan of the scope. -/
def Scope.globalType (sc : Scope) (x : String) : Option SType :=
  match sc.pkg.globals.lookup x with
  | none => none
  | some t => if (sc.consts.lookup x).isSome || sc.has x then none else some t

/-- Is `x` a package variable of type `error` here (`var x =
    errors.New("…")`)? Its cell holds the error itself, so `global x`, the
    cell's address, is not its value: it is read through the cell (`lift`)
    and never passed whole (`keepWhole`). -/
def Scope.isErrVar (sc : Scope) (x : String) : Bool :=
  sc.globalType x == some (.named none "error")

/-- The length and element type of `x` when it names a package table here
    (`Pkg.tables`): not a local constant, a parameter or a local. -/
def Scope.tableOf? (sc : Scope) (x : String) : Option (Nat × GoType) :=
  match sc.pkg.tables.lookup x with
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

/-- Is the name a type: basic, in the table, `uint` or `error`
    (`typeName?`)? -/
def isTypeName (tt : TypeTable) (n : String) : Bool :=
  (basicType? n).isSome || (tt.lookup n).isSome || n == "uint" || n == "error"

/-- May a parameter or a local be called `x`? Not `_`, not a type name and
    not `bits` or `errors`, and for a local not a parameter's name. A local named like a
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
  else if x == "errors" then
    refuse construct "a name, errors, that shadows the errors package"
  else if (sc.params.lookup x).isSome then
    refuse construct s!"a local, {x}, that redeclares a parameter"
  else if (sc.consts.lookup x).isSome then
    refuse construct s!"a name, {x}, already declared as a constant"
  else if (sc.pkg.consts.lookup x).isSome || (sc.pkg.globals.lookup x).isSome
      || (sc.pkg.tables.lookup x).isSome then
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
  -- No conversion to `uint16` is lowered: a `uint16` is only read and
  -- widened (Go/Semantics.lean refuses every conversion to it too).
  | some .uint16, _ =>
      refuse "call" s!"conversion to {n} (a uint16 is only read and widened to uint64)"
  | some t, _ => .ok (.conv t a)
  | none, some t =>
      if isIntType t then .ok (.conv t a)
      else refuse "call" s!"conversion to {n} (want an integer type)"
  | none, none =>
      if n == "uint" then .ok (.conv .uint64 a)
      else refuse "call" s!"call of {n} in expression position (a call's result is not lowered; want it as a statement)"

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
  | .int8 => n < 2 ^ 7
  | .int32 => n < 2 ^ 31
  | .int64 | .int => n < 2 ^ 63
  | _ => false

/-- A value given the type `t` of where it goes: a bare untyped constant is
    converted to `t`, as Go converts it implicitly, since the evaluator gives
    a bare constant no value of its own (only a sibling operand or a
    conversion types it). A constant out of range for `t` is refused, as Go
    refuses it at compile time.

    The nil error and the other error forms go only where an `error` is
    wanted: `nil` anywhere else (a pointer, a slice, an integer) is refused
    here, since the evaluator's only `nil` value of that kind is the nil
    pointer, which lowering writes for a returned result alone
    (`retSlot`). And where an `error` is wanted, a value whose form shows it
    is not one (a conversion, an operator, a bool, an address, an
    allocation, a literal) is refused: a conversion to a declared integer
    type is an `error` only as a returned result (`retSlot`). A name or
    place of a non-error type is not caught here, since `typedLit` sees no
    scope: every place that gives a value the type `error` also calls
    `errOk`, which does. Any other value is unchanged. -/
def typedLit (construct : String) (t : GoType) (g : GoExpr) : Except Refusal GoExpr :=
  match g with
  | .lit n =>
      if !isIntType t then
        refuse construct "an untyped constant where a value of a non-integer type is wanted"
      else if litFits t n then .ok (.conv t g)
      else refuse construct s!"the constant {n} is out of range for its type"
  | _ =>
      match t with
      | .error =>
          if notErrorForm g then
            refuse construct "a value that is not an error (a conversion, an operator, a bool, an address or an allocation) where an error is wanted"
          else .ok g
      | _ =>
          if errorForm g then
            refuse construct "nil or an error where a value of a type other than error is wanted (a nil pointer is lowered only as a returned result)"
          else .ok g
where
  /-- The forms of the nil error and of the errors lowering builds. -/
  errorForm : GoExpr → Bool
    | .errNil | .errNew _ | .errOf _ _ => true
    | _ => false
  /-- The forms whose value is never an `error`. -/
  notErrorForm : GoExpr → Bool
    | .conv _ _ | .bin _ _ _ | .bnot _ | .neg _ | .len _ | .cap _ | .min2 _ _
    | .boolLit _ | .addr _ | .newObj _ | .slice _ _ _ | .makeSlice _ _
    | .sliceLit _ _ | .convPtr _ _ | .strctLit _ | .nilPtr => true
    | _ => false

/-- `typedLit` where the type may be unknown; a bare constant then refuses. -/
def typedLitOpt (construct : String) : Option GoType → GoExpr → Except Refusal GoExpr
  | some t, g => typedLit construct t g
  | none, g =>
      if isLit g then refuse construct "an untyped constant where the type wanted is not known"
      else .ok g

/-- A value that takes the type it has, where nothing gives it one (`x :=
    e`, `var x = e`, `_ = e`): a bare untyped constant gets Go's default
    type for an integer constant, `int` (`typedLit`); any other value is
    unchanged. -/
def defaultLit (construct : String) (g : GoExpr) : Except Refusal GoExpr :=
  match g with
  | .lit _ => typedLit construct .int g
  | _ => .ok g

/-- Is the translated call argument an untyped constant: a bare one, `lit n`,
    or a negated one, `neg (lit n)` (Go's `-19`, which `fexpr` leaves as the
    negation of the constant 19)? -/
def isConstArg : GoExpr → Bool
  | .lit _ => true
  | .neg (.lit _) => true
  | _ => false

/-- A call argument given the type `t` of its parameter, as Go converts an
    untyped constant argument implicitly. A bare constant is `typedLit`'s. A
    negated constant `-n` is `neg (conv t (lit n))`: for a signed `t` the
    constant `n` must fit `t` (`litFits`), and then the evaluator computes
    exactly Go's `-n` of type `t`; for an unsigned `t` only `-0` is
    representable, and any other negative constant is refused, as Go
    refuses it at compile time. A signed `t`'s least value, `-2^(w-1)`, is
    representable in Go but not as the negation of a constant of type `t`,
    so it is refused rather than written another way. Any other argument is
    unchanged. -/
def typedArg (t : GoType) : GoExpr → Except Refusal GoExpr
  | .neg (.lit n) =>
      if !isIntType t then
        refuse "exprStmt" "an untyped constant where a value of a non-integer type is wanted"
      else
        let signed := match t with
          | .int8 | .int32 | .int64 | .int => true
          | _ => false
        if signed then
          if litFits t n then .ok (.neg (.conv t (.lit n)))
          else refuse "exprStmt" s!"the constant -{n} is out of range for its type (or is the type's least value, which is not lowered)"
        else if n == 0 then .ok (.neg (.conv t (.lit 0)))
        else refuse "exprStmt" s!"the constant -{n} is out of range for its type (an unsigned type)"
  | g => typedLit "exprStmt" t g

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

/-- A resolved type written back as a surface type, for a name whose type
    lowering knows only resolved (a range variable, a temporary holding
    another package's result). `resolve tt (stypeOf g) = g` for every `g`:
    the basic names resolve to themselves, `error` is `typeName?`'s, and
    arrays, slices, pointers and structs are rebuilt. -/
def stypeOf : GoType → SType
  | .byte => .basic "byte"
  | .uint8 => .basic "uint8"
  | .uint32 => .basic "uint32"
  | .uint64 => .basic "uint64"
  | .int8 => .basic "int8"
  | .int32 => .basic "int32"
  | .int64 => .basic "int64"
  | .int => .basic "int"
  | .error => .named none "error"
  | .bool => .basic "bool"
  | .uint16 => .basic "uint16"
  | .slice t => .slice (stypeOf t)
  | .array n t => .array n (stypeOf t)
  | .ptr t => .ptr (stypeOf t)
  | .strct fs => .strct (stypeOfFields fs)
termination_by structural t => t

/-- `stypeOf` over a struct's fields. -/
def stypeOfFields : List (String × GoType) → List (String × SType)
  | [] => []
  | (f, t) :: fs => (f, stypeOf t) :: stypeOfFields fs
termination_by structural fs => fs

end

/-- A binary operator of a whole function, by Go's spelling: `binOp?`'s, and
    `/` and `%`, which the evaluator gives Go's rules at every integer type
    it has, signed and unsigned (`Go/Semantics.lean`, Prelude (A5)). Every
    integer type of `GoType` has them, so no operand type is refused here;
    an operand of another type is refused by the evaluator. And `&&` and
    `||`, which are `.and` and `.or` on two bools, both operands evaluated
    (`Go/Semantics.lean`, `binVal`); a call is never lifted out of the
    right operand of either (`lift`). -/
def fBinOp? (op : String) : Option GoBinOp :=
  match binOp? op with
  | some o => some o
  | none =>
      if op == "/" then some .div else if op == "%" then some .mod
      else if op == "&&" then some .and else if op == "||" then some .or else none

/-- `a / b` or `a % b` on two untyped constants, folded as Go folds a
    constant expression (`b ≠ 0`; both are natural numbers, so truncation
    toward zero is Nat's division). `none` for any other operator. -/
def foldDiv (op : String) (a b : Nat) : Option Nat :=
  if op == "/" then some (a / b) else if op == "%" then some (a % b) else none

/-- The value at a place: a local is read by name, any other place loaded. -/
def placeValue : GoPlace → GoExpr
  | .var x => .var x
  | p => .load p

mutual

/-- The zero value of a type as an expression, for the struct literal
    `T{}`: each integer field `T(0)`, each struct field its own zero
    literal, an `error` field `nil`. `none` for a type with an array, a
    slice or a pointer in it, which no literal expression writes. -/
def zeroLit : GoType → Option GoExpr
  | .byte => some (.conv .byte (.lit 0))
  | .uint8 => some (.conv .uint8 (.lit 0))
  | .uint32 => some (.conv .uint32 (.lit 0))
  | .uint64 => some (.conv .uint64 (.lit 0))
  | .int8 => some (.conv .int8 (.lit 0))
  | .int32 => some (.conv .int32 (.lit 0))
  | .int64 => some (.conv .int64 (.lit 0))
  | .int => some (.conv .int (.lit 0))
  | .error => some .errNil
  | .bool => some (.boolLit false)
  | .uint16 => some (.conv .uint16 (.lit 0))
  | .strct fs => (zeroLitFields fs).map .strctLit
  | .slice _ | .array _ _ | .ptr _ => none
termination_by structural t => t

/-- `zeroLit` over a struct's fields. -/
def zeroLitFields : List (String × GoType) → Option (List (String × GoExpr))
  | [] => some []
  | (f, t) :: rest => do some ((f, ← zeroLit t) :: (← zeroLitFields rest))
termination_by structural fs => fs

end

mutual

/-- Is the type comparable with `==` in Go, as far as the evaluator's types
    tell: no slice anywhere in it. -/
def comparableType : GoType → Bool
  | .slice _ => false
  | .array _ t => comparableType t
  | .strct fs => comparableTypeFields fs
  | _ => true
termination_by structural t => t

/-- `comparableType` over a struct's fields. -/
def comparableTypeFields : List (String × GoType) → Bool
  | [] => true
  | (_, t) :: rest => comparableType t && comparableTypeFields rest
termination_by structural fs => fs

end

mutual

/-- The type of a translated expression, when lowering knows it: a name of
    a declared type, and a load or the address of a place whose type it
    knows. -/
def exprType? (tt : TypeTable) (sc : Scope) : GoExpr → Option GoType
  | .var y => nameType tt sc y
  | .load p => placeType? tt sc p
  | .addr p => (placeType? tt sc p).map .ptr
  | _ => none

/-- The type of the location a place names, when lowering knows it. -/
def placeType? (tt : TypeTable) (sc : Scope) : GoPlace → Option GoType
  | .var y => nameType tt sc y
  | .fld p f =>
      match placeType? tt sc p with
      | some (.strct fs) => fs.lookup f
      | _ => none
  | .idx p _ =>
      match placeType? tt sc p with
      | some (.array _ t) => some t
      | _ => none
  | .deref e =>
      match exprType? tt sc e with
      | some (.ptr t) => some t
      | _ => none
  | .sliceIdx s _ =>
      match exprType? tt sc s with
      | some (.slice t) => some t
      | _ => none

end

/-- The element type of a translated slice expression whose operand's type
    lowering knows (`placeType?`, `exprType?`): an array sliced through its
    address, and a slice or a pointer to an array sliced as its value. A
    sliced field or element (`d.x[n:]`) is translated only when this is
    known, so that `sliceOk`, `copy` and `append` can check it. -/
def slicedElem? (tt : TypeTable) (sc : Scope) : GoExpr → Option GoType
  | .slice (.addr p) _ _ =>
      match placeType? tt sc p with
      | some (.array _ t) => some t
      | _ => none
  | .slice e _ _ =>
      match exprType? tt sc e with
      | some (.slice t) | some (.ptr (.array _ t)) => some t
      | _ => none
  | _ => none

/-- Is the translated expression `nil`? -/
def isNil : GoExpr → Bool
  | .errNil => true
  | _ => false

/-- Is the translated expression known to be a `bool`: `true`, `false`, or
    a name declared with the type `bool` (`Scope.bools`)? -/
def isBoolE (sc : Scope) : GoExpr → Bool
  | .boolLit _ => true
  | .var y => sc.bools.contains y
  | _ => false

/-- The fields `fs` of a struct, in declaration order, each with its type and
    the value a keyed literal gives it, from the literal's keys and values
    `kvs` (each value translated, in the literal's order): `none` for a
    field the literal leaves out. The keys must name fields of the struct
    (`all`), each once, in declaration order, so that the values, read in
    the literal's order, are also read in field order; anything else is
    refused. Each value is given its field's type (`typedLit`). -/
def arrangeKeyed (all : List (String × GoType)) :
    List (String × GoType) → List (String × GoExpr) →
      Except Refusal (List (String × GoType × Option GoExpr))
  | [], [] => .ok []
  | [], (k, _) :: _ =>
      if (all.lookup k).isSome then
        refuse "composite" s!"the field {k} named twice or out of declaration order in a keyed struct literal"
      else refuse "composite" s!"the field {k}, which is not a field of the struct"
  | (f, ft) :: fs, [] => return (f, ft, none) :: (← arrangeKeyed all fs [])
  | (f, ft) :: fs, (k, v) :: kvs =>
      if k == f then do
        return (f, ft, some (← typedLit "composite" ft v)) :: (← arrangeKeyed all fs kvs)
      else return (f, ft, none) :: (← arrangeKeyed all fs ((k, v) :: kvs))
termination_by structural fs _ => fs

/-- A keyed literal's fields with each one left out given its zero value
    (`zeroLit`), or a refusal for a field whose type no literal writes the
    zero value of. -/
def zeroFill : List (String × GoType × Option GoExpr) → Except Refusal (List (String × GoExpr))
  | [] => .ok []
  | (f, _, some v) :: rest => return (f, v) :: (← zeroFill rest)
  | (f, ft, none) :: rest =>
      match zeroLit ft with
      | some z => return (f, z) :: (← zeroFill rest)
      | none => refuse "composite"
          s!"a struct literal without the field {f}, whose type has an array, a slice or a pointer in it (no literal writes its zero value)"

/-- `l == r` and `l != r` only on operands of a comparable type: an operand
    whose type lowering knows to hold a slice is refused, as Go refuses it,
    unless the other operand is `nil` (which the evaluator then refuses
    unless both are errors). The evaluator refuses a comparison of values
    that are not comparable as well; this names the refusal. -/
def cmpOk (tt : TypeTable) (sc : Scope) (op : String) (l r : GoExpr) : Except Refusal Unit :=
  if (op == "==" || op == "!=") && !isNil l && !isNil r
      && ((exprType? tt sc l).any (!comparableType ·)
          || (exprType? tt sc r).any (!comparableType ·)) then
    refuse "binop" s!"{op} on an operand whose type is not comparable (a slice, or an array or struct holding one)"
  else .ok ()

/-- The field `f` of the place `p` of surface type `t`, through the pointer
    when `t` is a pointer, as Go selects: the place and the field's type as
    written, from the package's declarations (`Pkg.decls`). The field's
    declared type must resolve to the type the type table gives it, by
    which the rest of lowering and the evaluator's values go. -/
def selDirect (tt : TypeTable) (sc : Scope) (c : String) :
    GoPlace × SType → String → Except Refusal (GoPlace × SType)
  | (p, t), f => do
      let (p, t) := match t with
        | .ptr u => (GoPlace.deref (placeValue p), u)
        | _ => (p, t)
      match structFields? sc.pkg t with
      | some fs =>
          match fs.lookup f with
          | some ft =>
              match ← resolve tt t, ← resolve tt ft with
              | .strct gfs, g =>
                  if gfs.lookup f == some g then .ok (.fld p f, ft)
                  else refuse c s!"the field .{f}, whose declared type differs from the type table's"
              | _, _ => refuse c s!"the selector .{f} of an operand that the type table does not give a struct type"
          | none => refuse c s!"the selector .{f}, which is not a field of its operand's struct"
      | none => refuse c s!"the selector .{f} of an operand whose struct type lowering does not know"

/-! ### Promoted fields

  A field of an embedded field is promoted: in `type Block struct { block }`,
  `type block struct { blockExpanded }`, a `*Block` `c` has `c.blockExpanded`,
  which is `c.block.blockExpanded`. Go's rule (the specification's
  "Selectors"): `x.f` denotes the field at the shallowest depth at which a
  field named `f` exists among `x`'s fields and, through each embedded field,
  theirs; it is illegal when that depth holds more than one. Lowering finds
  that field by depth (`promoted?`) and spells the place out, one direct
  selection per step (`selPath`), so the evaluator sees only the ordinary
  places `fld`. More than one candidate at the shallowest depth is refused.

  The search follows an embedded field only when its type is declared as a
  struct type written out (`type block struct { … }`). An embedded field of
  any other type it meets (`type A B` or `type A = B` over a struct, a
  non-struct type, a type the package does not declare) is refused rather
  than skipped or followed by name: skipping it could take a deeper field
  where Go takes one of its own (`S { A; C }` with `type A B`, `B` and a
  field three levels down `C` both having `f`).

  An embedded field is a field whose name is its own named type's name, as
  `go_typedecl` reads `struct { T }` (`Surface.embedField`); `go-oracle asts`
  refuses an explicitly named field spelled that way in a pinned
  declaration, so no named field is taken for an embedded one there. Only
  fields of a value type are embedded (the grammar's builders give `*T` a
  type that does not resolve). A method is not looked for: lowering only
  ever reads the selector as a field, and a selector that Go resolves to a
  method at a shallower depth is not a field Go lets a program read or
  address. The search stops at `typeFuel` depths, refusing past it. -/

/-- The embedded fields among a struct's fields, each with its type. -/
def embeddedOf (fs : List (String × SType)) : List (String × SType) :=
  fs.filter fun (n, t) =>
    match t with
    | .named none m => n == m
    | _ => false

/-- One depth of the search for `f`: the paths (field names from the
    operand) to a field `f` in the structs of `fr`, and the next frontier,
    the embedded fields of those structs. Each entry of `fr` is an embedded
    field; one whose type is not declared as a struct type written out
    (`type A B` or `type A = B` over a struct, a non-struct type, a type the
    package does not declare) is refused: its fields, if any, are not
    followed, and skipping it would let a deeper field be taken where Go
    takes one of its own. -/
def promoteStep (pk : Pkg) (c f : String) :
    List (List String × SType) → Except Refusal (List (List String) × List (List String × SType))
  | [] => .ok ([], [])
  | (path, t) :: rest => do
      let (hits, next) ← promoteStep pk c f rest
      match structFields? pk t with
      | some fs =>
          return ((if (fs.lookup f).isSome then [path ++ [f]] else []) ++ hits,
            (embeddedOf fs).map (fun (n, u) => (path ++ [n], u)) ++ next)
      | none =>
          refuse c s!"the selector .{f}, looked for through the embedded field {".".intercalate path}, whose type is not declared as a struct type written out (promotion through a defined or alias type name is not followed)"

/-- The search for `f`, depth by depth from the frontier `fr`, at most `k`
    depths: the path to the one field at the shallowest depth that has one,
    `none` when no depth has one. -/
def promotedAux (pk : Pkg) (c f : String) : Nat → List (List String × SType) →
    Except Refusal (Option (List String))
  | _, [] => .ok none
  | 0, _ :: _ => refuse c s!"the selector .{f}, through embedded fields nested deeper than the bound"
  | k + 1, fr => do
      match ← promoteStep pk c f fr with
      | ([], next) => promotedAux pk c f k next
      | ([p], _) => .ok (some p)
      | (_, _) => refuse c s!"the selector .{f}, ambiguous: more than one embedded field at the shallowest depth has a field {f}"

/-- The path to the field `f` promoted into the struct type `t` (through a
    pointer when `t` is one), from its first embedded field to `f`; `none`
    when `t` has no field `f` at any depth. The caller has looked among
    `t`'s own fields first. -/
def promoted? (pk : Pkg) (c : String) (t : SType) (f : String) :
    Except Refusal (Option (List String)) :=
  let u := match t with
    | .ptr u => u
    | _ => t
  match structFields? pk u with
  | some fs => promotedAux pk c f typeFuel ((embeddedOf fs).map (fun (n, v) => ([n], v)))
  | none => .ok none

/-- The place reached from `(p, t)` by selecting the fields `fs` in turn,
    each directly (`selDirect`). -/
def selPath (tt : TypeTable) (sc : Scope) (c : String) :
    GoPlace × SType → List String → Except Refusal (GoPlace × SType)
  | pt, [] => .ok pt
  | pt, f :: fs => do selPath tt sc c (← selDirect tt sc c pt f) fs

/-- The field `f` of the place `p` of surface type `t`: a field of `t`'s
    struct itself (`selDirect`), or one promoted from an embedded field
    (`promoted?`, `selPath`). Neither, it is `selDirect`'s refusal. -/
def selField (tt : TypeTable) (sc : Scope) (c : String) :
    GoPlace × SType → String → Except Refusal (GoPlace × SType)
  | (p, t), f => do
      let u := match t with
        | .ptr u => u
        | _ => t
      match structFields? sc.pkg u with
      | some fs =>
          if (fs.lookup f).isSome then selDirect tt sc c (p, t) f
          else match ← promoted? sc.pkg c t f with
            | some path => selPath tt sc c (p, t) path
            | none => selDirect tt sc c (p, t) f
      | none => selDirect tt sc c (p, t) f

/-- The place of `x.f` for a parameter or local `x` of known type when `f`
    is a promoted field (`promoted?`): `none` when `x`'s type is not known
    or has no field `f` at any depth. For the forms that look a field up in
    the resolved type first (`x.f` as a value, `&x.f`, `x.f` as a target),
    which reach here only when it is not there. -/
def promotedSel (tt : TypeTable) (sc : Scope) (c x f : String) :
    Except Refusal (Option (GoPlace × SType)) :=
  match sc.find x with
  | some (some t) => do
      match ← promoted? sc.pkg c t f with
      | some path => return some (← selPath tt sc c (.var x, t) path)
      | none => return none
  | _ => .ok none

/-- The length of the array the surface expression `s` names, when it is a
    name of an array type or of a pointer to one: `len(s)` is then that
    constant, as Go gives it. -/
def arrayLen? (tt : TypeTable) (sc : Scope) : SExpr → Option Nat
  | .ident x =>
      match nameType tt sc x with
      | some (.array n _) | some (.ptr (.array n _)) => some n
      | _ => none
  | _ => none

/-- Is the place rooted at a local of the current frame, rather than reached
    through a pointer? -/
def placeLocal : GoPlace → Bool
  | .var _ => true
  | .idx p _ => placeLocal p
  | .fld p _ => placeLocal p
  | .deref _ => false
  | .sliceIdx _ _ => false

/-- A value given the type `t`, where `t` is `error`: it must be the nil
    error or `errors.New` (or, as a returned result only, `errOf`, which
    `retSlot` writes), or a name or place whose type lowering knows to be
    `error` (`exprType?`). Anything else is refused: a value of a declared
    non-error type or of an integer type would reach the `error` as the bare
    integer, with no dynamic type, so `==` on two such values would compare
    the integers where Go compares the dynamic types too. A `t` other than
    `error` is not checked here. -/
def errOk (tt : TypeTable) (sc : Scope) (c : String) (t : GoType) (g : GoExpr) :
    Except Refusal Unit :=
  match t with
  | .error =>
      match g with
      | .errNil | .errNew _ | .errOf _ _ => .ok ()
      | _ =>
          if exprType? tt sc g == some .error then .ok ()
          else refuse c "a value that lowering does not know to be an error where an error is wanted"
  | _ => .ok ()

/-- `errOk` where the type may be unknown (then nothing is checked). -/
def errOkOpt (tt : TypeTable) (sc : Scope) (c : String) : Option GoType → GoExpr → Except Refusal Unit
  | some t, g => errOk tt sc c t g
  | none, _ => .ok ()

/-- `errOk` for the fields a keyed struct literal gives (`arrangeKeyed`). -/
def keyedErrOk (tt : TypeTable) (sc : Scope) :
    List (String × GoType × Option GoExpr) → Except Refusal Unit
  | [] => .ok ()
  | (_, ft, some g) :: rest => do errOk tt sc "composite" ft g; keyedErrOk tt sc rest
  | (_, _, none) :: rest => keyedErrOk tt sc rest

/-- `l op r` where one operand is `nil` (which `fexpr` writes as the nil
    error): compared with a name or place that lowering knows to be a
    pointer, `nil` is the nil pointer, so `p == nil` and `p != nil` compare
    against `nilPtr` (the evaluator gives `nilPtr == nilPtr` true and a
    pointer to a location never equal to it). Compared with a value whose
    type lowering knows to be an integer type or `bool`, which Go refuses,
    it is refused, and so is `nil == nil` (or `!=`), which Go refuses too.
    Anything else is unchanged. -/
def nilCmp (tt : TypeTable) (sc : Scope) (op : String) (l r : GoExpr) :
    Except Refusal (GoExpr × GoExpr) :=
  if !(op == "==" || op == "!=") then .ok (l, r)
  else if isNil l && isNil r then
    refuse "binop" s!"nil {op} nil (Go refuses it: the operator is not defined on untyped nil)"
  else
    let other : Option GoExpr :=
      if isNil r then some l else if isNil l then some r else none
    match other with
    | none => .ok (l, r)
    | some g =>
        match exprType? tt sc g with
        | some (.ptr _) => .ok (if isNil r then (l, .nilPtr) else (.nilPtr, r))
        | some t =>
            -- `uint16` is an integer type too, though `isIntType` (the
            -- targets of a named conversion) leaves it out.
            if isIntType t || t == .uint16 || t == .bool then
              refuse "binop" s!"{op} between nil and a value of an integer type or bool (Go refuses it)"
            else .ok (l, r)
        | none =>
            if isBoolE sc g || intForm g then
              refuse "binop" s!"{op} between nil and a value of an integer type or bool (Go refuses it)"
            else .ok (l, r)
where
  /-- The forms whose value is an integer or a `bool`. -/
  intForm : GoExpr → Bool
    | .conv _ _ | .bin _ _ _ | .neg _ | .bnot _ | .len _ | .cap _ | .min2 _ _ | .boolLit _ => true
    | _ => false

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
              -- `nil`, not shadowed, is the nil `error`. Where a value is
              -- given a type other than `error` it is refused (`typedLit`),
              -- except as a returned result of pointer type, where it
              -- becomes the nil pointer (`retSlot`). Compared with a value
              -- of another type, the evaluator refuses it.
              if x == "nil" then .ok .errNil
              -- `true` and `false`, not shadowed, are Go's predeclared
              -- constants of type `bool`.
              else if x == "true" then .ok (.boolLit true)
              else if x == "false" then .ok (.boolLit false)
              else refuse "ident" s!"{x} is not a parameter or a local (a package-level name, such as a named constant, is not lowered)"
  | .unop op e =>
      match op with
      | "^" => do
          let g ← fexpr tt sc e
          if isBoolE sc g then refuse "unop" "operator ^ on a bool (Go defines it on integers only)"
          else return .bnot g
      | "-" => do
          let g ← fexpr tt sc e
          if isBoolE sc g then refuse "unop" "operator - on a bool (Go defines it on numbers only)"
          else return .neg g
      | _ => refuse "unop" s!"operator {op}"
  | .binop op l r =>
      match fBinOp? op with
      | some o => do
          let l' ← fexpr tt sc l
          let r' ← fexpr tt sc r
          -- Two untyped constants: a constant expression, which Go folds.
          match l', r' with
          | .lit a, .lit b =>
              match foldLits op a b with
              | some k => return .lit k
              | none =>
                  if b == 0 && (op == "/" || op == "%") then
                    refuse "binop" "division by the constant zero (Go refuses it at compile time)"
                  else match foldDiv op a b with
                    | some k => return .lit k
                    | none => return .bin o l' r'
          | _, _ => do
              cmpOk tt sc op l' r'
              let (l', r') ← nilCmp tt sc op l' r'
              -- On two bools Go defines `==`, `!=`, `&&` and `||` only;
              -- arithmetic, bitwise operators and ordering are refused, as
              -- Go's type checker refuses them. (The refusal's text predates
              -- `||` and is kept as the tests pin it.)
              if (isBoolE sc l' || isBoolE sc r')
                  && !(op == "==" || op == "!=" || op == "&&" || op == "||") then
                refuse "binop" s!"operator {op} on a bool (Go defines only ==, != and && there)"
              else return .bin o l' r'
      | none => refuse "binop" s!"operator {op}"
  | .index s i =>
      match s with
      | .ident x => do
          let i' ← fexpr tt sc i
          match nameType tt sc x with
          | some (.ptr (.array _ _)) => return .load (.idx (.deref (.var x)) i')
          | some (.array _ _) => return .load (.idx (.var x) i')
          | some (.slice _) => return .index (.var x) i'
          | _ => refuse "index" s!"index of {x} (want a pointer to an array, an array or a slice)"
      -- An element of a field or of an element, `v.points[i]` or
      -- `a[i][j]`: the operand's place followed by its declared types
      -- (`splace`), as for a field of one (`.sel` below), then the element,
      -- as `splace` takes it. The index is read as a count, so a negative
      -- one stops evaluation, as Go panics.
      | .sel _ _ | .index _ _ => do
          let (p, t) ← splace tt sc "index" s
          let i' ← fexpr tt sc i
          match t with
          | .ptr u =>
              match arrayElem? sc.pkg u with
              | some _ => return .load (.idx (.deref (placeValue p)) i')
              | none => refuse "index" "an index of a pointer to a type that is not an array"
          | .slice _ =>
              if sc.prog then return .load (.sliceIdx (placeValue p) i')
              else refuse "index" "an element of a slice that is not a name (only in a program)"
          | _ =>
              match arrayElem? sc.pkg t with
              | some _ => return .load (.idx p i')
              | none => refuse "index" "an index of an operand that is not an array, a pointer to one or a slice"
      | _ => refuse "index" "indexed operand (want a name, a field or an element)"
  -- `errors.New(s)` for a constant string `s`, matched before the
  -- arguments are translated (a string constant is no value elsewhere); no
  -- local is named `errors` (`nameOk`).
  | .call (.sel (.ident "errors") "New") [.str m] => .ok (.errNew m)
  | .call (.sel (.ident "errors") "New") _ =>
      refuse "call" "errors.New with an argument that is not a constant string"
  | .call f args => do
      let as ← fexprs tt sc args
      match f, as, args with
      -- `len` of an array or of a pointer to one is the array's length, a
      -- constant `int`, as Go gives it; of anything else it is `len`.
      | .ident "len", [a], [s] =>
          match arrayLen? tt sc s with
          | some n => return .conv .int (.lit n)
          | none => return .len a
      | .ident "cap", [a], _ => return .cap a
      | .ident "min", [a, b], _ => return .min2 a b
      -- `append` is translated as a statement only: `x = append(…)`,
      -- `x := append(…)` and `return append(…)` (`fstmt`, `appendStmt`).
      | .ident "append", _, _ => refuse "call" "append used as a value (want `x = append(…)`, `x := append(…)` or `return append(…)`)"
      | .ident "make", _, _ =>
          refuse "call" "make in expression position (want `x := make([]T, k)`)"
      | .ident "copy", _, _ =>
          refuse "call" "copy used as a value (want it as a statement or `n := copy(…)`)"

      -- No local is named like a type (`nameOk`), so a type name here is
      -- the type.
      | .ident n, [a], _ =>
          if isBoolE sc a then
            refuse "call" s!"conversion of a bool to {n} (Go converts no bool to an integer type)"
          else namedConv tt n a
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
              else do
                match ← promotedSel tt sc "sel" x f with
                | some (p, _) => return .load p
                | none => refuse "sel" s!"{x}.{f}, which is not a field"
          | some (.strct fs) =>
              if (fs.lookup f).isSome then .ok (.load (.fld (.var x) f))
              else do
                match ← promotedSel tt sc "sel" x f with
                | some (p, _) => return .load p
                | none => refuse "sel" s!"{x}.{f}, which is not a field"
          | _ => refuse "sel" s!"selector .{f} as a value (want {x} a struct or a pointer to one)"
      -- A field of a field or of an element, `a.f.g` or `a[i].f`: the place
      -- followed by its declared types (`splace`).
      | .sel _ _ | .index _ _ => do
          let (p, _) ← selField tt sc "sel" (← splace tt sc "sel" e) f
          return .load p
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
              else do
                match ← promotedSel tt sc "addrOf" r f with
                | some (p, _) => return .addr p
                | none => refuse "addrOf" s!"address of {r}.{f}, which is not a field"
          | some (.strct fs) =>
              if (fs.lookup f).isSome then .ok (.addr (.fld (.var r) f))
              else do
                match ← promotedSel tt sc "addrOf" r f with
                | some (p, _) => return .addr p
                | none => refuse "addrOf" s!"address of {r}.{f}, which is not a field"
          | _ => refuse "addrOf" s!"address of {r}.{f} (want {r} a struct or a pointer to one)"
      -- `&a.f.g`, `&a[i].f` and `&a.f[i]`: the place followed by its
      -- declared types (`splace`).
      | .sel _ _ | .index _ _ => do
          let (p, _) ← splace tt sc "addrOf" e
          return .addr p
      | _ => refuse "addrOf" "address of (want &x or &e.f)"
  -- A struct literal, every field present and in declaration order; `T{}`
  -- is the zero value of `T`, each field written out (`zeroLit`). A keyed
  -- literal may leave fields out, its keys in declaration order: each field
  -- left out is its zero value (`arrangeKeyed`, `zeroFill`).
  | .composite (some t) elems => do
      match ← resolve tt t with
      | .strct fs =>
          if elems.isEmpty && !fs.isEmpty then
            (match zeroLit (.strct fs) with
              | some g => return g
              | none =>
                refuse "composite" "T{} for a struct with an array, slice or pointer in it (no literal writes its zero value)")
          else if elems.all (fun e => e.1.isSome) && elems.length < fs.length then do
            let arr ← arrangeKeyed fs fs (← fkeyedVals tt sc elems)
            keyedErrOk tt sc arr
            return .strctLit (← zeroFill arr)
          else if elems.all (fun e => e.1.isNone) || elems.all (fun e => e.1.isSome) then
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
  -- `s[lo:hi]`, each bound defaulting as Go defaults it: `lo` to 0 and `hi`
  -- to `len(s)` for a slice and to `N` for an array or a pointer to one. A
  -- local array is sliced through its address, which marks it for the heap
  -- (`promoteArrays`); slicing a frame pointer stops evaluation.
  | .sliceExpr s lo hi => do
      let lo' ← fexprOpt tt sc lo
      let hi' ← fexprOpt tt sc hi
      let lo' := lo'.getD (.lit 0)
      match s with
      | .ident x =>
          match nameType tt sc x with
          | some (.slice _) => return .slice (.var x) lo' (hi'.getD (.len (.var x)))
          | some (.ptr (.array n _)) => return .slice (.var x) lo' (hi'.getD (.lit n))
          | some (.array n _) => return .slice (.addr (.var x)) lo' (hi'.getD (.lit n))
          | _ => refuse "sliceExpr" s!"slice of {x} (want a slice, an array or a pointer to an array)"
      -- A field or an element (`d.x[n:]`, as `sha512.Digest.Write` slices
      -- its buffer): the place followed through the declared types
      -- (`splace`). An array is sliced through its address when the place
      -- is reached through a pointer; an array inside a local is refused,
      -- since only a whole local array is moved to the heap. A slice or a
      -- pointer to an array is sliced as its value, in a program. The
      -- result's element type must be known (`slicedElem?`), or the slice
      -- is refused: every check of a slice's element type relies on it.
      | .sel _ _ | .index _ _ => do
          let (p, t) ← splace tt sc "sliceExpr" s
          let r ← match resolve tt t with
            | .ok (.array n _) =>
                if placeLocal p then
                  refuse "sliceExpr" "a slice of an array inside a local (only a whole local array is moved to the heap)"
                else pure (.slice (.addr p) lo' (hi'.getD (.lit n)))
            | .ok (.slice _) =>
                if sc.prog then pure (.slice (placeValue p) lo' (hi'.getD (.len (placeValue p))))
                else refuse "sliceExpr" "a slice of a field or element that is a slice (only in a program)"
            | .ok (.ptr (.array n _)) =>
                if sc.prog then pure (.slice (placeValue p) lo' (hi'.getD (.lit n)))
                else refuse "sliceExpr" "a slice through a field or element that is a pointer (only in a program)"
            | _ => refuse "sliceExpr" "a sliced field or element that is not a slice, an array or a pointer to an array"
          match slicedElem? tt sc r with
          | some _ => return r
          | none => refuse "sliceExpr" "a sliced field or element whose element type lowering does not know"
      | _ => refuse "sliceExpr" "sliced operand (want a name)"
  | .rangeOf _ => refuse "rangeOf" "`range` outside a `for` header"
  | .str _ => refuse "str" "a string constant other than the argument of errors.New"
  -- `append(s, xs...)` is a statement form (`fstmt`); a spread call is no
  -- value anywhere else.
  | .callSpread _ _ =>
      refuse "callSpread" "a call with a spread argument (want `x = append(s, xs...)`, `x := append(s, xs...)` or `return append(s, xs...)`)"
termination_by structural e => e

/-- A bound of a slice expression, when it is written. -/
def fexprOpt (tt : TypeTable) (sc : Scope) : Option SExpr → Except Refusal (Option GoExpr)
  | none => .ok none
  | some e => return some (← fexpr tt sc e)
termination_by structural o => o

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
  | (none, v) => do
      let g ← typedLit "composite" ft (← fexpr tt sc v)
      errOk tt sc "composite" ft g
      return g
  | (some (.ident k), v) =>
      if k == f then do
        let g ← typedLit "composite" ft (← fexpr tt sc v)
        errOk tt sc "composite" ft g
        return g
      else refuse "composite" s!"the field {k} where {f} is wanted (want every field, in declaration order)"
  | (some _, _) => refuse "composite" "a key that is not a field name"
termination_by structural e => e

/-- The elements of a keyed struct literal, in order: each key, which must
    be a name, with its value translated. -/
def fkeyedVals (tt : TypeTable) (sc : Scope) :
    List (Option SExpr × SExpr) → Except Refusal (List (String × GoExpr))
  | [] => .ok []
  | (some (.ident k), v) :: es => return (k, ← fexpr tt sc v) :: (← fkeyedVals tt sc es)
  | (some _, _) :: _ => refuse "composite" "a key that is not a field name"
  | (none, _) :: _ => refuse "composite" "a struct literal that mixes keyed and positional elements"
termination_by structural es => es

/-- The place a surface expression names, with its type as written: a
    parameter or a local, a field `e.f` (through the pointer when `e` is a
    pointer, as Go selects), and an element `e[i]` of an array, of the array
    a pointer points to, or in a program of a slice. The types are followed
    by name through the package's declarations (`Pkg.decls`), so a field of
    a field (`v.X.l0`) and a field's declared type (`Element` for `v.X`, the
    key of a method called on it) are known. Any other form, a type not
    declared, and a field that is not there are refused. -/
def splace (tt : TypeTable) (sc : Scope) (c : String) : SExpr → Except Refusal (GoPlace × SType)
  | .ident x =>
      match sc.find x with
      | some (some t) => .ok (.var x, t)
      | some none => refuse c s!"{x}, whose type is not known, as the operand of a selector or an index"
      | none => refuse c s!"{x} is not a parameter or a local"
  | .sel e f => do selField tt sc c (← splace tt sc c e) f
  | .index a i => do
      let (p, t) ← splace tt sc c a
      let i' ← fexpr tt sc i
      match t with
      | .ptr u =>
          match arrayElem? sc.pkg u with
          | some et => .ok (.idx (.deref (placeValue p)) i', et)
          | none => refuse c "an index of a pointer to a type that is not an array"
      | .slice et =>
          if sc.prog then .ok (.sliceIdx (placeValue p) i', et)
          else refuse c "an element of a slice as a place (only in a program)"
      | _ =>
          match arrayElem? sc.pkg t with
          | some et => .ok (.idx p i', et)
          | none => refuse c "an index of an operand that is not an array, a pointer to one or a slice"
  | _ => refuse c "a place other than a name, a field or an element"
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
    through a pointer to one, or the target of a pointer. In a program
    (`lowerProgFn`) an element of a slice is the heap-slice place
    `sliceIdx`; under `lowerFn` a slice element is not a location (its one
    assignment is `assignIdx`, see `fstmt`). -/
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
      | some (.slice t) =>
          if sc.prog then return (.sliceIdx (.var x) i', some t)
          else refuse "assign" s!"element of {x} (want a pointer to an array or an array)"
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
          | none => promotedTarget x f
      | some (.strct fs) =>
          match fs.lookup f with
          | some t => .ok (.fld (.var x) f, some t)
          | none => promotedTarget x f
      | _ => refuse "assign" s!"field {f} of {x} (want {x} a struct or a pointer to one)"
  -- An element of a field or of an element, or a field of one (`d.h[0]`,
  -- `a[i][j]`, `v.X.l0`): the place followed through the declared types
  -- (`splace`), as an operand of `&` and an indexed operand are. Its type is
  -- the declared type, resolved; a type that does not resolve is unknown.
  | e@(.sel _ _) | e@(.index _ _) => do
      let (p, t) ← splace tt sc "assign" e
      return (p, match resolve tt t with
        | .ok g => some g
        | .error _ => none)
  | _ => refuse "assign" "target (want a name, x[i] or *p)"
where
  /-- `x.f` as a target when `f` is not a field of `x`'s own struct: a
      promoted field (`promotedSel`), or refused. -/
  promotedTarget (x f : String) : Except Refusal (GoPlace × Option GoType) := do
    match ← promotedSel tt sc "assign" x f with
    | some (p, t) =>
        return (p, match resolve tt t with
          | .ok g => some g
          | .error _ => none)
    | none => refuse "assign" s!"{x}.{f}, which is not a field"

/-- A tuple target: `_` is `none`. -/
def tupleTarget (tt : TypeTable) (sc : Scope) : SExpr → Except Refusal (Option GoPlace)
  | .ident "_" => .ok none
  | e => return some (← target tt sc e).1

/-- The element type of the slice the translated expression evaluates to,
    when lowering knows it: a name of slice type, a slice of a name (a slice,
    a pointer to an array, or a local array through its address), a slice
    of a field or element (`slicedElem?`), `make` and a slice literal. -/
def sliceElem? (tt : TypeTable) (sc : Scope) : GoExpr → Option GoType
  | .var y =>
      match nameType tt sc y with
      | some (.slice t) => some t
      | _ => none
  | .slice (.var y) _ _ =>
      match nameType tt sc y with
      | some (.slice t) | some (.ptr (.array _ t)) => some t
      | _ => none
  | .slice (.addr (.var y)) _ _ =>
      match nameType tt sc y with
      | some (.array _ t) => some t
      | _ => none
  | .makeSlice t _ => some t
  | .sliceLit t _ => some t
  | e => slicedElem? tt sc e

/-- A slice value may go where a slice is wanted only if their element types
    agree: lowering never puts a `[]uint64` where a `[]byte` is meant. The
    evaluator does not check it (`sameKind` treats every heap slice alike),
    so this is where it is kept. `want` is the type of where the value goes,
    when known; a value whose element type lowering does not know passes. -/
def sliceOk (tt : TypeTable) (sc : Scope) (c : String) (want : Option GoType) (v : GoExpr) :
    Except Refusal Unit :=
  match want with
  | some (.slice t) =>
      match sliceElem? tt sc v with
      | some u =>
          if u == t then .ok ()
          else refuse c "a slice of one element type where a slice of another is wanted"
      | none => .ok ()
  | _ => .ok ()

/-- `sliceOk` for call arguments against the parameter types. -/
def argsSliceOk (tt : TypeTable) (sc : Scope) (c : String) :
    List GoType → List GoExpr → Except Refusal Unit
  | t :: ts, g :: gs => do sliceOk tt sc c (some t) g; argsSliceOk tt sc c ts gs
  | _, _ => .ok ()

/-- How many pointers a type starts with: 0 for a value, 1 for `*T`, 2 for
    `**T`. -/
def ptrDepth : GoType → Nat
  | .ptr t => ptrDepth t + 1
  | _ => 0

/-- Each argument that is a field's value or address (`p.x`, `&p.x`), when
    lowering knows its type, has as many pointers in front as its parameter
    type: a pointer field (`p.x` with `x *E`) is passed as the pointer, so
    `&p.x` where a `*E` is wanted is refused, and so is `p.x` where an `E`
    is wanted, as Go's type checker refuses both. Only a field is looked at,
    as only a field can hold a pointer where a value is meant; an argument
    of any other form costs nothing here. -/
def argsPtrOk (tt : TypeTable) (sc : Scope) (c k : String) :
    List GoType → List GoExpr → Except Refusal Unit
  | t :: ts, g :: gs => do
      match g with
      | .addr (.fld _ _) | .load (.fld _ _) =>
          match exprType? tt sc g with
          | some a =>
              if ptrDepth a != ptrDepth t then
                refuse c s!"an argument of {k} with {ptrDepth a} pointers in front of its type where the parameter has {ptrDepth t} (a pointer field passed where its pointee is wanted, or the reverse)"
              else argsPtrOk tt sc c k ts gs
          | none => argsPtrOk tt sc c k ts gs
      | _ => argsPtrOk tt sc c k ts gs
  | _, _ => .ok ()

/-- A field's value (`p.x`) where a value of type `t` is wanted (an
    assignment, a `var` with a type, a return) has as many pointers in front
    of its type as `t`, when lowering knows both: `e = p.x` with `x *E` and
    `e` an `E` is refused, as Go's type checker refuses it. Checked in a
    program only, as `checkArgs` is (no pointer field is reached under
    `lowerFn`'s whole functions, and their translations cost what they cost
    before), and on a field only, as `argsPtrOk` is. -/
def valuePtrOk (tt : TypeTable) (sc : Scope) (c : String) :
    Option GoType → GoExpr → Except Refusal Unit
  | some t, g@(.load (.fld _ _)) =>
      if !sc.prog then .ok () else
      match exprType? tt sc g with
      | some a =>
          if ptrDepth a != ptrDepth t then
            refuse c s!"a value with {ptrDepth a} pointers in front of its type where {ptrDepth t} are wanted (a pointer field used where its pointee is wanted, or the reverse)"
          else .ok ()
      | none => .ok ()
  | _, _ => .ok ()

/-- `errOk` on each value of a list given the type `t`. -/
def elemsErrOk (tt : TypeTable) (sc : Scope) (c : String) (t : GoType) :
    List GoExpr → Except Refusal Unit
  | [] => .ok ()
  | g :: gs => do errOk tt sc c t g; elemsErrOk tt sc c t gs

/-- `errOk` for call arguments against the parameter types. A variadic
    call's trailing arguments, which `callArgsP` packs into one slice
    literal, are checked one by one against the element type. -/
def argsErrOk (tt : TypeTable) (sc : Scope) (c : String) :
    List GoType → List GoExpr → Except Refusal Unit
  | t :: ts, g :: gs => do
      errOk tt sc c t g
      match t, g with
      | .slice u, .sliceLit _ rs => elemsErrOk tt sc c u rs
      | _, _ => pure ()
      argsErrOk tt sc c ts gs
  | _, _ => .ok ()

/-- The arguments of a call of the package's function `k` against its
    parameter types (from the signature table): in a program, the slice
    arguments and the arguments that are a field's value or address
    (`argsSliceOk`, `argsPtrOk`); always, the arguments passed where an
    `error` is wanted (`argsErrOk`). Without the signature, the parameters'
    types are unknown, so any of them may be an `error`, and the call is
    refused whatever its arguments: a pointer conversion lowers to its bare
    operand, and a local's type may be rebuilt from a resolved one, so no
    argument form can be told apart from a typed error by its translation
    alone. (A method whose signature is missing is refused earlier, by
    `methodKey`.) -/
def checkArgs (tt : TypeTable) (sc : Scope) (st : SigTable) (c k : String)
    (gs : List GoExpr) : Except Refusal Unit :=
  match st.lookup k with
  | some ts => do
      argsErrOk tt sc c ts gs
      if sc.prog then do
        argsSliceOk tt sc c ts gs
        argsPtrOk tt sc c k ts gs
      else .ok ()
  | none => refuse c s!"a call of {k}, whose signature is not in the signature table"

/-- The function a call `p.F(…)` names in another package (`PkgTable`):
    its qualified name `p.F` and how a caller sees it, when `p` is a package
    of the table that no parameter, local, constant or package variable
    shadows. A name of the table without `F` is refused. -/
def qualOf (sc : Scope) (c : String) : SExpr → String → Except Refusal (Option (String × ExtFn))
  | .ident p, f =>
      match sc.pkg.imports.lookup p with
      | none => .ok none
      | some fs =>
          if sc.has p || (sc.pkg.globals.lookup p).isSome || (sc.consts.lookup p).isSome then
            .ok none
          else match fs.lookup f with
            | some x => .ok (some (qualify p f, x))
            | none => refuse c s!"{p}.{f}, which the package table does not hold"
  | _, _ => .ok none

/-- The one result type of another package's function `k`, for a call whose
    value is used. -/
def extResult (c k : String) (x : ExtFn) : Except Refusal GoType :=
  match x.2 with
  | [t] => .ok t
  | [] => refuse c s!"a call of {k}, which returns no value, used as a value"
  | _ => refuse c s!"a call of {k}, which returns several values, in expression position"

/-- Call arguments, each untyped constant, bare or negated, given its
    parameter's type (`typedArg`). -/
def typedArgs (f : String) : List GoType → List GoExpr → Except Refusal (List GoExpr)
  | [], [] => .ok []
  | t :: ts, g :: gs => return (← typedArg t g) :: (← typedArgs f ts gs)
  | _, _ => refuse "exprStmt" s!"call of {f} with the wrong number of arguments"

/-- The arguments of a call of `f`, translated. When one is an untyped
    constant, bare or negated (`isConstArg`), `f`'s parameter types from the
    signature table type it; without them it is refused. So is `nil`
    (`isNil`), which is refused where the parameter is not an `error`
    (`typedLit`). -/
def callArgs (st : SigTable) (f : String) (as : List GoExpr) : Except Refusal (List GoExpr) :=
  if as.any isConstArg then
    match st.lookup f with
    | some ts => typedArgs f ts as
    | none => refuse "exprStmt"
        s!"an untyped constant argument to {f}, whose signature is not in the signature table"
  else if as.any isNil then
    match st.lookup f with
    | some ts => typedArgs f ts as
    | none => refuse "exprStmt"
        s!"nil as an argument to {f}, whose signature is not in the signature table"
  else .ok as

/-- Values given the type `t`, a bare constant converted (`typedLit`). -/
def typedLits (c : String) (t : GoType) : List GoExpr → Except Refusal (List GoExpr)
  | [] => .ok []
  | g :: gs => return (← typedLit c t g) :: (← typedLits c t gs)

/-- The arguments of a call of the package's function `f` in a program.
    For a variadic `f` (`Pkg.variadic`), its parameter types from the
    signature table end in the slice `[]T` its last parameter has in the
    body: the arguments before the trailing ones are given their parameter
    types, and the trailing ones, each given the type `T`, become one slice
    literal `sliceLit T […]`, a fresh array as Go builds it. A call with no
    trailing arguments is refused (Go passes `nil`, which no value models),
    and so is a call of a variadic `f` whose signature lowering lacks. For
    any other `f` whose signature it has, the number of arguments must be
    its number of parameters, so a slice parameter is never bound to an
    argument that is not one. Under `lowerFn` it is `callArgs`. -/
def callArgsP (st : SigTable) (sc : Scope) (c f : String) (as : List GoExpr) :
    Except Refusal (List GoExpr) :=
  if sc.prog then
    if sc.pkg.variadic.contains f then
      match st.lookup f with
      | some ts =>
          match unsnoc? ts with
          | some (fixed, .slice et) =>
              if as.length ≤ fixed.length then
                refuse c s!"a call of the variadic {f} with no trailing arguments (Go passes nil, which is not modelled)"
              else do
                let gs ← typedArgs f fixed (as.take fixed.length)
                let rs ← typedLits c et (as.drop fixed.length)
                return gs ++ [.sliceLit et rs]
          | _ => refuse c s!"the variadic {f}, whose last parameter is not a slice"
      | none => refuse c s!"the variadic {f}, whose signature is not in the signature table"
    else
      match st.lookup f with
      | some ts =>
          if ts.length == as.length then callArgs st f as
          else refuse c s!"a call of {f} with {as.length} arguments for its {ts.length} parameters"
      | none => callArgs st f as
  else callArgs st f as

/-- The arguments of a call of another package's function `k`: the right
    number, each bare constant given its parameter's type, each slice of its
    parameter's element type. -/
def extArgs (tt : TypeTable) (sc : Scope) (c k : String) (x : ExtFn) (as : List GoExpr) :
    Except Refusal (List GoExpr) := do
  let gs ← typedArgs k x.1 as
  argsSliceOk tt sc c x.1 gs
  argsErrOk tt sc c x.1 gs
  return gs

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
    field it names, `store (fld (deref %tN) f) e`; for a struct with a
    pointer in it, which `new` cannot make, the struct value goes in a fresh
    cell as a one-element slice literal and `%tN` is the address of that
    element (see `lift`);
  * a package variable `x` becomes `define %tN (global x)`; an error
    variable (`var x = errors.New("…")`, whose cell holds the error) becomes
    `define %tN (global x)` and `define %tM (load (*%tN))`, and `%tM` is
    what remains;
  * an element `x[i]` of a package table (`Pkg.tables`) becomes
    `define %tN (global x)` and `define %tM (load (*%tN)[i])`, and `%tM`
    is what remains (`liftTable`); a table's element read is the one use of
    a table that is lowered.

  Where a whole argument of a call is `new(T)` or a package variable other
  than an error variable, it is passed as it is (`newObj T`, `global x`),
  since `callTo` evaluates such an argument itself; the receiver likewise.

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
  of those reads and the calls makes no difference. The one load let
  through is an element read of a package table, of which only the index
  is checked (`tabElemOk`): no translation writes a table or lets its address
  out, so no call can change it. And when every call a statement lifts is
  of a function the package lists as read-only (`Pkg.readOnly`, whose
  bodies `lowerFnCore` checks with `Analysis.readOnly`), its reads pass
  (`readOnlyCalls`): no such call writes anything its caller can see, so
  the reads give one value on either side of it. The agreement is of values
  and state for runs that complete; when both the read and the call can
  stop the run, the stop reported is the call's. -/

/-- The surface type a type name denotes, as written. -/
def stypeName (n : String) : SType :=
  if (basicType? n).isSome then .basic n else .named none n

/-- The type `T` when the expression is `new(T)`, with `new` not shadowed. -/
def newType? (sc : Scope) : SExpr → Option SType
  | .call (.ident "new") [.ident n] => if sc.has "new" then none else some (stypeName n)
  | .call (.ident "new") [.typeExpr t] => if sc.has "new" then none else some t
  | _ => none

/-- Is the expression passed to a call as it is, rather than lifted:
    `new(T)` or a package variable other than an error variable
    (`Scope.isErrVar`, read through its cell by `lift`)? -/
def keepWhole (sc : Scope) (e : SExpr) : Bool :=
  (newType? sc e).isSome ||
    match e with
    | .ident x => (sc.globalType x).isSome && !sc.isErrVar x
    | _ => false

/-- Is the name a function of the package: not `len`, `min`, `new`, `cap`,
    `copy`, `append`, `make`, a type or a name in scope? -/
def userFn (tt : TypeTable) (sc : Scope) (f : String) : Bool :=
  !(f == "len" || f == "min" || f == "new" || f == "cap" || f == "copy" || f == "append"
    || f == "make" || isTypeName tt f || sc.has f)

/-- A call argument, after lifting: `new(T)` is `newObj T`, a package
    variable `global x`, and anything else an expression. -/
def argExpr (tt : TypeTable) (sc : Scope) (e : SExpr) : Except Refusal GoExpr :=
  match newType? sc e with
  | some t => return .newObj (← resolve tt t)
  | none =>
      match e with
      | .ident x =>
          match sc.globalType x with
          | some _ => if sc.isErrVar x then fexpr tt sc e else .ok (.global (sc.pkg.qual x))
          | none => fexpr tt sc e
      | _ => fexpr tt sc e

/-- `argExpr` over a list. -/
def argExprs (tt : TypeTable) (sc : Scope) : List SExpr → Except Refusal (List GoExpr)
  | [] => .ok []
  | e :: es => return (← argExpr tt sc e) :: (← argExprs tt sc es)

/-- The receiver a method call `r.m(…)` passes, after lifting, with the name
    of its type: a pointer `r : *S` itself, `&r` for an addressable local
    `r : S`, `newObj S` for `new(S)`, and `global r` for a package variable
    of type `*S`. A field or an element (`v.X.m(…)`, `a[i].m(…)`) passes its
    address when it is of a named type `S`, as Go passes an addressable
    receiver to a method on `*S`, and its value when it is of type `*S`;
    its type is followed through the declarations (`splace`). -/
def recvOf (tt : TypeTable) (sc : Scope) (c m : String) : SExpr → Except Refusal (GoExpr × String)
  | .ident r =>
      match sc.find r with
      | some (some (.ptr (.named none s))) => .ok (.var r, s)
      | some (some (.named none s)) => .ok (.addr (.var r), s)
      | some _ => refuse c s!"method call on {r} (want a pointer to a named type)"
      | none =>
          match sc.globalType r with
          | some (.ptr (.named none s)) => .ok (.global (sc.pkg.qual r), s)
          | some _ => refuse c s!"method call on {r} (want a pointer to a named type)"
          | none => refuse c s!"{r}.{m}(…) as a statement (want a function or a method call)"
  | e =>
      match newType? sc e with
      | some (.named none s) => do return (.newObj (← resolve tt (.named none s)), s)
      | _ =>
          match e with
          | .sel _ _ | .index _ _ => do
              let (p, t) ← splace tt sc c e
              match t with
              | .named none s => return (.addr p, s)
              | .ptr (.named none s) => return (placeValue p, s)
              | _ => refuse c s!"method call .{m} on a field or element (want a named type or a pointer to one)"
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

/-- The element read `x[i]` of the package table `x` (`Pkg.tables`), of
    length `n` and element type `g`, after the statements `s` that lifted
    `i`'s calls: a temporary takes the table's cell (`global x`), a second
    the element, `load` through the first, and the second's name is what
    remains. The first temporary's one use is this read (nothing else can
    name it), so no translation writes the table or lets its address out. The
    index is read as a count, so a negative or too large one stops
    evaluation, as Go panics. -/
def liftTable (tt : TypeTable) (sc : Scope) (x : String) (n : Nat) (g : GoType)
    (s : List GoStmt) (i : SExpr) : Except Refusal (List GoStmt × Scope × SExpr) := do
  let i' ← fexpr tt sc i
  let (p, sc1) := sc.fresh (.ptr (.array n (stypeOf g)))
  let (v, sc2) := sc1.fresh (stypeOf g)
  return (s ++ [.define p (.global (sc.pkg.qual x)), .define v (.load (.idx (.deref (.var p)) i'))],
    sc2, .ident v)

/-- Is the expression an element `x[i]` of a package table? -/
def isTableElem (sc : Scope) : SExpr → Bool
  | .index (.ident x) _ => (sc.tableOf? x).isSome
  | _ => false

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
          -- An error variable: its cell's address, then the error in it.
          if sc.isErrVar x then
            let (p, sc1) := sc.fresh (.ptr t)
            let (v, sc2) := sc1.fresh t
            .ok ([.define p (.global (sc.pkg.qual x)), .define v (.load (.deref (.var p)))],
              sc2, .ident v)
          else
            let (tmp, sc') := sc.fresh t
            .ok ([.define tmp (.global (sc.pkg.qual x))], sc', .ident tmp)
      | none => .ok ([], sc, .ident x)
  | .unop op e => do
      let (s, sc, e) ← lift tt st sc e
      return (s, sc, .unop op e)
  | .binop op l r => do
      let (s1, sc, l) ← lift tt st sc l
      let (s2, sc, r) ← lift tt st sc r
      -- Go evaluates the right operand of `&&` only when the left is true,
      -- so nothing is lifted out of it to run first.
      if op == "&&" && !s2.isEmpty then
        refuse "binop" "a call, new(T) or package variable in the right operand of && (Go evaluates it only when the left operand is true)"
      -- Likewise the right operand of `||`, evaluated only when the left is
      -- false.
      else if op == "||" && !s2.isEmpty then
        refuse "binop" "a call, new(T) or package variable in the right operand of || (Go evaluates it only when the left operand is false)"
      else return (s1 ++ s2, sc, .binop op l r)
  | .index a i => do
      let (s1, sc, a) ← lift tt st sc a
      let (s2, sc, i) ← lift tt st sc i
      -- An element of a package table: read into a temporary (`liftTable`).
      match a with
      | .ident x =>
          match sc.tableOf? x with
          | some (n, g) => liftTable tt sc x n g (s1 ++ s2) i
          | none => return (s1 ++ s2, sc, .index a i)
      | _ => return (s1 ++ s2, sc, .index a i)
  | .sel e f => do
      let (s, sc, e) ← lift tt st sc e
      return (s, sc, .sel e f)
  | .deref e => do
      let (s, sc, e) ← lift tt st sc e
      return (s, sc, .deref e)
  | .typeExpr t => .ok ([], sc, .typeExpr t)
  | .sliceExpr a lo hi => do
      let (s1, sc, a) ← lift tt st sc a
      let (s2, sc, lo) ← liftOpt tt st sc lo
      let (s3, sc, hi) ← liftOpt tt st sc hi
      return (s1 ++ s2 ++ s3, sc, .sliceExpr a lo hi)
  | .rangeOf e => do
      let (s, sc, e) ← lift tt st sc e
      return (s, sc, .rangeOf e)
  | .str m => .ok ([], sc, .str m)
  | .composite t elems => do
      let (s, sc, elems) ← liftElems tt st sc elems
      return (s, sc, .composite t elems)
  -- `&T{…}`: a new cell, then each field stored into it. A keyed literal
  -- that leaves fields out stores only the fields it names, in order: the
  -- new cell already holds every field's zero value (`newObj`), which is
  -- what Go gives a field left out, whatever its type.
  --
  -- A struct with a pointer (or a slice) in it has no zero value in the
  -- evaluator (`zeroVal`: Go's is `nil`, which no value models), so `new(T)`
  -- cannot make its cell. Such a literal is built whole instead, every field
  -- given (one left out would be `nil`, and is refused): its value goes in
  -- a fresh cell as the one element of a slice literal (`sliceLit`, which
  -- allocates a cell holding exactly its elements), and the literal's value
  -- is the address of that element, `&s[0]`, a heap pointer to the struct.
  -- The cell is new and nothing else names it (the slice is a temporary no
  -- statement reads again), so this pointer behaves as Go's pointer to the
  -- new variable `&T{…}` makes: reads, writes and comparisons through it
  -- see one struct that nothing else shares. The fields' values are
  -- computed, left to right, before the cell is made, as Go computes them.
  | .addrOf (.composite (some t) elems) => do
      let (s, sc, elems) ← liftElems tt st sc elems
      let g ← resolve tt t
      if !zeroable g then do
        match ← fexpr tt sc (.composite (some t) elems) with
        | .strctLit fs => do
            let (cell, sc1) := sc.fresh (.slice t)
            let (tmp, sc2) := sc1.fresh (.ptr t)
            return (s ++ [ .define cell (.sliceLit g [.strctLit fs])
                         , .define tmp (.addr (.sliceIdx (.var cell) (.lit 0))) ],
              sc2, .ident tmp)
        | _ => refuse "addrOf" "&T{…} for a type T that is not a struct"
      else do
        let (tmp, sc') := sc.fresh (.ptr t)
        let storesOf : Except Refusal (List GoStmt) := do
          match ← fexpr tt sc' (.composite (some t) elems) with
          | .strctLit fs =>
              pure (fs.map fun (f, v) => GoStmt.store (.fld (.deref (.var tmp)) f) v)
          | _ => refuse "addrOf" "&T{…} for a type T that is not a struct"
        let stores ← match elems, g with
          | [], _ => pure []
          | _, .strct gfs =>
              if elems.all (fun e => e.1.isSome) && elems.length < gfs.length then do
                let arr ← arrangeKeyed gfs gfs (← fkeyedVals tt sc' elems)
                keyedErrOk tt sc' arr
                pure (arr.filterMap fun (f, _, v) =>
                  v.map fun e => GoStmt.store (.fld (.deref (.var tmp)) f) e)
              else storesOf
          | _, _ => storesOf
        return (s ++ GoStmt.define tmp (.newObj g) :: stores, sc', .ident tmp)
  | .addrOf e => do
      if isTableElem sc e then
        refuse "addrOf" "the address of an element of a package table (only an element read is lowered)"
      else do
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
  -- A call into another package of the package table (`qualOf`) is looked
  -- up first, `bits` included: a package that imports `bits` (for its link
  -- function `RotateLeft64`) calls it here like any other package's
  -- function. Otherwise `bits.F` and `errors.New` keep their own
  -- translations (the tuple assignment, `errNew`), their arguments lifted.
  | .call (.sel r m) args => do
      match ← qualOf sc "call" r m with
      | some (k, x) => do
        let t ← extResult "call" k x
        let (s, sc, as) ← liftArgs tt st sc args
        let gs ← extArgs tt sc "call" k x (← argExprs tt sc as)
        let (tmp, sc') := sc.fresh (stypeOf t)
        return (s ++ [.callTo (some (.var tmp)) k gs], sc', .ident tmp)
      | none =>
        match r with
        | .ident "bits" | .ident "errors" => do
          let (s, sc, as) ← liftEs tt st sc args
          return (s, sc, .call (.sel r m) as)
        | _ => do
          let (s1, sc, r) ← if keepWhole sc r then pure ([], sc, r) else lift tt st sc r
          let (recv, s) ← recvOf tt sc "call" m r
          let k := s!"{s}.{m}"
          methodKey st "call" k
          let t ← callResult sc "call" k
          let (s2, sc, as) ← liftArgs tt st sc args
          let gs ← callArgsP st sc "call" k (recv :: (← argExprs tt sc as))
          checkArgs tt sc st "call" k gs
          let (tmp, sc') := sc.fresh t
          return (s1 ++ s2 ++ [.callTo (some (.var tmp)) (sc.pkg.qual k) gs], sc', .ident tmp)
  | .call (.ident f) args =>
      if userFn tt sc f then do
        let t ← callResult sc "call" f
        let (s, sc, as) ← liftArgs tt st sc args
        let gs ← callArgsP st sc "call" f (← argExprs tt sc as)
        checkArgs tt sc st "call" f gs
        let (tmp, sc') := sc.fresh t
        return (s ++ [.callTo (some (.var tmp)) (sc.pkg.qual f) gs], sc', .ident tmp)
      else do
        let (s, sc, as) ← liftEs tt st sc args
        return (s, sc, .call (.ident f) as)
  | .call f args => do
      let (s, sc, as) ← liftEs tt st sc args
      return (s, sc, .call f as)
  -- A spread call is not itself lifted (only `append(s, xs...)` is
  -- translated, as a statement); its arguments are.
  | .callSpread f args => do
      let (s, sc, as) ← liftEs tt st sc args
      return (s, sc, .callSpread f as)
termination_by structural e => e

/-- `lift` over a slice expression's bound, when it is written. -/
def liftOpt (tt : TypeTable) (st : SigTable) (sc : Scope) :
    Option SExpr → Except Refusal (List GoStmt × Scope × Option SExpr)
  | none => .ok ([], sc, none)
  | some e => do
      let (s, sc, e) ← lift tt st sc e
      return (s, sc, some e)
termination_by structural o => o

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
  | .lit _ | .typeExpr _ | .str _ => false
  | .ident x => (sc.globalType x).isSome || (sc.tableOf? x).isSome
  | .sliceExpr a lo hi => needsLift tt sc a || needsLiftOpt tt sc lo || needsLiftOpt tt sc hi
  | .rangeOf e => needsLift tt sc e
  | .unop _ e | .sel e _ | .deref e => needsLift tt sc e
  | .binop _ l r | .index l r => needsLift tt sc l || needsLift tt sc r
  | .composite _ elems => needsLiftElems tt sc elems
  | .addrOf (.composite (some _) _) => true
  | .addrOf e => needsLift tt sc e
  | .call (.ident "new") args =>
      (newType? sc (.call (.ident "new") args)).isSome || needsLiftList tt sc args
  -- `bits.F` is lifted when the package imports `bits` (see `lift`).
  | .call (.sel (.ident "bits") _) args =>
      (sc.pkg.imports.lookup "bits").isSome || needsLiftList tt sc args
  | .call (.sel (.ident "errors") _) args => needsLiftList tt sc args
  | .call (.sel _ _) _ => true
  | .call (.ident f) args => userFn tt sc f || needsLiftList tt sc args
  | .call _ args => needsLiftList tt sc args
  | .callSpread _ args => needsLiftList tt sc args
termination_by structural e => e

/-- `needsLift` over a slice expression's bound. -/
def needsLiftOpt (tt : TypeTable) (sc : Scope) : Option SExpr → Bool
  | none => false
  | some e => needsLift tt sc e
termination_by structural o => o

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
    match ← qualOf sc c r m with
    | some (k, _) =>
      refuse c s!"{k} with several results (a call into another package is translated with one result or none)"
    | none => do
      let (s1, sc, r) ← if keepWhole sc r then pure ([], sc, r) else liftIf tt st sc r
      let (recv, s) ← recvOf tt sc c m r
      let k := s!"{s}.{m}"
      methodKey st c k
      let (s2, sc, as) ← liftArgsIf tt st sc args
      let gs ← callArgsP st sc c k (recv :: (← argExprs tt sc as))
      checkArgs tt sc st c k gs
      return some (s1 ++ s2, sc, k, gs)
  | .call (.ident f) args =>
      if userFn tt sc f then do
        let (s, sc, as) ← liftArgsIf tt st sc args
        let gs ← callArgsP st sc c f (← argExprs tt sc as)
        checkArgs tt sc st c f gs
        return some (s, sc, f, gs)
      else .ok none
  | _ => .ok none

/-- A call statement: `call`, unless an argument is `newObj`, `global` or a
    slice literal, which only `callTo` evaluates. -/
def callStmt (k : String) (gs : List GoExpr) : GoStmt :=
  if gs.any (fun g => match g with | .newObj _ | .global _ | .sliceLit _ _ => true | _ => false) then
    .callTo none k gs
  else .call k gs

/-- `make([]T, k)` as a whole right-hand side: a fresh zeroed heap array
    of `k` elements (`makeSlice`), for a constant `k` only, and of type
    `[]T`. -/
def makeRhs (tt : TypeTable) (sc : Scope) :
    List SExpr → Except Refusal (List GoStmt × Scope × GoExpr × Option SType)
  | [.typeExpr (.slice t), k] => do
      let g ← resolve tt t
      match ← fexpr tt sc k with
      | .lit n | .conv _ (.lit n) => return ([], sc, .makeSlice g n, some (.slice t))
      | _ => refuse "call" "make with a length that is not a constant"
  | _ => refuse "call" "make other than make([]T, k)"

/-- A right-hand side of `:=`, `=` or `var`, with what it needs computed
    first: `new(T)` and a package variable are the whole value, and anything
    else is lifted (a call into a temporary). `make([]T, k)` with a constant
    `k` is the whole value too (`makeSlice`). Also the type it gives a name
    it declares, when known: `*T` for `new(T)`, a package variable's type,
    a temporary's, `T` for a struct literal `T{…}`, `T` for `*p` with
    `p : *T`, `[]T` for `make([]T, k)` and for a slice expression whose
    element type is known (`sliceElem?`), and `S` for an element `a[i]` of
    a name `a` of type `[N]S`, `*[N]S` or `[]S` with `S` a struct
    (`indexElem?`). An error variable is read through its cell (`lift`). -/
def rhs (tt : TypeTable) (st : SigTable) (sc : Scope) (c : String) (e : SExpr) :
    Except Refusal (List GoStmt × Scope × GoExpr × Option SType) :=
  match newType? sc e with
  | some t => do return ([], sc, .newObj (← resolve tt t), some (.ptr t))
  | none =>
      match e with
      | .ident x =>
          match sc.globalType x with
          | some t =>
              if sc.isErrVar x then liftedRhs
              else .ok ([], sc, .global (sc.pkg.qual x), some t)
          | none => do return ([], sc, ← fvalue tt sc c e, none)
      | .call (.ident "make") margs => makeRhs tt sc margs
      | _ => liftedRhs
where
  /-- The element type `S` of the name `y` of type `[N]S`, `*[N]S` or `[]S`
      in scope `sc1` (written out or declared, `arrayElem?`), when `S` is a
      struct, as written. Only a struct's: `t := a[i]` then reads `t.f`. -/
  indexElem? (sc1 : Scope) (y : String) : Option SType :=
    match sc1.find y with
    | some (some t) =>
        let u := match t with
          | .ptr p => arrayElem? sc1.pkg p
          | .slice u => some u
          | t => arrayElem? sc1.pkg t
        match u with
        | some u =>
            match resolve tt u with
            | .ok (.strct _) => some u
            | _ => none
        | none => none
    | _ => none
  /-- Any other right-hand side: lifted, translated, and its type when
      known (see above). -/
  liftedRhs : Except Refusal (List GoStmt × Scope × GoExpr × Option SType) := do
    let (pre, sc1, e') ← liftIf tt st sc e
    let v ← fvalue tt sc1 c e'
    let ty := match e' with
      | .ident y => if sc1.temps.contains y then (sc1.find y).join else none
      | .composite (some t) _ => some t
      | .deref (.ident y) =>
          match sc1.find y with
          | some (some (.ptr t)) => some t
          | _ => none
      | .sliceExpr _ _ _ => (sliceElem? tt sc1 v).map fun g => .slice (stypeOf g)
      | .index (.ident y) _ => indexElem? sc1 y
      | _ => none
    return (pre, sc1, v, ty)

/-- Several right-hand sides, each as `rhs` takes it, left to right: the
    statements they need first, the scope, and each value with the type it
    gives a name it declares. -/
def rhsList (tt : TypeTable) (st : SigTable) (c : String) :
    Scope → List SExpr → Except Refusal (List GoStmt × Scope × List (GoExpr × Option SType))
  | sc, [] => .ok ([], sc, [])
  | sc, e :: es => do
      let (p1, sc, v, ty) ← rhs tt st sc c e
      let (p2, sc, vs) ← rhsList tt st c sc es
      return (p1 ++ p2, sc, (v, ty) :: vs)

/-- `liftIf` over a list, left to right. -/
def liftIfList (tt : TypeTable) (st : SigTable) :
    Scope → List SExpr → Except Refusal (List GoStmt × Scope × List SExpr)
  | sc, [] => .ok ([], sc, [])
  | sc, e :: es => do
      let (p1, sc, e) ← liftIf tt st sc e
      let (p2, sc, es) ← liftIfList tt st sc es
      return (p1 ++ p2, sc, e :: es)

/-- `tmp[j] = g_j` for each value, `j` counting from `j`. -/
def storesAt (tmp : String) : Nat → List GoExpr → List GoStmt
  | _, [] => []
  | j, g :: gs => .store (.idx (.var tmp) (.lit j)) g :: storesAt tmp (j + 1) gs

/-- The operand of a range loop: the statements that compute it first, the
    scope, the operand, and its element type when known. An array literal
    `[N]T{…}` (positional, at most `N` elements) is built in a fresh
    temporary array, element by element, as Go builds the literal before the
    loop starts; the missing elements are the zero value `var` gives. A name
    of array or slice type, and a slice expression, are the operand as they
    are: `forRange` copies an array, as Go ranges over a copy. A pointer is
    refused. -/
def rangeOperand (tt : TypeTable) (st : SigTable) (sc : Scope) (e : SExpr) :
    Except Refusal (List GoStmt × Scope × GoExpr × Option GoType) := do
  match e with
  | .composite (some ty) elems =>
      match ← resolve tt ty with
      | .array n g =>
          if elems.any (fun el => el.1.isSome) then
            refuse "forRange" "a keyed array literal as the range operand"
          else if elems.length > n then
            refuse "forRange" "an array literal with more elements than its length"
          else do
            let (pre, sc1, vals) ← liftIfList tt st sc (elems.map (·.2))
            let gs ← typedLits "forRange" g (← fexprs tt sc1 vals)
            elemsErrOk tt sc1 "forRange" g gs
            let (tmp, sc2) := sc1.fresh ty
            return (pre ++ GoStmt.varDecl tmp (.array n g) :: storesAt tmp 0 gs, sc2, .var tmp,
              some g)
      | _ => refuse "forRange" "a composite literal that is not an array as the range operand"
  | _ => do
      let (pre, sc1, e1) ← liftIf tt st sc e
      let g ← fexpr tt sc1 e1
      match g with
      | .var y =>
          match nameType tt sc1 y with
          | some (.array _ t) | some (.slice t) => return (pre, sc1, g, some t)
          | some (.ptr _) => refuse "forRange" "range over a pointer (want an array or a slice)"
          | _ => return (pre, sc1, g, none)
      | _ => return (pre, sc1, g, sliceElem? tt sc1 g)

/-- The two operands of `copy(dst, src)`, lifted and translated, refused
    when their element types are known to differ (Go refuses it at compile
    time). -/
def copyParts (tt : TypeTable) (st : SigTable) (sc : Scope) (d s : SExpr) :
    Except Refusal (List GoStmt × Scope × GoExpr × GoExpr) := do
  let (pre, sc1, as) ← liftArgsIf tt st sc [d, s]
  match as with
  | [d, s] => do
      let d' ← fexpr tt sc1 d
      let s' ← fexpr tt sc1 s
      match sliceElem? tt sc1 d', sliceElem? tt sc1 s' with
      | some u, some w =>
          if u == w then return (pre, sc1, d', s')
          else refuse "exprStmt" "copy between slices of different element types"
      | _, _ => return (pre, sc1, d', s')
  | _ => refuse "exprStmt" "copy with other than two arguments"

/-- The target of a two-target assignment with the calls in its index
    operand lifted, in Go's order (the left-hand operands before the
    values). Any other operand that would need lifting is refused. -/
def liftTarget (tt : TypeTable) (st : SigTable) (sc : Scope) :
    SExpr → Except Refusal (List GoStmt × Scope × SExpr)
  | .index a i =>
      if sc.prog && needsLift tt sc a then
        refuse "assign" "a call, new(T) or package variable in an assignment target's operand"
      else do
        let (s, sc, i) ← liftIf tt st sc i
        return (s, sc, .index a i)
  | l =>
      if sc.prog && needsLift tt sc l then
        refuse "assign" "a call, new(T) or package variable in an assignment target's operand"
      else .ok ([], sc, l)

/-- Is the statement a call? -/
def isCallStmt : GoStmt → Bool
  | .call _ _ | .callTo _ _ _ => true
  | _ => false

/-- The target `a[i]` of a one-target assignment `a[i] = v` or of `a[i] op=
    v` with the calls in its index `i` lifted, to run before the value's
    calls, in Go's order (the operands of the index expressions on the left
    are evaluated before the expressions on the right, calls in lexical
    left-to-right order). Only when the index holds a call (`isCallStmt`
    among what `lift` gives) and `a` nothing to lift; otherwise the target
    is returned unchanged, with no statements, and translated (or refused)
    exactly as before, a lifting refusal included. -/
def liftIndexCall (tt : TypeTable) (st : SigTable) (sc : Scope) :
    SExpr → List GoStmt × Scope × SExpr
  | .index a i =>
      if sc.prog && !needsLift tt sc a && needsLift tt sc i then
        match lift tt st sc i with
        | .ok (s, sc', i') =>
            if s.any isCallStmt then (s, sc', .index a i') else ([], sc, .index a i)
        | .error _ => ([], sc, .index a i)
      else ([], sc, .index a i)
  | l => ([], sc, l)

/-- Is the statement a `break`? -/
def isBreak : SStmt → Bool
  | .brk _ => true
  | _ => false

/-- The names of `a, b, … := e1, e2, …`, bound to the values in order: `_`
    to a fresh temporary (so that the value is still evaluated, as Go
    evaluates it), a name of the current block assigned, and any other name
    declared with the type its value gives it. The caller has checked that
    no value reads one of the names, so binding them one after another is
    binding them together, as Go does. -/
def defineMany (tt : TypeTable) :
    Scope → List String → List (GoExpr × Option SType) → Except Refusal (List GoStmt × Scope)
  | sc, [], [] => .ok ([], sc)
  | sc, x :: xs, (v, ty) :: vs => do
      if x == "_" then do
        let (tmp, sc1) := sc.freshAny
        let (rest, sc2) ← defineMany tt sc1 xs vs
        return (.define tmp (← defaultLit "define" v) :: rest, sc2)
      else if sc.inBlock x then do
        let (p, t) ← target tt sc (.ident x)
        let v' ← typedLitOpt "define" t v
        sliceOk tt sc "define" t v'
        errOkOpt tt sc "define" t v'
        let g := match p with
          | .var y => GoStmt.assign y v'
          | p => .store p v'
        let (rest, sc2) ← defineMany tt sc xs vs
        return (g :: rest, sc2)
      else do
        nameOk tt sc "define" x
        let (rest, sc2) ← defineMany tt (sc.declare x ty) xs vs
        return (.define x (← defaultLit "define" v) :: rest, sc2)
  | _, _, _ => refuse "define" "a number of names other than the number of values"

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
  -- A range loop's operand is listed and its body is not, and the order
  -- check needs no more. `lateReads` asks which reads lifting moved across
  -- a call within the statements ONE surface statement became. A range
  -- loop's lifted calls come from its operand alone (an array literal's
  -- elements included), and they run before the loop, where Go evaluates
  -- the operand; each statement of the body is lowered by `fstmts` with its
  -- own check, and the body runs after the operand in Go and in the lowered
  -- program alike, so no read of the body is ever moved across a call lifted
  -- out of the operand. The body is walked by `stmtMentions`.
  | .store2 p1 p2 e1 e2 => [.addr p1, .addr p2, e1, e2]
  | .copyTo lhs d s => (lhs.map GoExpr.addr).toList ++ [d, s]
  | .forRange _ _ e _ => [e]
  | .brkIf c => [c]
  | .brk | .varDeclHeap _ _ => []
  -- A general `if` and a condition loop: the condition, and not the
  -- statements under them, which `stmtMentions` walks. Lowering emits both
  -- (the general `if`, `switch` and the condition loop).
  | .ifElse c _ _ | .forCond c _ => [c]
  -- `append` and the n-way forms: every place by its address and every
  -- operand. Lowering emits `appendTo`, `appendSpread` and `storeN`;
  -- `defineN` is never emitted.
  | .appendTo lhs s xs => [.addr lhs, s] ++ xs
  | .appendSpread lhs s src => [.addr lhs, s, src]
  | .storeN ps es => ps.map GoExpr.addr ++ es
  | .defineN _ es => es

mutual

/-- `e` with every element read `t[i]` of the variable `t` replaced by its
    index `i`: what is left for `stable` to check of a read made after the one
    call whose result `t` holds, when no other call follows it (see
    `afterCallReads`). -/
def eraseRes (t : String) : GoExpr → GoExpr
  | .index (.var x) i => if x == t then eraseRes t i else .index (.var x) (eraseRes t i)
  | .index s i => .index (eraseRes t s) (eraseRes t i)
  | .bnot e => .bnot (eraseRes t e)
  | .neg e => .neg (eraseRes t e)
  | .bin op l r => .bin op (eraseRes t l) (eraseRes t r)
  | .conv ty e => .conv ty (eraseRes t e)
  | .len e => .len (eraseRes t e)
  | .min2 a b => .min2 (eraseRes t a) (eraseRes t b)
  | .addr p => .addr (eraseResPlace t p)
  | .load p => .load (eraseResPlace t p)
  | .strctLit fs => .strctLit (eraseResFields t fs)
  | .slice s lo hi => .slice (eraseRes t s) (eraseRes t lo) (eraseRes t hi)
  | .cap e => .cap (eraseRes t e)
  | .convPtr ty e => .convPtr ty (eraseRes t e)
  | .sliceLit ty es => .sliceLit ty (eraseResList t es)
  | .errOf ty e => .errOf ty (eraseRes t e)
  | e@(.lit _) | e@(.var _) | e@(.newObj _) | e@(.global _) | e@(.makeSlice _ _)
  | e@(.errNew _) | e@.errNil | e@(.boolLit _) | e@.nilPtr => e

/-- `eraseRes` on a place's operands. -/
def eraseResPlace (t : String) : GoPlace → GoPlace
  | .var x => .var x
  | .idx p i => .idx (eraseResPlace t p) (eraseRes t i)
  | .fld p f => .fld (eraseResPlace t p) f
  | .deref e => .deref (eraseRes t e)
  | .sliceIdx s i => .sliceIdx (eraseRes t s) (eraseRes t i)

/-- `eraseRes` over a struct literal's fields. -/
def eraseResFields (t : String) : List (String × GoExpr) → List (String × GoExpr)
  | [] => []
  | (f, e) :: fs => (f, eraseRes t e) :: eraseResFields t fs

/-- `eraseRes` over a list of expressions. -/
def eraseResList (t : String) : List GoExpr → List GoExpr
  | [] => []
  | e :: es => eraseRes t e :: eraseResList t es

end

/-- The reads after a call `s` that the order check must see, given the
    statements `ss` after it. When `s` is the only call, `t := f(…)`, and no
    call follows, an element read `t[i]` of its result is ordered after the
    call in Go too: it reads the value the call returned, and nothing runs
    between the call's return and the read (as in `int(v.Bytes()[0] & 1)`).
    So only its index is left to check (`eraseRes`). Any other read, and
    every read when another call follows (`f()[0] + g()`, where Go leaves
    the order of the element read and `g`'s call unspecified), is checked
    whole. -/
def afterCallReads (s : GoStmt) (ss : List GoStmt) : List GoExpr :=
  match s with
  | .callTo (some (.var t)) _ _ =>
      if ss.any isCallStmt then ss.flatMap stmtReads
      else (ss.flatMap stmtReads).map (eraseRes t)
  | _ => ss.flatMap stmtReads

/-- The reads of the statements before the first call among them, and
    after it the reads of the rest (`afterCallReads`); `none` when there is
    no call. -/
def lateReadsAux : List GoStmt → Option (List GoExpr)
  | [] => none
  | s :: ss =>
      if isCallStmt s then some (afterCallReads s ss)
      else (lateReadsAux ss).map (stmtReads s ++ ·)

/-- What the statements one surface statement became read, other than the
    first call's own operands, when they hold a call at all: the reads
    before that call (the fields of an `&T{…}` built ahead of it) and every
    read after it. Empty when they hold no call. -/
def lateReads (ss : List GoStmt) : List GoExpr :=
  (lateReadsAux ss).getD []

mutual

/-- Is every call in the statement, `call f …` or `callTo _ f …`, of a name
    in `ro`, recursing into blocks and loop bodies? A statement with no call
    is. -/
def callsOnly (ro : List String) : GoStmt → Bool
  | .call f _ | .callTo _ f _ => ro.contains f
  | .forCount _ _ body | .forRange _ _ _ body | .forCond _ body => callsOnlyList ro body
  | .ifElse _ t e => callsOnlyList ro t && callsOnlyList ro e
  -- Every other form makes no call: each is listed, so that a new form is
  -- classified here before it compiles.
  | .varDecl _ _ | .define _ _ | .assign _ _ | .assignIdx _ _ _ | .compound _ _ _
  | .ifReturn _ _ | .ifPanic _ _ | .ret _ | .retVoid | .store _ _ | .tuple _ _ _
  | .brk | .brkIf _ | .store2 _ _ _ _ | .copyTo _ _ _ | .varDeclHeap _ _
  | .appendTo _ _ _ | .appendSpread _ _ _ | .storeN _ _ | .defineN _ _ => true

/-- `callsOnly` over a statement list. -/
def callsOnlyList (ro : List String) : List GoStmt → Bool
  | [] => true
  | s :: ss => callsOnly ro s && callsOnlyList ro ss

end

/-- Does the package list functions as read-only (`Pkg.readOnly`), and is
    every call among the statements `ss` (in blocks and loops too) of one of
    them (`callsOnlyList`)? False when none is listed. Such a callee writes
    nothing its caller can see (`lowerFnCore` checks each listed body with
    `Analysis.readOnly`), so whether Go reads an operand before or after it,
    the read gives one value: the order check passes the reads that `ss`,
    the statements one surface statement became, make next to their calls. -/
def readOnlyCalls (pk : Pkg) (ss : List GoStmt) : Bool :=
  match pk.readOnly with
  | [] => false
  | ro => callsOnlyList (ro.map Prod.fst) ss

/-- The name of the first function the package lists as read-only whose
    lowered body is not (`Analysis.readOnly`), for `lowerFnCore`'s refusal;
    empty when there is none. -/
def notReadOnly (pk : Pkg) : String :=
  match pk.readOnly.find? (fun (_, f) => !Analysis.readOnly f) with
  | some (n, _) => n
  | none => ""

/-- Does the program `prog` link each name the package lists as read-only
    (`Pkg.readOnly`) to a read-only body? The body checked is `prog.lookup
    n`, the one `invoke` runs for a call of `n`, not the body the list
    carries; a name the program does not link fails. Lowering checks the
    listed bodies; this is the check, made where a program is linked, that
    the calls run those bodies' kind: the read-only rule is sound for a
    program only when it holds. -/
def readOnlyLinked (pk : Pkg) (prog : Program) : Bool :=
  pk.readOnly.all fun (n, _) => match prog.lookup n with
    | some f => Analysis.readOnly f
    | none => false

/-- The statements `ss` with their late reads (`lateReads`), for the order
    check, or nothing when there are none. -/
def lateGroup (ss : List GoStmt) : List (List GoStmt × List GoExpr) :=
  match lateReads ss with
  | [] => []
  | l => [(ss, l)]

mutual

/-- The temporaries the statement binds to the cell of one of the package
    tables `tabs` (by their names as the body uses them), `define p (global
    x)`, recursing into blocks: only `liftTable` makes such a statement for
    a table, its `p` fresh, read once, by the element read after it. -/
def tabPtrs (tabs : List String) : GoStmt → List String
  | .define p (.global g) => if tabs.contains g then [p] else []
  | .forCount _ _ body => tabPtrsList tabs body
  | .forRange _ _ _ body => tabPtrsList tabs body
  | .ifElse _ t e => tabPtrsList tabs t ++ tabPtrsList tabs e
  | .forCond _ body => tabPtrsList tabs body
  | _ => []

/-- `tabPtrs` over a statement list. -/
def tabPtrsList (tabs : List String) : List GoStmt → List String
  | [] => []
  | s :: ss => tabPtrs tabs s ++ tabPtrsList tabs ss

end

mutual

/-- Can no call change the expression's value, given the locals `addr`
    whose address the function takes? A literal, a local not in `addr` (and
    a part of one, `x.f` or `x[i]`), an allocation and a package variable's
    pointer cannot; a load through a pointer and a slice element can. A
    slice expression, `cap` and a pointer conversion are stable when their
    operands are: slicing reads a slice's header, or the LENGTH of the array
    a pointer points to, which no write changes (a write keeps a location's
    kind, `sameKind`, and two arrays of one kind have one length), and a
    conversion reads its pointee's kind only. -/
def stable (addr : List String) : GoExpr → Bool
  | .lit _ | .newObj _ | .global _ => true
  | .var x => !addr.contains x
  | .bnot e | .neg e | .conv _ e | .len e => stable addr e
  | .bin _ l r | .min2 l r => stable addr l && stable addr r
  | .index _ _ => false
  | .load p => stableLocal addr p
  | .addr p => stablePlace addr p
  | .strctLit fs => stableFields addr fs
  | .slice s lo hi => stable addr s && stable addr lo && stable addr hi
  | .cap e | .convPtr _ e | .errOf _ e => stable addr e
  | .makeSlice _ _ | .errNew _ | .errNil | .boolLit _ | .nilPtr => true
  -- A slice literal allocates a fresh array; its elements are read.
  | .sliceLit _ es => stableList addr es

/-- Is the place part of a local not in `addr`, reached through no pointer,
    with stable operands? -/
def stableLocal (addr : List String) : GoPlace → Bool
  | .var x => !addr.contains x
  | .idx p i => stableLocal addr p && stable addr i
  | .fld p _ => stableLocal addr p
  | .deref _ => false
  | .sliceIdx _ _ => false

/-- `stable` for a place's operands. Resolving `s[i]` on a heap slice reads
    the slice's header and the index only, not the element. -/
def stablePlace (addr : List String) : GoPlace → Bool
  | .var _ => true
  | .idx p i => stablePlace addr p && stable addr i
  | .fld p _ => stablePlace addr p
  | .deref e => stable addr e
  | .sliceIdx s i => stable addr s && stable addr i

/-- `stable` over a struct literal's fields. -/
def stableFields (addr : List String) : List (String × GoExpr) → Bool
  | [] => true
  | (_, e) :: fs => stable addr e && stableFields addr fs

/-- `stable` over a list of expressions. -/
def stableList (addr : List String) : List GoExpr → Bool
  | [] => true
  | e :: es => stable addr e && stableList addr es

end

/-- Is the late read an element read of a package table, `load (idx (deref
    p) i)` with `p` one of the temporaries `ps` that hold a table's cell
    (`tabPtrs`), with a stable index? The order check lets it through: no
    call can change the element, since no translation writes a table or
    lets its address out (`Pkg.tables`), so the table holds its initial
    value throughout, whichever side of a call Go reads it on. -/
def tabElemOk (addr ps : List String) : GoExpr → Bool
  | .load (.idx (.deref (.var p)) i) => ps.contains p && stable addr i
  | _ => false

/-- Do the late reads pass the order check, given the locals `addr` whose
    address the function takes and the temporaries `ps` holding a package
    table's cell? Each group, the reads one statement made next to its
    calls with the statements it became, passes when every call among those
    statements is of a function listed as read-only (`readOnlyCalls`), and
    otherwise when each read is `stable` or a table's element read
    (`tabElemOk`). With nothing listed, every read is checked. -/
@[simp] def lateOk (pk : Pkg) (addr ps : List String) :
    List (List GoStmt × List GoExpr) → Bool
  | [] => true
  | (gs, l) :: r =>
      (readOnlyCalls pk gs || l.all (fun e => stable addr e || tabElemOk addr ps e))
        && lateOk pk addr ps r

mutual

/-- Does the statement read or write the name `x`? -/
def stmtMentions (x : String) : GoStmt → Bool
  | .forCount j b body => j == x || b.vars.contains x || stmtsMention x body
  | .forRange j y e body =>
      j == x || y == some x || e.vars.contains x || stmtsMention x body
  | .ifElse c t e => c.vars.contains x || stmtsMention x t || stmtsMention x e
  | .forCond c body => c.vars.contains x || stmtsMention x body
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
        let (p, pt) ← target tt sc (.ident x)
        errOkOpt tt sc "define" pt v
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
      let (p, pt) ← target tt sc l
      errOkOpt tt sc "assign" pt v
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

/-- A returned value `v` (translated from `e`) against its result type `t`,
    each result slot checked against the result types:

    * `nil` where a pointer is wanted is the nil pointer, `nilPtr`; the one
      place lowering writes it;
    * `T(a)`, `T` a declared type whose underlying type `u` is an integer,
      where an `error` is wanted, is the error of dynamic type `T` and value
      `u(a)`, `errOf "T" (conv u a)`; the one place lowering writes it;
    * otherwise the value is given its type (`typedLit`, which refuses `nil`
      where anything but an error or, here, a pointer is wanted, and any
      value whose form is not an error's where an error is wanted), and a
      name or place whose type lowering knows is refused when one of the
      two types is `error` and the other is not.

    So the two values that are not Go's, `nil` where a pointer is wanted as
    the nil error and `T(a)` where an error is wanted as a plain integer,
    are never written. -/
def retSlot (tt : TypeTable) (sc : Scope) (c : String) (t : GoType) (e : SExpr) (v : GoExpr) :
    Except Refusal GoExpr :=
  match t, v, e with
  | .ptr _, .errNil, _ => .ok .nilPtr
  | .error, .conv u a, .call (.ident n) [_] =>
      match basicType? n, tt.lookup n with
      | none, some u' =>
          if isIntType u' && u' == u then .ok (.errOf n (.conv u a))
          else typedLit c t v
      | _, _ => typedLit c t v
  | _, _, _ => do
      let v ← typedLit c t v
      match t with
      | .error =>
          match v with
          | .errNil | .errNew _ | .errOf _ _ => .ok v
          | _ =>
              if exprType? tt sc v == some .error then .ok v
              else refuse c "a value that lowering does not know to be an error where an error is wanted"
      | _ =>
          if exprType? tt sc v == some .error then
            refuse c "an error where a value of a type other than error is wanted"
          else .ok v

/-- `retSlot` where the result type may be unknown (`typedLitOpt`). -/
def retSlotOpt (tt : TypeTable) (sc : Scope) (c : String) :
    Option GoType → SExpr → GoExpr → Except Refusal GoExpr
  | some t, e, v => retSlot tt sc c t e v
  | none, _, v => typedLitOpt c none v

/-- Several returned values, each lifted in turn, given its result type and
    checked as a returned value (`retSlot`). -/
def retValues (tt : TypeTable) (st : SigTable) :
    Scope → List GoType → List SExpr → Except Refusal (List GoStmt × Scope × List GoExpr)
  | sc, [], [] => .ok ([], sc, [])
  | sc, t :: ts, e :: es => do
      let (s1, sc, e) ← liftIf tt st sc e
      let v ← retSlot tt sc "ret" t e (← retValue tt sc e)
      let (s2, sc, vs) ← retValues tt st sc ts es
      return (s1 ++ s2, sc, v :: vs)
  | _, _, _ => refuse "ret" "a number of returned values other than the number of results"

/-- The head of a counted loop `for i := k; i < bound; i++`: the counter's
    name checked, the bound translated, and the body's scope, with the
    counter declared as an `int` in a block of its own. A constant bound
    `n` becomes the `int` constant `n - k`, the iteration count. With
    `k ≠ 0` the loop counts from 0 instead, and a body that reads the
    counter gets it as the count plus `k` (`fromLoop`). A bound `b` that is not
    a constant then becomes `min(b, b - k)`: Go runs the body `b - k` times
    when `b > k` and not at all otherwise, and `forCount` runs it as many
    times as its bound when that is positive and not at all otherwise
    (`loopBound`). Where `b - k` does not overflow it is below `b`, so the
    minimum is `b - k`; where it wraps (`b` within `k` of the least `int`)
    `b` is negative and is the minimum, and Go runs the body no times
    either. So the two loops agree for every `b`. -/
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
             else if litFits .int k then pure (GoExpr.min2 b (.bin .sub b (.lit k)))
             else refuse c s!"the loop start {k} is out of range for int"
    let sc' := sc.declare i (some (.basic "int"))
    return ({ sc' with outer := sc'.locals.length, loop := true }, b)

/-- The counted loop `for i := 0; i < b; i++ { body }`, when the evaluator's
    bound check (`loopBoundSafe`) accepts it; each way it can fail is
    refused by name. -/
def loopStmt (c i : String) (b : GoExpr) (body : List GoStmt) : Except Refusal GoStmt :=
  if (GoStmt.assignedList body).any (fun y => b.vars.contains y || y == i) then
    refuse c "a loop body that assigns its counter or a variable its bound reads"
  else if b.readsStore && GoStmt.writesStoreList body then
    refuse c "a loop whose body may write memory its bound reads"
  else if GoStmt.writesIndirectList body && !b.isLitBound
      && (GoStmt.addrRootsList body).any (fun y => b.vars.contains y) then
    refuse c "a loop body that makes a call or writes through a pointer and takes the address of a variable its bound reads"
  else if GoStmt.writesIndirectList body && (GoStmt.addrRootsList body).contains i then
    refuse c "a loop body that takes the address of its counter"
  else if loopBoundSafe i b body then .ok (.forCount i b body)
  else refuse c "a loop the evaluator's bound check refuses"

/-- The counted loop `for i := k; i < bound; i++ { body }` with `k ≠ 0`,
    its bound `b` the iteration count (`loopHead`) and its body translated
    (`body`, with the scope `sc` after it). A body that does not use `i`
    counts from 0 instead, the same loop. A body that uses it counts a fresh
    temporary `t` (a name Go cannot spell) from 0 instead and starts each
    iteration with `i := t + k`: as `t` runs over `0 … b - 1`, `i` runs over
    `k … bound - 1`, Go's values, and `t + k` never overflows (it is below
    `bound`). Each iteration declares `i` afresh in its own block, as Go 1.22
    gives each iteration its own `i`; so the body may read `i` but not
    assign it (the counter checks of `loopStmt` on the body as written, `i`
    the counter), since an assignment in Go would move the next iteration's
    start. -/
def fromLoop (i : String) (k : Nat) (b : GoExpr) (body : List GoStmt) (sc : Scope) :
    Except Refusal (GoStmt × Scope) := do
  if stmtsMention i body then do
    let _ ← loopStmt "forFrom" i b body
    let (t, sc') := sc.fresh (.basic "int")
    let g ← loopStmt "forFrom" t b (.define i (.bin .add (.var t) (.conv .int (.lit k))) :: body)
    return (g, sc')
  else return (← loopStmt "forFrom" i b body, sc)

/-! ### `append`, n-way assignment, `switch` and a bare `return`

  **`append`.** `x = append(s, x1, …)`, `x = append(s, src...)`, the same
  with `x := …`, and `return append(…)` are translated, in a program only
  (only a heap slice grows), to `appendTo` and `appendSpread`, which write
  their result through `writeResult` as `copyTo` does. So `x := append(…)`
  appends into a fresh temporary, which `appendTo` binds, and then declares
  `x` from it: appending straight into `x` would assign an `x` of an
  enclosing block instead of shadowing it. `return append(…)` appends into a
  fresh temporary too and returns it. The operands are lifted left to right
  (`liftIfList`: a call, `new(T)` or a package variable into a temporary)
  and must then be pure: `make` and a slice literal as the slice are refused
  by `fexpr`, so `append(make([]T, 0), x)` never reaches the evaluator,
  which would refuse it. A bare constant element takes the slice's element
  type when lowering knows it (`typedLits`); a slice of another element type
  is refused (`sliceOk`). `append` used as a value anywhere else, and any
  other spread call, are refused.

  **n-way assignment.** `l1, …, ln = e1, …, en` with `n ≥ 3` is `storeN`:
  the calls in the targets' index operands and then those in the values are
  lifted in Go's order, as for `store2` (which two targets keep, so no
  lowered tree changes), and `storeN` resolves every target and evaluates
  every value before it writes any. The values are pure after lifting
  (`fvalue`), which is what `storeN` takes. `_` is refused as a target
  there. `a, b, … := e1, e2, …` keeps its translation (`defineMany`): the
  values computed first, then each name bound, a name of the current block
  assigned and any other declared, `_` to a fresh temporary; `defineN` is
  not emitted, so its refusal of a name already in scope never arises.

  **`switch`.** `switch tag { case a, b: B1; case c: B2; default: D }` is
  the chain `if tag == a { B1 } else if tag == b { B1 } else if tag == c {
  B2 } else { D }`: the cases compared in source order, a case list one
  comparison per expression, the default last wherever it is written, and no
  `else` when there is none. Go evaluates the tag once and the case
  expressions in order until one matches; a tag holding a call is lifted
  into a temporary first, and a case expression holding one is refused, so
  every comparison is pure and evaluating the tag in each changes nothing.
  Each clause body is a block of its own. A switch with no case clause is
  refused (the tag, which Go evaluates, would not be), as are two
  `default`s. `break` in a clause leaves the switch in Go, not a loop, so a
  clause body is translated as outside any loop (`Scope.loop` false): a
  `break` there is refused, and one in a loop inside the clause leaves that
  loop. `fallthrough` is an identifier standing as a statement, which the
  builders refuse.

  **A bare `return`** with named results returns the results' locals. Go
  refuses one where a named result is shadowed ("result parameter not in
  scope at return"); so does this translation (`resultsInScope`). -/

/-- `append(s, x1, …, xn)` (`spread` false) or `append(s, src...)` (`spread`
    true), in a program: the statements that lift its operands, the scope,
    the statement that appends into a given place, and the slice's element
    type when lowering knows it. `want` is the type of where the result
    goes, when known. -/
def appendParts (tt : TypeTable) (st : SigTable) (sc : Scope) (c : String) (spread : Bool)
    (args : List SExpr) (want : Option GoType) :
    Except Refusal (List GoStmt × Scope × (GoPlace → GoStmt) × Option GoType) := do
  if !sc.prog then refuse c "append outside a program (only a heap slice grows)"
  else if sc.has "append" then refuse c "a call of a local named append"
  else do
    let (pre, sc1, as) ← liftIfList tt st sc args
    match as with
    | [] => refuse c "append with no arguments"
    | s :: rest => do
        let s' ← fexpr tt sc1 s
        let et := sliceElem? tt sc1 s'
        sliceOk tt sc1 c want s'
        if spread then
          match rest with
          | [src] => do
              let src' ← fexpr tt sc1 src
              match et with
              | some u => sliceOk tt sc1 c (some (.slice u)) src'
              | none =>
                  -- The element type is unknown, so the source cannot be
                  -- checked against it (`sliceOk`): refused, as the
                  -- element-by-element form is.
                  refuse c "append(s, xs...) to a slice whose element type lowering does not know"
              return (pre, sc1, fun p => GoStmt.appendSpread p s' src', et)
          | _ => refuse c "append(s, xs...) with other than one argument after the slice"
        else do
          let xs ← fexprs tt sc1 rest
          let xs ← match et with
            | some t => do
                let xs ← typedLits c t xs
                elemsErrOk tt sc1 c t xs
                pure xs
            | none =>
                -- The element type is unknown, so it may be `error`, and no
                -- element's translation tells it apart from a typed error
                -- (a pointer conversion lowers to its bare operand): refused.
                refuse c "append to a slice whose element type lowering does not know"
          return (pre, sc1, fun p => GoStmt.appendTo p s' xs, et)

/-- `liftTarget` over a list of targets, left to right. -/
def liftTargets (tt : TypeTable) (st : SigTable) :
    Scope → List SExpr → Except Refusal (List GoStmt × Scope × List SExpr)
  | sc, [] => .ok ([], sc, [])
  | sc, l :: ls => do
      let (p1, sc, l) ← liftTarget tt st sc l
      let (p2, sc, ls) ← liftTargets tt st sc ls
      return (p1 ++ p2, sc, l :: ls)

/-- The places and values of `l1, …, ln = e1, …, en`, each value given its
    target's type and checked as an assigned value is. -/
def storeParts (tt : TypeTable) (sc : Scope) :
    List SExpr → List SExpr → Except Refusal (List GoPlace × List GoExpr)
  | [], [] => .ok ([], [])
  | l :: ls, e :: es => do
      let (q, t) ← target tt sc l
      let v ← typedLitOpt "assign" t (← fvalue tt sc "assign" e)
      sliceOk tt sc "assign" t v
      errOkOpt tt sc "assign" t v
      valuePtrOk tt sc "assign" t v
      let (qs, vs) ← storeParts tt sc ls es
      return (q :: qs, v :: vs)
  | _, _ => refuse "assign" "a number of targets other than the number of values"

/-- The comparisons `tag == e` of one case list, in order. A case expression
    that would need lifting is refused: Go evaluates it only when no earlier
    case matched. -/
def caseConds (tt : TypeTable) (sc : Scope) (tag : SExpr) : List SExpr → Except Refusal (List GoExpr)
  | [] => .ok []
  | e :: es =>
      if needsLift tt sc e then
        refuse "switch" "a call, new(T) or package variable in a case expression (Go evaluates it only when no earlier case matched)"
      else do
        let g ← fexpr tt sc (.binop "==" tag e)
        return g :: (← caseConds tt sc tag es)

/-- Each case clause's comparisons, each paired with the clause's body, in
    source order. -/
def switchConds (tt : TypeTable) (sc : Scope) (tag : SExpr) :
    List (List SExpr × List GoStmt) → Except Refusal (List (GoExpr × List GoStmt))
  | [] => .ok []
  | (es, b) :: rest => do
      if es.isEmpty then refuse "switch" "a case clause with no expression"
      else do
        let cs ← caseConds tt sc tag es
        return cs.map (fun c => (c, b)) ++ (← switchConds tt sc tag rest)

/-- The `if` chain of a switch: each comparison in order, the default `d`
    last. -/
def switchChain (d : List GoStmt) : List (GoExpr × List GoStmt) → List GoStmt
  | [] => d
  | (c, b) :: rest => [.ifElse c b (switchChain d rest)]

/-- Is each named result's one declaration the one in scope? Go refuses a
    bare `return` where an inner block redeclares one. -/
def resultsInScope (sc : Scope) : Bool :=
  sc.resNames.all (fun r => (sc.locals.filter (fun l => l.1 == r)).length ≤ 1)

/-! The statement forms below are translated by functions of their own,
  outside `fstmt`, which calls each in one line. The kernel and the
  elaborator unfold `fstmt` once per statement, its whole body each time, so
  keeping its arms short keeps the existing translations as cheap to check
  as they were (`Tests/Lower.lean` checks some with the elaborator's `rfl`,
  under its default heartbeat limit). -/

/-- A block nested in the current one: the names declared so far belong to
    enclosing blocks. -/
def Scope.block (sc : Scope) : Scope := { sc with outer := sc.locals.length }

/-- The scope after a nested block: `sc`'s names, with the temporaries
    numbered on and the late reads collected from `sc'`, the scope the block
    left. -/
def Scope.after (sc sc' : Scope) : Scope :=
  { sc with next := sc'.next, temps := sc'.temps, late := sc'.late }

/-- An `if` condition: its calls lifted (Go evaluates it once, before the
    block), and translated. -/
def condParts (tt : TypeTable) (st : SigTable) (sc : Scope) (c : SExpr) :
    Except Refusal (List GoStmt × Scope × GoExpr) := do
  let (pre, sc1, c') ← liftIf tt st sc c
  return (pre, sc1, ← fexpr tt sc1 c')

/-- A condition loop's condition, translated whole: Go evaluates it before
    every iteration, so a condition that would need lifting (a call,
    `new(T)`, a package variable) is refused. -/
def loopCond (tt : TypeTable) (sc : Scope) (c : SExpr) : Except Refusal GoExpr :=
  if needsLift tt sc c then
    refuse "forCond" "a call, new(T) or package variable in a loop condition (Go evaluates it before every iteration)"
  else fexpr tt sc c

/-- A switch's `if` chain from its translated clauses: refused with no case
    clause. -/
def switchOf (tt : TypeTable) (sc : Scope) (tag : SExpr)
    (cs : List (List SExpr × List GoStmt)) (d : Option (List GoStmt)) :
    Except Refusal (List GoStmt) :=
  if cs.isEmpty then refuse "switch" "a switch with no case clause"
  else do return switchChain (d.getD []) (← switchConds tt sc tag cs)

/-- `x := e`, one name and one value. -/
def defineOne (tt : TypeTable) (st : SigTable) (sc : Scope) (x : String) (e : SExpr) :
    Except Refusal (List GoStmt × Scope) := do
  if x == "_" then refuse "define" "the blank identifier as the only name (no new variable)"
  else
    nameOk tt sc "define" x
    match e with
    -- `n := copy(dst, src)`: the count into a fresh temporary, which
    -- `copyTo` declares, then `n` declared from it, so that an `n` of an
    -- enclosing block is shadowed and not written.
    | .call (.ident "copy") [d, s] => do
        let (pre, sc1, d', s') ← copyParts tt st sc d s
        let (tmp, sc2) := sc1.fresh (.basic "int")
        return (pre ++ [.copyTo (some (.var tmp)) d' s', .define x (.var tmp)],
          sc2.declare x (some (.basic "int")))
    -- `x := append(…)`: the result into a fresh temporary, then `x`
    -- declared from it, so that an `x` of an enclosing block is shadowed and
    -- not written (see "`append`, n-way assignment, …").
    | .call (.ident "append") args => defineAppend x (← appendParts tt st sc "define" false args none)
    | .callSpread (.ident "append") args =>
        defineAppend x (← appendParts tt st sc "define" true args none)
    -- `x := T{}` for a struct type `T`: `var x T`, the zero value, so
    -- that `x` is a declared local the heap can take (`promoteLocals`).
    | .composite (some t) [] => do
        match ← resolve tt t with
        | .strct (f :: fs) =>
            if zeroable (.strct (f :: fs)) then
              return ([.varDecl x (.strct (f :: fs))], sc.declare x (some t))
            else refuse "define" "T{} for a struct with a pointer or a slice in it (its zero value is nil)"
        | _ => do
          let (pre, sc1, v, ty) ← rhs tt st sc "define" e
          let v ← defaultLit "define" v
          return (pre ++ [.define x v], sc1.declare x ty)
    | _ => do
      -- A bare constant gets Go's default type for an integer constant.
      let (pre, sc1, v, ty) ← rhs tt st sc "define" e
      let v ← defaultLit "define" v
      return (pre ++ [.define x v], sc1.declare x ty)
where
  /-- `x := append(…)` from `appendParts`' result. -/
  defineAppend (x : String) :
      List GoStmt × Scope × (GoPlace → GoStmt) × Option GoType →
        Except Refusal (List GoStmt × Scope)
    | (pre, sc1, mk, et) =>
        let ty := et.map (fun g => SType.slice (stypeOf g))
        let (tmp, sc2) := match ty with
          | some t => sc1.fresh t
          | none => sc1.freshAny
        .ok (pre ++ [mk (.var tmp), .define x (.var tmp)], sc2.declare x ty)

/-- `l = e`, one target and one value. -/
def assignOne (tt : TypeTable) (st : SigTable) (sc : Scope) (l e : SExpr) :
    Except Refusal (List GoStmt × Scope) :=
  match e with
  -- `x = append(…)`: the target's index operands lifted first, as Go
  -- evaluates them before the operands on the right.
  | .call (.ident "append") args => assignAppend false args
  | .callSpread (.ident "append") args => assignAppend true args
  -- `l = copy(dst, src)`, as `sha512.Digest.Write` sets `d.nx`: the count
  -- written to the place `l`, whose type must be known to be `int`;
  -- `copyTo` writes it through `writeResult`, as `n := copy(…)` writes its
  -- temporary.
  | .call (.ident "copy") [d, s] => do
      if sc.has "copy" then refuse "assign" "a call of a local named copy"
      else do
        let (p0, sc0, l) ← liftTarget tt st sc l
        let (p, t) ← target tt sc0 l
        match t with
        | some .int => do
            let (pre, sc1, d', s') ← copyParts tt st sc0 d s
            return (p0 ++ pre ++ [.copyTo (some p) d' s'], sc1)
        | some _ => refuse "assign" "copy's count assigned to a target that is not an int"
        | none => refuse "assign" "copy's count assigned to a target whose type lowering does not know"
  | _ => do
      -- `a[f(…)] = v`: the index's calls lifted first (`liftIndexCall`).
      let (p0, sc0, l) := liftIndexCall tt st sc l
      let (pre, sc1, v, _) ← rhs tt st sc0 "assign" e
      let pre := p0 ++ pre
      match l with
      -- `_ = e` in a program: `e` evaluated into a fresh temporary, so that
      -- a fault it makes (`_ = b[7]`, a bounds check) still stops it.
      | .ident "_" =>
          if sc1.prog then do
            let (tmp, sc2) := sc1.freshAny
            return (pre ++ [.define tmp (← defaultLit "assign" v)], sc2)
          else refuse "assign" "assignment to the blank identifier (the evaluated tree has no discard)"
      | .index (.ident x) i =>
          match nameType tt sc1 x with
          | some (.slice t) =>
              -- In a program a slice element is a heap-slice place; under
              -- `lowerFn` it is the store slice's `assignIdx`.
              errOk tt sc1 "assign" t v
              if sc1.prog then do
                let v' ← typedLit "assign" t v
                return (pre ++ [.store (.sliceIdx (.var x) (← fexpr tt sc1 i)) v'], sc1)
              else
                return (pre ++ [.assignIdx (.var x) (← fexpr tt sc1 i) (← typedLit "assign" t v)], sc1)
          | _ => do
              let (p, t) ← target tt sc1 l
              let v' ← typedLitOpt "assign" t v
              sliceOk tt sc1 "assign" t v'
              valuePtrOk tt sc1 "assign" t v'
              errOkOpt tt sc1 "assign" t v'
              return (pre ++ [.store p v'], sc1)
      | _ => do
          let (p, t) ← target tt sc1 l
          let v' ← typedLitOpt "assign" t v
          sliceOk tt sc1 "assign" t v'
          valuePtrOk tt sc1 "assign" t v'
          errOkOpt tt sc1 "assign" t v'
          match p with
          | .var x => return (pre ++ [.assign x v'], sc1)
          | p => return (pre ++ [.store p v'], sc1)
where
  /-- `l = append(…)`. -/
  assignAppend (spread : Bool) (args : List SExpr) : Except Refusal (List GoStmt × Scope) := do
    let (p0, sc0, l') ← liftTarget tt st sc l
    let (p, t) ← target tt sc0 l'
    let (pre, sc1, mk, _) ← appendParts tt st sc0 "assign" spread args t
    return (p0 ++ pre ++ [mk p], sc1)

/-- `x1, …, xn := e1, …, em` other than one name and one value (`fstmt`
    takes those, and the empty `define` of `rejectStmt`, first). -/
def defineRest (tt : TypeTable) (st : SigTable) (sc : Scope) :
    List String → List SExpr → Except Refusal (List GoStmt × Scope)
  -- `a, b := bits.F(…)`: the new names declared as `uint64`, then the tuple.
  | [x1, x2], [.call (.sel (.ident "bits") F) args] => do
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
  | xs, [e] => do
      match ← topCall tt st sc "define" e with
      | some (pre, sc1, k, gs) => do
          let ts ← resultsOf sc1 "define" k xs.length
          let (tmp, sc2) := sc1.fresh (.strct (resFields 0 ts))
          let (gs2, sc3) ← unpackDefine tt tmp sc2 xs ts 0
          return (pre ++ GoStmt.callTo (some (.var tmp)) (sc.pkg.qual k) gs :: gs2, sc3)
      | none => refuse "define" "one name and one value"
  -- `a, b := e1, e2`: every value computed (calls lifted, left to right),
  -- then the names bound in order, which is binding them together because
  -- no value reads one of them (refused otherwise).
  | xs, es => do
      if xs.length != es.length then refuse "define" "one name and one value"
      else do
        let (pre, sc1, vs) ← rhsList tt st "define" sc es
        if vs.any (fun (v, _) => xs.any (fun x => x != "_" && v.vars.contains x)) then
          refuse "define" "a value that reads a name the same `:=` declares or assigns"
        else do
          let (gs, sc2) ← defineMany tt sc1 xs vs
          return (pre ++ gs, sc2)

/-- `l1, …, ln = e1, …, em` other than one target and one value (`fstmt`
    takes those first). -/
def assignRest (tt : TypeTable) (st : SigTable) (sc : Scope) :
    List SExpr → List SExpr → Except Refusal (List GoStmt × Scope)
  -- No local is named `bits` (`nameOk`), so `bits` is the package.
  | [l1, l2], [.call (.sel (.ident "bits") F) args] => do
      match builtin? F with
        | some (b, n) =>
            if args.length != n then
              refuse "assign" s!"bits.{F} with {args.length} arguments (want {n})"
            else return ([.tuple [← tupleTarget tt sc l1, ← tupleTarget tt sc l2] b
              (← fexprs tt sc args)], sc)
        | none => refuse "assign" s!"bits.{F} (want Mul64, Add64 or Sub64)"
  -- `a, b = f(…)` with several results.
  | ls, [e] => do
      match ← topCall tt st sc "assign" e with
      | some (pre, sc1, k, gs) => do
          let ts ← resultsOf sc1 "assign" k ls.length
          let (tmp, sc2) := sc1.fresh (.strct (resFields 0 ts))
          let gs2 ← unpackAssign tt sc2 tmp ls 0
          return (pre ++ GoStmt.callTo (some (.var tmp)) (sc.pkg.qual k) gs :: gs2, sc2)
      | none =>
          refuse "assign" "one target and one value, or two targets and bits.Mul64, Add64 or Sub64"
  -- `l1, l2 = e1, e2`: Go's two phases. The calls in the targets' index
  -- operands and in the values are lifted in Go's order (`l1`, `l2`, `e1`,
  -- `e2`), and `store2` resolves both targets and evaluates both values
  -- before it writes either.
  | [l1, l2], [e1, e2] => do
      let (p0, sc0, l1) ← liftTarget tt st sc l1
      let (p1, sc1, l2) ← liftTarget tt st sc0 l2
      let (p2, sc2, e1) ← liftIf tt st sc1 e1
      let (p3, sc3, e2) ← liftIf tt st sc2 e2
      let (q1, t1) ← target tt sc3 l1
      let (q2, t2) ← target tt sc3 l2
      let v1 ← typedLitOpt "assign" t1 (← fvalue tt sc3 "assign" e1)
      let v2 ← typedLitOpt "assign" t2 (← fvalue tt sc3 "assign" e2)
      sliceOk tt sc3 "assign" t1 v1
      sliceOk tt sc3 "assign" t2 v2
      errOkOpt tt sc3 "assign" t1 v1
      errOkOpt tt sc3 "assign" t2 v2
      return (p0 ++ p1 ++ p2 ++ p3 ++ [.store2 q1 q2 v1 v2], sc3)
  -- `l1, …, ln = e1, …, en` with three or more targets: `storeN`, its calls
  -- lifted in Go's order (the targets' index operands, then the values).
  -- Any other count is refused.
  | ls, es =>
      if ls.length != es.length || ls.length < 3 then
        refuse "assign" "one target and one value, or two targets and bits.Mul64, Add64 or Sub64"
      else do
        let (p0, sc0, ls) ← liftTargets tt st sc ls
        let (p1, sc1, es) ← liftIfList tt st sc0 es
        let (qs, vs) ← storeParts tt sc1 ls es
        return (p0 ++ p1 ++ [.storeN qs vs], sc1)

/-- `x op= e` for a name `x`: its operator, `x` not a pointer, the value's
    calls lifted first. -/
def compoundVar (tt : TypeTable) (st : SigTable) (sc : Scope) (op x : String) (e : SExpr) :
    Except Refusal (List GoStmt × Scope) :=
  match compoundOp? op with
  | some o => do
      match nameType tt sc x with
      | some (.ptr _) => refuse "compound" s!"compound assignment to the pointer {x}"
      | _ => do
          let _ ← target tt sc (.ident x)
          let (pre, sc1, e') ← liftIf tt st sc e
          return (pre ++ [.compound o x (← fvalue tt sc1 "compound" e')], sc1)
  | none => refuse "compound" s!"operator {op}"

/-! ### The three-clause loop

  `for init; c; post { body }` when it is not the counted loop
  (`SStmt.forThree`), as `expandKeyGeneric` writes `for i = 0; i < nk; i++`,
  `for ; i < c.roundKeysSize(); i++` and `for i := 0; i < n; i += 4`. Go's
  specification: the init runs once; the condition is evaluated before each
  iteration and the loop ends when it is false; the post statement runs
  after each execution of the body. Without `continue`, which the fragment
  refuses, that is exactly

      { init; for c { body; post } }

  a block (so `init`'s names are gone after the loop, while an outer
  variable that `init` assigns keeps its final value) holding a condition
  loop whose body ends in the post statement. The block is
  `ifElse (boolLit true) [init, loop] []`, the one block form the evaluated
  tree has. A `break` in the body leaves the loop before the post
  statement, as in Go. When the condition holds a call (or another operand
  that must be lifted), Go evaluates it before every iteration, so its
  lifted statements go at the top of the loop body instead:

      { init; for true { calls; if c {} else { break }; body; post } }

  Two things would make either form differ from Go, and each is refused:

  * The post statement runs in the body's scope after the body's own
    statements, where Go runs it in the loop's scope: a body that declares
    a name the post statement reads would shadow it. Refused.
  * Since Go 1.22 a variable that `init` declares is a fresh copy in each
    iteration, which a program can observe only through its address. A loop
    whose condition, body or post statement takes the address of (or
    slices) a name `init` declares is refused.

  `i++` and `i--` are `i += 1` and `i -= 1`, as the specification defines
  them, translated as `x op= e` is (`compoundVar`). -/

/-- The post statement of a three-clause loop: `x++`, `x--` or `x += e`
    (`Surface.mkForThree`). -/
def postStmt (tt : TypeTable) (st : SigTable) (sc : Scope) :
    List SStmt → Except Refusal (List GoStmt × Scope)
  | [.incDec (.ident x) true] => compoundVar tt st sc "+=" x (.lit 1)
  | [.incDec (.ident x) false] => compoundVar tt st sc "-=" x (.lit 1)
  | [.compound op (.ident x) e] => compoundVar tt st sc op x e
  | _ => refuse "forThree" "a post statement other than x++, x-- or x += e"

/-- The names `init` declared: the locals of the scope `sc'` it left that
    the scope `sc` before it does not have, temporaries apart. -/
def declaredSince (sc sc' : Scope) : List String :=
  ((sc'.locals.take (sc'.locals.length - sc.locals.length)).map Prod.fst).filter
    (fun x => !sc'.temps.contains x)

/-- The three-clause loop from its translated parts (see the note above):
    `init'` and the scope `scI` it left; `pre` and `g`, the condition's
    lifted statements and value; `body'` and `post'`; `bodyNames`, the names
    the body declared in its block; and `initNames`, the names `init`
    declared. -/
def threeLoop (init' pre : List GoStmt) (g : GoExpr) (body' post' : List GoStmt)
    (bodyNames initNames : List String) : Except Refusal (List GoStmt) :=
  if bodyNames.any (fun x => stmtsMention x post') then
    refuse "forThree" "a loop body that declares a name its post statement reads (Go runs the post statement in the loop's scope)"
  else if initNames.any (fun x => (heapArrays (pre ++ [.forCond g (body' ++ post')])).contains x) then
    refuse "forThree" "a loop that takes the address of a variable its init declares (each iteration has its own copy in Go)"
  else
    let loop := if pre.isEmpty then GoStmt.forCond g (body' ++ post')
      else GoStmt.forCond (.boolLit true) (pre ++ [.ifElse g [] [.brk]] ++ body' ++ post')
    .ok [.ifElse (.boolLit true) (init' ++ [loop]) []]

/-- The scope after a three-clause loop with the reads that its condition's
    and its post statement's lifted calls moved added to `late`, for the
    order check (`lateReads`): the loop is one statement to `fstmts`, which
    sees neither, and each is a statement of its own in Go, evaluated before
    every iteration and after the body. -/
def Scope.lateThree (sc : Scope) (pre : List GoStmt) (g : GoExpr) (post' : List GoStmt) : Scope :=
  { sc with late := sc.late ++ lateGroup (pre ++ [.ifElse g [] [.brk]]) ++ lateGroup post' }

/-- The condition of a three-clause loop, from the scope `scI` its init
    left: its lifted statements (`liftIf`, in the loop body's block, where
    they run before every iteration), the body's scope, and its value. -/
def threeCond (tt : TypeTable) (st : SigTable) (scI : Scope) (c : SExpr) :
    Except Refusal (List GoStmt × Scope × GoExpr) := do
  let (pre, scC, c') ← liftIf tt st { scI.block with loop := true } c
  return (pre, scC, ← fexpr tt scC c')

/-- A three-clause loop from its parts: the scope `sc` before it and `sc0`,
    the block it opens; `init'` and the scope `scI` it left; the condition's
    `pre`, scope `scC` and value `g` (`threeCond`); `body'` and the scope
    `scB` it left; and the surface post statement. The post statement is
    lowered in the loop's scope, the loop assembled (`threeLoop`), and the
    scope after it returned with the order check's reads (`lateThree`). -/
def threeFinish (tt : TypeTable) (st : SigTable) (sc sc0 scI : Scope) (init' pre : List GoStmt)
    (g : GoExpr) (scC : Scope) (body' : List GoStmt) (scB : Scope) (post : List SStmt) :
    Except Refusal (List GoStmt × Scope) := do
  let (post', scP) ← postStmt tt st (scC.after scB) post
  let gs ← threeLoop init' pre g body' post' (declaredSince scC scB) (declaredSince sc0 scI)
  return (gs, (sc.after scP).lateThree pre g post')

/-- `return e`, one result. -/
def retOne (tt : TypeTable) (st : SigTable) (rt : Option GoType) (sc : Scope) (e : SExpr) :
    Except Refusal (List GoStmt × Scope) :=
  match e with
  -- `return append(…)`: the result into a fresh temporary, returned.
  | .call (.ident "append") args => retAppend false args
  | .callSpread (.ident "append") args => retAppend true args
  | _ => do
      -- `return f(…)` of a call with several results, in a function with
      -- several results: the call into a temporary holding the struct of its
      -- results (as `a, b := f(…)` does), which is returned whole; that
      -- struct is the struct of results `packResults` would build from the
      -- values read out of it. The callee's result types must be the
      -- function's own.
      match ← (if sc.prog && sc.resTypes.length ≥ 2 then topCall tt st sc "ret" e
               else .ok none) with
      | some (pre, sc1, k, gs) => do
          let ts ← resultsOf sc1 "ret" k sc.resTypes.length
          if (← resolveAll ts) != sc.resTypes then
            refuse "ret" s!"a returned call of {k}, whose result types are not the function's"
          else
            let (tmp, sc2) := sc1.fresh (.strct (resFields 0 ts))
            return (pre ++ [GoStmt.callTo (some (.var tmp)) (sc.pkg.qual k) gs, .ret (.var tmp)], sc2)
      | none => do
          let (pre, sc1, e') ← liftIf tt st sc e
          let v ← retSlotOpt tt sc1 "ret" rt e' (← retValue tt sc1 e')
          sliceOk tt sc1 "ret" rt v
          valuePtrOk tt sc1 "ret" rt v
          return (pre ++ [.ret v], sc1)
where
  /-- The result types `ts` resolved. -/
  resolveAll : List SType → Except Refusal (List GoType)
    | [] => .ok []
    | t :: ts => return (← resolve tt t) :: (← resolveAll ts)
  /-- `return append(…)`. -/
  retAppend (spread : Bool) (args : List SExpr) : Except Refusal (List GoStmt × Scope) := do
    let (pre, sc1, mk, et) ← appendParts tt st sc "ret" spread args rt
    let (tmp, sc2) := match et with
      | some g => sc1.fresh (.slice (stypeOf g))
      | none => sc1.freshAny
    return (pre ++ [mk (.var tmp), .ret (.var tmp)], sc2)

/-- `if c { return e… }` whose returned values need a lift (a package
    variable, a call): the block `ifElse c (lifts ++ [ret …]) []`, the
    values lifted inside it (`retOne`, `retValues`), so that they are read
    and their calls run only when the guard holds, as in Go. `pre` and `g`
    are the condition's lifted statements and value, `sc1` the scope after
    them, and `rs` the function's result types. The reads the block's own
    statements make after a call join the order check (`lateReads`), as a
    block's do (`Scope.after`). -/
def guardedRet (tt : TypeTable) (st : SigTable) (rt : Option GoType) (rs : List GoType)
    (pre : List GoStmt) (sc1 : Scope) (g : GoExpr) (es : List SExpr) :
    Except Refusal (List GoStmt × Scope) := do
  let (body, scR) ← match es with
    | [e] => retOne tt st rt sc1.block e
    | es => do
        let (p, s, vs) ← retValues tt st sc1.block rs es
        pure (p ++ [GoStmt.ret (packResults vs)], s)
  let sc2 := sc1.after scR
  return (pre ++ [.ifElse g body []], { sc2 with late := sc2.late ++ lateGroup body })

/-- `p op= e` for a location `p`: `p = p op e`, `p` read and written once
    each (its operands are pure reads). A call in the index of `p`, when `p`
    is `a[i]`, is lifted first, before the value's (`liftIndexCall`). -/
def compoundAt (tt : TypeTable) (st : SigTable) (sc : Scope) (op : String) (l e : SExpr) :
    Except Refusal (List GoStmt × Scope) :=
  match compoundOp? op with
  | some o => do
      let (p0, sc0, l) := liftIndexCall tt st sc l
      let (p, _) ← target tt sc0 l
      let (pre, sc1, e') ← liftIf tt st sc0 e
      return (p0 ++ pre ++ [.store p (.bin o (placeValue p) (← fvalue tt sc1 "compound" e'))], sc1)
  | none => refuse "compound" s!"operator {op}"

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
        if zeroable g then return ([.varDecl x g], (sc.declare x (some t)).noteBools g [x])
        else refuse "varDecl" "a type whose zero value is nil (a pointer or a slice)"
  -- `var a, b T`: one `varDecl` each.
  | .varSpec xs t [] => do
      let g ← resolve tt t
      if zeroable g then do
        let (ss, sc') ← varDecls tt t g sc xs
        return (ss, sc'.noteBools g xs)
      else refuse "varSpec" "a type whose zero value is nil (a pointer or a slice)"
  -- `var x T = e`: `x := e`, the value given the type `T`.
  | .varSpec [x] t [e] => do
      if x == "_" then refuse "varSpec" "the blank identifier as a var name"
      else
        nameOk tt sc "varSpec" x
        let g ← resolve tt t
        let (pre, sc1, v, _) ← rhs tt st sc "varSpec" e
        let v ← typedLit "varSpec" g v
        valuePtrOk tt sc1 "varSpec" (some g) v
        errOk tt sc1 "varSpec" g v
        return (pre ++ [.define x v], (sc1.declare x (some t)).noteBools g [x])
  | .varSpec _ _ _ => refuse "varSpec"
      "several names with initial values (want one `var x T = e` for each name)"
  -- `var x = e`: `x := e`.
  | .varInit x e => do
      if x == "_" then refuse "varInit" "the blank identifier as a var name"
      else
        nameOk tt sc "varInit" x
        let (pre, sc1, v, ty) ← rhs tt st sc "varInit" e
        let v ← defaultLit "varInit" v
        return (pre ++ [.define x v], sc1.declare x ty)
  -- A local constant yields no statement, so `fstmts` folds it before a
  -- statement reaches here; see `constStep`.
  | .constDecl _ _ => refuse "constDecl"
      "a local constant outside a statement list (`fstmts` folds one)"
  | .typedConst _ _ _ => refuse "constDecl"
      "a local constant outside a statement list (`fstmts` folds one)"
  | .define [] [] => refuse "rejectStmt"
      "a statement the grammar's builders refused: a `for` header that is not the counted loop, an expression statement that is not a call, a `:=` name that is not an identifier, a `var` type that is not a basic type name, or a `const` that is not `const x = e`"
  | .define [x] [e] => defineOne tt st sc x e
  | .define xs es => defineRest tt st sc xs es
  | .assign [l] [e] => assignOne tt st sc l e
  | .assign ls es => assignRest tt st sc ls es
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
  -- `p op= e` for a location `p` (`compoundAt`).
  | .compound op l e => compoundAt tt st sc op l e
  | .incDec _ _ => refuse "incDec" "increment or decrement statement"
  -- A name in scope never holds a function: `fexpr` refuses a function's
  -- name as a value, and `resolve` has no function types. So a called name
  -- that is not a type or a builtin is a function of the package.
  | .exprStmt (.call (.ident f) args) => do
      if f == "copy" then
        match args with
        | [d, s] => do
            let (pre, sc1, d', s') ← copyParts tt st sc d s
            return (pre ++ [.copyTo none d' s'], sc1)
        | _ => refuse "exprStmt" "copy with other than two arguments"
      else if f == "append" then refuse "exprStmt" "append used as a value (want `x = append(…)`, `x := append(…)` or `return append(…)`)"
      else if isTypeName tt f || f == "len" || f == "min" || f == "new" || f == "cap"
          || f == "make" then
        refuse "exprStmt" s!"{f}(…) as a statement (want a call of a function)"
      else
        let (pre, sc1, as) ← liftArgsIf tt st sc args
        let gs ← callArgsP st sc1 "exprStmt" f (← argExprs tt sc1 as)
        checkArgs tt sc1 st "exprStmt" f gs
        return (pre ++ [callStmt (sc.pkg.qual f) gs], sc1)
  | .exprStmt (.call (.sel (.ident "bits") F) _) =>
      refuse "exprStmt" s!"bits.{F}(…) as a statement (want a function or a method call)"
  | .exprStmt (.call (.sel r m) args) => do
    match ← qualOf sc "exprStmt" r m with
    | some (k, x) => do
      let (pre, sc1, as) ← liftArgsIf tt st sc args
      let gs ← extArgs tt sc1 "exprStmt" k x (← argExprs tt sc1 as)
      return (pre ++ [callStmt k gs], sc1)
    | none => do
      let (pre1, sc1, r') ← if keepWhole sc r then pure ([], sc, r) else liftIf tt st sc r
      let (recv, s) ← recvOf tt sc1 "exprStmt" m r'
      let k := s!"{s}.{m}"
      methodKey st "exprStmt" k
      let (pre2, sc2, as) ← liftArgsIf tt st sc1 args
      let gs ← callArgsP st sc2 "exprStmt" k (recv :: (← argExprs tt sc2 as))
      checkArgs tt sc2 st "exprStmt" k gs
      return (pre1 ++ pre2 ++ [callStmt (sc.pkg.qual k) gs], sc2)
  | .exprStmt _ => refuse "exprStmt" "expression statement (want a call)"
  -- `if c { return e }`: `ifReturn`, or, when the value needs a lift, a
  -- block with the lift inside it (`guardedRet`).
  | .ifReturn c [e] => do
      let (pre, sc1, c') ← liftIf tt st sc c
      let (pre2, _, _) ← liftIf tt st sc1 e
      if !pre2.isEmpty then guardedRet tt st rt sc.resTypes pre sc1 (← fexpr tt sc1 c') [e]
      else
        return (pre ++ [.ifReturn (← fexpr tt sc1 c')
          (← retSlotOpt tt sc1 "ifReturn" rt e (← retValue tt sc1 e))], sc1)
  | .ifReturn c es => do
      if sc.prog && es.length == sc.resTypes.length && es.length ≥ 2 then do
        let (pre, sc1, c') ← liftIf tt st sc c
        let (pre2, _, vs) ← retValues tt st sc1 sc.resTypes es
        if !pre2.isEmpty then guardedRet tt st rt sc.resTypes pre sc1 (← fexpr tt sc1 c') es
        else return (pre ++ [.ifReturn (← fexpr tt sc1 c') (packResults vs)], sc1)
      else refuse "ifReturn" "one result"
  | .ifPanic c msg => do
      let (pre, sc1, c') ← liftIf tt st sc c
      return (pre ++ [.ifPanic (← fexpr tt sc1 c') msg], sc1)
  | .forCount i bound body => do
      if sc.prog && needsLift tt sc bound then do
        -- A bound holding a call (or another operand that must be
        -- lifted): Go evaluates `i < bound` before every iteration, so this
        -- is the three-clause loop `{ i := 0; for true { calls; if i < b {}
        -- else { break }; body; i += 1 } }`, as `forThree` is translated
        -- (see "The three-clause loop"), not `forCount`, which evaluates its
        -- bound once.
        let sc0 := sc.block
        let (init', scI) ← defineOne tt st sc0 i (.lit 0)
        let (pre, scC, g) ← threeCond tt st scI (.binop "<" (.ident i) bound)
        let (body', scB) ← fstmts tt st rt scC body
        threeFinish tt st sc sc0 scI init' pre g scC body' scB [.incDec (.ident i) true]
      else do
        let (sc0, b) ← loopHead tt sc "forCount" i 0 bound
        let (body', scB) ← fstmts tt st rt sc0 body
        let g ← loopStmt "forCount" i b body'
        return ([g], { sc with next := scB.next, temps := scB.temps, late := scB.late })
  | .forFrom i k bound body => do
      let (sc0, b) ← loopHead tt sc "forFrom" i k bound
      let (body', scB) ← fstmts tt st rt sc0 body
      let (g, scB) ← fromLoop i k b body' scB
      return ([g], { sc with next := scB.next, temps := scB.temps, late := scB.late })
  -- A bare `return`: with several named results under `lowerProgFn`, their
  -- values returned together; with one, its value.
  | .ret [] =>
      if sc.prog then
        if !resultsInScope sc then
          refuse "ret" "a bare return where a named result is redeclared (Go refuses it: the result is not in scope)"
        else match sc.resNames with
        | [] => .ok ([.retVoid], sc)
        | [r] => .ok ([.ret (.var r)], sc)
        | rs => .ok ([.ret (packResults (rs.map GoExpr.var))], sc)
      else .ok ([.retVoid], sc)
  | .ret [e] => retOne tt st rt sc e
  | .ret es => do
      if sc.prog && es.length == sc.resTypes.length then do
        let (pre, sc1, vs) ← retValues tt st sc sc.resTypes es
        return (pre ++ [.ret (packResults vs)], sc1)
      else refuse "ret" "at most one result"
  -- `for k, v := range e { body }`: the operand computed once, before the
  -- loop (`rangeOperand`); `k` an `int` and `v` of the element type,
  -- declared afresh in the body's own block. `_` as `v` is no variable, and
  -- `_` as `k` is a fresh temporary, a name Go cannot spell, so the body
  -- cannot read it.
  | .forRange k v e body => do
      if k != "_" then nameOk tt sc "forRange" k
      let v' := match v with
        | some "_" => none
        | v => v
      match v' with
      | some y => nameOk tt sc "forRange" y
      | none => pure ()
      if k != "_" && v' == some k then refuse "forRange" "one name for the range key and value"
      else do
        let (pre, sc1, e', elem) ← rangeOperand tt st sc e
        if v'.isSome && elem.isNone then
          refuse "forRange" "a range operand whose element type is not known (want an array, a slice or an array literal)"
        else do
          let (k', sc0) := if k == "_" then sc1.fresh (.basic "int")
            else (k, sc1.declare k (some (.basic "int")))
          let sc0 := match v', elem with
            | some y, some g => sc0.declare y (some (stypeOf g))
            | _, _ => sc0
          let sc0 := { sc0 with outer := sc0.locals.length, loop := true }
          let (body', scB) ← fstmts tt st rt sc0 body
          return (pre ++ [.forRange k' v' e' body'],
            { sc1 with next := scB.next, temps := scB.temps, late := scB.late })
  -- `break` leaves the innermost loop; outside every loop it is refused, as
  -- Go refuses it ("break is not in a loop"). No label is translated.
  | .brk none => if sc.loop then .ok ([.brk], sc) else refuse "brk" "break outside a loop"
  | .brk (some l) => refuse "brk" s!"the labelled break {l}"
  | .cont _ => refuse "cont" "continue (only break leaves a loop early)"
  -- `if c { break }` is `brkIf c`, as before the general `if`; a labelled
  -- break is refused; every other `if` block is `ifElse` (below).
  | .ifThen c [.brk none] => do
      if !sc.loop then refuse "ifThen" "`if c { break }` outside a loop"
      else do
        let (pre, sc1, c') ← liftIf tt st sc c
        return (pre ++ [.brkIf (← fexpr tt sc1 c')], sc1)
  | .ifThen _ [.brk (some l)] => refuse "brk" s!"the labelled break {l}"
  -- Any other `if c { body }` is `ifElse c body []`: the condition's calls
  -- lifted first (Go evaluates it once, before the block), the body a block
  -- of its own. A `break` in it leaves the enclosing loop, as in Go (the
  -- evaluator passes the branch's flow through).
  | .ifThen c body => do
      let (pre, sc1, g) ← condParts tt st sc c
      let (t', scT) ← fstmts tt st rt sc1.block body
      return (pre ++ [.ifElse g t' []], sc1.after scT)
  -- `if c { t } else { e }`: `ifElse`, each branch a block of its own, the
  -- temporaries numbered on from the first branch to the second.
  | .ifElse c t e => do
      let (pre, sc1, g) ← condParts tt st sc c
      let (t', scT) ← fstmts tt st rt sc1.block t
      let (e', scE) ← fstmts tt st rt (sc1.block.after scT) e
      return (pre ++ [.ifElse g t' e'], sc1.after scE)
  -- `for c { body }`: `forCond`. Go evaluates the condition before every
  -- iteration, so nothing is lifted out of it (`loopCond`).
  | .forCond c body => do
      let g ← loopCond tt sc c
      let (body', scB) ← fstmts tt st rt { sc.block with loop := true } body
      return ([.forCond g body'], sc.after scB)
  -- `for init; c; post { body }` that is not the counted loop: a block
  -- holding `init` and a condition loop; see "The three-clause loop".
  | .forThree init c post body => do
      let sc0 := sc.block
      let (init', scI) ← fstmts tt st rt sc0 init
      let (pre, scC, g) ← threeCond tt st scI c
      let (body', scB) ← fstmts tt st rt scC body
      threeFinish tt st sc sc0 scI init' pre g scC body' scB post
  -- `switch`: an `if` chain; see "`append`, n-way assignment, `switch` and
  -- a bare `return`".
  | .switch tag clauses => do
      let (pre, sc1, tag') ← liftIf tt st sc tag
      let (cs, d, scC) ← fclauses tt st rt { sc1.block with loop := false } clauses
      return (pre ++ (← switchOf tt sc1 tag' cs d), sc1.after scC)
  | .caseOf _ _ => refuse "caseOf" "a `case` clause outside a `switch`"
  | .dflt _ => refuse "dflt" "a `default` clause outside a `switch`"
  -- `panic("msg")`: the guard `ifPanic` on a condition that holds.
  | .panic m => .ok ([.ifPanic (.boolLit true) m], sc)
termination_by structural s => s

/-- A switch's clauses, each body translated as a block of its own from
    `sc`, the temporaries numbered on from one clause to the next: the case
    clauses' expressions and bodies in order, the default's body if there is
    one (two are refused), and the scope after the last. -/
def fclauses (tt : TypeTable) (st : SigTable) (rt : Option GoType) :
    Scope → List SStmt →
      Except Refusal (List (List SExpr × List GoStmt) × Option (List GoStmt) × Scope)
  | sc, [] => .ok ([], none, sc)
  | sc, .caseOf es body :: cls => do
      let (b, scB) ← fstmts tt st rt sc body
      let (rest, d, sc2) ← fclauses tt st rt (sc.after scB) cls
      return ((es, b) :: rest, d, sc2)
  | sc, .dflt body :: cls => do
      let (b, scB) ← fstmts tt st rt sc body
      let (rest, d, sc2) ← fclauses tt st rt (sc.after scB) cls
      match d with
      | some _ => refuse "switch" "two default clauses"
      | none => return (rest, some b, sc2)
  | _, _ :: _ => refuse "switch" "a statement in a switch that is not a case or default clause"
termination_by structural _ cls => cls

/-- A function body, statement by statement, each in the scope the ones
    before it leave, and the scope after the last. A local constant yields
    no statement: it only extends the scope (`constStep`). The operands read
    after a call in one statement are collected in the scope's `late`
    with the statements they came from (see `Scope`). -/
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
        | l => { sc1 with late := sc1.late ++ [(gs, l)] }
      let (rest, sc2) ← fstmts tt st rt sc1 ss
      return (gs ++ rest, sc2)
termination_by structural _ ss => ss

end

/-! ### Locals on the heap

  A body is lowered with every local in its frame. Then the local arrays
  that must live on the heap (`heapArrays` in Go/Analysis.lean: sliced, or
  with their address passed to a call or stored) are moved there:
  `promoteArrays` declares each with `varDeclHeap`, which binds the name to
  a heap pointer to the array, and reads the place `x` as `*x` everywhere
  else. So `&x` becomes `&*x`, which is the heap pointer itself; `x[i]` the
  element through it; `x[lo:hi]`, written `slice (addr x) lo hi`, a slice of
  the heap cell; and `x` as a value the array loaded from the cell, a copy,
  as Go copies it. The name is declared once (`addrShadowFree`, checked
  before, holds for it: every candidate is the root of an `addr`), so every
  `x` in the body means the promoted array. Only names declared by
  `var x [N]T` are promoted; a body with none skips the walk. In a program,
  a `:=` local of array type of the body's own block that must live on the
  heap is first declared that way, `var x T; x = e` (`splitHeapDefs`).

  In a package that asks for it (`Pkg.heapStructs`), the struct locals
  declared by `var x T` (and `x := T{}`) are moved the same way
  (`promoteLocals`): a method on `*T` called on `x` receives `&*x`, the
  heap pointer, as do the callees `&x` is passed to, and `x`'s value is
  never held behind a frame pointer. There every candidate must be such a
  declared array or struct: a local whose address is taken but which no
  `var` declares (a parameter, a range variable, a `:=` local) is refused
  rather than left in the frame. In other packages the struct locals stay
  in the frame, where a frame pointer to one may still be passed to a
  call, which the evaluator allows (see "Locations" in
  Go/Semantics.lean). -/

mutual

/-- The expression with each promoted name `x` read through its pointer. -/
def promoteE (h : List String) : GoExpr → GoExpr
  | .lit n => .lit n
  | .var x => if h.contains x then .load (.deref (.var x)) else .var x
  | .bnot e => .bnot (promoteE h e)
  | .neg e => .neg (promoteE h e)
  | .conv t e => .conv t (promoteE h e)
  | .bin o l r => .bin o (promoteE h l) (promoteE h r)
  | .index s i => .index (promoteE h s) (promoteE h i)
  | .len e => .len (promoteE h e)
  | .min2 a b => .min2 (promoteE h a) (promoteE h b)
  | .addr p => .addr (promoteP h p)
  | .load p => .load (promoteP h p)
  | .newObj t => .newObj t
  | .global x => .global x
  | .strctLit fs => .strctLit (promoteFields h fs)
  | .slice s lo hi => .slice (promoteE h s) (promoteE h lo) (promoteE h hi)
  | .cap e => .cap (promoteE h e)
  | .makeSlice t k => .makeSlice t k
  | .errNew m => .errNew m
  | .errNil => .errNil
  | .boolLit b => .boolLit b
  | .convPtr t e => .convPtr t (promoteE h e)
  | .sliceLit t es => .sliceLit t (promoteEs h es)
  | .nilPtr => .nilPtr
  | .errOf t e => .errOf t (promoteE h e)

/-- The place with each promoted name `x` as `*x`. -/
def promoteP (h : List String) : GoPlace → GoPlace
  | .var x => if h.contains x then .deref (.var x) else .var x
  | .idx p i => .idx (promoteP h p) (promoteE h i)
  | .fld p f => .fld (promoteP h p) f
  | .deref e => .deref (promoteE h e)
  | .sliceIdx s i => .sliceIdx (promoteE h s) (promoteE h i)

/-- `promoteE` over a struct literal's fields. -/
def promoteFields (h : List String) : List (String × GoExpr) → List (String × GoExpr)
  | [] => []
  | (f, e) :: fs => (f, promoteE h e) :: promoteFields h fs

/-- `promoteE` over a list. -/
def promoteEs (h : List String) : List GoExpr → List GoExpr
  | [] => []
  | e :: es => promoteE h e :: promoteEs h es

end

/-- `promoteP` over assignment targets. -/
def promoteTargets (h : List String) : List (Option GoPlace) → List (Option GoPlace)
  | [] => []
  | t :: ts => t.map (promoteP h) :: promoteTargets h ts

mutual

/-- The statement with the promoted names moved to the heap. -/
def promoteS (h : List String) : GoStmt → GoStmt
  | .varDecl x t => if h.contains x then .varDeclHeap x t else .varDecl x t
  | .define x e => .define x (promoteE h e)
  | .assign x e =>
      if h.contains x then .store (.deref (.var x)) (promoteE h e) else .assign x (promoteE h e)
  | .compound o x e =>
      if h.contains x then .store (.deref (.var x)) (.bin o (.load (.deref (.var x))) (promoteE h e))
      else .compound o x (promoteE h e)
  | .assignIdx s i e => .assignIdx (promoteE h s) (promoteE h i) (promoteE h e)
  | .ifReturn c e => .ifReturn (promoteE h c) (promoteE h e)
  | .ifPanic c m => .ifPanic (promoteE h c) m
  | .forCount i b body => .forCount i (promoteE h b) (promoteL h body)
  | .ret e => .ret (promoteE h e)
  | .retVoid => .retVoid
  | .store p e => .store (promoteP h p) (promoteE h e)
  | .tuple lhs b args => .tuple (promoteTargets h lhs) b (promoteEs h args)
  | .call f args => .call f (promoteEs h args)
  | .callTo lhs f args => .callTo (lhs.map (promoteP h)) f (promoteEs h args)
  | .brk => .brk
  | .brkIf c => .brkIf (promoteE h c)
  | .forRange i x e body => .forRange i x (promoteE h e) (promoteL h body)
  | .store2 p1 p2 e1 e2 => .store2 (promoteP h p1) (promoteP h p2) (promoteE h e1) (promoteE h e2)
  | .copyTo lhs d s => .copyTo (lhs.map (promoteP h)) (promoteE h d) (promoteE h s)
  | .varDeclHeap x t => .varDeclHeap x t
  | .ifElse c t e => .ifElse (promoteE h c) (promoteL h t) (promoteL h e)
  | .forCond c body => .forCond (promoteE h c) (promoteL h body)
  | .appendTo lhs s xs => .appendTo (promoteP h lhs) (promoteE h s) (promoteEs h xs)
  | .appendSpread lhs s src => .appendSpread (promoteP h lhs) (promoteE h s) (promoteE h src)
  | .storeN ps es => .storeN (ps.map (promoteP h)) (promoteEs h es)
  | .defineN xs es => .defineN xs (promoteEs h es)

/-- `promoteS` over a statement list. -/
def promoteL (h : List String) : List GoStmt → List GoStmt
  | [] => []
  | s :: ss => promoteS h s :: promoteL h ss

end

mutual

/-- The names a statement declares as arrays (`var x [N]T`), recursing into
    loop bodies. -/
def arrayDecls : GoStmt → List String
  | .varDecl x (.array _ _) => [x]
  | .forCount _ _ body => arrayDeclsList body
  | .forRange _ _ _ body => arrayDeclsList body
  | .ifElse _ t e => arrayDeclsList t ++ arrayDeclsList e
  | .forCond _ body => arrayDeclsList body
  | _ => []

/-- `arrayDecls` over a statement list. -/
def arrayDeclsList : List GoStmt → List String
  | [] => []
  | s :: ss => arrayDecls s ++ arrayDeclsList ss

end

mutual

/-- The names a statement declares as structs (`var x T` for a struct type
    `T`, which `x := T{}` is too), recursing into loop bodies. -/
def structDecls : GoStmt → List String
  | .varDecl x (.strct _) => [x]
  | .forCount _ _ body => structDeclsList body
  | .forRange _ _ _ body => structDeclsList body
  | .ifElse _ t e => structDeclsList t ++ structDeclsList e
  | .forCond _ body => structDeclsList body
  | _ => []

/-- `structDecls` over a statement list. -/
def structDeclsList : List GoStmt → List String
  | [] => []
  | s :: ss => structDecls s ++ structDeclsList ss

end

mutual

/-- The statement with each `x := e` whose name `ds` gives an array type
    written `var x T; x = e`, the same variable with the same value in Go,
    so that `promoteLocals` can move it to the heap as it moves a `var`
    array (`hash := d0.checkSum()` sliced as `hash[:d.size]`). Recurses into
    the blocks of `if` and of loops.

    The rewrite is right only because `e` cannot read an outer `x`: every
    name `ds` gives is an address root of the body, and `addrShadowFree`
    (checked before this runs) refuses a body that declares such a name
    more than once, so the one `x := e` is the only `x` in scope. Relaxing
    `addrShadowFree` would make this rewrite read the zero array where Go
    reads an outer `x`. -/
def splitDef (ds : List (String × GoType)) : GoStmt → List GoStmt
  | .define x e =>
      match ds.lookup x with
      | some t => [.varDecl x t, .assign x e]
      | none => [.define x e]
  | .ifElse c t e => [.ifElse c (splitDefs ds t) (splitDefs ds e)]
  | .forCount i b body => [.forCount i b (splitDefs ds body)]
  | .forRange i x e body => [.forRange i x e (splitDefs ds body)]
  | .forCond c body => [.forCond c (splitDefs ds body)]
  | s => [s]

/-- `splitDef` over a statement list. -/
def splitDefs (ds : List (String × GoType)) : List GoStmt → List GoStmt
  | [] => []
  | s :: ss => splitDef ds s ++ splitDefs ds ss

end

/-- The locals of array type among `ls` (a scope's `locals`), with their
    types resolved. -/
def arrLocals (tt : TypeTable) : List (String × Option SType) → List (String × GoType)
  | [] => []
  | (x, some t) :: ls =>
      match resolve tt t with
      | .ok (.array n g) => (x, .array n g) :: arrLocals tt ls
      | _ => arrLocals tt ls
  | (_, none) :: ls => arrLocals tt ls

/-- The body with those of the `:=` arrays `ds` (`arrLocals`) that must
    live on the heap (`heapArrays`: sliced, or with their address passed or
    stored) declared by `var` first (`splitDefs`), so that `promoteLocals`
    moves them there. Unchanged when there is none. -/
def splitHeapDefs (ds : List (String × GoType)) (b : List GoStmt) : List GoStmt :=
  match ds.filter (fun d => (heapArrays b).contains d.1) with
  | [] => b
  | ds' => splitDefs ds' b

/-- The names `promoteLocals` may move to the heap: the arrays declared by
    `var`, and with `structs` the structs too. -/
def heapDecls (structs : Bool) (b : List GoStmt) : List String :=
  if structs then arrayDeclsList b ++ structDeclsList b else arrayDeclsList b

/-- The body with its locals that must live on the heap moved there (see
    the section header): the arrays among the candidates, and with
    `structs` the structs. Unchanged when it declares none of them, or none
    is a candidate. -/
def promoteLocals (structs : Bool) (b : List GoStmt) : List GoStmt :=
  match heapDecls structs b with
  | [] => b
  | ds =>
      match (heapArrays b).filter ds.contains with
      | [] => b
      | h => promoteL h b

/-- The body with its local arrays that must live on the heap moved there:
    `promoteLocals` without the structs. -/
def promoteArrays (b : List GoStmt) : List GoStmt :=
  match arrayDeclsList b with
  | [] => b
  | ds =>
      match (heapArrays b).filter ds.contains with
      | [] => b
      | h => promoteL h b

/-- The function with parameters `ps` and body `b`, its locals that must
    live on the heap moved there: in a package that asks for it
    (`Pkg.heapStructs`) the arrays and structs, a local whose address is
    taken and which cannot be moved being refused; otherwise the arrays.
    The end of `lowerFnCore`, written once more for a body whose `:=`
    arrays were declared by `var` first (`splitHeapDefs`). -/
def heapBody (pk : Pkg) (ps : List (String × GoType)) (b : List GoStmt) :
    Except Refusal GoFunc :=
  if pk.heapStructs then
    let ds := heapDecls true b
    if (heapArrays b).all ds.contains then
      return { params := ps, body := promoteLocals true b }
    else
      refuse "func" ("a local whose address is taken that no `var` declares as an " ++
        "array or a struct, so it cannot be moved to the heap")
  else
    return { params := ps, body := promoteArrays b }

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
    or `S`. A plain function named like a predeclared identifier is refused
    (`declNameOk`): Go lets `func min(…)` shadow the builtin throughout the
    package, and lowering would still read a call of it as the builtin. A
    method may carry such a name (it shadows nothing; `s.len()` is never
    read as the builtin). Every table of a package's functions (`sigTableOf`,
    `resultTableOf`, `variadicOf`, `extTableOf`) goes through this key. -/
def sigKey (sig : SSig) : Except Refusal String :=
  match sig.recv with
  | none => do declNameOk "func" "func" sig.name; pure sig.name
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

/-- Surface types, each resolved. -/
def resolveAll (tt : TypeTable) : List SType → Except Refusal (List GoType)
  | [] => .ok []
  | t :: ts => return (← resolve tt t) :: (← resolveAll tt ts)

/-- The functions of a list of signatures as another package's caller sees
    them (`ExtFn`): each plain function by its name, with its parameter and
    result types. A method is not called across packages and has no entry. -/
def extTableOf (tt : TypeTable) : List SSig → Except Refusal (List (String × ExtFn))
  | [] => .ok []
  | sig :: sigs => do
      let rest ← extTableOf tt sigs
      match sig.recv with
      | some _ => return rest
      | none => do
          -- A variadic function has no entry either: `ExtFn` does not mark
          -- it, and a caller in another package would bind its arguments
          -- to the slice parameter without packing them.
          if sig.variadic then return rest
          else do
            let k ← sigKey sig
            let (ps, _) ← params tt sig.params
            return (k, (ps.map Prod.snd, ← resolveAll tt (sigResults sig))) :: rest

/-- The result table of a list of signatures, keyed as `Program` keys them. -/
def resultTableOf : List SSig → Except Refusal (List (String × List SType))
  | [] => .ok []
  | sig :: sigs => return (← sigKey sig, sigResults sig) :: (← resultTableOf sigs)

/-- The variadic functions of a list of signatures, keyed as `Program` keys
    them (`Pkg.variadic`). -/
def variadicOf : List SSig → Except Refusal (List String)
  | [] => .ok []
  | sig :: sigs => do
      let rest ← variadicOf sigs
      if sig.variadic then return (← sigKey sig) :: rest else return rest

/-- The declarations named results start as: `var r T` for each name, in
    order, `T` its group's type. Go's named results are locals initialised to
    their zero values, which is what `var r T` declares. -/
def resultDecls : List SParam → List SStmt
  | [] => []
  | p :: ps => p.names.map (fun r => SStmt.varDecl r p.ty) ++ resultDecls ps

/-- The named results declared at the start of the body: all of them,
    except, in a function of a program (`prog`), those of pointer or slice
    type, whose zero value `nil` the evaluator has no value for (`varDecl`
    refuses such a type). Such a result is then no local of the body, and
    `lowerFnCore` refuses a body that names it anywhere, a bare `return`
    (which returns it) included; like every named result its name is checked
    by `nameOk`, so it cannot shadow a package constant or variable either.
    So a function the translation accepts never reads such a result, and
    when it returns, it returns Go's values, as `SqrtRatio` does with its
    explicit `return r, …`. -/
def declaredResults (prog : Bool) (nrs : List SParam) : List SParam :=
  if prog then nrs.filter (fun p => match p.ty with
    | .ptr _ | .slice _ => false
    | _ => true)
  else nrs

/-- The names of a list of named-result groups, in order. -/
def resultNamesOf : List SParam → List String
  | [] => []
  | p :: ps => p.names ++ resultNamesOf ps

/-- `nameOk` for each of a list of names. -/
def namesOk (tt : TypeTable) (sc : Scope) (construct : String) : List String → Except Refusal Unit
  | [] => .ok ()
  | x :: xs => do
      nameOk tt sc construct x
      namesOk tt sc construct xs

/-- Does the statement return a value (`return e…` or `if c { return e… }`)?
    With named results only a bare `return` is lowered by `lowerFn`. -/
def returnsValue : SStmt → Bool
  | .ret (_ :: _) | .ifReturn _ (_ :: _) => true
  | _ => false

/-! ### Package declarations

  A package's constants and variables: `const x = e`, `const x T = e`
  (each folded as a local constant is), `var x = &T{…}` (a package
  variable of type `*T`, whose cell starts as the struct literal `T{…}`,
  every field a constant), `var x = [N]T{…}` and `var x = []T{…}` (a
  package table, `Pkg.tables`, `pkgTable`: constants of an integer type
  `T`, or of `uint16` for the slice form) and `var x = errors.New("…")` (a
  package variable of type `error`, whose cell holds the error). The
  grammar parses the constants; it has no rule for `var x = e`, so a
  variable is given as `SStmt.varInit` or as the statement `x := e`, which
  the grammar parses. Any other declaration is refused. A constant may use
  the constants declared before it. -/

/-- `pk` with the package table `var x = [N]T{e1, …, eN}` added
    (`Pkg.tables`): `T` an integer type, `N` not 0, exactly `N` elements,
    none keyed, each a constant that fits `T`. Its initialiser is the slice
    literal of the elements, which `allocGlobals` stores as the array. -/
def pkgTable (tt : TypeTable) (sc : Scope) (pk : Pkg) (x : String) (t : SType)
    (elems : List (Option SExpr × SExpr)) : Except Refusal Pkg := do
  match ← resolve tt t with
  | .array n g =>
      if !isIntType g then
        refuse "varInit" s!"the package array {x} of an element type that is not an integer type"
      -- An empty table has no element to read, and `allocGlobals` refuses
      -- an empty slice literal (`initVal`), so it is refused here, by name.
      else if n == 0 then
        refuse "varInit" s!"the package array {x} of length 0"
      else if elems.any (fun e => e.1.isSome) || elems.length != n then
        refuse "varInit" s!"the package array {x} (want exactly {n} elements, none keyed)"
      else do
        let es ← fexprs tt sc (elems.map (·.2))
        if es.all isLit then do
          let vs ← typedLits "varInit" g es
          return { pk with tables := (x, n, g) :: pk.tables,
                           inits := pk.inits ++ [(x, .sliceLit g vs)] }
        else refuse "varInit" s!"the package array {x} with an element that is not a constant"
  -- `var x = []T{e1, …, en}`: the package table of length `n`, as
  -- `[n]T{e1, …, en}` would be. Its cell holds the array; only `x[i]` is
  -- lowered, so the slice is never re-sliced, assigned, passed or written,
  -- and the array behind it is all a program can see. `T` may also be
  -- `uint16` (AES-GCM's ghashReductionTable), each element then a constant
  -- below 2^16 typed as the evaluator types one (`coerceLitToType`).
  | .slice g =>
      if !(isIntType g || g == .uint16) then
        refuse "varInit" s!"the package slice {x} of an element type that is not an integer type"
      else if elems.isEmpty then
        refuse "varInit" s!"the package slice {x} of length 0"
      else if elems.any (fun e => e.1.isSome) then
        refuse "varInit" s!"the package slice {x} (want its elements, none keyed)"
      else do
        let es ← fexprs tt sc (elems.map (·.2))
        if es.all isLit then do
          let vs ← if g == .uint16 then u16Lits es else typedLits "varInit" g es
          return { pk with tables := (x, es.length, g) :: pk.tables,
                           inits := pk.inits ++ [(x, .sliceLit g vs)] }
        else refuse "varInit" s!"the package slice {x} with an element that is not a constant"
  | _ => refuse "varInit" s!"the package array {x} of a type that is not an array"
where
  /-- Constants typed `uint16`: each below 2^16, as Go requires at compile
      time. (`typedLit` types the eight integer types only.) -/
  u16Lits : List GoExpr → Except Refusal (List GoExpr)
    | [] => .ok []
    | .lit k :: es =>
        if k < 2 ^ 16 then return .conv .uint16 (.lit k) :: (← u16Lits es)
        else refuse "varInit" s!"the constant {k} is out of range for its type"
    | _ :: _ => refuse "varInit" s!"the package slice {x} with an element that is not a constant"

/-- `pk` with the package variable `var x = e` added: `e` must be `&T{…}`
    for a struct type `T`, every field a constant, an array or slice
    literal of constants (`pkgTable`), or `errors.New("…")` of a constant
    string, a variable of type `error` whose cell holds that error
    (`errNew`; read through its cell, `Scope.isErrVar`). -/
def pkgVar (tt : TypeTable) (sc : Scope) (pk : Pkg) (x : String) (e : SExpr) :
    Except Refusal Pkg := do
  nameOk tt sc "varInit" x
  match e with
  | .call (.sel (.ident "errors") "New") [.str m] =>
      return { pk with globals := (x, .named none "error") :: pk.globals,
                       inits := pk.inits ++ [(x, .errNew m)] }
  | .call (.sel (.ident "errors") "New") _ =>
      refuse "varInit" s!"the package variable {x}: errors.New with an argument that is not a constant string"
  | .composite (some (.slice t)) elems => pkgTable tt sc pk x (.slice t) elems
  | .addrOf (.composite (some t) elems) => do
      match ← fexpr tt sc (.composite (some t) elems) with
      | .strctLit fs =>
          return { pk with globals := (x, .ptr t) :: pk.globals,
                           inits := pk.inits ++ [(x, .strctLit fs)] }
      | _ => refuse "varInit" s!"the package variable {x} (want `var {x} = &T\{…}` for a struct type T)"
  | .composite (some (.array n t)) elems => pkgTable tt sc pk x (.array n t) elems
  | _ => refuse "varInit" s!"the package variable {x} (want `var {x} = &T\{…}` for a struct type T)"

/-- `pk` with the package declarations `ds` added, in order. A constant or
    variable named like a predeclared identifier is refused first
    (`declNameOk`), as a function or type so named is. -/
def pkgDeclsFrom (tt : TypeTable) : Pkg → List SStmt → Except Refusal Pkg
  | pk, [] => .ok pk
  | pk, d :: ds => do
      let sc : Scope := { params := [], locals := [], pkg := pk }
      let pk' ← match d with
        | .constDecl x e => do
            declNameOk "constDecl" "const" x
            nameOk tt sc "constDecl" x
            match ← foldConst x sc.constVals e with
            | .ofNat k => pure { pk with consts := (x, k, none) :: pk.consts }
            | k => refuse "constDecl" s!"the constant {x} is negative ({k})"
        | .typedConst x t e => do
            declNameOk "constDecl" "const" x
            let sc' ← typedConstStep tt sc x t e
            pure sc'.pkg
        | .varInit x e => do declNameOk "varInit" "var" x; pkgVar tt sc pk x e
        | .define [x] [e] => do declNameOk "varInit" "var" x; pkgVar tt sc pk x e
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

/-- A signature's key (`Lower.sigKey`) as its two parts: the name, and the
    receiver's type name for a method. Two signatures have one key exactly
    when they have one pair, since a Go name holds no `.`: a plain
    function's key never equals a method's, and two methods' keys are equal
    exactly when their type names and their names are. The parts are
    compared rather than the key, which `sigKey` builds by appending
    strings, so that `decide` compares the names as written. -/
def Lower.keyParts (sig : Surface.SSig) : String × Option String :=
  match sig.recv with
  | some (_, .ptr (.named none s)) | some (_, .named none s) => (sig.name, some s)
  | _ => (sig.name, none)

/-- The first signature of `sigs` whose key (`Lower.keyParts`) another
    later in the list shares, as that key, if any. -/
def Lower.firstDup : List Surface.SSig → Option String
  | [] => none
  | s :: ss =>
      if (ss.map Lower.keyParts).contains (Lower.keyParts s) then
        some (match Lower.keyParts s with
          | (n, some r) => r ++ "." ++ n
          | (n, none) => n)
      else firstDup ss

/-- The signature table of a package's functions, from their signatures,
    or a refusal for a type outside the type table, or for two functions
    with one key (`Lower.sigKey`): a program keyed so would look each up as
    whichever comes first (`Program`), so a linked set whose names meet,
    such as two packages' functions linked under their unqualified names,
    is refused when it is built. -/
def sigTable (tt : TypeTable) (sigs : List Surface.SSig) : Except Refusal SigTable := do
  let t ← Lower.sigTableOf tt sigs
  match Lower.firstDup sigs with
  | some k => Lower.refuse "sigTable" s!"two functions with the key {k} (a linked program's keys must be distinct)"
  | none => .ok t

/-- The value of `sigTable tt sigs` when it succeeds; the proof is `by decide`. -/
def sigTabled (tt : TypeTable) (sigs : List Surface.SSig) (h : (sigTable tt sigs).isOk = true) :
    SigTable :=
  match hl : sigTable tt sigs with
  | .ok v => v
  | .error _ => absurd h (by rw [hl]; simp [Except.isOk, Except.toBool])

/-- A package's functions as a caller in another package sees them, for a
    `PkgTable` entry: each plain function's parameter and result types,
    resolved against the package's own type table `tt`. -/
def extTable (tt : TypeTable) (sigs : List Surface.SSig) : Except Refusal (List (String × ExtFn)) :=
  Lower.extTableOf tt sigs

/-- The value of `extTable tt sigs` when it succeeds; the proof is `by decide`. -/
def extTabled (tt : TypeTable) (sigs : List Surface.SSig) (h : (extTable tt sigs).isOk = true) :
    List (String × ExtFn) :=
  match hl : extTable tt sigs with
  | .ok v => v
  | .error _ => absurd h (by rw [hl]; simp [Except.isOk, Except.toBool])

/-- A package's `Pkg`: the result types of its functions and which of them
    are variadic, from their signatures, and its constants and variables,
    from its declarations (`Lower.pkgDeclsFrom`). A program's `Pkg` and its
    `SigTable` come from one list of signatures, and `sigTable` refuses two
    functions with one key, so the check is not made twice. -/
def pkgOf (tt : TypeTable) (sigs : List Surface.SSig) (ds : List Surface.SStmt) :
    Except Refusal Pkg := do
  Lower.pkgDeclsFrom tt
    { results := ← Lower.resultTableOf sigs, variadic := ← Lower.variadicOf sigs } ds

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
    order (`Lower.resultDecls`), so it holds its zero value until assigned;
    with `prog`, one of pointer or slice type is not declared
    (`Lower.declaredResults`). Without `prog`, a bare `return` is `retVoid` and the results are read
    from those locals (`resultNames`); a `return e` in such a function, and
    several unnamed results, are refused. With `prog`, the function is for a
    `Program`, whose callers need its results: a bare `return` returns the
    named results, and several results are returned together as a struct
    with fields `%r0`, `%r1`, … (`Lower.resField`), which a caller's
    `a, b := f(…)` reads back by position.

    First, every function the package lists as read-only (`Pkg.readOnly`)
    must have a read-only lowered body (`Analysis.readOnly`), or the
    function is refused, the callee named (construct `readOnly`).

    Last, every operand read next to a lifted call in the same statement
    (`Lower.lateReads`) must be one no call can change (`Lower.stable`), given the locals whose
    address the body takes; see "Lifting", where an element read of a
    package table is let through too (`Lower.tabElemOk`), and where the
    reads next to calls only of read-only functions pass
    (`Lower.readOnlyCalls`). The local arrays
    that must live on the heap are then moved there (`Lower.promoteArrays`;
    in a program the `:=` ones of the body's own block first declared by
    `var`, `Lower.splitHeapDefs`), and in a
    package that asks for it the struct locals too, a local whose address
    is taken and which cannot be moved being refused
    (`Lower.promoteLocals`). -/
def lowerFnCore (pk : Pkg) (prog : Bool) (tt : TypeTable) (st : SigTable) (sig : Surface.SSig)
    (body : List Surface.SStmt) : Except Refusal GoFunc := do
  let (ps, pts) ← Lower.params tt (Lower.sigParams sig)
  let nrs := sig.namedResults
  if !pk.readOnly.all (fun (_, f) => Analysis.readOnly f) then
    Lower.refuse "readOnly" (s!"{Lower.notReadOnly pk}, listed as read-only, whose lowered " ++
      "body writes through a pointer, a slice element or a heap place, copies, appends, calls, " ++
      "or declares a heap local")
  else if !prog && sig.results.length > 1 then Lower.refuse "results" "at most one result"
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
        resNames := resultNames sig,
        bools := if prog then ps.filterMap (fun (x, g) => match g with
            | .bool => some x
            | _ => none) else [] }
    -- Every named result, declared or not, is checked as a local's name is,
    -- so none can mean a package constant or variable, a type or a package.
    Lower.namesOk tt sc "results" (resultNames sig)
    let (b, sc') ← Lower.fstmts tt st rt sc
      (Lower.resultDecls (Lower.declaredResults prog nrs) ++ body)
    let names := ps.map Prod.fst
    let undeclared := (resultNames sig).filter fun r =>
      !(Lower.resultNamesOf (Lower.declaredResults prog nrs)).contains r
    if undeclared.any (fun r => Lower.stmtsMention r b) then
      Lower.refuse "results" ("a named result of pointer or slice type that the body names, " ++
        "or that a bare return returns (its zero value nil is not modelled)")
    else if Lower.distinct names && addrShadowFree names b then
      if Lower.lateOk pk (GoStmt.addrRootsList b)
          (Lower.tabPtrsList (pk.tables.map fun t => pk.qual t.1) b) sc'.late then
        -- In a program, the `:=` locals of array type of the body's own
        -- block that must live on the heap are declared by `var` first
        -- (`splitHeapDefs`), and the body is then finished as below
        -- (`Lower.heapBody`).
        if prog then
          Lower.heapBody pk ps (Lower.splitHeapDefs (Lower.arrLocals tt sc'.locals) b)
        else if pk.heapStructs then
          let ds := Lower.heapDecls true b
          if (heapArrays b).all ds.contains then
            return { params := ps, body := Lower.promoteLocals true b }
          else
            Lower.refuse "func" ("a local whose address is taken that no `var` declares as an " ++
              "array or a struct, so it cannot be moved to the heap")
        else
          return { params := ps, body := Lower.promoteArrays b }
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
