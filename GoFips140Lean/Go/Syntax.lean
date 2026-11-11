/-
  Go/Syntax.lean — the abstract syntax of the Go fragment this development
  embeds.

  Only type definitions live here. The meaning of these trees is given later,
  by the typechecker and evaluator; nothing in this file assigns semantics.
  Constructor names are relied on by those later files, so they are not to be
  renamed without updating them.
-/

namespace Go

/-- Go types in the fragment. `byte` and `uint8` are kept distinct in syntax,
    as they are in source text, even though they denote the same type.

    `array n t` is `[n]t`, `strct fs` a struct with fields `fs` in declaration
    order, and `ptr t` is `*t`. `GoType` is a nested inductive (`strct` holds
    a `List (String × GoType)`), so `DecidableEq` is written by hand below.

    `error` is Go's predeclared `error` interface, the only interface in the
    fragment. `bool` is Go's predeclared boolean type; its values are the
    comparisons' results and the constants `true` and `false`
    (`GoExpr.boolLit`). It follows the others, so every earlier constructor
    keeps its index.

    `uint16` is Go's `uint16`. Its values are read (from a package table)
    and widened to `uint64`, and nothing else: no operator takes one and the
    only conversion from it is `uint64(x)` (Go/Semantics.lean). It is last,
    after `bool`, so every earlier constructor keeps its index. -/
inductive GoType where
  | byte
  | uint8
  | uint32
  | uint64
  | int8
  | int32
  | int64
  | int
  | slice (t : GoType)
  | array (n : Nat) (t : GoType)
  | strct (fs : List (String × GoType))
  | ptr (t : GoType)
  | error
  | bool
  | uint16
  deriving Repr

/-! ### `DecidableEq GoType`

  Hand-written because of the nested field list, in the style of
  `GoStmt.eqDec` below: one function for types and one for field lists, both
  structurally recursive. -/

mutual

def GoType.eqDec : (a b : GoType) → Decidable (a = b)
  | .byte, b => by
      cases b
      case byte => exact isTrue rfl
      all_goals exact isFalse nofun
  | .uint8, b => by
      cases b
      case uint8 => exact isTrue rfl
      all_goals exact isFalse nofun
  | .uint32, b => by
      cases b
      case uint32 => exact isTrue rfl
      all_goals exact isFalse nofun
  | .uint64, b => by
      cases b
      case uint64 => exact isTrue rfl
      all_goals exact isFalse nofun
  | .int8, b => by
      cases b
      case int8 => exact isTrue rfl
      all_goals exact isFalse nofun
  | .int32, b => by
      cases b
      case int32 => exact isTrue rfl
      all_goals exact isFalse nofun
  | .int64, b => by
      cases b
      case int64 => exact isTrue rfl
      all_goals exact isFalse nofun
  | .int, b => by
      cases b
      case int => exact isTrue rfl
      all_goals exact isFalse nofun
  | .slice t, b => by
      cases b
      case slice t' =>
        exact match GoType.eqDec t t' with
          | isTrue h => isTrue (by subst h; rfl)
          | isFalse h => isFalse (by intro e; injection e with e1; exact h e1)
      all_goals exact isFalse nofun
  | .array n t, b => by
      cases b
      case array n' t' =>
        exact match decEq n n', GoType.eqDec t t' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro e; injection e with e1 e2; exact h e1)
          | _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)
      all_goals exact isFalse nofun
  | .strct fs, b => by
      cases b
      case strct fs' =>
        exact match GoType.eqDecFields fs fs' with
          | isTrue h => isTrue (by subst h; rfl)
          | isFalse h => isFalse (by intro e; injection e with e1; exact h e1)
      all_goals exact isFalse nofun
  | .ptr t, b => by
      cases b
      case ptr t' =>
        exact match GoType.eqDec t t' with
          | isTrue h => isTrue (by subst h; rfl)
          | isFalse h => isFalse (by intro e; injection e with e1; exact h e1)
      all_goals exact isFalse nofun
  | .error, b => by
      cases b
      case error => exact isTrue rfl
      all_goals exact isFalse nofun
  | .bool, b => by
      cases b
      case bool => exact isTrue rfl
      all_goals exact isFalse nofun
  | .uint16, b => by
      cases b
      case uint16 => exact isTrue rfl
      all_goals exact isFalse nofun

def GoType.eqDecFields : (as bs : List (String × GoType)) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun
  | (x, a) :: as, (y, b) :: bs =>
      match decEq x y, GoType.eqDec a b, GoType.eqDecFields as bs with
      | isTrue h1, isTrue h2, isTrue h3 => isTrue (by subst h1 h2 h3; rfl)
      | isFalse h, _, _ =>
          isFalse (by intro e; injection e with e1 e2; injection e1 with e3; exact h e3)
      | _, isFalse h, _ =>
          isFalse (by intro e; injection e with e1 e2; injection e1 with e3 e4; exact h e4)
      | _, _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)

end

instance : DecidableEq GoType := GoType.eqDec

/-- Go binary operators, including comparisons. `div` and `mod` are `/` and
    `%`. On two bools `and` is `&&` and `or` is `||` (Go has no `&` or `|`
    on bools), both operands evaluated (Go/Semantics.lean, `binVal`). -/
inductive GoBinOp where
  | xor | and | or | andNot
  | add | sub | mul | div | mod
  | shl | shr
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

/-- The `math/bits` functions the fragment calls, each returning two
    `uint64` results: `Mul64` gives `(hi, lo)`, `Add64` `(sum, carryOut)`,
    `Sub64` `(diff, borrowOut)`. -/
inductive Builtin where
  | mul64 | add64 | sub64
  deriving DecidableEq, Repr

mutual

/-- Go expressions.

    `addr p` is `&p` and `load p` reads the location `p` names. A plain local
    is still read with `var x`; `load` is for locations reached through an
    index, a field or a pointer.

    `newObj t` is `new(t)`, which allocates a heap cell, and `global x` is
    the pointer to package variable `x`'s heap cell. Both are allowed only
    as the whole right-hand side of `define`, `assign` or `store`, or as an
    argument of `callTo`; `strctLit fs` is a struct literal with its fields
    in declaration order.

    Slices of heap arrays: `slice s lo hi` is `s[lo:hi]` with both bounds
    written out (`s[lo:]` is `s[lo:len(s)]`, and `p[:]` for `p : *[N]T` is
    `p[0:N]`), and `cap s` is `cap(s)`. `makeSlice t k` is `make([]t, k)`
    for a constant `k`; it allocates, so like `newObj` it is allowed only
    as a whole right-hand side.

    Errors: `errNew msg` is `errors.New(msg)` for a constant string, and
    `errNil` is `nil` where an `error` is expected. `convPtr t e` is the
    pointer conversion `t(e)`, with `t` a pointer type.

    `sliceLit t es` is a slice of a fresh array of element type `t` holding
    the values of `es`, in order: what Go builds for the trailing arguments
    of a call of a variadic function. It allocates, so like `makeSlice` it
    is allowed only as a whole right-hand side.

    `boolLit b` is Go's predeclared constant `true` or `false`, a value of
    type `bool`.

    `nilPtr` is `nil` where a returned result of pointer type is wanted: a
    pointer to nothing, which may be returned and compared and stops the
    run when dereferenced. `errOf t e` is the conversion `t(e)` to a
    declared type `t` whose underlying type is an integer, where an `error`
    is wanted (a returned result of type `error`): the error whose dynamic
    type is `t` and whose value is `e`'s, which lowering writes as
    `conv u e`, `u` the underlying type. Both come after `boolLit`, so
    every earlier constructor keeps its index.

    The nested field list of `strctLit` makes `GoExpr` a nested inductive,
    which Lean's `deriving DecidableEq` does not support, so `DecidableEq` is
    written by hand below. -/
inductive GoExpr where
  | lit (n : Nat)
  | var (x : String)
  | bnot (e : GoExpr)
  | neg (e : GoExpr)
  | bin (op : GoBinOp) (l r : GoExpr)
  | conv (t : GoType) (e : GoExpr)
  | index (s i : GoExpr)
  | len (s : GoExpr)
  | min2 (a b : GoExpr)
  | addr (p : GoPlace)
  | load (p : GoPlace)
  | newObj (t : GoType)
  | strctLit (fs : List (String × GoExpr))
  | global (x : String)
  | slice (s lo hi : GoExpr)
  | cap (s : GoExpr)
  | makeSlice (t : GoType) (k : Nat)
  | errNew (msg : String)
  | errNil
  | convPtr (t : GoType) (e : GoExpr)
  | sliceLit (t : GoType) (es : List GoExpr)
  | boolLit (b : Bool)
  | nilPtr
  | errOf (t : String) (e : GoExpr)
  deriving Repr

/-- Addressable locations: a local, an array element, a struct field, or the
    target of a pointer. Go writes `arg1[1]` for an element of the array
    `arg1` points to; that is `idx (deref (var "arg1")) (lit 1)` here, with the
    implicit dereference made explicit. `sliceIdx s i` is element `i` of the
    heap slice `s`, `s[i]`. -/
inductive GoPlace where
  | var (x : String)
  | idx (p : GoPlace) (i : GoExpr)
  | fld (p : GoPlace) (f : String)
  | deref (e : GoExpr)
  | sliceIdx (s i : GoExpr)
  deriving Repr

end

/-! ### `DecidableEq GoExpr` and `DecidableEq GoPlace`

  Hand-written because `strctLit`'s field list makes the pair a nested
  mutual inductive, which Lean's `deriving DecidableEq` handler does not
  support. Four mutually recursive functions, for expressions, places,
  field lists and expression lists, each structurally recursive. The
  recursion is stated (`termination_by structural`): left to Lean, it is
  compiled as well-founded recursion, which `decide` cannot unfold.
  Off-diagonal constructor pairs are closed by `nofun`. -/

mutual

def GoExpr.eqDec : (a b : GoExpr) → Decidable (a = b)
  | .lit n, b => by
      cases b
      case lit n' =>
        exact decidable_of_iff (n = n')
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .var x, b => by
      cases b
      case var x' =>
        exact decidable_of_iff (x = x')
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .bnot e, b => by
      cases b
      case bnot e' =>
        exact match GoExpr.eqDec e e' with
          | isTrue h => isTrue (by subst h; rfl)
          | isFalse h => isFalse (by intro q; injection q with q1; exact h q1)
      all_goals exact isFalse nofun
  | .neg e, b => by
      cases b
      case neg e' =>
        exact match GoExpr.eqDec e e' with
          | isTrue h => isTrue (by subst h; rfl)
          | isFalse h => isFalse (by intro q; injection q with q1; exact h q1)
      all_goals exact isFalse nofun
  | .bin op l r, b => by
      cases b
      case bin op' l' r' =>
        exact match decEq op op', GoExpr.eqDec l l', GoExpr.eqDec r r' with
          | isTrue h1, isTrue h2, isTrue h3 => isTrue (by subst h1 h2 h3; rfl)
          | isFalse h, _, _ => isFalse (by intro q; injection q with q1 q2 q3; exact h q1)
          | _, isFalse h, _ => isFalse (by intro q; injection q with q1 q2 q3; exact h q2)
          | _, _, isFalse h => isFalse (by intro q; injection q with q1 q2 q3; exact h q3)
      all_goals exact isFalse nofun
  | .conv t e, b => by
      cases b
      case conv t' e' =>
        exact match decEq t t', GoExpr.eqDec e e' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro q; injection q with q1 q2; exact h q1)
          | _, isFalse h => isFalse (by intro q; injection q with q1 q2; exact h q2)
      all_goals exact isFalse nofun
  | .index s i, b => by
      cases b
      case index s' i' =>
        exact match GoExpr.eqDec s s', GoExpr.eqDec i i' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro q; injection q with q1 q2; exact h q1)
          | _, isFalse h => isFalse (by intro q; injection q with q1 q2; exact h q2)
      all_goals exact isFalse nofun
  | .len s, b => by
      cases b
      case len s' =>
        exact match GoExpr.eqDec s s' with
          | isTrue h => isTrue (by subst h; rfl)
          | isFalse h => isFalse (by intro q; injection q with q1; exact h q1)
      all_goals exact isFalse nofun
  | .min2 x y, b => by
      cases b
      case min2 x' y' =>
        exact match GoExpr.eqDec x x', GoExpr.eqDec y y' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro q; injection q with q1 q2; exact h q1)
          | _, isFalse h => isFalse (by intro q; injection q with q1 q2; exact h q2)
      all_goals exact isFalse nofun
  | .addr p, b => by
      cases b
      case addr p' =>
        exact match GoPlace.eqDec p p' with
          | isTrue h => isTrue (by subst h; rfl)
          | isFalse h => isFalse (by intro q; injection q with q1; exact h q1)
      all_goals exact isFalse nofun
  | .load p, b => by
      cases b
      case load p' =>
        exact match GoPlace.eqDec p p' with
          | isTrue h => isTrue (by subst h; rfl)
          | isFalse h => isFalse (by intro q; injection q with q1; exact h q1)
      all_goals exact isFalse nofun
  | .newObj t, b => by
      cases b
      case newObj t' =>
        exact decidable_of_iff (t = t')
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .strctLit fs, b => by
      cases b
      case strctLit fs' =>
        exact match GoExpr.eqDecFields fs fs' with
          | isTrue h => isTrue (by subst h; rfl)
          | isFalse h => isFalse (by intro q; injection q with q1; exact h q1)
      all_goals exact isFalse nofun
  | .global x, b => by
      cases b
      case global x' =>
        exact decidable_of_iff (x = x')
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .slice s lo hi, b => by
      cases b
      case slice s' lo' hi' =>
        exact match GoExpr.eqDec s s', GoExpr.eqDec lo lo', GoExpr.eqDec hi hi' with
          | isTrue h1, isTrue h2, isTrue h3 => isTrue (by subst h1 h2 h3; rfl)
          | isFalse h, _, _ => isFalse (by intro q; injection q with q1 q2 q3; exact h q1)
          | _, isFalse h, _ => isFalse (by intro q; injection q with q1 q2 q3; exact h q2)
          | _, _, isFalse h => isFalse (by intro q; injection q with q1 q2 q3; exact h q3)
      all_goals exact isFalse nofun
  | .cap s, b => by
      cases b
      case cap s' =>
        exact match GoExpr.eqDec s s' with
          | isTrue h => isTrue (by subst h; rfl)
          | isFalse h => isFalse (by intro q; injection q with q1; exact h q1)
      all_goals exact isFalse nofun
  | .makeSlice t k, b => by
      cases b
      case makeSlice t' k' =>
        exact decidable_of_iff (t = t' ∧ k = k')
          ⟨fun ⟨h1, h2⟩ => by subst h1 h2; rfl,
           fun h => by injection h with h1 h2; exact ⟨h1, h2⟩⟩
      all_goals exact isFalse nofun
  | .errNew m, b => by
      cases b
      case errNew m' =>
        exact decidable_of_iff (m = m')
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .errNil, b => by
      cases b
      case errNil => exact isTrue rfl
      all_goals exact isFalse nofun
  | .convPtr t e, b => by
      cases b
      case convPtr t' e' =>
        exact match decEq t t', GoExpr.eqDec e e' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro q; injection q with q1 q2; exact h q1)
          | _, isFalse h => isFalse (by intro q; injection q with q1 q2; exact h q2)
      all_goals exact isFalse nofun
  | .sliceLit t es, b => by
      cases b
      case sliceLit t' es' =>
        exact match decEq t t', GoExpr.eqDecList es es' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro q; injection q with q1 q2; exact h q1)
          | _, isFalse h => isFalse (by intro q; injection q with q1 q2; exact h q2)
      all_goals exact isFalse nofun
  | .boolLit x, b => by
      cases b
      case boolLit x' =>
        exact decidable_of_iff (x = x')
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .nilPtr, b => by
      cases b
      case nilPtr => exact isTrue rfl
      all_goals exact isFalse nofun
  | .errOf t e, b => by
      cases b
      case errOf t' e' =>
        exact match decEq t t', GoExpr.eqDec e e' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro q; injection q with q1 q2; exact h q1)
          | _, isFalse h => isFalse (by intro q; injection q with q1 q2; exact h q2)
      all_goals exact isFalse nofun
termination_by structural a => a

def GoPlace.eqDec : (a b : GoPlace) → Decidable (a = b)
  | .var x, b => by
      cases b
      case var x' =>
        exact decidable_of_iff (x = x')
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .idx p i, b => by
      cases b
      case idx p' i' =>
        exact match GoPlace.eqDec p p', GoExpr.eqDec i i' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro q; injection q with q1 q2; exact h q1)
          | _, isFalse h => isFalse (by intro q; injection q with q1 q2; exact h q2)
      all_goals exact isFalse nofun
  | .fld p f, b => by
      cases b
      case fld p' f' =>
        exact match GoPlace.eqDec p p', decEq f f' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro q; injection q with q1 q2; exact h q1)
          | _, isFalse h => isFalse (by intro q; injection q with q1 q2; exact h q2)
      all_goals exact isFalse nofun
  | .deref e, b => by
      cases b
      case deref e' =>
        exact match GoExpr.eqDec e e' with
          | isTrue h => isTrue (by subst h; rfl)
          | isFalse h => isFalse (by intro q; injection q with q1; exact h q1)
      all_goals exact isFalse nofun
  | .sliceIdx s i, b => by
      cases b
      case sliceIdx s' i' =>
        exact match GoExpr.eqDec s s', GoExpr.eqDec i i' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro q; injection q with q1 q2; exact h q1)
          | _, isFalse h => isFalse (by intro q; injection q with q1 q2; exact h q2)
      all_goals exact isFalse nofun
termination_by structural a => a

def GoExpr.eqDecFields : (as bs : List (String × GoExpr)) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun
  | (x, a) :: as, (y, b) :: bs =>
      match decEq x y, GoExpr.eqDec a b, GoExpr.eqDecFields as bs with
      | isTrue h1, isTrue h2, isTrue h3 => isTrue (by subst h1 h2 h3; rfl)
      | isFalse h, _, _ =>
          isFalse (by intro e; injection e with e1 e2; injection e1 with e3; exact h e3)
      | _, isFalse h, _ =>
          isFalse (by intro e; injection e with e1 e2; injection e1 with e3 e4; exact h e4)
      | _, _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)
termination_by structural as => as

def GoExpr.eqDecList : (as bs : List GoExpr) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun
  | a :: as, b :: bs =>
      match GoExpr.eqDec a b, GoExpr.eqDecList as bs with
      | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
      | isFalse h, _ => isFalse (by intro e; injection e with e1 e2; exact h e1)
      | _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)
termination_by structural as => as

end

instance : DecidableEq GoExpr := GoExpr.eqDec
instance : DecidableEq GoPlace := GoPlace.eqDec

/-- Go statements. `forCount` is `for i := 0; i < bound; i++ { body }`.

    `GoStmt` is a nested inductive (`forCount` holds a `List GoStmt`), and
    Lean's `deriving DecidableEq` handler does not support nested inductives,
    so `DecidableEq` is written by hand below. `Repr` derives fine. -/
inductive GoStmt where
  | varDecl (x : String) (t : GoType)
  | define (x : String) (e : GoExpr)
  | assign (x : String) (e : GoExpr)
  | assignIdx (s i e : GoExpr)
  | compound (op : GoBinOp) (x : String) (e : GoExpr)
  | ifReturn (c e : GoExpr)
  | ifPanic (c : GoExpr) (msg : String)
  | forCount (i : String) (bound : GoExpr) (body : List GoStmt)
  | ret (e : GoExpr)
  | retVoid
  /-- `p = e`, a write to the location `p` names. -/
  | store (p : GoPlace) (e : GoExpr)
  /-- `l1, l2 = bits.F(args)`. `none` on the left is `_`. -/
  | tuple (lhs : List (Option GoPlace)) (b : Builtin) (args : List GoExpr)
  /-- `f(args)` as a statement, for a function with no results. -/
  | call (f : String) (args : List GoExpr)
  /-- `lhs = f(args)`: the value `f` returns is written to `lhs`, and `none`
      discards it. An argument may be `newObj` or `global`. -/
  | callTo (lhs : Option GoPlace) (f : String) (args : List GoExpr)
  /-- `break`: leave the innermost enclosing `for` or `range` loop. -/
  | brk
  /-- `if c { break }`. -/
  | brkIf (c : GoExpr)
  /-- `for i, x := range e { body }`, or `for i := range e { body }` when
      `x` is `none`, over an array or a heap slice. -/
  | forRange (i : String) (x : Option String) (e : GoExpr) (body : List GoStmt)
  /-- `p1, p2 = e1, e2`. Both places are resolved and both values evaluated
      before either write. -/
  | store2 (p1 p2 : GoPlace) (e1 e2 : GoExpr)
  /-- `lhs = copy(dst, src)` on heap slices; `none` discards the count. -/
  | copyTo (lhs : Option GoPlace) (dst src : GoExpr)
  /-- `var x T` for a local whose address reaches a slice: its value lives in
      a fresh heap cell, and `x` is bound to a pointer to that cell. -/
  | varDeclHeap (x : String) (t : GoType)
  /-- `if c { t } else { e }`, with any statements in either branch; an `if`
      with no `else` has `e = []`. Each branch is a block: what it declares
      is gone after it. -/
  | ifElse (c : GoExpr) (t e : List GoStmt)
  /-- `for c { body }`: a condition loop, `c` tested before each iteration.
      It runs under loop fuel; see Go/Semantics.lean. -/
  | forCond (c : GoExpr) (body : List GoStmt)
  /-- `lhs = append(s, x1, …, xn)` on a heap slice `s`, the elements listed;
      `appendTo lhs s []` is `lhs = append(s)`. See Go/Semantics.lean. -/
  | appendTo (lhs : GoPlace) (s : GoExpr) (xs : List GoExpr)
  /-- `lhs = append(s, src...)`: the elements of the heap slice `src`. -/
  | appendSpread (lhs : GoPlace) (s : GoExpr) (src : GoExpr)
  /-- `p1, …, pn = e1, …, en`. Every place is resolved and every value
      evaluated before any write; `store2` is the two-target case. -/
  | storeN (ps : List GoPlace) (es : List GoExpr)
  /-- `x1, …, xn := e1, …, en`, every value evaluated before any name is
      bound. -/
  | defineN (xs : List String) (es : List GoExpr)
  deriving Repr

/-! ### `DecidableEq GoStmt`

  Hand-written because of the nested `List GoStmt`. Two mutually recursive
  functions, one for statements and one for statement lists, recurse
  structurally. Off-diagonal constructor pairs are closed by `nofun`
  (constructor disjointness). -/

mutual

def GoStmt.eqDec : (a b : GoStmt) → Decidable (a = b)
  | .varDecl x t, b => by
      cases b
      case varDecl x' t' =>
        exact decidable_of_iff (x = x' ∧ t = t')
          ⟨fun ⟨h1, h2⟩ => by subst h1 h2; rfl,
           fun h => by injection h with h1 h2; exact ⟨h1, h2⟩⟩
      all_goals exact isFalse nofun
  | .define x e, b => by
      cases b
      case define x' e' =>
        exact decidable_of_iff (x = x' ∧ e = e')
          ⟨fun ⟨h1, h2⟩ => by subst h1 h2; rfl,
           fun h => by injection h with h1 h2; exact ⟨h1, h2⟩⟩
      all_goals exact isFalse nofun
  | .assign x e, b => by
      cases b
      case assign x' e' =>
        exact decidable_of_iff (x = x' ∧ e = e')
          ⟨fun ⟨h1, h2⟩ => by subst h1 h2; rfl,
           fun h => by injection h with h1 h2; exact ⟨h1, h2⟩⟩
      all_goals exact isFalse nofun
  | .assignIdx s i e, b => by
      cases b
      case assignIdx s' i' e' =>
        exact decidable_of_iff (s = s' ∧ i = i' ∧ e = e')
          ⟨fun ⟨h1, h2, h3⟩ => by subst h1 h2 h3; rfl,
           fun h => by injection h with h1 h2 h3; exact ⟨h1, h2, h3⟩⟩
      all_goals exact isFalse nofun
  | .compound op x e, b => by
      cases b
      case compound op' x' e' =>
        exact decidable_of_iff (op = op' ∧ x = x' ∧ e = e')
          ⟨fun ⟨h1, h2, h3⟩ => by subst h1 h2 h3; rfl,
           fun h => by injection h with h1 h2 h3; exact ⟨h1, h2, h3⟩⟩
      all_goals exact isFalse nofun
  | .ifReturn c e, b => by
      cases b
      case ifReturn c' e' =>
        exact decidable_of_iff (c = c' ∧ e = e')
          ⟨fun ⟨h1, h2⟩ => by subst h1 h2; rfl,
           fun h => by injection h with h1 h2; exact ⟨h1, h2⟩⟩
      all_goals exact isFalse nofun
  | .ifPanic c msg, b => by
      cases b
      case ifPanic c' msg' =>
        exact decidable_of_iff (c = c' ∧ msg = msg')
          ⟨fun ⟨h1, h2⟩ => by subst h1 h2; rfl,
           fun h => by injection h with h1 h2; exact ⟨h1, h2⟩⟩
      all_goals exact isFalse nofun
  | .forCount i bound body, b => by
      cases b
      case forCount i' bound' body' =>
        exact
          match decEq i i', decEq bound bound', GoStmt.eqDecList body body' with
          | isTrue h1, isTrue h2, isTrue h3 =>
              isTrue (by subst h1 h2 h3; rfl)
          | isFalse h, _, _ => isFalse (by intro e; injection e with e1 e2 e3; exact h e1)
          | _, isFalse h, _ => isFalse (by intro e; injection e with e1 e2 e3; exact h e2)
          | _, _, isFalse h => isFalse (by intro e; injection e with e1 e2 e3; exact h e3)
      all_goals exact isFalse nofun
  | .ret e, b => by
      cases b
      case ret e' =>
        exact decidable_of_iff (e = e')
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .retVoid, b => by
      cases b
      case retVoid => exact isTrue rfl
      all_goals exact isFalse nofun
  | .store p e, b => by
      cases b
      case store p' e' =>
        exact decidable_of_iff (p = p' ∧ e = e')
          ⟨fun ⟨h1, h2⟩ => by subst h1 h2; rfl,
           fun h => by injection h with h1 h2; exact ⟨h1, h2⟩⟩
      all_goals exact isFalse nofun
  | .tuple lhs f args, b => by
      cases b
      case tuple lhs' f' args' =>
        exact decidable_of_iff (lhs = lhs' ∧ f = f' ∧ args = args')
          ⟨fun ⟨h1, h2, h3⟩ => by subst h1 h2 h3; rfl,
           fun h => by injection h with h1 h2 h3; exact ⟨h1, h2, h3⟩⟩
      all_goals exact isFalse nofun
  | .call f args, b => by
      cases b
      case call f' args' =>
        exact decidable_of_iff (f = f' ∧ args = args')
          ⟨fun ⟨h1, h2⟩ => by subst h1 h2; rfl,
           fun h => by injection h with h1 h2; exact ⟨h1, h2⟩⟩
      all_goals exact isFalse nofun
  | .callTo lhs f args, b => by
      cases b
      case callTo lhs' f' args' =>
        exact decidable_of_iff (lhs = lhs' ∧ f = f' ∧ args = args')
          ⟨fun ⟨h1, h2, h3⟩ => by subst h1 h2 h3; rfl,
           fun h => by injection h with h1 h2 h3; exact ⟨h1, h2, h3⟩⟩
      all_goals exact isFalse nofun
  | .brk, b => by
      cases b
      case brk => exact isTrue rfl
      all_goals exact isFalse nofun
  | .brkIf c, b => by
      cases b
      case brkIf c' =>
        exact decidable_of_iff (c = c')
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .forRange i x e body, b => by
      cases b
      case forRange i' x' e' body' =>
        exact
          match decEq i i', decEq x x', decEq e e', GoStmt.eqDecList body body' with
          | isTrue h1, isTrue h2, isTrue h3, isTrue h4 =>
              isTrue (by subst h1 h2 h3 h4; rfl)
          | isFalse h, _, _, _ =>
              isFalse (by intro q; injection q with q1 q2 q3 q4; exact h q1)
          | _, isFalse h, _, _ =>
              isFalse (by intro q; injection q with q1 q2 q3 q4; exact h q2)
          | _, _, isFalse h, _ =>
              isFalse (by intro q; injection q with q1 q2 q3 q4; exact h q3)
          | _, _, _, isFalse h =>
              isFalse (by intro q; injection q with q1 q2 q3 q4; exact h q4)
      all_goals exact isFalse nofun
  | .store2 p1 p2 e1 e2, b => by
      cases b
      case store2 p1' p2' e1' e2' =>
        exact decidable_of_iff (p1 = p1' ∧ p2 = p2' ∧ e1 = e1' ∧ e2 = e2')
          ⟨fun ⟨h1, h2, h3, h4⟩ => by subst h1 h2 h3 h4; rfl,
           fun h => by injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩⟩
      all_goals exact isFalse nofun
  | .copyTo lhs d s, b => by
      cases b
      case copyTo lhs' d' s' =>
        exact decidable_of_iff (lhs = lhs' ∧ d = d' ∧ s = s')
          ⟨fun ⟨h1, h2, h3⟩ => by subst h1 h2 h3; rfl,
           fun h => by injection h with h1 h2 h3; exact ⟨h1, h2, h3⟩⟩
      all_goals exact isFalse nofun
  | .varDeclHeap x t, b => by
      cases b
      case varDeclHeap x' t' =>
        exact decidable_of_iff (x = x' ∧ t = t')
          ⟨fun ⟨h1, h2⟩ => by subst h1 h2; rfl,
           fun h => by injection h with h1 h2; exact ⟨h1, h2⟩⟩
      all_goals exact isFalse nofun
  | .ifElse c t e, b => by
      cases b
      case ifElse c' t' e' =>
        exact
          match decEq c c', GoStmt.eqDecList t t', GoStmt.eqDecList e e' with
          | isTrue h1, isTrue h2, isTrue h3 =>
              isTrue (by subst h1 h2 h3; rfl)
          | isFalse h, _, _ => isFalse (by intro q; injection q with q1 q2 q3; exact h q1)
          | _, isFalse h, _ => isFalse (by intro q; injection q with q1 q2 q3; exact h q2)
          | _, _, isFalse h => isFalse (by intro q; injection q with q1 q2 q3; exact h q3)
      all_goals exact isFalse nofun
  | .forCond c body, b => by
      cases b
      case forCond c' body' =>
        exact
          match decEq c c', GoStmt.eqDecList body body' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro q; injection q with q1 q2; exact h q1)
          | _, isFalse h => isFalse (by intro q; injection q with q1 q2; exact h q2)
      all_goals exact isFalse nofun
  | .appendTo lhs s xs, b => by
      cases b
      case appendTo lhs' s' xs' =>
        exact decidable_of_iff (lhs = lhs' ∧ s = s' ∧ xs = xs')
          ⟨fun ⟨h1, h2, h3⟩ => by subst h1 h2 h3; rfl,
           fun h => by injection h with h1 h2 h3; exact ⟨h1, h2, h3⟩⟩
      all_goals exact isFalse nofun
  | .appendSpread lhs s src, b => by
      cases b
      case appendSpread lhs' s' src' =>
        exact decidable_of_iff (lhs = lhs' ∧ s = s' ∧ src = src')
          ⟨fun ⟨h1, h2, h3⟩ => by subst h1 h2 h3; rfl,
           fun h => by injection h with h1 h2 h3; exact ⟨h1, h2, h3⟩⟩
      all_goals exact isFalse nofun
  | .storeN ps es, b => by
      cases b
      case storeN ps' es' =>
        exact decidable_of_iff (ps = ps' ∧ es = es')
          ⟨fun ⟨h1, h2⟩ => by subst h1 h2; rfl,
           fun h => by injection h with h1 h2; exact ⟨h1, h2⟩⟩
      all_goals exact isFalse nofun
  | .defineN xs es, b => by
      cases b
      case defineN xs' es' =>
        exact decidable_of_iff (xs = xs' ∧ es = es')
          ⟨fun ⟨h1, h2⟩ => by subst h1 h2; rfl,
           fun h => by injection h with h1 h2; exact ⟨h1, h2⟩⟩
      all_goals exact isFalse nofun

def GoStmt.eqDecList : (as bs : List GoStmt) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun
  | a :: as, b :: bs =>
      match GoStmt.eqDec a b, GoStmt.eqDecList as bs with
      | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
      | isFalse h, _ => isFalse (by intro e; injection e with e1 e2; exact h e1)
      | _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)

end

instance : DecidableEq GoStmt := GoStmt.eqDec

end Go
