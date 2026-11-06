/-
  Go/Surface.lean — the Go-shaped surface tree the grammar parses into.

  `Go/Grammar.lean` maps Go text onto these types, and `Go/Lower.lean`
  translates them onto the evaluated forms of `Go/Syntax.lean`. The surface
  tree follows go/parser's reading of the source rather than the evaluator's
  needs: a conversion `uint32(x)` is a call of the identifier `uint32`, as
  go/parser reads it, and `len(x)` and `min(a, b)` are calls too. The
  translation `Go.lower` is what recognises them.

  Operators are carried as Go's own spellings (`"^"`, `"&^"`, `"<<"`, and for
  compound assignment `"|="`, `"&^="`, ...), so this tree, its printer in
  `Go/Sexp.lean` and `tools/go-oracle asts` share one vocabulary.

  Calls of any callee, `sel`, `addrOf` and the
  operators `!`, `/`, `%`, `&&` and `||` have rules since Phase 1;
  `incDec`, `exprStmt` (for a call), the multi-name forms of `define`,
  `assign`, `ret` and `ifReturn`, and `_` as a target since Phase 1;
  `composite` since Phase 1; `deref`, `varSpec`, `SType.generic` and
  `typeExpr` (a parenthesized pointer-to-array type) since Phase 1. `lower`
  refuses each form the evaluated tree cannot express, by name, so a rule
  that produces one cannot be silently evaluated.

  The declaration grammar (`go_sig`, `go_typedecl`, `go_package`) parses into
  `SSig`, `STypeDecl` and `SType.strct`, at the end of this file.

  Only type definitions and their decidable equality live here; nothing in
  this file assigns meaning.
-/

namespace Go.Surface

/-- A Go type as written. `basic` is a predeclared type name (`byte`,
    `uint32`, ...); `named` is a defined type, qualified by its package when
    the source qualifies it. -/
inductive SType where
  | basic (n : String)
  | named (pkg : Option String) (n : String)
  | array (len : Nat) (t : SType)
  | ptr (t : SType)
  | slice (t : SType)
  /-- A generic type instantiated with one type argument, `T[A]`, as
      go/parser reads `Curve[*nistec.P224Point]` (Phase 1). -/
  | generic (t arg : SType)
  /-- A struct type, its fields in declaration order, as in
      `type P256Element struct { x p256MontgomeryDomainFieldElement }`. Only
      the type-declaration grammar (`go_typedecl`) produces it. -/
  | strct (fields : List (String × SType))
  deriving Repr

/-! ### `DecidableEq SType`

  Hand-written because `strct` makes `SType` nested (it holds a
  `List (String × SType)`), which the `deriving` handler does not reach; in
  the style of `GoType.eqDec` in `Go/Syntax.lean`: one function for types and
  one for field lists, both structurally recursive. -/

mutual

def SType.eqDec : (a b : SType) → Decidable (a = b)
  | .basic n, b => by
      cases b
      case basic n' =>
        exact decidable_of_iff (n = n')
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .named p n, b => by
      cases b
      case named p' n' =>
        exact decidable_of_iff (p = p' ∧ n = n')
          ⟨fun ⟨h1, h2⟩ => by subst h1 h2; rfl,
           fun h => by injection h with h1 h2; exact ⟨h1, h2⟩⟩
      all_goals exact isFalse nofun
  | .array len t, b => by
      cases b
      case array len' t' =>
        exact match decEq len len', SType.eqDec t t' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro e; injection e with e1 e2; exact h e1)
          | _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)
      all_goals exact isFalse nofun
  | .ptr t, b => by
      cases b
      case ptr t' =>
        exact match SType.eqDec t t' with
          | isTrue h => isTrue (by subst h; rfl)
          | isFalse h => isFalse (by intro e; injection e with e1; exact h e1)
      all_goals exact isFalse nofun
  | .slice t, b => by
      cases b
      case slice t' =>
        exact match SType.eqDec t t' with
          | isTrue h => isTrue (by subst h; rfl)
          | isFalse h => isFalse (by intro e; injection e with e1; exact h e1)
      all_goals exact isFalse nofun
  | .generic t a, b => by
      cases b
      case generic t' a' =>
        exact match SType.eqDec t t', SType.eqDec a a' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro e; injection e with e1 e2; exact h e1)
          | _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)
      all_goals exact isFalse nofun
  | .strct fs, b => by
      cases b
      case strct fs' =>
        exact match SType.eqDecFields fs fs' with
          | isTrue h => isTrue (by subst h; rfl)
          | isFalse h => isFalse (by intro e; injection e with e1; exact h e1)
      all_goals exact isFalse nofun
termination_by structural a => a

def SType.eqDecFields : (as bs : List (String × SType)) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun
  | (x, a) :: as, (y, b) :: bs =>
      match decEq x y, SType.eqDec a b, SType.eqDecFields as bs with
      | isTrue h1, isTrue h2, isTrue h3 => isTrue (by subst h1 h2 h3; rfl)
      | isFalse h, _, _ =>
          isFalse (by intro e; injection e with e1 e2; injection e1 with e3; exact h e3)
      | _, isFalse h, _ =>
          isFalse (by intro e; injection e with e1 e2; injection e1 with e3 e4; exact h e4)
      | _, _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)
termination_by structural as => as

end

instance : DecidableEq SType := SType.eqDec

/-- A Go expression as go/parser reads it. `composite` is `T{k: v, ...}`,
    with the type absent for an elided inner literal and each key optional;
    `typeExpr` is a type in expression position (a `make` or `new`
    argument).

    **The blank identifier `_`** (spec Amendment 15) is representable only as an
    assignment target, as `ident "_"` in `SStmt.assign`'s left-hand side, or
    as a define target, as the name `"_"` in `SStmt.define`; never as an
    expression anywhere else. The grammar cannot produce it as an expression
    (`_` is a token to Lean's scanner, not an identifier, and its rule yields
    `Go.Surface.Blank`, which only a target slot accepts); since Phase 1 it
    produces it as a target. `lower` refuses
    `_` everywhere, each with its reason, because the evaluated tree can
    express none of the uses: as a value it has no meaning; as the target of
    `_ = e` it would need a discard, which `GoStmt` lacks; as the only name
    of `_ := e` it declares nothing; and a `var` name or a loop counter is
    not a target at all. `go-oracle asts` agrees: it prints `_` as an
    assignment or define target and refuses it elsewhere. -/
inductive SExpr where
  | lit (n : Nat)
  | ident (x : String)
  | sel (x : SExpr) (f : String)
  | call (f : SExpr) (args : List SExpr)
  | index (s i : SExpr)
  | unop (op : String) (e : SExpr)
  | binop (op : String) (l r : SExpr)
  | composite (t : Option SType) (elems : List (Option SExpr × SExpr))
  | addrOf (e : SExpr)
  | typeExpr (t : SType)
  /-- A dereference `*e` (Phase 1). go/parser reads `*e` as one
      node whether it is a dereference or a pointer type; in a type position
      the grammar reads it as `SType.ptr` instead (`Go.Surface.star`). -/
  | deref (e : SExpr)
  /-- A slice expression `s[lo:hi]`, either bound absent as written
      (`s[:hi]`, `s[lo:]`, `s[:]`). A three-index slice has no form. -/
  | sliceExpr (s : SExpr) (lo hi : Option SExpr)
  /-- `range e`, which go/parser reads as part of a `for` header and never as
      an expression. The grammar parses it as an operand so that the header
      `k, v := range e` can be read by the `:=` rule; only `mkForRange` takes
      it apart, and `lower` refuses it anywhere else. -/
  | rangeOf (e : SExpr)
  /-- A string constant, as in `errors.New("…")`. The `go` grammar has no rule
      for one (DSLean has no string leaf); it is built directly. -/
  | str (s : String)
  /-- A call whose last argument is spread, `f(a, xs...)`, as go/parser
      reads a `CallExpr` with its `Ellipsis` set. Only `append(s, xs...)`
      is lowered (`Go.lowerProgFn`); every other spread call is refused. -/
  | callSpread (f : SExpr) (args : List SExpr)
  deriving Repr

/-- A Go statement. `forCount` is `for i := 0; i < bound; i++ { body }`;
    `ifReturn` and `ifPanic` are the two guard forms the grammar admits. -/
inductive SStmt where
  | varDecl (x : String) (t : SType)
  /-- Any other `var` declaration (Phase 1): several names, or
      initial values, `var a, b T` and `var x T = e`. `var x T` stays
      `varDecl`. -/
  | varSpec (xs : List String) (t : SType) (vals : List SExpr)
  /-- A local constant declaration with one name, no type and one value,
      `const x = e`, as in `bits.Mul64`'s `const mask32 = 1<<32 - 1`.
      go/parser reads it as a `DeclStmt` holding a `const` `GenDecl`. -/
  | constDecl (x : String) (e : SExpr)
  /-- `var x = e`: one name, no type and one value. Its type is the value's,
      as Go infers it. The grammar has no rule for it (see `Go/Grammar.lean`,
      where the two routes that fail are measured), so it is built directly,
      for a package's variables (`Go.pkgOf`). -/
  | varInit (x : String) (e : SExpr)
  /-- `const x T = e`: a typed constant with one name, as edwards25519's
      `const maskLow51Bits uint64 = (1 << 51) - 1`. -/
  | typedConst (x : String) (t : SType) (e : SExpr)
  | define (lhs : List String) (rhs : List SExpr)
  | assign (lhs rhs : List SExpr)
  | compound (op : String) (lhs rhs : SExpr)
  | incDec (lhs : SExpr) (inc : Bool)
  | exprStmt (e : SExpr)
  | ifReturn (c : SExpr) (es : List SExpr)
  | ifPanic (c : SExpr) (msg : String)
  | forCount (i : String) (bound : SExpr) (body : List SStmt)
  /-- `for i := k; i < bound; i++ { body }` with a constant `k` other than
      0, as `Pow22523` counts from 1. -/
  | forFrom (i : String) (start : Nat) (bound : SExpr) (body : List SStmt)
  | ret (es : List SExpr)
  /-- `for k, v := range e { body }`, or `for k := range e { body }` with
      `v` absent. `_` as `v` is `some "_"`, as written. -/
  | forRange (k : String) (v : Option String) (e : SExpr) (body : List SStmt)
  /-- `break`, or `break L` with a label. -/
  | brk (label : Option String)
  /-- `continue`, or `continue L` with a label. -/
  | cont (label : Option String)
  /-- `if c { body }` with no `else`, for any body that is not a single
      `return` with results (`ifReturn`) or a single `panic("msg")`
      (`ifPanic`). Until the general `if` it was produced only for
      `if c { break }`. -/
  | ifThen (c : SExpr) (body : List SStmt)
  /-- `if c { t } else { e }`. An `else if` is the `else` block holding the
      one inner `if` statement, as go/parser's `IfStmt.Else` holds it. -/
  | ifElse (c : SExpr) (t e : List SStmt)
  /-- `for c { body }`, the condition loop. -/
  | forCond (c : SExpr) (body : List SStmt)
  /-- `for init; c; post { body }` when it is not the counted loop
      (`forCount`, `forFrom`): `init` is empty, one `x := e` or one
      `x = e`; `post` is one `x++`, `x--` or `x += e` (`mkForCount`). -/
  | forThree (init : List SStmt) (c : SExpr) (post : List SStmt) (body : List SStmt)
  /-- `switch tag { clauses }` with no init statement. Each clause is a
      `caseOf` or a `dflt`, in source order, as go/parser's `CaseClause`s.
      `lower` refuses two `dflt`s and any other statement among them. -/
  | switch (tag : SExpr) (clauses : List SStmt)
  /-- A `case e1, e2, …: body` clause, inside a `switch` only. The grammar
      first builds the head alone, with no body, and `mkSwitch` gathers each
      clause's statements under it. -/
  | caseOf (es : List SExpr) (body : List SStmt)
  /-- A `default: body` clause, inside a `switch` only. -/
  | dflt (body : List SStmt)
  /-- `panic("msg")` as a statement, the message a string literal. -/
  | panic (msg : String)
  deriving Repr

/-! ### `DecidableEq SExpr`

  Hand-written, as `GoStmt`'s is in `Go/Syntax.lean`: `SExpr` is nested
  (`call` holds a `List SExpr`, `composite` a `List (Option SExpr × SExpr)`)
  and the `deriving` handler does not reach nested inductives. One function per
  nested occurrence, recursing structurally; off-diagonal constructor pairs are
  closed by `nofun`. The `termination_by structural` annotations matter:
  without them Lean picks well-founded recursion here, which `decide` cannot
  unfold. -/

mutual

def SExpr.eqDec : (a b : SExpr) → Decidable (a = b)
  | .lit n, b => by
      cases b
      case lit n' =>
        exact decidable_of_iff (n = n')
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .ident x, b => by
      cases b
      case ident x' =>
        exact decidable_of_iff (x = x')
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .sel x f, b => by
      cases b
      case sel x' f' =>
        exact
          match SExpr.eqDec x x', decEq f f' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro e; injection e with e1 e2; exact h e1)
          | _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)
      all_goals exact isFalse nofun
  | .call f args, b => by
      cases b
      case call f' args' =>
        exact
          match SExpr.eqDec f f', SExpr.eqDecList args args' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro e; injection e with e1 e2; exact h e1)
          | _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)
      all_goals exact isFalse nofun
  | .index s i, b => by
      cases b
      case index s' i' =>
        exact
          match SExpr.eqDec s s', SExpr.eqDec i i' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro e; injection e with e1 e2; exact h e1)
          | _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)
      all_goals exact isFalse nofun
  | .unop op e, b => by
      cases b
      case unop op' e' =>
        exact
          match decEq op op', SExpr.eqDec e e' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro e; injection e with e1 e2; exact h e1)
          | _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)
      all_goals exact isFalse nofun
  | .binop op l r, b => by
      cases b
      case binop op' l' r' =>
        exact
          match decEq op op', SExpr.eqDec l l', SExpr.eqDec r r' with
          | isTrue h1, isTrue h2, isTrue h3 => isTrue (by subst h1 h2 h3; rfl)
          | isFalse h, _, _ => isFalse (by intro e; injection e with e1 e2 e3; exact h e1)
          | _, isFalse h, _ => isFalse (by intro e; injection e with e1 e2 e3; exact h e2)
          | _, _, isFalse h => isFalse (by intro e; injection e with e1 e2 e3; exact h e3)
      all_goals exact isFalse nofun
  | .composite t elems, b => by
      cases b
      case composite t' elems' =>
        exact
          match decEq t t', SExpr.eqDecElems elems elems' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro e; injection e with e1 e2; exact h e1)
          | _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)
      all_goals exact isFalse nofun
  | .addrOf e, b => by
      cases b
      case addrOf e' =>
        exact
          match SExpr.eqDec e e' with
          | isTrue h => isTrue (by subst h; rfl)
          | isFalse h => isFalse (by intro e; injection e with e1; exact h e1)
      all_goals exact isFalse nofun
  | .typeExpr t, b => by
      cases b
      case typeExpr t' =>
        exact decidable_of_iff (t = t')
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .deref e, b => by
      cases b
      case deref e' =>
        exact
          match SExpr.eqDec e e' with
          | isTrue h => isTrue (by subst h; rfl)
          | isFalse h => isFalse (by intro e; injection e with e1; exact h e1)
      all_goals exact isFalse nofun
  | .sliceExpr s lo hi, b => by
      cases b
      case sliceExpr s' lo' hi' =>
        exact
          match SExpr.eqDec s s', SExpr.eqDecOpt lo lo', SExpr.eqDecOpt hi hi' with
          | isTrue h1, isTrue h2, isTrue h3 => isTrue (by subst h1 h2 h3; rfl)
          | isFalse h, _, _ => isFalse (by intro e; injection e with e1 e2 e3; exact h e1)
          | _, isFalse h, _ => isFalse (by intro e; injection e with e1 e2 e3; exact h e2)
          | _, _, isFalse h => isFalse (by intro e; injection e with e1 e2 e3; exact h e3)
      all_goals exact isFalse nofun
  | .rangeOf e, b => by
      cases b
      case rangeOf e' =>
        exact
          match SExpr.eqDec e e' with
          | isTrue h => isTrue (by subst h; rfl)
          | isFalse h => isFalse (by intro e; injection e with e1; exact h e1)
      all_goals exact isFalse nofun
  | .str s, b => by
      cases b
      case str s' =>
        exact decidable_of_iff (s = s')
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .callSpread f args, b => by
      cases b
      case callSpread f' args' =>
        exact
          match SExpr.eqDec f f', SExpr.eqDecList args args' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro e; injection e with e1 e2; exact h e1)
          | _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)
      all_goals exact isFalse nofun
termination_by structural a => a

def SExpr.eqDecList : (as bs : List SExpr) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun
  | a :: as, b :: bs =>
      match SExpr.eqDec a b, SExpr.eqDecList as bs with
      | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
      | isFalse h, _ => isFalse (by intro e; injection e with e1 e2; exact h e1)
      | _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)
termination_by structural as => as

def SExpr.eqDecOpt : (a b : Option SExpr) → Decidable (a = b)
  | none, none => isTrue rfl
  | none, some _ => isFalse nofun
  | some _, none => isFalse nofun
  | some a, some b =>
      match SExpr.eqDec a b with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro e; injection e with e1; exact h e1)

def SExpr.eqDecElem : (a b : Option SExpr × SExpr) → Decidable (a = b)
  | (k, v), (k', v') =>
      match SExpr.eqDecOpt k k', SExpr.eqDec v v' with
      | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
      | isFalse h, _ => isFalse (by intro e; injection e with e1 e2; exact h e1)
      | _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)

def SExpr.eqDecElems : (as bs : List (Option SExpr × SExpr)) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun
  | a :: as, b :: bs =>
      match SExpr.eqDecElem a b, SExpr.eqDecElems as bs with
      | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
      | isFalse h, _ => isFalse (by intro e; injection e with e1 e2; exact h e1)
      | _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)

end

instance : DecidableEq SExpr := SExpr.eqDec

/-! ### `DecidableEq SStmt`

  Hand-written for the same reason: `forCount` holds a `List SStmt`. -/

mutual

def SStmt.eqDec : (a b : SStmt) → Decidable (a = b)
  | .varDecl x t, b => by
      cases b
      case varDecl x' t' =>
        exact decidable_of_iff (x = x' ∧ t = t')
          ⟨fun ⟨h1, h2⟩ => by subst h1 h2; rfl,
           fun h => by injection h with h1 h2; exact ⟨h1, h2⟩⟩
      all_goals exact isFalse nofun
  | .varSpec xs t vals, b => by
      cases b
      case varSpec xs' t' vals' =>
        exact decidable_of_iff (xs = xs' ∧ t = t' ∧ vals = vals')
          ⟨fun ⟨h1, h2, h3⟩ => by subst h1 h2 h3; rfl,
           fun h => by injection h with h1 h2 h3; exact ⟨h1, h2, h3⟩⟩
      all_goals exact isFalse nofun
  | .constDecl x e, b => by
      cases b
      case constDecl x' e' =>
        exact decidable_of_iff (x = x' ∧ e = e')
          ⟨fun ⟨h1, h2⟩ => by subst h1 h2; rfl,
           fun h => by injection h with h1 h2; exact ⟨h1, h2⟩⟩
      all_goals exact isFalse nofun
  | .varInit x e, b => by
      cases b
      case varInit x' e' =>
        exact decidable_of_iff (x = x' ∧ e = e')
          ⟨fun ⟨h1, h2⟩ => by subst h1 h2; rfl,
           fun h => by injection h with h1 h2; exact ⟨h1, h2⟩⟩
      all_goals exact isFalse nofun
  | .typedConst x t e, b => by
      cases b
      case typedConst x' t' e' =>
        exact decidable_of_iff (x = x' ∧ t = t' ∧ e = e')
          ⟨fun ⟨h1, h2, h3⟩ => by subst h1 h2 h3; rfl,
           fun h => by injection h with h1 h2 h3; exact ⟨h1, h2, h3⟩⟩
      all_goals exact isFalse nofun
  | .define lhs rhs, b => by
      cases b
      case define lhs' rhs' =>
        exact decidable_of_iff (lhs = lhs' ∧ rhs = rhs')
          ⟨fun ⟨h1, h2⟩ => by subst h1 h2; rfl,
           fun h => by injection h with h1 h2; exact ⟨h1, h2⟩⟩
      all_goals exact isFalse nofun
  | .assign lhs rhs, b => by
      cases b
      case assign lhs' rhs' =>
        exact decidable_of_iff (lhs = lhs' ∧ rhs = rhs')
          ⟨fun ⟨h1, h2⟩ => by subst h1 h2; rfl,
           fun h => by injection h with h1 h2; exact ⟨h1, h2⟩⟩
      all_goals exact isFalse nofun
  | .compound op lhs rhs, b => by
      cases b
      case compound op' lhs' rhs' =>
        exact decidable_of_iff (op = op' ∧ lhs = lhs' ∧ rhs = rhs')
          ⟨fun ⟨h1, h2, h3⟩ => by subst h1 h2 h3; rfl,
           fun h => by injection h with h1 h2 h3; exact ⟨h1, h2, h3⟩⟩
      all_goals exact isFalse nofun
  | .incDec lhs inc, b => by
      cases b
      case incDec lhs' inc' =>
        exact decidable_of_iff (lhs = lhs' ∧ inc = inc')
          ⟨fun ⟨h1, h2⟩ => by subst h1 h2; rfl,
           fun h => by injection h with h1 h2; exact ⟨h1, h2⟩⟩
      all_goals exact isFalse nofun
  | .exprStmt e, b => by
      cases b
      case exprStmt e' =>
        exact decidable_of_iff (e = e')
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .ifReturn c es, b => by
      cases b
      case ifReturn c' es' =>
        exact decidable_of_iff (c = c' ∧ es = es')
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
          match decEq i i', decEq bound bound', SStmt.eqDecList body body' with
          | isTrue h1, isTrue h2, isTrue h3 =>
              isTrue (by subst h1 h2 h3; rfl)
          | isFalse h, _, _ => isFalse (by intro e; injection e with e1 e2 e3; exact h e1)
          | _, isFalse h, _ => isFalse (by intro e; injection e with e1 e2 e3; exact h e2)
          | _, _, isFalse h => isFalse (by intro e; injection e with e1 e2 e3; exact h e3)
      all_goals exact isFalse nofun
  | .forFrom i k bound body, b => by
      cases b
      case forFrom i' k' bound' body' =>
        exact
          match decEq i i', decEq k k', decEq bound bound', SStmt.eqDecList body body' with
          | isTrue h1, isTrue h2, isTrue h3, isTrue h4 =>
              isTrue (by subst h1 h2 h3 h4; rfl)
          | isFalse h, _, _, _ =>
              isFalse (by intro e; injection e with e1 e2 e3 e4; exact h e1)
          | _, isFalse h, _, _ =>
              isFalse (by intro e; injection e with e1 e2 e3 e4; exact h e2)
          | _, _, isFalse h, _ =>
              isFalse (by intro e; injection e with e1 e2 e3 e4; exact h e3)
          | _, _, _, isFalse h =>
              isFalse (by intro e; injection e with e1 e2 e3 e4; exact h e4)
      all_goals exact isFalse nofun
  | .ret es, b => by
      cases b
      case ret es' =>
        exact decidable_of_iff (es = es')
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .forRange k v e body, b => by
      cases b
      case forRange k' v' e' body' =>
        exact
          match decEq k k', decEq v v', decEq e e', SStmt.eqDecList body body' with
          | isTrue h1, isTrue h2, isTrue h3, isTrue h4 =>
              isTrue (by subst h1 h2 h3 h4; rfl)
          | isFalse h, _, _, _ =>
              isFalse (by intro e; injection e with e1 e2 e3 e4; exact h e1)
          | _, isFalse h, _, _ =>
              isFalse (by intro e; injection e with e1 e2 e3 e4; exact h e2)
          | _, _, isFalse h, _ =>
              isFalse (by intro e; injection e with e1 e2 e3 e4; exact h e3)
          | _, _, _, isFalse h =>
              isFalse (by intro e; injection e with e1 e2 e3 e4; exact h e4)
      all_goals exact isFalse nofun
  | .brk l, b => by
      cases b
      case brk l' =>
        exact decidable_of_iff (l = l')
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .cont l, b => by
      cases b
      case cont l' =>
        exact decidable_of_iff (l = l')
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .ifThen c body, b => by
      cases b
      case ifThen c' body' =>
        exact
          match decEq c c', SStmt.eqDecList body body' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro e; injection e with e1 e2; exact h e1)
          | _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)
      all_goals exact isFalse nofun
  | .ifElse c t e, b => by
      cases b
      case ifElse c' t' e' =>
        exact
          match decEq c c', SStmt.eqDecList t t', SStmt.eqDecList e e' with
          | isTrue h1, isTrue h2, isTrue h3 => isTrue (by subst h1 h2 h3; rfl)
          | isFalse h, _, _ => isFalse (by intro e; injection e with e1 e2 e3; exact h e1)
          | _, isFalse h, _ => isFalse (by intro e; injection e with e1 e2 e3; exact h e2)
          | _, _, isFalse h => isFalse (by intro e; injection e with e1 e2 e3; exact h e3)
      all_goals exact isFalse nofun
  | .forCond c body, b => by
      cases b
      case forCond c' body' =>
        exact
          match decEq c c', SStmt.eqDecList body body' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro e; injection e with e1 e2; exact h e1)
          | _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)
      all_goals exact isFalse nofun
  | .forThree i c p body, b => by
      cases b
      case forThree i' c' p' body' =>
        exact
          match SStmt.eqDecList i i', decEq c c', SStmt.eqDecList p p',
            SStmt.eqDecList body body' with
          | isTrue h1, isTrue h2, isTrue h3, isTrue h4 =>
              isTrue (by subst h1 h2 h3 h4; rfl)
          | isFalse h, _, _, _ =>
              isFalse (by intro e; injection e with e1 e2 e3 e4; exact h e1)
          | _, isFalse h, _, _ =>
              isFalse (by intro e; injection e with e1 e2 e3 e4; exact h e2)
          | _, _, isFalse h, _ =>
              isFalse (by intro e; injection e with e1 e2 e3 e4; exact h e3)
          | _, _, _, isFalse h =>
              isFalse (by intro e; injection e with e1 e2 e3 e4; exact h e4)
      all_goals exact isFalse nofun
  | .switch tag body, b => by
      cases b
      case switch tag' body' =>
        exact
          match decEq tag tag', SStmt.eqDecList body body' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro e; injection e with e1 e2; exact h e1)
          | _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)
      all_goals exact isFalse nofun
  | .caseOf es body, b => by
      cases b
      case caseOf es' body' =>
        exact
          match decEq es es', SStmt.eqDecList body body' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro e; injection e with e1 e2; exact h e1)
          | _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)
      all_goals exact isFalse nofun
  | .dflt body, b => by
      cases b
      case dflt body' =>
        exact
          match SStmt.eqDecList body body' with
          | isTrue h => isTrue (by subst h; rfl)
          | isFalse h => isFalse (by intro e; injection e with e1; exact h e1)
      all_goals exact isFalse nofun
  | .panic m, b => by
      cases b
      case panic m' =>
        exact decidable_of_iff (m = m')
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
termination_by structural a => a

def SStmt.eqDecList : (as bs : List SStmt) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun
  | a :: as, b :: bs =>
      match SStmt.eqDec a b, SStmt.eqDecList as bs with
      | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
      | isFalse h, _ => isFalse (by intro e; injection e with e1 e2; exact h e1)
      | _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)

end

instance : DecidableEq SStmt := SStmt.eqDec

/-! ## Declarations: signatures and type declarations

  What the declaration categories of `Go/Grammar.lean` parse into:
  `go_sig` gives an `SSig`, `go_typedecl` an `STypeDecl` (or a list of them),
  and `go_package` the package name as a `String`. -/

/-- One parameter group of a signature: the names that share one type, as
    go/parser groups them. `Add(t1, t2 *P256Element)` has ONE group, with the
    names `["t1", "t2"]`. -/
structure SParam where
  names : List String
  ty : SType
  deriving DecidableEq, Repr

/-- A function or method head, `func (r T) name(params) result`. `recv` is the
    receiver's name and type, absent for a plain function; `params` are the
    groups in source order; `results` are the result types when the results
    are unnamed; `namedResults` are the result groups when they are named,
    as in `func Add64(x, y, carry uint64) (sum, carryOut uint64)`, grouped
    as `params` are. Go names either every result or none, so at most one of
    `results` and `namedResults` is non-empty.

    `variadic` says that the last parameter group is variadic, as in
    `func checkInitialized(points ...*Point)`. That group's type is held as
    the slice type `[]T`, the type the parameter has in the body. A reader
    that ignores the flag sees a function taking a slice, and so gives a
    CALL of it a different meaning from Go's, which packs the trailing
    arguments into a fresh slice: `f(a)` binds the parameter to `a` itself,
    and the evaluator binds a parameter at the value's type, so for
    `f(xs ...[N]T)` a `range xs` would run over `a`'s elements. Arity does
    not catch that. Only `lowerProgFn` reads this flag: `Go.pkgOf` lists the
    variadic functions in `Pkg.variadic`, and in `lowerProgFn` a call of one
    passes its trailing arguments as one slice literal. `lowerFn` never
    packs; on that path the guard is the normalizer, which refuses to emit a
    whole or link function that is variadic or calls a variadic function of
    its package unless that function is named in `VARIADIC_LOWERED`
    (tools/normalize-go.py), which names only `checkInitialized`, whose
    callers are all translated by `lowerProgFn`. -/
structure SSig where
  recv : Option (String × SType)
  name : String
  params : List SParam
  results : List SType
  namedResults : List SParam := []
  variadic : Bool := false
  deriving DecidableEq, Repr

/-- A `type` declaration: a definition `type T U`, which makes a new defined
    type, or an alias `type T = U`, which names an existing type. The two are
    different Go declarations and stay distinct here. -/
inductive STypeDecl where
  | defn (n : String) (t : SType)
  | alias (n : String) (t : SType)
  deriving DecidableEq, Repr

end Go.Surface
