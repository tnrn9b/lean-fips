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
    as they are in source text, even though they denote the same type. -/
inductive GoType where
  | byte
  | uint8
  | uint32
  | uint64
  | int32
  | int64
  | int
  | slice (t : GoType)
  deriving DecidableEq, Repr

/-- Go binary operators, including comparisons. -/
inductive GoBinOp where
  | xor | and | or | andNot
  | add | sub | mul
  | shl | shr
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

/-- Go expressions. -/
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
  deriving DecidableEq, Repr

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
