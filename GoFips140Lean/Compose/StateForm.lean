/-
  Compose/StateForm.lean — statement lemmas over a state in normal form.

  The lemmas of Compose/Slices.lean give their result as a structure update
  `{ st with env := … }` of the state they started from. Chained over a
  straight-line body, each step wraps the previous state's term once per
  field, so the goal grows by a factor of five per statement and a few
  dozen statements cannot be elaborated.

  Here the state is written `mkSt env store frames heap globals`, and every
  statement lemma is restated (the "S-form") to start from and return a
  `mkSt`: its five arguments are the only thing that changes, and the goal
  stays flat however many statements are chained. Each S-form is the Slices
  lemma at `mkSt e s fs hp g`, the two sides agreeing by unfolding `mkSt`.

  * `mkSt` and `mkSt_eta`.
  * `define_global_eq` (`x := pkgVar`, the package variable's cell) and the
    S-forms of `define` (a package variable, a value, `new(T)`), `=`, `op=`,
    `var`, a store, a multiple store, a call with and without a result, both
    branches of `if`, `return`, and a call through `invoke`.
  * Expressions: a binary operation on two non-constant operands, and on a
    constant right operand; an element of a package table read through a heap
    pointer (`evalExpr_load_deref_idx`); `nth?` of a mapped list; an `int`
    sum below `2^63` as a count.
  * Struct fields through a heap pointer at any path (`.hptr cd q`): a
    field, an element of an array field, a slice of one, the address two
    fields along; `readRange` across a change of state and of a part of a
    range read; the `int` operators on operands below 64 as a table.

  The lemmas take the environment as it is: inside a function body it is a
  literal list of names (the parameters, then each local in front), so
  `List.lookup` and `envSet` on it compute.
-/
import GoFips140Lean.Compose.Slices
import GoFips140Lean.Compose.Paths

namespace Go.Compose

open Go

/-! ## The normal form -/

/-- A state given by its five fields. -/
def mkSt (e : List (String × GoValue)) (s : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) : State :=
  { env := e, store := s, frames := fs, heap := hp, globals := g }

/-- Every state is in the normal form. -/
theorem mkSt_eta (st : State) : mkSt st.env st.store st.frames st.heap st.globals = st := rfl

/-! ## Statements over any state -/

/-- `x := pkgVar`: a heap pointer to the package variable's cell. -/
theorem define_global_eq (st : State) (x g : String) (c : Nat) (calls : Calls) (fuel : Nat)
    (hg : st.globals.lookup g = some c) :
    evalStmt st (.define x (.global g)) calls fuel
      = .ok ({ st with env := (x, .hptr c []) :: st.env }, .fallthrough) := by
  simp [evalStmt, evalRhs, hg, reqVal, reqNoPtr, GoValue.hasPtr, GoValue.ptrsBelow, bind,
    Except.bind]

/-! ## The S-forms -/

section SForms

variable {e : List (String × GoValue)} {s : Store} {fs : List (List (String × GoValue))}
  {hp : List GoValue} {g : List (String × Nat)}

/-- `x := pkgVar`. -/
theorem define_global_S (x gn : String) (c : Nat) (calls : Calls) (fuel : Nat)
    (hg : g.lookup gn = some c) :
    evalStmt (mkSt e s fs hp g) (.define x (.global gn)) calls fuel
      = .ok (mkSt ((x, .hptr c []) :: e) s fs hp g, .fallthrough) :=
  define_global_eq (mkSt e s fs hp g) x gn c calls fuel hg

/-- `x := ex` for an `ex` with a value holding no frame pointer. -/
theorem define_val_S (x : String) (ex : GoExpr) (v : GoValue) (calls : Calls) (fuel : Nat)
    (hv : evalExpr (mkSt e s fs hp g) ex = some v) (hn : v.hasPtr = false) :
    evalStmt (mkSt e s fs hp g) (.define x ex) calls fuel
      = .ok (mkSt ((x, v) :: e) s fs hp g, .fallthrough) :=
  define_val_eq (mkSt e s fs hp g) x ex v calls fuel hv hn

/-- `x = ex`. -/
theorem assign_S (x : String) (ex : GoExpr) (v : GoValue) (e' : List (String × GoValue))
    (calls : Calls) (fuel : Nat)
    (hv : evalExpr (mkSt e s fs hp g) ex = some v) (hn : v.hasPtr = false)
    (he : envSet e x v = some e') :
    evalStmt (mkSt e s fs hp g) (.assign x ex) calls fuel
      = .ok (mkSt e' s fs hp g, .fallthrough) :=
  assign_eq (mkSt e s fs hp g) x ex v e' calls fuel hv hn he

/-- `x op= ex`. -/
theorem compound_S (op : GoBinOp) (x : String) (ex : GoExpr) (v : GoValue)
    (e' : List (String × GoValue)) (calls : Calls) (fuel : Nat)
    (hv : evalExpr (mkSt e s fs hp g) (.bin op (.var x) ex) = some v)
    (he : envSet e x v = some e') :
    evalStmt (mkSt e s fs hp g) (.compound op x ex) calls fuel
      = .ok (mkSt e' s fs hp g, .fallthrough) :=
  compound_eq (mkSt e s fs hp g) op x ex v e' calls fuel hv he

/-- `var x T`. -/
theorem varDecl_S (x : String) (t : GoType) (v : GoValue) (calls : Calls) (fuel : Nat)
    (hz : zeroVal t = some v) :
    evalStmt (mkSt e s fs hp g) (.varDecl x t) calls fuel
      = .ok (mkSt ((x, v) :: e) s fs hp g, .fallthrough) :=
  varDecl_val_eq (mkSt e s fs hp g) x t v calls fuel hz

/-- `p = ex`, the write changing only the heap. -/
theorem store_S (p : GoPlace) (ex : GoExpr) (v : GoValue) (l : Loc) (hp' : List GoValue)
    (calls : Calls) (fuel : Nat)
    (hv : evalExpr (mkSt e s fs hp g) ex = some v) (hn : v.hasPtr = false)
    (hl : resolvePlace (mkSt e s fs hp g) p = some l)
    (hw : writeLoc (mkSt e s fs hp g) l v = some (mkSt e s fs hp' g)) :
    evalStmt (mkSt e s fs hp g) (.store p ex) calls fuel
      = .ok (mkSt e s fs hp' g, .fallthrough) :=
  store_eq (mkSt e s fs hp g) (mkSt e s fs hp' g) p ex v l calls fuel hv hn hl hw

/-- `p1, …, pn = e1, …, en`, the writes changing the environment and the heap. -/
theorem storeN_S (ps : List GoPlace) (es : List GoExpr) (qs : List Loc) (vs : List GoValue)
    (e' : List (String × GoValue)) (hp' : List GoValue) (calls : Calls) (fuel : Nat)
    (hq : resolvePlaces (mkSt e s fs hp g) ps = some qs)
    (hv : evalArgs (mkSt e s fs hp g) es = some vs)
    (hok : (ps.isEmpty || ps.length != es.length || vs.any GoValue.hasPtr) = false)
    (hw : writeLocs (mkSt e s fs hp g) qs vs = some (mkSt e' s fs hp' g)) :
    evalStmt (mkSt e s fs hp g) (.storeN ps es) calls fuel
      = .ok (mkSt e' s fs hp' g, .fallthrough) := by
  simp only [evalStmt, hq, hv, hok, hw, reqVal, bind, Except.bind, Bool.false_eq_true, ite_false]

/-- `f(args)`, the callee changing only the heap. -/
theorem call_S (f : String) (args : List GoExpr) (vs : List GoValue) (r : Option GoValue)
    (hp' : List GoValue) (calls : Calls) (fuel : Nat)
    (ha : evalArgs (mkSt e s fs hp g) args = some vs)
    (hc : calls f vs (mkSt e s fs hp g) = .ok (r, mkSt e s fs hp' g)) :
    evalStmt (mkSt e s fs hp g) (.call f args) calls fuel
      = .ok (mkSt e s fs hp' g, .fallthrough) :=
  call_eq (mkSt e s fs hp g) (mkSt e s fs hp' g) f args vs r calls fuel ha hc

/-- `x = f(args)` with `x` a fresh local, the callee changing only the heap. -/
theorem callTo_fresh_S (x f : String) (args : List GoExpr) (vs : List GoValue) (v : GoValue)
    (hp' : List GoValue) (calls : Calls) (fuel : Nat)
    (ha : evalArgs (mkSt e s fs hp g) args = some vs)
    (hc : calls f vs (mkSt e s fs hp g) = .ok (some v, mkSt e s fs hp' g))
    (hx : e.lookup x = none) (hr : v.ptrsBelow fs.length = true) :
    evalStmt (mkSt e s fs hp g) (.callTo (some (.var x)) f args) calls fuel
      = .ok (mkSt ((x, v) :: e) s fs hp' g, .fallthrough) :=
  callTo_fresh_eq (mkSt e s fs hp g) (mkSt e s fs hp' g) x f args vs v calls fuel ha hc hx hr

/-- `if c { t } else { el }` with `c` true. -/
theorem ifElse_true_S (c : GoExpr) (t el : List GoStmt) (e1 : List (String × GoValue))
    (hp1 : List GoValue) (fl : Flow) (calls : Calls) (fuel : Nat)
    (hc : evalExpr (mkSt e s fs hp g) c = some (.bool true))
    (ht : evalStmtList (mkSt e s fs hp g) t calls fuel = .ok (mkSt e1 s fs hp1 g, fl)) :
    evalStmt (mkSt e s fs hp g) (.ifElse c t el) calls fuel
      = .ok (mkSt (scopeOut e.length e1) s fs hp1 g, fl) :=
  ifElse_true (mkSt e s fs hp g) (mkSt e1 s fs hp1 g) c t el fl calls fuel hc ht

/-- `if c { t } else { el }` with `c` false. -/
theorem ifElse_false_S (c : GoExpr) (t el : List GoStmt) (e1 : List (String × GoValue))
    (hp1 : List GoValue) (fl : Flow) (calls : Calls) (fuel : Nat)
    (hc : evalExpr (mkSt e s fs hp g) c = some (.bool false))
    (he : evalStmtList (mkSt e s fs hp g) el calls fuel = .ok (mkSt e1 s fs hp1 g, fl)) :
    evalStmt (mkSt e s fs hp g) (.ifElse c t el) calls fuel
      = .ok (mkSt (scopeOut e.length e1) s fs hp1 g, fl) :=
  ifElse_false (mkSt e s fs hp g) (mkSt e1 s fs hp1 g) c t el fl calls fuel hc he

/-- `return ex`. -/
theorem ret_S (ex : GoExpr) (v : GoValue) (calls : Calls) (fuel : Nat)
    (hv : evalExpr (mkSt e s fs hp g) ex = some v) (hr : v.ptrsBelow fs.length = true) :
    evalStmt (mkSt e s fs hp g) (.ret ex) calls fuel
      = .ok (mkSt e s fs hp g, .returned (some v)) :=
  ret_eq (mkSt e s fs hp g) ex v calls fuel hv hr

/-- `x := new(T)`: a fresh cell holding `T`'s zero value. -/
theorem define_newObj_S (x : String) (t : GoType) (v : GoValue) (calls : Calls) (fuel : Nat)
    (hz : zeroVal t = some v) :
    evalStmt (mkSt e s fs hp g) (.define x (.newObj t)) calls fuel
      = .ok (mkSt ((x, .hptr hp.length []) :: e) s fs (hp ++ [v]) g, .fallthrough) :=
  define_newObj_eq (mkSt e s fs hp g) x t v calls fuel hz

end SForms

/-- A call whose body keeps the store, frames and globals and returns: the
    caller's state with the body's heap. -/
theorem invoke_S (prog : Program) (calls : Calls) (f : String) (fn : GoFunc)
    (args : List GoValue) (st : State) (v : Option GoValue)
    (env e' : List (String × GoValue)) (hp' : List GoValue)
    (hf : prog.lookup f = some fn)
    (hd : (allDistinct (fn.params.map Prod.fst) && addrShadowFree (fn.params.map Prod.fst) fn.body)
      = true)
    (he : bindParams (fn.params.map Prod.fst) args = some env)
    (hb : evalStmts (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals) fn.body calls
      = .ok (mkSt e' st.store (st.frames ++ [st.env]) hp' st.globals, v)) :
    invoke prog calls f args st = .ok (v, { st with heap := hp' }) :=
  invoke_eq prog calls f fn args st (mkSt e' st.store (st.frames ++ [st.env]) hp' st.globals) v
    env hf hd he hb rfl

/-! ## Expressions -/

/-- A binary operation other than a shift, on two operands neither of which
    is a bare constant. -/
theorem evalExpr_bin_plain (st : State) (op : GoBinOp) (l r : GoExpr) (hl : litLike l = none)
    (hr : litLike r = none) (h1 : op ≠ .shl) (h2 : op ≠ .shr) :
    evalExpr st (.bin op l r)
      = (evalExpr st l).bind fun a => (evalExpr st r).bind fun b => binVal op a b := by
  cases op <;> simp_all [evalExpr]

/-- A binary operation other than a shift, with a bare constant on the right:
    the constant takes the left operand's type. -/
theorem evalExpr_bin_litr (st : State) (op : GoBinOp) (l : GoExpr) (n : Nat)
    (hl : litLike l = none) (h1 : op ≠ .shl) (h2 : op ≠ .shr) :
    evalExpr st (.bin op l (.lit n))
      = (evalExpr st l).bind fun a => (coerceLit n a).bind fun b => binVal op a b := by
  cases op <;> simp_all [evalExpr, litLike]

/-- `(*x)[k]` for `x` a heap pointer to an array cell (a package table). -/
theorem evalExpr_load_deref_idx (st : State) (x : String) (c : Nat) (es : List GoValue)
    (k : GoExpr) (n : Nat)
    (hx : st.env.lookup x = some (.hptr c [])) (hc : nth? st.heap c = some (.arr es))
    (hk : natOperand k (evalExpr st k) = some n) :
    evalExpr st (.load (.idx (.deref (.var x)) k)) = nth? es n := by
  simp only [evalExpr, resolvePlace, hx, hk, Option.bind_eq_bind, Option.bind_some, Loc.push,
    List.nil_append, readLoc, hc, readPath_arr]
  cases nth? es n <;> rfl

/-- An element of a mapped list, by `getD`. -/
theorem nth?_map_getD {α β : Type} (f : α → β) (l : List α) (n : Nat) (d : α)
    (h : n < l.length) : nth? (l.map f) n = some (f (l.getD n d)) := by
  rw [nth?_eq_getElem?]
  simp [List.getD, List.getElem?_eq_getElem h]

/-- An `int` sum below `2^63`, as a count. -/
theorem countOf_i64_add (k j : Nat) (h : k + j < 2 ^ 63) :
    countOf (.i64 (Int64.ofNat k + Int64.ofNat j)) = some (k + j) := by
  have e : (Int64.ofNat k + Int64.ofNat j).toInt = ((k + j : Nat) : Int) := by
    rw [← Int64.ofNat_add]; exact toInt_ofNat_of_lt (k + j) h
  simp [countOf, e]
  exact ⟨by omega, by omega⟩

/-! ## Checks

  A concrete state: cell 0 a four-word table (the package variable `tab`),
  cell 1 a struct with a three-word array. Each lemma is instantiated on it
  (`example`), and the same conclusion is checked on the concrete run
  (`#guard`). -/

def sfStore : Store := { arrays := fun _ => #[] }

def sfHeap : List GoValue :=
  [.arr [.u32 10, .u32 11, .u32 12, .u32 13], .strct [("a", .arr [.u32 20, .u32 21, .u32 22])]]

def sfGlobals : List (String × Nat) := [("tab", 0)]

def sfEnv : List (String × GoValue) := [("y", .u32 7), ("k", .i64 1)]

def sfSt : State := mkSt sfEnv sfStore [] sfHeap sfGlobals

/-- The state after `p := tab`. -/
def sfEnvP : List (String × GoValue) := ("p", .hptr 0 []) :: sfEnv

def sfStP : State := mkSt sfEnvP sfStore [] sfHeap sfGlobals

/-- A run's environment, heap, frames and flow, when it is `.ok`. -/
def sfSum : Except GoPanic (State × Flow) →
    Option (List (String × GoValue) × List GoValue × List (List (String × GoValue)) × Flow)
  | .ok (st, fl) => some (st.env, st.heap, st.frames, fl)
  | .error _ => none

/-- Calls with one function, `bump`, which appends a cell and returns `1`. -/
def sfCalls : Calls := fun f _ st =>
  if f == "bump" then .ok (some (.u32 1), { st with heap := st.heap ++ [.u32 0] })
  else .error .typeError

#guard (mkSt sfSt.env sfSt.store sfSt.frames sfSt.heap sfSt.globals).env == sfEnv
example : mkSt sfSt.env sfSt.store sfSt.frames sfSt.heap sfSt.globals = sfSt := mkSt_eta sfSt

#guard sfSum (evalStmt sfSt (.define "p" (.global "tab")) Calls.none 3)
  == some (sfEnvP, sfHeap, [], .fallthrough)
example : evalStmt sfSt (.define "p" (.global "tab")) Calls.none 3 = .ok (sfStP, .fallthrough) :=
  define_global_S "p" "tab" 0 Calls.none 3 rfl
example : evalStmt sfSt (.define "p" (.global "tab")) Calls.none 3
    = .ok ({ sfSt with env := ("p", .hptr 0 []) :: sfSt.env }, .fallthrough) :=
  define_global_eq sfSt "p" "tab" 0 Calls.none 3 rfl

#guard sfSum (evalStmt sfSt (.define "z" (.var "y")) Calls.none 3)
  == some (("z", .u32 7) :: sfEnv, sfHeap, [], .fallthrough)
example : evalStmt sfSt (.define "z" (.var "y")) Calls.none 3
    = .ok (mkSt (("z", .u32 7) :: sfEnv) sfStore [] sfHeap sfGlobals, .fallthrough) :=
  define_val_S "z" (.var "y") (.u32 7) Calls.none 3 rfl rfl

#guard sfSum (evalStmt sfSt (.assign "y" (.bin .xor (.var "y") (.var "y"))) Calls.none 3)
  == some ([("y", .u32 0), ("k", .i64 1)], sfHeap, [], .fallthrough)
example : evalStmt sfSt (.assign "y" (.bin .xor (.var "y") (.var "y"))) Calls.none 3
    = .ok (mkSt [("y", .u32 (7 ^^^ 7)), ("k", .i64 1)] sfStore [] sfHeap sfGlobals,
        .fallthrough) :=
  assign_S "y" _ (.u32 (7 ^^^ 7)) _ Calls.none 3 rfl rfl rfl

#guard sfSum (evalStmt sfSt (.compound .add "k" (.lit 2)) Calls.none 3)
  == some ([("y", .u32 7), ("k", .i64 3)], sfHeap, [], .fallthrough)
example : evalStmt sfSt (.compound .add "k" (.lit 2)) Calls.none 3
    = .ok (mkSt [("y", .u32 7), ("k", .i64 (1 + Int64.ofNat 2))] sfStore [] sfHeap sfGlobals,
        .fallthrough) :=
  compound_S .add "k" (.lit 2) (.i64 (1 + Int64.ofNat 2)) _ Calls.none 3 rfl rfl

#guard sfSum (evalStmt sfSt (.varDecl "w" .uint32) Calls.none 3)
  == some (("w", .u32 0) :: sfEnv, sfHeap, [], .fallthrough)
example : evalStmt sfSt (.varDecl "w" .uint32) Calls.none 3
    = .ok (mkSt (("w", .u32 0) :: sfEnv) sfStore [] sfHeap sfGlobals, .fallthrough) :=
  varDecl_S "w" .uint32 (.u32 0) Calls.none 3 rfl

/-- The heap after `(*p)[2] = y`. -/
def sfHeapW : List GoValue :=
  [.arr [.u32 10, .u32 11, .u32 7, .u32 13], .strct [("a", .arr [.u32 20, .u32 21, .u32 22])]]

#guard sfSum (evalStmt sfStP (.store (.idx (.deref (.var "p")) (.lit 2)) (.var "y")) Calls.none 3)
  == some (sfEnvP, sfHeapW, [], .fallthrough)
example : evalStmt sfStP (.store (.idx (.deref (.var "p")) (.lit 2)) (.var "y")) Calls.none 3
    = .ok (mkSt sfEnvP sfStore [] sfHeapW sfGlobals, .fallthrough) :=
  store_S _ (.var "y") (.u32 7) (.heap 0 [.idx 2]) sfHeapW Calls.none 3 rfl rfl rfl rfl

#guard sfSum (evalStmt sfStP (.storeN [.var "y", .idx (.deref (.var "p")) (.lit 2)]
    [.var "y", .var "y"]) Calls.none 3)
  == some (sfEnvP, sfHeapW, [], .fallthrough)
#guard sfSum (evalStmt sfStP (.storeN [.var "y", .var "k"]
    [.bin .xor (.var "y") (.var "y"), .var "k"]) Calls.none 3)
  == some ([("p", .hptr 0 []), ("y", .u32 0), ("k", .i64 1)], sfHeap, [], .fallthrough)
example : evalStmt sfStP (.storeN [.var "y", .idx (.deref (.var "p")) (.lit 2)]
    [.var "y", .var "y"]) Calls.none 3
    = .ok (mkSt sfEnvP sfStore [] sfHeapW sfGlobals, .fallthrough) :=
  storeN_S _ _ [.frame ⟨0, "y", []⟩, .heap 0 [.idx 2]] [.u32 7, .u32 7] _ _ Calls.none 3
    rfl rfl rfl rfl
example : evalStmt sfStP (.storeN [.var "y", .var "k"]
    [.bin .xor (.var "y") (.var "y"), .var "k"]) Calls.none 3
    = .ok (mkSt [("p", .hptr 0 []), ("y", .u32 (7 ^^^ 7)), ("k", .i64 1)] sfStore [] sfHeap
        sfGlobals, .fallthrough) :=
  storeN_S _ _ [.frame ⟨0, "y", []⟩, .frame ⟨0, "k", []⟩] [.u32 (7 ^^^ 7), .i64 1] _ _
    Calls.none 3 rfl rfl rfl rfl

#guard sfSum (evalStmt sfSt (.call "bump" [.var "y"]) sfCalls 3)
  == some (sfEnv, sfHeap ++ [.u32 0], [], .fallthrough)
example : evalStmt sfSt (.call "bump" [.var "y"]) sfCalls 3
    = .ok (mkSt sfEnv sfStore [] (sfHeap ++ [.u32 0]) sfGlobals, .fallthrough) :=
  call_S "bump" _ [.u32 7] (some (.u32 1)) _ sfCalls 3 rfl rfl

#guard sfSum (evalStmt sfSt (.callTo (some (.var "r")) "bump" [.var "y"]) sfCalls 3)
  == some (("r", .u32 1) :: sfEnv, sfHeap ++ [.u32 0], [], .fallthrough)
example : evalStmt sfSt (.callTo (some (.var "r")) "bump" [.var "y"]) sfCalls 3
    = .ok (mkSt (("r", .u32 1) :: sfEnv) sfStore [] (sfHeap ++ [.u32 0]) sfGlobals,
        .fallthrough) :=
  callTo_fresh_S "r" "bump" _ [.u32 7] (.u32 1) _ sfCalls 3 rfl rfl rfl rfl

#guard sfSum (evalStmt sfSt (.ifElse (.boolLit true) [.define "q" (.var "y")] []) Calls.none 3)
  == some (sfEnv, sfHeap, [], .fallthrough)
example : evalStmt sfSt (.ifElse (.boolLit true) [.define "q" (.var "y")] []) Calls.none 3
    = .ok (mkSt (scopeOut sfEnv.length (("q", .u32 7) :: sfEnv)) sfStore [] sfHeap sfGlobals,
        .fallthrough) :=
  ifElse_true_S _ _ _ (("q", .u32 7) :: sfEnv) sfHeap .fallthrough Calls.none 3 rfl
    ((evalStmtList_cons _ _ _ _ Calls.none 3
      (define_val_S "q" (.var "y") (.u32 7) Calls.none 3 rfl rfl)).trans
      (by simp only [evalStmtList]))

#guard sfSum (evalStmt sfSt (.ifElse (.boolLit false) [] [.define "q" (.var "y")]) Calls.none 3)
  == some (sfEnv, sfHeap, [], .fallthrough)
example : evalStmt sfSt (.ifElse (.boolLit false) [] [.define "q" (.var "y")]) Calls.none 3
    = .ok (mkSt (scopeOut sfEnv.length (("q", .u32 7) :: sfEnv)) sfStore [] sfHeap sfGlobals,
        .fallthrough) :=
  ifElse_false_S _ _ _ (("q", .u32 7) :: sfEnv) sfHeap .fallthrough Calls.none 3 rfl
    ((evalStmtList_cons _ _ _ _ Calls.none 3
      (define_val_S "q" (.var "y") (.u32 7) Calls.none 3 rfl rfl)).trans
      (by simp only [evalStmtList]))
#guard scopeOut sfEnv.length (("q", .u32 7) :: sfEnv) == sfEnv

#guard sfSum (evalStmt sfSt (.ret (.var "y")) Calls.none 3)
  == some (sfEnv, sfHeap, [], .returned (some (.u32 7)))
example : evalStmt sfSt (.ret (.var "y")) Calls.none 3 = .ok (sfSt, .returned (some (.u32 7))) :=
  ret_S _ (.u32 7) Calls.none 3 rfl rfl

#guard sfSum (evalStmt sfSt (.define "n" (.newObj .uint32)) Calls.none 3)
  == some (("n", .hptr 2 []) :: sfEnv, sfHeap ++ [.u32 0], [], .fallthrough)
example : evalStmt sfSt (.define "n" (.newObj .uint32)) Calls.none 3
    = .ok (mkSt (("n", .hptr sfHeap.length []) :: sfEnv) sfStore [] (sfHeap ++ [.u32 0])
        sfGlobals, .fallthrough) :=
  define_newObj_S "n" .uint32 (.u32 0) Calls.none 3 rfl

/-- A program of one function, `put(a uint32) uint32 { (*tab)[0] = a; return a }`. -/
def sfProg : Program :=
  [("put", ⟨[("a", .uint32)], [.define "t" (.global "tab"),
    .store (.idx (.deref (.var "t")) (.lit 0)) (.var "a"), .ret (.var "a")]⟩)]

/-- The heap after `put(7)`. -/
def sfHeapPut : List GoValue :=
  [.arr [.u32 7, .u32 11, .u32 12, .u32 13], .strct [("a", .arr [.u32 20, .u32 21, .u32 22])]]

/-- A call's value and the caller's environment, heap and frames after it. -/
def sfCallSum : Except GoPanic (Option GoValue × State) →
    Option (Option GoValue × List (String × GoValue) × List GoValue × List (List (String × GoValue)))
  | .ok (v, st) => some (v, st.env, st.heap, st.frames)
  | .error _ => none

#guard sfCallSum (invoke sfProg Calls.none "put" [.u32 7] sfSt)
  == some (some (.u32 7), sfEnv, sfHeapPut, [])
example : invoke sfProg Calls.none "put" [.u32 7] sfSt
    = .ok (some (.u32 7), { sfSt with heap := sfHeapPut }) :=
  invoke_S sfProg Calls.none "put" _ [.u32 7] sfSt (some (.u32 7)) [("a", .u32 7)]
    [("t", .hptr 0 []), ("a", .u32 7)] sfHeapPut rfl rfl rfl
    (evalStmts_of_returned _ _ _ _ _ _
      ((evalStmtList_cons _ _ _ _ _ _ (define_global_S "t" "tab" 0 _ _ rfl)).trans
        ((evalStmtList_cons _ _ _ _ _ _
          (store_S _ (.var "a") (.u32 7) (.heap 0 [.idx 0]) sfHeapPut _ _ rfl rfl rfl rfl)).trans
          (by
            have h := ret_S (e := [("t", .hptr 0 []), ("a", .u32 7)]) (s := sfSt.store)
              (fs := sfSt.frames ++ [sfSt.env]) (hp := sfHeapPut) (g := sfSt.globals)
              (.var "a") (.u32 7) Calls.none defaultLoopFuel rfl rfl
            simp only [evalStmtList, h, bind, Except.bind]))))

-- Expressions.
#guard evalExpr sfSt (.bin .xor (.var "y") (.var "k")) ==
  (evalExpr sfSt (.var "y")).bind fun a => (evalExpr sfSt (.var "k")).bind fun b => binVal .xor a b
example : evalExpr sfSt (.bin .xor (.var "y") (.var "k"))
    = (evalExpr sfSt (.var "y")).bind fun a =>
        (evalExpr sfSt (.var "k")).bind fun b => binVal .xor a b :=
  evalExpr_bin_plain sfSt .xor _ _ rfl rfl (by simp) (by simp)

#guard evalExpr sfSt (.bin .add (.var "k") (.lit 2)) == some (.i64 3)
#guard evalExpr sfSt (.bin .add (.var "k") (.lit 2)) ==
  (evalExpr sfSt (.var "k")).bind fun a => (coerceLit 2 a).bind fun b => binVal .add a b
example : evalExpr sfSt (.bin .add (.var "k") (.lit 2))
    = (evalExpr sfSt (.var "k")).bind fun a => (coerceLit 2 a).bind fun b => binVal .add a b :=
  evalExpr_bin_litr sfSt .add _ 2 rfl (by simp) (by simp)

#guard evalExpr sfStP (.load (.idx (.deref (.var "p")) (.var "k"))) == some (.u32 11)
example : evalExpr sfStP (.load (.idx (.deref (.var "p")) (.var "k")))
    = nth? [.u32 10, .u32 11, .u32 12, .u32 13] 1 :=
  evalExpr_load_deref_idx sfStP "p" 0 _ (.var "k") 1 rfl rfl
    (natOperand_i64 sfStP (.var "k") 1 rfl (by omega))

#guard nth? ([10, 11, 12, 13].map GoValue.u32) 2 == some (.u32 ([10, 11, 12, 13].getD 2 0))
example : nth? ([10, 11, 12, 13].map GoValue.u32) 2 = some (.u32 ([10, 11, 12, 13].getD 2 0)) :=
  nth?_map_getD GoValue.u32 [10, 11, 12, 13] 2 0 (by simp)

#guard countOf (.i64 (Int64.ofNat 40 + Int64.ofNat 3)) == some 43
example : countOf (.i64 (Int64.ofNat 40 + Int64.ofNat 3)) = some (40 + 3) :=
  countOf_i64_add 40 3 (by omega)

/-! ## Struct fields through a heap pointer at any path

  The field lemmas of Compose/Slices.lean take a pointer `.hptr cd []` to a
  whole cell. A pointer to a struct nested inside a cell, `&c.block.x`,
  carries a path: `.hptr cd q`. Here the same reads, at any `q`, with the
  struct found by `readPath` of the heap (read as one array) at
  `.idx cd :: q`. -/

/-- A heap location is the path `.idx c :: p` into the heap read as one
    array. -/
theorem readLoc_heap_eq (st : State) (c : Nat) (p : List Step) :
    readLoc st (.heap c p) = readPath (.arr st.heap) (.idx c :: p) := rfl

/-- Reading further along a path below a value already read. -/
theorem readPath_cell_append (h : List GoValue) (c : Nat) (q p : List Step) (v : GoValue)
    (hc : readPath (.arr h) (.idx c :: q) = some v) :
    readPath (.arr h) (.idx c :: (q ++ p)) = readPath v p := by
  rw [← List.cons_append, readPath_append, hc]
  rfl

/-- A heap location below a value already read at `(c, q)`. -/
theorem readLoc_at (st : State) (c : Nat) (q p : List Step) (v : GoValue)
    (hc : readPath (.arr st.heap) (.idx c :: q) = some v) :
    readLoc st (.heap c (q ++ p)) = readPath v p := by
  rw [readLoc_heap_eq, readPath_cell_append _ _ _ _ _ hc]

/-- `d.f` through a heap pointer to a struct at any path. -/
theorem evalExpr_load_field_at (st : State) (d f : String) (cd : Nat) (q : List Step)
    (fs : List (String × GoValue))
    (hd : st.env.lookup d = some (.hptr cd q))
    (hc : readPath (.arr st.heap) (.idx cd :: q) = some (.strct fs)) :
    evalExpr st (.load (.fld (.deref (.var d)) f)) = fs.lookup f := by
  have hl : readLoc st (.heap cd (q ++ [.fld f])) = fs.lookup f := by
    rw [readLoc_at st cd q _ _ hc, readPath_strct]
    cases fs.lookup f <;> rfl
  simp only [evalExpr, resolvePlace, hd, Option.bind_eq_bind, Option.bind_some, Loc.push]
  exact hl

/-- `d.f[k]` through a heap pointer to a struct at any path, whose field `f`
    is an array. -/
theorem evalExpr_load_field_idx_at (st : State) (d f : String) (cd : Nat) (q : List Step)
    (fs : List (String × GoValue)) (es : List GoValue) (k : GoExpr) (n : Nat)
    (hd : st.env.lookup d = some (.hptr cd q))
    (hc : readPath (.arr st.heap) (.idx cd :: q) = some (.strct fs))
    (hf : fs.lookup f = some (.arr es)) (hk : natOperand k (evalExpr st k) = some n) :
    evalExpr st (.load (.idx (.fld (.deref (.var d)) f) k)) = nth? es n := by
  have hl : readLoc st (.heap cd (q ++ [.fld f] ++ [.idx n])) = nth? es n := by
    rw [List.append_assoc, readLoc_at st cd q _ _ hc, List.singleton_append, readPath_strct, hf]
    simp only [Option.bind_some, readPath_arr]
    cases nth? es n <;> rfl
  simp only [evalExpr, resolvePlace, hd, hk, Option.bind_eq_bind, Option.bind_some, Loc.push]
  exact hl

/-- `d.f[a:b]` through a heap pointer to a struct at any path, whose field
    `f` is an array: a heap slice of the field's path. -/
theorem evalExpr_slice_field_at (st : State) (d f : String) (cd : Nat) (q : List Step)
    (fs : List (String × GoValue)) (xs : List GoValue) (lo hi : GoExpr) (a b : Nat)
    (hd : st.env.lookup d = some (.hptr cd q))
    (hc : readPath (.arr st.heap) (.idx cd :: q) = some (.strct fs))
    (hx : fs.lookup f = some (.arr xs))
    (ha : natOperand lo (evalExpr st lo) = some a) (hb : natOperand hi (evalExpr st hi) = some b)
    (hab : a ≤ b) (hbx : b ≤ xs.length) :
    evalExpr st (.slice (.addr (.fld (.deref (.var d)) f)) lo hi)
      = some (.hslice cd (q ++ [.fld f]) a (b - a) (xs.length - a)) := by
  have hl : readLoc st (.heap cd (q ++ [.fld f])) = some (.arr xs) := by
    rw [readLoc_at st cd q _ _ hc, readPath_strct, hx]
    rfl
  simp [evalExpr, resolvePlace, hd, Loc.push, hl, Loc.toValue, ha, hb, sliceVal, hab, hbx]

/-- `&d.f1.f2` through a heap pointer to a struct at any path: a heap
    pointer two fields further along. -/
theorem evalExpr_addr_fld2_at (st : State) (d f1 f2 : String) (cd : Nat) (q : List Step)
    (fs1 fs2 : List (String × GoValue)) (v : GoValue)
    (hd : st.env.lookup d = some (.hptr cd q))
    (hc : readPath (.arr st.heap) (.idx cd :: q) = some (.strct fs1))
    (h1 : fs1.lookup f1 = some (.strct fs2)) (h2 : fs2.lookup f2 = some v) :
    evalExpr st (.addr (.fld (.fld (.deref (.var d)) f1) f2))
      = some (.hptr cd (q ++ [.fld f1, .fld f2])) := by
  have hl : readLoc st (.heap cd (q ++ [.fld f1, .fld f2])) = some v := by
    rw [readLoc_at st cd q _ _ hc, readPath_strct, h1]
    simp only [Option.bind_some, readPath_strct, h2]
    rfl
  simp [evalExpr, resolvePlace, hd, Loc.push, hl, Loc.toValue]

/-! ## Heap ranges across a change of state -/

/-- `readRange` depends on the heap only. -/
theorem readRange_of_heap_eq (st st' : State) (h : st.heap = st'.heap) (c : Nat) (q : List Step)
    (off n : Nat) : readRange st c q off n = readRange st' c q off n := by
  simp only [readRange, readLoc, h]

/-- `readRange` reads heap cell `c` and nothing else: it is kept by a write
    to another cell and by the append of a fresh one. -/
theorem readRange_cell (st st' : State) (c : Nat) (q : List Step) (off n : Nat)
    (h : nth? st.heap c = nth? st'.heap c) :
    readRange st c q off n = readRange st' c q off n := by
  simp only [readRange, readLoc, h]

/-- A part of a range that was read. -/
theorem readRange_sub (st : State) (c : Nat) (q : List Step) (off len : Nat)
    (es : List GoValue) (a n : Nat) (h : readRange st c q off len = some es)
    (ha : a + n ≤ len) :
    readRange st c q (off + a) n = some ((es.drop a).take n) := by
  obtain ⟨v0, es0, hc, hr, hl, rfl⟩ := readRange_inv h
  rw [readRange_eq st c q (off + a) n v0 es0 hc hr (by omega)]
  simp only [List.drop_take, List.drop_drop, List.take_take, Option.some.injEq]
  rw [Nat.min_eq_left (by omega)]

/-! ## Small `int`s

  Every `int` on the AES path is below 64. The `Int64` facts the evaluator
  needs about them are a finite table, checked case by case. -/

/-- The eight operator facts for `a` and `b`, as one `Bool`. -/
def i64SmallB (a b : Nat) : Bool :=
  decide (binVal .add (.i64 (Int64.ofNat a)) (.i64 (Int64.ofNat b))
      = some (.i64 (Int64.ofNat (a + b)))) &&
  (!decide (b ≤ a) || decide (binVal .sub (.i64 (Int64.ofNat a)) (.i64 (Int64.ofNat b))
      = some (.i64 (Int64.ofNat (a - b))))) &&
  decide (binVal .mul (.i64 (Int64.ofNat a)) (.i64 (Int64.ofNat b))
      = some (.i64 (Int64.ofNat (a * b)))) &&
  (!decide (0 < b) || decide (binVal .div (.i64 (Int64.ofNat a)) (.i64 (Int64.ofNat b))
      = some (.i64 (Int64.ofNat (a / b))))) &&
  (!decide (0 < b) || decide (binVal .mod (.i64 (Int64.ofNat a)) (.i64 (Int64.ofNat b))
      = some (.i64 (Int64.ofNat (a % b))))) &&
  decide (binVal .lt (.i64 (Int64.ofNat a)) (.i64 (Int64.ofNat b))
      = some (.bool (decide (a < b)))) &&
  decide (binVal .gt (.i64 (Int64.ofNat a)) (.i64 (Int64.ofNat b))
      = some (.bool (decide (a > b)))) &&
  decide (binVal .eq (.i64 (Int64.ofNat a)) (.i64 (Int64.ofNat b))
      = some (.bool (decide (a = b))))

/-- Sixteen rows of the table, `lo ≤ a < lo + 16`, all `b < 64`. One kernel
    check of the whole table peaks at 3.9 GB; a quarter of it at 1.4 GB. -/
def i64SmallR (lo : Nat) : Bool :=
  (List.range' lo 16).all fun a => (List.range 64).all fun b => i64SmallB a b

#guard i64SmallR 0
theorem i64_small_r0 : i64SmallR 0 = true := by decide +kernel
#guard i64SmallR 16
theorem i64_small_r16 : i64SmallR 16 = true := by decide +kernel
#guard i64SmallR 32
theorem i64_small_r32 : i64SmallR 32 = true := by decide +kernel
#guard i64SmallR 48
theorem i64_small_r48 : i64SmallR 48 = true := by decide +kernel

/-- One entry of the table, from its rows. -/
theorem i64SmallB_of (a b : Nat) (ha : a < 64) (hb : b < 64) : i64SmallB a b = true := by
  have row : ∀ lo, i64SmallR lo = true → lo ≤ a → a < lo + 16 → i64SmallB a b = true :=
    fun lo hR h1 h2 =>
      List.all_eq_true.mp (List.all_eq_true.mp hR a (List.mem_range'_1.mpr ⟨h1, h2⟩)) b
        (List.mem_range.mpr hb)
  by_cases h16 : a < 16
  · exact row 0 i64_small_r0 (by omega) (by omega)
  by_cases h32 : a < 32
  · exact row 16 i64_small_r16 (by omega) (by omega)
  by_cases h48 : a < 48
  · exact row 32 i64_small_r32 (by omega) (by omega)
  · exact row 48 i64_small_r48 (by omega) (by omega)

/-- `+`, `-`, `*`, `/`, `%`, `<`, `>` and `==` on two `int`s below 64. -/
theorem i64_small : ∀ a < 64, ∀ b < 64,
    binVal .add (.i64 (Int64.ofNat a)) (.i64 (Int64.ofNat b)) = some (.i64 (Int64.ofNat (a + b))) ∧
    (b ≤ a → binVal .sub (.i64 (Int64.ofNat a)) (.i64 (Int64.ofNat b))
      = some (.i64 (Int64.ofNat (a - b)))) ∧
    binVal .mul (.i64 (Int64.ofNat a)) (.i64 (Int64.ofNat b)) = some (.i64 (Int64.ofNat (a * b))) ∧
    (0 < b → binVal .div (.i64 (Int64.ofNat a)) (.i64 (Int64.ofNat b))
      = some (.i64 (Int64.ofNat (a / b)))) ∧
    (0 < b → binVal .mod (.i64 (Int64.ofNat a)) (.i64 (Int64.ofNat b))
      = some (.i64 (Int64.ofNat (a % b)))) ∧
    binVal .lt (.i64 (Int64.ofNat a)) (.i64 (Int64.ofNat b)) = some (.bool (decide (a < b))) ∧
    binVal .gt (.i64 (Int64.ofNat a)) (.i64 (Int64.ofNat b)) = some (.bool (decide (a > b))) ∧
    binVal .eq (.i64 (Int64.ofNat a)) (.i64 (Int64.ofNat b)) = some (.bool (decide (a = b))) := by
  intro a ha b hb
  have hB := i64SmallB_of a b ha hb
  simp only [i64SmallB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at hB
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hB
  exact ⟨h1, fun h => h2.resolve_left (fun hn => hn h), h3,
    fun h => h4.resolve_left (fun hn => hn h), fun h => h5.resolve_left (fun hn => hn h),
    h6, h7, h8⟩

/-- An `int` below `2^63` as a count. -/
theorem i64_small_count (a : Nat) (h : a < 2 ^ 63) : countOf (.i64 (Int64.ofNat a)) = some a := by
  simp [countOf, toInt_ofNat_of_lt a h]

/-- An `int` below 64 as a loop bound. -/
theorem i64_small_bound (a : Nat) (h : a < 64) : loopBound (.i64 (Int64.ofNat a)) = some a := by
  simp [loopBound, toInt_ofNat_of_lt a (by omega)]
  intro h'
  omega

/-! ### Checks: a struct two fields deep in a cell, and the small `int`s -/

/-- Cell 1 holds `block.blockExpanded`, a struct with a count and two
    arrays; `c` points at it. -/
def sfBxFs : List (String × GoValue) :=
  [("rounds", .i64 10), ("enc", .arr [.u32 1, .u32 2, .u32 3, .u32 4]),
    ("key", .arr [.u8 5, .u8 6, .u8 7])]

def sfBx : GoValue := .strct sfBxFs

def sfBlk : GoValue := .strct [("block", .strct [("blockExpanded", sfBx)])]

def sfQ : List Step := [.fld "block", .fld "blockExpanded"]

def sfStC : State :=
  mkSt [("c", .hptr 1 sfQ), ("b", .hptr 1 []), ("k", .i64 2)] sfStore [] [.arr [], sfBlk] []

#guard readPath (.arr sfStC.heap) (.idx 1 :: sfQ) == some sfBx
#guard evalExpr sfStC (.load (.fld (.deref (.var "c")) "rounds")) == some (.i64 10)
#guard evalExpr sfStC (.load (.idx (.fld (.deref (.var "c")) "enc") (.var "k"))) == some (.u32 3)
#guard evalExpr sfStC (.slice (.addr (.fld (.deref (.var "c")) "key")) (.var "k") (.lit 3))
  == some (.hslice 1 (sfQ ++ [.fld "key"]) 2 1 1)
#guard evalExpr sfStC (.addr (.fld (.fld (.deref (.var "b")) "block") "blockExpanded"))
  == some (.hptr 1 ([] ++ [.fld "block", .fld "blockExpanded"]))
#guard readRange sfStC 1 (sfQ ++ [.fld "enc"]) 1 3 == some [.u32 2, .u32 3, .u32 4]
#guard readRange sfStC 1 (sfQ ++ [.fld "enc"]) (1 + 1) 2
  == some (([GoValue.u32 2, .u32 3, .u32 4].drop 1).take 2)
-- A write to cell 0 leaves the range in cell 1 as it was.
#guard readRange { sfStC with heap := [.arr [.u8 9], sfBlk] } 1 (sfQ ++ [.fld "enc"]) 0 4
  == readRange sfStC 1 (sfQ ++ [.fld "enc"]) 0 4
#guard countOf (.i64 (Int64.ofNat 59)) == some 59
#guard loopBound (.i64 (Int64.ofNat 44)) == some 44

example : evalExpr sfStC (.load (.fld (.deref (.var "c")) "rounds")) = sfBxFs.lookup "rounds" :=
  evalExpr_load_field_at sfStC "c" "rounds" 1 sfQ sfBxFs rfl rfl
example : evalExpr sfStC (.load (.idx (.fld (.deref (.var "c")) "enc") (.var "k")))
    = nth? [.u32 1, .u32 2, .u32 3, .u32 4] 2 :=
  evalExpr_load_field_idx_at sfStC "c" "enc" 1 sfQ sfBxFs _ (.var "k") 2 rfl rfl rfl
    (natOperand_i64 sfStC (.var "k") 2 rfl (by omega))
example : evalExpr sfStC (.slice (.addr (.fld (.deref (.var "c")) "key")) (.var "k") (.lit 3))
    = some (.hslice 1 (sfQ ++ [.fld "key"]) 2 (3 - 2) (3 - 2)) :=
  evalExpr_slice_field_at sfStC "c" "key" 1 sfQ sfBxFs [.u8 5, .u8 6, .u8 7] (.var "k") (.lit 3)
    2 3 rfl rfl rfl (natOperand_i64 sfStC (.var "k") 2 rfl (by omega)) rfl (by omega) (by simp)
example : evalExpr sfStC (.addr (.fld (.fld (.deref (.var "b")) "block") "blockExpanded"))
    = some (.hptr 1 ([] ++ [.fld "block", .fld "blockExpanded"])) :=
  evalExpr_addr_fld2_at sfStC "b" "block" "blockExpanded" 1 [] _ _ sfBx rfl rfl rfl rfl
example : readRange { sfStC with heap := [.arr [.u8 9], sfBlk] } 1 (sfQ ++ [.fld "enc"]) 0 4
    = readRange sfStC 1 (sfQ ++ [.fld "enc"]) 0 4 :=
  readRange_cell _ _ 1 _ 0 4 rfl
example : readRange sfStC 1 (sfQ ++ [.fld "enc"]) (1 + 1) 2
    = some (([GoValue.u32 2, .u32 3, .u32 4].drop 1).take 2) :=
  readRange_sub sfStC 1 _ 1 3 _ 1 2 rfl (by omega)
example : countOf (.i64 (Int64.ofNat 59)) = some 59 := i64_small_count 59 (by omega)
example : loopBound (.i64 (Int64.ofNat 44)) = some 44 := i64_small_bound 44 (by omega)
#guard binVal .sub (.i64 (Int64.ofNat 44)) (.i64 (Int64.ofNat 4)) == some (.i64 (Int64.ofNat 40))
example : binVal .sub (.i64 (Int64.ofNat 44)) (.i64 (Int64.ofNat 4))
    = some (.i64 (Int64.ofNat (44 - 4))) :=
  (i64_small 44 (by omega) 4 (by omega)).2.1 (by omega)

end Go.Compose
