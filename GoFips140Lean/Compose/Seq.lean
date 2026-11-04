/-
  Compose/Seq.lean — straight-line statement lists: one after another, and
  one in another environment.

  `evalStmtList_append`: a list that falls through hands its state to the
  next list, as `evalStmtList` (Go/Semantics.lean) continues with the rest of
  a list after a statement that falls through.

  `straightLine_frame`: a block of local declarations and `math/bits` tuple
  assignments to them produces the same new bindings from any two states
  that agree on what the block reads, and changes nothing else. The block
  is described by two lists:

  * `R`, the expressions it reads from outside: a local (`x`), or a word
    through a pointer (`p[k]`, which lowers to `*p` indexed by `k`). The
    reads are expressions rather than names because a pointer's value is
    not shared between the two states: the operand `arg2` of `p521Mul`
    points into one frame in the evaluator checks and into a heap cell in a
    canonical run. What must agree is the word read through it.
  * `W`, the names it declares, fresh in both states.

  Every expression the block evaluates is built from `R`, names of `W`,
  constants, conversions and operators (`exprOver`), and every statement
  declares or assigns a name of `W` (`stmtOver`). A run then only ever puts
  bindings of names of `W` in front of the starting environment, and the two
  runs put the same ones (`ext` below), whatever the store, the frames, the
  heap and the package variables of either state.

  WHAT IT DOES NOT COVER. The frame lemma covers the Montgomery rows of
  P-521's `p521Mul` and `p521Square`, and nothing after them. The tail of
  those bodies (the final subtraction, nine calls to `p521CmovznzU64` and
  nine stores through `out1`) makes calls and writes through a pointer, so
  it is not a block over `R` and `W`. It is a piece of its own, proved
  directly from fresh accumulator words and any store and package variables,
  not through `straightLine_frame`.
-/
import GoFips140Lean.Go.Semantics

namespace Go.Compose

open Go

/-! ## Straight-line statements -/

/-- Not a return, a break or a loop, and not a call. -/
def stmtStraight : GoStmt → Bool
  | .ifReturn _ _ | .ret _ | .retVoid | .brk | .brkIf _
  | .forCount _ _ _ | .forRange _ _ _ _ | .call _ _ | .callTo _ _ _
  | .ifElse _ _ _ | .forCond _ _ => false
  | .varDecl _ _ | .define _ _ | .assign _ _ | .assignIdx _ _ _ | .compound _ _ _
  | .ifPanic _ _ | .store _ _ | .tuple _ _ _ | .store2 _ _ _ _ | .copyTo _ _ _
  | .varDeclHeap _ _ | .appendTo _ _ _ | .appendSpread _ _ _ | .storeN _ _
  | .defineN _ _ => true

/-- No statement is a return, a break or a loop, or makes a call.

    NECESSARY, NOT SUFFICIENT, for the frame lemma. `straightLine_frame`
    takes `blockOver R W s`, which implies this (`blockOver_straightLine`)
    and also excludes straight-line statements that write or read outside
    the block's fresh names: `store`, `store2`, `storeN`, `assignIdx`,
    `copyTo`, `appendTo` and `appendSpread` (writes through a place or a
    slice), `assign` and `compound` (updates of an existing name),
    `varDeclHeap` (a heap allocation), `ifPanic`, `defineN`, and a
    `define` whose right-hand side is `new(T)`, a package variable, `make`
    or a slice literal (an allocation or a read of the package variables,
    whose result depends on the heap or the globals). -/
def straightLine (s : List GoStmt) : Bool := s.all stmtStraight

/-! ## Running two lists in sequence -/

/-- A list that falls through hands its state to the next one. -/
theorem evalStmtList_append (st st₁ : State) (s₁ s₂ : List GoStmt) (calls : Calls)
    (h : evalStmtList st s₁ calls = .ok (st₁, .fallthrough)) :
    evalStmtList st (s₁ ++ s₂) calls = evalStmtList st₁ s₂ calls := by
  induction s₁ generalizing st with
  | nil =>
    simp only [evalStmtList, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  | cons s rest ih =>
    rw [List.cons_append]
    simp only [evalStmtList] at h ⊢
    cases hs : evalStmt st s calls with
    | error e => simp [hs, bind, Except.bind] at h
    | ok r =>
      obtain ⟨st', fl⟩ := r
      cases fl with
      | fallthrough =>
        simp only [hs, bind, Except.bind] at h ⊢
        exact ih st' h
      | returned v => simp [hs, bind, Except.bind] at h
      | broke =>
        by_cases hl : s.isLoop = true
        · simp only [hs, hl, bind, Except.bind, ite_true] at h ⊢
          exact ih st' h
        · simp [hs, hl, bind, Except.bind] at h

/-! ## Reads, declarations and blocks over them -/

/-- What a read is compared by: a local `x`, or the word `(*x)[k]`, the
    lowering of `x[k]` for a pointer to an array. Anything else is not a
    read. -/
def leafKey : GoExpr → Option (String × Option Nat)
  | .var x => some (x, none)
  | .load (.idx (.deref (.var x)) (.lit k)) => some (x, some k)
  | _ => none

/-- `e` is a read and is one of `R`. -/
def readIn (R : List GoExpr) (e : GoExpr) : Bool :=
  match leafKey e with
  | some k => R.any (fun r => decide (leafKey r = some k))
  | none => false

/-- `e` is built from the reads `R`, names of `W`, constants, conversions
    and operators. -/
def exprOver (R : List GoExpr) (W : List String) (e : GoExpr) : Bool :=
  readIn R e ||
    match e with
    | .lit _ => true
    | .boolLit _ => true
    | .var x => W.contains x
    | .conv _ a => exprOver R W a
    | .bnot a => exprOver R W a
    | .neg a => exprOver R W a
    | .bin _ l r => exprOver R W l && exprOver R W r
    | .min2 l r => exprOver R W l && exprOver R W r
    | _ => false

/-- A target of a tuple assignment: `_`, or a name of `W`. -/
def tgtOver (W : List String) : Option GoPlace → Bool
  | none => true
  | some (.var x) => W.contains x
  | some _ => false

/-- `var x T` or `x := e` for `x` in `W`, or `l1, l2 = bits.F(args)` into
    names of `W`, with every expression over `R` and `W`. -/
def stmtOver (R : List GoExpr) (W : List String) : GoStmt → Bool
  | .varDecl x _ => W.contains x
  | .define x e => W.contains x && exprOver R W e
  | .tuple [t1, t2] _ args => tgtOver W t1 && tgtOver W t2 && args.all (exprOver R W)
  | _ => false

/-- Every statement of `s` is over `R` and `W`. -/
def blockOver (R : List GoExpr) (W : List String) (s : List GoStmt) : Bool :=
  s.all (stmtOver R W)

/-- The names `s` declares, in order. -/
def declNames : List GoStmt → List String
  | [] => []
  | .varDecl x _ :: rest => x :: declNames rest
  | .define x _ :: rest => x :: declNames rest
  | _ :: rest => declNames rest

theorem stmtOver_straight {R W} : ∀ s, stmtOver R W s = true → stmtStraight s = true := by
  intro s h
  cases s <;> simp_all [stmtOver, stmtStraight]

theorem blockOver_straightLine {R W} (s : List GoStmt) (h : blockOver R W s = true) :
    straightLine s = true := by
  simp only [blockOver, List.all_eq_true] at h
  simp only [straightLine, List.all_eq_true]
  exact fun x hx => stmtOver_straight x (h x hx)

/-! ## Environments with bindings in front -/

/-- `st` with the bindings `ext` in front of its environment. -/
def extEnv (st : State) (ext : List (String × GoValue)) : State :=
  { st with env := ext ++ st.env }

theorem extEnv_nil (st : State) : extEnv st [] = st := by
  cases st; rfl

/-- Every binding of `ext` is of a name in `W`. -/
def KeysIn (W : List String) (ext : List (String × GoValue)) : Prop :=
  ∀ p ∈ ext, p.1 ∈ W

theorem lookup_eq_none_of_not_mem {l : List (String × GoValue)} {x : String}
    (h : x ∉ l.map Prod.fst) : l.lookup x = none := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨y, w⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hxy : (x == y) = false := by simp [h.1]
    simp [List.lookup, hxy, ih h.2]

theorem lookup_none_of_keysIn {W ext} (hk : KeysIn W ext) {x : String} (hx : x ∉ W) :
    ext.lookup x = none := by
  apply lookup_eq_none_of_not_mem
  intro hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  exact hx (hk p hp)

theorem lookup_append_of_none_left (ext env : List (String × GoValue)) (x : String)
    (h : ext.lookup x = none) : (ext ++ env).lookup x = env.lookup x := by
  induction ext with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨y, w⟩ := p
    by_cases hxy : x = y
    · subst hxy; simp [List.lookup] at h
    · have hb : (x == y) = false := by simp [hxy]
      simp only [List.lookup, hb] at h
      simp [List.lookup, hb, ih h]

theorem lookup_append_of_none_right (ext env : List (String × GoValue)) (x : String)
    (h : env.lookup x = none) : (ext ++ env).lookup x = ext.lookup x := by
  induction ext with
  | nil => simpa using h
  | cons p rest ih =>
    obtain ⟨y, w⟩ := p
    by_cases hxy : x = y
    · subst hxy; simp [List.lookup]
    · have hb : (x == y) = false := by simp [hxy]
      simp [List.lookup, hb, ih]

theorem updVar_eq_none (env : List (String × GoValue)) (x : String) (f : GoValue → Option GoValue)
    (h : env.lookup x = none) : updVar env x f = none := by
  induction env with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨y, w⟩ := p
    by_cases hxy : x = y
    · subst hxy; simp [List.lookup] at h
    · have hb : (x == y) = false := by simp [hxy]
      have hb' : (y == x) = false := by simp; exact fun e => hxy e.symm
      simp only [List.lookup, hb] at h
      simp [updVar, hb', ih h]

theorem updVar_append (ext env : List (String × GoValue)) (x : String) (f : GoValue → Option GoValue)
    (h : env.lookup x = none) :
    updVar (ext ++ env) x f = (updVar ext x f).map (· ++ env) := by
  induction ext with
  | nil => simp [updVar_eq_none env x f h, updVar]
  | cons p rest ih =>
    obtain ⟨y, w⟩ := p
    by_cases hyx : y = x
    · subst hyx
      simp only [List.cons_append, updVar, beq_self_eq_true, ite_true]
      cases f w <;> simp
    · have hb : (y == x) = false := by simp [hyx]
      simp only [List.cons_append, updVar, hb, Bool.false_eq_true, ite_false, ih]
      cases updVar rest x f <;> simp

theorem updVar_keys (l : List (String × GoValue)) (x : String) (f : GoValue → Option GoValue)
    (l' : List (String × GoValue)) (h : updVar l x f = some l') :
    l'.map Prod.fst = l.map Prod.fst := by
  induction l generalizing l' with
  | nil => simp [updVar] at h
  | cons p rest ih =>
    obtain ⟨y, w⟩ := p
    by_cases hyx : y = x
    · subst hyx
      simp only [updVar, beq_self_eq_true, ite_true] at h
      cases hf : f w with
      | none => simp [hf] at h
      | some w' => simp only [hf, Option.map_some, Option.some.injEq] at h; subst h; rfl
    · have hb : (y == x) = false := by simp [hyx]
      simp only [updVar, hb, Bool.false_eq_true, ite_false] at h
      cases hu : updVar rest x f with
      | none => simp [hu] at h
      | some t =>
        simp only [hu, Option.map_some, Option.some.injEq] at h; subst h
        simp [ih t hu]

theorem keysIn_of_map_eq {W : List String} {l l' : List (String × GoValue)}
    (h : l'.map Prod.fst = l.map Prod.fst) (hk : KeysIn W l) : KeysIn W l' := by
  intro p hp
  have : p.1 ∈ l.map Prod.fst := h ▸ List.mem_map_of_mem hp
  obtain ⟨q, hq, he⟩ := List.mem_map.mp this
  exact he ▸ hk q hq

/-! ## Expressions over the reads -/

theorem leafKey_eq_some {e : GoExpr} {k : String × Option Nat} (h : leafKey e = some k) :
    (k.2 = none ∧ e = .var k.1) ∨
      (∃ n, k.2 = some n ∧ e = .load (.idx (.deref (.var k.1)) (.lit n))) := by
  unfold leafKey at h
  split at h
  · cases h; simp
  · cases h; simp
  · cases h

theorem leafKey_inj {e f : GoExpr} {k : String × Option Nat}
    (he : leafKey e = some k) (hf : leafKey f = some k) : e = f := by
  rcases leafKey_eq_some he with ⟨h1, rfl⟩ | ⟨n, h1, rfl⟩ <;>
    rcases leafKey_eq_some hf with ⟨h2, rfl⟩ | ⟨m, h2, rfl⟩ <;> simp_all

theorem mem_of_readIn {R : List GoExpr} {e : GoExpr} (h : readIn R e = true) : e ∈ R := by
  unfold readIn at h
  split at h
  · rename_i k hk
    obtain ⟨r, hr, hrk⟩ := List.any_eq_true.mp h
    have := leafKey_inj (of_decide_eq_true hrk) hk
    exact this ▸ hr
  · simp at h

/-- Two states that agree on the reads `R` and on the names of `W` agree on
    every expression over `R` and `W`. -/
theorem evalExpr_over {R : List GoExpr} {W : List String} {σ σ' : State}
    (hR : ∀ r ∈ R, evalExpr σ r = evalExpr σ' r)
    (hW : ∀ x ∈ W, σ.env.lookup x = σ'.env.lookup x) :
    ∀ e, exprOver R W e = true → evalExpr σ e = evalExpr σ' e
  | .lit _, _ => rfl
  | .boolLit _, _ => rfl
  | .var x, h => by
      simp only [exprOver, Bool.or_eq_true] at h
      rcases h with h | h
      · exact hR _ (mem_of_readIn h)
      · exact hW x (by simpa using h)
  | .conv t a, h => by
      have ha : exprOver R W a = true := by simpa [exprOver, readIn, leafKey] using h
      simp only [evalExpr, evalExpr_over hR hW a ha]
  | .bnot a, h => by
      have ha : exprOver R W a = true := by simpa [exprOver, readIn, leafKey] using h
      simp only [evalExpr, evalExpr_over hR hW a ha]
  | .neg a, h => by
      have ha : exprOver R W a = true := by simpa [exprOver, readIn, leafKey] using h
      simp only [evalExpr, evalExpr_over hR hW a ha]
  | .bin op l r, h => by
      have h' : exprOver R W l = true ∧ exprOver R W r = true := by
        simpa [exprOver, readIn, leafKey] using h
      simp only [evalExpr, evalExpr_over hR hW l h'.1, evalExpr_over hR hW r h'.2]
  | .min2 l r, h => by
      have h' : exprOver R W l = true ∧ exprOver R W r = true := by
        simpa [exprOver, readIn, leafKey] using h
      simp only [evalExpr, evalExpr_over hR hW l h'.1, evalExpr_over hR hW r h'.2]
  | .index _ _, h | .len _, h | .addr _, h | .load _, h
  | .newObj _, h | .strctLit _, h | .global _, h | .slice _ _ _, h
  | .cap _, h | .makeSlice _ _, h | .errNew _, h | .errNil, h
  | .convPtr _ _, h | .sliceLit _ _, h =>
      hR _ (mem_of_readIn (by simpa [exprOver] using h))

/-- An expression over `R` and `W` is a whole right-hand side that changes
    nothing. -/
theorem evalRhs_of_exprOver {R : List GoExpr} {W : List String} (σ : State) (e : GoExpr)
    (h : exprOver R W e = true) : evalRhs σ e = (evalExpr σ e).map (fun v => (v, σ)) := by
  cases e <;> first | rfl | simp [exprOver, readIn, leafKey] at h

/-- The `math/bits` arguments, in two states that agree on each. -/
theorem u64Args_congr {σ σ' : State} :
    ∀ args : List GoExpr, (∀ a ∈ args, evalExpr σ a = evalExpr σ' a) →
      u64Args σ args = u64Args σ' args
  | [], _ => rfl
  | a :: as, h => by
      have ha := h a (List.mem_cons_self ..)
      have has := u64Args_congr as (fun b hb => h b (List.mem_cons_of_mem _ hb))
      simp only [u64Args, u64Arg, ha, has]

/-! ## Reads in an environment with bindings in front -/

/-- A local not bound by `ext` reads as before. -/
theorem evalExpr_var_extEnv (st : State) (ext : List (String × GoValue)) (x : String)
    (h : ext.lookup x = none) :
    evalExpr (extEnv st ext) (.var x) = evalExpr st (.var x) := by
  simp only [evalExpr, extEnv]
  exact lookup_append_of_none_left ext st.env x h

/-- A word read through a pointer not bound by `ext` reads as before, if the
    pointer does not point at a variable `ext` binds in the current frame. -/
theorem evalExpr_load_extEnv (st : State) (ext : List (String × GoValue)) (x : String) (k : Nat)
    (h : ext.lookup x = none)
    (hp : ∀ q : Ptr, st.env.lookup x = some (.ptr q) → q.frame = st.frames.length →
      ext.lookup q.var = none) :
    evalExpr (extEnv st ext) (.load (.idx (.deref (.var x)) (.lit k))) =
      evalExpr st (.load (.idx (.deref (.var x)) (.lit k))) := by
  have hx : (ext ++ st.env).lookup x = st.env.lookup x := lookup_append_of_none_left ext st.env x h
  by_cases hk : k < 2 ^ 64
  · cases hv : st.env.lookup x with
    | none => simp [evalExpr, resolvePlace, extEnv, hx, hv]
    | some v =>
      cases v
      case ptr q =>
        by_cases hf : q.frame = st.frames.length
        · simp [evalExpr, resolvePlace, natOperand, litLike, extEnv, hx, hv, hk, Loc.push,
            readLoc, readPtr, frameEnv, hf, lookup_append_of_none_left ext st.env q.var (hp q hv hf)]
        · simp [evalExpr, resolvePlace, natOperand, litLike, extEnv, hx, hv, hk, Loc.push,
            readLoc, readPtr, frameEnv, hf]
      all_goals simp [evalExpr, resolvePlace, natOperand, litLike, extEnv, hx, hv, hk, Loc.push,
        readLoc]
  · simp [evalExpr, resolvePlace, natOperand, litLike, extEnv, hx, hk]

/-! ## The three statements, unfolded -/

/-- What a tuple target does to the current frame's environment. -/
def tgtEnv (env : List (String × GoValue)) : Option GoPlace → GoValue →
    Option (List (String × GoValue))
  | none, _ => some env
  | some (.var x), v => updVar env x (fun w => writePath w [] v)
  | some _, _ => none

theorem tgt_resolve_write {W : List String} (σ : State) :
    ∀ t : Option GoPlace, tgtOver W t = true →
      ∃ q, (∀ ts, resolveTargets σ (t :: ts) = (resolveTargets σ ts).map (q :: ·)) ∧
        ∀ σ1 : State, σ1.frames = σ.frames → ∀ v,
          writeTarget σ1 q v = (tgtEnv σ1.env t v).map (fun env => { σ1 with env := env })
  | none, _ => by
    refine ⟨none, fun ts => ?_, fun σ1 _ v => ?_⟩
    · simp only [resolveTargets]; cases resolveTargets σ ts <;> rfl
    · cases σ1; rfl
  | some (.var x), _ => by
    refine ⟨some (.frame ⟨σ.frames.length, x, []⟩), fun ts => ?_, fun σ1 hf v => ?_⟩
    · simp only [resolveTargets, resolvePlace]; cases resolveTargets σ ts <;> rfl
    · simp only [writeTarget, writeLoc, writePtr, hf, ite_true, tgtEnv]
      cases updVar σ1.env x (fun w => writePath w [] v) <;> rfl
  | some (.idx _ _), h | some (.fld _ _), h | some (.deref _), h | some (.sliceIdx _ _), h => by
    simp [tgtOver] at h

theorem tgtEnv_append {W : List String} (ext env : List (String × GoValue)) (v : GoValue)
    (hfresh : ∀ x ∈ W, env.lookup x = none) :
    ∀ t : Option GoPlace, tgtOver W t = true →
      tgtEnv (ext ++ env) t v = (tgtEnv ext t v).map (· ++ env)
  | none, _ => rfl
  | some (.var x), h => by
    have hx : x ∈ W := by simpa [tgtOver] using h
    simp only [tgtEnv]
    exact updVar_append ext env x _ (hfresh x hx)
  | some (.idx _ _), h | some (.fld _ _), h | some (.deref _), h | some (.sliceIdx _ _), h => by
    simp [tgtOver] at h

theorem tgtEnv_keys (ext ext' : List (String × GoValue)) (v : GoValue) :
    ∀ t : Option GoPlace, tgtEnv ext t v = some ext' → ext'.map Prod.fst = ext.map Prod.fst
  | none, h => by simp only [tgtEnv, Option.some.injEq] at h; rw [h]
  | some (.var x), h => updVar_keys ext x _ ext' h
  | some (.idx _ _), h | some (.fld _ _), h | some (.deref _), h | some (.sliceIdx _ _), h => by
    simp [tgtEnv] at h

theorem varDecl_eq (σ : State) (x : String) (t : GoType) (calls : Calls) :
    evalStmt σ (.varDecl x t) calls =
      match zeroVal t with
      | none => .error .typeError
      | some v => .ok ({ σ with env := (x, v) :: σ.env }, .fallthrough) := by
  simp only [evalStmt]
  cases zeroVal t <;> rfl

theorem define_eq {R : List GoExpr} {W : List String} (σ : State) (x : String) (e : GoExpr)
    (he : exprOver R W e = true) (calls : Calls) :
    evalStmt σ (.define x e) calls =
      match evalExpr σ e with
      | none => .error .typeError
      | some v => if v.hasPtr then .error .typeError
                  else .ok ({ σ with env := (x, v) :: σ.env }, .fallthrough) := by
  simp only [evalStmt, evalRhs_of_exprOver σ e he]
  cases evalExpr σ e with
  | none => rfl
  | some v =>
    simp only [Option.map_some, reqVal, reqNoPtr, bind, Except.bind]
    by_cases hp : v.hasPtr = true <;> simp [hp]

theorem tuple_eq {W : List String} (σ : State) (t1 t2 : Option GoPlace) (b : Builtin)
    (args : List GoExpr) (h1 : tgtOver W t1 = true) (h2 : tgtOver W t2 = true) (calls : Calls) :
    evalStmt σ (.tuple [t1, t2] b args) calls =
      match (u64Args σ args).bind (applyBuiltin b) with
      | none => .error .typeError
      | some r =>
        match tgtEnv σ.env t1 (.u64 r.1) with
        | none => .error .typeError
        | some e1 =>
          match tgtEnv e1 t2 (.u64 r.2) with
          | none => .error .typeError
          | some e2 => .ok ({ σ with env := e2 }, .fallthrough) := by
  obtain ⟨q1, hr1, hw1⟩ := tgt_resolve_write σ t1 h1
  obtain ⟨q2, hr2, hw2⟩ := tgt_resolve_write σ t2 h2
  have hres : resolveTargets σ [t1, t2] = some [q1, q2] := by
    rw [hr1, hr2]; rfl
  simp only [evalStmt, hres]
  cases u64Args σ args with
  | none => rfl
  | some vs =>
    simp only [reqVal, bind, Except.bind, Option.bind]
    cases applyBuiltin b vs with
    | none => rfl
    | some r =>
      simp only [hw1 σ rfl]
      cases tgtEnv σ.env t1 (.u64 r.1) with
      | none => rfl
      | some e1 =>
        simp only [Option.map_some]
        rw [hw2 { σ with env := e1 } rfl]
        cases tgtEnv e1 t2 (.u64 r.2) <;> rfl

/-! ## The frame lemma -/

/-- The runs from `extEnv st ext` and `extEnv st' ext` both fall through
    having put the same bindings `ext'`, of names of `W`, in front of the
    starting environments, or both stop with the same panic. -/
def Sim (W : List String) (st st' : State) (r r' : Except GoPanic (State × Flow)) : Prop :=
  (∃ ext', KeysIn W ext' ∧ r = .ok (extEnv st ext', .fallthrough) ∧
      r' = .ok (extEnv st' ext', .fallthrough)) ∨
    (∃ e, r = .error e ∧ r' = .error e)

theorem keysIn_cons {W : List String} {ext : List (String × GoValue)} {x : String} {v : GoValue}
    (hx : x ∈ W) (hk : KeysIn W ext) : KeysIn W ((x, v) :: ext) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hx
  · exact hk p hp

/-- One statement over `R` and `W`, from two states that agree on `R`. -/
theorem evalStmt_over {R : List GoExpr} {W : List String} {st st' : State}
    (hst : ∀ x ∈ W, st.env.lookup x = none) (hst' : ∀ x ∈ W, st'.env.lookup x = none)
    (hR : ∀ ext, KeysIn W ext → ∀ r ∈ R, evalExpr (extEnv st ext) r = evalExpr (extEnv st' ext) r)
    (s : GoStmt) (hs : stmtOver R W s = true) (ext : List (String × GoValue))
    (hext : KeysIn W ext) (calls calls' : Calls) :
    Sim W st st' (evalStmt (extEnv st ext) s calls) (evalStmt (extEnv st' ext) s calls') := by
  have hW : ∀ x ∈ W, (extEnv st ext).env.lookup x = (extEnv st' ext).env.lookup x := by
    intro x hx
    simp only [extEnv]
    rw [lookup_append_of_none_right _ _ _ (hst x hx), lookup_append_of_none_right _ _ _ (hst' x hx)]
  have hE := evalExpr_over (hR ext hext) hW
  match s, hs with
  | .varDecl x t, hs =>
    have hx : x ∈ W := by simpa [stmtOver] using hs
    rw [varDecl_eq, varDecl_eq]
    cases zeroVal t with
    | none => exact Or.inr ⟨_, rfl, rfl⟩
    | some v => exact Or.inl ⟨(x, v) :: ext, keysIn_cons hx hext, rfl, rfl⟩
  | .define x e, hs =>
    have h' : x ∈ W ∧ exprOver R W e = true := by simpa [stmtOver] using hs
    rw [define_eq _ x e h'.2, define_eq _ x e h'.2, hE e h'.2]
    cases evalExpr (extEnv st' ext) e with
    | none => exact Or.inr ⟨_, rfl, rfl⟩
    | some v =>
      by_cases hp : v.hasPtr = true
      · simp only [hp, ite_true]; exact Or.inr ⟨_, rfl, rfl⟩
      · simp only [hp, Bool.false_eq_true, ite_false]
        exact Or.inl ⟨(x, v) :: ext, keysIn_cons h'.1 hext, rfl, rfl⟩
  | .tuple [t1, t2] b args, hs =>
    have h' : (tgtOver W t1 = true ∧ tgtOver W t2 = true) ∧ ∀ a ∈ args, exprOver R W a = true := by
      simpa [stmtOver] using hs
    rw [tuple_eq _ t1 t2 b args h'.1.1 h'.1.2, tuple_eq _ t1 t2 b args h'.1.1 h'.1.2,
      u64Args_congr args (fun a ha => hE a (h'.2 a ha))]
    cases (u64Args (extEnv st' ext) args).bind (applyBuiltin b) with
    | none => exact Or.inr ⟨_, rfl, rfl⟩
    | some r =>
      simp only [extEnv, tgtEnv_append ext _ _ hst t1 h'.1.1, tgtEnv_append ext _ _ hst' t1 h'.1.1]
      cases h1 : tgtEnv ext t1 (.u64 r.1) with
      | none => exact Or.inr ⟨_, rfl, rfl⟩
      | some e1 =>
        simp only [Option.map_some, tgtEnv_append e1 _ _ hst t2 h'.1.2,
          tgtEnv_append e1 _ _ hst' t2 h'.1.2]
        cases h2 : tgtEnv e1 t2 (.u64 r.2) with
        | none => exact Or.inr ⟨_, rfl, rfl⟩
        | some e2 =>
          have hk : KeysIn W e2 :=
            keysIn_of_map_eq ((tgtEnv_keys _ _ _ t2 h2).trans (tgtEnv_keys _ _ _ t1 h1)) hext
          exact Or.inl ⟨e2, hk, rfl, rfl⟩
  | .assign _ _, h | .assignIdx _ _ _, h | .compound _ _ _, h
  | .ifReturn _ _, h | .ifPanic _ _, h | .forCount _ _ _, h | .ret _, h | .retVoid, h
  | .store _ _, h | .call _ _, h | .callTo _ _ _, h | .brk, h | .brkIf _, h
  | .forRange _ _ _ _, h | .store2 _ _ _ _, h | .copyTo _ _ _, h | .varDeclHeap _ _, h
  | .ifElse _ _ _, h | .forCond _ _, h
  | .appendTo _ _ _, h | .appendSpread _ _ _, h | .storeN _ _, h | .defineN _ _, h
  | .tuple [] _ _, h | .tuple [_] _ _, h | .tuple (_ :: _ :: _ :: _) _ _, h =>
    simp [stmtOver] at h

/-- A block over `R` and `W`, from two states that agree on `R`. -/
theorem evalStmtList_over {R : List GoExpr} {W : List String} {st st' : State}
    (hst : ∀ x ∈ W, st.env.lookup x = none) (hst' : ∀ x ∈ W, st'.env.lookup x = none)
    (hR : ∀ ext, KeysIn W ext → ∀ r ∈ R, evalExpr (extEnv st ext) r = evalExpr (extEnv st' ext) r)
    (calls calls' : Calls) :
    ∀ (s : List GoStmt), blockOver R W s = true → ∀ ext, KeysIn W ext →
      Sim W st st' (evalStmtList (extEnv st ext) s calls) (evalStmtList (extEnv st' ext) s calls')
  | [], _, ext, hext => Or.inl ⟨ext, hext, rfl, rfl⟩
  | s :: rest, hs, ext, hext => by
    simp only [blockOver, List.all_cons, Bool.and_eq_true] at hs
    simp only [evalStmtList]
    rcases evalStmt_over hst hst' hR s hs.1 ext hext calls calls' with
      ⟨ext', hk, h1, h2⟩ | ⟨e, h1, h2⟩
    · simp only [h1, h2, bind, Except.bind]
      exact evalStmtList_over hst hst' hR calls calls' rest hs.2 ext' hk
    · simp only [h1, h2, bind, Except.bind]
      exact Or.inr ⟨e, rfl, rfl⟩

/-- **The frame lemma.** A block over the reads `R` and the fresh names `W`
    (`blockOver`, so a straight line: `blockOver_straightLine`), run from
    `st` and from `st'`, where the two agree on every read of `R` whatever
    bindings of names of `W` stand in front, and neither binds a name of
    `W`. If the run from `st` ends in `σ`, then it fell through, `σ` is `st`
    with some bindings `ext` of names of `W` in front of its environment and
    nothing else changed (store, frames, heap and package variables
    included), and the run from `st'` falls through with the same bindings
    in front of `st'`'s environment. `st'` is any state: its store, frames,
    heap and package variables are unconstrained, and the calls may differ,
    since a block over `R` and `W` makes none. -/
theorem straightLine_frame (R : List GoExpr) (W : List String) (s : List GoStmt)
    (hs : blockOver R W s = true) (st st' : State) (calls calls' : Calls)
    (hst : ∀ x ∈ W, st.env.lookup x = none) (hst' : ∀ x ∈ W, st'.env.lookup x = none)
    (hR : ∀ ext, KeysIn W ext → ∀ r ∈ R, evalExpr (extEnv st ext) r = evalExpr (extEnv st' ext) r)
    {σ : State} {fl : Flow} (h : evalStmtList st s calls = .ok (σ, fl)) :
    ∃ ext, KeysIn W ext ∧ σ = extEnv st ext ∧ fl = .fallthrough ∧
      evalStmtList st' s calls' = .ok (extEnv st' ext, .fallthrough) := by
  have hsim := evalStmtList_over hst hst' hR calls calls' s hs [] (fun _ h => by simp at h)
  rw [extEnv_nil, extEnv_nil] at hsim
  rcases hsim with ⟨ext, hk, h1, h2⟩ | ⟨e, h1, h2⟩
  · rw [h1] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨ext, hk, h.1.symm, h.2.symm, h2⟩
  · rw [h1] at h; cases h

end Go.Compose
