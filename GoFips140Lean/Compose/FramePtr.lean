/-
  Compose/FramePtr.lean — loads and stores through a pointer into a caller's
  frame, across calls; the range loop over a slice of slices.

  A struct local whose address is passed to a call stays in its function's
  frame: `&y` is `.ptr ⟨k, "y", []⟩`, `k` the frame's absolute number.
  `readPtr`/`writePtr` use the environment when `k` is the current frame's
  number and `frames[k]` otherwise, and `invoke` pushes the caller's
  environment onto the frames and pops it back. So a callee's store through
  `&y`, at any depth, lands in `frames[k]` and is back in the caller's
  environment when the call returns.

  * `ptrLoc`: the location a pointer value names (`.ptr` a frame location,
    `.hptr` a heap one), so one lemma covers `&x` and `&table[j]`.
  * Frame locations over a state in normal form: below the current frame
    (`readLoc_frame_below`, `writeLoc_frame_below`: `nth?`/`setNth?` on the
    frames) and the current one (`readLoc_frame_cur`, `writeLoc_frame_cur`:
    the environment). `frameEnv`'s test `k = frames.length` is stuck for a
    symbolic frame list, so a local of the running function is read through
    `rd_local_fld` and written through `store_local_fld_S`.
  * `invoke_F`/`invoke_SF`: a call whose callee changes the frames below it,
    the environment it returns to and the heap; `call_SF`, `callTo_fresh_SF`
    the statement forms.
  * Through any pointer: `x.f` read (`evalExpr_load_fld_ptr`), `x.f = e`
    (`store_fld_ptr`), `*x = e` (`store_deref_ptr`).
  * The range loop with a value variable: `iterate` of `rangeStep`, a
    verbatim copy of the evaluator's step (`forRange_iterate`); over a heap
    slice of all of a cell of slice headers, header `j` read from the cell
    (`rangeStep_hslice`), and the loop through an indexed invariant
    (`forRange_hslice_idx`).

  `FramePtrTest` runs a two-function program (`outer` declares `y` and calls
  `inner(&y)`, which writes `y.f`) and a range loop calling a function with
  `&y` once per header, by `#guard` and by the lemmas.
-/
import GoFips140Lean.Compose.StateForm
import GoFips140Lean.Compose.Reloc
import GoFips140Lean.Compose.LoopBreak

namespace Go.Compose

open Go

/-! ## The location of a pointer value -/

/-- The location a pointer value names: `.ptr p` a frame location, `.hptr c q`
    a heap one; any other value none. -/
def ptrLoc : GoValue → Option Loc
  | .ptr p => some (.frame p)
  | .hptr c q => some (.heap c q)
  | _ => none

theorem ptrLoc_toValue (l : Loc) : ptrLoc l.toValue = some l := by
  cases l <;> rfl

/-- `*x` for `x` bound to a pointer value. -/
theorem resolvePlace_deref_var (st : State) (x : String) (pv : GoValue) (l : Loc)
    (hx : st.env.lookup x = some pv) (hl : ptrLoc pv = some l) :
    resolvePlace st (.deref (.var x)) = some l := by
  cases pv <;> simp_all [ptrLoc, resolvePlace, evalExpr]

/-- `p.f`: the location of `p`, one field further. -/
theorem resolvePlace_fld (st : State) (p : GoPlace) (f : String) :
    resolvePlace st (.fld p f) = (resolvePlace st p).bind fun q => some (q.push (.fld f)) := by
  simp only [resolvePlace, Option.bind_eq_bind]

/-- Reading one step further along a location. -/
theorem readLoc_push (st : State) (l : Loc) (s : Step) :
    readLoc st (l.push s) = (readLoc st l).bind fun v => readPath v [s] := by
  cases l <;> simp [readLoc, readPtr, Loc.push, readPath_append, Option.bind_assoc]

/-! ## Frame locations in the normal form -/

/-- A frame location below the current frame. -/
theorem readLoc_frame_below (e : List (String × GoValue)) (s : Store)
    (fs : List (List (String × GoValue))) (hp : List GoValue) (g : List (String × Nat))
    (p : Ptr) (hk : p.frame < fs.length) :
    readLoc (mkSt e s fs hp g) (.frame p)
      = (nth? fs p.frame).bind (fun fr => (fr.lookup p.var).bind (readPath · p.path)) := by
  have : p.frame ≠ fs.length := by omega
  simp [readLoc, readPtr, frameEnv, mkSt, this]

/-- A write to a frame location below the current frame: the frames change,
    the environment does not. -/
theorem writeLoc_frame_below (e : List (String × GoValue)) (s : Store)
    (fs fs' : List (List (String × GoValue))) (hp : List GoValue) (g : List (String × Nat))
    (p : Ptr) (v : GoValue) (fr fr' : List (String × GoValue))
    (hk : p.frame < fs.length) (h1 : nth? fs p.frame = some fr)
    (h2 : updVar fr p.var (fun w => writePath w p.path v) = some fr')
    (h3 : setNth? fs p.frame fr' = some fs') :
    writeLoc (mkSt e s fs hp g) (.frame p) v = some (mkSt e s fs' hp g) := by
  have : p.frame ≠ fs.length := by omega
  simp [writeLoc, writePtr, mkSt, this, h1, h2, h3]

/-- A location in the current frame: the environment. -/
theorem readLoc_frame_cur (e : List (String × GoValue)) (s : Store)
    (fs : List (List (String × GoValue))) (hp : List GoValue) (g : List (String × Nat))
    (p : Ptr) (hk : p.frame = fs.length) :
    readLoc (mkSt e s fs hp g) (.frame p) = (e.lookup p.var).bind (readPath · p.path) := by
  simp [readLoc, readPtr, frameEnv, mkSt, hk]

/-- A write to a location in the current frame: the environment changes. -/
theorem writeLoc_frame_cur (e e' : List (String × GoValue)) (s : Store)
    (fs : List (List (String × GoValue))) (hp : List GoValue) (g : List (String × Nat))
    (p : Ptr) (v : GoValue) (hk : p.frame = fs.length)
    (h : updVar e p.var (fun w => writePath w p.path v) = some e') :
    writeLoc (mkSt e s fs hp g) (.frame p) v = some (mkSt e' s fs hp g) := by
  simp [writeLoc, writePtr, mkSt, hk, h]

/-- `x.f` for `x` a local of the running function. -/
theorem rd_local_fld (e : List (String × GoValue)) (s : Store)
    (fs : List (List (String × GoValue))) (hp : List GoValue) (g : List (String × Nat))
    (x f : String) :
    evalExpr (mkSt e s fs hp g) (.load (.fld (.var x) f))
      = (e.lookup x).bind fun v => readPath v [.fld f] := by
  simp [evalExpr, resolvePlace, readLoc, readPtr, frameEnv, mkSt, Loc.push]

/-- `x.f = ex` for `x` a local of the running function. -/
theorem store_local_fld_S (e e' : List (String × GoValue)) (s : Store)
    (fs : List (List (String × GoValue))) (hp : List GoValue) (g : List (String × Nat))
    (x f : String) (ex : GoExpr) (v : GoValue) (calls : Calls) (fuel : Nat)
    (hv : evalExpr (mkSt e s fs hp g) ex = some v) (hn : v.hasPtr = false)
    (hu : updVar e x (fun w => writePath w [.fld f] v) = some e') :
    evalStmt (mkSt e s fs hp g) (.store (.fld (.var x) f) ex) calls fuel
      = .ok (mkSt e' s fs hp g, .fallthrough) :=
  store_eq (mkSt e s fs hp g) (mkSt e' s fs hp g) _ ex v (.frame ⟨fs.length, x, [.fld f]⟩) calls
    fuel hv hn rfl (writeLoc_frame_cur e e' s fs hp g ⟨fs.length, x, [.fld f]⟩ v rfl hu)

/-- `l >> n` for a constant `n`. -/
theorem rd_shr_lit (st : State) (l : GoExpr) (n : Nat) (hn : n < 2 ^ 64) :
    evalExpr st (.bin .shr l (.lit n)) = (evalExpr st l).bind fun a => shrVal a n := by
  simp [evalExpr, natOperand, litLike, hn]

/-- `l << n` for a constant `n`. -/
theorem rd_shl_lit (st : State) (l : GoExpr) (n : Nat) (hn : n < 2 ^ 64) :
    evalExpr st (.bin .shl l (.lit n)) = (evalExpr st l).bind fun a => shlVal a n := by
  simp [evalExpr, natOperand, litLike, hn]

/-- `updVar` on an environment binding `x` after a prefix that does not. -/
theorem updVar_append_cons (pre rest : List (String × GoValue)) (x : String)
    (w w' : GoValue) (f : GoValue → Option GoValue) (hpre : pre.lookup x = none)
    (hf : f w = some w') :
    updVar (pre ++ (x, w) :: rest) x f = some (pre ++ (x, w') :: rest) := by
  induction pre with
  | nil => simp [updVar, hf]
  | cons q pre ih =>
    obtain ⟨y, u⟩ := q
    cases hxy : (x == y) with
    | true => simp [List.lookup, hxy] at hpre
    | false =>
      have hpre' : pre.lookup x = none := by simpa [List.lookup, hxy] using hpre
      have hy : (y == x) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq] at hxy ⊢; exact fun h => hxy h.symm
      simp [updVar, hy, ih hpre']

/-! ## Calls whose callee changes the caller's frames -/

/-- A call whose body ends with the frames below it changed (`fs'`), the
    caller's environment changed (`env'`, written through a pointer into the
    caller's frame) and the heap changed. -/
theorem invoke_F (prog : Program) (calls : Calls) (f : String) (fn : GoFunc)
    (args : List GoValue) (st : State) (v : Option GoValue)
    (env e' : List (String × GoValue)) (fs' : List (List (String × GoValue)))
    (env' : List (String × GoValue)) (hp' : List GoValue) (hf : prog.lookup f = some fn)
    (hd : (allDistinct (fn.params.map Prod.fst) && addrShadowFree (fn.params.map Prod.fst) fn.body)
      = true)
    (he : bindParams (fn.params.map Prod.fst) args = some env)
    (hb : evalStmts (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals) fn.body calls
      = .ok (mkSt e' st.store (fs' ++ [env']) hp' st.globals, v))
    (_hl : fs'.length = st.frames.length) :
    invoke prog calls f args st = .ok (v, mkSt env' st.store fs' hp' st.globals) := by
  simp only [Bool.and_eq_true] at hd
  have hb' : evalStmts { st with env := env, frames := st.frames ++ [st.env] } fn.body calls
      = .ok (mkSt e' st.store (fs' ++ [env']) hp' st.globals, v) := hb
  simp [invoke, hf, reqVal, hd.1, hd.2, he, hb', mkSt, unsnoc?_append_singleton, bind, Except.bind]

/-- `invoke_F` from a state in normal form. -/
theorem invoke_SF (prog : Program) (calls : Calls) (f : String) (fn : GoFunc)
    (args : List GoValue) (e : List (String × GoValue)) (s : Store)
    (fs : List (List (String × GoValue))) (hp : List GoValue) (g : List (String × Nat))
    (v : Option GoValue) (env e' : List (String × GoValue))
    (fs' : List (List (String × GoValue))) (env' : List (String × GoValue)) (hp' : List GoValue)
    (hf : prog.lookup f = some fn)
    (hd : (allDistinct (fn.params.map Prod.fst) && addrShadowFree (fn.params.map Prod.fst) fn.body)
      = true)
    (he : bindParams (fn.params.map Prod.fst) args = some env)
    (hb : evalStmts (mkSt env s (fs ++ [e]) hp g) fn.body calls
      = .ok (mkSt e' s (fs' ++ [env']) hp' g, v))
    (hl : fs'.length = fs.length) :
    invoke prog calls f args (mkSt e s fs hp g) = .ok (v, mkSt env' s fs' hp' g) :=
  invoke_F prog calls f fn args (mkSt e s fs hp g) v env e' fs' env' hp' hf hd he hb hl

/-- `f(args)`, the callee changing the environment, the frames and the heap. -/
theorem call_SF (e e' : List (String × GoValue)) (s : Store)
    (fs fs' : List (List (String × GoValue))) (hp hp' : List GoValue) (g : List (String × Nat))
    (f : String) (args : List GoExpr) (vs : List GoValue) (r : Option GoValue)
    (calls : Calls) (fuel : Nat)
    (ha : evalArgs (mkSt e s fs hp g) args = some vs)
    (hc : calls f vs (mkSt e s fs hp g) = .ok (r, mkSt e' s fs' hp' g)) :
    evalStmt (mkSt e s fs hp g) (.call f args) calls fuel
      = .ok (mkSt e' s fs' hp' g, .fallthrough) :=
  call_eq (mkSt e s fs hp g) (mkSt e' s fs' hp' g) f args vs r calls fuel ha hc

/-- `x = f(args)` with `x` a fresh local, the callee changing the
    environment, the frames and the heap. -/
theorem callTo_fresh_SF (e e' : List (String × GoValue)) (s : Store)
    (fs fs' : List (List (String × GoValue))) (hp hp' : List GoValue) (g : List (String × Nat))
    (x f : String) (args : List GoExpr) (vs : List GoValue) (v : GoValue)
    (calls : Calls) (fuel : Nat)
    (ha : evalArgs (mkSt e s fs hp g) args = some vs)
    (hc : calls f vs (mkSt e s fs hp g) = .ok (some v, mkSt e' s fs' hp' g))
    (hx : e'.lookup x = none) (hr : v.ptrsBelow fs'.length = true) :
    evalStmt (mkSt e s fs hp g) (.callTo (some (.var x)) f args) calls fuel
      = .ok (mkSt ((x, v) :: e') s fs' hp' g, .fallthrough) :=
  callTo_fresh_eq (mkSt e s fs hp g) (mkSt e' s fs' hp' g) x f args vs v calls fuel ha hc hx hr

/-! ## Loads and stores through any pointer -/

/-- `x.f` for `x` a pointer to a struct, in a frame or on the heap. -/
theorem evalExpr_load_fld_ptr (st : State) (x f : String) (pv : GoValue) (l : Loc)
    (fs : List (String × GoValue)) (hx : st.env.lookup x = some pv) (hl : ptrLoc pv = some l)
    (hr : readLoc st l = some (.strct fs)) :
    evalExpr st (.load (.fld (.deref (.var x)) f)) = fs.lookup f := by
  have hp : resolvePlace st (.fld (.deref (.var x)) f) = some (l.push (.fld f)) := by
    rw [resolvePlace_fld, resolvePlace_deref_var st x pv l hx hl]; rfl
  show (resolvePlace st (.fld (.deref (.var x)) f)).bind (readLoc st) = _
  rw [hp, Option.bind_some, readLoc_push, hr, Option.bind_some, readPath_strct]
  cases fs.lookup f <;> rfl

/-- `x.f = ex` for `x` a pointer to a struct, in a frame or on the heap. -/
theorem store_fld_ptr (st st' : State) (x f : String) (pv : GoValue) (l : Loc) (ex : GoExpr)
    (v : GoValue) (calls : Calls) (fuel : Nat) (hx : st.env.lookup x = some pv)
    (hl : ptrLoc pv = some l) (hv : evalExpr st ex = some v) (hn : v.hasPtr = false)
    (hw : writeLoc st (l.push (.fld f)) v = some st') :
    evalStmt st (.store (.fld (.deref (.var x)) f) ex) calls fuel = .ok (st', .fallthrough) := by
  refine store_eq st st' _ ex v (l.push (.fld f)) calls fuel hv hn ?_ hw
  rw [resolvePlace_fld, resolvePlace_deref_var st x pv l hx hl]; rfl

/-- `*x = ex` for `x` a pointer, in a frame or on the heap. -/
theorem store_deref_ptr (st st' : State) (x : String) (pv : GoValue) (l : Loc) (ex : GoExpr)
    (v : GoValue) (calls : Calls) (fuel : Nat) (hx : st.env.lookup x = some pv)
    (hl : ptrLoc pv = some l) (hv : evalExpr st ex = some v) (hn : v.hasPtr = false)
    (hw : writeLoc st l v = some st') :
    evalStmt st (.store (.deref (.var x)) ex) calls fuel = .ok (st', .fallthrough) :=
  store_eq st st' _ ex v l calls fuel hv hn (resolvePlace_deref_var st x pv l hx hl) hw

/-! ## Statement lists -/

theorem evalStmtList_nil (st : State) (calls : Calls) (fuel : Nat) :
    evalStmtList st [] calls fuel = .ok (st, .fallthrough) := by simp [evalStmtList]

/-- A statement that returns ends the list. -/
theorem evalStmtList_cons_ret (st st' : State) (s : GoStmt) (rest : List GoStmt) (calls : Calls)
    (fuel : Nat) (v : Option GoValue) (h : evalStmt st s calls fuel = .ok (st', .returned v)) :
    evalStmtList st (s :: rest) calls fuel = .ok (st', .returned v) := by
  simp [evalStmtList, h, bind, Except.bind]

/-! ## The range loop -/

/-- One iteration of `forRange i xo ev body`: a verbatim copy of the
    evaluator's step, so that both sides normalize alike. -/
def rangeStep (i : String) (xo : Option String) (ev : GoValue) (body : List GoStmt)
    (calls : Calls) (fuel : Nat) (k : Nat) (stk : State) : Except GoPanic (State × Flow) := do
  let ienv := (i, GoValue.i64 (Int64.ofNat k)) :: stk.env
  let env ← match xo with
    | none => .ok ienv
    | some y => do
        let w ← reqNoPtr (← reqVal (rangeElem ev k stk))
        .ok ((y, w) :: ienv)
  let (stOut, fl) ← evalStmtList { stk with env := env } body calls fuel
  .ok ({ stOut with env := scopeOut stk.env.length stOut.env }, fl)

/-- The range loop with a value variable is `iterate` of `rangeStep`, its
    count fixed once. -/
theorem forRange_iterate (st : State) (i x : String) (e : GoExpr) (body : List GoStmt)
    (calls : Calls) (fuel : Nat) (ev : GoValue) (n : Nat) (he : evalExpr st e = some ev)
    (hn : rangeLen ev = some n) :
    evalStmt st (.forRange i (some x) e body) calls fuel
      = iterate (rangeStep i (some x) ev body calls fuel) 0 n st := by
  rw [show rangeStep i (some x) ev body calls fuel
      = fun k stk => rangeStep i (some x) ev body calls fuel k stk from rfl]
  simp only [evalStmt, rangeStep, he, hn, reqVal, bind, Except.bind]

/-- The range loop over a heap slice of all of cell `c`, `n` headers. -/
theorem forRange_hslice_eq (st : State) (i x : String) (e : GoExpr) (body : List GoStmt)
    (calls : Calls) (fuel : Nat) (c n : Nat) (hn : n < 2 ^ 63)
    (he : evalExpr st e = some (.hslice c [] 0 n n)) :
    evalStmt st (.forRange i (some x) e body) calls fuel
      = iterate (rangeStep i (some x) (.hslice c [] 0 n n) body calls fuel) 0 n st :=
  forRange_iterate st i x e body calls fuel _ n he (by simp [rangeLen, hn])

/-- An iteration over a heap slice of all of cell `c`: header `j` read from
    the cell as the iterations before it left it. -/
theorem rangeStep_hslice (i x : String) (c n : Nat) (body : List GoStmt) (calls : Calls)
    (fuel j : Nat) (e : List (String × GoValue)) (s : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (hs : List GoValue) (h : GoValue)
    (hc : nth? hp c = some (.arr hs)) (hh : nth? hs j = some h) (hn : h.hasPtr = false)
    (e' : List (String × GoValue)) (hp' : List GoValue) (pre : List (String × GoValue))
    (hb : evalStmtList (mkSt ((x, h) :: (i, .i64 (Int64.ofNat j)) :: e) s fs hp g) body calls fuel
      = .ok (mkSt pre s fs hp' g, .fallthrough))
    (he : scopeOut e.length pre = e') :
    rangeStep i (some x) (.hslice c [] 0 n n) body calls fuel j (mkSt e s fs hp g)
      = .ok (mkSt e' s fs hp' g, .fallthrough) := by
  have hr : rangeElem (.hslice c [] 0 n n) j (mkSt e s fs hp g) = some h := by
    simp [rangeElem, readLoc, mkSt, hc, readPath, hh]
  have hb' : evalStmtList { mkSt e s fs hp g with env := (x, h) :: (i, .i64 (Int64.ofNat j)) :: e }
      body calls fuel = .ok (mkSt pre s fs hp' g, .fallthrough) := hb
  simp only [rangeStep, hr, reqVal, reqNoPtr, hn, bind, Except.bind, Bool.false_eq_true, ite_false]
  simp only [mkSt] at hb' ⊢
  rw [hb']
  simp [he]

/-- **The range loop over a heap slice of all of a cell, through an indexed
    invariant**: each iteration from `P j` leads to `P (j + 1)`. -/
theorem forRange_hslice_idx (st : State) (i x : String) (e : GoExpr) (body : List GoStmt)
    (calls : Calls) (fuel : Nat) (c n : Nat) (hn : n < 2 ^ 63)
    (he : evalExpr st e = some (.hslice c [] 0 n n)) (P : Nat → State → Prop) (hP : P 0 st)
    (hstep : ∀ j s, j < n → P j s →
      ∃ s', rangeStep i (some x) (.hslice c [] 0 n n) body calls fuel j s = .ok (s', .fallthrough)
        ∧ P (j + 1) s') :
    ∃ st', evalStmt st (.forRange i (some x) e body) calls fuel = .ok (st', .fallthrough)
      ∧ P n st' := by
  rw [forRange_hslice_eq st i x e body calls fuel c n hn he]
  obtain ⟨st', h', hN⟩ := iterate_exists_idx _ P n hstep n 0 st hP (by omega)
  exact ⟨st', h', by rw [Nat.zero_add] at hN; exact hN⟩

end Go.Compose

/-! ## Fixture: a frame pointer across a call, and the range loop -/

namespace Go.Compose.FramePtrTest

open Go Go.Compose

/-- `type T struct { f uint64; g uint64 }`, `func outer() uint64 { var y T;
    inner(&y); return y.f }` and `func inner(p *T) { p.f = p.f ^ 1 }`,
    as the lowering gives them: `y` stays a frame variable. -/
def tT : GoType := .strct [("f", .uint64), ("g", .uint64)]
def tV (f g : UInt64) : GoValue := .strct [("f", .u64 f), ("g", .u64 g)]
def outerBody : List GoStmt :=
  [.varDecl "y" tT, .call "inner" [.addr (.var "y")], .ret (.load (.fld (.var "y") "f"))]
def innerParams : List (String × GoType) := [("p", .ptr tT)]
def innerBody : List GoStmt :=
  [.store (.fld (.deref (.var "p")) "f")
     (.bin .xor (.load (.fld (.deref (.var "p")) "f")) (.lit 1))]
/-- `func acc(p *T, s []byte) { p.f = p.f + 1 }`. -/
def accParams : List (String × GoType) := [("p", .ptr tT), ("s", .slice .byte)]
def accBody : List GoStmt :=
  [.store (.fld (.deref (.var "p")) "f") (.bin .add (.load (.fld (.deref (.var "p")) "f")) (.lit 1))]
def prog : Program :=
  [("outer", ⟨[], outerBody⟩), ("inner", ⟨innerParams, innerBody⟩), ("acc", ⟨accParams, accBody⟩)]

/-- `for _, input := range inputs { acc(&y, input) }`, as ghash's loop over
    its inputs. -/
def loopBody : List GoStmt := [.call "acc" [.addr (.var "y"), .var "input"]]
def rangeLoop : GoStmt := .forRange "%t9" (some "input") (.var "inputs") loopBody

/-- A state with `y` in frame `k` of two frames below the current one. -/
def stY (k : Nat) : State :=
  mkSt [("q", .u64 7)] sfStore (if k = 0 then [[("y", tV 0 5)], [("z", .u64 1)]]
    else [[("z", .u64 1)], [("y", tV 0 5)]]) [] []

def readY (st : State) (k : Nat) (f : String) : Option GoValue :=
  readLoc st (.frame ⟨k, "y", [.fld f]⟩)

-- `inner(&y)` with `y` in frame 0 and in frame 1 of two writes that frame and
-- leaves the environment, the other frame and `y.g`.
#guard (match invoke prog (callWith prog 4) "inner" [.ptr ⟨0, "y", []⟩] (stY 0) with
  | .ok (none, st) => readY st 0 "f" == some (.u64 1) && readY st 0 "g" == some (.u64 5)
      && st.env.lookup "q" == some (.u64 7) && nth? st.frames 1 == some [("z", .u64 1)]
  | _ => false)
#guard (match invoke prog (callWith prog 4) "inner" [.ptr ⟨1, "y", []⟩] (stY 1) with
  | .ok (none, st) => readY st 1 "f" == some (.u64 1) && readY st 1 "g" == some (.u64 5)
      && st.env.lookup "q" == some (.u64 7) && nth? st.frames 0 == some [("z", .u64 1)]
  | _ => false)
-- `outer` returns the field `inner` wrote, and leaves the state as it was.
#guard (match invoke prog (callWith prog 4) "outer" [] (stY 1) with
  | .ok (some (.u64 1), st) => st.env == (stY 1).env && st.frames == (stY 1).frames
  | _ => false)
-- `ptrLoc` on both kinds of pointer, and on a non-pointer.
#guard (match ptrLoc (.ptr ⟨3, "y", [.fld "f"]⟩) with
  | some (.frame p) => p.frame == 3 && p.var == "y" && p.path == [.fld "f"]
  | _ => false)
#guard (match ptrLoc (.hptr 9 [.idx 2]) with
  | some (.heap c q) => c == 9 && q == [.idx 2]
  | _ => false)
#guard (ptrLoc (.u64 3)).isNone

/-- The looping function's state: `y` and `inputs` (all of cell 0, `n`
    headers) in its environment. -/
def stR (n : Nat) : State :=
  mkSt [("y", tV 0 0), ("inputs", .hslice 0 [] 0 n n)] sfStore [[("z", .u64 1)]]
    [.arr ((List.range n).map fun _ => .hslice 1 [] 0 0 0), .arr []] []

-- The range loop over two and over three headers calls `acc(&y, input)` once
-- per header.
#guard (match evalStmt (stR 2) rangeLoop (callWith prog 4) defaultLoopFuel with
  | .ok (st, .fallthrough) => st.env.lookup "y" == some (tV 2 0) && st.heap == (stR 2).heap
  | _ => false)
#guard (match evalStmt (stR 3) rangeLoop (callWith prog 4) defaultLoopFuel with
  | .ok (st, .fallthrough) => st.env.lookup "y" == some (tV 3 0) && st.heap == (stR 3).heap
  | _ => false)

#guard (allDistinct (innerParams.map Prod.fst) && addrShadowFree (innerParams.map Prod.fst) innerBody) == true
theorem inner_distinct :
    (allDistinct (innerParams.map Prod.fst) && addrShadowFree (innerParams.map Prod.fst) innerBody)
      = true := by decide
#guard (allDistinct (([] : List (String × GoType)).map Prod.fst) && addrShadowFree [] outerBody) == true
theorem outer_distinct :
    (allDistinct (([] : List (String × GoType)).map Prod.fst) && addrShadowFree [] outerBody)
      = true := by decide
#guard (allDistinct (accParams.map Prod.fst) && addrShadowFree (accParams.map Prod.fst) accBody) == true
theorem acc_distinct :
    (allDistinct (accParams.map Prod.fst) && addrShadowFree (accParams.map Prod.fst) accBody)
      = true := by decide

/-- `inner(&y)`, `y` bound in frame `k` of the frames the call sees (the
    caller's frames with its environment on top): below the caller's frame or
    the caller's own. -/
theorem inner_call (calls : Calls) (e e' : List (String × GoValue)) (s : Store)
    (fs fs' : List (List (String × GoValue))) (hp : List GoValue) (g : List (String × Nat))
    (k : Nat) (hk : k < (fs ++ [e]).length) (fr fr' : List (String × GoValue))
    (a b : UInt64) (h1 : nth? (fs ++ [e]) k = some fr) (hy : fr.lookup "y" = some (tV a b))
    (h2 : updVar fr "y" (fun w => writePath w [.fld "f"] (.u64 (a ^^^ 1))) = some fr')
    (h3 : setNth? (fs ++ [e]) k fr' = some (fs' ++ [e'])) (hl : fs'.length = fs.length) :
    invoke prog calls "inner" [.ptr ⟨k, "y", []⟩] (mkSt e s fs hp g)
      = .ok (none, mkSt e' s fs' hp g) := by
  refine invoke_SF prog calls "inner" ⟨innerParams, innerBody⟩ _ e s fs hp g none
    [("p", .ptr ⟨k, "y", []⟩)] [("p", .ptr ⟨k, "y", []⟩)] fs' e' hp rfl inner_distinct rfl ?_ hl
  have hpl : ptrLoc (.ptr ⟨k, "y", []⟩) = some (.frame ⟨k, "y", []⟩) := rfl
  have hrd : evalExpr (mkSt [("p", .ptr ⟨k, "y", []⟩)] s (fs ++ [e]) hp g)
      (.bin .xor (.load (.fld (.deref (.var "p")) "f")) (.lit 1)) = some (.u64 (a ^^^ 1)) := by
    rw [evalExpr_bin_litr _ _ _ _ rfl (by intro h; cases h) (by intro h; cases h),
      evalExpr_load_fld_ptr _ "p" "f" _ _ [("f", .u64 a), ("g", .u64 b)] rfl hpl
        (by rw [readLoc_frame_below _ _ _ _ _ _ hk, h1]; simp [hy, tV, readPath])]
    rfl
  refine evalStmts_of_fallthrough _ _ _ _ _ ?_
  rw [innerBody, evalStmtList_cons _ _ _ _ calls defaultLoopFuel
    (store_fld_ptr _ _ "p" "f" _ _ _ _ calls _ rfl hpl hrd rfl
      (writeLoc_frame_below _ _ _ _ _ _ ⟨k, "y", [.fld "f"]⟩ _ _ _ hk h1 h2 h3))]
  exact evalStmtList_nil _ _ _

/-- `outer` from any state: it returns `1` and leaves the state as it was. -/
theorem outer_call (m : Nat) (st : State) :
    invoke prog (callWith prog (m + 1)) "outer" [] st = .ok (some (.u64 1), st) := by
  rw [← mkSt_eta st]
  let F := st.frames ++ [st.env]
  refine invoke_SF prog _ "outer" ⟨[], outerBody⟩ [] st.env st.store st.frames st.heap st.globals
    (some (.u64 1)) [] [("y", tV 1 0)] st.frames st.env st.heap rfl outer_distinct rfl ?_ rfl
  have hk : F.length < (F ++ [[("y", tV 0 0)]]).length := by simp
  have h1 : nth? (F ++ [[("y", tV 0 0)]]) F.length = some [("y", tV 0 0)] := by
    rw [show F.length = F.length + 0 from rfl, nth?_append_right]; rfl
  have h3 : setNth? (F ++ [[("y", tV 0 0)]]) F.length [("y", tV 1 0)]
      = some (F ++ [[("y", tV 1 0)]]) := by
    rw [show F.length = F.length + 0 from rfl, setNth?_append_right]; rfl
  have hcall : callWith prog (m + 1) "inner" [.ptr ⟨F.length, "y", []⟩]
      (mkSt [("y", tV 0 0)] st.store F st.heap st.globals)
      = .ok (none, mkSt [("y", tV 1 0)] st.store F st.heap st.globals) :=
    inner_call _ _ _ _ _ _ _ _ _ hk _ _ 0 0 h1 rfl rfl h3 rfl
  have ha : evalArgs (mkSt [("y", tV 0 0)] st.store F st.heap st.globals) [.addr (.var "y")]
      = some [.ptr ⟨F.length, "y", []⟩] := by
    simp [evalArgs, evalExpr, resolvePlace, readLoc, readPtr, frameEnv, mkSt, Loc.toValue, readPath]
  have hr : evalExpr (mkSt [("y", tV 1 0)] st.store F st.heap st.globals)
      (.load (.fld (.var "y") "f")) = some (.u64 1) := by
    rw [rd_local_fld]; rfl
  refine evalStmts_of_returned _ _ _ _ _ _ ?_
  rw [outerBody,
    evalStmtList_cons _ _ _ _ _ _ (varDecl_S "y" tT (tV 0 0) _ _ rfl),
    evalStmtList_cons _ _ _ _ _ _ (call_SF _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hcall)]
  exact evalStmtList_cons_ret _ _ _ _ _ _ _ (ret_S _ _ _ _ hr rfl)

/-- `acc(&y, h)`, `y` in frame `k` of the frames the call sees. -/
theorem acc_call (calls : Calls) (e e' : List (String × GoValue)) (s : Store)
    (fs fs' : List (List (String × GoValue))) (hp : List GoValue) (g : List (String × Nat))
    (k : Nat) (hk : k < (fs ++ [e]).length) (fr fr' : List (String × GoValue)) (h : GoValue)
    (a b : UInt64) (h1 : nth? (fs ++ [e]) k = some fr) (hy : fr.lookup "y" = some (tV a b))
    (h2 : updVar fr "y" (fun w => writePath w [.fld "f"] (.u64 (a + 1))) = some fr')
    (h3 : setNth? (fs ++ [e]) k fr' = some (fs' ++ [e'])) (hl : fs'.length = fs.length) :
    invoke prog calls "acc" [.ptr ⟨k, "y", []⟩, h] (mkSt e s fs hp g)
      = .ok (none, mkSt e' s fs' hp g) := by
  refine invoke_SF prog calls "acc" ⟨accParams, accBody⟩ _ e s fs hp g none
    [("p", .ptr ⟨k, "y", []⟩), ("s", h)] [("p", .ptr ⟨k, "y", []⟩), ("s", h)] fs' e' hp rfl
    acc_distinct rfl ?_ hl
  have hpl : ptrLoc (.ptr ⟨k, "y", []⟩) = some (.frame ⟨k, "y", []⟩) := rfl
  have hrd : evalExpr (mkSt [("p", .ptr ⟨k, "y", []⟩), ("s", h)] s (fs ++ [e]) hp g)
      (.bin .add (.load (.fld (.deref (.var "p")) "f")) (.lit 1)) = some (.u64 (a + 1)) := by
    rw [evalExpr_bin_litr _ _ _ _ rfl (by intro h; cases h) (by intro h; cases h),
      evalExpr_load_fld_ptr _ "p" "f" _ _ [("f", .u64 a), ("g", .u64 b)] rfl hpl
        (by rw [readLoc_frame_below _ _ _ _ _ _ hk, h1]; simp [hy, tV, readPath])]
    rfl
  refine evalStmts_of_fallthrough _ _ _ _ _ ?_
  rw [accBody, evalStmtList_cons _ _ _ _ calls defaultLoopFuel
    (store_fld_ptr _ _ "p" "f" _ _ _ _ calls _ rfl hpl hrd rfl
      (writeLoc_frame_below _ _ _ _ _ _ ⟨k, "y", [.fld "f"]⟩ _ _ _ hk h1 h2 h3))]
  exact evalStmtList_nil _ _ _

def rEnv (a : UInt64) (c n : Nat) (tail : List (String × GoValue)) : List (String × GoValue) :=
  ("y", tV a 0) :: ("inputs", .hslice c [] 0 n n) :: tail

/-- One iteration: `acc(&y, input)`, `y` in the looping function's frame. -/
theorem loop_iter (m : Nat) (j : Nat) (a : UInt64) (c n : Nat)
    (tail : List (String × GoValue)) (s : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (hs : List GoValue) (h : GoValue)
    (hc : nth? hp c = some (.arr hs)) (hh : nth? hs j = some h) (hnp : h.hasPtr = false) :
    rangeStep "%t9" (some "input") (.hslice c [] 0 n n) loopBody (callWith prog (m + 1))
        defaultLoopFuel j (mkSt (rEnv a c n tail) s fs hp g)
      = .ok (mkSt (rEnv (a + 1) c n tail) s fs hp g, .fallthrough) := by
  let E : List (String × GoValue) :=
    ("input", h) :: ("%t9", .i64 (Int64.ofNat j)) :: rEnv a c n tail
  let E' : List (String × GoValue) :=
    ("input", h) :: ("%t9", .i64 (Int64.ofNat j)) :: rEnv (a + 1) c n tail
  have hk : fs.length < (fs ++ [E]).length := by simp
  have h1 : nth? (fs ++ [E]) fs.length = some E := by
    rw [show fs.length = fs.length + 0 from rfl, nth?_append_right]; rfl
  have h3 : setNth? (fs ++ [E]) fs.length E' = some (fs ++ [E']) := by
    rw [show fs.length = fs.length + 0 from rfl, setNth?_append_right]; rfl
  have hcall : callWith prog (m + 1) "acc" [.ptr ⟨fs.length, "y", []⟩, h] (mkSt E s fs hp g)
      = .ok (none, mkSt E' s fs hp g) :=
    acc_call _ E E' s fs fs hp g fs.length hk E E' h a 0 h1 rfl rfl h3 rfl
  have ha : evalArgs (mkSt E s fs hp g) [.addr (.var "y"), .var "input"]
      = some [.ptr ⟨fs.length, "y", []⟩, h] := by
    simp [E, rEnv, evalArgs, evalExpr, resolvePlace, readLoc, readPtr, frameEnv, mkSt, Loc.toValue,
      readPath, List.lookup]
  have hsc : scopeOut (rEnv a c n tail).length E' = rEnv (a + 1) c n tail := by
    have hl : (rEnv a c n tail).length = (rEnv (a + 1) c n tail).length := by simp [rEnv]
    rw [hl]; exact scopeOut_append [("input", h), ("%t9", .i64 (Int64.ofNat j))] _
  refine rangeStep_hslice "%t9" "input" c n loopBody _ _ j _ s fs hp g hs h hc hh hnp _ hp E' ?_ hsc
  rw [loopBody, evalStmtList_cons _ _ _ _ _ _ (call_SF _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hcall)]
  exact evalStmtList_nil _ _ _

/-- The loop over any number of headers, through the indexed invariant. -/
theorem loop_general (m : Nat) (c n : Nat) (hn : n < 2 ^ 63) (tail : List (String × GoValue))
    (s : Store) (fs : List (List (String × GoValue))) (hp : List GoValue) (g : List (String × Nat))
    (hs : List GoValue) (hlen : hs.length = n) (hc : nth? hp c = some (.arr hs))
    (hnp : ∀ h ∈ hs, h.hasPtr = false) :
    evalStmt (mkSt (rEnv 0 c n tail) s fs hp g) rangeLoop (callWith prog (m + 1)) defaultLoopFuel
      = .ok (mkSt (rEnv (UInt64.ofNat n) c n tail) s fs hp g, .fallthrough) := by
  obtain ⟨st', h', hN⟩ := forRange_hslice_idx (mkSt (rEnv 0 c n tail) s fs hp g) "%t9" "input"
    (.var "inputs") loopBody (callWith prog (m + 1)) defaultLoopFuel c n hn rfl
    (fun j st => st = mkSt (rEnv (UInt64.ofNat j) c n tail) s fs hp g) rfl
    (fun j st hj hP => by
      subst hP
      obtain ⟨h, hh⟩ : ∃ h, nth? hs j = some h := by
        rw [nth?_eq_getElem?]; exact ⟨hs[j], List.getElem?_eq_getElem (by omega)⟩
      have hm : h ∈ hs := by
        rw [nth?_eq_getElem?] at hh; exact List.mem_of_getElem? hh
      refine ⟨_, loop_iter m j _ c n tail s fs hp g hs h hc hh (hnp h hm), ?_⟩
      show mkSt (rEnv (UInt64.ofNat j + 1) c n tail) s fs hp g
        = mkSt (rEnv (UInt64.ofNat (j + 1)) c n tail) s fs hp g
      rw [UInt64.ofNat_add]; rfl)
  rw [rangeLoop, h', hN]

end Go.Compose.FramePtrTest
