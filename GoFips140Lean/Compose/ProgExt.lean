/-
  Compose/ProgExt.lean — a program extended by other functions runs the old
  ones alike.

  `evalStmt` hands its `calls` to two statements only, `call` and `callTo`,
  and passes them unchanged into the bodies of loops and branches. So a
  statement whose calls, at any depth, name only functions of a set `names`
  runs alike under two `Calls` that agree on `names`
  (`evalStmt_congr_calls`). That holds for every statement form, not only
  the fiat ones of Compose/Reloc.lean, and for any loop fuel.

  A program is closed on `names` when each name looks up to a function whose
  body calls only names of the set (`ProgClosed`, decided by `progClosed`).
  Two programs that agree on the lookups of a closed set then have equal
  `callWith` on it (`callWith_ext`), at every call fuel, with no success
  hypothesis: an extension `P ++ Q` agrees with `P` on every name `P`
  defines (`lookup_append_some`), so a theorem about `invoke P (callWith P n)`
  is one about `invoke (P ++ Q) (callWith (P ++ Q) n)` (`invoke_ext`).

  `GoStmt.callees` lists the names a statement calls, syntactically:
  `call f _` and `callTo _ f _` give `[f]`, the loops their body's, `ifElse`
  both branches', every other form none.
-/
import GoFips140Lean.Go.Program
import GoFips140Lean.Compose.Reloc
import GoFips140Lean.Compose.Slices
import GoFips140Lean.Gate.AesBody

namespace Go.Compose

open Go

/-! ## The names a statement calls -/

mutual

/-- The functions a statement calls, at any depth, in order. -/
def _root_.Go.GoStmt.callees : GoStmt → List String
  | .call f _ => [f]
  | .callTo _ f _ => [f]
  | .forCount _ _ body => calleesList body
  | .forRange _ _ _ body => calleesList body
  | .forCond _ body => calleesList body
  | .ifElse _ t e => calleesList t ++ calleesList e
  | .varDecl _ _ | .define _ _ | .assign _ _ | .assignIdx _ _ _ | .compound _ _ _
  | .ifReturn _ _ | .ifPanic _ _ | .ret _ | .retVoid | .store _ _ | .tuple _ _ _
  | .brk | .brkIf _ | .store2 _ _ _ _ | .copyTo _ _ _ | .varDeclHeap _ _
  | .appendTo _ _ _ | .appendSpread _ _ _ | .storeN _ _ | .defineN _ _ => []

/-- The functions a statement list calls, at any depth, in order. -/
def calleesList : List GoStmt → List String
  | [] => []
  | s :: ss => s.callees ++ calleesList ss

end

open Go.Gate.AesBody in
#guard (calleesList encBody).eraseDups ==
  ["checkGenericIsExpected", "byteorder.BEUint32", "byteorder.BEPutUint32"]
open Go.Gate.AesBody in
#guard calleesList subwBody == []
open Go.Gate.AesBody in
#guard calleesList internalBody == ["encryptBlock"]
#guard calleesList [.ifElse (.boolLit true) [.call "f" []] [.forCond (.boolLit true) [.callTo none "g" []]]]
  == ["f", "g"]

/-! ## Calls that agree on the names called -/

mutual

/-- A statement runs alike under two `Calls` that agree on every name it
    calls, at any loop fuel. -/
theorem evalStmt_congr_calls {names : List String} {c1 c2 : Calls}
    (hc : ∀ f, names.contains f = true → c1 f = c2 f) :
    ∀ (s : GoStmt), s.callees.all names.contains = true → ∀ (st : State) (fuel : Nat),
      evalStmt st s c1 fuel = evalStmt st s c2 fuel
  | .call f args, h, st, fuel => by
      simp only [GoStmt.callees, List.all_cons, List.all_nil, Bool.and_true] at h
      simp only [evalStmt, hc f h]
  | .callTo lhs f args, h, st, fuel => by
      simp only [GoStmt.callees, List.all_cons, List.all_nil, Bool.and_true] at h
      simp only [evalStmt, hc f h]
  | .forCount i b body, h, st, fuel => by
      have ih := evalStmtList_congr_calls hc body (by simpa only [GoStmt.callees] using h)
      simp only [evalStmt, ih]
  | .forRange i x e body, h, st, fuel => by
      have ih := evalStmtList_congr_calls hc body (by simpa only [GoStmt.callees] using h)
      simp only [evalStmt, ih]
  | .forCond c body, h, st, fuel => by
      have ih := evalStmtList_congr_calls hc body (by simpa only [GoStmt.callees] using h)
      simp only [evalStmt, ih]
  | .ifElse c t e, h, st, fuel => by
      simp only [GoStmt.callees, List.all_append, Bool.and_eq_true] at h
      have iht := evalStmtList_congr_calls hc t h.1
      have ihe := evalStmtList_congr_calls hc e h.2
      simp only [evalStmt, iht, ihe]
  | .varDecl _ _, _, _, _ | .define _ _, _, _, _ | .assign _ _, _, _, _
  | .assignIdx _ _ _, _, _, _ | .compound _ _ _, _, _, _ | .ifReturn _ _, _, _, _
  | .ifPanic _ _, _, _, _ | .ret _, _, _, _ | .retVoid, _, _, _ | .store _ _, _, _, _
  | .tuple _ _ _, _, _, _ | .brk, _, _, _ | .brkIf _, _, _, _ | .store2 _ _ _ _, _, _, _
  | .copyTo _ _ _, _, _, _ | .varDeclHeap _ _, _, _, _ | .appendTo _ _ _, _, _, _
  | .appendSpread _ _ _, _, _, _ | .storeN _ _, _, _, _ | .defineN _ _, _, _, _ => by
      simp only [evalStmt]

/-- The same over a statement list. -/
theorem evalStmtList_congr_calls {names : List String} {c1 c2 : Calls}
    (hc : ∀ f, names.contains f = true → c1 f = c2 f) :
    ∀ (ss : List GoStmt), (calleesList ss).all names.contains = true → ∀ (st : State) (fuel : Nat),
      evalStmtList st ss c1 fuel = evalStmtList st ss c2 fuel
  | [], _, _, _ => by simp only [evalStmtList]
  | s :: ss, h, st, fuel => by
      simp only [calleesList, List.all_append, Bool.and_eq_true] at h
      have ih := evalStmtList_congr_calls hc ss h.2
      simp only [evalStmtList, evalStmt_congr_calls hc s h.1 st fuel, ih]

end

/-- The same for a function body (`evalStmts`). -/
theorem evalStmts_congr_calls {names : List String} {c1 c2 : Calls}
    (hc : ∀ f, names.contains f = true → c1 f = c2 f) (ss : List GoStmt)
    (h : (calleesList ss).all names.contains = true) (st : State) (fuel : Nat) :
    evalStmts st ss c1 fuel = evalStmts st ss c2 fuel := by
  simp only [evalStmts, evalStmtList_congr_calls hc ss h st fuel]

/-! ## Programs closed on a set of names -/

/-- Each name of `names` is a function of `prog` whose body calls only names
    of `names`. -/
def ProgClosed (prog : Program) (names : List String) : Prop :=
  ∀ f, names.contains f = true → ∃ fn, prog.lookup f = some fn ∧
    (calleesList fn.body).all names.contains = true

/-- The decidable form of `ProgClosed`. -/
def progClosed (prog : Program) (names : List String) : Bool :=
  names.all fun f =>
    match prog.lookup f with
    | some fn => (calleesList fn.body).all names.contains
    | none => false

theorem ProgClosed.of_check {prog : Program} {names : List String}
    (h : progClosed prog names = true) : ProgClosed prog names := by
  intro f hf
  simp only [progClosed, List.all_eq_true] at h
  have := h f (by simpa using hf)
  cases hl : prog.lookup f with
  | none => simp [hl] at this
  | some fn => exact ⟨fn, rfl, by simpa [hl] using this⟩

#guard progClosed Go.Phase2.AES.aesProg (Go.Phase2.AES.aesProg.map Prod.fst)
#guard !progClosed Go.Phase2.AES.aesProg ["EncryptBlockInternal"]

/-- Two programs that agree on the lookups of a closed set of names have
    equal `callWith` on it, at every call fuel. -/
theorem callWith_ext {P Q : Program} {names : List String} (hp : ProgClosed P names)
    (hl : ∀ f, names.contains f = true → Q.lookup f = P.lookup f) :
    ∀ n f, names.contains f = true → callWith Q n f = callWith P n f
  | 0, _, _ => rfl
  | n + 1, f, hf => by
      funext args st
      obtain ⟨fn, hfn, hb⟩ := hp f hf
      have ih : ∀ g, names.contains g = true → callWith Q n g = callWith P n g :=
        fun g hg => callWith_ext hp hl n g hg
      show invoke Q (callWith Q n) f args st = invoke P (callWith P n) f args st
      unfold invoke
      rw [hl f hf, hfn]
      simp only [reqVal, bind, Except.bind, evalStmts_congr_calls ih fn.body hb]

/-- The same in the form the call lemmas are stated in. -/
theorem invoke_ext {P Q : Program} {names : List String} (hp : ProgClosed P names)
    (hl : ∀ f, names.contains f = true → Q.lookup f = P.lookup f) (n : Nat) (f : String)
    (hf : names.contains f = true) (args : List GoValue) (st : State) :
    invoke Q (callWith Q n) f args st = invoke P (callWith P n) f args st :=
  congrFun (congrFun (callWith_ext hp hl (n + 1) f hf) args) st

/-- A program extended at the end agrees with it on the lookups of a closed
    set: the first entry with a name wins. -/
theorem ProgClosed.lookup_append {P : Program} {names : List String} (hp : ProgClosed P names)
    (Q : Program) (f : String) (hf : names.contains f = true) :
    (P ++ Q).lookup f = P.lookup f := by
  obtain ⟨fn, hfn, _⟩ := hp f hf
  rw [hfn]; exact lookup_append_some hfn

/-- A call of a closed set's function in `P ++ Q` is the call in `P`. -/
theorem invoke_append {P : Program} {names : List String} (hp : ProgClosed P names)
    (Q : Program) (n : Nat) (f : String) (hf : names.contains f = true) (args : List GoValue)
    (st : State) :
    invoke (P ++ Q) (callWith (P ++ Q) n) f args st = invoke P (callWith P n) f args st :=
  invoke_ext hp (hp.lookup_append Q) n f hf args st

/-! ### An instance: `slProg` extended by an unrelated function -/

/-- `slProg` with one more function, which `inc` does not call. -/
def slProgExt : Program := slProg ++ [("other", ⟨[], [.call "inc" [.lit 1]]⟩)]

#guard progClosed slProg ["inc"]
#guard slCallSum (callWith slProgExt 1 "inc" [.i64 2] slSt)
  == slCallSum (callWith slProg 1 "inc" [.i64 2] slSt)
#guard slCallSum (callWith slProgExt 3 "inc" [.i64 2] slSt)
  == slCallSum (callWith slProg 3 "inc" [.i64 2] slSt)
#guard slCallSum (callWith slProgExt 1 "inc" [.i64 2] slSt) == slCallSum (.ok (some (.i64 3), slSt))
example : ∀ n, callWith slProgExt n "inc" = callWith slProg n "inc" := fun n =>
  callWith_ext (names := ["inc"]) (ProgClosed.of_check (by decide))
    (fun f h => by
      have : f = "inc" := by simpa using h
      subst this; rfl) n "inc" rfl

end Go.Compose
