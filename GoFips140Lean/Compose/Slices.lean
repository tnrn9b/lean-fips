/-
  Compose/Slices.lean — statements and expressions over a symbolic state:
  heap slices, struct fields through a heap pointer, copy, append, calls.

  The kernel cannot reduce a read of a heap slice at a symbolic cell, path
  or offset, and the slices of the hashing path are symbolic in every real
  call (`d.x[:]` is a field path of the digest cell; `p[n:]` has an offset
  into a message cell). So the functions around the block loops are proved
  by rewriting with the lemmas here, each stated for an arbitrary `State`
  with hypotheses on `env.lookup`, `nth? st.heap`, `readRange` and the
  like, and with the result spelled out. Every statement lemma takes the
  loop fuel as a parameter.

  * Numbers: `toInt_ofNat_of_lt`, `natOperand_i64`, `natOperand_u64`.
  * Expressions: `len`, an element, a re-slice of a heap slice; a slice of a
    field array or of a whole cell through a heap pointer; a field, a field
    element and a whole cell loaded through a heap pointer.
  * Heap ranges: `readRange_eq` and its converse `readRange_inv`, and
    `writeRange_splice`: writing `vs` at `k` into the array at a path is
    `es.take k ++ vs ++ es.drop (k + vs.length)` put back there (`modP`).
  * Statements: declarations, assignments, stores through a heap pointer,
    `storeN` of a whole field array, `copy`, `append` onto an empty slice,
    the two branches of `if`, `if … { panic }`, calls, `return`, and
    statement lists.
  * Stores through a heap-slice index (`resolvePlace_sliceIdx`,
    `store_sliceIdx_eq`, `writeRange_cons`); `scopeOut` and `envSet` facts
    for the results of `if`; `evalStmts` from `evalStmtList`.
  * Calls: `unsnoc?_append_singleton`, `invoke_eq` (a call whose body
    leaves the frames as it found them) and `callWith_succ`.

  `define_val_eq` and `varDecl_val_eq` carry the `_val` because
  Compose/Seq.lean already has a `define_eq` (for blocks over `R` and `W`)
  and a `varDecl_eq` (default loop fuel) in this namespace.
-/
import GoFips140Lean.Go.Program
import GoFips140Lean.Compose.Paths
import GoFips140Lean.Compose.Reloc
import GoFips140Lean.Compose.Seq

namespace Go.Compose

open Go

/-! ## Numbers -/

/-- A `Nat` below `2^63` survives the round trip through `Int64`. -/
theorem toInt_ofNat_of_lt (j : Nat) (h : j < 2 ^ 63) : (Int64.ofNat j).toInt = j :=
  Int64.toInt_ofNat_of_lt h

/-- An expression with a value is not a bare constant. -/
theorem litLike_of_eval {st : State} {e : GoExpr} {v : GoValue} (he : evalExpr st e = some v) :
    litLike e = none := by
  cases e <;> first | rfl | simp [evalExpr] at he

/-- An index or count given as an `int` below `2^63` is that number. -/
theorem natOperand_i64 (st : State) (e : GoExpr) (j : Nat)
    (he : evalExpr st e = some (.i64 (Int64.ofNat j))) (hj : j < 2 ^ 63) :
    natOperand e (evalExpr st e) = some j := by
  simp only [natOperand, litLike_of_eval he, he]
  simp [countOf, toInt_ofNat_of_lt j hj, Int64.toNatClampNeg_ofNat_of_lt hj]

/-- An index or count given as a `uint64` is its value. -/
theorem natOperand_u64 (st : State) (e : GoExpr) (w : UInt64)
    (he : evalExpr st e = some (.u64 w)) :
    natOperand e (evalExpr st e) = some w.toNat := by
  simp only [natOperand, litLike_of_eval he, he]
  rfl

/-! ## Lists by position -/

theorem nth?_eq_getElem? {α : Type} : ∀ (l : List α) (i : Nat), nth? l i = l[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: as, n + 1 => by simp [nth?, nth?_eq_getElem? as n]

theorem drop_eq_nth?_cons {α : Type} : ∀ (l : List α) (i : Nat) (x : α),
    nth? l i = some x → l.drop i = x :: l.drop (i + 1)
  | [], _, _, h => by simp [nth?] at h
  | a :: as, 0, x, h => by simp only [nth?, Option.some.injEq] at h; subst h; rfl
  | _ :: as, n + 1, x, h => by
      simp only [nth?] at h
      simpa using drop_eq_nth?_cons as n x h

theorem setNth?_take_succ {α : Type} : ∀ (l : List α) (i : Nat) (b : α) (l' : List α),
    setNth? l i b = some l' → l'.take (i + 1) = l.take i ++ [b]
  | [], i, _, _, h => by cases i <;> simp [setNth?] at h
  | _ :: as, 0, b, l', h => by simp only [setNth?, Option.some.injEq] at h; subst h; rfl
  | a :: as, i + 1, b, l', h => by
      cases h2 : setNth? as i b with
      | none => simp [setNth?, h2] at h
      | some t =>
        simp only [setNth?, h2, Option.map_some, Option.some.injEq] at h; subst h
        simp [setNth?_take_succ as i b t h2]

theorem setNth?_drop_succ {α : Type} : ∀ (l : List α) (i : Nat) (b : α) (l' : List α),
    setNth? l i b = some l' → l'.drop (i + 1) = l.drop (i + 1)
  | [], i, _, _, h => by cases i <;> simp [setNth?] at h
  | _ :: as, 0, b, l', h => by simp only [setNth?, Option.some.injEq] at h; subst h; rfl
  | a :: as, i + 1, b, l', h => by
      cases h2 : setNth? as i b with
      | none => simp [setNth?, h2] at h
      | some t =>
        simp only [setNth?, h2, Option.map_some, Option.some.injEq] at h; subst h
        simpa using setNth?_drop_succ as i b t h2

/-- Elementwise same kind implies the same length. -/
theorem sameKindList_length : ∀ (xs ys : List GoValue), sameKindList xs ys = true →
    xs.length = ys.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [sameKindList] at h
  | _ :: _, [], h => by simp [sameKindList] at h
  | x :: xs, y :: ys, h => by
      simp only [sameKindList, Bool.and_eq_true] at h
      simp [sameKindList_length xs ys h.2]

/-! ## Changing a value along a path, only where it is read -/

/-- A change depends on its function only at the value at the path. -/
theorem modP_congr_at : ∀ (q : List Step) (v a : GoValue) (f g : GoValue → Option GoValue),
    readPath v q = some a → f a = g a → modP v q f = modP v q g
  | [], v, a, f, g, h, hfg => by
      simp only [readPath, Option.some.injEq] at h; subst h; simpa [modP] using hfg
  | s :: q, v, a, f, g, h, hfg => by
      rcases readPath_cons h with ⟨es, i, x, rfl, rfl, hx, ha⟩ | ⟨fs, k, x, rfl, rfl, hx, ha⟩
      · simp [modP, hx, modP_congr_at q x a f g ha hfg]
      · simp [modP, hx, modP_congr_at q x a f g ha hfg]

/-! ## Heap ranges -/

/-- `readRange` of an array at a heap cell and path. -/
theorem readRange_eq (st : State) (c : Nat) (path : List Step) (off n : Nat) (v0 : GoValue)
    (es : List GoValue) (hc : nth? st.heap c = some v0) (hr : readPath v0 path = some (.arr es))
    (h : off + n ≤ es.length) :
    readRange st c path off n = some ((es.drop off).take n) := by
  simp [readRange, readLoc, hc, hr, h]

/-- What a successful `readRange` is made of. -/
theorem readRange_inv {st : State} {c : Nat} {path : List Step} {off n : Nat}
    {vs : List GoValue} (h : readRange st c path off n = some vs) :
    ∃ v0 es, nth? st.heap c = some v0 ∧ readPath v0 path = some (.arr es) ∧
      off + n ≤ es.length ∧ vs = (es.drop off).take n := by
  simp only [readRange, readLoc] at h
  cases hc : nth? st.heap c with
  | none => simp [hc] at h
  | some v0 =>
    cases hr : readPath v0 path with
    | none => simp [hc, hr] at h
    | some w =>
      cases w <;> simp [hc, hr] at h
      case arr es =>
        obtain ⟨hl, rfl⟩ := h
        exact ⟨v0, es, rfl, hr, hl, rfl⟩

/-- `writeRange` into an array at a heap cell and path: the elements `k`, …,
    `k + vs.length - 1` become `vs`, each of the kind it replaces, and the
    new array is put back at the path. -/
theorem writeRange_splice (c : Nat) (path : List Step) :
    ∀ (vs : List GoValue) (st : State) (k : Nat) (v0 : GoValue) (es : List GoValue)
      (v1 : GoValue) (heap' : List GoValue),
      nth? st.heap c = some v0 → readPath v0 path = some (.arr es) →
      k + vs.length ≤ es.length →
      sameKindList ((es.drop k).take vs.length) vs = true →
      modP v0 path (fun _ => some (.arr (es.take k ++ vs ++ es.drop (k + vs.length)))) = some v1 →
      setNth? st.heap c v1 = some heap' →
      writeRange c path st k vs = some { st with heap := heap' }
  | [], st, k, v0, es, v1, heap', hc, hr, _, _, hm, hh => by
      have hm' : modP v0 path (fun _ => some (.arr es)) = some v1 := by simpa using hm
      rw [modP_self path v0 (.arr es) hr] at hm'
      cases hm'
      rw [setNth?_self st.heap c v0 hc] at hh
      cases hh
      rfl
  | v :: vs, st, k, v0, es, v1, heap', hc, hr, hl, hs, hm, hh => by
      simp only [List.length_cons] at hl hs
      obtain ⟨x, hx⟩ := nth?_of_lt es k (by omega)
      rw [drop_eq_nth?_cons es k x hx] at hs
      simp only [List.take_succ_cons, sameKindList, Bool.and_eq_true] at hs
      obtain ⟨hxv, hs⟩ := hs
      obtain ⟨es1, hes1⟩ := setNth?_of_nth? es k x v hx
      let f : GoValue → Option GoValue := fun a => modP a [.idx k] (wleaf v)
      have hin : f (.arr es) = some (.arr es1) := by simp [f, modP, hx, wleaf, hxv, hes1]
      obtain ⟨w, hw⟩ := modP_of_read path v0 f (.arr es) (.arr es1) hr hin
      obtain ⟨heap1, hh1⟩ := setNth?_of_nth? st.heap c v0 w hc
      have hstep : writeLoc st (.heap c (path ++ [.idx k])) v = some { st with heap := heap1 } := by
        have hwp : writePath v0 (path ++ [.idx k]) v = some w := by
          rw [writePath_eq_modP, modP_append]; exact hw
        simp [writeLoc, hc, hwp, hh1]
      have hrw : readPath w path = some (.arr es1) := by
        obtain ⟨a, b, ha, hb, hr'⟩ := readPath_modP path v0 f w hw
        rw [hr] at ha; cases ha; rw [hin] at hb; cases hb; exact hr'
      have hlen1 : es1.length = es.length := setNth?_length es k v es1 hes1
      have hdrop1 : es1.drop (k + 1) = es.drop (k + 1) := setNth?_drop_succ es k v es1 hes1
      have htake1 : es1.take (k + 1) = es.take k ++ [v] := setNth?_take_succ es k v es1 hes1
      have hm1 : modP w path (fun _ => some (.arr (es1.take (k + 1) ++ vs ++
          es1.drop (k + 1 + vs.length)))) = some v1 := by
        rw [modP_modP path v0 f _ w hw, ← hm]
        apply modP_congr_at path v0 (.arr es) _ _ hr
        rw [hin]
        have hd : es1.drop (k + 1 + vs.length) = es.drop (k + (vs.length + 1)) := by
          rw [show k + (vs.length + 1) = k + 1 + vs.length by omega, ← List.drop_drop,
            hdrop1, List.drop_drop]
        simp [htake1, hd]
      have hh1' : setNth? heap1 c v1 = some heap' := by
        rw [setNth?_setNth? st.heap c w v1 heap1 hh1]; exact hh
      have hc1 : nth? heap1 c = some w := by rw [nth?_setNth? st.heap c c w heap1 hh1]; simp
      have ih := writeRange_splice c path vs { st with heap := heap1 } (k + 1) w es1 v1 heap'
        hc1 hrw (by omega) (by rw [hdrop1]; exact hs) hm1 hh1'
      simp only [writeRange, hstep, Option.bind_eq_bind, Option.bind_some]
      exact ih

/-! ## Expressions over heap slices and struct fields -/

/-- `len(p)` of a heap slice. -/
theorem evalExpr_len_hslice (st : State) (p : String) (c : Nat) (q : List Step)
    (off len cap : Nat) (hp : st.env.lookup p = some (.hslice c q off len cap))
    (hl : len < 2 ^ 63) :
    evalExpr st (.len (.var p)) = some (.i64 (Int64.ofNat len)) := by
  simp [evalExpr, hp, intOfLen, hl]

/-- `p[j]` of a heap slice, for an index given as a count. -/
theorem evalExpr_index_hslice_nat (st : State) (p : String) (c : Nat) (q : List Step)
    (off len cap : Nat) (es : List GoValue) (e : GoExpr) (j : Nat)
    (hp : st.env.lookup p = some (.hslice c q off len cap))
    (hr : readRange st c q off len = some es)
    (hn : natOperand e (evalExpr st e) = some j) (hj : j < len) :
    evalExpr st (.index (.var p) e) = nth? es j := by
  obtain ⟨v0, es0, hc, hq, hl, rfl⟩ := readRange_inv hr
  have hrd : readPath v0 (q ++ [.idx (off + j)]) = nth? es0 (off + j) := by
    rw [readPath_append, hq]
    simp only [Option.bind_some, readPath_arr]
    cases nth? es0 (off + j) <;> rfl
  simp only [evalExpr, hp, hn, Option.bind_eq_bind, Option.bind_some, sliceElemLoc, hj,
    ite_true, readLoc, hc, hrd]
  rw [nth?_eq_getElem?, nth?_eq_getElem?]
  simp [hj, List.getElem?_drop]

/-- `p[j]` of a heap slice, for an `int` index. -/
theorem evalExpr_index_hslice (st : State) (p : String) (c : Nat) (q : List Step)
    (off len cap : Nat) (es : List GoValue) (e : GoExpr) (j : Nat)
    (hp : st.env.lookup p = some (.hslice c q off len cap))
    (hr : readRange st c q off len = some es)
    (he : evalExpr st e = some (.i64 (Int64.ofNat j))) (hj : j < len) (hj' : j < 2 ^ 63) :
    evalExpr st (.index (.var p) e) = nth? es j :=
  evalExpr_index_hslice_nat st p c q off len cap es e j hp hr (natOperand_i64 st e j he hj') hj

/-- `p[a:b]` of a heap slice, `a ≤ b ≤ cap`. -/
theorem evalExpr_slice_hslice (st : State) (p : String) (c : Nat) (q : List Step)
    (off len cap : Nat) (lo hi : GoExpr) (a b : Nat)
    (hp : st.env.lookup p = some (.hslice c q off len cap))
    (ha : natOperand lo (evalExpr st lo) = some a) (hb : natOperand hi (evalExpr st hi) = some b)
    (hab : a ≤ b) (hbc : b ≤ cap) :
    evalExpr st (.slice (.var p) lo hi) = some (.hslice c q (off + a) (b - a) (cap - a)) := by
  simp [evalExpr, hp, ha, hb, sliceVal, hab, hbc]

/-- `d.f[a:b]` for `d` a heap pointer to a struct whose field `f` is an
    array: a heap slice of the field's path. -/
theorem evalExpr_slice_field (st : State) (d f : String) (cd : Nat)
    (fs : List (String × GoValue)) (xs : List GoValue) (lo hi : GoExpr) (a b : Nat)
    (hd : st.env.lookup d = some (.hptr cd [])) (hc : nth? st.heap cd = some (.strct fs))
    (hx : fs.lookup f = some (.arr xs))
    (ha : natOperand lo (evalExpr st lo) = some a) (hb : natOperand hi (evalExpr st hi) = some b)
    (hab : a ≤ b) (hbx : b ≤ xs.length) :
    evalExpr st (.slice (.addr (.fld (.deref (.var d)) f)) lo hi)
      = some (.hslice cd [.fld f] a (b - a) (xs.length - a)) := by
  simp [evalExpr, resolvePlace, hd, Loc.push, readLoc, hc, readPath, hx, Loc.toValue, ha, hb,
    sliceVal, hab, hbx]

/-- `x[a:b]` for `x` a heap pointer to an array (a heap-declared local):
    a heap slice of the whole cell. -/
theorem evalExpr_slice_deref (st : State) (x : String) (c : Nat) (xs : List GoValue)
    (lo hi : GoExpr) (a b : Nat)
    (hx : st.env.lookup x = some (.hptr c [])) (hc : nth? st.heap c = some (.arr xs))
    (ha : natOperand lo (evalExpr st lo) = some a) (hb : natOperand hi (evalExpr st hi) = some b)
    (hab : a ≤ b) (hbx : b ≤ xs.length) :
    evalExpr st (.slice (.addr (.deref (.var x))) lo hi)
      = some (.hslice c [] a (b - a) (xs.length - a)) := by
  simp [evalExpr, resolvePlace, hx, readLoc, hc, readPath, Loc.toValue, ha, hb, sliceVal, hab,
    hbx]

/-- `d.f` through a heap pointer to a struct. -/
theorem evalExpr_load_field (st : State) (d f : String) (cd : Nat)
    (fs : List (String × GoValue))
    (hd : st.env.lookup d = some (.hptr cd [])) (hc : nth? st.heap cd = some (.strct fs)) :
    evalExpr st (.load (.fld (.deref (.var d)) f)) = fs.lookup f := by
  simp only [evalExpr, resolvePlace, hd, Option.bind_eq_bind, Option.bind_some, Loc.push,
    List.nil_append, readLoc, hc, readPath_strct]
  cases fs.lookup f <;> rfl

/-- `d.f[k]` through a heap pointer to a struct whose field `f` is an array. -/
theorem evalExpr_load_field_idx (st : State) (d f : String) (cd : Nat)
    (fs : List (String × GoValue)) (es : List GoValue) (k : GoExpr) (n : Nat)
    (hd : st.env.lookup d = some (.hptr cd [])) (hc : nth? st.heap cd = some (.strct fs))
    (hf : fs.lookup f = some (.arr es)) (hk : natOperand k (evalExpr st k) = some n) :
    evalExpr st (.load (.idx (.fld (.deref (.var d)) f) k)) = nth? es n := by
  simp only [evalExpr, resolvePlace, hd, hk, Option.bind_eq_bind, Option.bind_some, Loc.push,
    List.nil_append, List.cons_append, readLoc, hc, readPath_strct, hf, readPath_arr]
  cases nth? es n <;> rfl

/-- `*x` through a heap pointer to a whole cell. -/
theorem evalExpr_load_deref (st : State) (x : String) (c : Nat)
    (hx : st.env.lookup x = some (.hptr c [])) :
    evalExpr st (.load (.deref (.var x))) = nth? st.heap c := by
  simp only [evalExpr, resolvePlace, hx, Option.bind_eq_bind, Option.bind_some, readLoc]
  cases nth? st.heap c <;> rfl

/-- A right-hand side with a value allocates nothing. -/
theorem evalRhs_of_evalExpr {st : State} {e : GoExpr} {v : GoValue}
    (h : evalExpr st e = some v) : evalRhs st e = some (v, st) := by
  cases e
  case newObj => simp [evalExpr] at h
  case global => simp [evalExpr] at h
  case makeSlice => simp [evalExpr] at h
  case sliceLit => simp [evalExpr] at h
  all_goals exact congrArg (Option.map fun w => (w, st)) h

/-- Arguments with values allocate nothing. -/
theorem evalRhsArgs_of_evalArgs (st : State) :
    ∀ (args : List GoExpr) (vs : List GoValue), evalArgs st args = some vs →
      evalRhsArgs st args = some (vs, st)
  | [], vs, h => by simp only [evalArgs, Option.some.injEq] at h; subst h; rfl
  | a :: as, vs, h => by
      simp only [evalArgs, Option.bind_eq_bind] at h
      cases ha : evalExpr st a with
      | none => simp [ha] at h
      | some v =>
        cases has : evalArgs st as with
        | none => simp [ha, has] at h
        | some ws =>
          simp only [ha, has, Option.bind_some, Option.some.injEq] at h; subst h
          simp [evalRhsArgs, evalRhs_of_evalExpr ha, evalRhsArgs_of_evalArgs st as ws has]

/-! ## Writes to heap locations -/

/-- A write to field `f` of the struct in cell `cd`. -/
theorem writeLoc_field (st : State) (cd : Nat) (fs fs' : List (String × GoValue)) (f : String)
    (old v : GoValue) (heap' : List GoValue)
    (hc : nth? st.heap cd = some (.strct fs)) (hf : fs.lookup f = some old)
    (hk : sameKind old v = true) (hs : setField? fs f v = some fs')
    (hh : setNth? st.heap cd (.strct fs') = some heap') :
    writeLoc st (.heap cd [.fld f]) v = some { st with heap := heap' } := by
  simp [writeLoc, hc, writePath, hf, hk, hs, hh]

/-- A write of a whole cell. -/
theorem writeLoc_cell (st : State) (c : Nat) (old v : GoValue) (heap' : List GoValue)
    (hc : nth? st.heap c = some old) (hk : sameKind old v = true)
    (hh : setNth? st.heap c v = some heap') :
    writeLoc st (.heap c []) v = some { st with heap := heap' } := by
  simp [writeLoc, hc, writePath, hk, hh]

/-- A write to element `n` of the array in cell `c`. -/
theorem writeLoc_cell_idx (st : State) (c n : Nat) (es es' : List GoValue) (old v : GoValue)
    (heap' : List GoValue)
    (hc : nth? st.heap c = some (.arr es)) (he : nth? es n = some old)
    (hk : sameKind old v = true) (hs : setNth? es n v = some es')
    (hh : setNth? st.heap c (.arr es') = some heap') :
    writeLoc st (.heap c [.idx n]) v = some { st with heap := heap' } := by
  simp [writeLoc, hc, writePath, he, hk, hs, hh]

/-! ## Statements -/

/-- `var x T`, with any calls and loop fuel. -/
theorem varDecl_val_eq (st : State) (x : String) (t : GoType) (v : GoValue) (calls : Calls)
    (fuel : Nat) (hz : zeroVal t = some v) :
    evalStmt st (.varDecl x t) calls fuel
      = .ok ({ st with env := (x, v) :: st.env }, .fallthrough) := by
  simp [evalStmt, hz, reqVal, bind, Except.bind]

/-- `x := e` for an `e` with a value holding no frame pointer. -/
theorem define_val_eq (st : State) (x : String) (e : GoExpr) (v : GoValue) (calls : Calls)
    (fuel : Nat) (hv : evalExpr st e = some v) (hp : v.hasPtr = false) :
    evalStmt st (.define x e) calls fuel
      = .ok ({ st with env := (x, v) :: st.env }, .fallthrough) := by
  simp [evalStmt, evalRhs_of_evalExpr hv, reqVal, reqNoPtr, hp, bind, Except.bind]

/-- `x := new(T)`: a fresh cell holding `T`'s zero value. -/
theorem define_newObj_eq (st : State) (x : String) (t : GoType) (v : GoValue) (calls : Calls)
    (fuel : Nat) (hz : zeroVal t = some v) :
    evalStmt st (.define x (.newObj t)) calls fuel
      = .ok ({ st with env := (x, .hptr st.heap.length []) :: st.env,
                       heap := st.heap ++ [v] }, .fallthrough) := by
  simp [evalStmt, evalRhs, hz, reqVal, reqNoPtr, GoValue.hasPtr, GoValue.ptrsBelow, bind,
    Except.bind]

/-- `x = e`. -/
theorem assign_eq (st : State) (x : String) (e : GoExpr) (v : GoValue)
    (env' : List (String × GoValue)) (calls : Calls) (fuel : Nat)
    (hv : evalExpr st e = some v) (hp : v.hasPtr = false) (he : envSet st.env x v = some env') :
    evalStmt st (.assign x e) calls fuel = .ok ({ st with env := env' }, .fallthrough) := by
  simp [evalStmt, evalRhs_of_evalExpr hv, reqVal, reqNoPtr, hp, he, bind, Except.bind]

/-- `x op= e`. -/
theorem compound_eq (st : State) (op : GoBinOp) (x : String) (e : GoExpr) (v : GoValue)
    (env' : List (String × GoValue)) (calls : Calls) (fuel : Nat)
    (hv : evalExpr st (.bin op (.var x) e) = some v) (he : envSet st.env x v = some env') :
    evalStmt st (.compound op x e) calls fuel = .ok ({ st with env := env' }, .fallthrough) := by
  simp only [evalStmt]
  rw [hv]
  simp [reqVal, he, bind, Except.bind]

/-- `var x T` for a local declared on the heap: a fresh cell. -/
theorem varDeclHeap_eq (st : State) (x : String) (t : GoType) (v : GoValue) (calls : Calls)
    (fuel : Nat) (hz : zeroVal t = some v) :
    evalStmt st (.varDeclHeap x t) calls fuel
      = .ok ({ st with env := (x, .hptr st.heap.length []) :: st.env,
                       heap := st.heap ++ [v] }, .fallthrough) := by
  simp [evalStmt, hz, reqVal, bind, Except.bind]

/-- `p = e` for a pure `e`, at the location `p` resolves to. -/
theorem store_eq (st st' : State) (p : GoPlace) (e : GoExpr) (v : GoValue) (l : Loc)
    (calls : Calls) (fuel : Nat)
    (hv : evalExpr st e = some v) (hp : v.hasPtr = false) (hl : resolvePlace st p = some l)
    (hw : writeLoc st l v = some st') :
    evalStmt st (.store p e) calls fuel = .ok (st', .fallthrough) := by
  simp [evalStmt, evalRhs_of_evalExpr hv, reqVal, reqNoPtr, hp, hl, hw, bind, Except.bind]

/-- `d.f = e` through a heap pointer to a struct. -/
theorem store_field_eq (st : State) (d f : String) (cd : Nat) (e : GoExpr) (v old : GoValue)
    (fs fs' : List (String × GoValue)) (heap' : List GoValue) (calls : Calls) (fuel : Nat)
    (hd : st.env.lookup d = some (.hptr cd [])) (hc : nth? st.heap cd = some (.strct fs))
    (hv : evalExpr st e = some v) (hp : v.hasPtr = false)
    (hf : fs.lookup f = some old) (hk : sameKind old v = true)
    (hs : setField? fs f v = some fs') (hh : setNth? st.heap cd (.strct fs') = some heap') :
    evalStmt st (.store (.fld (.deref (.var d)) f) e) calls fuel
      = .ok ({ st with heap := heap' }, .fallthrough) :=
  store_eq st _ _ e v (.heap cd [.fld f]) calls fuel hv hp
    (by simp [resolvePlace, evalExpr, hd, Loc.push])
    (writeLoc_field st cd fs fs' f old v heap' hc hf hk hs hh)

/-- `*x = e` through a heap pointer to a whole cell. -/
theorem store_deref_eq (st : State) (x : String) (c : Nat) (e : GoExpr) (v old : GoValue)
    (heap' : List GoValue) (calls : Calls) (fuel : Nat)
    (hx : st.env.lookup x = some (.hptr c [])) (hc : nth? st.heap c = some old)
    (hv : evalExpr st e = some v) (hp : v.hasPtr = false) (hk : sameKind old v = true)
    (hh : setNth? st.heap c v = some heap') :
    evalStmt st (.store (.deref (.var x)) e) calls fuel
      = .ok ({ st with heap := heap' }, .fallthrough) :=
  store_eq st _ _ e v (.heap c []) calls fuel hv hp
    (by simp [resolvePlace, evalExpr, hx])
    (writeLoc_cell st c old v heap' hc hk hh)

/-- `x[k] = e` through a heap pointer to an array cell. -/
theorem store_deref_idx_eq (st : State) (x : String) (c : Nat) (k e : GoExpr) (n : Nat)
    (v old : GoValue) (es es' : List GoValue) (heap' : List GoValue) (calls : Calls)
    (fuel : Nat)
    (hx : st.env.lookup x = some (.hptr c [])) (hc : nth? st.heap c = some (.arr es))
    (hn : natOperand k (evalExpr st k) = some n)
    (hv : evalExpr st e = some v) (hp : v.hasPtr = false)
    (he : nth? es n = some old) (hk : sameKind old v = true) (hs : setNth? es n v = some es')
    (hh : setNth? st.heap c (.arr es') = some heap') :
    evalStmt st (.store (.idx (.deref (.var x)) k) e) calls fuel
      = .ok ({ st with heap := heap' }, .fallthrough) :=
  store_eq st _ _ e v (.heap c [.idx n]) calls fuel hv hp
    (by simp [resolvePlace, evalExpr, hx, hn, Loc.push])
    (writeLoc_cell_idx st c n es es' old v heap' hc he hk hs hh)

/-- The places `d.f[k]`, `k ∈ ks`, resolve to the heap locations of the
    field's elements. -/
theorem resolvePlaces_field_idx (st : State) (d f : String) (cd : Nat)
    (hd : st.env.lookup d = some (.hptr cd [])) :
    ∀ ks : List Nat, (∀ k ∈ ks, k < 2 ^ 64) →
      resolvePlaces st (ks.map fun k => GoPlace.idx (.fld (.deref (.var d)) f) (.lit k))
        = some (ks.map fun k => Loc.heap cd ([.fld f] ++ [.idx k]))
  | [], _ => rfl
  | k :: ks, h => by
      have hk : k < 2 ^ 64 := h k List.mem_cons_self
      have ih := resolvePlaces_field_idx st d f cd hd ks
        (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
      simp [resolvePlaces, resolvePlace, evalExpr, hd, Loc.push, natOperand, litLike, hk, ih]

/-- Writes at consecutive elements of one array are `writeRange`. -/
theorem writeLocs_range (c : Nat) (path : List Step) :
    ∀ (vs : List GoValue) (st : State) (k : Nat),
      writeLocs st ((List.range' k vs.length).map fun i => Loc.heap c (path ++ [.idx i])) vs
        = writeRange c path st k vs
  | [], _, _ => rfl
  | v :: vs, st, k => by
      simp only [List.length_cons, List.range'_succ, List.map_cons, writeLocs, writeRange,
        Option.bind_eq_bind]
      cases writeLoc st (.heap c (path ++ [.idx k])) v with
      | none => rfl
      | some st1 => simpa using writeLocs_range c path vs st1 (k + 1)

/-- `d.f[0], …, d.f[n-1] = e0, …, e(n-1)` through a heap pointer to a struct
    whose field `f` is an array of `n` elements: the field becomes the array
    of the values. -/
theorem storeN_fields_eq (st : State) (d f : String) (cd : Nat)
    (fs fs' : List (String × GoValue)) (ws vs : List GoValue) (es : List GoExpr)
    (heap' : List GoValue) (calls : Calls) (fuel : Nat)
    (hd : st.env.lookup d = some (.hptr cd [])) (hc : nth? st.heap cd = some (.strct fs))
    (hf : fs.lookup f = some (.arr ws)) (hv : evalArgs st es = some vs)
    (hl : es.length = ws.length) (hn : 0 < ws.length) (hn' : ws.length ≤ 2 ^ 64)
    (hp : vs.any GoValue.hasPtr = false) (hk : sameKindList ws vs = true)
    (hs : setField? fs f (.arr vs) = some fs') (hh : setNth? st.heap cd (.strct fs') = some heap') :
    evalStmt st (.storeN ((List.range ws.length).map fun k =>
        GoPlace.idx (.fld (.deref (.var d)) f) (.lit k)) es) calls fuel
      = .ok ({ st with heap := heap' }, .fallthrough) := by
  have hvl : vs.length = ws.length := (sameKindList_length ws vs hk).symm
  have hres := resolvePlaces_field_idx st d f cd hd (List.range ws.length)
    (by intro k hk; simp at hk; omega)
  have hw : writeLocs st ((List.range ws.length).map fun k => Loc.heap cd ([.fld f] ++ [.idx k]))
      vs = some { st with heap := heap' } := by
    rw [List.range_eq_range', ← hvl, writeLocs_range]
    refine writeRange_splice cd [.fld f] vs st 0 (.strct fs) ws (.strct fs') heap' hc
      (by simp [readPath, hf]) (by omega) (by simp [hvl, hk]) ?_ hh
    simp [modP, hf, hvl, hs]
  have hne : ((List.range ws.length).map fun k =>
      GoPlace.idx (.fld (.deref (.var d)) f) (.lit k)).isEmpty = false := by
    obtain ⟨m, hm⟩ : ∃ m, ws.length = m + 1 := ⟨ws.length - 1, by omega⟩
    rw [hm, List.range_succ_eq_map]; rfl
  simp only [evalStmt, hres, hv, reqVal, hne, List.length_map, List.length_range, hl, hp,
    bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ite_false, hw, bind, Except.bind]

/-! ### Results written as a call's -/

/-- A result written to a plain local not yet bound: a fresh binding. -/
theorem writeResult_fresh (st : State) (x : String) (l : Loc) (v : GoValue)
    (hx : st.env.lookup x = none) (hr : v.ptrsBelow st.frames.length = true) :
    writeResult st (some (.var x)) (some l) (some v)
      = .ok { st with env := (x, v) :: st.env } := by
  simp [writeResult, hx, reqRet, reqVal, hr, bind, Except.bind]

/-- A result written to a location that is not a plain local. -/
theorem writeResult_loc (st st' : State) (p : GoPlace) (l : Loc) (v : GoValue)
    (hp : ∀ x, p ≠ .var x) (hv : v.hasPtr = false) (hw : writeLoc st l v = some st') :
    writeResult st (some p) (some l) (some v) = .ok st' := by
  cases p
  case var x => exact absurd rfl (hp x)
  all_goals simp [writeResult, reqNoPtr, reqVal, hv, hw, bind, Except.bind]

/-! ### `copy` and `append` -/

/-- `lhs = copy(dst, src)` on two heap slices: `min(len dst, len src)`
    elements read from `src` (`readRange`), written to `dst` (`writeRange`,
    and `writeRange_splice` for the array it leaves), and the count written
    as a call's result. -/
theorem copyTo_eq (st st1 st2 : State) (lhs : Option GoPlace) (q : Option Loc)
    (dst src : GoExpr) (dc : Nat) (dp : List Step) (doff dlen dcap : Nat) (sc : Nat)
    (sp : List Step) (soff slen scap : Nat) (vs : List GoValue) (calls : Calls) (fuel : Nat)
    (hq : (match lhs with
      | none => some none
      | some p => (resolvePlace st p).map some) = some q)
    (hd : evalExpr st dst = some (.hslice dc dp doff dlen dcap))
    (hs : evalExpr st src = some (.hslice sc sp soff slen scap))
    (hr : readRange st sc sp soff (min dlen slen) = some vs)
    (hw : writeRange dc dp st doff vs = some st1)
    (hres : writeResult st1 lhs q (intOfLen (min dlen slen)) = .ok st2) :
    evalStmt st (.copyTo lhs dst src) calls fuel = .ok (st2, .fallthrough) := by
  cases lhs with
  | none =>
    simp only [Option.some.injEq] at hq; subst hq
    simp only [evalStmt, hd, hs, reqVal, copyVal, hr, hw, Option.bind_some, bind, Except.bind,
      hres]
  | some p =>
    simp only at hq
    simp only [evalStmt, hq, hd, hs, reqVal, copyVal, hr, hw, Option.bind_some, bind,
      Except.bind, hres]

/-- `x = append(s, src...)` with `s` an empty slice over an empty cell and
    `x` a fresh local: a grown cell holding the elements of `src`. -/
theorem appendSpread_empty_eq (st : State) (x s : String) (src : GoExpr) (c0 : Nat)
    (sc : Nat) (sp : List Step) (soff slen scap : Nat) (vs : List GoValue) (calls : Calls)
    (fuel : Nat)
    (hs : st.env.lookup s = some (.hslice c0 [] 0 0 0)) (hc0 : nth? st.heap c0 = some (.arr []))
    (hsrc : evalExpr st src = some (.hslice sc sp soff slen scap))
    (hr : readRange st sc sp soff slen = some vs) (hne : vs ≠ [])
    (hk : appendKindOk none vs = true) (hx : st.env.lookup x = none) :
    evalStmt st (.appendSpread (.var x) (.var s) src) calls fuel
      = .ok ({ st with heap := st.heap ++ [.strct [(grownField, .arr vs)]],
                       env := (x, .hslice st.heap.length [.fld grownField] 0 vs.length vs.length)
                         :: st.env }, .fallthrough) := by
  have hr0 : readRange st c0 [] 0 0 = some [] := by simp [readRange, readLoc, hc0, readPath]
  have href : sliceElemRef st (.hslice c0 [] 0 0 0) = some none := by
    simp [sliceElemRef, sliceArray, readLoc, hc0, readPath]
  have hap : appendVal st (.hslice c0 [] 0 0 0) vs
      = some (.hslice st.heap.length [.fld grownField] 0 vs.length vs.length,
              { st with heap := st.heap ++ [.strct [(grownField, .arr vs)]] }) := by
    simp [appendVal, hne, grownPath, hr0]
  have hw : writeResult { st with heap := st.heap ++ [.strct [(grownField, .arr vs)]] }
      (some (.var x)) (some (.frame ⟨st.frames.length, x, []⟩))
      (some (.hslice st.heap.length [.fld grownField] 0 vs.length vs.length))
      = .ok { st with heap := st.heap ++ [.strct [(grownField, .arr vs)]],
                      env := (x, .hslice st.heap.length [.fld grownField] 0 vs.length vs.length)
                        :: st.env } :=
    writeResult_fresh _ x _ _ hx rfl
  simp only [evalStmt, resolvePlace, evalExpr, hs, href, hsrc, hr, hk, hap, reqVal,
    Bool.not_true, Bool.false_eq_true, ite_false, bind, Except.bind]
  exact congrArg (Except.map fun s => (s, Flow.fallthrough)) hw

/-! ### Branches, panics, calls, returns -/

/-- `if c { t } else { e }` with `c` true. -/
theorem ifElse_true (st st' : State) (c : GoExpr) (t e : List GoStmt) (fl : Flow)
    (calls : Calls) (fuel : Nat) (hc : evalExpr st c = some (.bool true))
    (ht : evalStmtList st t calls fuel = .ok (st', fl)) :
    evalStmt st (.ifElse c t e) calls fuel
      = .ok ({ st' with env := scopeOut st.env.length st'.env }, fl) := by
  simp [evalStmt, hc, reqVal, ht, bind, Except.bind]

/-- `if c { t } else { e }` with `c` false. -/
theorem ifElse_false (st st' : State) (c : GoExpr) (t e : List GoStmt) (fl : Flow)
    (calls : Calls) (fuel : Nat) (hc : evalExpr st c = some (.bool false))
    (he : evalStmtList st e calls fuel = .ok (st', fl)) :
    evalStmt st (.ifElse c t e) calls fuel
      = .ok ({ st' with env := scopeOut st.env.length st'.env }, fl) := by
  simp [evalStmt, hc, reqVal, he, bind, Except.bind]

/-- `if c { panic(msg) }` with `c` false. -/
theorem ifPanic_false (st : State) (c : GoExpr) (msg : String) (calls : Calls) (fuel : Nat)
    (hc : evalExpr st c = some (.bool false)) :
    evalStmt st (.ifPanic c msg) calls fuel = .ok (st, .fallthrough) := by
  simp [evalStmt, hc, reqVal, bind, Except.bind]

/-- `if c { panic(msg) }` with `c` true. -/
theorem ifPanic_true (st : State) (c : GoExpr) (msg : String) (calls : Calls) (fuel : Nat)
    (hc : evalExpr st c = some (.bool true)) :
    evalStmt st (.ifPanic c msg) calls fuel = .error (.msg msg) := by
  simp [evalStmt, hc, reqVal, bind, Except.bind]

/-- `f(args)`: the callee's state, its value discarded. -/
theorem call_eq (st st' : State) (f : String) (args : List GoExpr) (vs : List GoValue)
    (r : Option GoValue) (calls : Calls) (fuel : Nat)
    (ha : evalArgs st args = some vs) (hc : calls f vs st = .ok (r, st')) :
    evalStmt st (.call f args) calls fuel = .ok (st', .fallthrough) := by
  simp [evalStmt, ha, reqVal, hc, bind, Except.bind]

/-- `x = f(args)` with pure arguments and `x` a local not bound after the
    call: `x` is bound to the returned value. -/
theorem callTo_fresh_eq (st st2 : State) (x f : String) (args : List GoExpr) (vs : List GoValue)
    (v : GoValue) (calls : Calls) (fuel : Nat)
    (ha : evalArgs st args = some vs) (hc : calls f vs st = .ok (some v, st2))
    (hx : st2.env.lookup x = none) (hr : v.ptrsBelow st2.frames.length = true) :
    evalStmt st (.callTo (some (.var x)) f args) calls fuel
      = .ok ({ st2 with env := (x, v) :: st2.env }, .fallthrough) := by
  simp only [evalStmt, evalRhsArgs_of_evalArgs st args vs ha, reqVal, resolvePlace,
    Option.map_some, hc, bind, Except.bind]
  rw [writeResult_fresh st2 x _ v hx hr]

/-- `return e`. -/
theorem ret_eq (st : State) (e : GoExpr) (v : GoValue) (calls : Calls) (fuel : Nat)
    (hv : evalExpr st e = some v) (hr : v.ptrsBelow st.frames.length = true) :
    evalStmt st (.ret e) calls fuel = .ok (st, .returned (some v)) := by
  simp [evalStmt, hv, reqVal, reqRet, hr, bind, Except.bind]

/-! ### Statement lists -/

/-- A statement that falls through hands its state to the rest. -/
theorem evalStmtList_cons (st st' : State) (s : GoStmt) (rest : List GoStmt) (calls : Calls)
    (fuel : Nat) (h : evalStmt st s calls fuel = .ok (st', .fallthrough)) :
    evalStmtList st (s :: rest) calls fuel = evalStmtList st' rest calls fuel := by
  simp [evalStmtList, h, bind, Except.bind]

/-- `evalStmtList_append` (Compose/Seq.lean) with the loop fuel a parameter. -/
theorem evalStmtList_append_fuel (st st₁ : State) (s₁ s₂ : List GoStmt) (calls : Calls)
    (fuel : Nat) (h : evalStmtList st s₁ calls fuel = .ok (st₁, .fallthrough)) :
    evalStmtList st (s₁ ++ s₂) calls fuel = evalStmtList st₁ s₂ calls fuel := by
  induction s₁ generalizing st with
  | nil =>
    simp only [evalStmtList, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  | cons s rest ih =>
    rw [List.cons_append]
    simp only [evalStmtList] at h ⊢
    cases hs : evalStmt st s calls fuel with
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

/-! ## Calls -/

theorem unsnoc?_append_singleton {α : Type} : ∀ (l : List α) (a : α),
    unsnoc? (l ++ [a]) = some (l, a)
  | [], _ => rfl
  | x :: xs, a => by
      cases xs with
      | nil => rfl
      | cons y ys =>
        have ih := unsnoc?_append_singleton (y :: ys) a
        simp only [List.cons_append] at ih ⊢
        simp [unsnoc?, ih]

/-- A call whose body leaves the frame stack as it found it: the callee's
    value, and its state with the caller's environment and frames back.

    `hfr` is discharged by computing the body: every statement lemma of this
    file gives a state `{ st with heap := … }` or `{ st with env := … }`,
    and `invoke_eq` itself restores `frames`, so a body built from them (with
    heap pointers only, as on the hashing path) keeps `frames` syntactically
    and `hfr` follows by `rfl` or `simp`. -/
theorem invoke_eq (prog : Program) (calls : Calls) (f : String) (fn : GoFunc)
    (args : List GoValue) (st st' : State) (v : Option GoValue) (env : List (String × GoValue))
    (hf : prog.lookup f = some fn)
    (hd : (allDistinct (fn.params.map Prod.fst) && addrShadowFree (fn.params.map Prod.fst) fn.body)
      = true)
    (he : bindParams (fn.params.map Prod.fst) args = some env)
    (hb : evalStmts { st with env := env, frames := st.frames ++ [st.env] } fn.body calls
      = .ok (st', v))
    (hfr : st'.frames = st.frames ++ [st.env]) :
    invoke prog calls f args st = .ok (v, { st' with env := st.env, frames := st.frames }) := by
  simp only [Bool.and_eq_true] at hd
  simp [invoke, hf, reqVal, hd.1, hd.2, he, hb, hfr, unsnoc?_append_singleton, bind, Except.bind]

/-- `callWith` with fuel left is `invoke` with one unit less. -/
theorem callWith_succ (prog : Program) (n : Nat) :
    callWith prog (n + 1) = fun f args st => invoke prog (callWith prog n) f args st := rfl

/-! ## Stores through a heap-slice index

  `b[k] = e` on a slice is lowered as `.store (.sliceIdx (.var b) k) e`
  (every write of `byteorder.BEPutUint64`). The place resolves, after the
  bound check `k < len`, to element `off + k` of the slice's array. -/

/-- `s[i]` as a place, for a heap slice `s`. -/
theorem resolvePlace_sliceIdx (st : State) (s : String) (c : Nat) (q : List Step)
    (off len cap : Nat) (i : GoExpr) (j : Nat)
    (hp : st.env.lookup s = some (.hslice c q off len cap))
    (hn : natOperand i (evalExpr st i) = some j) (hj : j < len) :
    resolvePlace st (.sliceIdx (.var s) i) = some (.heap c (q ++ [.idx (off + j)])) := by
  simp [resolvePlace, evalExpr, hp, hn, sliceElemLoc, hj]

/-- A write to a heap location at any path. -/
theorem writeLoc_heap_path (st : State) (c : Nat) (path : List Step) (v0 v v1 : GoValue)
    (heap' : List GoValue) (hc : nth? st.heap c = some v0) (hw : writePath v0 path v = some v1)
    (hh : setNth? st.heap c v1 = some heap') :
    writeLoc st (.heap c path) v = some { st with heap := heap' } := by
  simp [writeLoc, hc, hw, hh]

/-- `s[i] = e` for a heap slice `s` and a pure `e`. -/
theorem store_sliceIdx_eq (st st' : State) (s : String) (c : Nat) (q : List Step)
    (off len cap : Nat) (i e : GoExpr) (j : Nat) (v : GoValue) (calls : Calls) (fuel : Nat)
    (hp : st.env.lookup s = some (.hslice c q off len cap))
    (hn : natOperand i (evalExpr st i) = some j) (hj : j < len)
    (hv : evalExpr st e = some v) (hnp : v.hasPtr = false)
    (hw : writeLoc st (.heap c (q ++ [.idx (off + j)])) v = some st') :
    evalStmt st (.store (.sliceIdx (.var s) i) e) calls fuel = .ok (st', .fallthrough) :=
  store_eq st st' _ e v _ calls fuel hv hnp (resolvePlace_sliceIdx st s c q off len cap i j hp hn hj) hw

/-- One step of `writeRange`: the first write, then the rest from the next
    element. -/
theorem writeRange_cons (c : Nat) (q : List Step) (st : State) (k : Nat) (v : GoValue)
    (vs : List GoValue) :
    writeRange c q st k (v :: vs)
      = (writeLoc st (.heap c (q ++ [.idx k])) v).bind (fun st' => writeRange c q st' (k + 1) vs) :=
  rfl

/-! ## Blocks, environments and function bodies -/

/-- Cutting an environment back to its own length changes nothing. -/
theorem scopeOut_self (e : List (String × GoValue)) : scopeOut e.length e = e := by
  simp [scopeOut]

/-- Cutting the bindings a block put in front of `e` back off. -/
theorem scopeOut_append (pre e : List (String × GoValue)) :
    scopeOut e.length (pre ++ e) = e := by
  simp [scopeOut]

/-- Cutting one binding put in front of an environment of length `L`. -/
theorem scopeOut_cons (L : Nat) (b : String × GoValue) (e : List (String × GoValue))
    (h : e.length = L) : scopeOut L (b :: e) = e := by
  subst h; exact scopeOut_append [b] e

/-- `envSet` keeps the length (so a block's assignment to an outer name
    survives `scopeOut`). -/
theorem envSet_length : ∀ (e : List (String × GoValue)) (x : String) (v : GoValue)
    (e' : List (String × GoValue)), envSet e x v = some e' → e'.length = e.length
  | [], _, _, _, h => by simp [envSet] at h
  | (y, w) :: rest, x, v, e', h => by
      by_cases hy : y = x
      · subst hy
        by_cases hk : sameKind w v = true
        · simp [envSet, hk] at h; subst h; rfl
        · simp [envSet, hk] at h
      · have hyx : (y == x) = false := by simp [hy]
        cases h2 : envSet rest x v with
        | none => simp [envSet, hyx, h2] at h
        | some t =>
          simp only [envSet, hyx, h2, Bool.false_eq_true, ite_false, Option.map_some,
            Option.some.injEq] at h
          subst h
          simp [envSet_length rest x v t h2]

/-- A body that returns: `evalStmts` gives the value. -/
theorem evalStmts_of_returned (st st' : State) (ss : List GoStmt) (calls : Calls) (fuel : Nat)
    (v : Option GoValue) (h : evalStmtList st ss calls fuel = .ok (st', .returned v)) :
    evalStmts st ss calls fuel = .ok (st', v) := by
  simp [evalStmts, h, bind, Except.bind]

/-- A body that falls through its end: `evalStmts` gives no value. -/
theorem evalStmts_of_fallthrough (st st' : State) (ss : List GoStmt) (calls : Calls)
    (fuel : Nat) (h : evalStmtList st ss calls fuel = .ok (st', .fallthrough)) :
    evalStmts st ss calls fuel = .ok (st', none) := by
  simp [evalStmts, h, bind, Except.bind]

/-! ## `copy` with each form of left-hand side -/

/-- `copy(dst, src)` with its count discarded. -/
theorem copyTo_none_eq (st st1 : State) (dst src : GoExpr) (dc : Nat) (dp : List Step)
    (doff dlen dcap : Nat) (sc : Nat) (sp : List Step) (soff slen scap : Nat)
    (vs : List GoValue) (calls : Calls) (fuel : Nat)
    (hd : evalExpr st dst = some (.hslice dc dp doff dlen dcap))
    (hs : evalExpr st src = some (.hslice sc sp soff slen scap))
    (hr : readRange st sc sp soff (min dlen slen) = some vs)
    (hw : writeRange dc dp st doff vs = some st1) :
    evalStmt st (.copyTo none dst src) calls fuel = .ok (st1, .fallthrough) :=
  copyTo_eq st st1 st1 none none dst src dc dp doff dlen dcap sc sp soff slen scap vs calls fuel
    rfl hd hs hr hw rfl

/-- `p = copy(dst, src)`, `p` resolving to `l`. -/
theorem copyTo_some_eq (st st1 st2 : State) (p : GoPlace) (l : Loc) (dst src : GoExpr)
    (dc : Nat) (dp : List Step) (doff dlen dcap : Nat) (sc : Nat) (sp : List Step)
    (soff slen scap : Nat) (vs : List GoValue) (calls : Calls) (fuel : Nat)
    (hl : resolvePlace st p = some l)
    (hd : evalExpr st dst = some (.hslice dc dp doff dlen dcap))
    (hs : evalExpr st src = some (.hslice sc sp soff slen scap))
    (hr : readRange st sc sp soff (min dlen slen) = some vs)
    (hw : writeRange dc dp st doff vs = some st1)
    (hres : writeResult st1 (some p) (some l) (intOfLen (min dlen slen)) = .ok st2) :
    evalStmt st (.copyTo (some p) dst src) calls fuel = .ok (st2, .fallthrough) :=
  copyTo_eq st st1 st2 (some p) (some l) dst src dc dp doff dlen dcap sc sp soff slen scap vs
    calls fuel (by simp [hl]) hd hs hr hw hres

/-! ## Tests

  A concrete state shaped like the hashing path's: cell 0 a table of words,
  cell 1 a digest (`h`, `x`, `nx`, `len`, `size`), cell 2 a 200-byte message
  with `p` a slice of it at offset 37, cell 3 an empty cell for `append`,
  and cell 4 a heap-declared 16-byte local. Each lemma is instantiated on it
  (`example`), and the same conclusion is checked on the concrete run
  (`#guard`). -/

/-- `n` bytes, the `i`-th being `a * i + b`. -/
def slBytes (n a b : Nat) : List GoValue := (List.range n).map fun i => .u8 (UInt8.ofNat (a * i + b))

/-- The digest's `h`. -/
def slH : List GoValue := (List.range 8).map fun i => .u64 (UInt64.ofNat (i + 1))

/-- The digest's fields. -/
def slFields : List (String × GoValue) :=
  [("h", .arr slH), ("x", .arr (slBytes 128 1 0)), ("nx", .i64 5), ("len", .u64 3), ("size", .i64 64)]

/-- The message cell's bytes. -/
def slMsg : List GoValue := slBytes 200 3 1

/-- The environment, with `j` bound to `jv`. -/
def slEnv (jv : GoValue) : List (String × GoValue) :=
  [("d", .hptr 1 []), ("p", .hslice 2 [] 37 128 163), ("j", jv), ("q", .hslice 1 [.fld "x"] 0 128 128),
   ("in", .hslice 3 [] 0 0 0), ("tmp", .hptr 4 []), ("w16", .arr (slBytes 16 2 1))]

/-- The heap, with the digest's fields `fs` and the local's bytes `t`. -/
def slHeap (fs : List (String × GoValue)) (t : List GoValue) : List GoValue :=
  [.arr ((List.range 4).map fun i => .u64 (UInt64.ofNat (i * 7))), .strct fs, .arr slMsg, .arr [], .arr t]

def slSt : State :=
  { env := slEnv (.i64 5), store := { arrays := fun _ => #[] }, heap := slHeap slFields (slBytes 16 0 0) }

/-- A run's environment, heap, frames and flow, when it is `.ok`. -/
def slSum : Except GoPanic (State × Flow) →
    Option (List (String × GoValue) × List GoValue × List (List (String × GoValue)) × Flow)
  | .ok (s, fl) => some (s.env, s.heap, s.frames, fl)
  | .error _ => none

/-- The message a run panicked with, if it did. -/
def slPanic : Except GoPanic (State × Flow) → Option String
  | .error (.msg m) => some m
  | _ => none

/-! ### Numbers and expressions -/

#guard (Int64.ofNat 200).toInt == 200
example : (Int64.ofNat 200).toInt = 200 := toInt_ofNat_of_lt 200 (by omega)

#guard natOperand (.var "j") (evalExpr slSt (.var "j")) == some 5
example : natOperand (.var "j") (evalExpr slSt (.var "j")) = some 5 :=
  natOperand_i64 slSt (.var "j") 5 rfl (by omega)

#guard natOperand (.load (.fld (.deref (.var "d")) "len"))
    (evalExpr slSt (.load (.fld (.deref (.var "d")) "len"))) == some 3
example : natOperand (.load (.fld (.deref (.var "d")) "len"))
    (evalExpr slSt (.load (.fld (.deref (.var "d")) "len"))) = some (3 : UInt64).toNat :=
  natOperand_u64 slSt _ 3 rfl

#guard evalExpr slSt (.len (.var "p")) == some (.i64 (Int64.ofNat 128))
example : evalExpr slSt (.len (.var "p")) = some (.i64 (Int64.ofNat 128)) :=
  evalExpr_len_hslice slSt "p" 2 [] 37 128 163 rfl (by omega)

#guard readRange slSt 2 [] 37 128 == some ((slMsg.drop 37).take 128)
example : readRange slSt 2 [] 37 128 = some ((slMsg.drop 37).take 128) :=
  readRange_eq slSt 2 [] 37 128 (.arr slMsg) slMsg rfl rfl (by simp [slMsg, slBytes])

-- An element at offset 37 of the message cell, and one of the digest's field path.
#guard evalExpr slSt (.index (.var "p") (.var "j")) == nth? ((slMsg.drop 37).take 128) 5
#guard evalExpr slSt (.index (.var "p") (.var "j")) == some (.u8 (UInt8.ofNat (3 * 42 + 1)))
example : evalExpr slSt (.index (.var "p") (.var "j")) = nth? ((slMsg.drop 37).take 128) 5 :=
  evalExpr_index_hslice slSt "p" 2 [] 37 128 163 _ (.var "j") 5 rfl
    (readRange_eq slSt 2 [] 37 128 (.arr slMsg) slMsg rfl rfl (by simp [slMsg, slBytes]))
    rfl (by omega) (by omega)
#guard evalExpr slSt (.index (.var "q") (.lit 7)) == nth? (((slBytes 128 1 0).drop 0).take 128) 7
example : evalExpr slSt (.index (.var "q") (.lit 7)) = nth? (((slBytes 128 1 0).drop 0).take 128) 7 :=
  evalExpr_index_hslice_nat slSt "q" 1 [.fld "x"] 0 128 128 _ (.lit 7) 7 rfl
    (readRange_eq slSt 1 [.fld "x"] 0 128 (.strct slFields) (slBytes 128 1 0) rfl rfl
      (by simp [slBytes]))
    rfl (by omega)

#guard evalExpr slSt (.slice (.var "p") (.lit 10) (.len (.var "p")))
  == some (.hslice 2 [] (37 + 10) (128 - 10) (163 - 10))
example : evalExpr slSt (.slice (.var "p") (.lit 10) (.len (.var "p")))
    = some (.hslice 2 [] (37 + 10) (128 - 10) (163 - 10)) :=
  evalExpr_slice_hslice slSt "p" 2 [] 37 128 163 _ _ 10 128 rfl rfl rfl (by omega) (by omega)

#guard evalExpr slSt (.slice (.addr (.fld (.deref (.var "d")) "x")) (.lit 5) (.lit 128))
  == some (.hslice 1 [.fld "x"] 5 (128 - 5) ((slBytes 128 1 0).length - 5))
example : evalExpr slSt (.slice (.addr (.fld (.deref (.var "d")) "x")) (.lit 5) (.lit 128))
    = some (.hslice 1 [.fld "x"] 5 (128 - 5) ((slBytes 128 1 0).length - 5)) :=
  evalExpr_slice_field slSt "d" "x" 1 slFields _ _ _ 5 128 rfl rfl rfl rfl rfl (by omega)
    (by simp [slBytes])

#guard evalExpr slSt (.slice (.addr (.deref (.var "tmp"))) (.lit 0) (.lit 16))
  == some (.hslice 4 [] 0 (16 - 0) ((slBytes 16 0 0).length - 0))
example : evalExpr slSt (.slice (.addr (.deref (.var "tmp"))) (.lit 0) (.lit 16))
    = some (.hslice 4 [] 0 (16 - 0) ((slBytes 16 0 0).length - 0)) :=
  evalExpr_slice_deref slSt "tmp" 4 _ _ _ 0 16 rfl rfl rfl rfl (by omega) (by simp [slBytes])

#guard evalExpr slSt (.load (.fld (.deref (.var "d")) "nx")) == slFields.lookup "nx"
#guard evalExpr slSt (.load (.fld (.deref (.var "d")) "nx")) == some (.i64 5)
example : evalExpr slSt (.load (.fld (.deref (.var "d")) "nx")) = slFields.lookup "nx" :=
  evalExpr_load_field slSt "d" "nx" 1 slFields rfl rfl

#guard evalExpr slSt (.load (.idx (.fld (.deref (.var "d")) "h") (.lit 2))) == nth? slH 2
example : evalExpr slSt (.load (.idx (.fld (.deref (.var "d")) "h") (.lit 2))) = nth? slH 2 :=
  evalExpr_load_field_idx slSt "d" "h" 1 slFields slH (.lit 2) 2 rfl rfl rfl rfl

#guard evalExpr slSt (.load (.deref (.var "tmp"))) == nth? slSt.heap 4
example : evalExpr slSt (.load (.deref (.var "tmp"))) = nth? slSt.heap 4 :=
  evalExpr_load_deref slSt "tmp" 4 rfl

/-! ### Heap ranges -/

/-- The digest's fields after `x[120:122]` is written with `[9, 9]`. -/
def slFieldsW : List (String × GoValue) :=
  [("h", .arr slH), ("x", .arr ((slBytes 128 1 0).take 120 ++ [.u8 9, .u8 9] ++
      (slBytes 128 1 0).drop (120 + 2))), ("nx", .i64 5), ("len", .u64 3), ("size", .i64 64)]

#guard (writeRange 1 [.fld "x"] slSt 120 [.u8 9, .u8 9]).map (·.heap)
  == some (slHeap slFieldsW (slBytes 16 0 0))
example : writeRange 1 [.fld "x"] slSt 120 [.u8 9, .u8 9]
    = some { slSt with heap := slHeap slFieldsW (slBytes 16 0 0) } :=
  writeRange_splice 1 [.fld "x"] [.u8 9, .u8 9] slSt 120 (.strct slFields) (slBytes 128 1 0)
    (.strct slFieldsW) _ rfl rfl (by simp [slBytes]) rfl rfl rfl

/-! ### Statements -/

#guard slSum (evalStmt slSt (.varDecl "t" .uint64) Calls.none 0)
  == slSum (.ok ({ slSt with env := ("t", .u64 0) :: slSt.env }, .fallthrough))
example : evalStmt slSt (.varDecl "t" .uint64) Calls.none 0
    = .ok ({ slSt with env := ("t", .u64 0) :: slSt.env }, .fallthrough) :=
  varDecl_val_eq slSt "t" .uint64 _ Calls.none 0 rfl

#guard slSum (evalStmt slSt (.define "n" (.var "j")) Calls.none 0)
  == slSum (.ok ({ slSt with env := ("n", .i64 5) :: slSt.env }, .fallthrough))
example : evalStmt slSt (.define "n" (.var "j")) Calls.none 0
    = .ok ({ slSt with env := ("n", .i64 5) :: slSt.env }, .fallthrough) :=
  define_val_eq slSt "n" (.var "j") _ Calls.none 0 rfl rfl

#guard slSum (evalStmt slSt (.define "d0" (.newObj (.array 2 .uint64))) Calls.none 0)
  == slSum (.ok ({ slSt with env := ("d0", .hptr 5 []) :: slSt.env,
                             heap := slSt.heap ++ [.arr [.u64 0, .u64 0]] }, .fallthrough))
example : evalStmt slSt (.define "d0" (.newObj (.array 2 .uint64))) Calls.none 0
    = .ok ({ slSt with env := ("d0", .hptr slSt.heap.length []) :: slSt.env,
                       heap := slSt.heap ++ [.arr [.u64 0, .u64 0]] }, .fallthrough) :=
  define_newObj_eq slSt "d0" _ _ Calls.none 0 rfl

#guard slSum (evalStmt slSt (.assign "j" (.conv .int (.lit 9))) Calls.none 0)
  == slSum (.ok ({ slSt with env := slEnv (.i64 9) }, .fallthrough))
example : evalStmt slSt (.assign "j" (.conv .int (.lit 9))) Calls.none 0
    = .ok ({ slSt with env := slEnv (.i64 9) }, .fallthrough) :=
  assign_eq slSt "j" _ (.i64 9) _ Calls.none 0 rfl rfl rfl

#guard slSum (evalStmt slSt (.compound .add "j" (.conv .int (.lit 1))) Calls.none 0)
  == slSum (.ok ({ slSt with env := slEnv (.i64 6) }, .fallthrough))
example : evalStmt slSt (.compound .add "j" (.conv .int (.lit 1))) Calls.none 0
    = .ok ({ slSt with env := slEnv (.i64 6) }, .fallthrough) :=
  compound_eq slSt .add "j" _ (.i64 6) _ Calls.none 0 rfl rfl

#guard slSum (evalStmt slSt (.varDeclHeap "digest" (.array 2 .byte)) Calls.none 0)
  == slSum (.ok ({ slSt with env := ("digest", .hptr 5 []) :: slSt.env,
                             heap := slSt.heap ++ [.arr [.u8 0, .u8 0]] }, .fallthrough))
example : evalStmt slSt (.varDeclHeap "digest" (.array 2 .byte)) Calls.none 0
    = .ok ({ slSt with env := ("digest", .hptr slSt.heap.length []) :: slSt.env,
                       heap := slSt.heap ++ [.arr [.u8 0, .u8 0]] }, .fallthrough) :=
  varDeclHeap_eq slSt "digest" _ _ Calls.none 0 rfl

/-- The digest's fields with `nx = 7`. -/
def slFieldsNx : List (String × GoValue) :=
  [("h", .arr slH), ("x", .arr (slBytes 128 1 0)), ("nx", .i64 7), ("len", .u64 3), ("size", .i64 64)]

#guard slSum (evalStmt slSt (.store (.fld (.deref (.var "d")) "nx") (.conv .int (.lit 7))) Calls.none 0)
  == slSum (.ok ({ slSt with heap := slHeap slFieldsNx (slBytes 16 0 0) }, .fallthrough))
example : evalStmt slSt (.store (.fld (.deref (.var "d")) "nx") (.conv .int (.lit 7))) Calls.none 0
    = .ok ({ slSt with heap := slHeap slFieldsNx (slBytes 16 0 0) }, .fallthrough) :=
  store_field_eq slSt "d" "nx" 1 _ (.i64 7) (.i64 5) slFields slFieldsNx _ Calls.none 0
    rfl rfl rfl rfl rfl rfl rfl rfl

#guard slSum (evalStmt slSt (.store (.deref (.var "tmp")) (.var "w16")) Calls.none 0)
  == slSum (.ok ({ slSt with heap := slHeap slFields (slBytes 16 2 1) }, .fallthrough))
example : evalStmt slSt (.store (.deref (.var "tmp")) (.var "w16")) Calls.none 0
    = .ok ({ slSt with heap := slHeap slFields (slBytes 16 2 1) }, .fallthrough) :=
  store_deref_eq slSt "tmp" 4 _ (.arr (slBytes 16 2 1)) (.arr (slBytes 16 0 0)) _ Calls.none 0
    rfl rfl rfl rfl rfl rfl

#guard slSum (evalStmt slSt (.store (.idx (.deref (.var "tmp")) (.lit 0)) (.conv .byte (.lit 128)))
    Calls.none 0)
  == slSum (.ok ({ slSt with heap := slHeap slFields (.u8 128 :: (slBytes 16 0 0).drop 1) },
      .fallthrough))
example : evalStmt slSt (.store (.idx (.deref (.var "tmp")) (.lit 0)) (.conv .byte (.lit 128)))
    Calls.none 0
    = .ok ({ slSt with heap := slHeap slFields (.u8 128 :: (slBytes 16 0 0).drop 1) },
      .fallthrough) :=
  store_deref_idx_eq slSt "tmp" 4 _ _ 0 (.u8 128) (.u8 0) (slBytes 16 0 0) _ _ Calls.none 0
    rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- The eight values `storeN` writes, and the digest's fields after. -/
def slNewH : List GoValue := (List.range 8).map fun i => .u64 (UInt64.ofNat (100 + i))
def slFieldsH : List (String × GoValue) :=
  [("h", .arr slNewH), ("x", .arr (slBytes 128 1 0)), ("nx", .i64 5), ("len", .u64 3), ("size", .i64 64)]
def slNewHExprs : List GoExpr := (List.range 8).map fun i => .conv .uint64 (.lit (100 + i))

#guard slSum (evalStmt slSt (.storeN ((List.range 8).map fun k =>
    GoPlace.idx (.fld (.deref (.var "d")) "h") (.lit k)) slNewHExprs) Calls.none 0)
  == slSum (.ok ({ slSt with heap := slHeap slFieldsH (slBytes 16 0 0) }, .fallthrough))
example : evalStmt slSt (.storeN ((List.range slH.length).map fun k =>
    GoPlace.idx (.fld (.deref (.var "d")) "h") (.lit k)) slNewHExprs) Calls.none 0
    = .ok ({ slSt with heap := slHeap slFieldsH (slBytes 16 0 0) }, .fallthrough) :=
  storeN_fields_eq slSt "d" "h" 1 slFields slFieldsH slH slNewH slNewHExprs _ Calls.none 0
    rfl rfl rfl rfl rfl (by simp [slH]) (by simp [slH]) rfl rfl rfl rfl

/-! ### `copy` and `append` -/

/-- The digest's fields after `copy(d.x[120:128], p)`: `x[120..127]` are the
    message bytes `37..44`. -/
def slFieldsC : List (String × GoValue) :=
  [("h", .arr slH), ("x", .arr ((slBytes 128 1 0).take 120 ++ ((slMsg.drop 37).take 8) ++
      (slBytes 128 1 0).drop (120 + ((slMsg.drop 37).take 8).length))),
   ("nx", .i64 5), ("len", .u64 3), ("size", .i64 64)]

#guard slSum (evalStmt slSt (.copyTo (some (.var "%t0"))
    (.slice (.addr (.fld (.deref (.var "d")) "x")) (.lit 120) (.lit 128)) (.var "p")) Calls.none 0)
  == slSum (.ok ({ slSt with heap := slHeap slFieldsC (slBytes 16 0 0),
                             env := ("%t0", .i64 8) :: slSt.env }, .fallthrough))
example : evalStmt slSt (.copyTo (some (.var "%t0"))
    (.slice (.addr (.fld (.deref (.var "d")) "x")) (.lit 120) (.lit 128)) (.var "p")) Calls.none 0
    = .ok ({ slSt with heap := slHeap slFieldsC (slBytes 16 0 0),
                       env := ("%t0", .i64 8) :: slSt.env }, .fallthrough) :=
  copyTo_eq slSt { slSt with heap := slHeap slFieldsC (slBytes 16 0 0) } _ _ _ _ _
    1 [.fld "x"] 120 (128 - 120) ((slBytes 128 1 0).length - 120) 2 [] 37 128 163
    ((slMsg.drop 37).take 8) Calls.none 0
    rfl
    (evalExpr_slice_field slSt "d" "x" 1 slFields _ _ _ 120 128 rfl rfl rfl rfl rfl (by omega)
      (by simp [slBytes]))
    rfl
    (readRange_eq slSt 2 [] 37 (min (128 - 120) 128) (.arr slMsg) slMsg rfl rfl
      (by simp [slMsg, slBytes]))
    (writeRange_splice 1 [.fld "x"] _ slSt 120 (.strct slFields) (slBytes 128 1 0)
      (.strct slFieldsC) _ rfl rfl (by simp [slMsg, slBytes]) rfl rfl rfl)
    rfl

#guard slSum (evalStmt slSt (.appendSpread (.var "%t1") (.var "in")
    (.slice (.addr (.deref (.var "tmp"))) (.lit 0) (.lit 4))) Calls.none 0)
  == slSum (.ok ({ slSt with heap := slSt.heap ++ [.strct [(grownField, .arr (slBytes 4 0 0))]],
                             env := ("%t1", .hslice 5 [.fld grownField] 0 4 4) :: slSt.env },
                  .fallthrough))
example : evalStmt slSt (.appendSpread (.var "%t1") (.var "in")
    (.slice (.addr (.deref (.var "tmp"))) (.lit 0) (.lit 4))) Calls.none 0
    = .ok ({ slSt with heap := slSt.heap ++ [.strct [(grownField, .arr [.u8 0, .u8 0, .u8 0, .u8 0])]],
                       env := ("%t1", .hslice slSt.heap.length [.fld grownField] 0 4 4) :: slSt.env },
            .fallthrough) :=
  appendSpread_empty_eq slSt "%t1" "in" _ 3 4 [] 0 4 16 [.u8 0, .u8 0, .u8 0, .u8 0] Calls.none 0
    rfl rfl rfl rfl (List.cons_ne_nil _ _) rfl rfl

/-! ### Branches, panics, calls, returns, lists -/

/-- `if j > 0 { a := j; j = 0 }`, with an empty `else`. -/
def slIf : GoStmt :=
  .ifElse (.bin .gt (.var "j") (.lit 0)) [.define "a" (.var "j"), .assign "j" (.conv .int (.lit 0))] []

#guard slSum (evalStmt slSt slIf Calls.none 0)
  == slSum (.ok ({ slSt with env := slEnv (.i64 0) }, .fallthrough))
example : evalStmt slSt slIf Calls.none 0
    = .ok ({ ({ slSt with env := ("a", .i64 5) :: slEnv (.i64 0) } : State) with
             env := scopeOut slSt.env.length (("a", .i64 5) :: slEnv (.i64 0)) }, .fallthrough) :=
  ifElse_true slSt { slSt with env := ("a", .i64 5) :: slEnv (.i64 0) } _ _ _ _ Calls.none 0 rfl rfl

/-- The same `if` with `j = 0`: the empty `else` runs. -/
def slSt0 : State := { slSt with env := slEnv (.i64 0) }

#guard slSum (evalStmt slSt0 slIf Calls.none 0) == slSum (.ok (slSt0, .fallthrough))
example : evalStmt slSt0 slIf Calls.none 0
    = .ok ({ slSt0 with env := scopeOut slSt0.env.length slSt0.env }, .fallthrough) :=
  ifElse_false slSt0 slSt0 _ _ _ _ Calls.none 0 rfl rfl

#guard slSum (evalStmt slSt (.ifPanic (.bin .ne (.load (.fld (.deref (.var "d")) "nx")) (.lit 5))
    "d.nx != 0") Calls.none 0) == slSum (.ok (slSt, .fallthrough))
example : evalStmt slSt (.ifPanic (.bin .ne (.load (.fld (.deref (.var "d")) "nx")) (.lit 5))
    "d.nx != 0") Calls.none 0 = .ok (slSt, .fallthrough) :=
  ifPanic_false slSt _ _ Calls.none 0 rfl

#guard slPanic (evalStmt slSt (.ifPanic (.bin .ne (.load (.fld (.deref (.var "d")) "nx")) (.lit 0))
    "d.nx != 0") Calls.none 0) == some "d.nx != 0"
example : evalStmt slSt (.ifPanic (.bin .ne (.load (.fld (.deref (.var "d")) "nx")) (.lit 0))
    "d.nx != 0") Calls.none 0 = .error (.msg "d.nx != 0") :=
  ifPanic_true slSt _ _ Calls.none 0 rfl

/-- Calls with one function, `id`, returning its one argument. -/
def slCalls : Calls := fun f vs st =>
  match f, vs with
  | "id", [v] => .ok (some v, st)
  | _, _ => .error .typeError

#guard slSum (evalStmt slSt (.call "id" [.var "j"]) slCalls 0) == slSum (.ok (slSt, .fallthrough))
example : evalStmt slSt (.call "id" [.var "j"]) slCalls 0 = .ok (slSt, .fallthrough) :=
  call_eq slSt slSt "id" _ [.i64 5] (some (.i64 5)) slCalls 0 rfl rfl

#guard slSum (evalStmt slSt (.callTo (some (.var "r")) "id" [.var "j"]) slCalls 0)
  == slSum (.ok ({ slSt with env := ("r", .i64 5) :: slSt.env }, .fallthrough))
example : evalStmt slSt (.callTo (some (.var "r")) "id" [.var "j"]) slCalls 0
    = .ok ({ slSt with env := ("r", .i64 5) :: slSt.env }, .fallthrough) :=
  callTo_fresh_eq slSt slSt "r" "id" _ [.i64 5] (.i64 5) slCalls 0 rfl rfl rfl rfl

#guard slSum (evalStmt slSt (.ret (.var "j")) Calls.none 0)
  == slSum (.ok (slSt, .returned (some (.i64 5))))
example : evalStmt slSt (.ret (.var "j")) Calls.none 0 = .ok (slSt, .returned (some (.i64 5))) :=
  ret_eq slSt _ _ Calls.none 0 rfl rfl

#guard slSum (evalStmtList slSt [.define "n" (.var "j"), .ret (.var "n")] Calls.none 0)
  == slSum (evalStmtList { slSt with env := ("n", .i64 5) :: slSt.env } [.ret (.var "n")] Calls.none 0)
example : evalStmtList slSt [.define "n" (.var "j"), .ret (.var "n")] Calls.none 0
    = evalStmtList { slSt with env := ("n", .i64 5) :: slSt.env } [.ret (.var "n")] Calls.none 0 :=
  evalStmtList_cons slSt _ _ _ Calls.none 0 rfl

#guard slSum (evalStmtList slSt ([.define "n" (.var "j")] ++ [.ret (.var "n")]) Calls.none 0)
  == slSum (evalStmtList { slSt with env := ("n", .i64 5) :: slSt.env } [.ret (.var "n")] Calls.none 0)
example : evalStmtList slSt ([.define "n" (.var "j")] ++ [.ret (.var "n")]) Calls.none 0
    = evalStmtList { slSt with env := ("n", .i64 5) :: slSt.env } [.ret (.var "n")] Calls.none 0 :=
  evalStmtList_append_fuel slSt _ _ _ Calls.none 0 rfl

/-! ### Calls through a program -/

#guard unsnoc? [1, 2, 3] == some ([1, 2], 3)
example : unsnoc? ([1, 2] ++ [3]) = some ([1, 2], 3) := unsnoc?_append_singleton [1, 2] 3

/-- A program of one function, `inc(a int) int { return a + 1 }`. -/
def slProg : Program := [("inc", ⟨[("a", .int)], [.ret (.bin .add (.var "a") (.lit 1))]⟩)]

/-- A call's value and the caller's environment, heap and frames after it. -/
def slCallSum : Except GoPanic (Option GoValue × State) →
    Option (Option GoValue × List (String × GoValue) × List GoValue × List (List (String × GoValue)))
  | .ok (v, s) => some (v, s.env, s.heap, s.frames)
  | .error _ => none

#guard slCallSum (invoke slProg Calls.none "inc" [.i64 2] slSt)
  == slCallSum (.ok (some (.i64 3), slSt))
example : invoke slProg Calls.none "inc" [.i64 2] slSt
    = .ok (some (.i64 3), { ({ slSt with env := [("a", .i64 2)], frames := slSt.frames ++ [slSt.env] }
        : State) with env := slSt.env, frames := slSt.frames }) :=
  invoke_eq slProg Calls.none "inc" _ [.i64 2] slSt _ (some (.i64 3)) [("a", .i64 2)]
    rfl rfl rfl rfl rfl

#guard slCallSum (callWith slProg 1 "inc" [.i64 2] slSt)
  == slCallSum (invoke slProg (callWith slProg 0) "inc" [.i64 2] slSt)
example : callWith slProg 1 = fun f args st => invoke slProg (callWith slProg 0) f args st :=
  callWith_succ slProg 0

/-! ### Stores through a slice index -/

/-- The message after `p[3] = 200`: element `37 + 3` of the cell. -/
def slMsgW : List GoValue := slMsg.take 40 ++ [.u8 200] ++ slMsg.drop 41

/-- A resolved heap location as a cell and a path (`Loc` has no `BEq`). -/
def slLoc : Option Loc → Option (Nat × List Step)
  | some (.heap c q) => some (c, q)
  | _ => none

#guard slLoc (resolvePlace slSt (.sliceIdx (.var "p") (.lit 3))) == some (2, [] ++ [.idx (37 + 3)])
example : resolvePlace slSt (.sliceIdx (.var "p") (.lit 3)) = some (.heap 2 ([] ++ [.idx (37 + 3)])) :=
  resolvePlace_sliceIdx slSt "p" 2 [] 37 128 163 (.lit 3) 3 rfl rfl (by omega)
-- Past `len` the place does not resolve, though the cell has the element.
#guard slLoc (resolvePlace slSt (.sliceIdx (.var "p") (.lit 128))) == none
#guard (resolvePlace slSt (.sliceIdx (.var "p") (.lit 128))).isNone

#guard slSum (evalStmt slSt (.store (.sliceIdx (.var "p") (.lit 3)) (.conv .byte (.lit 200)))
    Calls.none 0)
  == slSum (.ok ({ slSt with heap := [.arr ((List.range 4).map fun i => .u64 (UInt64.ofNat (i * 7))),
      .strct slFields, .arr slMsgW, .arr [], .arr (slBytes 16 0 0)] }, .fallthrough))
example : evalStmt slSt (.store (.sliceIdx (.var "p") (.lit 3)) (.conv .byte (.lit 200)))
    Calls.none 0
    = .ok ({ slSt with heap := [.arr ((List.range 4).map fun i => .u64 (UInt64.ofNat (i * 7))),
      .strct slFields, .arr slMsgW, .arr [], .arr (slBytes 16 0 0)] }, .fallthrough) :=
  store_sliceIdx_eq slSt _ "p" 2 [] 37 128 163 (.lit 3) _ 3 (.u8 200) Calls.none 0
    rfl rfl (by omega) rfl rfl
    (writeLoc_heap_path slSt 2 _ (.arr slMsg) _ (.arr slMsgW) _ rfl rfl rfl)

/-- The digest's fields after `q[5] = 7`, `q` being `d.x[:]`. -/
def slFieldsQ : List (String × GoValue) :=
  [("h", .arr slH), ("x", .arr ((slBytes 128 1 0).take 5 ++ [.u8 7] ++ (slBytes 128 1 0).drop 6)),
   ("nx", .i64 5), ("len", .u64 3), ("size", .i64 64)]

#guard slLoc (resolvePlace slSt (.sliceIdx (.var "q") (.lit 5))) == some (1, [.fld "x"] ++ [.idx (0 + 5)])
example : resolvePlace slSt (.sliceIdx (.var "q") (.lit 5)) = some (.heap 1 ([.fld "x"] ++ [.idx (0 + 5)])) :=
  resolvePlace_sliceIdx slSt "q" 1 [.fld "x"] 0 128 128 (.lit 5) 5 rfl rfl (by omega)

#guard slSum (evalStmt slSt (.store (.sliceIdx (.var "q") (.lit 5)) (.conv .byte (.lit 7))) Calls.none 0)
  == slSum (.ok ({ slSt with heap := slHeap slFieldsQ (slBytes 16 0 0) }, .fallthrough))
example : evalStmt slSt (.store (.sliceIdx (.var "q") (.lit 5)) (.conv .byte (.lit 7))) Calls.none 0
    = .ok ({ slSt with heap := slHeap slFieldsQ (slBytes 16 0 0) }, .fallthrough) :=
  store_sliceIdx_eq slSt _ "q" 1 [.fld "x"] 0 128 128 (.lit 5) _ 5 (.u8 7) Calls.none 0
    rfl rfl (by omega) rfl rfl
    (writeLoc_heap_path slSt 1 _ (.strct slFields) _ (.strct slFieldsQ) _ rfl rfl rfl)

-- Two stores in a row are one `writeRange`, then `writeRange_splice`.
#guard (writeRange 1 [.fld "x"] slSt 120 [.u8 9, .u8 9]).map (·.heap)
  == ((writeLoc slSt (.heap 1 ([.fld "x"] ++ [.idx 120])) (.u8 9)).bind
      (fun s => writeRange 1 [.fld "x"] s 121 [.u8 9])).map (·.heap)
example : writeRange 1 [.fld "x"] slSt 120 [.u8 9, .u8 9]
    = (writeLoc slSt (.heap 1 ([.fld "x"] ++ [.idx 120])) (.u8 9)).bind
      (fun s => writeRange 1 [.fld "x"] s 121 [.u8 9]) :=
  writeRange_cons 1 [.fld "x"] slSt 120 (.u8 9) [.u8 9]

/-! ### Blocks and bodies -/

#guard scopeOut slSt.env.length slSt.env == slSt.env
example : scopeOut slSt.env.length slSt.env = slSt.env := scopeOut_self slSt.env
#guard scopeOut (slEnv (.i64 0)).length (("a", .i64 5) :: slEnv (.i64 0)) == slEnv (.i64 0)
example : scopeOut (slEnv (.i64 0)).length (("a", .i64 5) :: slEnv (.i64 0)) = slEnv (.i64 0) :=
  scopeOut_cons _ _ _ rfl
#guard scopeOut (slEnv (.i64 0)).length ([("a", .i64 5), ("b", .i64 6)] ++ slEnv (.i64 0))
  == slEnv (.i64 0)
example : scopeOut (slEnv (.i64 0)).length ([("a", .i64 5), ("b", .i64 6)] ++ slEnv (.i64 0))
    = slEnv (.i64 0) := scopeOut_append _ _
#guard (envSet slSt.env "j" (.i64 9)).map List.length == some slSt.env.length
example : (slEnv (.i64 9)).length = slSt.env.length :=
  envSet_length slSt.env "j" (.i64 9) (slEnv (.i64 9)) rfl

#guard slCallSum ((evalStmts slSt [.ret (.var "j")] Calls.none 0).map fun (s, v) => (v, s))
  == slCallSum (.ok (some (.i64 5), slSt))
example : evalStmts slSt [.ret (.var "j")] Calls.none 0 = .ok (slSt, some (.i64 5)) :=
  evalStmts_of_returned slSt slSt _ Calls.none 0 _ rfl
#guard slCallSum ((evalStmts slSt [] Calls.none 0).map fun (s, v) => (v, s))
  == slCallSum (.ok (none, slSt))
example : evalStmts slSt [] Calls.none 0 = .ok (slSt, none) :=
  evalStmts_of_fallthrough slSt slSt _ Calls.none 0 rfl

/-! ### `copy` into a field, and with its count discarded

  `d.nx = copy(d.x[0:128], p)`: the count is written into the cell that the
  copy has just changed, so `writeResult_loc`'s `writeLoc_field` reads the
  fields `writeRange_splice` left. -/

/-- The digest's fields after the copy, before and after the count. -/
def slFieldsX : List (String × GoValue) :=
  [("h", .arr slH), ("x", .arr ((slBytes 128 1 0).take 0 ++ ((slMsg.drop 37).take 128) ++
      (slBytes 128 1 0).drop (0 + ((slMsg.drop 37).take 128).length))),
   ("nx", .i64 5), ("len", .u64 3), ("size", .i64 64)]
def slFieldsXN : List (String × GoValue) :=
  [("h", .arr slH), ("x", .arr ((slBytes 128 1 0).take 0 ++ ((slMsg.drop 37).take 128) ++
      (slBytes 128 1 0).drop (0 + ((slMsg.drop 37).take 128).length))),
   ("nx", .i64 (Int64.ofNat 128)), ("len", .u64 3), ("size", .i64 64)]

#guard slSum (evalStmt slSt (.copyTo (some (.fld (.deref (.var "d")) "nx"))
    (.slice (.addr (.fld (.deref (.var "d")) "x")) (.lit 0) (.lit 128)) (.var "p")) Calls.none 0)
  == slSum (.ok ({ slSt with heap := slHeap slFieldsXN (slBytes 16 0 0) }, .fallthrough))
set_option maxRecDepth 4000 in
example : evalStmt slSt (.copyTo (some (.fld (.deref (.var "d")) "nx"))
    (.slice (.addr (.fld (.deref (.var "d")) "x")) (.lit 0) (.lit 128)) (.var "p")) Calls.none 0
    = .ok ({ slSt with heap := slHeap slFieldsXN (slBytes 16 0 0) }, .fallthrough) :=
  copyTo_some_eq slSt { slSt with heap := slHeap slFieldsX (slBytes 16 0 0) } _ _
    (.heap 1 [.fld "nx"]) _ _ 1 [.fld "x"] 0 (128 - 0) ((slBytes 128 1 0).length - 0)
    2 [] 37 128 163 ((slMsg.drop 37).take 128) Calls.none 0
    rfl
    (evalExpr_slice_field slSt "d" "x" 1 slFields _ _ _ 0 128 rfl rfl rfl rfl rfl (by omega)
      (by simp [slBytes]))
    rfl
    (readRange_eq slSt 2 [] 37 (min (128 - 0) 128) (.arr slMsg) slMsg rfl rfl
      (by simp [slMsg, slBytes]))
    (writeRange_splice 1 [.fld "x"] _ slSt 0 (.strct slFields) (slBytes 128 1 0)
      (.strct slFieldsX) _ rfl rfl (by simp [slMsg, slBytes]) rfl rfl rfl)
    (writeResult_loc _ _ _ _ (.i64 (Int64.ofNat 128)) (fun _ h => by cases h) rfl
      (writeLoc_field _ 1 slFieldsX slFieldsXN "nx" (.i64 5) _ _ rfl rfl rfl rfl rfl))

#guard slSum (evalStmt slSt (.copyTo none
    (.slice (.addr (.fld (.deref (.var "d")) "x")) (.lit 120) (.lit 128)) (.var "p")) Calls.none 0)
  == slSum (.ok ({ slSt with heap := slHeap slFieldsC (slBytes 16 0 0) }, .fallthrough))
example : evalStmt slSt (.copyTo none
    (.slice (.addr (.fld (.deref (.var "d")) "x")) (.lit 120) (.lit 128)) (.var "p")) Calls.none 0
    = .ok ({ slSt with heap := slHeap slFieldsC (slBytes 16 0 0) }, .fallthrough) :=
  copyTo_none_eq slSt _ _ _ 1 [.fld "x"] 120 (128 - 120) ((slBytes 128 1 0).length - 120)
    2 [] 37 128 163 ((slMsg.drop 37).take 8) Calls.none 0
    (evalExpr_slice_field slSt "d" "x" 1 slFields _ _ _ 120 128 rfl rfl rfl rfl rfl (by omega)
      (by simp [slBytes]))
    rfl
    (readRange_eq slSt 2 [] 37 (min (128 - 120) 128) (.arr slMsg) slMsg rfl rfl
      (by simp [slMsg, slBytes]))
    (writeRange_splice 1 [.fld "x"] _ slSt 120 (.strct slFields) (slBytes 128 1 0)
      (.strct slFieldsC) _ rfl rfl (by simp [slMsg, slBytes]) rfl rfl rfl)

end Go.Compose
