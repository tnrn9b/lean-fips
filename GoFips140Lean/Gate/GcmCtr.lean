/-
  Gate/GcmCtr.lean — counter mode: `subtle.XORBytes` by its contract,
  `gcmInc32` and `gcmCounterCryptGeneric` from any state, against
  SP 800-38D's `inc_32` and `GCTR` (theorem 3).

  * `XorBytesSpec prog` is `XORBytes`' contract in Go's terms, over heap
    slices: when each of `x` and `y` is in another cell or path than `dst`,
    starts at `dst`'s first element, or misses `dst`'s first `n` elements
    (`XorOk`), with `n = min(len x, len y) ≤ len dst`, the call returns `n`
    and writes `x[i] ^ y[i]` to `dst[i]` for `i < n` (`writeRange`), nothing
    else changed. No statement names the declared function:
    `xorBytesSpec_of_lookup` proves the contract from the lookup of the
    literal body, and `xorBytesSpec_gcm` gets that lookup from
    `lookup_xorBytes` (Gate/GcmBody.lean). The counter-mode theorems take
    `XorBytesSpec gcmProg` as a hypothesis.
  * `gcmInc32_call`: the counter block becomes `ofBlock (inc32 (toBlock b))`
    (`inc32_bytes`: the first twelve bytes kept, the last four the big-endian
    word plus one, modulo `2^32`).
  * `gstep`/`gpre` are `gctr`'s fold one step at a time (`gctr_gpre`): the
    counter after `j` steps is `inc32` applied `j` times (`gpre_fst`), the
    output `min(16 j, len X)` bytes (`gpre_len`).
  * The three calls of one block (`ctr_enc`, `ctr_inc`, `ctr_xor`) over any
    environment that binds the names; `ctr_step` puts them together for the
    invariant of the loop: `out`'s array is `os` with the output so far
    spliced in at its offset (`spliceAt`), the counter block the reference's,
    the mask the last cell. `src_window` reads the rest of `src` as it was,
    whether `src` is `out`'s array (the same offset, before it or after it)
    or elsewhere.
  * `gcmCounterCrypt_call` (theorem 3): the loop over full blocks by
    `forCond_pure_idx`, then the partial block; `out` holds `GCTR` from its
    offset, the counter is `inc32` applied once per block, the partial one
    included, and the heap gains the mask's cell.
  * The checks run `XORBytes` on go1.24.7's `xor` vectors, `gcmInc32` across
    the 32-bit wrap, and counter mode on go1.24.7's `ctr` vectors and on
    0, 1, 15, 16, 17 and 33 bytes, into a separate `out`, in place, and in
    place at byte 16 of a larger cell.
-/
import GoFips140Lean.Gate.GcmGhash

namespace Go.Gate.GcmCtr

open Go Go.Compose Go.Gate.GcmBody Go.Gate.GcmField Go.Gate.GcmGhash
open Go.Gate.AesBody Go.Gate.AesCipher
open Go.Phase2.GCM (gcmProg)
open Go.Spec.GCM (Block toBlock ofBlock inc32)
open Go.Gate.AesWords (be32 beBytes32)
open Go.Gate.AesTables (packW)
open Go.Gate.AesDeps (bxValue blockOf)
open Go.Gate.Sha512Put (bind_eq_some_inv sameKindList_u8)

set_option autoImplicit false

/-! ## `XORBytes` -/

/-- `x` may be read while `dst` is written: in another cell or path, at
    `dst`'s first element, or not meeting `dst`'s first `n` elements. -/
def xorOkB (d x : GoValue) (n : Nat) : Bool :=
  match d, x with
  | .hslice cd qd od _ _, .hslice cx qx ox _ _ =>
      disj (.idx cx :: qx) (.idx cd :: qd) ||
        (cx == cd && qx == qd && (ox == od || decide (ox + n ≤ od) || decide (od + n ≤ ox)))
  | _, _ => false

def XorOk (d x : GoValue) (n : Nat) : Prop := xorOkB d x n = true

theorem xorOk_iff (cd : Nat) (qd : List Step) (od ld capd : Nat) (cx : Nat) (qx : List Step)
    (ox lx capx n : Nat) :
    XorOk (.hslice cd qd od ld capd) (.hslice cx qx ox lx capx) n ↔
      disj (.idx cx :: qx) (.idx cd :: qd) = true ∨
        (cx = cd ∧ qx = qd ∧ (ox = od ∨ ox + n ≤ od ∨ od + n ≤ ox)) := by
  simp [XorOk, xorOkB, and_assoc, or_assoc]

theorem writeLoc_heap_with (st : State) (e : List (String × GoValue))
    (fs : List (List (String × GoValue))) (c : Nat) (p : List Step) (v : GoValue) :
    writeLoc { st with env := e, frames := fs } (.heap c p) v
      = (writeLoc st (.heap c p) v).map (fun s => { s with env := e, frames := fs }) := by
  simp only [writeLoc]
  cases nth? st.heap c with
  | none => rfl
  | some a =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases writePath a p v with
    | none => rfl
    | some w =>
      simp only [Option.bind_some]
      cases setNth? st.heap c w <;> rfl

theorem writeRange_append (c : Nat) (q : List Step) :
    ∀ (vs ws : List GoValue) (st : State) (k : Nat),
      writeRange c q st k (vs ++ ws)
        = (writeRange c q st k vs).bind (fun s => writeRange c q s (k + vs.length) ws)
  | [], ws, st, k => by simp [writeRange]
  | v :: vs, ws, st, k => by
      rw [List.cons_append, writeRange_cons, writeRange_cons]
      cases writeLoc st (.heap c (q ++ [.idx k])) v with
      | none => rfl
      | some s1 =>
        simp only [Option.bind_some]
        rw [writeRange_append c q vs ws s1 (k + 1)]
        simp [Nat.add_assoc, Nat.add_comm 1]

/-- Writing a prefix of bytes over a byte range: the change at the cell. -/
theorem wr_prefix (st : State) (cd : Nat) (qd : List Step) (od : Nat) (es : List GoValue)
    (zs us : List UInt8)
    (hes : readPath (.arr st.heap) (.idx cd :: qd) = some (.arr es))
    (hl : od + zs.length ≤ es.length) (hds : (es.drop od).take zs.length = us.map .u8)
    (hus : us.length = zs.length) :
    ∃ hp, modP (.arr st.heap) (.idx cd :: qd)
        (fun _ => some (.arr (es.take od ++ zs.map .u8 ++ es.drop (od + zs.length))))
        = some (.arr hp) ∧
      writeRange cd qd st od (zs.map .u8) = some { st with heap := hp } := by
  rw [readPath_arr] at hes
  obtain ⟨v0, hv0, hq⟩ := bind_eq_some_inv hes
  obtain ⟨v1, hm⟩ := modP_of_read qd v0
    (fun _ => some (.arr (es.take od ++ zs.map .u8 ++ es.drop (od + zs.length)))) (.arr es) _ hq rfl
  obtain ⟨hp, hs⟩ := setNth?_of_nth? st.heap cd v0 v1 hv0
  refine ⟨hp, modP_arr_of hv0 hm hs, ?_⟩
  refine writeRange_splice cd qd (zs.map .u8) st od v0 es v1 hp hv0 hq (by simp; omega) ?_
    (by simpa using hm) hs
  rw [List.length_map, hds]
  exact sameKindList_u8 _ _ hus

theorem splice_get {α : Type} (es M : List α) (od i k : Nat) (hM : M.length = i)
    (hod : od ≤ es.length) (hk : k < od ∨ od + i ≤ k) :
    (es.take od ++ M ++ es.drop (od + i))[k]? = es[k]? := by
  rcases hk with hk | hk
  · rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
      List.getElem?_take_of_lt hk]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
    congr 1
    simp only [List.length_append, List.length_take, hM]
    omega

theorem readPath_idx1 (es : List GoValue) (k : Nat) :
    readPath (.arr es) [.idx k] = nth? es k := by
  rw [readPath_arr]
  cases nth? es k <;> rfl

/-- Element `o + i` of a range `XORBytes` reads, after its first `i` bytes of
    `dst` are written: as before. -/
theorem xor_read (hp hp' : List GoValue) (cd : Nat) (qd : List Step) (od ld capd : Nat)
    (es M : List GoValue) (i n : Nat)
    (hes : readPath (.arr hp) (.idx cd :: qd) = some (.arr es))
    (hM : M.length = i) (hin : i < n) (hn : od + n ≤ es.length)
    (hm : modP (.arr hp) (.idx cd :: qd) (fun _ => some (.arr (es.take od ++ M ++ es.drop (od + i))))
      = some (.arr hp'))
    (c : Nat) (q : List Step) (o l cap : Nat) (ex : List GoValue)
    (hx : readPath (.arr hp) (.idx c :: q) = some (.arr ex))
    (hok : XorOk (.hslice cd qd od ld capd) (.hslice c q o l cap) n) :
    readPath (.arr hp') (.idx c :: (q ++ [.idx (o + i)])) = nth? ex (o + i) := by
  rw [← List.cons_append, readPath_append]
  rcases (xorOk_iff cd qd od ld capd c q o l cap n).mp hok with hd | ⟨rfl, rfl, ho⟩
  · rw [readPath_modP_disj (.idx cd :: qd) (.idx c :: q) _ _ _ (by rw [disj_symm]; exact hd) hm,
      hx]
    simp only [Option.bind_some]
    exact readPath_idx1 ex (o + i)
  · obtain ⟨a, b, ha, hb, hr⟩ := readPath_modP _ _ _ _ hm
    rw [hes] at ha
    cases ha
    simp only [Option.some.injEq] at hb
    rw [hx] at hes
    cases hes
    rw [hr, ← hb]
    simp only [Option.bind_some]
    simp only [readPath_idx1, nth?_eq_getElem?]
    exact splice_get _ M od i (o + i) hM (by omega) (by omega)

theorem nth_of_take_drop (ex : List GoValue) (o l i : Nat) (vs : List UInt8)
    (h : (ex.drop o).take l = vs.map .u8) (hvl : vs.length = l) (hi : i < l) :
    nth? ex (o + i) = some (.u8 (vs.getD i 0)) := by
  have e := congrArg (fun L => L[i]?) h
  simp only [List.getElem?_take, hi, ite_true, List.getElem?_drop, List.getElem?_map] at e
  rw [nth?_eq_getElem?, e, List.getElem?_eq_getElem (show i < vs.length by omega)]
  simp [List.getD, List.getElem?_eq_getElem (show i < vs.length by omega)]

theorem take_sub (es : List GoValue) (od ld j : Nat) (ds : List UInt8)
    (h : ds.map .u8 = (es.drop od).take ld) (hj : j ≤ ld) :
    (es.drop od).take j = (ds.take j).map .u8 := by
  rw [List.map_take, h, List.take_take, Nat.min_eq_left hj]

theorem readPath_of_range {st : State} {c : Nat} {q : List Step} {o l : Nat} {vs : List GoValue}
    (h : readRange st c q o l = some vs) :
    ∃ es, readPath (.arr st.heap) (.idx c :: q) = some (.arr es) ∧ o + l ≤ es.length ∧
      vs = (es.drop o).take l := by
  obtain ⟨v0, es, hc, hq, hl, rfl⟩ := readRange_inv h
  exact ⟨es, by simp [readPath_arr, hc, hq], hl, rfl⟩

/-- `p[j]`, `p` a heap slice and `j` an `int` local: the element's location
    read. -/
theorem ev_index (st : State) (p x : String) (c : Nat) (q : List Step) (off len cap j : Nat)
    (hp : st.env.lookup p = some (.hslice c q off len cap))
    (hx : st.env.lookup x = some (.i64 (Int64.ofNat j))) (hj : j < len) (hj' : j < 2 ^ 63) :
    evalExpr st (.index (.var p) (.var x))
      = readPath (.arr st.heap) (.idx c :: (q ++ [.idx (off + j)])) := by
  have hn : natOperand (.var x) (st.env.lookup x) = some j := natOperand_i64 st (.var x) j hx hj'
  simp only [evalExpr, hp, hn, Option.bind_eq_bind, Option.bind_some, sliceElemLoc, hj, ite_true]
  rfl

theorem ev_min2_len (st : State) (a b : String) (ca cb : Nat) (qa qb : List Step)
    (oa la pa ob lb pb : Nat)
    (ha : st.env.lookup a = some (.hslice ca qa oa la pa))
    (hb : st.env.lookup b = some (.hslice cb qb ob lb pb)) (hla : la < 2 ^ 63) (hlb : lb < 2 ^ 63) :
    evalExpr st (.min2 (.len (.var a)) (.len (.var b))) = some (.i64 (Int64.ofNat (min la lb))) := by
  have e1 := evalExpr_len_hslice st a ca qa oa la pa ha hla
  have e2 := evalExpr_len_hslice st b cb qb ob lb pb hb hlb
  have hlt : i64Ops.lt (Int64.ofNat la) (Int64.ofNat lb) = decide (la < lb) := i64_lt la lb hla hlb
  simp only [evalExpr, litLike] at e1 e2 ⊢
  simp only [e1, e2, Option.bind_eq_bind, Option.bind_some, min2Val, hlt]
  by_cases h : la < lb
  · simp [h, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp [h, Nat.min_eq_right (by omega : lb ≤ la)]

theorem loopBound_ofNat (m : Nat) (h : m < 2 ^ 63) :
    loopBound (.i64 (Int64.ofNat m)) = some m := by
  simp [loopBound, toInt_ofNat_of_lt m h]
  omega

theorem ifReturn_true_S (st : State) (c e : GoExpr) (v : GoValue) (calls : Calls) (fuel : Nat)
    (hc : evalExpr st c = some (.bool true)) (hv : evalExpr st e = some v)
    (hr : v.ptrsBelow st.frames.length = true) :
    evalStmt st (.ifReturn c e) calls fuel = .ok (st, .returned (some v)) := by
  simp [evalStmt, hc, hv, reqVal, reqRet, hr, bind, Except.bind]

theorem ifReturn_false_S (st : State) (c e : GoExpr) (calls : Calls) (fuel : Nat)
    (hc : evalExpr st c = some (.bool false)) :
    evalStmt st (.ifReturn c e) calls fuel = .ok (st, .fallthrough) := by
  simp [evalStmt, hc, reqVal, bind, Except.bind]

/-- `binVal` on two `int`s, without unfolding its match. -/
theorem binVal_i64 (op : GoBinOp) (a b : Int64) :
    binVal op (.i64 a) (.i64 b) = applyIntOp i64Ops .i64 op a b := rfl

theorem ev_eq0 (st : State) (x : String) (m : Nat) (hm : m < 2 ^ 63)
    (hx : st.env.lookup x = some (.i64 (Int64.ofNat m))) :
    evalExpr st (.bin .eq (.var x) (.lit 0)) = some (.bool (decide (m = 0))) := by
  rw [evalExpr_bin_litr st .eq (.var x) 0 rfl nofun nofun]
  have := i64_beq m 0 hm (by omega)
  simp only [evalExpr, hx, Option.bind_some, coerceLit, Nat.two_pow_pos 63, ite_true, binVal_i64,
    applyIntOp, i64Ops]
  rw [this]

theorem ev_gt_len (st : State) (x d : String) (m : Nat) (c : Nat) (q : List Step) (o l cap : Nat)
    (hm : m < 2 ^ 63) (hl : l < 2 ^ 63)
    (hx : st.env.lookup x = some (.i64 (Int64.ofNat m)))
    (hd : st.env.lookup d = some (.hslice c q o l cap)) :
    evalExpr st (.bin .gt (.var x) (.len (.var d))) = some (.bool (decide (l < m))) := by
  rw [evalExpr_bin_plain st .gt _ _ rfl rfl nofun nofun, evalExpr_len_hslice st d c q o l cap hd hl]
  have := i64_lt l m hl hm
  simp only [evalExpr, hx, Option.bind_some, binVal_i64, applyIntOp, i64Ops]
  rw [this]

theorem ev_conv_int0 (st : State) :
    evalExpr st (.conv .int (.lit 0)) = some (.i64 (Int64.ofNat 0)) := by
  simp [evalExpr, litLike, coerceLitToType, coerceLit]

/-- `XORBytes`' contract over heap slices: the count `min(len x, len y)`
    returned and `x[i] ^ y[i]` written to `dst[i]` for each `i` below it,
    nothing else changed. -/
def XorBytesSpec (prog : Program) : Prop :=
  ∀ (k : Nat) (st : State) (cd cx cy : Nat) (qd qx qy : List Step)
    (od ld capd ox lx capx oy ly capy : Nat) (ds xs ys : List UInt8),
    readRange st cd qd od ld = some (ds.map .u8) →
    readRange st cx qx ox lx = some (xs.map .u8) →
    readRange st cy qy oy ly = some (ys.map .u8) →
    ld < 2 ^ 63 → lx < 2 ^ 63 → ly < 2 ^ 63 → min lx ly ≤ ld →
    XorOk (.hslice cd qd od ld capd) (.hslice cx qx ox lx capx) (min lx ly) →
    XorOk (.hslice cd qd od ld capd) (.hslice cy qy oy ly capy) (min lx ly) →
    ∃ hp', writeRange cd qd st od ((List.zipWith (· ^^^ ·) xs ys).map .u8)
        = some { st with heap := hp' } ∧
      callWith prog (k + 1) "subtle.XORBytes"
          [.hslice cd qd od ld capd, .hslice cx qx ox lx capx, .hslice cy qy oy ly capy] st
        = .ok (some (.i64 (Int64.ofNat (min lx ly))), { st with heap := hp' })

theorem zip_take_succ (xs ys : List UInt8) (j : Nat)
    (hj : j < (List.zipWith (· ^^^ ·) xs ys).length) :
    (List.zipWith (· ^^^ ·) xs ys).take (j + 1)
      = (List.zipWith (· ^^^ ·) xs ys).take j ++ [xs.getD j 0 ^^^ ys.getD j 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]
  simp only [List.length_zipWith] at hj
  simp [List.getElem_zipWith, List.getD, List.getElem?_eq_getElem (show j < xs.length by omega),
    List.getElem?_eq_getElem (show j < ys.length by omega)]

theorem xorBytesSpec_of_lookup (prog : Program)
    (h : prog.lookup "subtle.XORBytes" = some { params := xorParams, body := xorBytesBody }) :
    XorBytesSpec prog := by
  intro k st cd cx cy qd qx qy od ld capd ox lx capx oy ly capy ds xs ys hd hx hy hld hlx hly hn
    hokx hoky
  have hxl : xs.length = lx := by simpa using Go.Gate.AesDeps.readRange_len hx
  have hyl : ys.length = ly := by simpa using Go.Gate.AesDeps.readRange_len hy
  have hdl : ds.length = ld := by simpa using Go.Gate.AesDeps.readRange_len hd
  let m := min lx ly
  let zs := List.zipWith (· ^^^ ·) xs ys
  have hzl : zs.length = m := by simp [zs, List.length_zipWith, hxl, hyl, m]
  have hm63 : m < 2 ^ 63 := by omega
  let D := GoValue.hslice cd qd od ld capd
  let X := GoValue.hslice cx qx ox lx capx
  let Y := GoValue.hslice cy qy oy ly capy
  let s := st.store
  let F := st.frames ++ [st.env]
  let g := st.globals
  let E0 : List (String × GoValue) := [("dst", D), ("x", X), ("y", Y)]
  let N := GoValue.i64 (Int64.ofNat m)
  let E1 : List (String × GoValue) := ("n", N) :: E0
  let calls := callWith prog k
  obtain ⟨es, hes, hle, hdse⟩ := readPath_of_range hd
  obtain ⟨ex, hex, -, hxse⟩ := readPath_of_range hx
  obtain ⟨ey, hey, -, hyse⟩ := readPath_of_range hy
  have hpre : ∀ j, j ≤ m → ∃ hp, modP (.arr st.heap) (.idx cd :: qd)
        (fun _ => some (.arr (es.take od ++ (zs.take j).map .u8 ++ es.drop (od + j))))
        = some (.arr hp) ∧
      ∀ S : State, S.heap = st.heap →
        writeRange cd qd S od ((zs.take j).map .u8) = some { S with heap := hp } := by
    intro j hj
    have hlj : (zs.take j).length = j := by simp; omega
    obtain ⟨hp, hm1, -⟩ := wr_prefix st cd qd od es (zs.take j) (ds.take j) hes (by omega)
      (by rw [hlj]; exact take_sub es od ld j ds hdse (by omega)) (by simp; omega)
    refine ⟨hp, by rw [hlj] at hm1; exact hm1, fun S hS => ?_⟩
    obtain ⟨hp', hm2, hw⟩ := wr_prefix S cd qd od es (zs.take j) (ds.take j) (by rw [hS]; exact hes)
      (by omega) (by rw [hlj]; exact take_sub es od ld j ds hdse (by omega)) (by simp; omega)
    rw [hS, hm1] at hm2
    cases hm2
    exact hw
  have s1 : evalStmt (mkSt E0 s F st.heap g) (.define "n" (.min2 (.len (.var "x")) (.len (.var "y"))))
      calls defaultLoopFuel = .ok (mkSt E1 s F st.heap g, .fallthrough) :=
    define_val_S "n" _ N calls defaultLoopFuel
      (ev_min2_len _ "x" "y" cx cy qx qy ox lx capx oy ly capy rfl rfl hlx hly) rfl
  simp only [callWith_succ]
  by_cases h0 : m = 0
  · have hz : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨st.heap, ?_, ?_⟩
    · rw [show List.zipWith (fun x1 x2 => x1 ^^^ x2) xs ys = ([] : List UInt8) from hz]
      rfl
    have s2 : evalStmt (mkSt E1 s F st.heap g) (.ifReturn (.bin .eq (.var "n") (.lit 0))
        (.conv .int (.lit 0))) calls defaultLoopFuel
        = .ok (mkSt E1 s F st.heap g, .returned (some (.i64 (Int64.ofNat 0)))) :=
      ifReturn_true_S _ _ _ _ calls defaultLoopFuel
        (by rw [ev_eq0 _ "n" m hm63 rfl]; simp [h0]) (ev_conv_int0 _) rfl
    have hb : evalStmts (mkSt E0 s F st.heap g) xorBytesBody calls
        = .ok (mkSt E1 s F st.heap g, some (.i64 (Int64.ofNat 0))) := by
      refine evalStmts_of_returned _ _ _ _ _ _ ?_
      rw [xorBytesBody, evalStmtList_cons _ _ _ _ _ _ s1]
      exact evalStmtList_cons_ret _ _ _ _ _ _ _ s2
    have := invoke_S prog calls "subtle.XORBytes" _ [D, X, Y] st _ E0 E1 st.heap h xorBytes_distinct
      rfl hb
    rw [show min lx ly = 0 from h0]
    exact this
  · have s2 : evalStmt (mkSt E1 s F st.heap g) (.ifReturn (.bin .eq (.var "n") (.lit 0))
        (.conv .int (.lit 0))) calls defaultLoopFuel = .ok (mkSt E1 s F st.heap g, .fallthrough) :=
      ifReturn_false_S _ _ _ calls defaultLoopFuel (by rw [ev_eq0 _ "n" m hm63 rfl]; simp [h0])
    have s3 : evalStmt (mkSt E1 s F st.heap g)
        (.ifPanic (.bin .gt (.var "n") (.len (.var "dst"))) "subtle.XORBytes: dst too short") calls
        defaultLoopFuel = .ok (mkSt E1 s F st.heap g, .fallthrough) :=
      ifPanic_false _ _ _ calls defaultLoopFuel
        (by rw [ev_gt_len _ "n" "dst" m cd qd od ld capd hm63 hld rfl rfl]; simp; omega)
    let S0 := mkSt E1 s F st.heap g
    let P : Nat → State → Prop := fun j S => writeRange cd qd S0 od ((zs.take j).map .u8) = some S
    have hstep : ∀ j S, j < m → P j S → ∃ S', loopStepC "i" xorLoopBody calls defaultLoopFuel j S
        = .ok (S', .fallthrough) ∧ P (j + 1) S' := by
      intro j S hj hP
      obtain ⟨hpj, hmj, hwj⟩ := hpre j (by omega)
      obtain ⟨hpj1, -, hwj1⟩ := hpre (j + 1) (by omega)
      have hS : S = mkSt E1 s F hpj g := by
        have := hwj S0 rfl
        rw [hP] at this
        exact Option.some.inj this
      subst hS
      refine ⟨mkSt E1 s F hpj1 g, ?_, hwj1 S0 rfl⟩
      have hzj : j < zs.length := by omega
      let z := xs.getD j 0 ^^^ ys.getD j 0
      have hzs : zs.take (j + 1) = zs.take j ++ [z] := zip_take_succ xs ys j hzj
      have hlj : ((zs.take j).map GoValue.u8).length = j := by simp; omega
      have hw : writeLoc (mkSt E1 s F hpj g) (.heap cd (qd ++ [.idx (od + j)])) (.u8 z)
          = some (mkSt E1 s F hpj1 g) := by
        have h1 := hwj1 S0 rfl
        rw [hzs, List.map_append, writeRange_append, hwj S0 rfl, hlj] at h1
        simp only [Option.bind_some, List.map_cons, List.map_nil, writeRange_cons,
          writeRange] at h1
        obtain ⟨s', h2, h3⟩ := bind_eq_some_inv h1
        cases h3
        exact h2
      let I := GoValue.i64 (Int64.ofNat j)
      let stIn : State := { (mkSt E1 s F hpj g) with env := ("i", I) :: (mkSt E1 s F hpj g).env }
      have rx : readPath (.arr hpj) (.idx cx :: (qx ++ [.idx (ox + j)])) = some (.u8 (xs.getD j 0)) :=
        (xor_read st.heap hpj cd qd od ld capd es _ j m hes hlj hj (by omega) hmj cx qx ox lx capx ex
          hex hokx).trans (nth_of_take_drop ex ox lx j xs hxse.symm hxl (by omega))
      have ry : readPath (.arr hpj) (.idx cy :: (qy ++ [.idx (oy + j)])) = some (.u8 (ys.getD j 0)) :=
        (xor_read st.heap hpj cd qd od ld capd es _ j m hes hlj hj (by omega) hmj cy qy oy ly capy ey
          hey hoky).trans (nth_of_take_drop ey oy ly j ys hyse.symm hyl (by omega))
      have hv : evalExpr stIn (.bin .xor (.index (.var "x") (.var "i")) (.index (.var "y") (.var "i")))
          = some (.u8 z) := by
        rw [evalExpr_bin_plain _ .xor _ _ rfl rfl nofun nofun,
          ev_index stIn "x" "i" cx qx ox lx capx j rfl rfl (by omega) (by omega),
          ev_index stIn "y" "i" cy qy oy ly capy j rfl rfl (by omega) (by omega)]
        erw [rx, ry]
        rfl
      have hwIn : writeLoc stIn (.heap cd (qd ++ [.idx (od + j)])) (.u8 z)
          = some (mkSt (("i", I) :: E1) s F hpj1 g) := by
        have := writeLoc_heap_with (mkSt E1 s F hpj g) (("i", I) :: E1) F cd (qd ++ [.idx (od + j)])
          (.u8 z)
        rw [hw] at this
        exact this
      have hb : evalStmtList stIn xorLoopBody calls defaultLoopFuel
          = .ok (mkSt (("i", I) :: E1) s F hpj1 g, .fallthrough) := by
        rw [xorLoopBody, evalStmtList_cons _ _ _ _ _ _
          (store_sliceIdx_eq stIn _ "dst" cd qd od ld capd (.var "i") _ j (.u8 z) calls
            defaultLoopFuel rfl (natOperand_i64 stIn (.var "i") j rfl (by omega)) (by omega) hv rfl
            hwIn)]
        exact evalStmtList_nil _ _ _
      have hb' : evalStmtList { (mkSt E1 s F hpj g) with
          env := ("i", GoValue.i64 (Int64.ofNat j)) :: (mkSt E1 s F hpj g).env } xorLoopBody calls
          defaultLoopFuel = .ok (mkSt (("i", I) :: E1) s F hpj1 g, .fallthrough) := hb
      simp only [loopStepC, hb', bind, Except.bind]
      rfl
    obtain ⟨Sm, hloop, hPm⟩ := forCount_exists_idx S0 "i" (.var "n") xorLoopBody calls defaultLoopFuel
      N m P xorLoop_safe rfl (loopBound_ofNat m hm63)
      (by show writeRange cd qd S0 od ((zs.take 0).map .u8) = some S0; rfl) hstep
    obtain ⟨hpm, -, hwm⟩ := hpre m (Nat.le_refl m)
    have hSm : Sm = mkSt E1 s F hpm g := by
      have := hwm S0 rfl
      rw [hPm] at this
      exact Option.some.inj this
    subst hSm
    have s5 : evalStmt (mkSt E1 s F hpm g) (.ret (.var "n")) calls defaultLoopFuel
        = .ok (mkSt E1 s F hpm g, .returned (some N)) := ret_S _ _ _ _ rfl rfl
    have hb : evalStmts (mkSt E0 s F st.heap g) xorBytesBody calls
        = .ok (mkSt E1 s F hpm g, some N) := by
      refine evalStmts_of_returned _ _ _ _ _ _ ?_
      rw [xorBytesBody, evalStmtList_cons _ _ _ _ _ _ s1, evalStmtList_cons _ _ _ _ _ _ s2,
        evalStmtList_cons _ _ _ _ _ _ s3, evalStmtList_cons _ _ _ _ _ _ hloop]
      exact evalStmtList_cons_ret _ _ _ _ _ _ _ s5
    have hzm : zs.take m = zs := List.take_of_length_le (by omega)
    refine ⟨hpm, ?_, invoke_S prog calls "subtle.XORBytes" _ [D, X, Y] st _ E0 E1 hpm h
      xorBytes_distinct rfl hb⟩
    have := hwm st rfl
    rw [hzm] at this
    exact this

/-- `XORBytes`' contract holds in `gcmProg`. -/
theorem xorBytesSpec_gcm : XorBytesSpec gcmProg := xorBytesSpec_of_lookup gcmProg lookup_xorBytes

/-! ## `gcmInc32` -/

theorem u8shl32 (x : UInt8) (n : UInt32) (h : n.toNat + 8 ≤ 32) :
    (x.toUInt32 <<< n).toNat = x.toNat <<< n.toNat := by
  have hx := x.toNat_lt
  rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.mod_eq_of_lt (a := n.toNat) (by omega),
    Nat.mod_eq_of_lt]
  rw [Nat.shiftLeft_eq]
  calc x.toNat * 2 ^ n.toNat < 2 ^ 8 * 2 ^ n.toNat :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
    _ = 2 ^ (8 + n.toNat) := (Nat.pow_add 2 8 _).symm
    _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)

theorem be32_toNat (a b c d : UInt8) :
    (be32 a b c d).toNat = d.toNat + c.toNat * 2 ^ 8 + b.toNat * 2 ^ 16 + a.toNat * 2 ^ 24 := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  simp only [be32, UInt32.toNat_or, UInt8.toNat_toUInt32]
  simp (disch := simp) only [u8shl32]
  simp only [UInt32.reduceToNat]
  simp (disch := omega) only [orShl]

/-- `inc32` on the bytes of a block: the first twelve kept, the last four the
    big-endian word plus one. -/
theorem inc32_bytes (b : List UInt8) (h16 : b.length = 16) :
    ofBlock (inc32 (toBlock b))
      = b.take 12 ++ beBytes32 (be32 (b.getD 12 0) (b.getD 13 0) (b.getD 14 0) (b.getD 15 0) + 1) := by
  have hX := tb_toNat b
  have hlt := (toBlock b).isLt
  have ht : b.take 12 = [b.getD 0 0, b.getD 1 0, b.getD 2 0, b.getD 3 0, b.getD 4 0, b.getD 5 0,
      b.getD 6 0, b.getD 7 0, b.getD 8 0, b.getD 9 0, b.getD 10 0, b.getD 11 0] := by
    match b, h16 with
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl
  rw [ht]
  have key : ∀ k, ((inc32 (toBlock b)) >>> k).toNat.toUInt8
      = UInt8.ofNat ((((toBlock b).toNat / 2 ^ 32) * 2 ^ 32
          + ((toBlock b).toNat % 2 ^ 32 + 1) % 2 ^ 32) / 2 ^ k) := by
    intro k
    rw [BitVec.toNat_ushiftRight, inc32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow]
  have h := fun i => (b.getD i 0).toNat_lt
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  have h9 := h 9
  have h10 := h 10
  have h11 := h 11
  have h12 := h 12
  have h13 := h 13
  have h14 := h 14
  have h15 := h 15
  simp only [ofBlock, range16, List.map_cons, List.map_nil, key, beBytes32, List.cons_append,
    List.nil_append, List.cons.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
  · apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat', u32_to_u8, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
      UInt32.toNat_add, be32_toNat, UInt32.reduceToNat, Nat.reduceMod, Nat.reduceMul, Nat.reduceSub,
      Nat.reducePow, Nat.shiftRight_eq_div_pow]
    omega

theorem list16 (b : List UInt8) (h16 : b.length = 16) :
    b = [b.getD 0 0, b.getD 1 0, b.getD 2 0, b.getD 3 0, b.getD 4 0, b.getD 5 0, b.getD 6 0,
      b.getD 7 0, b.getD 8 0, b.getD 9 0, b.getD 10 0, b.getD 11 0, b.getD 12 0, b.getD 13 0,
      b.getD 14 0, b.getD 15 0] := by
  match b, h16 with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

/-- Sixteen bytes read as a block and written back. -/
theorem ofBlock_toBlock (b : List UInt8) (h16 : b.length = 16) : ofBlock (toBlock b) = b := by
  have hX := tb_toNat b
  have key : ∀ k, ((toBlock b) >>> k).toNat.toUInt8 = UInt8.ofNat ((toBlock b).toNat / 2 ^ k) := by
    intro k
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h := fun i => (b.getD i 0).toNat_lt
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  have h9 := h 9
  have h10 := h 10
  have h11 := h 11
  have h12 := h 12
  have h13 := h 13
  have h14 := h 14
  have h15 := h 15
  conv => rhs; rw [list16 b h16]
  simp only [ofBlock, range16, List.map_cons, List.map_nil, key, List.cons.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
  · apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat', Nat.reduceMul, Nat.reduceSub, Nat.reducePow]
    omega

#guard aesNames.contains "byteorder.BEUint32"
theorem beU32_name : aesNames.contains "byteorder.BEUint32" = true := by decide +kernel
#guard aesNames.contains "byteorder.BEPutUint32"
theorem bePutU32_name : aesNames.contains "byteorder.BEPutUint32" = true := by decide +kernel

/-- **`gcmInc32`**: the counter block becomes `inc32` of it. -/
theorem gcmInc32_call (n : Nat) (st : State) (c : Nat) (q : List Step) (b : List UInt8)
    (hb : readPath (.arr st.heap) (.idx c :: q) = some (.arr (b.map .u8))) (h16 : b.length = 16) :
    ∃ hp', modP (.arr st.heap) (.idx c :: q)
        (fun _ => some (.arr ((ofBlock (inc32 (toBlock b))).map .u8))) = some (.arr hp') ∧
      readPath (.arr hp') (.idx c :: q) = some (.arr ((ofBlock (inc32 (toBlock b))).map .u8)) ∧
      invoke gcmProg (callWith gcmProg (n + 1)) "gcmInc32" [.hptr c q] st
        = .ok (none, { st with heap := hp' }) := by
  let s := st.store
  let F := st.frames ++ [st.env]
  let g := st.globals
  let E0 : List (String × GoValue) := [("counterBlock", .hptr c q)]
  let E1 : List (String × GoValue) := ("ctr", .hslice c q 12 4 4) :: E0
  let w := be32 (b.getD 12 0) (b.getD 13 0) (b.getD 14 0) (b.getD 15 0)
  let E2 : List (String × GoValue) := ("%t0", .u32 w) :: E1
  let calls := callWith gcmProg (n + 1)
  have hr : readLoc (mkSt E0 s F st.heap g) (.heap c q) = some (.arr (b.map .u8)) := hb
  have s1 : evalStmt (mkSt E0 s F st.heap g) (.define "ctr" (.slice (.var "counterBlock")
      (.bin .sub (.conv .int (.lit 16)) (.lit 4)) (.lit 16))) calls defaultLoopFuel
      = .ok (mkSt E1 s F st.heap g, .fallthrough) := by
    refine define_val_S "ctr" _ _ calls defaultLoopFuel ?_ rfl
    rw [evalExpr_slice_ptr _ "counterBlock" c q (b.map .u8) _ _ 12 16 rfl hr rfl
      (natOperand_lit _ 16 (by omega)) (by omega) (by simp [h16])]
    simp [h16]
  have hR : readRange (mkSt E1 s F st.heap g) c q 12 4 = some ((b.drop 12).map .u8) := by
    have hb' : readPath (.arr (mkSt E1 s F st.heap g).heap) (.idx c :: q)
        = some (.arr (b.map .u8)) := hb
    simp only [readRange, readLoc_heap_eq, hb', Option.bind_eq_bind, Option.bind_some,
      List.length_map, h16]
    simp only [Nat.reduceAdd, Nat.le_refl, ite_true, List.map_drop]
    rw [List.take_of_length_le (by simp [h16])]
  have hw : (b.drop 12).getD 0 0 = b.getD 12 0 ∧ (b.drop 12).getD 1 0 = b.getD 13 0 ∧
      (b.drop 12).getD 2 0 = b.getD 14 0 ∧ (b.drop 12).getD 3 0 = b.getD 15 0 := by
    simp [List.getD, List.getElem?_drop]
  have s2 : evalStmt (mkSt E1 s F st.heap g) (.callTo (some (.var "%t0")) "byteorder.BEUint32"
      [.var "ctr"]) calls defaultLoopFuel = .ok (mkSt E2 s F st.heap g, .fallthrough) := by
    refine callTo_fresh_S "%t0" "byteorder.BEUint32" _ [.hslice c q 12 4 4] (.u32 w) _ calls
      defaultLoopFuel rfl ?_ rfl rfl
    show callWith gcmProg (n + 1) "byteorder.BEUint32" _ _ = _
    rw [gcm_aes_callWith _ _ beU32_name, callWith_succ]
    have := Go.Gate.AesDeps.beUint32_call n (mkSt E1 s F st.heap g) c q 12 4 4 (b.drop 12) hR
      (by omega)
    rw [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2] at this
    exact this
  have hc2 : readPath (.arr (mkSt E2 s F st.heap g).heap) (.idx c :: q) = some (.arr (b.map .u8)) :=
    hb
  obtain ⟨hp', hm, hrd, hinv⟩ := Go.Gate.AesDeps.bePutUint32_call n (mkSt E2 s F st.heap g) c q 12 4 4
    b (w + 1) hc2 (by omega) (by omega)
  have hval : b.take 12 ++ beBytes32 (w + 1) ++ b.drop (12 + 4) = ofBlock (inc32 (toBlock b)) := by
    rw [inc32_bytes b h16, List.drop_eq_nil_of_le (by omega), List.append_nil]
  rw [hval] at hm hrd
  have s3 : evalStmt (mkSt E2 s F st.heap g) (.call "byteorder.BEPutUint32"
      [.var "ctr", .bin .add (.var "%t0") (.lit 1)]) calls defaultLoopFuel
      = .ok (mkSt E2 s F hp' g, .fallthrough) := by
    refine call_S "byteorder.BEPutUint32" _ [.hslice c q 12 4 4, .u32 (w + 1)] none hp' calls
      defaultLoopFuel rfl ?_
    show callWith gcmProg (n + 1) "byteorder.BEPutUint32" _ _ = _
    rw [gcm_aes_callWith _ _ bePutU32_name, callWith_succ]
    exact hinv
  have hbody : evalStmts (mkSt E0 s F st.heap g) inc32Body calls = .ok (mkSt E2 s F hp' g, none) := by
    refine evalStmts_of_fallthrough _ _ _ _ _ ?_
    rw [inc32Body, evalStmtList_cons _ _ _ _ _ _ s1, evalStmtList_cons _ _ _ _ _ _ s2,
      evalStmtList_cons _ _ _ _ _ _ s3]
    exact evalStmtList_nil _ _ _
  exact ⟨hp', hm, hrd, invoke_S gcmProg calls "gcmInc32" _ [.hptr c q] st none E0 E2 hp'
    lookup_gcmInc32 gcmInc32_distinct rfl hbody⟩


/-! ## GCTR block by block -/

section Ref

variable (ciph : List UInt8 → List UInt8) (X : List UInt8)

/-- One step of `gctr`'s fold: the block of the text at `16 * i` XORed with
    the cipher of the counter, and the counter incremented. -/
def gstep (st : Block × List UInt8) (i : Nat) : Block × List UInt8 :=
  (inc32 st.1, st.2 ++ List.zipWith (· ^^^ ·) ((X.drop (16 * i)).take 16) (ciph (ofBlock st.1)))

/-- The first `j` steps: the counter and the output so far. -/
def gpre (ICB : Block) (j : Nat) : Block × List UInt8 :=
  (List.range j).foldl (gstep ciph X) (ICB, [])

theorem gctr_gpre (ICB : Block) :
    Spec.GCM.gctr ciph ICB X = (gpre ciph X ICB ((X.length + 15) / 16)).2 := rfl

theorem gpre_succ (ICB : Block) (j : Nat) :
    gpre ciph X ICB (j + 1) = gstep ciph X (gpre ciph X ICB j) j := by
  simp only [gpre, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem gpre_fst (ICB : Block) : ∀ j : Nat, (gpre ciph X ICB j).1 = Nat.repeat inc32 j ICB
  | 0 => rfl
  | j + 1 => by
      rw [gpre_succ]
      show inc32 (gpre ciph X ICB j).1 = inc32 (Nat.repeat inc32 j ICB)
      rw [gpre_fst ICB j]

theorem gpre_len (hc : ∀ b, (ciph b).length = 16) (ICB : Block) :
    ∀ j : Nat, (gpre ciph X ICB j).2.length = min (16 * j) X.length
  | 0 => by simp [gpre]
  | j + 1 => by
      rw [gpre_succ]
      simp only [gstep, List.length_append, List.length_zipWith, List.length_take, List.length_drop,
        hc, gpre_len hc ICB j]
      omega

end Ref

theorem zip_take16 (l K : List UInt8) (hK : K.length ≤ 16) :
    List.zipWith (· ^^^ ·) (l.take 16) K = List.zipWith (· ^^^ ·) l K := by
  calc List.zipWith (· ^^^ ·) (l.take 16) K
        = List.zipWith (· ^^^ ·) (l.take 16) (K.take 16) := by rw [List.take_of_length_le hK]
    _ = (List.zipWith (· ^^^ ·) l K).take 16 := List.take_zipWith.symm
    _ = List.zipWith (· ^^^ ·) l K := List.take_of_length_le (by simp; omega)

theorem cipher_len (Nr : Nat) (w : List Spec.AES.Word) (b : List UInt8) :
    (Spec.AES.cipher Nr w b).length = 16 := by
  unfold Spec.AES.cipher
  simp [Spec.AES.St.toBytes, Spec.AES.Word.bytes]

/-! ## Lists spliced into a range -/

theorem window_eq {α : Type} (A G : List α) (oo a l : Nat) (hA : oo + G.length ≤ A.length)
    (h : a + l ≤ oo ∨ oo + G.length ≤ a) :
    ((A.take oo ++ G ++ A.drop (oo + G.length)).drop a).take l = (A.drop a).take l := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · exact splice_get A G oo G.length (a + i) rfl (by omega) (by omega)
  · rfl

theorem splice_next {α : Type} (A G Z : List α) (oo : Nat)
    (hA : oo + G.length + Z.length ≤ A.length) :
    (A.take oo ++ G ++ A.drop (oo + G.length)).take (oo + G.length) ++ Z ++
        (A.take oo ++ G ++ A.drop (oo + G.length)).drop (oo + G.length + Z.length)
      = A.take oo ++ (G ++ Z) ++ A.drop (oo + (G ++ Z).length) := by
  have h1 : (A.take oo ++ G).length = oo + G.length := by simp; omega
  have h2 : oo + G.length + Z.length = (A.take oo ++ G).length + Z.length := by rw [h1]
  have h3 : oo + G.length + Z.length = oo + (G ++ Z).length := by simp; omega
  rw [List.take_left' h1, h2, List.drop_append, List.drop_drop, ← h2, h3]
  have h4 : oo + G.length + (oo + (G ++ Z).length - (List.take oo A ++ G).length)
      = oo + (G ++ Z).length := by
    simp only [List.length_append, List.length_take] at h1 ⊢
    omega
  rw [h4, List.drop_eq_nil_of_le (by rw [h1]; simp), List.nil_append]
  simp only [List.append_assoc]

theorem splice_len {α : Type} (A G : List α) (oo : Nat) (hA : oo + G.length ≤ A.length) :
    (A.take oo ++ G ++ A.drop (oo + G.length)).length = A.length := by
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

/-! ## Heaps changed at two places, with cells after them -/

theorem modP_len {a a' : List GoValue} {c : Nat} {q : List Step} {f : GoValue → Option GoValue}
    (h : modP (.arr a) (.idx c :: q) f = some (.arr a')) : a'.length = a.length := by
  rcases modP_cons h with ⟨es, i, x, e, es', h1, -, -, -, h5, h6⟩ | ⟨_, _, _, _, _, h1, _⟩
  · cases h1; cases h6; exact setNth?_length _ _ _ _ h5
  · cases h1

theorem modP_arr {a : List GoValue} {c : Nat} {q : List Step} {f : GoValue → Option GoValue}
    {v : GoValue} (h : modP (.arr a) (.idx c :: q) f = some v) : ∃ a', v = .arr a' := by
  rcases modP_cons h with ⟨es, i, x, e, es', -, -, -, -, -, h6⟩ | ⟨_, _, _, _, _, h1, _⟩
  · exact ⟨es', h6⟩
  · cases h1

theorem rd_app (a xs : List GoValue) (c : Nat) (q : List Step) (hc : c < a.length) :
    readPath (.arr (a ++ xs)) (.idx c :: q) = readPath (.arr a) (.idx c :: q) := by
  simp only [readPath_arr, nth?_append_left _ _ _ hc]

theorem nth_last (a : List GoValue) (x : GoValue) : nth? (a ++ [x]) a.length = some x := by
  have := nth?_append_right a [x] 0
  rw [Nat.add_zero] at this
  rw [this]
  rfl

theorem modP_last (a : List GoValue) (x y : GoValue) :
    modP (.arr (a ++ [x])) [.idx a.length] (fun _ => some y) = some (.arr (a ++ [y])) := by
  have h2 := setNth?_append_right a [x] 0 y
  simp only [Nat.add_zero, setNth?, Option.map_some] at h2
  simp [modP, nth_last, h2]

theorem disj_cells (c c' : Nat) (q q' : List Step) (h : c ≠ c') :
    disj (.idx c :: q) (.idx c' :: q') = true := by
  simp [disj, h]

/-- The heap after the two changes reads the first as it was made, and every
    place disjoint from both as before. -/
theorem rd_chain (H h0 h1 xs : List GoValue) (co cc : Nat) (qo qc : List Step) (A C : GoValue)
    (he0 : modP (.arr H) (.idx co :: qo) (fun _ => some A) = some (.arr h0))
    (he1 : modP (.arr h0) (.idx cc :: qc) (fun _ => some C) = some (.arr h1))
    (c : Nat) (q : List Step) (hc : c < H.length)
    (d0 : disj (.idx co :: qo) (.idx c :: q) = true) (d1 : disj (.idx cc :: qc) (.idx c :: q) = true) :
    readPath (.arr (h1 ++ xs)) (.idx c :: q) = readPath (.arr H) (.idx c :: q) := by
  rw [rd_app _ _ _ _ (by rw [modP_len he1, modP_len he0]; exact hc),
    readPath_modP_disj _ _ _ _ _ d1 he1, readPath_modP_disj _ _ _ _ _ d0 he0]

theorem rd_ctr (h0 h1 xs : List GoValue) (cc : Nat) (qc : List Step) (C : GoValue)
    (he1 : modP (.arr h0) (.idx cc :: qc) (fun _ => some C) = some (.arr h1)) :
    readPath (.arr (h1 ++ xs)) (.idx cc :: qc) = some C := by
  obtain ⟨a, b, ha, hb, hr⟩ := readPath_modP _ _ _ _ he1
  have hcl : cc < h1.length := by
    rw [readPath_arr] at hr
    obtain ⟨x, hx, -⟩ := bind_eq_some_inv hr
    exact nth?_lt _ _ _ hx
  rw [rd_app _ _ _ _ hcl, hr, ← hb]

theorem rd_out (H h0 h1 xs : List GoValue) (co cc : Nat) (qo qc : List Step) (A C : GoValue)
    (he0 : modP (.arr H) (.idx co :: qo) (fun _ => some A) = some (.arr h0))
    (he1 : modP (.arr h0) (.idx cc :: qc) (fun _ => some C) = some (.arr h1)) (hne : cc ≠ co) :
    readPath (.arr (h1 ++ xs)) (.idx co :: qo) = some A := by
  obtain ⟨a, b, ha, hb, hr⟩ := readPath_modP _ _ _ _ he0
  have hcl : co < h0.length := by
    rw [readPath_arr] at hr
    obtain ⟨x, hx, -⟩ := bind_eq_some_inv hr
    exact nth?_lt _ _ _ hx
  rw [rd_app _ _ _ _ (by rw [modP_len he1]; exact hcl),
    readPath_modP_disj _ _ _ _ _ (disj_cells _ _ _ _ hne) he1, hr, ← hb]

/-- A new value at the second place. -/
theorem chain_ctr (h0 h1 : List GoValue) (cc : Nat) (qc : List Step) (C C' : GoValue)
    (he1 : modP (.arr h0) (.idx cc :: qc) (fun _ => some C) = some (.arr h1)) :
    ∃ h1', modP (.arr h0) (.idx cc :: qc) (fun _ => some C') = some (.arr h1') ∧
      modP (.arr h1) (.idx cc :: qc) (fun _ => some C') = some (.arr h1') := by
  have e := modP_modP (.idx cc :: qc) (.arr h0) (fun _ => some C) (fun _ => some C') _ he1
  simp only [Option.bind_some] at e
  obtain ⟨a, b, ha, -, -⟩ := readPath_modP _ _ _ _ he1
  obtain ⟨v, hv⟩ := modP_of_read _ (.arr h0) (fun _ => some C') a C' ha rfl
  obtain ⟨h1', rfl⟩ := modP_arr hv
  exact ⟨h1', hv, e.trans hv⟩

/-- A new value at the first place, the second kept. -/
theorem chain_out (H h0 h1 : List GoValue) (co cc : Nat) (qo qc : List Step) (A A' C : GoValue)
    (hne : co ≠ cc)
    (he0 : modP (.arr H) (.idx co :: qo) (fun _ => some A) = some (.arr h0))
    (he1 : modP (.arr h0) (.idx cc :: qc) (fun _ => some C) = some (.arr h1)) :
    ∃ h0' h1', modP (.arr H) (.idx co :: qo) (fun _ => some A') = some (.arr h0') ∧
      modP (.arr h0') (.idx cc :: qc) (fun _ => some C) = some (.arr h1') ∧
      modP (.arr h1) (.idx co :: qo) (fun _ => some A') = some (.arr h1') := by
  have e := modP_modP (.idx co :: qo) (.arr H) (fun _ => some A) (fun _ => some A') _ he0
  simp only [Option.bind_some] at e
  obtain ⟨a, b, ha, -, -⟩ := readPath_modP _ _ _ _ he0
  obtain ⟨v, hv⟩ := modP_of_read _ (.arr H) (fun _ => some A') a A' ha rfl
  obtain ⟨h0', rfl⟩ := modP_arr hv
  have hv0 : modP (.arr h0) (.idx co :: qo) (fun _ => some A') = some (.arr h0') := e.trans hv
  obtain ⟨u, hu1, hu2⟩ := modP_diamond _ _ (.arr h0) _ _ _ _ (disj_cells _ _ _ _ hne) hv0 he1
  obtain ⟨h1', rfl⟩ := modP_arr hu1
  exact ⟨h0', h1', hv, hu1, hu2⟩

theorem readRange_of_path (st : State) (c : Nat) (q : List Step) (es : List GoValue) (o l : Nat)
    (h : readPath (.arr st.heap) (.idx c :: q) = some (.arr es)) (hl : o + l ≤ es.length) :
    readRange st c q o l = some ((es.drop o).take l) := by
  rw [readPath_arr] at h
  obtain ⟨v0, hv0, hq⟩ := bind_eq_some_inv h
  exact readRange_eq st c q o l v0 es hv0 hq hl


/-! ## The three calls of one block -/

/-- `EncryptBlockInternal(b, mask[:], counter[:])`: the mask cell, the last
    one, becomes the cipher of the counter block. -/
theorem ctr_enc (n : Nat) (E : List (String × GoValue)) (s : Store)
    (F : List (List (String × GoValue))) (g : List (String × Nat)) (h0 h1 : List GoValue)
    (gc : Nat) (gpc : List Step) (Nr : Nat) (w : List Spec.AES.Word) (pad dec : List UInt32)
    (cc : Nat) (qc : List Step) (C m : List UInt8)
    (hT : TablesOK (h1 ++ [.arr (m.map .u8)]) g) (hNr : 2 ≤ Nr) (hNr' : Nr ≤ 14)
    (hw : w.length = 4 * (Nr + 1)) (hks : (w.map packW ++ pad).length = 60)
    (hb : readPath (.arr h1) (.idx gc :: gpc) = some (blockOf (bxValue Nr (w.map packW ++ pad) dec)))
    (he1 : modP (.arr h0) (.idx cc :: qc) (fun _ => some (.arr (C.map .u8))) = some (.arr h1))
    (hC : C.length = 16) (hm : m.length = 16)
    (hEb : E.lookup "b" = some (.hptr gc gpc)) (hEm : E.lookup "mask" = some (.hptr h1.length []))
    (hEc : E.lookup "counter" = some (.hptr cc qc)) :
    evalStmt (mkSt E s F (h1 ++ [.arr (m.map .u8)]) g)
        (.call "EncryptBlockInternal" [.var "b", .slice (.addr (.deref (.var "mask"))) (.lit 0) (.lit 16),
          .slice (.var "counter") (.lit 0) (.lit 16)]) (callWith gcmProg (n + 4)) defaultLoopFuel
      = .ok (mkSt E s F (h1 ++ [.arr ((Spec.AES.cipher Nr w C).map .u8)]) g, .fallthrough) := by
  let S := mkSt E s F (h1 ++ [.arr (m.map .u8)]) g
  have hgc : gc < h1.length := by
    rw [readPath_arr] at hb
    obtain ⟨x, hx, -⟩ := bind_eq_some_inv hb
    exact nth?_lt _ _ _ hx
  have hbS : readPath (.arr S.heap) (.idx gc :: gpc) = some (blockOf (bxValue Nr (w.map packW ++ pad) dec)) :=
    (rd_app _ _ _ _ hgc).trans hb
  have hcS : readPath (.arr S.heap) (.idx cc :: qc) = some (.arr (C.map .u8)) :=
    rd_ctr h0 h1 _ cc qc _ he1
  have hsrcS : readRange S cc qc 0 16 = some (C.map .u8) := by
    rw [readRange_of_path S cc qc _ 0 16 hcS (by simp [hC])]
    simp [List.take_of_length_le, hC]
  have hmS : readPath (.arr S.heap) (.idx h1.length :: []) = some (.arr (m.map .u8)) := by
    simp only [S, mkSt, readPath_arr, nth_last, Option.bind_some]
    rfl
  obtain ⟨heap', hmod, hinv⟩ := encryptBlockInternal_gcmProg n S gc gpc Nr w pad dec cc qc 0 16 16 C
    h1.length [] 0 16 16 m hT hNr hNr' hw hks hbS hsrcS (Nat.le_refl _) (Nat.le_refl _) hmS
    (Nat.le_refl _) (Nat.le_refl _) (by simp [hm])
  have hval : (m.take 0 ++ Spec.AES.cipher Nr w C ++ m.drop (0 + 16)) = Spec.AES.cipher Nr w C := by
    rw [List.take_zero, List.nil_append, Nat.zero_add, List.drop_eq_nil_of_le (by omega),
      List.append_nil]
  rw [hval] at hmod
  have hl := modP_last h1 (.arr (m.map .u8)) (.arr ((Spec.AES.cipher Nr w C).map .u8))
  simp only [S, mkSt] at hmod
  rw [hl] at hmod
  cases hmod
  have hmk : nth? S.heap h1.length = some (.arr (m.map .u8)) := nth_last _ _
  have e2 : evalExpr S (.slice (.addr (.deref (.var "mask"))) (.lit 0) (.lit 16))
      = some (.hslice h1.length [] 0 16 16) := by
    rw [evalExpr_slice_deref S "mask" h1.length (m.map .u8) _ _ 0 16 hEm hmk
      (natOperand_lit _ 0 (by omega)) (natOperand_lit _ 16 (by omega)) (by omega) (by simp [hm])]
    simp [hm]
  have e3 : evalExpr S (.slice (.var "counter") (.lit 0) (.lit 16)) = some (.hslice cc qc 0 16 16) := by
    rw [evalExpr_slice_ptr S "counter" cc qc (C.map .u8) _ _ 0 16 hEc hcS
      (natOperand_lit _ 0 (by omega)) (natOperand_lit _ 16 (by omega)) (by omega) (by simp [hC])]
    simp [hC]
  refine call_S "EncryptBlockInternal" _ [.hptr gc gpc, .hslice h1.length [] 0 16 16, .hslice cc qc 0 16 16]
    none _ _ defaultLoopFuel ?_ ?_
  · have e1 : evalExpr S (.var "b") = some (.hptr gc gpc) := hEb
    show evalArgs S _ = _
    simp only [evalArgs, e1, e2, e3, Option.bind_eq_bind, Option.bind_some]
  · rw [callWith_succ]
    exact hinv

/-- `gcmInc32(counter)`: the counter block becomes `inc32` of it. -/
theorem ctr_inc (n : Nat) (E : List (String × GoValue)) (s : Store)
    (F : List (List (String × GoValue))) (g : List (String × Nat)) (h0 h1 xs : List GoValue)
    (cc : Nat) (qc : List Step) (C : List UInt8) (hC : C.length = 16)
    (he1 : modP (.arr h0) (.idx cc :: qc) (fun _ => some (.arr (C.map .u8))) = some (.arr h1))
    (hEc : E.lookup "counter" = some (.hptr cc qc)) :
    ∃ h1', modP (.arr h0) (.idx cc :: qc)
        (fun _ => some (.arr ((ofBlock (inc32 (toBlock C))).map .u8))) = some (.arr h1') ∧
      evalStmt (mkSt E s F (h1 ++ xs) g) (.call "gcmInc32" [.var "counter"])
          (callWith gcmProg (n + 4)) defaultLoopFuel
        = .ok (mkSt E s F (h1' ++ xs) g, .fallthrough) := by
  obtain ⟨h1', hA, hB⟩ := chain_ctr h0 h1 cc qc _ (.arr ((ofBlock (inc32 (toBlock C))).map .u8)) he1
  have hB' := modP_cells_append h1 h1' xs cc qc _ hB
  obtain ⟨hp', hm, -, hinv⟩ := gcmInc32_call (n + 2) (mkSt E s F (h1 ++ xs) g) cc qc C
    (rd_ctr h0 h1 xs cc qc _ he1) hC
  have hm' : modP (.arr (h1 ++ xs)) (.idx cc :: qc)
      (fun _ => some (.arr ((ofBlock (inc32 (toBlock C))).map .u8))) = some (.arr hp') := hm
  rw [hB'] at hm'
  cases hm'
  refine ⟨h1', hA, call_S "gcmInc32" _ [.hptr cc qc] none _ _ defaultLoopFuel ?_ ?_⟩
  · simp only [evalArgs, evalExpr, mkSt, hEc, Option.bind_eq_bind, Option.bind_some]
  · rw [callWith_succ]
    exact hinv

/-- `XORBytes(out, src, mask[:])`: the bytes of `src` XORed with the mask
    written over `out`. -/
theorem ctr_xor (hX : XorBytesSpec gcmProg) (n : Nat) (E : List (String × GoValue)) (s : Store)
    (F : List (List (String × GoValue))) (g : List (String × Nat)) (hp : List GoValue)
    (co : Nat) (qo : List Step) (oa la ca : Nat) (cs : Nat) (qs : List Step) (sa sl sca : Nat)
    (cm : Nat) (os' xsrc K : List UInt8)
    (hEo : E.lookup "out" = some (.hslice co qo oa la ca))
    (hEs : E.lookup "src" = some (.hslice cs qs sa sl sca))
    (hEm : E.lookup "mask" = some (.hptr cm []))
    (hout : readPath (.arr hp) (.idx co :: qo) = some (.arr (os'.map .u8)))
    (hol : oa + la ≤ os'.length)
    (hsrc : readRange (mkSt E s F hp g) cs qs sa sl = some (xsrc.map .u8))
    (hmk : nth? hp cm = some (.arr (K.map .u8))) (hK : K.length = 16)
    (hla : la < 2 ^ 63) (hsl : sl < 2 ^ 63) (hn : min sl 16 ≤ la)
    (hok : XorOk (.hslice co qo oa la ca) (.hslice cs qs sa sl sca) (min sl 16)) (hcm : cm ≠ co) :
    ∃ hp', modP (.arr hp) (.idx co :: qo)
        (fun _ => some (.arr ((os'.take oa ++ List.zipWith (· ^^^ ·) xsrc K
          ++ os'.drop (oa + (List.zipWith (· ^^^ ·) xsrc K).length)).map .u8))) = some (.arr hp') ∧
      evalStmt (mkSt E s F hp g) (.call "subtle.XORBytes" [.var "out", .var "src",
          .slice (.addr (.deref (.var "mask"))) (.lit 0) (.lit 16)]) (callWith gcmProg (n + 4))
          defaultLoopFuel
        = .ok (mkSt E s F hp' g, .fallthrough) := by
  let S := mkSt E s F hp g
  let Z := List.zipWith (· ^^^ ·) xsrc K
  have hxl : xsrc.length = sl := by simpa using Go.Gate.AesDeps.readRange_len hsrc
  have hZ : Z.length = min sl 16 := by simp [Z, List.length_zipWith, hxl, hK]
  have hd : readRange S co qo oa la = some (((os'.drop oa).take la).map .u8) := by
    rw [readRange_of_path S co qo _ oa la hout (by simp; omega), List.map_take, List.map_drop]
  have hy : readRange S cm [] 0 16 = some (K.map .u8) := by
    rw [readRange_eq S cm [] 0 16 _ (K.map .u8) hmk rfl (by simp [hK])]
    simp [List.take_of_length_le, hK]
  have hoky : XorOk (.hslice co qo oa la ca) (.hslice cm [] 0 16 16) (min sl 16) :=
    (xorOk_iff _ _ _ _ _ _ _ _ _ _ _).mpr (Or.inl (disj_cells cm co [] qo hcm))
  obtain ⟨hp3, hwr, hcall⟩ := hX (n + 3) S co cs cm qo qs [] oa la ca sa sl sca 0 16 16
    ((os'.drop oa).take la) xsrc K hd hsrc hy hla hsl (by omega) hn hok hoky
  obtain ⟨hp2, hm2, hw2⟩ := wr_prefix S co qo oa (os'.map .u8) Z ((os'.drop oa).take Z.length) hout
    (by simp; omega) (by rw [List.map_take, List.map_drop]) (by simp; omega)
  rw [hw2] at hwr
  have e := Option.some.inj hwr
  have hh : hp2 = hp3 := congrArg State.heap e
  subst hh
  refine ⟨hp2, ?_, ?_⟩
  · rw [← hm2]
    simp only [S, mkSt, List.map_append, List.map_take, List.map_drop, Z]
  · have hmk' : nth? S.heap cm = some (.arr (K.map .u8)) := hmk
    have e3 : evalExpr S (.slice (.addr (.deref (.var "mask"))) (.lit 0) (.lit 16))
        = some (.hslice cm [] 0 16 16) := by
      rw [evalExpr_slice_deref S "mask" cm (K.map .u8) _ _ 0 16 hEm hmk'
        (natOperand_lit _ 0 (by omega)) (natOperand_lit _ 16 (by omega)) (by omega) (by simp [hK])]
      simp [hK]
    refine call_S "subtle.XORBytes" _ [.hslice co qo oa la ca, .hslice cs qs sa sl sca,
      .hslice cm [] 0 16 16] _ _ _ defaultLoopFuel ?_ hcall
    have e1 : evalExpr S (.var "out") = some (.hslice co qo oa la ca) := hEo
    have e2 : evalExpr S (.var "src") = some (.hslice cs qs sa sl sca) := hEs
    show evalArgs S _ = _
    simp only [evalArgs, e1, e2, e3, Option.bind_eq_bind, Option.bind_some]


/-! ## A block written as bytes and read back -/

theorem be64_beBytes (y : UInt64) : be64Of (Go.Gate.Sha512Deps.beBytes y) = y := by
  apply UInt64.toNat_inj.mp
  rw [be64_toNat]
  have hy := y.toNat_lt
  simp only [Go.Gate.Sha512Deps.beBytes, List.getD_cons_zero, List.getD_cons_succ, u64_to_u8,
    UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.reduceToNat, Nat.reduceMod,
    Nat.shiftRight_eq_div_pow, Nat.reducePow]
  omega

theorem toBlock_ofBlock (B : Block) : toBlock (ofBlock B) = B := by
  rw [← feBlock_feOf B, ofBlock_fe, ← feBlock_be]
  have h8 : (Go.Gate.Sha512Deps.beBytes (feOf B).1).length = 8 := rfl
  rw [List.drop_left' h8, ← be64Of_take8, List.take_left' h8, be64_beBytes, be64_beBytes]

theorem ofBlock_length (B : Block) : (ofBlock B).length = 16 := by
  simp [ofBlock]

/-! ## One block of counter mode -/

/-- `G` written over `os` from `oo`. -/
def spliceAt (os : List UInt8) (oo : Nat) (G : List UInt8) : List UInt8 :=
  os.take oo ++ G ++ os.drop (oo + G.length)

/-- `gcmCounterCryptGeneric`'s environment. -/
def ctrEnv (cm gc : Nat) (gpc : List Step) (co : Nat) (qo : List Step) (oa la ca : Nat) (cs : Nat)
    (qs : List Step) (sa sl sca : Nat) (cc : Nat) (qc : List Step) : List (String × GoValue) :=
  [("mask", .hptr cm []), ("b", .hptr gc gpc), ("out", .hslice co qo oa la ca),
   ("src", .hslice cs qs sa sl sca), ("counter", .hptr cc qc)]

/-- The rest of `src` is read as it was, whether `src` is `out`'s array (at
    `out`'s offset, before it or after it) or elsewhere. -/
theorem src_window (st' : State) (H h0 h1 xs : List GoValue) (heq : st'.heap = h1 ++ xs)
    (co cc cs : Nat) (qo qc qs : List Step) (oo lo capo offs ls caps k : Nat)
    (os src G : List UInt8) (es : List GoValue) (C : GoValue)
    (hout : readPath (.arr H) (.idx co :: qo) = some (.arr (os.map .u8)))
    (hsP : readPath (.arr H) (.idx cs :: qs) = some (.arr es))
    (hsE : src.map .u8 = (es.drop offs).take ls) (hsl : offs + ls ≤ es.length)
    (he0 : modP (.arr H) (.idx co :: qo) (fun _ => some (.arr ((spliceAt os oo G).map .u8)))
      = some (.arr h0))
    (he1 : modP (.arr h0) (.idx cc :: qc) (fun _ => some C) = some (.arr h1))
    (hov : XorOk (.hslice co qo oo lo capo) (.hslice cs qs offs ls caps) ls)
    (hcco : cc ≠ co) (hccs : cc ≠ cs) (hG : G.length = k) (hk : k ≤ ls) (hoo : oo + lo ≤ os.length)
    (hlo : ls ≤ lo) :
    readRange st' cs qs (offs + k) (ls - k) = some ((src.drop k).map .u8) := by
  have key : (src.drop k).map .u8 = (es.drop (offs + k)).take (ls - k) := by
    rw [List.map_drop, hsE, List.drop_take, List.drop_drop]
  rcases (xorOk_iff _ _ _ _ _ _ _ _ _ _ _).mp hov with hd | ⟨hc, hq, ho⟩
  · have hcs : cs < H.length := by
      rw [readPath_arr] at hsP
      obtain ⟨x, hx, -⟩ := bind_eq_some_inv hsP
      exact nth?_lt _ _ _ hx
    have hr : readPath (.arr st'.heap) (.idx cs :: qs) = some (.arr es) := by
      rw [heq, rd_chain H h0 h1 xs co cc qo qc _ C he0 he1 cs qs hcs (by rw [disj_symm]; exact hd)
        (disj_cells _ _ _ _ hccs), hsP]
    rw [readRange_of_path st' cs qs es (offs + k) (ls - k) hr (by omega), key]
  · subst hc hq
    have hes : es = os.map .u8 := by
      rw [hout] at hsP
      injection hsP with h
      injection h with h
      exact h.symm
    subst hes
    have hr : readPath (.arr st'.heap) (.idx cs :: qs) = some (.arr ((spliceAt os oo G).map .u8)) := by
      rw [heq]
      exact rd_out H h0 h1 xs cs cc qs qc _ C he0 he1 hcco
    have hsl' : offs + ls ≤ os.length := by simpa using hsl
    rw [readRange_of_path st' cs qs _ (offs + k) (ls - k) hr
      (by simp only [spliceAt, List.length_map]; rw [splice_len _ _ _ (by omega)]; omega), key,
      ← List.map_drop, ← List.map_take, ← List.map_drop, ← List.map_take]
    unfold spliceAt
    rw [window_eq os G oo (offs + k) (ls - k) (by omega) (by omega)]

/-- One block of `gcmCounterCryptGeneric`: the three calls of `ctrStep`. -/
theorem ctr_step (hX : XorBytesSpec gcmProg) (n : Nat) (s : Store)
    (F : List (List (String × GoValue))) (g : List (String × Nat)) (H : List GoValue)
    (hG : GcmOK H g) (gc : Nat) (gpc : List Step) (Nr : Nat) (w : List Spec.AES.Word)
    (pad dec : List UInt32) (hNr : 2 ≤ Nr) (hNr' : Nr ≤ 14) (hw : w.length = 4 * (Nr + 1))
    (hks : (w.map packW ++ pad).length = 60)
    (hb : readPath (.arr H) (.idx gc :: gpc) = some (blockOf (bxValue Nr (w.map packW ++ pad) dec)))
    (co : Nat) (qo : List Step) (oo lo capo : Nat) (os : List UInt8)
    (hout : readPath (.arr H) (.idx co :: qo) = some (.arr (os.map .u8))) (hoo : oo + lo ≤ os.length)
    (hlo : lo < 2 ^ 63) (cs : Nat) (qs : List Step) (offs ls caps : Nat) (src : List UInt8)
    (es : List GoValue) (hsP : readPath (.arr H) (.idx cs :: qs) = some (.arr es))
    (hsE : src.map .u8 = (es.drop offs).take ls) (hsl : offs + ls ≤ es.length) (hls : ls ≤ lo)
    (cc : Nat) (qc : List Step) (icb : List UInt8)
    (hov : XorOk (.hslice co qo oo lo capo) (.hslice cs qs offs ls caps) ls) (hlen : ls < 2 ^ 36)
    (h13o : 13 ≤ co) (h13c : 13 ≤ cc) (hgo : gc ≠ co) (hgc : gc ≠ cc) (hcco : cc ≠ co)
    (hccs : cc ≠ cs) (j : Nat) (hj : 16 * j < ls) (h0 h1 : List GoValue) (m : List UInt8)
    (hm : m.length = 16)
    (he0 : modP (.arr H) (.idx co :: qo) (fun _ => some (.arr
      ((spliceAt os oo (gpre (Spec.AES.cipher Nr w) src (toBlock icb) j).2).map .u8))) = some (.arr h0))
    (he1 : modP (.arr h0) (.idx cc :: qc) (fun _ => some (.arr
      ((ofBlock (gpre (Spec.AES.cipher Nr w) src (toBlock icb) j).1).map .u8))) = some (.arr h1)) :
    ∃ (h0' h1' : List GoValue) (K : List UInt8), K.length = 16 ∧
      modP (.arr H) (.idx co :: qo) (fun _ => some (.arr ((spliceAt os oo
        (gpre (Spec.AES.cipher Nr w) src (toBlock icb) (j + 1)).2).map .u8))) = some (.arr h0') ∧
      modP (.arr h0') (.idx cc :: qc) (fun _ => some (.arr ((ofBlock
        (gpre (Spec.AES.cipher Nr w) src (toBlock icb) (j + 1)).1).map .u8))) = some (.arr h1') ∧
      evalStmtList (mkSt (ctrEnv H.length gc gpc co qo (oo + 16 * j) (lo - 16 * j) (capo - 16 * j)
          cs qs (offs + 16 * j) (ls - 16 * j) (caps - 16 * j) cc qc) s F (h1 ++ [.arr (m.map .u8)]) g)
          ctrStep (callWith gcmProg (n + 4)) defaultLoopFuel
        = .ok (mkSt (ctrEnv H.length gc gpc co qo (oo + 16 * j) (lo - 16 * j) (capo - 16 * j)
          cs qs (offs + 16 * j) (ls - 16 * j) (caps - 16 * j) cc qc) s F
          (h1' ++ [.arr (K.map .u8)]) g, .fallthrough) := by
  let ciph := Spec.AES.cipher Nr w
  let P := gpre ciph src (toBlock icb) j
  let E := ctrEnv H.length gc gpc co qo (oo + 16 * j) (lo - 16 * j) (capo - 16 * j)
    cs qs (offs + 16 * j) (ls - 16 * j) (caps - 16 * j) cc qc
  have hsrcl : src.length = ls := by
    have := congrArg List.length hsE
    simp at this
    omega
  have hGl : P.2.length = 16 * j := by
    rw [gpre_len ciph src (cipher_len Nr w) _ j]
    omega
  have hcol : co < H.length := by
    rw [readPath_arr] at hout
    obtain ⟨x, hx, -⟩ := bind_eq_some_inv hout
    exact nth?_lt _ _ _ hx
  have hgcl : gc < H.length := by
    rw [readPath_arr] at hb
    obtain ⟨x, hx, -⟩ := bind_eq_some_inv hb
    exact nth?_lt _ _ _ hx
  have hHl : h1.length = H.length := by rw [modP_len he1, modP_len he0]
  have hG1 : GcmOK h1 g := (hG.write co qo _ h13o he0).write cc qc _ h13c he1
  have hb1 : readPath (.arr h1) (.idx gc :: gpc) = some (blockOf (bxValue Nr (w.map packW ++ pad) dec)) := by
    have := rd_chain H h0 h1 [] co cc qo qc _ _ he0 he1 gc gpc hgcl (disj_cells _ _ _ _ hgo.symm)
      (disj_cells _ _ _ _ hgc.symm)
    rw [List.append_nil] at this
    rw [this, hb]
  let C := ofBlock P.1
  have hC : C.length = 16 := ofBlock_length _
  have s1 := ctr_enc n E s F g h0 h1 gc gpc Nr w pad dec cc qc C m ((hG1.append _).tables) hNr hNr' hw
    hks hb1 he1 hC hm rfl (by rw [hHl]; rfl) rfl
  let K := ciph C
  have hK : K.length = 16 := cipher_len Nr w C
  obtain ⟨h1'', hA, s2⟩ := ctr_inc n E s F g h0 h1 [.arr (K.map .u8)] cc qc C hC he1 rfl
  have hinc : ofBlock (inc32 (toBlock C)) = ofBlock (gpre ciph src (toBlock icb) (j + 1)).1 := by
    rw [toBlock_ofBlock, gpre_succ]
    rfl
  rw [hinc] at hA
  have h1''l : h1''.length = H.length := by rw [modP_len hA, modP_len he0]
  have hok : XorOk (.hslice co qo (oo + 16 * j) (lo - 16 * j) (capo - 16 * j))
      (.hslice cs qs (offs + 16 * j) (ls - 16 * j) (caps - 16 * j)) (min (ls - 16 * j) 16) := by
    rcases (xorOk_iff _ _ _ _ _ _ _ _ _ _ _).mp hov with hd | ⟨hc, hq, ho⟩
    · exact (xorOk_iff _ _ _ _ _ _ _ _ _ _ _).mpr (Or.inl hd)
    · exact (xorOk_iff _ _ _ _ _ _ _ _ _ _ _).mpr (Or.inr ⟨hc, hq, by omega⟩)
  obtain ⟨hp3, hm3, s3⟩ := ctr_xor hX n E s F g (h1'' ++ [.arr (K.map .u8)]) co qo (oo + 16 * j)
    (lo - 16 * j) (capo - 16 * j) cs qs (offs + 16 * j) (ls - 16 * j) (caps - 16 * j) H.length
    (spliceAt os oo P.2) (src.drop (16 * j)) K rfl rfl rfl
    (rd_out H h0 h1'' _ co cc qo qc _ _ he0 hA hcco)
    (by simp only [spliceAt]; rw [splice_len _ _ _ (by omega)]; omega)
    (src_window _ H h0 h1'' _ rfl co cc cs qo qc qs oo lo capo offs ls caps (16 * j) os src P.2 es _
      hout hsP hsE hsl he0 hA hov hcco hccs hGl (by omega) hoo hls)
    (by rw [← h1''l]; exact nth_last _ _) hK (by omega) (by omega) (by omega) hok (by omega)
  have hZl : (List.zipWith (· ^^^ ·) (src.drop (16 * j)) K).length = min (ls - 16 * j) 16 := by
    simp [List.length_zipWith, hK, hsrcl]
  have hlist : (spliceAt os oo P.2).take (oo + 16 * j) ++ List.zipWith (· ^^^ ·) (src.drop (16 * j)) K
      ++ (spliceAt os oo P.2).drop (oo + 16 * j + (List.zipWith (· ^^^ ·) (src.drop (16 * j)) K).length)
      = spliceAt os oo (gpre ciph src (toBlock icb) (j + 1)).2 := by
    unfold spliceAt
    rw [show oo + 16 * j = oo + P.2.length by rw [hGl], splice_next os P.2 _ oo
      (by rw [hZl, hGl]; omega)]
    have e : P.2 ++ List.zipWith (· ^^^ ·) (src.drop (16 * j)) K
        = (gpre ciph src (toBlock icb) (j + 1)).2 := by
      rw [gpre_succ]
      show P.2 ++ _ = P.2 ++ List.zipWith (· ^^^ ·) ((src.drop (16 * j)).take 16) (ciph (ofBlock P.1))
      rw [zip_take16 _ _ (by rw [cipher_len]; exact Nat.le_refl 16)]
    rw [e]
  rw [hlist] at hm3
  obtain ⟨h0', h1', hB0, hB1, hB2⟩ := chain_out H h0 h1'' co cc qo qc _
    (.arr ((spliceAt os oo (gpre ciph src (toBlock icb) (j + 1)).2).map .u8)) _ hcco.symm he0 hA
  have hB3 := modP_cells_append h1'' h1' [.arr (K.map .u8)] co qo _ hB2
  rw [hB3] at hm3
  cases hm3
  refine ⟨h0', h1', K, hK, hB0, hB1, ?_⟩
  rw [ctrStep, evalStmtList_cons _ _ _ _ _ _ s1, evalStmtList_cons _ _ _ _ _ _ s2,
    evalStmtList_cons _ _ _ _ _ _ s3]
  exact evalStmtList_nil _ _ _


theorem ev_src_ge16 (S : State) (cs : Nat) (qs : List Step) (sa sl sca : Nat)
    (hs : S.env.lookup "src" = some (.hslice cs qs sa sl sca)) (hl : sl < 2 ^ 63) :
    evalExpr S (.bin .ge (.len (.var "src")) (.lit 16)) = some (.bool (decide (16 ≤ sl))) := by
  rw [evalExpr_bin_litr S .ge _ 16 rfl nofun nofun, evalExpr_len_hslice S "src" cs qs sa sl sca hs hl]
  have : i64Ops.lt (Int64.ofNat sl) (Int64.ofNat 16) = decide (sl < 16) := i64_lt sl 16 hl (by omega)
  simp only [Option.bind_some, coerceLit, show (16 : Nat) < 2 ^ 63 by omega, ite_true, binVal_i64,
    applyIntOp, this]
  by_cases h : 16 ≤ sl <;> simp [h] <;> omega

theorem ev_src_gt0 (S : State) (cs : Nat) (qs : List Step) (sa sl sca : Nat)
    (hs : S.env.lookup "src" = some (.hslice cs qs sa sl sca)) (hl : sl < 2 ^ 63) :
    evalExpr S (.bin .gt (.len (.var "src")) (.lit 0)) = some (.bool (decide (0 < sl))) := by
  rw [evalExpr_bin_litr S .gt _ 0 rfl nofun nofun, evalExpr_len_hslice S "src" cs qs sa sl sca hs hl]
  simp only [Option.bind_some, coerceLit, Nat.two_pow_pos 63, ite_true]
  exact binVal_gt0 sl hl

theorem fuel_ctr (ls : Nat) (h : ls < 2 ^ 36) : ls / 16 ≤ defaultLoopFuel := by
  unfold defaultLoopFuel
  omega

/-- **Theorem 3, counter mode.** `gcmCounterCryptGeneric(&g.cipher, out, src,
    &counter)` writes SP 800-38D's `GCTR_K(ICB, src)` over `out` from its
    offset, `ICB` the counter block, and leaves the counter `inc32` applied
    once per block, the partial last block included; in place too. -/
theorem gcmCounterCrypt_call (hX : XorBytesSpec gcmProg) (n : Nat) (st : State) (gc : Nat)
    (gp : List Step) (Nr : Nat) (w : List Spec.AES.Word) (pad dec : List UInt32)
    (co : Nat) (qo : List Step) (oo lo capo : Nat) (os : List UInt8)
    (cs : Nat) (qs : List Step) (offs ls caps : Nat) (src : List UInt8)
    (cc : Nat) (qc : List Step) (icb : List UInt8)
    (hG : GcmOK st.heap st.globals) (hNr : 2 ≤ Nr ∧ Nr ≤ 14) (hw : w.length = 4 * (Nr + 1))
    (hks : (w.map packW ++ pad).length = 60)
    (hb : readPath (.arr st.heap) (.idx gc :: (gp ++ [.fld "cipher"]))
      = some (blockOf (bxValue Nr (w.map packW ++ pad) dec)))
    (hsrc : readRange st cs qs offs ls = some (src.map .u8)) (hcs : ls ≤ caps)
    (hout : readPath (.arr st.heap) (.idx co :: qo) = some (.arr (os.map .u8)))
    (hlo : ls ≤ lo ∧ lo ≤ capo ∧ oo + lo ≤ os.length ∧ lo < 2 ^ 63)
    (hctr : readPath (.arr st.heap) (.idx cc :: qc) = some (.arr (icb.map .u8)))
    (hicb : icb.length = 16)
    (hov : XorOk (.hslice co qo oo lo capo) (.hslice cs qs offs ls caps) ls)
    (hlen : ls < 2 ^ 36)
    (hcells : 13 ≤ co ∧ 13 ≤ cc ∧ gc ≠ co ∧ gc ≠ cc ∧ cc ≠ co ∧ cc ≠ cs) :
    ∃ hp0 hp1 hp', modP (.arr st.heap) (.idx co :: qo) (fun _ => some (.arr ((os.take oo ++
          Spec.GCM.gctr (Spec.AES.cipher Nr w) (toBlock icb) src ++ os.drop (oo + ls)).map .u8)))
        = some (.arr hp0) ∧
      modP (.arr hp0) (.idx cc :: qc) (fun _ => some (.arr
          ((ofBlock (Nat.repeat inc32 ((ls + 15) / 16) (toBlock icb))).map .u8))) = some (.arr hp1) ∧
      Grows hp1 hp' ∧ GcmOK hp' st.globals ∧
      invoke gcmProg (callWith gcmProg (n + 4)) "gcmCounterCryptGeneric"
          [.hptr gc (gp ++ [.fld "cipher"]), .hslice co qo oo lo capo, .hslice cs qs offs ls caps,
           .hptr cc qc] st
        = .ok (none, { st with heap := hp' }) := by
  obtain ⟨hNr1, hNr2⟩ := hNr
  obtain ⟨hlo1, hlo2, hoo, hlo63⟩ := hlo
  obtain ⟨h13o, h13c, hgo, hgc, hcco, hccs⟩ := hcells
  obtain ⟨es, hsP, hsl, hsE⟩ := readPath_of_range hsrc
  have hsrcl : src.length = ls := by simpa using Go.Gate.AesDeps.readRange_len hsrc
  let H := st.heap
  let s := st.store
  let F := st.frames ++ [st.env]
  let g := st.globals
  let gpc := gp ++ [Step.fld "cipher"]
  let ciph := Spec.AES.cipher Nr w
  let Pj := fun j => gpre ciph src (toBlock icb) j
  let Ej := fun j => ctrEnv H.length gc gpc co qo (oo + 16 * j) (lo - 16 * j) (capo - 16 * j)
    cs qs (offs + 16 * j) (ls - 16 * j) (caps - 16 * j) cc qc
  let N := ls / 16
  have hN : N = ls / 16 := rfl
  let calls := callWith gcmProg (n + 4)
  let E0 : List (String × GoValue) := [("b", .hptr gc gpc), ("out", .hslice co qo oo lo capo),
    ("src", .hslice cs qs offs ls caps), ("counter", .hptr cc qc)]
  let Inv : Nat → State → Prop := fun j S => ∃ (h0 h1 : List GoValue) (m : List UInt8),
    m.length = 16 ∧
    modP (.arr H) (.idx co :: qo) (fun _ => some (.arr ((spliceAt os oo (Pj j).2).map .u8)))
      = some (.arr h0) ∧
    modP (.arr h0) (.idx cc :: qc) (fun _ => some (.arr ((ofBlock (Pj j).1).map .u8)))
      = some (.arr h1) ∧
    S = mkSt (Ej j) s F (h1 ++ [.arr (m.map .u8)]) g
  -- the start: the mask declared, nothing written
  have t1 : evalStmt (mkSt E0 s F H g) (.varDeclHeap "mask" (.array 16 .byte)) calls defaultLoopFuel
      = .ok (mkSt (Ej 0) s F (H ++ [.arr ((List.replicate 16 (0 : UInt8)).map .u8)]) g,
          .fallthrough) := by
    rw [varDeclHeap_eq _ _ _ (.arr ((List.replicate 16 (0 : UInt8)).map .u8)) _ _ rfl]
    rfl
  have hInv0 : Inv 0 (mkSt (Ej 0) s F (H ++ [.arr ((List.replicate 16 (0 : UInt8)).map .u8)]) g) := by
    have e0 : spliceAt os oo (Pj 0).2 = os := by
      show os.take oo ++ [] ++ os.drop (oo + 0) = os
      simp
    have e1 : ofBlock (Pj 0).1 = icb := ofBlock_toBlock icb hicb
    refine ⟨H, H, List.replicate 16 0, by simp, ?_, ?_, rfl⟩
    · rw [e0]; exact modP_self _ _ _ hout
    · rw [e1]; exact modP_self _ _ _ hctr
  -- the condition
  have hcond : ∀ j S, j ≤ N → Inv j S →
      condOf (.bin .ge (.len (.var "src")) (.lit 16)) S = .ok (decide (j < N)) := by
    rintro j S hj ⟨h0, h1, m, -, -, -, rfl⟩
    have he := ev_src_ge16 (mkSt (Ej j) s F (h1 ++ [.arr (m.map .u8)]) g) cs qs (offs + 16 * j)
      (ls - 16 * j) (caps - 16 * j) rfl (by omega)
    simp only [condOf, he, reqVal, bind, Except.bind]
    congr 2
    exact propext ⟨fun _ => by omega, fun _ => by omega⟩
  -- one full block, and the two re-slices
  have hstep : ∀ j S, j < N → Inv j S →
      ∃ S', condStep ctrLoopBody calls defaultLoopFuel S = .ok (S', .fallthrough) ∧ Inv (j + 1) S' := by
    rintro j S hj ⟨h0, h1, m, hm, he0, he1, rfl⟩
    obtain ⟨h0', h1', K, hK, hB0, hB1, hev⟩ := ctr_step hX n s F g H hG gc gpc Nr w pad dec hNr1 hNr2
      hw hks hb co qo oo lo capo os hout hoo hlo63 cs qs offs ls caps src es hsP hsE hsl hlo1 cc qc icb
      hov hlen h13o h13c hgo hgc hcco hccs j (by omega) h0 h1 m hm he0 he1
    let E1 := ctrEnv H.length gc gpc co qo (oo + 16 * (j + 1)) (lo - 16 * (j + 1))
      (capo - 16 * (j + 1)) cs qs (offs + 16 * j) (ls - 16 * j) (caps - 16 * j) cc qc
    have a1 : evalStmt (mkSt (Ej j) s F (h1' ++ [.arr (K.map .u8)]) g)
        (.assign "out" (.slice (.var "out") (.lit 16) (.len (.var "out")))) calls defaultLoopFuel
        = .ok (mkSt E1 s F (h1' ++ [.arr (K.map .u8)]) g, .fallthrough) := by
      refine assign_S "out" _ (.hslice co qo (oo + 16 * (j + 1)) (lo - 16 * (j + 1))
        (capo - 16 * (j + 1))) E1 calls defaultLoopFuel ?_ rfl rfl
      rw [evalExpr_slice_hslice _ "out" co qo (oo + 16 * j) (lo - 16 * j) (capo - 16 * j) _ _ 16
        (lo - 16 * j) rfl (natOperand_lit _ 16 (by omega))
        (natOperand_i64 _ _ _ (evalExpr_len_hslice _ "out" co qo _ _ _ rfl (by omega)) (by omega))
        (by omega) (by omega)]
      congr 2 <;> omega
    have a2 : evalStmt (mkSt E1 s F (h1' ++ [.arr (K.map .u8)]) g)
        (.assign "src" (.slice (.var "src") (.lit 16) (.len (.var "src")))) calls defaultLoopFuel
        = .ok (mkSt (Ej (j + 1)) s F (h1' ++ [.arr (K.map .u8)]) g, .fallthrough) := by
      refine assign_S "src" _ (.hslice cs qs (offs + 16 * (j + 1)) (ls - 16 * (j + 1))
        (caps - 16 * (j + 1))) (Ej (j + 1)) calls defaultLoopFuel ?_ rfl rfl
      rw [evalExpr_slice_hslice _ "src" cs qs (offs + 16 * j) (ls - 16 * j) (caps - 16 * j) _ _ 16
        (ls - 16 * j) rfl (natOperand_lit _ 16 (by omega))
        (natOperand_i64 _ _ _ (evalExpr_len_hslice _ "src" cs qs _ _ _ rfl (by omega)) (by omega))
        (by omega) (by omega)]
      congr 2 <;> omega
    have hbody : evalStmtList (mkSt (Ej j) s F (h1 ++ [.arr (m.map .u8)]) g) ctrLoopBody calls
        defaultLoopFuel = .ok (mkSt (Ej (j + 1)) s F (h1' ++ [.arr (K.map .u8)]) g, .fallthrough) := by
      rw [ctrLoopBody, evalStmtList_append_fuel _ _ _ _ _ _ hev, evalStmtList_cons _ _ _ _ _ _ a1,
        evalStmtList_cons _ _ _ _ _ _ a2]
      exact evalStmtList_nil _ _ _
    refine ⟨mkSt (Ej (j + 1)) s F (h1' ++ [.arr (K.map .u8)]) g, ?_, h0', h1', K, hK, hB0, hB1, rfl⟩
    simp only [condStep, hbody, bind, Except.bind]
    rfl
  obtain ⟨SN, hloop, h0N, h1N, mN, hmN, he0N, he1N, hSN⟩ := forCond_pure_idx _
    (.bin .ge (.len (.var "src")) (.lit 16)) ctrLoopBody calls defaultLoopFuel N Inv hcond hstep hInv0
    (fuel_ctr ls hlen)
  subst hSN
  -- the partial last block, if any
  have htail : ∃ (jf : Nat) (h0 h1 : List GoValue) (m : List UInt8), jf = (ls + 15) / 16 ∧
      m.length = 16 ∧
      modP (.arr H) (.idx co :: qo) (fun _ => some (.arr ((spliceAt os oo (Pj jf).2).map .u8)))
        = some (.arr h0) ∧
      modP (.arr h0) (.idx cc :: qc) (fun _ => some (.arr ((ofBlock (Pj jf).1).map .u8)))
        = some (.arr h1) ∧
      evalStmt (mkSt (Ej N) s F (h1N ++ [.arr (mN.map .u8)]) g)
          (.ifElse (.bin .gt (.len (.var "src")) (.lit 0)) ctrStep []) calls defaultLoopFuel
        = .ok (mkSt (Ej N) s F (h1 ++ [.arr (m.map .u8)]) g, .fallthrough) := by
    have hc := ev_src_gt0 (mkSt (Ej N) s F (h1N ++ [.arr (mN.map .u8)]) g) cs qs (offs + 16 * N)
      (ls - 16 * N) (caps - 16 * N) rfl (by omega)
    by_cases hr : 16 * N < ls
    · obtain ⟨h0', h1', K, hK, hB0, hB1, hev⟩ := ctr_step hX n s F g H hG gc gpc Nr w pad dec hNr1
        hNr2 hw hks hb co qo oo lo capo os hout hoo hlo63 cs qs offs ls caps src es hsP hsE hsl hlo1
        cc qc icb hov hlen h13o h13c hgo hgc hcco hccs N hr h0N h1N mN hmN he0N he1N
      refine ⟨N + 1, h0', h1', K, by omega, hK, hB0, hB1, ?_⟩
      have := ifElse_true_S _ ctrStep [] _ _ .fallthrough calls defaultLoopFuel
        (by rw [hc]; simp; omega) hev
      rw [scopeOut_self] at this
      exact this
    · refine ⟨N, h0N, h1N, mN, by omega, hmN, he0N, he1N, ?_⟩
      have := ifElse_false_S _ ctrStep [] _ _ .fallthrough calls defaultLoopFuel
        (by rw [hc]; simp; omega) (evalStmtList_nil _ _ _)
      rw [scopeOut_self] at this
      exact this
  obtain ⟨jf, h0f, h1f, mf, hjf, hmf, he0f, he1f, htl⟩ := htail
  have hbody : evalStmts (mkSt E0 s F H g) counterCryptBody calls
      = .ok (mkSt (Ej N) s F (h1f ++ [.arr (mf.map .u8)]) g, none) := by
    refine evalStmts_of_fallthrough _ _ _ _ _ ?_
    rw [counterCryptBody, evalStmtList_cons _ _ _ _ _ _ t1, evalStmtList_cons _ _ _ _ _ _ hloop,
      evalStmtList_cons _ _ _ _ _ _ htl]
    exact evalStmtList_nil _ _ _
  have hGl : (Pj jf).2.length = ls := by
    rw [gpre_len ciph src (cipher_len Nr w) _ jf, hsrcl, hjf]
    omega
  have hgctr : (Pj jf).2 = Spec.GCM.gctr (Spec.AES.cipher Nr w) (toBlock icb) src := by
    rw [gctr_gpre, hsrcl, hjf]
  have hsp : spliceAt os oo (Pj jf).2
      = os.take oo ++ Spec.GCM.gctr (Spec.AES.cipher Nr w) (toBlock icb) src ++ os.drop (oo + ls) := by
    unfold spliceAt
    rw [hGl, hgctr]
  have hct : (Pj jf).1 = Nat.repeat inc32 ((ls + 15) / 16) (toBlock icb) := by
    rw [gpre_fst, hjf]
  rw [hsp] at he0f
  rw [hct] at he1f
  refine ⟨h0f, h1f, h1f ++ [.arr (mf.map .u8)], he0f, he1f, Grows.append _ _,
    ((hG.write co qo _ h13o he0f).write cc qc _ h13c he1f).append _, ?_⟩
  exact invoke_S gcmProg calls "gcmCounterCryptGeneric" _ _ st none E0 (Ej N) _
    lookup_gcmCounterCryptGeneric gcmCounterCryptGeneric_distinct rfl hbody

/-! ## Checks -/

open Go.Phase2.AES (byteCell unhex)
open Go.Phase2.GCM (keyK ivK)
open Go.Phase2.XorBytes (XorVec xorVecs xorSetup xorSliceBytes)

/-- `XORBytes` in `gcmProg` on one of go1.24.7's `xor` vectors: the count is
    `min(len x, len y)`, the state is the one `XorBytesSpec` gives (the
    `writeRange` of `x ^ y` at `dst`), and `dst` holds go1.24.7's bytes and
    `XORBytes.result`'s. -/
def xorVecOk (v : XorVec) : Bool :=
  let x := Go.Phase2.XorBytes.hexBytes v.x
  let y := Go.Phase2.XorBytes.hexBytes v.y
  let n := min x.length y.length
  let dst := v.dstBytes
  let z := List.zipWith (· ^^^ ·) x y
  match xorSetup v.dstAlias.1 x y v.dstAlias.2 with
  | (st, args) =>
    match runProg gcmProg 2 "subtle.XORBytes" args st, args.head? with
    | .ok (some (.i64 k), st'), some (.hslice cd qd od ld capd) =>
        k == Int64.ofNat n &&
        (writeRange cd qd st od (z.map .u8)).map (·.heap) == some st'.heap &&
        st'.env == st.env && st'.frames == st.frames &&
        xorSliceBytes st' (.hslice cd qd od ld capd) == some (z ++ dst.drop n) &&
        z ++ dst.drop n == (Go.Fips140.Subtle.Derived.XORBytes.result dst.toArray x.toArray
          y.toArray n).toList &&
        z ++ dst.drop n == Go.Phase2.XorBytes.hexBytes v.out
    | _, _ => false

#guard xorVecs.length == 8 && (xorVecs.filter (·.overlap != "")).length == 2
#guard xorVecs.all xorVecOk

-- `XorOk` on the overlap pairs of Phase2/GCMProg.lean (`dst` first): exact and
-- separate cells pass, inexact overlaps fail, ranges that meet nowhere pass,
-- and so does a range ending where `dst` begins.
#guard xorOkB (.hslice 0 [] 0 4 4) (.hslice 0 [] 0 4 4) 4
#guard xorOkB (.hslice 0 [] 0 4 4) (.hslice 1 [] 0 4 4) 4
#guard !xorOkB (.hslice 0 [] 0 4 8) (.hslice 0 [] 1 4 7) 4
#guard !xorOkB (.hslice 0 [] 0 4 8) (.hslice 0 [] 3 4 5) 4
#guard xorOkB (.hslice 0 [] 0 4 8) (.hslice 0 [] 4 4 4) 4
#guard xorOkB (.hslice 0 [] 4 4 4) (.hslice 0 [] 0 4 8) 4
#guard xorOkB (.hslice 0 [.fld "a"] 0 4 4) (.hslice 0 [.fld "b"] 0 4 4) 4
#guard !xorOkB (.hslice 0 [] 0 4 4) (.hslice 0 [.idx 0] 0 4 4) 4

-- `gcmInc32` wraps the last four bytes and leaves the first twelve.
#guard Go.Phase2.GCM.inc32Run (unhex "000102030405060708090a0bffffffff") ==
  some (ofBlock (inc32 (toBlock (unhex "000102030405060708090a0bffffffff"))))
#guard ofBlock (inc32 (toBlock (unhex "000102030405060708090a0bffffffff"))) ==
  unhex "000102030405060708090a0b00000000"
#guard Go.Phase2.GCM.inc32Run (unhex "000102030405060708090a0b00000001") ==
  some (ofBlock (inc32 (toBlock (unhex "000102030405060708090a0b00000001"))))
#guard ofBlock (inc32 (toBlock (unhex "000102030405060708090a0b00000001"))) ==
  unhex "000102030405060708090a0b00000002"
#guard [unhex "000102030405060708090a0bffffffff", unhex "fffefdfcfbfaf9f8f7f6f5f4f3f2f1f0"].all
  fun b => ofBlock (inc32 (toBlock b))
    == b.take 12 ++ beBytes32 (be32 (b.getD 12 0) (b.getD 13 0) (b.getD 14 0) (b.getD 15 0) + 1)

/-- The claim of `gcmCounterCrypt_call` on a concrete call, the `GCM` of a
    sixteen-byte key from `gcmNew`: `lay` 0 is a separate `out` three bytes
    longer than `src` (0xa5 before the call), 1 is in place, 2 is in place at
    byte 16 of a cell with sixteen bytes before the window and five after it.
    The heap after is the start heap with `out`'s cell and the counter's cell
    replaced, and one cell more. -/
def ctrClaim (key icb src : List UInt8) (lay : Nat) : Bool :=
  match Go.Phase2.GCM.gcmNew key 12 16 with
  | some (.gcm (.hptr gc gp), st) =>
      let c := st.heap.length
      let ls := src.length
      let pre : List UInt8 := (List.range 16).map fun i => UInt8.ofNat (200 + i)
      let post : List UInt8 := [1, 2, 3, 4, 5]
      let a5 := List.replicate (ls + 3) (0xa5 : UInt8)
      let (cells, os, oo, lo, capo, sv, cc) :
          List GoValue × List UInt8 × Nat × Nat × Nat × GoValue × Nat :=
        match lay with
        | 0 => ([byteCell a5, byteCell src, byteCell icb], a5, 0, ls + 3, ls + 3,
            .hslice (c + 1) [] 0 ls ls, c + 2)
        | 1 => ([byteCell src, byteCell icb], src, 0, ls, ls, .hslice c [] 0 ls ls, c + 1)
        | _ => ([byteCell (pre ++ src ++ post), byteCell icb], pre ++ src ++ post, 16, ls, ls + 5,
            .hslice c [] 16 ls (ls + 5), c + 1)
      let st1 := { st with heap := st.heap ++ cells }
      let ref := Spec.GCM.gctr (Spec.AES.cipher 10 (Spec.AES.keyExpansion 4 10 key)) (toBlock icb) src
      let outB := os.take oo ++ ref ++ os.drop (oo + ls)
      let ctrB := ofBlock (Nat.repeat inc32 ((ls + 15) / 16) (toBlock icb))
      match invoke gcmProg (callWith gcmProg 4) "gcmCounterCryptGeneric"
          [.hptr gc (gp ++ [.fld "cipher"]), .hslice c [] oo lo capo, sv, .hptr cc []] st1 with
      | .ok (none, st') =>
          st'.heap.length == st1.heap.length + 1 &&
          st'.heap.take st1.heap.length
            == (st1.heap.set c (byteCell outB)).set cc (byteCell ctrB) &&
          st'.env == st1.env && st'.frames == st1.frames && st'.globals == st1.globals
      | _ => false
  | _ => false

/-- go1.24.7's `ctr` vectors (tools/gen-gcm-kat.sh, Tests/GCMKAT.lean): key,
    counter block, input, output, counter block after; the counter crosses
    the 32-bit wrap. -/
def ctrVecs : List (String × String × String × String × String) :=
  [ ("26456483a2c1e0ff1e3d5c7b9ab9d8f7", "5a7998b7d6f51433527190affffffffe",
     "3f5e7d9cbbdaf91837567594b3d2f1102f4e6d8cabcae90827466584a3c2e1001f3e5d7c9bbad9f81736557493b2d1f0",
     "9b88124b474574c0e23cfb2a7737c1c27e50980d5310564d9811e22e31b5a2c147ebeccc5cf8be17b8c609a374228503",
     "5a7998b7d6f51433527190af00000001")
  , ("26456483a2c1e0ff1e3d5c7b9ab9d8f7", "5a7998b7d6f51433527190affffffffe",
     "3f5e7d9cbbdaf91837567594b3d2f1102f", "9b88124b474574c0e23cfb2a7737c1c27e",
     "5a7998b7d6f51433527190af00000000")
  , ("26456483a2c1e0ff1e3d5c7b9ab9d8f7", "5a7998b7d6f51433527190affffffffe", "", "",
     "5a7998b7d6f51433527190affffffffe") ]

#guard ctrVecs.all fun (k, c, p, ct, o) =>
  let key := unhex k
  let icb := unhex c
  let pt := unhex p
  Spec.GCM.gctr (Spec.AES.cipher 10 (Spec.AES.keyExpansion 4 10 key)) (toBlock icb) pt == unhex ct &&
  ofBlock (Nat.repeat inc32 ((pt.length + 15) / 16) (toBlock icb)) == unhex o &&
  [0, 1, 2].all (ctrClaim key icb pt)

#guard [0, 1, 15, 16, 17, 33].all fun l =>
  let src := (List.range l).map fun i => UInt8.ofNat (3 * i + 1)
  [0, 1, 2].all (ctrClaim keyK (ivK ++ [0, 0, 0, 2]) src) &&
    [0, 1, 2].all (ctrClaim keyK (ivK ++ [0xff, 0xff, 0xff, 0xff]) src)

end Go.Gate.GcmCtr
