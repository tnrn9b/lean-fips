/-
  Gate/GcmAuth.lean — `J0` and the authentication tag (theorem 4):
  `deriveCounterGeneric` and `gcmAuthGeneric` from any state, against
  SP 800-38D's Step 2 and Step 5 of Algorithms 4 and 5; and
  `subtle.ConstantTimeCompare` over heap slices.

  * `byteEq_call`: `ConstantTimeByteEq(x, y)` is `1` when the bytes are
    equal and `0` otherwise (`byteEq_val`: `(uint32(x ^ y) - 1) >> 31` over
    the 256 values of `x ^ y`).
  * `constantTimeCompare_call`: two heap slices holding `xs` and `ys`, any
    lengths: `1` when `xs = ys`, `0` otherwise, the state unchanged. The loop
    ORs the byte differences (`orAcc`), zero exactly when the bytes agree
    (`orAcc_eq`).
  * `deriveCounter_call` (theorem 4, `J0`): a 96-bit nonce is copied into
    the counter block and its last byte set to one; any other nonce is
    hashed with its length block (`make([]byte, 16)`, the length in bits at
    byte 8) by `ghash_call` with two inputs, which is SP 800-38D's
    `GHASH_H(IV ‖ 0^(s+64) ‖ [len(IV)]_64)` (`j0_other`). Every nonce
    length below `2^36` bytes, the empty one included.
  * `gcmAuth_call` (theorem 4, the tag): the length block (`len(A)` first,
    in bits, `lenBlock_auth`), `ghash_call` with three inputs into the fresh
    `S` (`auth_flatten`), and `XORBytes` with the mask over `out`'s first
    sixteen bytes (`zip_ofBlock_toBlock`). `out` is written only by the last
    call, so only its overlap with the mask matters (`XorOk`).
  * Statement helpers: `make` (`define_makeSlice_S`), a call with its result
    discarded and whole right-hand-side arguments (`callTo_none_eq`), the
    variadic slice literal of slices (`evalRhs_sliceLit_slices`,
    `evalElems_two`, `evalElems_three`), `len(x) == k` (`ev_len_eq`),
    `uint64(len(x)) * 8` (`ev_bits`), `&*x` (`ev_addr_deref`).
  * The checks run the three functions on concrete states: `J0` for nonces
    of 0 to 60 bytes (test cases 4, 5 and 6's `Y0` and the CAVP one-byte
    nonce), the tag of test case 4 (`|A| = 20 ≠ |C| = 60`) at two offsets of
    `out`, and `ConstantTimeCompare` on equal, unequal and different-length
    slices.
-/
import GoFips140Lean.Gate.GcmCtr

namespace Go.Gate.GcmAuth

open Go Go.Compose Go.Gate.GcmBody Go.Gate.GcmField Go.Gate.GcmGhash Go.Gate.GcmCtr
open Go.Phase2.GCM (gcmProg)
open Go.Spec.GCM (Block toBlock ofBlock zpad be64)
open Go.Gate.Sha512Put (bind_eq_some_inv)

set_option autoImplicit false

/-! ## `ConstantTimeByteEq` and `ConstantTimeCompare` -/

#guard (List.range 256).all fun z =>
  u32_to_int ((u8_to_u32 (UInt8.ofNat z) - 1) >>> UInt32.ofNat 31) == (if UInt8.ofNat z = 0 then 1 else 0)
theorem byteEq_val : ∀ z : UInt8,
    u32_to_int ((u8_to_u32 z - 1) >>> UInt32.ofNat 31) = (if z = 0 then 1 else 0) := by
  decide

theorem byteEq_expr (E : List (String × GoValue)) (s : Store) (F : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (x y : UInt8)
    (hx : E.lookup "x" = some (.u8 x)) (hy : E.lookup "y" = some (.u8 y)) :
    evalExpr (mkSt E s F hp g) (.conv .int (.bin .shr (.bin .sub (.conv .uint32
        (.bin .xor (.var "x") (.var "y"))) (.lit 1)) (.lit 31)))
      = some (.i64 (u32_to_int ((u8_to_u32 (x ^^^ y) - 1) >>> UInt32.ofNat 31))) := by
  have e1 : evalExpr (mkSt E s F hp g) (.bin .xor (.var "x") (.var "y")) = some (.u8 (x ^^^ y)) := by
    rw [evalExpr_bin_plain _ .xor _ _ rfl rfl nofun nofun]
    simp only [evalExpr, mkSt, hx, hy, Option.bind_some]
    rfl
  rw [show evalExpr (mkSt E s F hp g) (.conv .int (.bin .shr (.bin .sub (.conv .uint32
        (.bin .xor (.var "x") (.var "y"))) (.lit 1)) (.lit 31)))
      = (evalExpr (mkSt E s F hp g) (.bin .shr (.bin .sub (.conv .uint32
        (.bin .xor (.var "x") (.var "y"))) (.lit 1)) (.lit 31))).bind (convVal .int) from rfl,
    rd_shr_lit _ _ 31 (by omega), evalExpr_bin_litr _ .sub _ 1 rfl nofun nofun]
  rw [show evalExpr (mkSt E s F hp g) (.conv .uint32 (.bin .xor (.var "x") (.var "y")))
      = (evalExpr (mkSt E s F hp g) (.bin .xor (.var "x") (.var "y"))).bind (convVal .uint32) from rfl,
    e1]
  rfl

theorem byteEq_call (n : Nat) (st : State) (x y : UInt8) :
    invoke gcmProg (callWith gcmProg n) "subtle.ConstantTimeByteEq" [.u8 x, .u8 y] st
      = .ok (some (.i64 (if x = y then 1 else 0)), st) := by
  let E : List (String × GoValue) := [("x", .u8 x), ("y", .u8 y)]
  have hv := byteEq_expr E st.store (st.frames ++ [st.env]) st.heap st.globals x y rfl rfl
  rw [byteEq_val] at hv
  simp only [UInt8.xor_eq_zero_iff] at hv
  have hb : evalStmts (mkSt E st.store (st.frames ++ [st.env]) st.heap st.globals) byteEqBody
      (callWith gcmProg n)
      = .ok (mkSt E st.store (st.frames ++ [st.env]) st.heap st.globals,
          some (.i64 (if x = y then 1 else 0))) := by
    refine evalStmts_of_returned _ _ _ _ _ _ ?_
    rw [byteEqBody]
    exact evalStmtList_cons_ret _ _ _ _ _ _ _ (ret_S _ _ _ _ hv (by split <;> rfl))
  exact invoke_S gcmProg _ "subtle.ConstantTimeByteEq" _ [.u8 x, .u8 y] st _ E E st.heap
    lookup_byteEq byteEq_distinct rfl hb

/-- The OR of the first `j` byte differences. -/
def orAcc (xs ys : List UInt8) (j : Nat) : UInt8 :=
  (List.range j).foldl (fun a i => a ||| (xs.getD i 0 ^^^ ys.getD i 0)) 0

theorem orAcc_succ (xs ys : List UInt8) (j : Nat) :
    orAcc xs ys (j + 1) = orAcc xs ys j ||| (xs.getD j 0 ^^^ ys.getD j 0) := by
  simp only [orAcc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem orAcc_zero (xs ys : List UInt8) :
    ∀ j, orAcc xs ys j = 0 ↔ ∀ i < j, xs.getD i 0 = ys.getD i 0
  | 0 => by simp [orAcc]
  | j + 1 => by
      rw [orAcc_succ, UInt8.or_eq_zero_iff, orAcc_zero xs ys j, UInt8.xor_eq_zero_iff]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact h1 i h
        · subst h; exact h2
      · intro h
        exact ⟨fun i hi => h i (by omega), h j (by omega)⟩

theorem orAcc_eq (xs ys : List UInt8) (hx : xs.length = ys.length) :
    orAcc xs ys xs.length = 0 ↔ xs = ys := by
  rw [orAcc_zero]
  constructor
  · intro h
    apply List.ext_getElem hx
    intro i h1 h2
    have := h i h1
    simpa [List.getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this
  · rintro rfl i _
    rfl

/-- `x[i]` of a heap slice holding `xs`, `i < len`. -/
theorem rd_slice_elem (st : State) (c : Nat) (q : List Step) (o l : Nat) (xs : List UInt8)
    (h : readRange st c q o l = some (xs.map .u8)) (j : Nat) (hj : j < l) :
    readPath (.arr st.heap) (.idx c :: (q ++ [.idx (o + j)])) = some (.u8 (xs.getD j 0)) := by
  obtain ⟨es, hes, -, hxs⟩ := readPath_of_range h
  have hxl : xs.length = l := by simpa using Go.Gate.AesDeps.readRange_len h
  rw [← List.cons_append, readPath_append, hes]
  simp only [Option.bind_some]
  rw [readPath_idx1]
  exact nth_of_take_drop es o l j xs hxs.symm hxl hj

theorem constantTimeCompare_call (n : Nat) (st : State) (cx : Nat) (qx : List Step)
    (ox lx capx : Nat) (cy : Nat) (qy : List Step) (oy ly capy : Nat) (xs ys : List UInt8)
    (hx : readRange st cx qx ox lx = some (xs.map .u8))
    (hy : readRange st cy qy oy ly = some (ys.map .u8)) (hlx : lx < 2 ^ 63) (hly : ly < 2 ^ 63) :
    invoke gcmProg (callWith gcmProg (n + 1)) "subtle.ConstantTimeCompare"
        [.hslice cx qx ox lx capx, .hslice cy qy oy ly capy] st
      = .ok (some (.i64 (if xs = ys then 1 else 0)), st) := by
  have hxl : xs.length = lx := by simpa using Go.Gate.AesDeps.readRange_len hx
  have hyl : ys.length = ly := by simpa using Go.Gate.AesDeps.readRange_len hy
  let s := st.store
  let F := st.frames ++ [st.env]
  let g := st.globals
  let H := st.heap
  let X := GoValue.hslice cx qx ox lx capx
  let Y := GoValue.hslice cy qy oy ly capy
  let E0 : List (String × GoValue) := [("x", X), ("y", Y)]
  let calls := callWith gcmProg (n + 1)
  have hne : evalExpr (mkSt E0 s F H g) (.bin .ne (.len (.var "x")) (.len (.var "y")))
      = some (.bool (!decide (lx = ly))) := by
    rw [evalExpr_bin_plain _ .ne _ _ rfl rfl nofun nofun,
      evalExpr_len_hslice _ "x" cx qx ox lx capx rfl hlx,
      evalExpr_len_hslice _ "y" cy qy oy ly capy rfl hly]
    exact binVal_ne lx ly hlx hly
  by_cases hl : lx = ly
  · subst hl
    let V := fun j => GoValue.u8 (orAcc xs ys j)
    let S0 := mkSt (("v", V 0) :: E0) s F H g
    have s1 : evalStmt (mkSt E0 s F H g) (.ifReturn (.bin .ne (.len (.var "x")) (.len (.var "y")))
        (.conv .int (.lit 0))) calls defaultLoopFuel = .ok (mkSt E0 s F H g, .fallthrough) :=
      ifReturn_false_S _ _ _ calls defaultLoopFuel (by rw [hne]; simp)
    have s2 : evalStmt (mkSt E0 s F H g) (.varDecl "v" .byte) calls defaultLoopFuel
        = .ok (S0, .fallthrough) := varDecl_S "v" .byte (.u8 0) calls defaultLoopFuel rfl
    let P : Nat → State → Prop := fun j S => S = mkSt (("v", V j) :: E0) s F H g
    have hstep : ∀ j S, j < lx → P j S → ∃ S', loopStepC "i" compareLoopBody calls defaultLoopFuel j S
        = .ok (S', .fallthrough) ∧ P (j + 1) S' := by
      intro j S hj hP
      subst hP
      refine ⟨mkSt (("v", V (j + 1)) :: E0) s F H g, ?_, rfl⟩
      let I := GoValue.i64 (Int64.ofNat j)
      let stIn := mkSt (("i", I) :: ("v", V j) :: E0) s F H g
      have rx := rd_slice_elem stIn cx qx ox lx xs hx j hj
      have ry := rd_slice_elem stIn cy qy oy lx ys hy j hj
      have hv : evalExpr stIn (.bin .or (.var "v") (.bin .xor (.index (.var "x") (.var "i"))
          (.index (.var "y") (.var "i")))) = some (V (j + 1)) := by
        rw [evalExpr_bin_plain _ .or _ _ rfl rfl nofun nofun,
          evalExpr_bin_plain _ .xor _ _ rfl rfl nofun nofun,
          ev_index stIn "x" "i" cx qx ox lx capx j rfl rfl hj (by omega),
          ev_index stIn "y" "i" cy qy oy lx capy j rfl rfl hj (by omega)]
        erw [rx, ry]
        simp only [V, orAcc_succ]
        rfl
      have hb : evalStmtList stIn compareLoopBody calls defaultLoopFuel
          = .ok (mkSt (("i", I) :: ("v", V (j + 1)) :: E0) s F H g, .fallthrough) := by
        rw [compareLoopBody, evalStmtList_cons _ _ _ _ _ _
          (compound_S .or "v" _ (V (j + 1)) _ calls defaultLoopFuel hv rfl)]
        exact evalStmtList_nil _ _ _
      have hb' : evalStmtList { (mkSt (("v", V j) :: E0) s F H g) with
          env := ("i", GoValue.i64 (Int64.ofNat j)) :: (mkSt (("v", V j) :: E0) s F H g).env }
          compareLoopBody calls defaultLoopFuel
          = .ok (mkSt (("i", I) :: ("v", V (j + 1)) :: E0) s F H g, .fallthrough) := hb
      simp only [loopStepC, hb', bind, Except.bind]
      rfl
    obtain ⟨Sm, hloop, hPm⟩ := forCount_exists_idx S0 "i" (.len (.var "x")) compareLoopBody calls
      defaultLoopFuel (.i64 (Int64.ofNat lx)) lx P compareLoop_safe
      (evalExpr_len_hslice _ "x" cx qx ox lx capx rfl hlx) (loopBound_ofNat lx hlx) rfl hstep
    subst hPm
    let R := GoValue.i64 (if orAcc xs ys lx = 0 then 1 else 0)
    have s4 : evalStmt (mkSt (("v", V lx) :: E0) s F H g) (.callTo (some (.var "%t0"))
        "subtle.ConstantTimeByteEq" [.var "v", .conv .uint8 (.lit 0)]) calls defaultLoopFuel
        = .ok (mkSt (("%t0", R) :: ("v", V lx) :: E0) s F H g, .fallthrough) := by
      refine callTo_fresh_S "%t0" _ _ [V lx, .u8 0] R H calls defaultLoopFuel ?_ ?_ rfl
        (by simp only [R]; split <;> rfl)
      · rfl
      · show callWith gcmProg (n + 1) _ _ _ = _
        rw [callWith_succ]
        exact byteEq_call n _ _ _
    have s5 : evalStmt (mkSt (("%t0", R) :: ("v", V lx) :: E0) s F H g) (.ret (.var "%t0")) calls
        defaultLoopFuel = .ok (mkSt (("%t0", R) :: ("v", V lx) :: E0) s F H g, .returned (some R)) :=
      ret_S _ _ _ _ rfl (by simp only [R]; split <;> rfl)
    have hb : evalStmts (mkSt E0 s F H g) compareBody calls
        = .ok (mkSt (("%t0", R) :: ("v", V lx) :: E0) s F H g, some R) := by
      refine evalStmts_of_returned _ _ _ _ _ _ ?_
      rw [compareBody, evalStmtList_cons _ _ _ _ _ _ s1, evalStmtList_cons _ _ _ _ _ _ s2,
        evalStmtList_cons _ _ _ _ _ _ hloop, evalStmtList_cons _ _ _ _ _ _ s4]
      exact evalStmtList_cons_ret _ _ _ _ _ _ _ s5
    have hR : R = .i64 (if xs = ys then 1 else 0) := by
      simp only [R]
      rw [← hxl]
      simp only [orAcc_eq xs ys (by omega)]
    rw [← hR]
    exact invoke_S gcmProg calls "subtle.ConstantTimeCompare" _ [X, Y] st _ E0 _ H lookup_compare
      compare_distinct rfl hb
  · have s1 : evalStmt (mkSt E0 s F H g) (.ifReturn (.bin .ne (.len (.var "x")) (.len (.var "y")))
        (.conv .int (.lit 0))) calls defaultLoopFuel
        = .ok (mkSt E0 s F H g, .returned (some (.i64 (Int64.ofNat 0)))) :=
      ifReturn_true_S _ _ _ _ calls defaultLoopFuel (by rw [hne]; simp [hl]) (ev_conv_int0 _) rfl
    have hb : evalStmts (mkSt E0 s F H g) compareBody calls
        = .ok (mkSt E0 s F H g, some (.i64 (Int64.ofNat 0))) := by
      refine evalStmts_of_returned _ _ _ _ _ _ ?_
      rw [compareBody]
      exact evalStmtList_cons_ret _ _ _ _ _ _ _ s1
    have hxy : xs ≠ ys := fun h => hl (by rw [← hxl, ← hyl, h])
    simp only [hxy, ↓reduceIte]
    exact invoke_S gcmProg calls "subtle.ConstantTimeCompare" _ [X, Y] st _ E0 E0 H lookup_compare
      compare_distinct rfl hb

/-! ## `J0` -/

theorem beBytes_be64 (v : UInt64) : Go.Gate.Sha512Deps.beBytes v = be64 v.toNat := by
  have hv := v.toNat_lt
  simp only [Go.Gate.Sha512Deps.beBytes, be64, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply UInt8.toNat_inj.mp
    simp only [u64_to_u8, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.reduceToNat,
      Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.toUInt8_eq, UInt8.toNat_ofNat',
      Nat.reduceMul, Nat.reduceSub]
    omega

theorem ofBlock_xor (a b : Block) :
    ofBlock (a ^^^ b) = List.zipWith (· ^^^ ·) (ofBlock a) (ofBlock b) := by
  simp only [ofBlock, List.zipWith_map, List.zipWith_self]
  apply List.map_congr_left
  intro i _
  apply UInt8.toNat_inj.mp
  simp only [BitVec.ushiftRight_xor_distrib, BitVec.toNat_xor, UInt8.toNat_xor, Nat.toUInt8_eq]
  exact Nat.xor_mod_two_pow (n := 8) ..

theorem zip_ofBlock_toBlock (S : Block) (m : List UInt8) (hm : m.length = 16) :
    List.zipWith (· ^^^ ·) (ofBlock S) m = ofBlock (S ^^^ toBlock m) := by
  rw [ofBlock_xor, ofBlock_toBlock m hm]

/-- `x := make([]t, k)`. -/
theorem define_makeSlice_S (e : List (String × GoValue)) (s : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (x : String) (t : GoType) (k : Nat) (z : GoValue)
    (calls : Calls) (fuel : Nat) (hz : zeroVal t = some z) :
    evalStmt (mkSt e s fs hp g) (.define x (.makeSlice t k)) calls fuel
      = .ok (mkSt ((x, .hslice hp.length [] 0 k k) :: e) s fs (hp ++ [.arr (List.replicate k z)]) g,
          .fallthrough) := by
  simp [evalStmt, evalRhs, hz, reqVal, reqNoPtr, GoValue.hasPtr, GoValue.ptrsBelow, bind,
    Except.bind, mkSt]

/-- `f(args)` with its result discarded, the arguments whole right-hand sides. -/
theorem callTo_none_eq (st st1 st2 : State) (f : String) (args : List GoExpr) (vs : List GoValue)
    (r : Option GoValue) (calls : Calls) (fuel : Nat)
    (ha : evalRhsArgs st args = some (vs, st1)) (hc : calls f vs st1 = .ok (r, st2)) :
    evalStmt st (.callTo none f args) calls fuel = .ok (st2, .fallthrough) := by
  simp [evalStmt, ha, reqVal, hc, writeResult, bind, Except.bind]

/-- A slice literal of slices: a fresh cell holding the headers. -/
theorem evalRhs_sliceLit_slices (st : State) (t : GoType) (es : List GoExpr) (v : GoValue)
    (vs : List GoValue) (hz : zeroVal (.slice t) = none) (he : evalElems st es = some (v :: vs))
    (hk : vs.all (sameKind v) = true) :
    evalRhs st (.sliceLit (.slice t) es)
      = some (.hslice st.heap.length [] 0 (vs.length + 1) (vs.length + 1),
          { st with heap := st.heap ++ [.arr (v :: vs)] }) := by
  simp only [List.all_eq_true] at hk
  simp [evalRhs, he, hz]
  exact hk

theorem evalElems_two (st : State) (a b : GoExpr) (c1 c2 : Nat) (q1 q2 : List Step)
    (o1 l1 p1 o2 l2 p2 : Nat)
    (ha : evalExpr st a = some (.hslice c1 q1 o1 l1 p1)) (hb : evalExpr st b = some (.hslice c2 q2 o2 l2 p2)) :
    evalElems st [a, b] = some [.hslice c1 q1 o1 l1 p1, .hslice c2 q2 o2 l2 p2] := by
  simp [evalElems, ha, hb, GoValue.hasPtr, GoValue.ptrsBelow]

theorem evalElems_three (st : State) (a b d : GoExpr) (c1 c2 c3 : Nat) (q1 q2 q3 : List Step)
    (o1 l1 p1 o2 l2 p2 o3 l3 p3 : Nat)
    (ha : evalExpr st a = some (.hslice c1 q1 o1 l1 p1)) (hb : evalExpr st b = some (.hslice c2 q2 o2 l2 p2))
    (hd : evalExpr st d = some (.hslice c3 q3 o3 l3 p3)) :
    evalElems st [a, b, d]
      = some [.hslice c1 q1 o1 l1 p1, .hslice c2 q2 o2 l2 p2, .hslice c3 q3 o3 l3 p3] := by
  simp [evalElems, ha, hb, hd, GoValue.hasPtr, GoValue.ptrsBelow]

theorem ev_len_eq (st : State) (x : String) (c : Nat) (q : List Step) (o l cap k : Nat)
    (hx : st.env.lookup x = some (.hslice c q o l cap)) (hl : l < 2 ^ 63) (hk : k < 2 ^ 63) :
    evalExpr st (.bin .eq (.len (.var x)) (.lit k)) = some (.bool (decide (l = k))) := by
  rw [evalExpr_bin_litr st .eq _ k rfl nofun nofun, evalExpr_len_hslice st x c q o l cap hx hl]
  have := i64_beq l k hl hk
  simp only [Option.bind_some, coerceLit, hk, ite_true, binVal_i64, applyIntOp, i64Ops]
  rw [this]

/-- `binVal` on two `uint64`s, without unfolding its match. -/
theorem binVal_u64 (op : GoBinOp) (a b : UInt64) :
    binVal op (.u64 a) (.u64 b) = applyIntOp u64Ops .u64 op a b := rfl

theorem ev_bits (st : State) (x : String) (c : Nat) (q : List Step) (o l cap : Nat)
    (hx : st.env.lookup x = some (.hslice c q o l cap)) (hl : l < 2 ^ 36) :
    evalExpr st (.bin .mul (.conv .uint64 (.len (.var x))) (.lit 8))
      = some (.u64 (UInt64.ofNat (8 * l))) := by
  rw [evalExpr_bin_litr st .mul _ 8 rfl nofun nofun]
  rw [show evalExpr st (.conv .uint64 (.len (.var x)))
      = (evalExpr st (.len (.var x))).bind (convVal .uint64) from rfl,
    evalExpr_len_hslice st x c q o l cap hx (by omega)]
  simp only [Option.bind_some, convVal, coerceLit, show (8 : Nat) < 2 ^ 64 by omega, ite_true]
  rw [binVal_u64]
  show some (GoValue.u64 ((Int64.ofNat l).toUInt64 * UInt64.ofNat 8)) = _
  congr 2
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_mul]
  omega


theorem cell_lt {hp : List GoValue} {c : Nat} {q : List Step} {v : GoValue}
    (h : readPath (.arr hp) (.idx c :: q) = some v) : c < hp.length := by
  rw [readPath_arr] at h
  obtain ⟨x, hx, -⟩ := bind_eq_some_inv h
  exact nth?_lt _ _ _ hx

/-- A read below the cells a call appended. -/
theorem rd_app2 (a xs : List GoValue) (c : Nat) (q : List Step) (v : GoValue)
    (h : readPath (.arr a) (.idx c :: q) = some v) : readPath (.arr (a ++ xs)) (.idx c :: q) = some v :=
  (rd_app a xs c q (cell_lt h)).trans h

/-- A range read below the cells a call appended. -/
theorem rr_app (st st' : State) (xs : List GoValue) (heq : st'.heap = st.heap ++ xs) (c : Nat)
    (q : List Step) (o l : Nat) (vs : List GoValue) (h : readRange st c q o l = some vs) :
    readRange st' c q o l = some vs := by
  obtain ⟨es, hes, hl, rfl⟩ := readPath_of_range h
  exact readRange_of_path st' c q es o l (by rw [heq]; exact rd_app2 _ _ _ _ _ hes) hl

theorem conv_byte1 (st : State) : evalExpr st (.conv .byte (.lit 1)) = some (.u8 1) := by
  simp [evalExpr, litLike, coerceLitToType, coerceLit]

theorem j0_96 (H : Block) (iv : List UInt8) (h : iv.length = 12) :
    ofBlock (Spec.GCM.j0 H iv) = iv ++ [0, 0, 0, 1] := by
  simp only [Spec.GCM.j0, h, Nat.reduceMul, ite_true]
  exact ofBlock_toBlock _ (by simp [h])

/-- The length block of a nonce: 64 zero bits and the length in bits. -/
theorem lenBlock_nonce (ln : Nat) (hl : ln < 2 ^ 36) :
    (List.replicate 16 (0 : UInt8)).take 8 ++ Go.Gate.Sha512Deps.beBytes (UInt64.ofNat (8 * ln)) ++
        (List.replicate 16 (0 : UInt8)).drop (8 + 8)
      = List.replicate 8 0 ++ be64 (8 * ln) := by
  rw [beBytes_be64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  simp

theorem be64_len (k : Nat) : (be64 k).length = 8 := by simp [be64]

theorem zpad16 (X : List UInt8) (h : X.length = 16) : zpad X = X := by
  show X ++ List.replicate ((16 - X.length % 16) % 16) 0 = X
  rw [h]
  simp

theorem j0_other (H : Block) (iv : List UInt8) (h : iv.length ≠ 12) :
    ofBlock (Spec.GCM.ghash H ([iv, List.replicate 8 0 ++ be64 (8 * iv.length)].map zpad).flatten)
      = ofBlock (Spec.GCM.j0 H iv) := by
  have h' : ¬ (8 * iv.length = 96) := by omega
  simp only [Spec.GCM.j0, h', ite_false, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil]
  rw [zpad16 (List.replicate 8 0 ++ be64 (8 * iv.length)) (by simp [be64_len])]
  simp only [List.append_assoc]

/-- The two branches of `deriveCounterGeneric`: a 96-bit nonce, and any other. -/
def deriveTrue : List GoStmt :=
  [.copyTo none (.slice (.var "counter") (.lit 0) (.lit 16)) (.var "nonce"),
   .store (.idx (.deref (.var "counter")) (.lit 15)) (.conv .byte (.lit 1))]

def deriveFalse : List GoStmt :=
  [.define "lenBlock" (.makeSlice .byte 16),
   .call
     "byteorder.BEPutUint64"
     [.slice (.var "lenBlock") (.lit 8) (.len (.var "lenBlock")),
      .bin .mul (.conv .uint64 (.len (.var "nonce"))) (.lit 8)],
   .callTo
     none
     "ghash"
     [.var "counter", .var "H", .sliceLit (.slice .byte) [.var "nonce", .var "lenBlock"]]]

theorem deriveCounterBody_eq :
    deriveCounterBody = [.ifElse (.bin .eq (.len (.var "nonce")) (.lit 12)) deriveTrue deriveFalse] :=
  rfl

/-- **Theorem 4, `J0`.** `deriveCounterGeneric(&H, &counter, nonce)` writes
    SP 800-38D's `J_0` for the hash subkey `H` and the nonce into `counter`,
    a cell of sixteen zero bytes, for every nonce length. -/
theorem deriveCounter_call (n : Nat) (st : State) (hG : GcmOK st.heap st.globals)
    (ch cc : Nat) (hb : List UInt8) (cn : Nat) (qn : List Step) (on ln capn : Nat)
    (iv : List UInt8)
    (hh : readPath (.arr st.heap) [.idx ch] = some (.arr (hb.map .u8))) (hb16 : hb.length = 16)
    (hc : readPath (.arr st.heap) [.idx cc] = some (.arr ((List.replicate 16 (0 : UInt8)).map .u8)))
    (hiv : readRange st cn qn on ln = some (iv.map .u8)) (hcap : ln ≤ capn) (hl : ln < 2 ^ 36)
    (hcc : 13 ≤ cc) :
    ∃ hp0 hp', modP (.arr st.heap) [.idx cc]
        (fun _ => some (.arr ((ofBlock (Spec.GCM.j0 (toBlock hb) iv)).map .u8))) = some (.arr hp0) ∧
      Grows hp0 hp' ∧ GcmOK hp' st.globals ∧
      invoke gcmProg (callWith gcmProg (n + 4)) "deriveCounterGeneric"
          [.hptr ch [], .hptr cc [], .hslice cn qn on ln capn] st
        = .ok (none, { st with heap := hp' }) := by
  have hivl : iv.length = ln := by simpa using Go.Gate.AesDeps.readRange_len hiv
  let H := st.heap
  let s := st.store
  let F := st.frames ++ [st.env]
  let g := st.globals
  let N := GoValue.hslice cn qn on ln capn
  let E0 : List (String × GoValue) := [("H", .hptr ch []), ("counter", .hptr cc []), ("nonce", N)]
  let calls := callWith gcmProg (n + 4)
  let Z : List UInt8 := List.replicate 16 0
  have hZ : Z.length = 16 := by simp [Z]
  have hcond := ev_len_eq (mkSt E0 s F H g) "nonce" cn qn on ln capn 12 rfl (by omega) (by omega)
  have hccl : cc < H.length := cell_lt hc
  by_cases h12 : ln = 12
  · subst h12
    let L1 : List UInt8 := iv ++ [0, 0, 0, 0]
    let L2 : List UInt8 := iv ++ [0, 0, 0, 1]
    have hd : evalExpr (mkSt E0 s F H g) (.slice (.var "counter") (.lit 0) (.lit 16))
        = some (.hslice cc [] 0 16 16) := by
      rw [evalExpr_slice_ptr (mkSt E0 s F H g) "counter" cc [] (Z.map .u8) _ _ 0 16 rfl hc
        (natOperand_lit _ 0 (by omega)) (natOperand_lit _ 16 (by omega)) (by omega) (by simp [hZ])]
      simp [hZ]
    obtain ⟨hp1, hm1, hw1⟩ := wr_prefix (mkSt E0 s F H g) cc [] 0 (Z.map .u8) iv (Z.take 12) hc
      (by simp [hZ, hivl]) (by simp [hivl, Z]) (by simp [hivl, Z])
    have e1 : (Z.map GoValue.u8).take 0 ++ iv.map .u8 ++ (Z.map GoValue.u8).drop (0 + iv.length)
        = L1.map .u8 := by
      simp [Z, L1, hivl]
    rw [e1] at hm1
    have c1 : evalStmt (mkSt E0 s F H g) (.copyTo none (.slice (.var "counter") (.lit 0) (.lit 16))
        (.var "nonce")) calls defaultLoopFuel = .ok (mkSt E0 s F hp1 g, .fallthrough) :=
      copyTo_none_eq _ _ _ _ cc [] 0 16 16 cn qn on 12 capn (iv.map .u8) calls defaultLoopFuel hd rfl
        hiv hw1
    have hn1 : nth? hp1 cc = some (.arr (L1.map .u8)) := by
      obtain ⟨a, b, -, hb', hr⟩ := readPath_modP _ _ _ _ hm1
      rw [readPath_idx1] at hr
      rw [hr, ← hb']
    have hcl1 : cc < hp1.length := nth?_lt _ _ _ hn1
    have hL1 : nth? (L1.map GoValue.u8) 15 = some (.u8 0) := by
      rw [nth?_eq_getElem?]
      simp [L1, hivl]
    have hL2 : setNth? (L1.map GoValue.u8) 15 (.u8 1) = some (L2.map .u8) := by
      rw [setNth?_eq_set _ _ _ (by simp [L1, hivl])]
      simp only [L1, L2, List.map_append]
      rw [List.set_append_right _ _ (by simp [hivl])]
      simp [hivl]
    let hp2 := hp1.set cc (.arr (L2.map .u8))
    have hs2 : setNth? hp1 cc (.arr (L2.map .u8)) = some hp2 := setNth?_eq_set _ _ _ hcl1
    have c2 : evalStmt (mkSt E0 s F hp1 g) (.store (.idx (.deref (.var "counter")) (.lit 15))
        (.conv .byte (.lit 1))) calls defaultLoopFuel = .ok (mkSt E0 s F hp2 g, .fallthrough) :=
      store_S _ _ (.u8 1) (.heap cc [.idx 15]) hp2 calls defaultLoopFuel (conv_byte1 _) rfl rfl
        (writeLoc_cell_idx _ cc 15 _ _ (.u8 0) (.u8 1) hp2 hn1 hL1 rfl hL2 hs2)
    have hm2 : modP (.arr H) [.idx cc] (fun _ => some (.arr (L2.map .u8))) = some (.arr hp2) := by
      have e := modP_modP [.idx cc] (.arr H) (fun _ => some (.arr (L1.map .u8)))
        (fun _ => some (.arr (L2.map .u8))) _ hm1
      simp only [Option.bind_some] at e
      rw [← e]
      exact modP_arr_of hn1 rfl hs2
    have hJ : ofBlock (Spec.GCM.j0 (toBlock hb) iv) = L2 := j0_96 _ iv hivl
    rw [hJ]
    have hbody : evalStmts (mkSt E0 s F H g) deriveCounterBody calls
        = .ok (mkSt E0 s F hp2 g, none) := by
      refine evalStmts_of_fallthrough _ _ _ _ _ ?_
      have ht : evalStmtList (mkSt E0 s F H g) deriveTrue calls defaultLoopFuel
          = .ok (mkSt E0 s F hp2 g, .fallthrough) := by
        rw [deriveTrue, evalStmtList_cons _ _ _ _ _ _ c1, evalStmtList_cons _ _ _ _ _ _ c2]
        exact evalStmtList_nil _ _ _
      have := ifElse_true_S _ deriveTrue deriveFalse E0 hp2 .fallthrough calls defaultLoopFuel
        (by rw [hcond]; simp) ht
      rw [scopeOut_self] at this
      rw [deriveCounterBody_eq, evalStmtList_cons _ _ _ _ _ _ this]
      exact evalStmtList_nil _ _ _
    exact ⟨hp2, hp2, hm2, Grows.refl _, hG.write cc [] _ hcc hm2,
      invoke_S gcmProg calls "deriveCounterGeneric" _ _ st none E0 E0 hp2
        lookup_deriveCounterGeneric deriveCounterGeneric_distinct rfl hbody⟩
  · let L := H.length
    let Zc := GoValue.arr (Z.map .u8)
    let E1 : List (String × GoValue) := ("lenBlock", .hslice L [] 0 16 16) :: E0
    have d1 : evalStmt (mkSt E0 s F H g) (.define "lenBlock" (.makeSlice .byte 16)) calls
        defaultLoopFuel = .ok (mkSt E1 s F (H ++ [Zc]) g, .fallthrough) := by
      have := define_makeSlice_S E0 s F H g "lenBlock" .byte 16 (.u8 0) calls defaultLoopFuel rfl
      rw [this, show List.replicate 16 (GoValue.u8 0) = Z.map GoValue.u8 by simp [Z]]
    let W := UInt64.ofNat (8 * ln)
    let LB : List UInt8 := List.replicate 8 0 ++ be64 (8 * ln)
    have hLB : LB.length = 16 := by simp [LB, be64_len]
    let LBc := GoValue.arr (LB.map .u8)
    have hZc : readPath (.arr (H ++ [Zc])) [.idx L] = some (.arr (Z.map .u8)) := by
      rw [readPath_idx1, nth_last]
    obtain ⟨hpB, hmB, -, hinvB⟩ := bePutUint64_call (n + 3) (mkSt E1 s F (H ++ [Zc]) g) L [] 8 8 8
      Z W hZc (by omega) (by simp [hZ])
    rw [lenBlock_nonce ln hl] at hmB
    have hlast := modP_last H Zc LBc
    simp only [mkSt] at hmB
    rw [hlast] at hmB
    cases hmB
    have d2 : evalStmt (mkSt E1 s F (H ++ [Zc]) g) (.call "byteorder.BEPutUint64"
        [.slice (.var "lenBlock") (.lit 8) (.len (.var "lenBlock")),
         .bin .mul (.conv .uint64 (.len (.var "nonce"))) (.lit 8)]) calls defaultLoopFuel
        = .ok (mkSt E1 s F (H ++ [LBc]) g, .fallthrough) := by
      refine call_S "byteorder.BEPutUint64" _ [.hslice L [] 8 8 8, .u64 W] none _ calls
        defaultLoopFuel ?_ ?_
      · have e1 : evalExpr (mkSt E1 s F (H ++ [Zc]) g)
            (.slice (.var "lenBlock") (.lit 8) (.len (.var "lenBlock"))) = some (.hslice L [] 8 8 8) := by
          rw [evalExpr_slice_hslice _ "lenBlock" L [] 0 16 16 _ _ 8 16 rfl
            (natOperand_lit _ 8 (by omega))
            (natOperand_i64 _ _ 16 (evalExpr_len_hslice _ "lenBlock" L [] 0 16 16 rfl (by omega))
              (by omega)) (by omega) (by omega)]
        have e2 := ev_bits (mkSt E1 s F (H ++ [Zc]) g) "nonce" cn qn on ln capn rfl hl
        show evalArgs _ _ = _
        simp only [evalArgs, e1, e2, Option.bind_eq_bind, Option.bind_some]
        rfl
      · show callWith gcmProg (n + 4) _ _ _ = _
        rw [callWith_succ]
        exact hinvB
    let LBh := GoValue.hslice L [] 0 16 16
    let hdrs := GoValue.arr [N, LBh]
    let S2 := mkSt E1 s F (H ++ [LBc]) g
    let S3 := mkSt E1 s F (H ++ [LBc] ++ [hdrs]) g
    have hrhs : evalRhsArgs S2 [.var "counter", .var "H",
        .sliceLit (.slice .byte) [.var "nonce", .var "lenBlock"]]
        = some ([.hptr cc [], .hptr ch [], .hslice (L + 1) [] 0 2 2], S3) := by
      have hsl := evalRhs_sliceLit_slices S2 .byte [.var "nonce", .var "lenBlock"] N [LBh] rfl
        (evalElems_two S2 _ _ cn L qn [] on ln capn 0 16 16 rfl rfl) rfl
      have e1 : evalExpr S2 (.var "counter") = some (.hptr cc []) := rfl
      have e2 : evalExpr S2 (.var "H") = some (.hptr ch []) := rfl
      simp only [evalRhsArgs, evalRhs_of_evalExpr e1, evalRhs_of_evalExpr e2, hsl,
        Option.bind_eq_bind, Option.bind_some]
      simp [S2, S3, mkSt, L]
      rfl
    have hG3 : GcmOK (H ++ [LBc] ++ [hdrs]) g := (hG.append [LBc]).append [hdrs]
    have hcnl : cn < H.length := readRange_cell_lt st cn qn on ln _ hiv
    obtain ⟨hp0, hp', hm0, hgr, hG', hinv⟩ := ghash_call n S3 hG3 cc ch (L + 1) [] [] hb Z
      [N, LBh] [iv, LB]
      (by
        show readPath (.arr (H ++ [LBc] ++ [hdrs])) [.idx (L + 1)] = some hdrs
        rw [readPath_idx1]
        have := nth_last (H ++ [LBc]) hdrs
        rw [List.length_append, List.length_singleton] at this
        exact this)
      rfl
      (by
        intro j hj
        match j, hj with
        | 0, _ =>
          exact ⟨cn, qn, on, ln, capn, rfl, hcap, hl,
            rr_app st S3 [LBc, hdrs] (by simp [S3, mkSt, H]) cn qn on ln _ hiv⟩
        | 1, _ =>
          refine ⟨L, [], 0, 16, 16, rfl, Nat.le_refl _, by omega, ?_⟩
          rw [readRange_of_path S3 L [] (LB.map .u8) 0 16 (by
              show readPath (.arr (H ++ [LBc] ++ [hdrs])) [.idx L] = _
              exact rd_app2 _ _ _ _ _ (by rw [readPath_idx1, nth_last]))
            (by simp [hLB])]
          simp [List.take_of_length_le, hLB])
      (by simp)
      (by
        rw [readRange_of_path S3 ch [] (hb.map .u8) 0 16 (by
            show readPath (.arr (H ++ [LBc] ++ [hdrs])) [.idx ch] = _
            rw [List.append_assoc]
            exact rd_app2 _ _ _ _ _ hh)
          (by simp [hb16])]
        simp [List.take_of_length_le, hb16])
      (by
        show readPath (.arr (H ++ [LBc] ++ [hdrs])) [.idx cc] = _
        rw [List.append_assoc]
        exact rd_app2 _ _ _ _ _ hc)
      hZ hcc
    have hJ := j0_other (toBlock hb) iv (by omega)
    rw [hivl] at hJ
    rw [hJ] at hm0
    obtain ⟨hpA, hA⟩ := Go.Gate.Sha512Put.modP_heap_of_read H cc [] _
      (.arr ((ofBlock (Spec.GCM.j0 (toBlock hb) iv)).map .u8)) hc
    have hA3 := modP_cells_append H hpA [LBc, hdrs] cc [] _ hA
    have hH3 : H ++ [LBc] ++ [hdrs] = H ++ [LBc, hdrs] := by simp
    have hm0' : modP (.arr (H ++ [LBc, hdrs])) [.idx cc]
        (fun _ => some (.arr ((ofBlock (Spec.GCM.j0 (toBlock hb) iv)).map .u8))) = some (.arr hp0) := by
      rw [← hH3]
      exact hm0
    rw [hm0'] at hA3
    cases hA3
    have d3 : evalStmt S2 (.callTo none "ghash" [.var "counter", .var "H",
        .sliceLit (.slice .byte) [.var "nonce", .var "lenBlock"]]) calls defaultLoopFuel
        = .ok (mkSt E1 s F hp' g, .fallthrough) :=
      callTo_none_eq S2 S3 _ "ghash" _ _ none calls defaultLoopFuel hrhs
        (by show callWith gcmProg (n + 4) _ _ _ = _; rw [callWith_succ]; exact hinv)
    have hbody : evalStmts (mkSt E0 s F H g) deriveCounterBody calls
        = .ok (mkSt E0 s F hp' g, none) := by
      refine evalStmts_of_fallthrough _ _ _ _ _ ?_
      have he : evalStmtList (mkSt E0 s F H g) deriveFalse calls defaultLoopFuel
          = .ok (mkSt E1 s F hp' g, .fallthrough) := by
        rw [deriveFalse, evalStmtList_cons _ _ _ _ _ _ d1, evalStmtList_cons _ _ _ _ _ _ d2,
          evalStmtList_cons _ _ _ _ _ _ d3]
        exact evalStmtList_nil _ _ _
      have := ifElse_false_S _ deriveTrue deriveFalse E1 hp' .fallthrough calls defaultLoopFuel
        (by rw [hcond]; simp [h12]) he
      rw [scopeOut_cons E0.length _ E0 rfl] at this
      rw [deriveCounterBody_eq, evalStmtList_cons _ _ _ _ _ _ this]
      exact evalStmtList_nil _ _ _
    exact ⟨hpA, hp', hA, (Grows.append hpA _).trans hgr, hG',
      invoke_S gcmProg calls "deriveCounterGeneric" _ _ st none E0 E0 hp'
        lookup_deriveCounterGeneric deriveCounterGeneric_distinct rfl hbody⟩

/-! ## The tag -/

/-- The empty `gcmCheckGenericIsExpected()`. -/
theorem checkGeneric_S (n : Nat) (E : List (String × GoValue)) (s : Store)
    (F : List (List (String × GoValue))) (hp : List GoValue) (g : List (String × Nat)) :
    evalStmt (mkSt E s F hp g) (.call "gcmCheckGenericIsExpected" []) (callWith gcmProg (n + 1))
        defaultLoopFuel = .ok (mkSt E s F hp g, .fallthrough) := by
  refine call_S "gcmCheckGenericIsExpected" [] [] none hp _ defaultLoopFuel rfl ?_
  rw [callWith_succ]
  exact invoke_S gcmProg _ "gcmCheckGenericIsExpected" _ [] (mkSt E s F hp g) none [] [] hp
    lookup_gcmCheckGenericIsExpected gcmCheckGenericIsExpected_distinct rfl
    (evalStmts_of_fallthrough _ _ _ _ _ (evalStmtList_nil _ _ _))

/-- `&*x` for a local `x` holding a pointer to a heap cell. -/
theorem ev_addr_deref (st : State) (x : String) (c : Nat) (v : GoValue)
    (hx : st.env.lookup x = some (.hptr c [])) (hc : nth? st.heap c = some v) :
    evalExpr st (.addr (.deref (.var x))) = some (.hptr c []) := by
  simp [evalExpr, resolvePlace, hx, readLoc, hc]
  rfl

theorem lenBlock_auth (la lc : Nat) (ha : la < 2 ^ 36) (hc : lc < 2 ^ 36) :
    ((List.replicate 16 (0 : UInt8)).take 0 ++ Go.Gate.Sha512Deps.beBytes (UInt64.ofNat (8 * la)) ++
        (List.replicate 16 (0 : UInt8)).drop (0 + 8)).take 8 ++
      Go.Gate.Sha512Deps.beBytes (UInt64.ofNat (8 * lc)) ++
      ((List.replicate 16 (0 : UInt8)).take 0 ++ Go.Gate.Sha512Deps.beBytes (UInt64.ofNat (8 * la)) ++
        (List.replicate 16 (0 : UInt8)).drop (0 + 8)).drop (8 + 8)
      = be64 (8 * la) ++ be64 (8 * lc) := by
  rw [beBytes_be64, beBytes_be64, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (show 8 * lc < 2 ^ 64 by omega)]
  have h8 : (be64 (8 * la)).length = 8 := be64_len _
  simp [h8, List.drop_append]

/-- `GHASH_H(A ‖ 0^v ‖ C ‖ 0^u ‖ [len(A)]_64 ‖ [len(C)]_64)` as `ghash` hashes
    its three inputs. -/
theorem auth_flatten (aad ct : List UInt8) (la lc : Nat) :
    ([aad, ct, be64 (8 * la) ++ be64 (8 * lc)].map zpad).flatten
      = zpad aad ++ zpad ct ++ be64 (8 * la) ++ be64 (8 * lc) := by
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [zpad16 (be64 (8 * la) ++ be64 (8 * lc)) (by simp [be64_len])]
  simp only [List.append_assoc]

theorem nth_mid (A : List GoValue) (x : GoValue) (B : List GoValue) :
    nth? (A ++ x :: B) A.length = some x := by
  have := nth?_append_right A (x :: B) 0
  rw [Nat.add_zero] at this
  rw [this]
  rfl

/-- **Theorem 4, the tag.** `gcmAuthGeneric(out, &H, &tagMask, ciphertext,
    additionalData)` writes SP 800-38D's `S = GHASH_H(A ‖ 0^v ‖ C ‖ 0^u ‖
    [len(A)]_64 ‖ [len(C)]_64)` XORed with the mask over the first sixteen
    bytes of `out`, `|A| ≠ |C|` allowed. -/
theorem gcmAuth_call (hX : XorBytesSpec gcmProg) (n : Nat) (st : State)
    (hG : GcmOK st.heap st.globals)
    (co : Nat) (qo : List Step) (oo lo capo : Nat) (os : List UInt8)
    (ch cm : Nat) (hb mask : List UInt8)
    (cct : Nat) (qct : List Step) (oct lct capct : Nat) (ct : List UInt8)
    (ca : Nat) (qa : List Step) (oa la capa : Nat) (aad : List UInt8)
    (hout : readPath (.arr st.heap) (.idx co :: qo) = some (.arr (os.map .u8)))
    (hlo : 16 ≤ lo ∧ oo + lo ≤ os.length ∧ lo < 2 ^ 63)
    (hh : readPath (.arr st.heap) [.idx ch] = some (.arr (hb.map .u8))) (hb16 : hb.length = 16)
    (hm : readPath (.arr st.heap) [.idx cm] = some (.arr (mask.map .u8))) (hm16 : mask.length = 16)
    (hct : readRange st cct qct oct lct = some (ct.map .u8)) (hcct : lct ≤ capct)
    (haad : readRange st ca qa oa la = some (aad.map .u8)) (hca : la ≤ capa)
    (hlen : lct < 2 ^ 36 ∧ la < 2 ^ 36)
    (hov : XorOk (.hslice co qo oo lo capo) (.hslice cm [] 0 16 16) 16) (hco : 13 ≤ co) :
    ∃ hp0 hp', modP (.arr st.heap) (.idx co :: qo) (fun _ => some (.arr ((os.take oo ++
          ofBlock (Spec.GCM.ghash (toBlock hb)
            (zpad aad ++ zpad ct ++ be64 (8 * la) ++ be64 (8 * lct)) ^^^ toBlock mask) ++
          os.drop (oo + 16)).map .u8))) = some (.arr hp0) ∧
      Grows hp0 hp' ∧ GcmOK hp' st.globals ∧
      invoke gcmProg (callWith gcmProg (n + 4)) "gcmAuthGeneric"
          [.hslice co qo oo lo capo, .hptr ch [], .hptr cm [], .hslice cct qct oct lct capct,
           .hslice ca qa oa la capa] st
        = .ok (none, { st with heap := hp' }) := by
  obtain ⟨hlo1, hlo2, hlo3⟩ := hlo
  obtain ⟨hlc, hla⟩ := hlen
  let H := st.heap
  let s := st.store
  let F := st.frames ++ [st.env]
  let g := st.globals
  let L := H.length
  have hL : 13 ≤ L := nth?_lt _ _ _ hG.2.2.2.2
  have hcoL : co < L := cell_lt hout
  let O := GoValue.hslice co qo oo lo capo
  let C := GoValue.hslice cct qct oct lct capct
  let A := GoValue.hslice ca qa oa la capa
  let E0 : List (String × GoValue) :=
    [("out", O), ("H", .hptr ch []), ("tagMask", .hptr cm []), ("ciphertext", C),
     ("additionalData", A)]
  let calls := callWith gcmProg (n + 4)
  let Z : List UInt8 := List.replicate 16 0
  have hZ : Z.length = 16 := by simp [Z]
  let Zc := GoValue.arr (Z.map .u8)
  let E1 : List (String × GoValue) := ("lenBlock", .hslice L [] 0 16 16) :: E0
  have a0 := checkGeneric_S (n + 3) E0 s F H g
  have a1 : evalStmt (mkSt E0 s F H g) (.define "lenBlock" (.makeSlice .byte 16)) calls
      defaultLoopFuel = .ok (mkSt E1 s F (H ++ [Zc]) g, .fallthrough) := by
    have := define_makeSlice_S E0 s F H g "lenBlock" .byte 16 (.u8 0) calls defaultLoopFuel rfl
    rw [this, show List.replicate 16 (GoValue.u8 0) = Z.map GoValue.u8 by simp [Z]]
  -- the two halves of the length block
  let WA := UInt64.ofNat (8 * la)
  let WC := UInt64.ofNat (8 * lct)
  let B1 : List UInt8 := Z.take 0 ++ Go.Gate.Sha512Deps.beBytes WA ++ Z.drop (0 + 8)
  have hB1 : B1.length = 16 := by simp [B1, Z, Go.Gate.Sha512Deps.beBytes]
  let B1c := GoValue.arr (B1.map .u8)
  have hZc : readPath (.arr (H ++ [Zc])) [.idx L] = some (.arr (Z.map .u8)) := by
    rw [readPath_idx1, nth_last]
  obtain ⟨hpB, hmB, -, hinvB⟩ := bePutUint64_call (n + 3) (mkSt E1 s F (H ++ [Zc]) g) L [] 0 8 16
    Z WA hZc (by omega) (by simp [hZ])
  have hlast := modP_last H Zc B1c
  simp only [mkSt] at hmB
  rw [hlast] at hmB
  cases hmB
  have a2 : evalStmt (mkSt E1 s F (H ++ [Zc]) g) (.call "byteorder.BEPutUint64"
      [.slice (.var "lenBlock") (.lit 0) (.lit 8),
       .bin .mul (.conv .uint64 (.len (.var "additionalData"))) (.lit 8)]) calls defaultLoopFuel
      = .ok (mkSt E1 s F (H ++ [B1c]) g, .fallthrough) := by
    refine call_S "byteorder.BEPutUint64" _ [.hslice L [] 0 8 16, .u64 WA] none _ calls
      defaultLoopFuel ?_ ?_
    · have e1 : evalExpr (mkSt E1 s F (H ++ [Zc]) g) (.slice (.var "lenBlock") (.lit 0) (.lit 8))
          = some (.hslice L [] 0 8 16) := by
        rw [evalExpr_slice_hslice _ "lenBlock" L [] 0 16 16 _ _ 0 8 rfl
          (natOperand_lit _ 0 (by omega)) (natOperand_lit _ 8 (by omega)) (by omega) (by omega)]
      have e2 := ev_bits (mkSt E1 s F (H ++ [Zc]) g) "additionalData" ca qa oa la capa rfl hla
      show evalArgs _ _ = _
      simp only [evalArgs, e1, e2, Option.bind_eq_bind, Option.bind_some]
      rfl
    · show callWith gcmProg (n + 4) _ _ _ = _
      rw [callWith_succ]
      exact hinvB
  let LB : List UInt8 := be64 (8 * la) ++ be64 (8 * lct)
  have hLB : LB.length = 16 := by simp [LB, be64_len]
  let LBc := GoValue.arr (LB.map .u8)
  have hB1r : readPath (.arr (H ++ [B1c])) [.idx L] = some (.arr (B1.map .u8)) := by
    rw [readPath_idx1, nth_last]
  obtain ⟨hpC, hmC, -, hinvC⟩ := bePutUint64_call (n + 3) (mkSt E1 s F (H ++ [B1c]) g) L [] 8 8 8
    B1 WC hB1r (by omega) (by simp [hB1])
  rw [show B1.take 8 ++ Go.Gate.Sha512Deps.beBytes WC ++ B1.drop (8 + 8) = LB from
    lenBlock_auth la lct hla hlc] at hmC
  have hlast2 := modP_last H B1c LBc
  simp only [mkSt] at hmC
  rw [hlast2] at hmC
  cases hmC
  have a3 : evalStmt (mkSt E1 s F (H ++ [B1c]) g) (.call "byteorder.BEPutUint64"
      [.slice (.var "lenBlock") (.lit 8) (.len (.var "lenBlock")),
       .bin .mul (.conv .uint64 (.len (.var "ciphertext"))) (.lit 8)]) calls defaultLoopFuel
      = .ok (mkSt E1 s F (H ++ [LBc]) g, .fallthrough) := by
    refine call_S "byteorder.BEPutUint64" _ [.hslice L [] 8 8 8, .u64 WC] none _ calls
      defaultLoopFuel ?_ ?_
    · have e1 : evalExpr (mkSt E1 s F (H ++ [B1c]) g)
          (.slice (.var "lenBlock") (.lit 8) (.len (.var "lenBlock"))) = some (.hslice L [] 8 8 8) := by
        rw [evalExpr_slice_hslice _ "lenBlock" L [] 0 16 16 _ _ 8 16 rfl
          (natOperand_lit _ 8 (by omega))
          (natOperand_i64 _ _ 16 (evalExpr_len_hslice _ "lenBlock" L [] 0 16 16 rfl (by omega))
            (by omega)) (by omega) (by omega)]
      have e2 := ev_bits (mkSt E1 s F (H ++ [B1c]) g) "ciphertext" cct qct oct lct capct rfl hlc
      show evalArgs _ _ = _
      simp only [evalArgs, e1, e2, Option.bind_eq_bind, Option.bind_some]
      rfl
    · show callWith gcmProg (n + 4) _ _ _ = _
      rw [callWith_succ]
      exact hinvC
  -- `var S [16]byte`
  let E2 : List (String × GoValue) := ("S", .hptr (L + 1) []) :: E1
  have a4 : evalStmt (mkSt E1 s F (H ++ [LBc]) g) (.varDeclHeap "S" (.array 16 .byte)) calls
      defaultLoopFuel = .ok (mkSt E2 s F (H ++ [LBc] ++ [Zc]) g, .fallthrough) := by
    rw [varDeclHeap_eq _ _ _ (.arr ((List.replicate 16 (0 : UInt8)).map .u8)) _ _ rfl]
    simp [mkSt, E2, L]
    rfl
  -- `ghash(&S, H, additionalData, ciphertext, lenBlock)`
  let LBh := GoValue.hslice L [] 0 16 16
  let hdrs := GoValue.arr [A, C, LBh]
  let S3 := mkSt E2 s F (H ++ [LBc] ++ [Zc]) g
  let S4 := mkSt E2 s F (H ++ [LBc] ++ [Zc] ++ [hdrs]) g
  have hrhs : evalRhsArgs S3 [.addr (.deref (.var "S")), .var "H",
      .sliceLit (.slice .byte) [.var "additionalData", .var "ciphertext", .var "lenBlock"]]
      = some ([.hptr (L + 1) [], .hptr ch [], .hslice (L + 2) [] 0 3 3], S4) := by
    have hsl := evalRhs_sliceLit_slices S3 .byte
      [.var "additionalData", .var "ciphertext", .var "lenBlock"] A [C, LBh] rfl
      (evalElems_three S3 _ _ _ ca cct L qa qct [] oa la capa oct lct capct 0 16 16 rfl rfl rfl) rfl
    have e1 : evalExpr S3 (.addr (.deref (.var "S"))) = some (.hptr (L + 1) []) := by
      refine ev_addr_deref S3 "S" (L + 1) Zc rfl ?_
      show nth? (H ++ [LBc] ++ [Zc]) (L + 1) = some Zc
      have := nth_last (H ++ [LBc]) Zc
      rw [List.length_append, List.length_singleton] at this
      exact this
    have e2 : evalExpr S3 (.var "H") = some (.hptr ch []) := rfl
    simp only [evalRhsArgs, evalRhs_of_evalExpr e1, evalRhs_of_evalExpr e2, hsl,
      Option.bind_eq_bind, Option.bind_some]
    simp [S3, S4, mkSt, L]
    rfl
  have hG4 : GcmOK (H ++ [LBc] ++ [Zc] ++ [hdrs]) g := ((hG.append [LBc]).append [Zc]).append [hdrs]
  have hH4 : H ++ [LBc] ++ [Zc] ++ [hdrs] = H ++ [LBc, Zc, hdrs] := by simp
  obtain ⟨hp0, hp', hm0, hgr, hG', hinv⟩ := ghash_call n S4 hG4 (L + 1) ch (L + 2) [] [] hb Z
    [A, C, LBh] [aad, ct, LB]
    (by
      show readPath (.arr (H ++ [LBc] ++ [Zc] ++ [hdrs])) [.idx (L + 2)] = some hdrs
      rw [readPath_idx1]
      have := nth_last (H ++ [LBc] ++ [Zc]) hdrs
      simp only [List.length_append, List.length_singleton] at this
      exact this)
    rfl
    (by
      intro j hj
      match j, hj with
      | 0, _ =>
        exact ⟨ca, qa, oa, la, capa, rfl, hca, hla,
          rr_app st S4 [LBc, Zc, hdrs] (by simp [S4, mkSt, H]) ca qa oa la _ haad⟩
      | 1, _ =>
        exact ⟨cct, qct, oct, lct, capct, rfl, hcct, hlc,
          rr_app st S4 [LBc, Zc, hdrs] (by simp [S4, mkSt, H]) cct qct oct lct _ hct⟩
      | 2, _ =>
        refine ⟨L, [], 0, 16, 16, rfl, Nat.le_refl _, by omega, ?_⟩
        rw [readRange_of_path S4 L [] (LB.map .u8) 0 16 (by
            show readPath (.arr (H ++ [LBc] ++ [Zc] ++ [hdrs])) [.idx L] = _
            rw [hH4]
            rw [readPath_idx1, nth_mid])
          (by simp [hLB])]
        simp [List.take_of_length_le, hLB])
    (by simp)
    (by
      rw [readRange_of_path S4 ch [] (hb.map .u8) 0 16 (by
          show readPath (.arr (H ++ [LBc] ++ [Zc] ++ [hdrs])) [.idx ch] = _
          rw [hH4]
          exact rd_app2 _ _ _ _ _ hh)
        (by simp [hb16])]
      simp [List.take_of_length_le, hb16])
    (by
      show readPath (.arr (H ++ [LBc] ++ [Zc] ++ [hdrs])) [.idx (L + 1)] = _
      rw [hH4, show H ++ [LBc, Zc, hdrs] = (H ++ [LBc]) ++ Zc :: [hdrs] by simp, readPath_idx1]
      have := nth_mid (H ++ [LBc]) Zc [hdrs]
      simp only [List.length_append, List.length_singleton] at this
      exact this)
    hZ (by omega)
  -- the heap after `ghash`: `S` written, cells after the header cell
  let Sblk := Spec.GCM.ghash (toBlock hb) (zpad aad ++ zpad ct ++ be64 (8 * la) ++ be64 (8 * lct))
  let Sc := GoValue.arr ((ofBlock Sblk).map .u8)
  rw [show ([aad, ct, LB].map zpad).flatten = zpad aad ++ zpad ct ++ be64 (8 * la) ++ be64 (8 * lct)
    from auth_flatten aad ct la lct] at hm0
  have hS := modP_cells_append _ _ [hdrs] _ [] _ (modP_last (H ++ [LBc]) Zc Sc)
  simp only [List.length_append, List.length_singleton] at hS
  have hm0' : modP (.arr (H ++ [LBc] ++ [Zc] ++ [hdrs])) [.idx (L + 1)] (fun _ => some Sc)
      = some (.arr hp0) := hm0
  rw [hS] at hm0'
  cases hm0'
  obtain ⟨R, rfl⟩ : ∃ R, hp' = H ++ [LBc] ++ [Sc] ++ [hdrs] ++ R := ⟨_, grows_split _ _ hgr⟩
  let T : List GoValue := [LBc, Sc, hdrs] ++ R
  have hT : H ++ [LBc] ++ [Sc] ++ [hdrs] ++ R = H ++ T := by simp [T]
  rw [hT] at hinv hG'
  let S5 := mkSt E2 s F (H ++ T) g
  have a5 : evalStmt S3 (.callTo none "ghash" [.addr (.deref (.var "S")), .var "H",
      .sliceLit (.slice .byte) [.var "additionalData", .var "ciphertext", .var "lenBlock"]]) calls
      defaultLoopFuel = .ok (S5, .fallthrough) :=
    callTo_none_eq S3 S4 _ "ghash" _ _ none calls defaultLoopFuel hrhs
      (by show callWith gcmProg (n + 4) _ _ _ = _; rw [callWith_succ]; exact hinv)
  -- `XORBytes(out, S[:], tagMask[:])`
  have hout5 : readPath (.arr (H ++ T)) (.idx co :: qo) = some (.arr (os.map .u8)) :=
    rd_app2 _ _ _ _ _ hout
  have hm5 : readPath (.arr (H ++ T)) [.idx cm] = some (.arr (mask.map .u8)) := rd_app2 _ _ _ _ _ hm
  have hS5 : nth? (H ++ T) (L + 1) = some Sc := by
    have := nth?_append_right H T 1
    rw [this]
    rfl
  have hd : readRange S5 co qo oo lo = some (((os.drop oo).take lo).map .u8) := by
    rw [readRange_of_path S5 co qo _ oo lo hout5 (by simp; omega), List.map_take, List.map_drop]
  have hx : readRange S5 (L + 1) [] 0 16 = some ((ofBlock Sblk).map .u8) := by
    rw [readRange_eq S5 (L + 1) [] 0 16 Sc ((ofBlock Sblk).map .u8) hS5 rfl
      (by simp [ofBlock_length])]
    simp [List.take_of_length_le, ofBlock_length]
  have hy : readRange S5 cm [] 0 16 = some (mask.map .u8) := by
    rw [readRange_of_path S5 cm [] _ 0 16 hm5 (by simp [hm16])]
    simp [List.take_of_length_le, hm16]
  have hokx : XorOk (.hslice co qo oo lo capo) (.hslice (L + 1) [] 0 16 16) 16 :=
    (xorOk_iff _ _ _ _ _ _ _ _ _ _ _).mpr (Or.inl (disj_cells (L + 1) co [] qo (by omega)))
  obtain ⟨hpX, hwr, hcall⟩ := hX (n + 3) S5 co (L + 1) cm qo [] [] oo lo capo 0 16 16 0 16 16
    ((os.drop oo).take lo) (ofBlock Sblk) mask hd hx hy hlo3 (by omega) (by omega) (by omega)
    hokx hov
  let Zx := List.zipWith (· ^^^ ·) (ofBlock Sblk) mask
  have hZx : Zx = ofBlock (Sblk ^^^ toBlock mask) := zip_ofBlock_toBlock Sblk mask hm16
  have hZxl : Zx.length = 16 := by rw [hZx, ofBlock_length]
  obtain ⟨hp2, hm2, hw2⟩ := wr_prefix S5 co qo oo (os.map .u8) Zx ((os.drop oo).take 16) hout5
    (by simp [hZxl]; omega) (by rw [hZxl, List.map_take, List.map_drop]) (by simp [hZxl]; omega)
  rw [hw2] at hwr
  have hh2 : hp2 = hpX := congrArg State.heap (Option.some.inj hwr)
  subst hh2
  have hV : (os.map GoValue.u8).take oo ++ Zx.map .u8 ++ (os.map GoValue.u8).drop (oo + Zx.length)
      = (os.take oo ++ ofBlock (Sblk ^^^ toBlock mask) ++ os.drop (oo + 16)).map .u8 := by
    rw [hZxl, hZx]
    simp [List.map_take, List.map_drop]
  rw [hV] at hm2
  have a6 : evalStmt S5 (.call "subtle.XORBytes" [.var "out",
      .slice (.addr (.deref (.var "S"))) (.lit 0) (.lit 16),
      .slice (.var "tagMask") (.lit 0) (.lit 16)]) calls defaultLoopFuel
      = .ok (mkSt E2 s F hp2 g, .fallthrough) := by
    refine call_S "subtle.XORBytes" _ [O, .hslice (L + 1) [] 0 16 16, .hslice cm [] 0 16 16] _ hp2
      calls defaultLoopFuel ?_ hcall
    have e1 : evalExpr S5 (.var "out") = some O := rfl
    have e2 : evalExpr S5 (.slice (.addr (.deref (.var "S"))) (.lit 0) (.lit 16))
        = some (.hslice (L + 1) [] 0 16 16) := by
      rw [evalExpr_slice_deref S5 "S" (L + 1) ((ofBlock Sblk).map .u8) _ _ 0 16 rfl hS5
        (natOperand_lit _ 0 (by omega)) (natOperand_lit _ 16 (by omega)) (by omega)
        (by simp [ofBlock_length])]
      simp [ofBlock_length]
    have e3 : evalExpr S5 (.slice (.var "tagMask") (.lit 0) (.lit 16))
        = some (.hslice cm [] 0 16 16) := by
      rw [evalExpr_slice_ptr S5 "tagMask" cm [] (mask.map .u8) _ _ 0 16 rfl hm5
        (natOperand_lit _ 0 (by omega)) (natOperand_lit _ 16 (by omega)) (by omega)
        (by simp [hm16])]
      simp [hm16]
    show evalArgs S5 _ = _
    simp only [evalArgs, e1, e2, e3, Option.bind_eq_bind, Option.bind_some]
  -- the heap: `out`'s cell changed in the caller's heap, the call's cells after it
  obtain ⟨hpA, hA⟩ := Go.Gate.Sha512Put.modP_heap_of_read H co qo _
    (.arr ((os.take oo ++ ofBlock (Sblk ^^^ toBlock mask) ++ os.drop (oo + 16)).map .u8)) hout
  have hAT := modP_cells_append H hpA T co qo _ hA
  have hm2' : modP (.arr (H ++ T)) (.idx co :: qo) (fun _ => some (.arr ((os.take oo ++
      ofBlock (Sblk ^^^ toBlock mask) ++ os.drop (oo + 16)).map .u8))) = some (.arr hp2) := hm2
  rw [hAT] at hm2'
  cases hm2'
  have hbody : evalStmts (mkSt E0 s F H g) authBody calls = .ok (mkSt E2 s F (hpA ++ T) g, none) := by
    refine evalStmts_of_fallthrough _ _ _ _ _ ?_
    rw [authBody, evalStmtList_cons _ _ _ _ _ _ a0, evalStmtList_cons _ _ _ _ _ _ a1,
      evalStmtList_cons _ _ _ _ _ _ a2, evalStmtList_cons _ _ _ _ _ _ a3,
      evalStmtList_cons _ _ _ _ _ _ a4, evalStmtList_cons _ _ _ _ _ _ a5,
      evalStmtList_cons _ _ _ _ _ _ a6]
    exact evalStmtList_nil _ _ _
  exact ⟨hpA, hpA ++ T, hA, Grows.append _ _, hG'.write co qo _ hco hAT,
    invoke_S gcmProg calls "gcmAuthGeneric" _ _ st none E0 E2 _ lookup_gcmAuthGeneric
      gcmAuthGeneric_distinct rfl hbody⟩

/-! ## Checks -/

open Go.Phase2.AES (byteCell unhex)

/-- The claim of `deriveCounter_call` on a concrete call. -/
def deriveClaim (h iv : List UInt8) : Bool :=
  match Go.Phase2.GCM.startState with
  | none => false
  | some st0 =>
    let c := st0.heap.length
    let st := { st0 with heap := st0.heap ++ [byteCell h, byteCell (List.replicate 16 0), byteCell iv] }
    let J := ofBlock (Spec.GCM.j0 (toBlock h) iv)
    match invoke gcmProg (callWith gcmProg 4) "deriveCounterGeneric"
        [.hptr c [], .hptr (c + 1) [], .hslice (c + 2) [] 0 iv.length iv.length] st with
    | .ok (none, st') =>
        st'.heap.take st.heap.length == st.heap.set (c + 1) (byteCell J) &&
          st'.env == st.env && st'.frames == st.frames && st'.globals == st.globals
    | _ => false

def hcase4 : List UInt8 := unhex "b83b533708bf535d0aa6e52980d53b78"

#guard deriveClaim hcase4 (unhex "cafebabefacedbaddecaf888")
#guard ofBlock (Spec.GCM.j0 (toBlock hcase4) (unhex "cafebabefacedbaddecaf888")) ==
  unhex "cafebabefacedbaddecaf88800000001"
#guard deriveClaim hcase4 (unhex "cafebabefacedbad")
#guard ofBlock (Spec.GCM.j0 (toBlock hcase4) (unhex "cafebabefacedbad")) ==
  unhex "c43a83c4c4badec4354ca984db252f7d"
#guard deriveClaim hcase4 Go.Phase2.GCM.iv60
#guard ofBlock (Spec.GCM.j0 (toBlock hcase4) Go.Phase2.GCM.iv60) ==
  unhex "3bab75780a31c059f83d2a44752f9864"
#guard [0, 1, 11, 13, 15, 16, 17, 32, 33].all fun l =>
  deriveClaim hcase4 ((List.range l).map fun i => UInt8.ofNat (7 * i + 3))
-- the one-byte nonce of the CAVP row: J0 = GHASH(H, cf ‖ 0^120 ‖ 0^64 ‖ [8]_64)
#guard deriveClaim (ofBlock (toBlock (Spec.GCM.ciphOf (unhex "83f9d97d4ab759fddcc3ef54a0e2a8ec")
  (List.replicate 16 0)))) (unhex "cf")

/-- The claim of `gcmAuth_call` on a concrete call: `out` at byte `oo` of a
    cell of `oo + 16 + 3` bytes 0xa5. -/
def authClaim (h mask ct aad : List UInt8) (oo : Nat) : Bool :=
  match Go.Phase2.GCM.startState with
  | none => false
  | some st0 =>
    let c := st0.heap.length
    let os := List.replicate (oo + 19) (0xa5 : UInt8)
    let st := { st0 with heap := st0.heap ++
      [byteCell os, byteCell h, byteCell mask, byteCell ct, byteCell aad] }
    let T := ofBlock (Spec.GCM.ghash (toBlock h)
      (zpad aad ++ zpad ct ++ be64 (8 * aad.length) ++ be64 (8 * ct.length)) ^^^ toBlock mask)
    match invoke gcmProg (callWith gcmProg 4) "gcmAuthGeneric"
        [.hslice c [] oo 16 19, .hptr (c + 1) [], .hptr (c + 2) [],
         .hslice (c + 3) [] 0 ct.length ct.length, .hslice (c + 4) [] 0 aad.length aad.length] st with
    | .ok (none, st') =>
        st'.heap.take st.heap.length == st.heap.set c (byteCell (os.take oo ++ T ++ os.drop (oo + 16))) &&
          st'.env == st.env && st'.frames == st.frames && st'.globals == st.globals
    | _ => false

def sc4 : Spec.GCM.SpecCase :=
  match Spec.GCM.specCases.find? (·.id == 4) with
  | some c => c
  | none => ⟨0, "", "", "", "", "", "", "", "", ""⟩
def key4 : List UInt8 := Spec.GCM.hexBytes sc4.key
def mask4 : List UInt8 :=
  Spec.GCM.ciphOf key4 (ofBlock (Spec.GCM.j0 (toBlock hcase4) (Spec.GCM.hexBytes sc4.iv)))

-- test case 4: |A| = 20 ≠ |C| = 60, and the tag is the GCM specification's.
#guard (Spec.GCM.hexBytes sc4.aad).length == 20 && (Spec.GCM.hexBytes sc4.ct).length == 60
#guard ofBlock (Spec.GCM.ghash (toBlock hcase4)
    (zpad (Spec.GCM.hexBytes sc4.aad) ++ zpad (Spec.GCM.hexBytes sc4.ct) ++ be64 (8 * 20) ++ be64 (8 * 60))
    ^^^ toBlock mask4) == Spec.GCM.hexBytes sc4.tag
#guard [0, 5].all (authClaim hcase4 mask4 (Spec.GCM.hexBytes sc4.ct) (Spec.GCM.hexBytes sc4.aad))
#guard sc4.id == 4 && sc4.tag == "5bc94fbc3221a5db94fae95ae7121a47"
#guard authClaim hcase4 mask4 [] [] 0
#guard authClaim hcase4 mask4 (unhex "0102") (List.replicate 33 7) 2

/-- `ConstantTimeCompare` on two fresh cells: `1` for equal bytes, `0`
    otherwise, the state unchanged. -/
def cmpClaim (xs ys : List UInt8) : Bool :=
  match Go.Phase2.GCM.startState with
  | none => false
  | some st0 =>
    let c := st0.heap.length
    let st := { st0 with heap := st0.heap ++ [byteCell (9 :: xs), byteCell ys] }
    match invoke gcmProg (callWith gcmProg 1) "subtle.ConstantTimeCompare"
        [.hslice c [] 1 xs.length (xs.length + 1), .hslice (c + 1) [] 0 ys.length ys.length] st with
    | .ok (some (.i64 r), st') =>
        r == (if xs = ys then 1 else 0) && st'.heap == st.heap && st'.env == st.env &&
          st'.frames == st.frames && st'.globals == st.globals
    | _ => false

#guard cmpClaim [] []
#guard cmpClaim [1, 2, 3] [1, 2, 3]
#guard cmpClaim [1, 2, 3] [1, 2, 4]
#guard cmpClaim [0x80, 2, 3] [0, 2, 3]
#guard cmpClaim [1, 2, 3] [1, 2]
#guard cmpClaim [] [0]
#guard cmpClaim (Spec.GCM.hexBytes sc4.tag) (Spec.GCM.hexBytes sc4.tag)
#guard cmpClaim (Spec.GCM.hexBytes sc4.tag) ((Spec.GCM.hexBytes sc4.tag).set 15 0x46)

def byteEqClaim (x y : UInt8) : Bool :=
  match invoke gcmProg (callWith gcmProg 0) "subtle.ConstantTimeByteEq" [.u8 x, .u8 y]
      { env := [], store := ⟨fun _ => #[]⟩, frames := [], heap := [], globals := [] } with
  | .ok (some (.i64 r), _) => r == (if x = y then 1 else 0)
  | _ => false

#guard (List.range 256).all fun x => [0, 1, 0x7f, 0x80, 0xff, x].all fun y =>
  byteEqClaim (UInt8.ofNat x) (UInt8.ofNat y)

end Go.Gate.GcmAuth
