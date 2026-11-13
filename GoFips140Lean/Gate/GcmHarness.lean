/-
  Gate/GcmHarness.lean — AES-GCM as the harness of GoFips140Lean/Phase2/GCMProg.lean
  runs it, from the start state, against SP 800-38D.

  `gcmKeyedSt key ns ts` is the state the harness's constructor leaves: the
  thirteen cells of the start state, the key (cell 13), the block aes's `New`
  builds (cell 14, its schedules FIPS 197's, `encWords`/`decWords`) and the
  `GCM` (cell 15), which holds a copy of the block and the two sizes.

  * The constructor: `gcmNew_ok` (a key of 16, 24 or 32 bytes, a nonce size
    above zero, a tag size from 12 to 16: the `GCM` at `.hptr 15 []` and
    `gcmKeyedSt`); `gcmNew_badTag`, `gcmNew_badNonce` (the two errors of
    `newGCM`, the nonce size any `int` at or below zero) and `gcmNew_badKey`
    (aes's `KeySizeError`).
  * Seal and open from the keyed state, both layouts (`out` a fresh cell or
    the cell of the input): `gcmSeal_ok` is `C ‖ T` of SP 800-38D's
    `GCM-AE_K` (`Spec.GCM.gcmEncrypt`); `gcmOpen_ok'` is the plaintext when
    `GCM-AD_K` gives one, and `gcmOpen_fail'` the authentication error with
    `out` as it was (zeros, or the ciphertext itself in place).
  * `gcm_roundTrip`: the harness's open of the harness's seal is the
    plaintext, through `Spec.GCM.gcmAD_gcmAE`.

  Every hypothesis of Gate/GcmSeal.lean's theorems is met here by the
  harness's own slices (path `[]`, length at most capacity, fresh cells past
  the `GCM`), and `XorBytesSpec gcmProg` by `xorBytesSpec_gcm`, which reads
  the linked `subtle.XORBytes` (Tests/GCMXorDeclared.lean checks which proofs
  depend on it).
-/
import GoFips140Lean.Gate.GcmSeal
import GoFips140Lean.Gate.AesHarness

set_option autoImplicit false

namespace Go.Gate.GcmHarness

open Go Go.Compose Go.Gate.AesTables Go.Gate.AesBody Go.Gate.AesDeps Go.Gate.AesWords
  Go.Gate.GcmBody Go.Gate.GcmGhash Go.Gate.GcmCtr Go.Gate.GcmSeal
open Go.Phase2.AES (aesProg byteCell seqBytes sliceBytes?)
open Go.Phase2.GCM (gcmProg gcmFuel Layout NewResult OpenResult)
open Go.Gate.AesHarness (encWords decWords)
open Go.Spec.AES (nkOf nrOf)

/-- The block `New(key)` builds. -/
def gcmBlk (key : List UInt8) : GoValue :=
  blockOf (bxValue (nrOf key) (encWords key) (decWords key))

/-- The cells the constructor adds: the key, the block, the `GCM`. -/
def gcmKeyedCells (key : List UInt8) (ns ts : Nat) : List GoValue :=
  [byteCell key, gcmBlk key, gcmVal (gcmBlk key) ns ts]

/-- The state the harness's constructor leaves for `key`, `ns`, `ts`. -/
def gcmKeyedSt (key : List UInt8) (ns ts : Nat) : State :=
  mkSt [] ⟨fun _ => #[]⟩ [] (gcmCells ++ gcmKeyedCells key ns ts) gcmGlobalIdx

/-! ## Checks

  The constructor against `gcmKeyedSt` (three key sizes, cell by cell), its
  four refusals; seal, open (the right tag and a flipped one) and the round
  trip from `gcmKeyedSt` on test cases 1, 2, 4, 6 and 16 of the GCM
  specification and a 12-byte tag, both layouts. -/

private def stIs (st : State) (key : List UInt8) (ns ts : Nat) : Bool :=
  let k := gcmKeyedSt key ns ts
  st.env == k.env && st.frames == k.frames && st.globals == k.globals &&
    (st.store.arrays 0).size == 0 && st.heap.length == 16 &&
    (List.range 16).all fun i => nth? st.heap i == nth? k.heap i

#guard [16, 24, 32].all fun n => [(12, 16), (1, 12), (60, 13)].all fun (ns, ts) =>
  match Go.Phase2.GCM.gcmNew (seqBytes n) (Int64.ofNat ns) (Int64.ofNat ts) with
  | some (.gcm (.hptr 15 []), st) => stIs st (seqBytes n) ns ts
  | _ => false

#guard [0, 11, 17, 100].all fun ts => [12, 0, 1].all fun (ns : Nat) =>
  match Go.Phase2.GCM.gcmNew (seqBytes 16) (Int64.ofNat ns) (Int64.ofNat ts) with
  | some (.err m, _) => m == "cipher: incorrect tag size given to GCM"
  | _ => false
#guard [(0 : Int64), -1, -12].all fun ns => [12, 16].all fun ts =>
  match Go.Phase2.GCM.gcmNew (seqBytes 24) ns (Int64.ofNat ts) with
  | some (.err m, _) => m == "cipher: the nonce can't have zero length"
  | _ => false
#guard [0, 1, 15, 17, 33].all fun n =>
  match Go.Phase2.GCM.gcmNew (seqBytes n) 12 16 with
  | some (.keySize k, _) => k == Int64.ofNat n
  | _ => false

private def sealOk (i ts : Nat) (lay : Layout) : Bool :=
  let c := sc i
  let key := hx c.key
  let iv := hx c.iv
  let pt := hx c.pt
  let aad := hx c.aad
  let r := Spec.GCM.gcmEncrypt key iv pt aad (8 * ts)
  Go.Phase2.GCM.gcmSeal (.hptr 15 []) iv pt aad lay (gcmKeyedSt key iv.length ts) == some (r.1 ++ r.2)

private def roundOk (i ts : Nat) (lay lay' : Layout) : Bool :=
  let c := sc i
  let key := hx c.key
  let iv := hx c.iv
  let pt := hx c.pt
  let aad := hx c.aad
  let st := gcmKeyedSt key iv.length ts
  (Go.Phase2.GCM.gcmSeal (.hptr 15 []) iv pt aad lay st >>= fun s =>
    Go.Phase2.GCM.gcmOpen (.hptr 15 []) iv s aad lay' st) == some (.plaintext pt)

private def openOk (i ts : Nat) (lay : Layout) : Bool :=
  let c := sc i
  let key := hx c.key
  let iv := hx c.iv
  let ct := hx c.ct
  let aad := hx c.aad
  let tg := (hx c.tag).take ts
  let bad := tg.set (ts - 1) (tg.getD (ts - 1) 0 ^^^ 1)
  let st := gcmKeyedSt key iv.length ts
  let out : List UInt8 := match lay with
    | .separate => List.replicate ct.length 0
    | .inPlace => ct
  Spec.GCM.gcmDecrypt key iv ct aad tg (8 * ts) == some (hx c.pt) &&
  Go.Phase2.GCM.gcmOpen (.hptr 15 []) iv (ct ++ tg) aad lay st == some (.plaintext (hx c.pt)) &&
  Spec.GCM.gcmDecrypt key iv ct aad bad (8 * ts) == none &&
  Go.Phase2.GCM.gcmOpen (.hptr 15 []) iv (ct ++ bad) aad lay st ==
    some (.failed "cipher: message authentication failed" out)

#guard [1, 2, 4, 6, 16].all fun i => [Layout.separate, .inPlace].all fun lay => sealOk i 16 lay
#guard [Layout.separate, .inPlace].all fun lay => sealOk 4 12 lay
#guard [1, 2, 4, 6, 16].all fun i => [Layout.separate, .inPlace].all fun lay =>
  roundOk i 16 lay (if lay == .separate then .inPlace else .separate)
#guard [Layout.separate, .inPlace].all fun lay => roundOk 4 12 lay lay
#guard [1, 2, 4, 6, 16].all fun i => [Layout.separate, .inPlace].all fun lay => openOk i 16 lay
#guard [Layout.separate, .inPlace].all fun lay => openOk 4 12 lay

/-! ## Expressions -/

/-- `tagSize < 12 || tagSize > 16`. -/
theorem ev_tag (st : State) (x : Int64) (h : st.env.lookup "tagSize" = some (.i64 x)) :
    evalExpr st (.bin .or (.bin .lt (.var "tagSize") (.lit 12)) (.bin .gt (.var "tagSize") (.lit 16)))
      = some (.bool (decide (x.toInt < 12) || decide (16 < x.toInt))) := by
  have hv : evalExpr st (.var "tagSize") = some (.i64 x) := h
  have e1 : decide (x < Int64.ofNat 12) = decide (x.toInt < 12) := by
    simp only [Int64.lt_iff_toInt_lt, toInt_ofNat_of_lt 12 (by omega)]; rfl
  have e2 : decide (Int64.ofNat 16 < x) = decide (16 < x.toInt) := by
    simp only [Int64.lt_iff_toInt_lt, toInt_ofNat_of_lt 16 (by omega)]; rfl
  rw [evalExpr_bin_plain _ .or _ _ rfl rfl nofun nofun, evalExpr_bin_litr _ .lt _ 12 rfl nofun nofun,
    evalExpr_bin_litr _ .gt _ 16 rfl nofun nofun, hv, ← e1, ← e2]
  rfl

/-- `nonceSize <= 0`. -/
theorem ev_le0 (st : State) (x : Int64) (h : st.env.lookup "nonceSize" = some (.i64 x)) :
    evalExpr st (.bin .le (.var "nonceSize") (.lit 0)) = some (.bool (decide (x.toInt ≤ 0))) := by
  have hv : evalExpr st (.var "nonceSize") = some (.i64 x) := h
  have e : (!decide (Int64.ofNat 0 < x)) = decide (x.toInt ≤ 0) := by
    rw [Bool.eq_iff_iff]
    simp only [Int64.lt_iff_toInt_lt, toInt_ofNat_of_lt 0 (by omega), Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  rw [evalExpr_bin_litr _ .le _ 0 rfl nofun nofun, hv, ← e]
  rfl

/-- `%t0 != 16` with `%t0` the block size. -/
theorem ev_ne16 (st : State) (h : st.env.lookup "%t0" = some (.i64 (Int64.ofNat 16))) :
    evalExpr st (.bin .ne (.var "%t0") (.lit 16)) = some (.bool false) := by
  have hv : evalExpr st (.var "%t0") = some (.i64 (Int64.ofNat 16)) := h
  rw [evalExpr_bin_litr _ .ne _ 16 rfl nofun nofun, hv]
  rfl

theorem toInt_toNat (n : Nat) (h : n < 2 ^ 63) : (Int64.ofNat n).toInt.toNat = n := by
  rw [toInt_ofNat_of_lt n h]; rfl

/-! ## Small calls -/

/-- `g.NonceSize()`. -/
theorem nonceSize_call (m : Nat) (st : State) (gc : Nat) (gp : List Step) (blk : GoValue)
    (ns ts : Nat) (hg : readPath (.arr st.heap) (.idx gc :: gp) = some (gcmVal blk ns ts)) :
    invoke gcmProg (callWith gcmProg m) "GCM.NonceSize" [.hptr gc gp] st
      = .ok (some (.i64 (Int64.ofNat ns)), st) := by
  refine invoke_S gcmProg _ "GCM.NonceSize" _ [.hptr gc gp] st _ [("g", .hptr gc gp)]
    [("g", .hptr gc gp)] st.heap lookup_nonceSize nonceSize_distinct rfl ?_
  apply evalStmts_of_returned
  unfold nonceSizeBody
  refine evalStmtList_cons_ret _ _ _ _ _ _ _ (ret_S _ _ _ _ ?_ rfl)
  exact (evalExpr_load_field_at (mkSt [("g", .hptr gc gp)] st.store (st.frames ++ [st.env]) st.heap
    st.globals) "g" "nonceSize" gc gp _ rfl hg).trans rfl

/-- `g.Overhead()`. -/
theorem overhead_call (m : Nat) (st : State) (gc : Nat) (gp : List Step) (blk : GoValue)
    (ns ts : Nat) (hg : readPath (.arr st.heap) (.idx gc :: gp) = some (gcmVal blk ns ts)) :
    invoke gcmProg (callWith gcmProg m) "GCM.Overhead" [.hptr gc gp] st
      = .ok (some (.i64 (Int64.ofNat ts)), st) := by
  refine invoke_S gcmProg _ "GCM.Overhead" _ [.hptr gc gp] st _ [("g", .hptr gc gp)]
    [("g", .hptr gc gp)] st.heap lookup_overhead overhead_distinct rfl ?_
  apply evalStmts_of_returned
  unfold overheadBody
  refine evalStmtList_cons_ret _ _ _ _ _ _ _ (ret_S _ _ _ _ ?_ rfl)
  exact (evalExpr_load_field_at (mkSt [("g", .hptr gc gp)] st.store (st.frames ++ [st.env]) st.heap
    st.globals) "g" "tagSize" gc gp _ rfl hg).trans rfl

#guard aesNames.contains "Block.BlockSize"
theorem blockSize_name : aesNames.contains "Block.BlockSize" = true := by decide +kernel

#guard aesNames.contains "New"
theorem new_name : aesNames.contains "New" = true := by decide +kernel

/-- `Block.BlockSize`, through the extension. -/
theorem blockSize_call (m : Nat) (st : State) (v : GoValue) :
    invoke gcmProg (callWith gcmProg m) "Block.BlockSize" [v] st
      = .ok (some (.i64 (Int64.ofNat 16)), st) := by
  rw [invoke_ext aesProg_closed gcm_lookup_aes m "Block.BlockSize" blockSize_name]
  refine invoke_S aesProg _ "Block.BlockSize" _ [v] st _ [("c", v)] [("c", v)] st.heap
    lookup_blockSize blockSize_distinct rfl ?_
  apply evalStmts_of_returned
  unfold blockSizeBody
  exact evalStmtList_cons_ret _ _ _ _ _ _ _ (ret_S _ _ _ _ rfl rfl)

/-- `initGCM`, whose generic body is empty. -/
theorem initGCM_call (m : Nat) (st : State) (v : GoValue) :
    invoke gcmProg (callWith gcmProg m) "initGCM" [v] st = .ok (none, st) := by
  refine invoke_S gcmProg _ "initGCM" _ [v] st _ [("g", v)] [("g", v)] st.heap
    lookup_initGCM initGCM_distinct rfl ?_
  exact evalStmts_of_fallthrough _ _ _ _ _ (evalStmtList_nil _ _ _)

/-! ## The `GCM` cell -/

/-- `new(GCM)`. -/
def gcmZero : GoValue :=
  .strct [("cipher", blockOf (bxValue 0 zeros60 zeros60)), ("nonceSize", .i64 0),
    ("tagSize", .i64 0), ("gcmPlatformData", .strct [])]

#guard zeroVal gcmT == some gcmZero
theorem zeroVal_gcm : zeroVal gcmT = some gcmZero := by
  simp only [gcmT, zeroVal, zeroFields, zeroVal_block]
  rfl

theorem sameKindList_u32 : ∀ (a b : List UInt32), a.length = b.length →
    sameKindList (a.map .u32) (b.map .u32) = true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: a, _ :: b, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [sameKindList, sameKind, sameKindList_u32 a b h]

theorem ptrsBelow_u32 (k : Nat) : ∀ ws : List UInt32, GoValue.ptrsBelowList k (ws.map .u32) = true
  | [] => rfl
  | _ :: ws => by simp [GoValue.ptrsBelowList, GoValue.ptrsBelow, ptrsBelow_u32 k ws]

theorem block_hasPtr (r : Nat) (e d : List UInt32) : (blockOf (bxValue r e d)).hasPtr = false := by
  simp [GoValue.hasPtr, blockOf, bxValue, GoValue.ptrsBelow, GoValue.ptrsBelowFields,
    ptrsBelow_u32]

theorem block_sameKind (r r' : Nat) (e d e' d' : List UInt32) (he : e.length = e'.length)
    (hd : d.length = d'.length) :
    sameKind (blockOf (bxValue r e d)) (blockOf (bxValue r' e' d')) = true := by
  simp [blockOf, bxValue, sameKind, sameKindFields, sameKindList_u32 e e' he,
    sameKindList_u32 d d' hd]

theorem setNth_snoc {α : Type} (l : List α) (x y : α) :
    setNth? (l ++ [x]) l.length y = some (l ++ [y]) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [setNth?, ih]

/-- A store to a field of the `GCM` in the last cell, through `g`. -/
theorem store_gfld (e : List (String × GoValue)) (s : Store) (fs : List (List (String × GoValue)))
    (hp A : List GoValue) (g : List (String × Nat)) (f : String) (ex : GoExpr)
    (old new : List (String × GoValue)) (v : GoValue) (calls : Calls) (fuel : Nat)
    (hh : hp = A ++ [.strct old]) (hg : e.lookup "g" = some (.hptr A.length []))
    (hv : evalExpr (mkSt e s fs hp g) ex = some v) (hn : v.hasPtr = false)
    (hw : writePath (.strct old) [.fld f] v = some (.strct new)) :
    evalStmt (mkSt e s fs hp g) (.store (.fld (.deref (.var "g")) f) ex) calls fuel
      = .ok (mkSt e s fs (A ++ [.strct new]) g, .fallthrough) := by
  subst hh
  refine store_S _ _ v (.heap A.length [.fld f]) _ calls fuel hv hn ?_ ?_
  · have hg' : evalExpr (mkSt e s fs (A ++ [.strct old]) g) (.var "g") = some (.hptr A.length []) := hg
    simp only [resolvePlace, hg', Option.bind_eq_bind, Option.bind_some, Loc.push, List.nil_append]
  · simp only [writeLoc, mkSt, nth_last, Option.bind_eq_bind, Option.bind_some, hw,
      setNth_snoc]

/-! ## `newGCM` and `gcmNew` -/

/-- The parameters of `newGCM`, bound. -/
def ngEnv (c cb : Nat) (nsv tsv : Int64) : List (String × GoValue) :=
  [("g", .hptr c []), ("cipher", .hptr cb []), ("nonceSize", .i64 nsv), ("tagSize", .i64 tsv)]

/-- **`newGCM`** on a `new(GCM)` in the last cell, a block in another cell, a
    nonce size above zero and a tag size from 12 to 16: the block copied in,
    the two sizes set, and the pointer returned with a nil error. -/
theorem newGCM_ok (m : Nat) (st : State) (A : List GoValue) (hh : st.heap = A ++ [gcmZero])
    (cb Nr : Nat) (enc dec : List UInt32) (he : enc.length = 60) (hd : dec.length = 60)
    (hb : nth? A cb = some (blockOf (bxValue Nr enc dec))) (ns ts : Nat)
    (hns : 0 < ns ∧ ns < 2 ^ 63) (hts : 12 ≤ ts ∧ ts ≤ 16) :
    invoke gcmProg (callWith gcmProg (m + 1)) "newGCM"
        [.hptr A.length [], .hptr cb [], .i64 (Int64.ofNat ns), .i64 (Int64.ofNat ts)] st
      = .ok (some (.strct [("%r0", .hptr A.length []), ("%r1", .err none)]),
          { st with heap := A ++ [gcmVal (blockOf (bxValue Nr enc dec)) ns ts] }) := by
  let blk := blockOf (bxValue Nr enc dec)
  let E := ngEnv A.length cb (Int64.ofNat ns) (Int64.ofNat ts)
  let E1 : List (String × GoValue) := ("%t0", .i64 (Int64.ofNat 16)) :: E
  let fs := st.frames ++ [st.env]
  have hcb : cb < A.length := nth?_lt _ _ _ hb
  have hb1 : nth? st.heap cb = some blk := by rw [hh, nth?_append_left _ _ _ hcb]; exact hb
  have hcip : evalExpr (mkSt E1 st.store fs st.heap st.globals) (.load (.deref (.var "cipher")))
      = some blk := by
    exact (evalExpr_load_deref _ "cipher" cb rfl).trans hb1
  have w1 : writePath gcmZero [.fld "cipher"] blk = some (.strct [("cipher", blk),
      ("nonceSize", .i64 0), ("tagSize", .i64 0), ("gcmPlatformData", .strct [])]) := by
    simp [gcmZero, writePath, setField?, block_sameKind 0 Nr zeros60 zeros60 enc dec
      (by simp [zeros60, he]) (by simp [zeros60, hd]), blk]
  let F0 : List (String × GoValue) := [("cipher", blockOf (bxValue 0 zeros60 zeros60)),
    ("nonceSize", .i64 0), ("tagSize", .i64 0), ("gcmPlatformData", .strct [])]
  let F1 : List (String × GoValue) := [("cipher", blk), ("nonceSize", .i64 0), ("tagSize", .i64 0),
    ("gcmPlatformData", .strct [])]
  let F2 : List (String × GoValue) := [("cipher", blk), ("nonceSize", .i64 (Int64.ofNat ns)),
    ("tagSize", .i64 0), ("gcmPlatformData", .strct [])]
  let F3 : List (String × GoValue) := [("cipher", blk), ("nonceSize", .i64 (Int64.ofNat ns)),
    ("tagSize", .i64 (Int64.ofNat ts)), ("gcmPlatformData", .strct [])]
  refine invoke_S gcmProg _ "newGCM" _
    [.hptr A.length [], .hptr cb [], .i64 (Int64.ofNat ns), .i64 (Int64.ofNat ts)] st _ E E1
    (A ++ [.strct F3]) lookup_newGCM newGCM_distinct
    rfl ?_
  apply evalStmts_of_returned
  unfold newGCMBody
  refine (evalStmtList_cons _ _ _ _ _ _ (ifReturn_false_S _ _ _ _ _
    ((ev_tag _ _ rfl).trans ?_))).trans ?_
  · rw [toInt_ofNat_of_lt ts (by omega)]; simp; omega
  refine (evalStmtList_cons _ _ _ _ _ _ (ifReturn_false_S _ _ _ _ _
    ((ev_le0 _ _ rfl).trans ?_))).trans ?_
  · rw [toInt_ofNat_of_lt ns (by omega)]; simp; omega
  refine (evalStmtList_cons _ _ _ _ _ _ (callTo_fresh_S "%t0" "Block.BlockSize" [.var "cipher"]
    [.hptr cb []] (.i64 (Int64.ofNat 16)) st.heap _ defaultLoopFuel rfl
    (blockSize_call m _ _) rfl rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ _ (ifReturn_false_S _ _ _ _ _ (ev_ne16 _ rfl))).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ _ (store_gfld E1 st.store fs st.heap A st.globals "cipher"
    _ F0 F1 blk _ defaultLoopFuel (by rw [hh]; rfl) rfl hcip (block_hasPtr _ _ _) w1)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ _ (store_gfld E1 st.store fs _ A st.globals "nonceSize"
    _ F1 F2 (.i64 (Int64.ofNat ns)) _ defaultLoopFuel rfl rfl rfl rfl rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ _ (store_gfld E1 st.store fs _ A st.globals "tagSize"
    _ F2 F3 (.i64 (Int64.ofNat ts)) _ defaultLoopFuel rfl rfl rfl rfl rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ _ (call_S "initGCM" [.var "g"] [.hptr A.length []] none _
    _ defaultLoopFuel rfl (initGCM_call m _ _))).trans ?_
  exact evalStmtList_cons_ret _ _ _ _ _ _ _ (ret_S _ _ _ _ rfl rfl)

/-- **`newGCM`**, a tag size outside 12 to 16: the error, nothing changed. -/
theorem newGCM_badTag (m : Nat) (st : State) (gv cv : GoValue) (nsv : Int64) (ts : Nat)
    (hts : ts < 12 ∨ 16 < ts) (hts' : ts < 2 ^ 63) :
    invoke gcmProg (callWith gcmProg m) "newGCM" [gv, cv, .i64 nsv, .i64 (Int64.ofNat ts)] st
      = .ok (some (.strct [("%r0", .nilPtr),
          ("%r1", .err (some "cipher: incorrect tag size given to GCM"))]), st) := by
  let E : List (String × GoValue) :=
    [("g", gv), ("cipher", cv), ("nonceSize", .i64 nsv), ("tagSize", .i64 (Int64.ofNat ts))]
  refine invoke_S gcmProg _ "newGCM" _ [gv, cv, .i64 nsv, .i64 (Int64.ofNat ts)] st _ E E st.heap
    lookup_newGCM newGCM_distinct rfl ?_
  apply evalStmts_of_returned
  unfold newGCMBody
  refine evalStmtList_cons_ret _ _ _ _ _ _ _ (ifReturn_true_S _ _ _ _ _ _
    ((ev_tag _ _ rfl).trans ?_) rfl rfl)
  rw [toInt_ofNat_of_lt ts hts']; simp; omega

/-- **`newGCM`**, a nonce size of zero or below with a good tag size: the
    error, nothing changed. -/
theorem newGCM_badNonce (m : Nat) (st : State) (gv cv : GoValue) (nsv : Int64) (ts : Nat)
    (hns : nsv.toInt ≤ 0) (hts : 12 ≤ ts ∧ ts ≤ 16) :
    invoke gcmProg (callWith gcmProg m) "newGCM" [gv, cv, .i64 nsv, .i64 (Int64.ofNat ts)] st
      = .ok (some (.strct [("%r0", .nilPtr),
          ("%r1", .err (some "cipher: the nonce can't have zero length"))]), st) := by
  let E : List (String × GoValue) :=
    [("g", gv), ("cipher", cv), ("nonceSize", .i64 nsv), ("tagSize", .i64 (Int64.ofNat ts))]
  refine invoke_S gcmProg _ "newGCM" _ [gv, cv, .i64 nsv, .i64 (Int64.ofNat ts)] st _ E E st.heap
    lookup_newGCM newGCM_distinct rfl ?_
  apply evalStmts_of_returned
  unfold newGCMBody
  refine (evalStmtList_cons _ _ _ _ _ _ (ifReturn_false_S _ _ _ _ _
    ((ev_tag _ _ rfl).trans ?_))).trans ?_
  · rw [toInt_ofNat_of_lt ts (by omega)]; simp; omega
  refine evalStmtList_cons_ret _ _ _ _ _ _ _ (ifReturn_true_S _ _ _ _ _ _
    ((ev_le0 _ _ rfl).trans ?_) rfl rfl)
  simp [hns]

/-- `gcmNew`'s body around a call of `newGCM`: a `new(GCM)` appended, then
    whatever `newGCM` returns. -/
theorem gcmNew_of (m : Nat) (st : State) (cv nsv tsv r : GoValue) (hp' : List GoValue)
    (hinv : invoke gcmProg (callWith gcmProg (m + 1)) "newGCM" [.hptr st.heap.length [], cv, nsv, tsv]
      (mkSt [("%t0", .hptr st.heap.length []), ("cipher", cv), ("nonceSize", nsv), ("tagSize", tsv)]
        st.store (st.frames ++ [st.env]) (st.heap ++ [gcmZero]) st.globals)
      = .ok (some r, mkSt [("%t0", .hptr st.heap.length []), ("cipher", cv), ("nonceSize", nsv),
          ("tagSize", tsv)] st.store (st.frames ++ [st.env]) hp' st.globals))
    (hr : r.ptrsBelow (st.frames ++ [st.env]).length = true) :
    invoke gcmProg (callWith gcmProg (m + 2)) "gcmNew" [cv, nsv, tsv] st
      = .ok (some r, { st with heap := hp' }) := by
  let E0 : List (String × GoValue) := [("cipher", cv), ("nonceSize", nsv), ("tagSize", tsv)]
  let E1 : List (String × GoValue) := ("%t0", .hptr st.heap.length []) :: E0
  refine invoke_S gcmProg _ "gcmNew" _ [cv, nsv, tsv] st (some r) E0 (("%t1", r) :: E1) hp'
    lookup_gcmNew gcmNew_distinct rfl ?_
  apply evalStmts_of_returned
  unfold gcmNewBody
  refine (evalStmtList_cons _ _ _ _ _ _ (define_newObj_S "%t0" gcmT gcmZero _ _ zeroVal_gcm)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ _ (callTo_fresh_S "%t1" "newGCM"
    [.var "%t0", .var "cipher", .var "nonceSize", .var "tagSize"] [.hptr st.heap.length [], cv, nsv, tsv]
    r hp' _ _ rfl (by rw [callWith_succ]; exact hinv) rfl hr)).trans ?_
  exact evalStmtList_cons_ret _ _ _ _ _ _ _ (ret_S (.var "%t1") r _ _ rfl hr)

/-! ## The harness's constructor -/

theorem gcmCells_length : gcmCells.length = 13 := by
  simp [gcmCells, tableCells_length]

theorem runProg_gcmFuel (f : String) (args : List GoValue) (st : State) :
    runProg gcmProg gcmFuel f args st = invoke gcmProg (callWith gcmProg 7) f args st := by
  simp only [gcmFuel, runProg]

/-- The state after `New(key)`: the key in cell 13, the block in cell 14. -/
def keyBlkSt (key : List UInt8) : State :=
  mkSt [] ⟨fun _ => #[]⟩ []
    (gcmCells ++ [byteCell key] ++ [blockOf (bxValue (nkOf key + 6) (encWords key) (decWords key))])
    gcmGlobalIdx

/-- The harness's `New(key)` on a key of 16, 24 or 32 bytes: `keyBlkSt`. -/
theorem harness_new (key : List UInt8) (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    invoke gcmProg (callWith gcmProg 7) "New" [.hslice 13 [] 0 key.length key.length]
        (mkSt [] ⟨fun _ => #[]⟩ [] (gcmCells ++ [byteCell key]) gcmGlobalIdx)
      = .ok (some (.strct [("%r0", .hptr 14 []), ("%r1", .err none)]), keyBlkSt key) := by
  have hnk := Go.Gate.AesHarness.nkOf_cases key hk
  have hlen : key.length = 4 * nkOf key := by unfold nkOf; omega
  let S1 : State := mkSt [] ⟨fun _ => #[]⟩ [] (gcmCells ++ [byteCell key]) gcmGlobalIdx
  have hc13 : nth? S1.heap 13 = some (byteCell key) := by
    show nth? (gcmCells ++ [byteCell key]) 13 = _
    rw [← gcmCells_length]; exact nth_last _ _
  have hkey : readRange S1 13 [] 0 (4 * nkOf key) = some (key.map .u8) := by
    rw [← hlen]; exact Go.Gate.AesHarness.readRange_cell_all _ _ key hc13
  have hT : TablesOK S1.heap S1.globals := (gcmOK_cells.append _).tables
  have h := Go.Gate.AesNew.new_ok 2 S1 13 [] 0 key.length key (nkOf key) hT hnk hkey (by omega)
  rw [← hlen, Go.Gate.AesHarness.expandDecRef_zeros key hk,
    Go.Gate.AesHarness.expandEncRef_zeros key hk,
    ← invoke_ext aesProg_closed gcm_lookup_aes _ "New" new_name] at h
  rw [h]
  simp only [S1, keyBlkSt, mkSt, List.length_append, gcmCells_length, List.length_cons,
    List.length_nil, Nat.reduceAdd]

/-- The harness's constructor when `gcmNew` returns a pointer and a nil error. -/
theorem gcmNew_gcm (key : List UInt8) (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32)
    (nsv tsv : Int64) (c : Nat) (p : List Step) (st : State)
    (hG : invoke gcmProg (callWith gcmProg 7) "gcmNew" [.hptr 14 [], .i64 nsv, .i64 tsv] (keyBlkSt key)
      = .ok (some (.strct [("%r0", .hptr c p), ("%r1", .err none)]), st)) :
    Go.Phase2.GCM.gcmNew key nsv tsv = some (.gcm (.hptr c p), st) := by
  unfold Go.Phase2.GCM.gcmNew
  rw [gcmStartState_eq, Go.Gate.AesHarness.option_some_bind]
  simp only []
  rw [runProg_gcmFuel]
  have h := harness_new key hk
  simp only [mkSt, Go.Phase2.GCM.fullSlice, gcmCells_length] at h ⊢
  rw [h]
  simp only []
  rw [runProg_gcmFuel, hG]
  rfl

/-- The harness's constructor when `gcmNew` returns the nil pointer and an
    error. -/
theorem gcmNew_err (key : List UInt8) (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32)
    (nsv tsv : Int64) (m : String) (st : State)
    (hG : invoke gcmProg (callWith gcmProg 7) "gcmNew" [.hptr 14 [], .i64 nsv, .i64 tsv] (keyBlkSt key)
      = .ok (some (.strct [("%r0", .nilPtr), ("%r1", .err (some m))]), st)) :
    Go.Phase2.GCM.gcmNew key nsv tsv = some (.err m, st) := by
  unfold Go.Phase2.GCM.gcmNew
  rw [gcmStartState_eq, Go.Gate.AesHarness.option_some_bind]
  simp only []
  rw [runProg_gcmFuel]
  have h := harness_new key hk
  simp only [mkSt, Go.Phase2.GCM.fullSlice, gcmCells_length] at h ⊢
  rw [h]
  simp only []
  rw [runProg_gcmFuel, hG]
  rfl

theorem keyBlkSt_14 (key : List UInt8) :
    nth? (keyBlkSt key).heap 14 = some (blockOf (bxValue (nkOf key + 6) (encWords key) (decWords key))) := by
  show nth? (gcmCells ++ [byteCell key] ++ [_]) 14 = _
  have e : (gcmCells ++ [byteCell key]).length = 14 := by simp [gcmCells_length]
  rw [← e]; exact nth_last _ _

theorem keyBlkSt_length (key : List UInt8) : (keyBlkSt key).heap.length = 15 := by
  simp [keyBlkSt, mkSt, gcmCells_length]

/-- **The constructor**: for a key of 16, 24 or 32 bytes, a nonce size above
    zero and a tag size from 12 to 16, the harness's `New` then `gcmNew`
    return the `GCM` in cell 15 and leave `gcmKeyedSt`. -/
theorem gcmNew_ok (key : List UInt8) (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32)
    (ns ts : Nat) (hns : 0 < ns ∧ ns < 2 ^ 63) (hts : 12 ≤ ts ∧ ts ≤ 16) :
    Go.Phase2.GCM.gcmNew key (Int64.ofNat ns) (Int64.ofNat ts)
      = some (.gcm (.hptr 15 []), gcmKeyedSt key ns ts) := by
  have hG := gcmNew_of 5 (keyBlkSt key) (.hptr 14 []) (.i64 (Int64.ofNat ns)) (.i64 (Int64.ofNat ts))
    (.strct [("%r0", .hptr (keyBlkSt key).heap.length []), ("%r1", .err none)]) _
    (newGCM_ok 5 _ (keyBlkSt key).heap rfl 14 (nkOf key + 6) (encWords key) (decWords key)
      (Go.Gate.AesHarness.encWords_length key hk) (Go.Gate.AesHarness.decWords_length key hk)
      (keyBlkSt_14 key) ns ts hns hts) rfl
  rw [keyBlkSt_length] at hG
  rw [gcmNew_gcm key hk _ _ 15 [] _ hG]
  simp only [gcmKeyedSt, gcmKeyedCells, gcmBlk, nrOf, keyBlkSt, mkSt, List.append_assoc,
    List.cons_append, List.nil_append]

/-- **The constructor, a tag size outside 12 to 16**: `gcmNew`'s error. -/
theorem gcmNew_badTag (key : List UInt8) (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32)
    (nsv : Int64) (ts : Nat) (hts : ts < 12 ∨ 16 < ts) (hts' : ts < 2 ^ 63) :
    ∃ st, Go.Phase2.GCM.gcmNew key nsv (Int64.ofNat ts)
      = some (.err "cipher: incorrect tag size given to GCM", st) :=
  ⟨_, gcmNew_err key hk _ _ _ _ (gcmNew_of 5 (keyBlkSt key) (.hptr 14 []) (.i64 nsv)
    (.i64 (Int64.ofNat ts)) _ ((keyBlkSt key).heap ++ [gcmZero])
    (newGCM_badTag 6 _ _ _ nsv ts hts hts') rfl)⟩

/-- **The constructor, a nonce size of zero or below** (a good tag size):
    `gcmNew`'s error. -/
theorem gcmNew_badNonce (key : List UInt8) (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32)
    (nsv : Int64) (ts : Nat) (hns : nsv.toInt ≤ 0) (hts : 12 ≤ ts ∧ ts ≤ 16) :
    ∃ st, Go.Phase2.GCM.gcmNew key nsv (Int64.ofNat ts)
      = some (.err "cipher: the nonce can't have zero length", st) :=
  ⟨_, gcmNew_err key hk _ _ _ _ (gcmNew_of 5 (keyBlkSt key) (.hptr 14 []) (.i64 nsv)
    (.i64 (Int64.ofNat ts)) _ ((keyBlkSt key).heap ++ [gcmZero])
    (newGCM_badNonce 6 _ _ _ nsv ts hns hts) rfl)⟩

/-- **The constructor, a key of another length**: aes's `KeySizeError` with
    the length, from `New`, before `gcmNew` is called. -/
theorem gcmNew_badKey (key : List UInt8) (h16 : key.length ≠ 16) (h24 : key.length ≠ 24)
    (h32 : key.length ≠ 32) (hl : key.length < 2 ^ 63) (nsv tsv : Int64) :
    ∃ st, Go.Phase2.GCM.gcmNew key nsv tsv = some (.keySize (Int64.ofNat key.length), st) := by
  have h := Go.Gate.AesNew.new_badKey 6
    (mkSt [] ⟨fun _ => #[]⟩ [] (gcmCells ++ [byteCell key]) gcmGlobalIdx) 13 [] 0 key.length
    key.length h16 h24 h32 hl
  rw [← invoke_ext aesProg_closed gcm_lookup_aes _ "New" new_name] at h
  refine ⟨mkSt [] ⟨fun _ => #[]⟩ [] (gcmCells ++ [byteCell key] ++ [blockOf (bxValue 0 zeros60 zeros60)])
    gcmGlobalIdx, ?_⟩
  unfold Go.Phase2.GCM.gcmNew
  rw [gcmStartState_eq, Go.Gate.AesHarness.option_some_bind]
  simp only []
  rw [runProg_gcmFuel]
  simp only [mkSt, Go.Phase2.GCM.fullSlice, gcmCells_length] at h ⊢
  rw [h]
  rfl

/-! ## The keyed state -/

theorem keyed_length (key : List UInt8) (ns ts : Nat) :
    (gcmCells ++ gcmKeyedCells key ns ts).length = 16 := by
  simp [gcmKeyedCells, gcmCells_length]

theorem keyed_nth (key : List UInt8) (ns ts : Nat) (xs : List GoValue) (i : Nat) :
    nth? (gcmCells ++ gcmKeyedCells key ns ts ++ xs) (13 + i) = nth? (gcmKeyedCells key ns ts ++ xs) i := by
  rw [List.append_assoc]
  have h := nth?_append_right gcmCells (gcmKeyedCells key ns ts ++ xs) i
  rwa [gcmCells_length] at h

theorem keyed_g (key : List UInt8) (ns ts : Nat) (xs : List GoValue) :
    readPath (.arr (gcmCells ++ gcmKeyedCells key ns ts ++ xs)) [.idx 15]
      = some (gcmVal (gcmBlk key) ns ts) := by
  rw [readPath_idx1, show 15 = 13 + 2 from rfl, keyed_nth]
  rfl

theorem keyed_after (key : List UInt8) (ns ts : Nat) (xs : List GoValue) (j : Nat) :
    nth? (gcmCells ++ gcmKeyedCells key ns ts ++ xs) (16 + j) = nth? xs j := by
  rw [show 16 + j = 13 + (j + 3) by omega, keyed_nth]
  rfl

theorem keyed_ok (key : List UInt8) (ns ts : Nat) (xs : List GoValue) :
    GcmOK (gcmCells ++ gcmKeyedCells key ns ts ++ xs) gcmGlobalIdx :=
  (gcmOK_cells.append _).append xs

/-- The harness's `NonceSize` of the `GCM` in cell 15. -/
theorem gcmNonceSize_eq (st : State) (blk : GoValue) (ns ts : Nat)
    (hg : readPath (.arr st.heap) [.idx 15] = some (gcmVal blk ns ts)) :
    Go.Phase2.GCM.gcmNonceSize (.hptr 15 []) st = some (Int64.ofNat ns) := by
  unfold Go.Phase2.GCM.gcmNonceSize Go.Phase2.GCM.gcmIntMethod
  rw [runProg_gcmFuel, nonceSize_call 7 st 15 [] blk ns ts hg]

/-- The harness's `Overhead` of the `GCM` in cell 15. -/
theorem gcmOverhead_eq (st : State) (blk : GoValue) (ns ts : Nat)
    (hg : readPath (.arr st.heap) [.idx 15] = some (gcmVal blk ns ts)) :
    Go.Phase2.GCM.gcmOverhead (.hptr 15 []) st = some (Int64.ofNat ts) := by
  unfold Go.Phase2.GCM.gcmOverhead Go.Phase2.GCM.gcmIntMethod
  rw [runProg_gcmFuel, overhead_call 7 st 15 [] blk ns ts hg]

/-- A cell of a heap that grew reads as before. -/
theorem grows_nth {a b : List GoValue} (h : Grows a b) {c : Nat} {v : GoValue}
    (hc : nth? a c = some v) : nth? b c = some v := by
  have hlt := nth?_lt _ _ _ hc
  rw [nth?_eq_getElem?] at hc ⊢
  rw [← h.2, List.getElem?_take_of_lt hlt] at hc
  exact hc

/-- The bytes of a slice from the start of a cell holding bytes. -/
theorem sliceBytes_heap (st : State) (c : Nat) (B : List UInt8) (n cap : Nat)
    (hc : nth? st.heap c = some (.arr (B.map .u8))) (hn : n ≤ B.length) :
    sliceBytes? st (.hslice c [] 0 n cap) = some (B.take n) := by
  simp only [sliceBytes?]
  rw [readRange_eq st c [] 0 n _ (B.map .u8) hc rfl (by simp; omega)]
  simp only [List.drop_zero, Option.bind_some, ← List.map_take]
  exact Go.Gate.AesHarness.mapM_u8 _ (fun _ => rfl) _

/-- `CIPH_K` gives sixteen bytes. -/
theorem cipher_len (Nr : Nat) (w : List Spec.AES.Word) (b : List UInt8) :
    (Spec.AES.cipher Nr w b).length = 16 := by
  unfold Spec.AES.cipher
  exact Go.Gate.AesHarness.toBytes_length _

/-- `GCM-AE`'s ciphertext is as long as the plaintext, its tag `ts` bytes. -/
theorem ae_len (ciph : List UInt8 → List UInt8) (hc : ∀ b, (ciph b).length = 16)
    (IV P A : List UInt8) (ts : Nat) (hts : ts ≤ 16) :
    (Spec.GCM.gcmAE ciph IV P A (8 * ts)).1.length = P.length ∧
      (Spec.GCM.gcmAE ciph IV P A (8 * ts)).2.length = ts := by
  constructor
  · exact Spec.GCM.gctr_length ciph hc _ _
  · simp only [Spec.GCM.gcmAE]
    rw [List.length_take, Spec.GCM.gctr_length ciph hc, Spec.GCM.ofBlock_len]
    omega

/-- The window `out` reads after a write of `P` at offset 0. -/
theorem win_take (os P : List UInt8) (n : Nat) (hP : P.length = n) :
    (os.take 0 ++ P ++ os.drop (0 + n)).take n = P ∧ n ≤ (os.take 0 ++ P ++ os.drop (0 + n)).length := by
  subst hP
  simp only [List.take_zero, List.nil_append, Nat.zero_add, List.length_append]
  exact ⟨List.take_left' rfl, by omega⟩

theorem gcmEncrypt_eq (key IV P A : List UInt8) (t : Nat) :
    Spec.GCM.gcmEncrypt key IV P A t
      = Spec.GCM.gcmAE (Spec.AES.cipher (nrOf key) (Spec.AES.keyExpansion (nkOf key) (nrOf key) key))
          IV P A t := rfl

/-- **Theorem 7, seal**: from the keyed state, the harness's `Seal` of `pt`
    under a nonce of `NonceSize` bytes, in either layout, gives SP 800-38D's
    `GCM-AE_K(IV, P, A)`, the ciphertext followed by the tag. -/
theorem gcmSeal_ok (key nonce pt aad : List UInt8) (ns ts : Nat) (lay : Layout)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) (hn : nonce.length = ns)
    (hsup : Spec.GCM.Supported nonce pt aad (8 * ts)) :
    Go.Phase2.GCM.gcmSeal (.hptr 15 []) nonce pt aad lay (gcmKeyedSt key ns ts)
      = some ((Spec.GCM.gcmEncrypt key nonce pt aad (8 * ts)).1 ++
          (Spec.GCM.gcmEncrypt key nonce pt aad (8 * ts)).2) := by
  have hts := sup_ts _ _ _ _ hsup
  have hns : ns < 2 ^ 63 := by have := hsup.2.2.2.2; omega
  unfold Go.Phase2.GCM.gcmSeal
  rw [gcmNonceSize_eq _ _ ns ts (keyed_g key ns ts []), Go.Gate.AesHarness.option_some_bind,
    toInt_toNat ns hns]
  simp only [hn, ne_eq, not_true_eq_false, ite_false]
  unfold Go.Phase2.GCM.sealSetup
  rw [gcmOverhead_eq _ _ ns ts (keyed_g key ns ts []), Go.Gate.AesHarness.option_some_bind,
    toInt_toNat ts (by omega)]
  cases lay
  · simp only [gcmKeyedSt, mkSt, keyed_length, pure_bind, Go.Phase2.GCM.fullSlice, Nat.reduceAdd]
    unfold Go.Phase2.GCM.gcmSealSlices Go.Phase2.GCM.nonceLenOk
    rw [gcmNonceSize_eq _ _ ns ts (keyed_g key ns ts _)]
    simp only [toInt_toNat ns hns, hn, Go.Phase2.GCM.inexactOverlap, Go.Phase2.GCM.anyOverlap,
      beq_self_eq_true, Bool.not_true, bne_self_eq_false, Bool.and_false,
      Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false,
      show (16 == 18) = false from rfl, show (16 == 19) = false from rfl]
    rw [runProg_gcmFuel]
    have hNr : 2 ≤ nrOf key ∧ nrOf key ≤ 14 := by unfold nrOf nkOf; omega
    let cells : List GoValue :=
      [byteCell (List.replicate (pt.length + ts) 0), byteCell nonce, byteCell pt, byteCell aad]
    have hc : ∀ j, j < 4 → nth? (gcmCells ++ gcmKeyedCells key ns ts ++ cells) (16 + j) = nth? cells j :=
      fun j _ => keyed_after key ns ts cells j
    obtain ⟨hp0, hp', hm, hgr, -, hinv⟩ := gcmSeal_eq xorBytesSpec_gcm 1
      (mkSt [] ⟨fun _ => #[]⟩ [] (gcmCells ++ gcmKeyedCells key ns ts ++ cells) gcmGlobalIdx)
      (keyed_ok key ns ts cells) 15 [] (nrOf key) (Spec.AES.keyExpansion (nkOf key) (nrOf key) key)
      (List.replicate (60 - 4 * (nrOf key + 1)) 0) (decWords key) ns ts (keyed_g key ns ts cells) hNr
      (Go.Gate.AesHarness.keyExpansion_len key) (Go.Gate.AesHarness.encWords_length key hk)
      16 [] 0 (pt.length + ts) (pt.length + ts) (List.replicate (pt.length + ts) 0)
      18 [] 0 pt.length pt.length pt 17 [] 0 ns ns nonce 19 [] 0 aad.length aad.length aad
      (by rw [readPath_idx1]; exact (hc 0 (by omega)).trans rfl) (by simp)
      (Go.Gate.AesHarness.readRange_cell_all _ _ pt (hc 2 (by omega))) (Nat.le_refl _)
      (by rw [← hn]; exact Go.Gate.AesHarness.readRange_cell_all _ _ nonce (hc 1 (by omega)))
      (Nat.le_refl _)
      (Go.Gate.AesHarness.readRange_cell_all _ _ aad (hc 3 (by omega))) (Nat.le_refl _) hsup
      ⟨by omega, by omega⟩
      ⟨by simp [Go.Phase2.GCM.inexactOverlap, Go.Phase2.GCM.anyOverlap],
       by simp [Go.Phase2.GCM.anyOverlap]⟩
      ⟨fun _ => rfl, fun _ => rfl⟩
    simp only [mkSt] at hinv
    rw [show (1 + 6 : Nat) = 7 from rfl] at hinv
    rw [hinv]
    simp only []
    have hl := ae_len _ (cipher_len (nrOf key) (Spec.AES.keyExpansion (nkOf key) (nrOf key) key))
      nonce pt aad ts hts.2
    obtain ⟨ht, hle⟩ := win_take (List.replicate (pt.length + ts) 0)
      ((Spec.GCM.gcmAE (Spec.AES.cipher (nrOf key) (Spec.AES.keyExpansion (nkOf key) (nrOf key) key))
          nonce pt aad (8 * ts)).1 ++
        (Spec.GCM.gcmAE (Spec.AES.cipher (nrOf key) (Spec.AES.keyExpansion (nkOf key) (nrOf key) key))
          nonce pt aad (8 * ts)).2) (pt.length + ts)
      (by rw [List.length_append, hl.1, hl.2])
    rw [← List.append_assoc] at ht hle
    rw [sliceBytes_heap _ 16 _ _ _ (grows_nth hgr (Go.Gate.AesHarness.nth?_of_modP _ _ _ _ hm)) hle,
      ht, gcmEncrypt_eq]
  · simp only [gcmKeyedSt, mkSt, keyed_length, pure_bind, Go.Phase2.GCM.fullSlice, Nat.reduceAdd]
    unfold Go.Phase2.GCM.gcmSealSlices Go.Phase2.GCM.nonceLenOk
    rw [gcmNonceSize_eq _ _ ns ts (keyed_g key ns ts _)]
    simp only [toInt_toNat ns hns, hn, Go.Phase2.GCM.inexactOverlap, Go.Phase2.GCM.anyOverlap,
      beq_self_eq_true, Bool.not_true, bne_self_eq_false, Bool.and_false,
      Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false,
      show (16 == 18) = false from rfl]
    rw [runProg_gcmFuel]
    have hNr : 2 ≤ nrOf key ∧ nrOf key ≤ 14 := by unfold nrOf nkOf; omega
    let cells : List GoValue :=
      [byteCell (pt ++ List.replicate ts 0), byteCell nonce, byteCell aad]
    have hc : ∀ j, j < 3 → nth? (gcmCells ++ gcmKeyedCells key ns ts ++ cells) (16 + j) = nth? cells j :=
      fun j _ => keyed_after key ns ts cells j
    have hpt : readRange (mkSt [] ⟨fun _ => #[]⟩ [] (gcmCells ++ gcmKeyedCells key ns ts ++ cells)
        gcmGlobalIdx) 16 [] 0 pt.length = some (pt.map .u8) := by
      rw [readRange_eq _ 16 [] 0 pt.length _ ((pt ++ List.replicate ts 0).map .u8)
        ((hc 0 (by omega)).trans rfl) rfl (by simp)]
      simp
    obtain ⟨hp0, hp', hm, hgr, -, hinv⟩ := gcmSeal_eq xorBytesSpec_gcm 1
      (mkSt [] ⟨fun _ => #[]⟩ [] (gcmCells ++ gcmKeyedCells key ns ts ++ cells) gcmGlobalIdx)
      (keyed_ok key ns ts cells) 15 [] (nrOf key) (Spec.AES.keyExpansion (nkOf key) (nrOf key) key)
      (List.replicate (60 - 4 * (nrOf key + 1)) 0) (decWords key) ns ts (keyed_g key ns ts cells) hNr
      (Go.Gate.AesHarness.keyExpansion_len key) (Go.Gate.AesHarness.encWords_length key hk)
      16 [] 0 (pt.length + ts) (pt.length + ts) (pt ++ List.replicate ts 0)
      16 [] 0 pt.length (pt.length + ts) pt 17 [] 0 ns ns nonce 18 [] 0 aad.length aad.length aad
      (by rw [readPath_idx1]; exact (hc 0 (by omega)).trans rfl) (by simp) hpt (by omega)
      (by rw [← hn]; exact Go.Gate.AesHarness.readRange_cell_all _ _ nonce (hc 1 (by omega)))
      (Nat.le_refl _)
      (Go.Gate.AesHarness.readRange_cell_all _ _ aad (hc 2 (by omega))) (Nat.le_refl _) hsup
      ⟨by omega, by omega⟩
      ⟨by simp [Go.Phase2.GCM.inexactOverlap, Go.Phase2.GCM.anyOverlap],
       by simp [Go.Phase2.GCM.anyOverlap]⟩
      ⟨fun _ => rfl, fun _ => rfl⟩
    simp only [mkSt] at hinv
    rw [show (1 + 6 : Nat) = 7 from rfl] at hinv
    rw [hinv]
    simp only []
    have hl := ae_len _ (cipher_len (nrOf key) (Spec.AES.keyExpansion (nkOf key) (nrOf key) key))
      nonce pt aad ts hts.2
    obtain ⟨ht, hle⟩ := win_take (pt ++ List.replicate ts 0)
      ((Spec.GCM.gcmAE (Spec.AES.cipher (nrOf key) (Spec.AES.keyExpansion (nkOf key) (nrOf key) key))
          nonce pt aad (8 * ts)).1 ++
        (Spec.GCM.gcmAE (Spec.AES.cipher (nrOf key) (Spec.AES.keyExpansion (nkOf key) (nrOf key) key))
          nonce pt aad (8 * ts)).2) (pt.length + ts)
      (by rw [List.length_append, hl.1, hl.2])
    rw [← List.append_assoc] at ht hle
    rw [sliceBytes_heap _ 16 _ _ _ (grows_nth hgr (Go.Gate.AesHarness.nth?_of_modP _ _ _ _ hm)) hle,
      ht, gcmEncrypt_eq]

/-- `GCM-AD`'s plaintext is as long as the ciphertext. -/
theorem ad_len (ciph : List UInt8 → List UInt8) (hc : ∀ b, (ciph b).length = 16)
    (IV C A T : List UInt8) (t : Nat) (P : List UInt8)
    (h : Spec.GCM.gcmAD ciph IV C A T t = some P) : P.length = C.length := by
  simp only [Spec.GCM.gcmAD] at h
  split at h
  · cases h
  · split at h
    · cases h; exact Spec.GCM.gctr_length ciph hc _ _
    · cases h

theorem gcmDecrypt_eq (key IV C A T : List UInt8) (t : Nat) :
    Spec.GCM.gcmDecrypt key IV C A T t
      = Spec.GCM.gcmAD (Spec.AES.cipher (nrOf key) (Spec.AES.keyExpansion (nkOf key) (nrOf key) key))
          IV C A T t := rfl

/-- **Theorem 7, open**: when `GCM-AD_K(IV, C, A, T)` gives `P`, the
    harness's `Open` of `C ‖ T` gives `P`, in either layout. -/
theorem gcmOpen_ok' (key nonce C Tg aad P : List UInt8) (ns ts : Nat) (lay : Layout)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) (hn : nonce.length = ns)
    (hTg : Tg.length = ts) (hsup : Spec.GCM.Supported nonce C aad (8 * ts))
    (hP : Spec.GCM.gcmDecrypt key nonce C aad Tg (8 * ts) = some P) :
    Go.Phase2.GCM.gcmOpen (.hptr 15 []) nonce (C ++ Tg) aad lay (gcmKeyedSt key ns ts)
      = some (.plaintext P) := by
  have hts := sup_ts _ _ _ _ hsup
  have hns : ns < 2 ^ 63 := by have := hsup.2.2.2.2; omega
  have hNr : 2 ≤ nrOf key ∧ nrOf key ≤ 14 := by unfold nrOf nkOf; omega
  have hPl : P.length = C.length := ad_len _ (cipher_len _ _) _ _ _ _ _ _ hP
  have hlt : ¬ ((C ++ Tg).length < ts) := by simp [hTg]
  have hsub : (C ++ Tg).length - ts = C.length := by simp [hTg]
  unfold Go.Phase2.GCM.gcmOpen
  rw [gcmNonceSize_eq _ _ ns ts (keyed_g key ns ts []), Go.Gate.AesHarness.option_some_bind,
    toInt_toNat ns hns]
  simp only [hn, ne_eq, not_true_eq_false, ite_false]
  rw [gcmOverhead_eq _ _ ns ts (keyed_g key ns ts []), Go.Gate.AesHarness.option_some_bind,
    toInt_toNat ts (by omega)]
  simp only [hlt, ite_false, hsub]
  cases lay
  · simp only [gcmKeyedSt, mkSt, keyed_length, Go.Phase2.GCM.fullSlice, Nat.reduceAdd]
    unfold Go.Phase2.GCM.gcmOpenSlices Go.Phase2.GCM.nonceLenOk
    rw [gcmNonceSize_eq _ _ ns ts (keyed_g key ns ts _)]
    simp only [toInt_toNat ns hns, Go.Phase2.GCM.inexactOverlap, Go.Phase2.GCM.anyOverlap,
      beq_self_eq_true, Bool.not_true, bne_self_eq_false, Bool.and_false,
      Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false,
      show (16 == 18) = false from rfl, show (16 == 19) = false from rfl]
    rw [runProg_gcmFuel]
    let cells : List GoValue :=
      [byteCell (List.replicate C.length 0), byteCell nonce, byteCell (C ++ Tg), byteCell aad]
    have hc : ∀ j, j < 4 → nth? (gcmCells ++ gcmKeyedCells key ns ts ++ cells) (16 + j) = nth? cells j :=
      fun j _ => keyed_after key ns ts cells j
    obtain ⟨hp0, hp', hm, hgr, -, hinv⟩ := gcmOpen_ok xorBytesSpec_gcm 1
      (mkSt [] ⟨fun _ => #[]⟩ [] (gcmCells ++ gcmKeyedCells key ns ts ++ cells) gcmGlobalIdx)
      (keyed_ok key ns ts cells) 15 [] (nrOf key) (Spec.AES.keyExpansion (nkOf key) (nrOf key) key)
      (List.replicate (60 - 4 * (nrOf key + 1)) 0) (decWords key) ns ts (keyed_g key ns ts cells) hNr
      (Go.Gate.AesHarness.keyExpansion_len key) (Go.Gate.AesHarness.encWords_length key hk)
      16 [] 0 C.length C.length (List.replicate C.length 0)
      18 [] 0 (C ++ Tg).length (C ++ Tg).length C Tg 17 [] 0 ns ns nonce 19 [] 0 aad.length
      aad.length aad P
      (by rw [readPath_idx1]; exact (hc 0 (by omega)).trans rfl) (by simp)
      (Go.Gate.AesHarness.readRange_cell_all _ _ _ (hc 2 (by omega))) (Nat.le_refl _)
      (by rw [← hn]; exact Go.Gate.AesHarness.readRange_cell_all _ _ nonce (hc 1 (by omega)))
      (Nat.le_refl _)
      (Go.Gate.AesHarness.readRange_cell_all _ _ aad (hc 3 (by omega))) (Nat.le_refl _) hsup hTg
      ⟨by omega, by omega⟩ (by simp [Go.Phase2.GCM.inexactOverlap, Go.Phase2.GCM.anyOverlap])
      (fun _ => rfl) hP
    simp only [mkSt] at hinv
    rw [show (1 + 6 : Nat) = 7 from rfl] at hinv
    rw [hinv]
    simp only []
    obtain ⟨ht, hle⟩ := win_take (List.replicate C.length 0) P C.length hPl
    rw [sliceBytes_heap _ 16 _ _ _ (grows_nth hgr (Go.Gate.AesHarness.nth?_of_modP _ _ _ _ hm)) hle,
      ht]
    rfl
  · simp only [gcmKeyedSt, mkSt, keyed_length, Go.Phase2.GCM.fullSlice, Nat.reduceAdd]
    unfold Go.Phase2.GCM.gcmOpenSlices Go.Phase2.GCM.nonceLenOk
    rw [gcmNonceSize_eq _ _ ns ts (keyed_g key ns ts _)]
    simp only [toInt_toNat ns hns, Go.Phase2.GCM.inexactOverlap, Go.Phase2.GCM.anyOverlap,
      beq_self_eq_true, Bool.not_true, bne_self_eq_false, Bool.and_false,
      Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false,
      show (16 == 18) = false from rfl]
    rw [runProg_gcmFuel]
    let cells : List GoValue := [byteCell (C ++ Tg), byteCell nonce, byteCell aad]
    have hc : ∀ j, j < 3 → nth? (gcmCells ++ gcmKeyedCells key ns ts ++ cells) (16 + j) = nth? cells j :=
      fun j _ => keyed_after key ns ts cells j
    obtain ⟨hp0, hp', hm, hgr, -, hinv⟩ := gcmOpen_ok xorBytesSpec_gcm 1
      (mkSt [] ⟨fun _ => #[]⟩ [] (gcmCells ++ gcmKeyedCells key ns ts ++ cells) gcmGlobalIdx)
      (keyed_ok key ns ts cells) 15 [] (nrOf key) (Spec.AES.keyExpansion (nkOf key) (nrOf key) key)
      (List.replicate (60 - 4 * (nrOf key + 1)) 0) (decWords key) ns ts (keyed_g key ns ts cells) hNr
      (Go.Gate.AesHarness.keyExpansion_len key) (Go.Gate.AesHarness.encWords_length key hk)
      16 [] 0 C.length (C ++ Tg).length (C ++ Tg)
      16 [] 0 (C ++ Tg).length (C ++ Tg).length C Tg 17 [] 0 ns ns nonce 18 [] 0 aad.length
      aad.length aad P
      (by rw [readPath_idx1]; exact (hc 0 (by omega)).trans rfl) (by simp)
      (Go.Gate.AesHarness.readRange_cell_all _ _ _ (hc 0 (by omega))) (Nat.le_refl _)
      (by rw [← hn]; exact Go.Gate.AesHarness.readRange_cell_all _ _ nonce (hc 1 (by omega)))
      (Nat.le_refl _)
      (Go.Gate.AesHarness.readRange_cell_all _ _ aad (hc 2 (by omega))) (Nat.le_refl _) hsup hTg
      ⟨by omega, by simp⟩ (by simp [Go.Phase2.GCM.inexactOverlap, Go.Phase2.GCM.anyOverlap])
      (fun _ => rfl) hP
    simp only [mkSt] at hinv
    rw [show (1 + 6 : Nat) = 7 from rfl] at hinv
    rw [hinv]
    simp only []
    obtain ⟨ht, hle⟩ := win_take (C ++ Tg) P C.length hPl
    rw [sliceBytes_heap _ 16 _ _ _ (grows_nth hgr (Go.Gate.AesHarness.nth?_of_modP _ _ _ _ hm)) hle,
      ht]
    rfl

/-- **Theorem 7, open fails**: when `GCM-AD_K(IV, C, A, T)` fails, the
    harness's `Open` of `C ‖ T` reports the authentication error with `out`
    as it was: the zeros it allocated, or in place the ciphertext itself. -/
theorem gcmOpen_fail' (key nonce C Tg aad : List UInt8) (ns ts : Nat) (lay : Layout)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) (hn : nonce.length = ns)
    (hTg : Tg.length = ts) (hsup : Spec.GCM.Supported nonce C aad (8 * ts))
    (hF : Spec.GCM.gcmDecrypt key nonce C aad Tg (8 * ts) = none) :
    Go.Phase2.GCM.gcmOpen (.hptr 15 []) nonce (C ++ Tg) aad lay (gcmKeyedSt key ns ts)
      = some (.failed "cipher: message authentication failed"
          (match lay with
           | .separate => List.replicate C.length 0
           | .inPlace => C)) := by
  have hts := sup_ts _ _ _ _ hsup
  have hns : ns < 2 ^ 63 := by have := hsup.2.2.2.2; omega
  have hNr : 2 ≤ nrOf key ∧ nrOf key ≤ 14 := by unfold nrOf nkOf; omega
  have hlt : ¬ ((C ++ Tg).length < ts) := by simp [hTg]
  have hsub : (C ++ Tg).length - ts = C.length := by simp [hTg]
  unfold Go.Phase2.GCM.gcmOpen
  rw [gcmNonceSize_eq _ _ ns ts (keyed_g key ns ts []), Go.Gate.AesHarness.option_some_bind,
    toInt_toNat ns hns]
  simp only [hn, ne_eq, not_true_eq_false, ite_false]
  rw [gcmOverhead_eq _ _ ns ts (keyed_g key ns ts []), Go.Gate.AesHarness.option_some_bind,
    toInt_toNat ts (by omega)]
  simp only [hlt, ite_false, hsub]
  cases lay
  · simp only [gcmKeyedSt, mkSt, keyed_length, Go.Phase2.GCM.fullSlice, Nat.reduceAdd]
    unfold Go.Phase2.GCM.gcmOpenSlices Go.Phase2.GCM.nonceLenOk
    rw [gcmNonceSize_eq _ _ ns ts (keyed_g key ns ts _)]
    simp only [toInt_toNat ns hns, Go.Phase2.GCM.inexactOverlap, Go.Phase2.GCM.anyOverlap,
      beq_self_eq_true, Bool.not_true, bne_self_eq_false, Bool.and_false,
      Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false,
      show (16 == 18) = false from rfl, show (16 == 19) = false from rfl]
    rw [runProg_gcmFuel]
    let cells : List GoValue :=
      [byteCell (List.replicate C.length 0), byteCell nonce, byteCell (C ++ Tg), byteCell aad]
    have hc : ∀ j, j < 4 → nth? (gcmCells ++ gcmKeyedCells key ns ts ++ cells) (16 + j) = nth? cells j :=
      fun j _ => keyed_after key ns ts cells j
    obtain ⟨hp', hgr, -, hinv⟩ := gcmOpen_fail xorBytesSpec_gcm 1
      (mkSt [] ⟨fun _ => #[]⟩ [] (gcmCells ++ gcmKeyedCells key ns ts ++ cells) gcmGlobalIdx)
      (keyed_ok key ns ts cells) 15 [] (nrOf key) (Spec.AES.keyExpansion (nkOf key) (nrOf key) key)
      (List.replicate (60 - 4 * (nrOf key + 1)) 0) (decWords key) ns ts (keyed_g key ns ts cells) hNr
      (Go.Gate.AesHarness.keyExpansion_len key) (Go.Gate.AesHarness.encWords_length key hk)
      (.hslice 16 [] 0 C.length C.length)
      18 [] 0 (C ++ Tg).length (C ++ Tg).length C Tg 17 [] 0 ns ns nonce 19 [] 0 aad.length
      aad.length aad
      (Go.Gate.AesHarness.readRange_cell_all _ _ _ (hc 2 (by omega))) (Nat.le_refl _)
      (by rw [← hn]; exact Go.Gate.AesHarness.readRange_cell_all _ _ nonce (hc 1 (by omega)))
      (Nat.le_refl _)
      (Go.Gate.AesHarness.readRange_cell_all _ _ aad (hc 3 (by omega))) (Nat.le_refl _) hsup hTg hF
    simp only [mkSt] at hinv
    rw [show (1 + 6 : Nat) = 7 from rfl] at hinv
    rw [hinv]
    simp only []
    have h16 : nth? hp' 16 = some (.arr ((List.replicate C.length (0 : UInt8)).map .u8)) :=
      grows_nth hgr ((hc 0 (by omega)).trans rfl)
    rw [sliceBytes_heap _ 16 _ _ _ h16 (by simp), List.take_of_length_le (by simp)]
    rfl
  · simp only [gcmKeyedSt, mkSt, keyed_length, Go.Phase2.GCM.fullSlice, Nat.reduceAdd]
    unfold Go.Phase2.GCM.gcmOpenSlices Go.Phase2.GCM.nonceLenOk
    rw [gcmNonceSize_eq _ _ ns ts (keyed_g key ns ts _)]
    simp only [toInt_toNat ns hns, Go.Phase2.GCM.inexactOverlap, Go.Phase2.GCM.anyOverlap,
      beq_self_eq_true, Bool.not_true, bne_self_eq_false, Bool.and_false,
      Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false,
      show (16 == 18) = false from rfl]
    rw [runProg_gcmFuel]
    let cells : List GoValue := [byteCell (C ++ Tg), byteCell nonce, byteCell aad]
    have hc : ∀ j, j < 3 → nth? (gcmCells ++ gcmKeyedCells key ns ts ++ cells) (16 + j) = nth? cells j :=
      fun j _ => keyed_after key ns ts cells j
    obtain ⟨hp', hgr, -, hinv⟩ := gcmOpen_fail xorBytesSpec_gcm 1
      (mkSt [] ⟨fun _ => #[]⟩ [] (gcmCells ++ gcmKeyedCells key ns ts ++ cells) gcmGlobalIdx)
      (keyed_ok key ns ts cells) 15 [] (nrOf key) (Spec.AES.keyExpansion (nkOf key) (nrOf key) key)
      (List.replicate (60 - 4 * (nrOf key + 1)) 0) (decWords key) ns ts (keyed_g key ns ts cells) hNr
      (Go.Gate.AesHarness.keyExpansion_len key) (Go.Gate.AesHarness.encWords_length key hk)
      (.hslice 16 [] 0 C.length (C ++ Tg).length)
      16 [] 0 (C ++ Tg).length (C ++ Tg).length C Tg 17 [] 0 ns ns nonce 18 [] 0 aad.length
      aad.length aad
      (Go.Gate.AesHarness.readRange_cell_all _ _ _ (hc 0 (by omega))) (Nat.le_refl _)
      (by rw [← hn]; exact Go.Gate.AesHarness.readRange_cell_all _ _ nonce (hc 1 (by omega)))
      (Nat.le_refl _)
      (Go.Gate.AesHarness.readRange_cell_all _ _ aad (hc 2 (by omega))) (Nat.le_refl _) hsup hTg hF
    simp only [mkSt] at hinv
    rw [show (1 + 6 : Nat) = 7 from rfl] at hinv
    rw [hinv]
    simp only []
    have h16 : nth? hp' 16 = some (.arr ((C ++ Tg).map .u8)) :=
      grows_nth hgr ((hc 0 (by omega)).trans rfl)
    rw [sliceBytes_heap _ 16 _ _ _ h16 (by simp), List.take_left' rfl]
    rfl

/-- **`open (seal P) = P`**: from the keyed state, the harness's `Seal` of
    `pt` (either layout) then its `Open` of the result (either layout) gives
    `pt` back. -/
theorem gcm_roundTrip (key nonce pt aad : List UInt8) (ns ts : Nat) (lay lay' : Layout)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) (hn : nonce.length = ns)
    (hsup : Spec.GCM.Supported nonce pt aad (8 * ts)) :
    (Go.Phase2.GCM.gcmSeal (.hptr 15 []) nonce pt aad lay (gcmKeyedSt key ns ts) >>= fun s =>
      Go.Phase2.GCM.gcmOpen (.hptr 15 []) nonce s aad lay' (gcmKeyedSt key ns ts))
      = some (.plaintext pt) := by
  have hts := sup_ts _ _ _ _ hsup
  have hl := ae_len _ (cipher_len (nrOf key) (Spec.AES.keyExpansion (nkOf key) (nrOf key) key))
    nonce pt aad ts hts.2
  rw [gcmSeal_ok key nonce pt aad ns ts lay hk hn hsup, Go.Gate.AesHarness.option_some_bind]
  exact gcmOpen_ok' key nonce _ _ aad pt ns ts lay' hk hn hl.2
    ⟨hsup.1, hsup.2.1, by rw [gcmEncrypt_eq, hl.1]; exact hsup.2.2.1, hsup.2.2.2⟩
    (Spec.GCM.gcmAD_gcmAE _ (cipher_len _ _) nonce pt aad ts hts.2)

end Go.Gate.GcmHarness
