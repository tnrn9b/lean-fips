/-
  Gate/AesNew.lean — `New` of crypto/internal/fips140/aes (go1.24.7) over any
  state, and the three functions it reaches before the key expansion.

  `New(key)` allocates a zero `Block` (`&Block{}`, a fresh heap cell) and
  calls `newOutlined(b, key)`. That checks the key length: for 16, 24 or 32
  bytes it calls `newBlock(b, key)`, which calls
  `newBlockExpanded(&b.block.blockExpanded, key)`, which sets `rounds` and
  calls `expandKeyGeneric` (Gate/AesExpand.lean); for any other length it
  returns the nil pointer and `KeySizeError(len(key))`. The zero block is
  allocated before the check, so a bad key leaves it in the heap.

  * `newBlockExpanded_eq`, `newBlock_eq`, `newOutlined_eq`: from any state
    holding the tables, with the block in a cell past them and the key in
    another cell, the block receives `nk + 6` rounds and the two schedules
    `expandEncRef`/`expandDecRef`, and nothing else changes.
  * `new_ok`: `New` on a key of `4 nk` bytes (`nk` = 4, 6 or 8) appends one
    cell, the expanded block, and returns a pointer to it with a nil error.
  * `newOutlined_badKey`, `new_badKey`: any other length below `2^63` returns
    the nil pointer and the error, and leaves the zero block in the new cell.
-/
import GoFips140Lean.Gate.AesExpand
import GoFips140Lean.Compose.RelocAlloc

namespace Go.Gate.AesNew

open Go Go.Compose Go.Phase2.AES Go.Phase1.Aes.Src Go.Gate.AesTables Go.Gate.AesBody
  Go.Gate.AesWords Go.Gate.AesDeps Go.Gate.AesRound Go.Gate.AesExpand

/-! ## Concrete checks

  The tables, then a filler cell (11) and a forty-byte cell (12) holding a
  key of `n` bytes at offset 3, so `New`'s block is cell 13. The frame holds a
  local, which every call leaves as it was. -/

/-- Forty bytes: three, the key `00 01 … (n-1)`, then filler. -/
private def nCell (n : Nat) : List UInt8 :=
  [0xe0, 0xe1, 0xe2] ++ seqBytes n ++ List.replicate (37 - n) 0x55

/-- The tables, a filler cell and the key's cell. -/
private def nSt (n : Nat) : State :=
  mkSt [("z", .i64 1)] ⟨fun _ => #[]⟩ [] (tableCells ++ [.arr [.u8 1], byteCell (nCell n)])
    tableGlobals

/-- The key slice: `n` bytes at offset 3 of cell 12, capacity to the end. -/
private def nKey (n : Nat) : GoValue := .hslice 12 [] 3 n 37

/-- What a call returned and the heap it left, provided it kept the caller's
    frame and globals. -/
private def nOut (st1 : State) :
    Except GoPanic (Option GoValue × State) → Option (Option GoValue × List GoValue)
  | .ok (r, st') =>
      if st'.env == st1.env && st'.frames == st1.frames && st'.globals == st1.globals
      then some (r, st'.heap) else none
  | _ => none

/-- The block `newBlockExpanded` leaves for a key of `n` bytes, from `enc0`, `dec0`. -/
private def nBx (n : Nat) (enc0 dec0 : List UInt32) : GoValue :=
  bxValue (n / 4 + 6) (expandEncRef (n / 4) (seqBytes n) enc0)
    (expandDecRef (n / 4) (expandEncRef (n / 4) (seqBytes n) enc0) dec0)

/-- `modP` of the heap at a path, as a heap. -/
private def nWant (hp : List GoValue) (p : List Step) (v : GoValue) : Option (List GoValue) :=
  match modP (.arr hp) p (fun _ => some v) with
  | some (.arr h) => some h
  | _ => none

/-- A block of `rounds = 3` with arbitrary words, inside a struct in cell 13. -/
private def nW1 : List UInt32 := (List.range 60).map fun i => UInt32.ofNat (7 * i + 3)
private def nW2 : List UInt32 := (List.range 60).map fun i => UInt32.ofNat (5 * i + 1)
private def nStB (n : Nat) : State :=
  { nSt n with heap := (nSt n).heap ++
      [.strct [("x", .i64 5), ("b", blockOf (bxValue 3 nW1 nW2))]] }

-- The hypotheses on the instances: the tables, the key range, the heap's length.
#guard [16, 24, 32].all fun n =>
  (nSt n).heap.length == 13 && (nSt n).heap.take 11 == tableCells &&
  readRange (nSt n) 12 [] 3 n == some ((seqBytes n).map .u8) &&
  readPath (.arr (nStB n).heap) [.idx 13, .fld "b"] == some (blockOf (bxValue 3 nW1 nW2))

-- `newBlockExpanded`, `newBlock` and `newOutlined` on the block inside the struct:
-- the block becomes `nBx`, nothing else changes; `newBlock` returns its pointer,
-- `newOutlined` the pointer and a nil error.
#guard [16, 24, 32].all fun n =>
  nOut (nStB n) (invoke aesProg (callWith aesProg 3) "newBlockExpanded"
      [.hptr 13 [.fld "b", .fld "block", .fld "blockExpanded"], nKey n] (nStB n))
    == ((nWant (nStB n).heap [.idx 13, .fld "b", .fld "block", .fld "blockExpanded"]
        (nBx n nW1 nW2)).map fun h => (none, h)) &&
  (nWant (nStB n).heap [.idx 13, .fld "b", .fld "block", .fld "blockExpanded"] (nBx n nW1 nW2)).isSome
#guard [16, 24, 32].all fun n =>
  nOut (nStB n) (invoke aesProg (callWith aesProg 4) "newBlock"
      [.hptr 13 [.fld "b"], nKey n] (nStB n))
    == ((nWant (nStB n).heap [.idx 13, .fld "b", .fld "block", .fld "blockExpanded"]
        (nBx n nW1 nW2)).map fun h => (some (.hptr 13 [.fld "b"]), h))
#guard [16, 24, 32].all fun n =>
  nOut (nStB n) (invoke aesProg (callWith aesProg 5) "newOutlined"
      [.hptr 13 [.fld "b"], nKey n] (nStB n))
    == ((nWant (nStB n).heap [.idx 13, .fld "b", .fld "block", .fld "blockExpanded"]
        (nBx n nW1 nW2)).map fun h =>
          (some (.strct [("%r0", .hptr 13 [.fld "b"]), ("%r1", .err none)]), h))

-- `New` (fuel `m + 5` at `m = 1`): one cell appended, the expanded block, and a
-- pointer to it (cell 13, past the filler and the key's cell).
#guard [16, 24, 32].all fun n =>
  nOut (nSt n) (invoke aesProg (callWith aesProg 6) "New" [nKey n] (nSt n))
    == some (some (.strct [("%r0", .hptr 13 []), ("%r1", .err none)]),
        (nSt n).heap ++ [blockOf (nBx n zeros60 zeros60)])
-- The schedules from zero arrays are FIPS 197's, with zero tails.
#guard [16, 24, 32].all fun n =>
  expandEncRef (n / 4) (seqBytes n) zeros60
    == (Spec.AES.keyExpansion (n / 4) (n / 4 + 6) (seqBytes n)).map packW
      ++ List.replicate (60 - 4 * (n / 4 + 7)) 0

-- Any other length: the nil pointer, `KeySizeError(len)`, and the zero block left in
-- the new cell (fuel `m + 1` at `m = 0`; `newOutlined` makes no call on this path).
private def nBadSt (n : Nat) : State :=
  mkSt [("z", .i64 1)] ⟨fun _ => #[]⟩ [] (tableCells ++ [byteCell (List.replicate n 7)])
    tableGlobals
#guard [0, 1, 8, 15, 17, 23, 25, 31, 33, 48].all fun n =>
  nOut (nBadSt n) (invoke aesProg (callWith aesProg 1) "New" [.hslice 11 [] 0 n n] (nBadSt n))
    == some (some (.strct [("%r0", .nilPtr),
        ("%r1", .errVal "KeySizeError" (.i64 (Int64.ofNat n)))]),
      (nBadSt n).heap ++ [blockOf (bxValue 0 zeros60 zeros60)])
-- A slice of 15 or 17 bytes inside a larger cell, at an offset.
#guard [15, 17].all fun n =>
  nOut (nSt 32) (invoke aesProg (callWith aesProg 1) "New" [.hslice 12 [] 3 n 37] (nSt 32))
    == some (some (.strct [("%r0", .nilPtr),
        ("%r1", .errVal "KeySizeError" (.i64 (Int64.ofNat n)))]),
      (nSt 32).heap ++ [blockOf (bxValue 0 zeros60 zeros60)])
-- `newOutlined` on a bad length changes nothing, whatever its first argument.
#guard [0, 15, 17, 48].all fun n =>
  nOut (nBadSt n) (invoke aesProg (callWith aesProg 0) "newOutlined"
      [.nilPtr, .hslice 11 [] 0 n n] (nBadSt n))
    == some (some (.strct [("%r0", .nilPtr),
        ("%r1", .errVal "KeySizeError" (.i64 (Int64.ofNat n)))]), (nBadSt n).heap)

/-! ## Helpers -/

/-- A statement that returns ends the list. -/
theorem evalStmtList_cons_returned (st st' : State) (s : GoStmt) (rest : List GoStmt)
    (calls : Calls) (fuel : Nat) (v : Option GoValue)
    (h : evalStmt st s calls fuel = .ok (st', .returned v)) :
    evalStmtList st (s :: rest) calls fuel = .ok (st', .returned v) := by
  simp [evalStmtList, h, bind, Except.bind]

/-- `==` on two `int`s below `2^63`. -/
theorem binVal_eq_i64 (a b : Nat) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    binVal .eq (.i64 (Int64.ofNat a)) (.i64 (Int64.ofNat b)) = some (.bool (decide (a = b))) := by
  have hne : (Int64.ofNat a == Int64.ofNat b) = decide (a = b) := by
    by_cases h : a = b
    · subst h; simp
    · have h' : Int64.ofNat a ≠ Int64.ofNat b := by
        intro e
        have e2 := congrArg Int64.toInt e
        rw [toInt_ofNat_of_lt a ha, toInt_ofNat_of_lt b hb] at e2
        exact h (by exact_mod_cast e2)
      simp [h, h']
  show some (GoValue.bool (Int64.ofNat a == Int64.ofNat b)) = _
  rw [hne]

/-- A block put in the last cell of a heap, through `block.blockExpanded`. -/
theorem modP_last_block (hp hp' : List GoValue) (bx bx' : GoValue)
    (h : modP (.arr (hp ++ [blockOf bx])) (.idx hp.length :: [.fld "block", .fld "blockExpanded"])
      (fun _ => some bx') = some (.arr hp')) :
    hp' = hp ++ [blockOf bx'] := by
  have h2 : modP (.arr [blockOf bx]) (.idx 0 :: [.fld "block", .fld "blockExpanded"])
      (fun _ => some bx') = some (.arr [blockOf bx']) := by
    simp [modP, blockOf, nth?, setNth?, setField?]
  have h3 := modP_arr_append_right hp h2
  rw [Nat.add_zero, h] at h3
  simpa using h3

/-- An `int` below 64 against a constant below 64, as `len(key) == k` reads it. -/
theorem eq_len_lit (e : List (String × GoValue)) (s : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (ck : Nat) (qk : List Step) (offk L capk k : Nat)
    (hk : e.lookup "key" = some (.hslice ck qk offk L capk)) (hL : L < 2 ^ 63) (hk63 : k < 2 ^ 63) :
    evalExpr (mkSt e s fs hp g) (.bin .eq (.len (.var "key")) (.lit k))
      = some (.bool (decide (L = k))) := by
  rw [ev_i64_litr _ .eq (.len (.var "key")) L k rfl
    (evalExpr_len_hslice _ "key" ck qk offk L capk hk hL) hk63 nofun nofun]
  exact binVal_eq_i64 L k hL hk63

/-- The `switch len(key)` of `newBlockExpanded` on a key of `4 nk` bytes:
    `c.rounds = nk + 6`. -/
theorem nbx_switch (cb : Nat) (q : List Step) (ck : Nat) (qk : List Step) (offk capk : Nat)
    (nk r0 : Nat) (enc0 dec0 : List UInt32) (s : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (calls : Calls) (fuel : Nat)
    (hnk : nk = 4 ∨ nk = 6 ∨ nk = 8)
    (hb : readPath (.arr hp) (.idx cb :: q) = some (bxValue r0 enc0 dec0)) :
    ∃ hp', modP (.arr hp) (.idx cb :: q) (fun _ => some (bxValue (nk + 6) enc0 dec0))
        = some (.arr hp') ∧
      evalStmt (mkSt [("c", .hptr cb q), ("key", .hslice ck qk offk (4 * nk) capk)] s fs hp g)
        (.ifElse (.bin .eq (.len (.var "key")) (.lit 16))
          [.store (.fld (.deref (.var "c")) "rounds") (.conv .int (.lit 10))]
          [.ifElse (.bin .eq (.len (.var "key")) (.lit 24))
            [.store (.fld (.deref (.var "c")) "rounds") (.conv .int (.lit 12))]
            [.ifElse (.bin .eq (.len (.var "key")) (.lit 32))
              [.store (.fld (.deref (.var "c")) "rounds") (.conv .int (.lit 14))]
              []]]) calls fuel
        = .ok (mkSt [("c", .hptr cb q), ("key", .hslice ck qk offk (4 * nk) capk)] s fs hp' g,
            .fallthrough) := by
  have hc : ∀ (h : List GoValue) (k : Nat), k < 64 →
      evalExpr (mkSt [("c", .hptr cb q), ("key", .hslice ck qk offk (4 * nk) capk)] s fs h g)
        (.bin .eq (.len (.var "key")) (.lit k)) = some (.bool (decide (4 * nk = k))) := by
    intro h k hk
    have hn : nk < 16 := by omega
    exact eq_len_lit _ s fs h g ck qk offk (4 * nk) capk k (by simp [List.lookup]) (by omega)
      (by omega)
  rcases hnk with rfl | rfl | rfl
  · let E : List (String × GoValue) := [("c", .hptr cb q), ("key", .hslice ck qk offk (4 * 4) capk)]
    obtain ⟨hp', hm, hs⟩ := store_rounds_at
      (e := [("c", .hptr cb q), ("key", .hslice ck qk offk (4 * 4) capk)]) (s := s) (fs := fs)
      (g := g) cb q r0 enc0 dec0 10 calls fuel (by simp [List.lookup]) hb (by omega)
    refine ⟨hp', hm, ?_⟩
    refine (ifElse_true_S _ _ _ E hp' .fallthrough calls fuel
      ((hc hp 16 (by omega)).trans (by simp)) ?_).trans ?_
    · rw [evalStmtList_cons _ _ _ _ _ _ hs]
      (simp only [evalStmtList]) <;> rfl
    · rw [scopeOut_self]
  · let E : List (String × GoValue) := [("c", .hptr cb q), ("key", .hslice ck qk offk (4 * 6) capk)]
    obtain ⟨hp', hm, hs⟩ := store_rounds_at
      (e := [("c", .hptr cb q), ("key", .hslice ck qk offk (4 * 6) capk)]) (s := s) (fs := fs)
      (g := g) cb q r0 enc0 dec0 12 calls fuel (by simp [List.lookup]) hb (by omega)
    refine ⟨hp', hm, ?_⟩
    refine (ifElse_false_S _ _ _ E hp' .fallthrough calls fuel
      ((hc hp 16 (by omega)).trans (by simp)) ?_).trans ?_
    · refine (evalStmtList_cons _ _ _ _ _ _ (ifElse_true_S _ _ _ E hp' .fallthrough calls fuel
        ((hc hp 24 (by omega)).trans (by simp)) ?_)).trans ?_
      · rw [evalStmtList_cons _ _ _ _ _ _ hs]
        (simp only [evalStmtList]) <;> rfl
      · rw [scopeOut_self]
        (simp only [evalStmtList]) <;> rfl
    · rw [scopeOut_self]
  · let E : List (String × GoValue) := [("c", .hptr cb q), ("key", .hslice ck qk offk (4 * 8) capk)]
    obtain ⟨hp', hm, hs⟩ := store_rounds_at
      (e := [("c", .hptr cb q), ("key", .hslice ck qk offk (4 * 8) capk)]) (s := s) (fs := fs)
      (g := g) cb q r0 enc0 dec0 14 calls fuel (by simp [List.lookup]) hb (by omega)
    refine ⟨hp', hm, ?_⟩
    refine (ifElse_false_S _ _ _ E hp' .fallthrough calls fuel
      ((hc hp 16 (by omega)).trans (by simp)) ?_).trans ?_
    · refine (evalStmtList_cons _ _ _ _ _ _ (ifElse_false_S _ _ _ E hp' .fallthrough calls fuel
        ((hc hp 24 (by omega)).trans (by simp)) ?_)).trans ?_
      · refine (evalStmtList_cons _ _ _ _ _ _ (ifElse_true_S _ _ _ E hp' .fallthrough calls fuel
          ((hc hp 32 (by omega)).trans (by simp)) ?_)).trans ?_
        · rw [evalStmtList_cons _ _ _ _ _ _ hs]
          (simp only [evalStmtList]) <;> rfl
        · rw [scopeOut_self]
          (simp only [evalStmtList]) <;> rfl
      · rw [scopeOut_self]
        (simp only [evalStmtList]) <;> rfl
    · rw [scopeOut_self]

/-- The `switch len(key)` of `newOutlined` on a key of `4 nk` bytes: no branch
    is taken past the check, nothing changes. -/
theorem nout_switch (e : List (String × GoValue)) (s : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (calls : Calls) (fuel : Nat) (ck : Nat)
    (qk : List Step) (offk capk nk : Nat) (hnk : nk = 4 ∨ nk = 6 ∨ nk = 8)
    (hk : e.lookup "key" = some (.hslice ck qk offk (4 * nk) capk)) (r : List GoStmt) :
    evalStmt (mkSt e s fs hp g)
      (.ifElse (.bin .eq (.len (.var "key")) (.lit 16)) []
        [.ifElse (.bin .eq (.len (.var "key")) (.lit 24)) []
          [.ifElse (.bin .eq (.len (.var "key")) (.lit 32)) [] r]]) calls fuel
      = .ok (mkSt e s fs hp g, .fallthrough) := by
  have hc : ∀ k, k < 64 → evalExpr (mkSt e s fs hp g) (.bin .eq (.len (.var "key")) (.lit k))
      = some (.bool (decide (4 * nk = k))) := fun k hk' => by
    have hn : nk ≤ 8 := by omega
    exact eq_len_lit e s fs hp g ck qk offk (4 * nk) capk k hk (by omega) (by omega)
  have hnil : evalStmtList (mkSt e s fs hp g) [] calls fuel = .ok (mkSt e s fs hp g, .fallthrough) := by
    simp only [evalStmtList]
  rcases hnk with rfl | rfl | rfl
  · refine (ifElse_true_S _ _ _ e hp .fallthrough calls fuel ((hc 16 (by omega)).trans (by simp))
      hnil).trans ?_
    rw [scopeOut_self]
  · refine (ifElse_false_S _ _ _ e hp .fallthrough calls fuel ((hc 16 (by omega)).trans (by simp))
      ?_).trans ?_
    · rw [evalStmtList_cons _ _ _ _ _ _ (ifElse_true_S _ _ _ e hp .fallthrough calls fuel
        ((hc 24 (by omega)).trans (by simp)) hnil), scopeOut_self]
      simp only [evalStmtList]
    · rw [scopeOut_self]
  · refine (ifElse_false_S _ _ _ e hp .fallthrough calls fuel ((hc 16 (by omega)).trans (by simp))
      ?_).trans ?_
    · rw [evalStmtList_cons _ _ _ _ _ _ (ifElse_false_S _ _ _ e hp .fallthrough calls fuel
        ((hc 24 (by omega)).trans (by simp)) ?_), scopeOut_self]
      · simp only [evalStmtList]
      · rw [evalStmtList_cons _ _ _ _ _ _ (ifElse_true_S _ _ _ e hp .fallthrough calls fuel
          ((hc 32 (by omega)).trans (by simp)) hnil), scopeOut_self]
        simp only [evalStmtList]
    · rw [scopeOut_self]

/-! ## The functions -/

/-- **`newBlockExpanded`**: `rounds` becomes `nk + 6`, then the key expansion. -/
theorem newBlockExpanded_eq (m : Nat) (st : State) (cb : Nat) (q : List Step) (ck : Nat)
    (qk : List Step) (offk capk : Nat) (key : List UInt8) (nk r0 : Nat) (enc0 dec0 : List UInt32)
    (hT : TablesOK st.heap st.globals) (hnk : nk = 4 ∨ nk = 6 ∨ nk = 8)
    (he : enc0.length = 60) (hd : dec0.length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (bxValue r0 enc0 dec0))
    (hkey : readRange st ck qk offk (4 * nk) = some (key.map .u8)) (hcap : 4 * nk ≤ capk)
    (hne : ck ≠ cb) (hcb : 11 ≤ cb) :
    ∃ heap', modP (.arr st.heap) (.idx cb :: q) (fun _ => some (bxValue (nk + 6)
          (expandEncRef nk key enc0) (expandDecRef nk (expandEncRef nk key enc0) dec0)))
        = some (.arr heap') ∧
      invoke aesProg (callWith aesProg (m + 2)) "newBlockExpanded"
          [.hptr cb q, .hslice ck qk offk (4 * nk) capk] st
        = .ok (none, { st with heap := heap' }) := by
  let env : List (String × GoValue) := [("c", .hptr cb q), ("key", .hslice ck qk offk (4 * nk) capk)]
  obtain ⟨hp1, hm1, hsw⟩ := nbx_switch cb q ck qk offk capk nk r0 enc0 dec0 st.store
    (st.frames ++ [st.env]) st.heap st.globals (callWith aesProg (m + 2)) defaultLoopFuel hnk hb
  obtain ⟨hb1, hT1, hc1⟩ := bx_after st.heap hp1 st.globals cb q _ hcb hT hm1
  have hkey1 : readRange (mkSt env st.store (st.frames ++ [st.env]) hp1 st.globals) ck qk offk
      (4 * nk) = some (key.map .u8) :=
    (readRange_cell _ st ck qk offk (4 * nk) (hc1 ck hne)).trans hkey
  obtain ⟨hp2, hm2, hinv⟩ := expandKeyGeneric_eq m
    (mkSt env st.store (st.frames ++ [st.env]) hp1 st.globals) cb q ck qk offk capk key nk enc0
    dec0 hT1 hnk he hd hb1 hkey1 hcap hne hcb
  refine ⟨hp2, modP_const_trans _ _ _ _ _ _ _ hm1 hm2, ?_⟩
  refine invoke_S aesProg (callWith aesProg (m + 2)) "newBlockExpanded" _
    [.hptr cb q, .hslice ck qk offk (4 * nk) capk] st none env env hp2
    lookup_newBlockExpanded newBlockExpanded_distinct rfl ?_
  apply evalStmts_of_fallthrough
  unfold newBlockExpandedBody
  refine (evalStmtList_cons _ _ _ _ _ _ hsw).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ _ (call_S "expandKeyGeneric" _
    [.hptr cb q, .hslice ck qk offk (4 * nk) capk] none hp2 _ _ ?_ (by exact hinv))).trans ?_
  · simp [evalArgs, evalExpr, mkSt, List.lookup]
  · simp only [evalStmtList]
    rfl

/-- **`newBlock`**: `newBlockExpanded` on `&c.block.blockExpanded`, then `c`. -/
theorem newBlock_eq (m : Nat) (st : State) (cb : Nat) (q : List Step) (ck : Nat)
    (qk : List Step) (offk capk : Nat) (key : List UInt8) (nk r0 : Nat) (enc0 dec0 : List UInt32)
    (hT : TablesOK st.heap st.globals) (hnk : nk = 4 ∨ nk = 6 ∨ nk = 8)
    (he : enc0.length = 60) (hd : dec0.length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (blockOf (bxValue r0 enc0 dec0)))
    (hkey : readRange st ck qk offk (4 * nk) = some (key.map .u8)) (hcap : 4 * nk ≤ capk)
    (hne : ck ≠ cb) (hcb : 11 ≤ cb) :
    ∃ heap', modP (.arr st.heap) (.idx cb :: (q ++ [.fld "block", .fld "blockExpanded"]))
          (fun _ => some (bxValue (nk + 6)
            (expandEncRef nk key enc0) (expandDecRef nk (expandEncRef nk key enc0) dec0)))
        = some (.arr heap') ∧
      invoke aesProg (callWith aesProg (m + 3)) "newBlock"
          [.hptr cb q, .hslice ck qk offk (4 * nk) capk] st
        = .ok (some (.hptr cb q), { st with heap := heap' }) := by
  have hb' : readPath (.arr st.heap) (.idx cb :: (q ++ [Step.fld "block", Step.fld "blockExpanded"]))
      = some (bxValue r0 enc0 dec0) := by
    rw [readPath_cell_append _ _ _ _ _ hb]
    simp [blockOf, readPath, List.lookup]
  let env : List (String × GoValue) := [("c", .hptr cb q), ("key", .hslice ck qk offk (4 * nk) capk)]
  obtain ⟨hp', hm, hinv⟩ := newBlockExpanded_eq m
    (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals) cb
    (q ++ [Step.fld "block", Step.fld "blockExpanded"]) ck qk offk capk key nk r0 enc0 dec0 hT hnk
    he hd hb' ((readRange_of_heap_eq _ st rfl ck qk offk (4 * nk)).trans hkey) hcap hne hcb
  refine ⟨hp', hm, ?_⟩
  refine invoke_S aesProg (callWith aesProg (m + 3)) "newBlock" _
    [.hptr cb q, .hslice ck qk offk (4 * nk) capk] st (some (.hptr cb q)) env env hp'
    lookup_newBlock newBlock_distinct rfl ?_
  apply evalStmts_of_returned
  unfold newBlockBody
  have ha : evalExpr (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals)
      (.addr (.fld (.fld (.deref (.var "c")) "block") "blockExpanded"))
      = some (.hptr cb (q ++ [.fld "block", .fld "blockExpanded"])) :=
    evalExpr_addr_fld2_at _ "c" "block" "blockExpanded" cb q _ _ (bxValue r0 enc0 dec0) rfl hb rfl
      rfl
  refine (evalStmtList_cons _ _ _ _ _ _ (call_S "newBlockExpanded" _
    [.hptr cb (q ++ [.fld "block", .fld "blockExpanded"]), .hslice ck qk offk (4 * nk) capk] none
    hp' _ _ ?_ (by exact hinv))).trans ?_
  · simp only [evalArgs, ha]
    simp [evalExpr, mkSt, env, List.lookup]
  · exact evalStmtList_cons_returned _ _ _ _ _ _ _ (ret_S (.var "c") (.hptr cb q) _ _ rfl rfl)

/-- **`newOutlined` on a valid key**: the length check passes, then `newBlock`. -/
theorem newOutlined_eq (m : Nat) (st : State) (cb : Nat) (q : List Step) (ck : Nat)
    (qk : List Step) (offk capk : Nat) (key : List UInt8) (nk r0 : Nat) (enc0 dec0 : List UInt32)
    (hT : TablesOK st.heap st.globals) (hnk : nk = 4 ∨ nk = 6 ∨ nk = 8)
    (he : enc0.length = 60) (hd : dec0.length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (blockOf (bxValue r0 enc0 dec0)))
    (hkey : readRange st ck qk offk (4 * nk) = some (key.map .u8)) (hcap : 4 * nk ≤ capk)
    (hne : ck ≠ cb) (hcb : 11 ≤ cb) :
    ∃ heap', modP (.arr st.heap) (.idx cb :: (q ++ [.fld "block", .fld "blockExpanded"]))
          (fun _ => some (bxValue (nk + 6)
            (expandEncRef nk key enc0) (expandDecRef nk (expandEncRef nk key enc0) dec0)))
        = some (.arr heap') ∧
      invoke aesProg (callWith aesProg (m + 4)) "newOutlined"
          [.hptr cb q, .hslice ck qk offk (4 * nk) capk] st
        = .ok (some (.strct [("%r0", .hptr cb q), ("%r1", .err none)]),
            { st with heap := heap' }) := by
  let env : List (String × GoValue) := [("b", .hptr cb q), ("key", .hslice ck qk offk (4 * nk) capk)]
  obtain ⟨hp', hm, hinv⟩ := newBlock_eq m
    (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals) cb q ck qk offk capk key nk r0
    enc0 dec0 hT hnk he hd hb ((readRange_of_heap_eq _ st rfl ck qk offk (4 * nk)).trans hkey) hcap
    hne hcb
  refine ⟨hp', hm, ?_⟩
  refine invoke_S aesProg (callWith aesProg (m + 4)) "newOutlined" _
    [.hptr cb q, .hslice ck qk offk (4 * nk) capk] st
    (some (.strct [("%r0", .hptr cb q), ("%r1", .err none)])) env
    (("%t0", .hptr cb q) :: env) hp' lookup_newOutlined newOutlined_distinct rfl ?_
  apply evalStmts_of_returned
  unfold newOutlinedBody
  refine (evalStmtList_cons _ _ _ _ _ _ (nout_switch env st.store (st.frames ++ [st.env]) st.heap
    st.globals _ _ ck qk offk capk nk hnk (by simp [env, List.lookup]) _)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ _ (callTo_fresh_S "%t0" "newBlock" _
    [.hptr cb q, .hslice ck qk offk (4 * nk) capk] (.hptr cb q) hp' _ _ ?_ (by exact hinv)
    (by simp [env, List.lookup]) rfl)).trans ?_
  · simp [evalArgs, evalExpr, mkSt, env, List.lookup]
  · refine evalStmtList_cons_returned _ _ _ _ _ _ _ (ret_S _ _ _ _ ?_ (by rfl))
    simp [evalExpr, evalFields, mkSt, env]

/-- **`newOutlined` on a bad key length**: the nil pointer and
    `KeySizeError(len(key))`; nothing changes. -/
theorem newOutlined_badKey (m : Nat) (st : State) (vb : GoValue) (ck : Nat) (qk : List Step)
    (offk lenk capk : Nat) (h16 : lenk ≠ 16) (h24 : lenk ≠ 24) (h32 : lenk ≠ 32)
    (hl : lenk < 2 ^ 63) :
    invoke aesProg (callWith aesProg m) "newOutlined" [vb, .hslice ck qk offk lenk capk] st
      = .ok (some (.strct [("%r0", .nilPtr),
          ("%r1", .errVal "KeySizeError" (.i64 (Int64.ofNat lenk)))]), st) := by
  let env : List (String × GoValue) := [("b", vb), ("key", .hslice ck qk offk lenk capk)]
  let st0 := mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals
  have hk : env.lookup "key" = some (.hslice ck qk offk lenk capk) := by simp [env, List.lookup]
  have hc : ∀ k, k < 64 → evalExpr st0 (.bin .eq (.len (.var "key")) (.lit k))
      = some (.bool (decide (lenk = k))) := fun k hk' =>
    eq_len_lit env st.store (st.frames ++ [st.env]) st.heap st.globals ck qk offk lenk capk k hk hl
      (by omega)
  have hv : evalExpr st0 (.strctLit [("%r0", .nilPtr),
      ("%r1", .errOf "KeySizeError" (.conv .int (.len (.var "key"))))])
      = some (.strct [("%r0", .nilPtr),
          ("%r1", .errVal "KeySizeError" (.i64 (Int64.ofNat lenk)))]) := by
    simp [evalExpr, evalFields, litLike, intOfLen, hl, convVal, st0, mkSt, hk]
  have hret : evalStmtList st0 [.ret (.strctLit [("%r0", .nilPtr),
      ("%r1", .errOf "KeySizeError" (.conv .int (.len (.var "key"))))])]
      (callWith aesProg m) defaultLoopFuel
      = .ok (st0, .returned (some (.strct [("%r0", .nilPtr),
          ("%r1", .errVal "KeySizeError" (.i64 (Int64.ofNat lenk)))]))) :=
    evalStmtList_cons_returned _ _ _ _ _ _ _ (ret_S _ _ _ _ hv (by rfl))
  refine invoke_S aesProg (callWith aesProg m) "newOutlined" _
    [vb, .hslice ck qk offk lenk capk] st _ env env st.heap lookup_newOutlined
    newOutlined_distinct rfl ?_
  apply evalStmts_of_returned
  unfold newOutlinedBody
  refine evalStmtList_cons_returned _ _ _ _ _ _ _ ?_
  refine (ifElse_false_S _ _ _ env st.heap _ _ _ ((hc 16 (by omega)).trans (by simp [h16])) ?_).trans
    (by rw [scopeOut_self])
  refine evalStmtList_cons_returned _ _ _ _ _ _ _ ?_
  refine (ifElse_false_S _ _ _ env st.heap _ _ _ ((hc 24 (by omega)).trans (by simp [h24])) ?_).trans
    (by rw [scopeOut_self])
  refine evalStmtList_cons_returned _ _ _ _ _ _ _ ?_
  refine (ifElse_false_S _ _ _ env st.heap _ _ _ ((hc 32 (by omega)).trans (by simp [h32])) hret).trans
    (by rw [scopeOut_self])

/-- **`New` on a key of 16, 24 or 32 bytes**: one cell is appended, holding
    the block with `nk + 6` rounds and the schedules expanded from zero
    arrays, and `New` returns a pointer to it and a nil error. -/
theorem new_ok (m : Nat) (st : State) (ck : Nat) (qk : List Step) (offk capk : Nat)
    (key : List UInt8) (nk : Nat) (hT : TablesOK st.heap st.globals)
    (hnk : nk = 4 ∨ nk = 6 ∨ nk = 8)
    (hkey : readRange st ck qk offk (4 * nk) = some (key.map .u8)) (hcap : 4 * nk ≤ capk) :
    invoke aesProg (callWith aesProg (m + 5)) "New" [.hslice ck qk offk (4 * nk) capk] st
      = .ok (some (.strct [("%r0", .hptr st.heap.length []), ("%r1", .err none)]),
          { st with heap := st.heap ++ [blockOf (bxValue (nk + 6) (expandEncRef nk key zeros60)
              (expandDecRef nk (expandEncRef nk key zeros60) zeros60))] }) := by
  let z := blockOf (bxValue 0 zeros60 zeros60)
  let env0 : List (String × GoValue) := [("key", .hslice ck qk offk (4 * nk) capk)]
  let env1 : List (String × GoValue) := ("%t0", .hptr st.heap.length []) :: env0
  let st1 := mkSt env1 st.store (st.frames ++ [st.env]) (st.heap ++ [z]) st.globals
  obtain ⟨v0, es0, hc0, -, -, -⟩ := readRange_inv hkey
  have hck : ck < st.heap.length := nth?_lt _ _ _ hc0
  have h11 := hT.length_le
  have hb0 : readPath (.arr st1.heap) (.idx st.heap.length :: []) = some z := by
    have h := nth?_append_right st.heap [z] 0
    rw [Nat.add_zero] at h
    rw [readPath_arr]
    show (nth? (st.heap ++ [z]) st.heap.length).bind (fun x => readPath x []) = some z
    rw [h]
    rfl
  have hkey0 : readRange st1 ck qk offk (4 * nk) = some (key.map .u8) :=
    (readRange_cell _ st ck qk offk (4 * nk) (nth?_append_left st.heap [z] ck hck)).trans hkey
  obtain ⟨hp', hm, hinv⟩ := newOutlined_eq m st1 st.heap.length [] ck qk offk capk key nk 0
    zeros60 zeros60 (hT.append _) hnk (by simp [zeros60]) (by simp [zeros60]) hb0 hkey0 hcap
    (by omega) (by omega)
  have hheap := modP_last_block st.heap hp' _ _ hm
  rw [← hheap]
  refine invoke_S aesProg (callWith aesProg (m + 5)) "New" _ [.hslice ck qk offk (4 * nk) capk] st _
    env0 (("%t1", .strct [("%r0", .hptr st.heap.length []), ("%r1", .err none)]) :: env1) hp'
    lookup_new new_distinct rfl ?_
  apply evalStmts_of_returned
  unfold newBody
  refine (evalStmtList_cons _ _ _ _ _ _ (define_newObj_S "%t0" blockT z _ _ zeroVal_block)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ _ (callTo_fresh_S "%t1" "newOutlined" [.var "%t0", .var "key"]
    [.hptr st.heap.length [], .hslice ck qk offk (4 * nk) capk]
    (.strct [("%r0", .hptr st.heap.length []), ("%r1", .err none)]) hp' _ _ ?_ (by exact hinv)
    (by simp [env0, List.lookup]) (by rfl))).trans ?_
  · simp [evalArgs, evalExpr, mkSt, env0, List.lookup]
  · exact evalStmtList_cons_returned _ _ _ _ _ _ _ (ret_S (.var "%t1") _ _ _ rfl (by rfl))

/-- **`New` on any other key length**: the nil pointer and
    `KeySizeError(len(key))`, and the zero block `&Block{}` left in a new
    cell. -/
theorem new_badKey (m : Nat) (st : State) (ck : Nat) (qk : List Step) (offk lenk capk : Nat)
    (h16 : lenk ≠ 16) (h24 : lenk ≠ 24) (h32 : lenk ≠ 32) (hl : lenk < 2 ^ 63) :
    invoke aesProg (callWith aesProg (m + 1)) "New" [.hslice ck qk offk lenk capk] st
      = .ok (some (.strct [("%r0", .nilPtr),
          ("%r1", .errVal "KeySizeError" (.i64 (Int64.ofNat lenk)))]),
          { st with heap := st.heap ++ [blockOf (bxValue 0 zeros60 zeros60)] }) := by
  let z := blockOf (bxValue 0 zeros60 zeros60)
  let env0 : List (String × GoValue) := [("key", .hslice ck qk offk lenk capk)]
  let env1 : List (String × GoValue) := ("%t0", .hptr st.heap.length []) :: env0
  let bad : GoValue :=
    .strct [("%r0", .nilPtr), ("%r1", .errVal "KeySizeError" (.i64 (Int64.ofNat lenk)))]
  refine invoke_S aesProg (callWith aesProg (m + 1)) "New" _ [.hslice ck qk offk lenk capk] st
    (some bad) env0 (("%t1", bad) :: env1) (st.heap ++ [z]) lookup_new new_distinct rfl ?_
  apply evalStmts_of_returned
  unfold newBody
  refine (evalStmtList_cons _ _ _ _ _ _ (define_newObj_S "%t0" blockT z _ _ zeroVal_block)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ _ (callTo_fresh_S "%t1" "newOutlined" [.var "%t0", .var "key"]
    [.hptr st.heap.length [], .hslice ck qk offk lenk capk] bad (st.heap ++ [z]) _ _ ?_
    (by exact newOutlined_badKey m _ _ ck qk offk lenk capk h16 h24 h32 hl)
    (by simp [env0, List.lookup]) (by rfl))).trans ?_
  · simp [evalArgs, evalExpr, mkSt, env0, List.lookup]
  · exact evalStmtList_cons_returned _ _ _ _ _ _ _ (ret_S (.var "%t1") _ _ _ rfl (by rfl))

end Go.Gate.AesNew
