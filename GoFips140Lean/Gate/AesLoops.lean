/-
  Gate/AesLoops.lean — the middle-round loops of crypto/internal/fips140/aes
  (go1.24.7) as folds, over a symbolic state.

  `encryptBlockGeneric` runs `for r := 0; r < c.rounds-1; r++ { … }`, a
  counted loop whose body is one middle round (Gate/AesRound.lean's
  `encRound_step`). `encLoop_eq` runs the loop from `cipherEnv s t 4 …` to
  `cipherEnv S S (4 * Nr) …`, `S` the `Nr - 1` rounds `encRounds ks (Nr - 1) s`
  folded over the round keys from index 4. `decLoop_eq` is the same for
  `decryptBlockGeneric`.

  At iteration `j` the round-key index `k` is `4 (j + 1)`, so the step from
  iteration `j` is right only from the state iteration `j` starts in: the
  loop is read by Compose/LoopBreak.lean's `forCount_pure_eq_foldl_calls_idx`,
  with the invariant `P j` naming that state. Before the first round `t` is
  whatever the caller holds; after it, `t` is the state too.

  `2 ≤ Nr` is needed for the loop to run at least once (so that `t` holds the
  state at its end) and `Nr ≤ 14` for the round keys to stay in the 60-word
  schedule.
-/
import GoFips140Lean.Gate.AesRound
import GoFips140Lean.Compose.LoopBreak

namespace Go.Gate.AesLoops

open Go Go.Compose Go.Phase2.AES Go.Phase1.Aes.Src Go.Gate.AesTables Go.Gate.AesBody
  Go.Gate.AesWords Go.Gate.AesDeps Go.Gate.AesRound

/-! ## The folds -/

/-- `n` middle encryption rounds from `s`, the round keys from index 4. -/
def encRounds (ks : List UInt32) (n : Nat) (s : W4) : W4 :=
  (List.range n).foldl (fun s r => encRoundRef (keyAt ks (4 * (r + 1))) s) s

/-- `n` middle decryption rounds from `s`, the round keys from index 4. -/
def decRounds (ks : List UInt32) (n : Nat) (s : W4) : W4 :=
  (List.range n).foldl (fun s r => decRoundRef (keyAt ks (4 * (r + 1))) s) s

/-! ## Concrete checks

  The round loops run in the evaluator from the state the first part leaves,
  on the key schedules of FIPS 197 C.1 (AES-128, `Nr = 10`) and C.3
  (AES-256, `Nr = 14`), the plaintext `00112233…ff`. The expanded block is
  in cell 11, reached as `&c.block.blockExpanded`. -/

private def lKey1 : List UInt8 := (List.range 16).map Nat.toUInt8
private def lKey3 : List UInt8 := (List.range 32).map Nat.toUInt8
private def lPt : List UInt8 := (List.range 16).map fun i => (17 * i).toUInt8
private def lCt1 : List UInt8 :=
  [0x69, 0xc4, 0xe0, 0xd8, 0x6a, 0x7b, 0x04, 0x30, 0xd8, 0xcd, 0xb7, 0x80, 0x70, 0xb4, 0xc5, 0x5a]
private def lCt3 : List UInt8 :=
  [0x8e, 0xa2, 0xb7, 0xca, 0x51, 0x67, 0x45, 0xbf, 0xea, 0xfc, 0x49, 0x90, 0x4b, 0x49, 0x60, 0x89]
private def lEnc1 : List UInt32 :=
  (Spec.AES.keyExpansion 4 10 lKey1).map packW ++ List.replicate 16 0
private def lDec1 : List UInt32 :=
  (revKeys 10 (Spec.AES.keyExpansionEIC 4 10 lKey1)).map packW ++ List.replicate 16 0
private def lEnc3 : List UInt32 := (Spec.AES.keyExpansion 8 14 lKey3).map packW
private def lDec3 : List UInt32 := (revKeys 14 (Spec.AES.keyExpansionEIC 8 14 lKey3)).map packW
private def lHeap (Nr : Nat) (enc dec : List UInt32) : List GoValue :=
  tableCells ++ [blockOf (bxValue Nr enc dec)]
private def lSt (Nr : Nat) (enc dec : List UInt32) (e : List (String × GoValue)) : State :=
  mkSt e ⟨fun _ => #[]⟩ [] (lHeap Nr enc dec) tableGlobals
private def lC : GoValue := .hptr 11 bxQ
private def lXkE : GoValue := .hslice 11 (bxQ ++ [Step.fld "enc"]) 0 60 60
private def lXkD : GoValue := .hslice 11 (bxQ ++ [Step.fld "dec"]) 0 60 60
private def lDst : GoValue := .hslice 12 [] 0 16 16
private def lSrc : GoValue := .hslice 13 [] 0 16 16
private def lW (bs : List UInt8) : W4 := loadSt bs
private def lT : W4 := ⟨0x01020304, 0x05060708, 0x090a0b0c, 0x0d0e0f10⟩
/-- The environment at the loop: the first round key XORed in. -/
private def lEnv (ks : List UInt32) (bs : List UInt8) (xk : GoValue) :
    List (String × GoValue) :=
  cipherEnv (xor4 (loadSt bs) (keyAt ks 0)) ⟨0, 0, 0, 0⟩ 4 (lW bs) (bs.getD 15 0) xk lC lDst lSrc
/-- The environment after `n` rounds `R`. -/
private def lOut (R : W4) (k : Nat) (bs : List UInt8) (xk : GoValue) : List (String × GoValue) :=
  cipherEnv R R k (lW bs) (bs.getD 15 0) xk lC lDst lSrc

#guard lEnc1.length == 60 && lDec1.length == 60 && lEnc3.length == 60 && lDec3.length == 60
#guard (lSt 10 lEnc1 lDec1 []).heap.length == 12

-- AES-128: nine middle rounds, `k` ends at 40.
#guard dSum (evalStmt (lSt 10 lEnc1 lDec1 (lEnv lEnc1 lPt lXkE)) encLoop (callWith aesProg 1) 3)
  == some (lOut (encRounds lEnc1 9 (xor4 (loadSt lPt) (keyAt lEnc1 0))) 40 lPt lXkE,
      lHeap 10 lEnc1 lDec1, .fallthrough)
#guard dSum (evalStmt (lSt 10 lEnc1 lDec1 (lEnv lDec1 lCt1 lXkD)) decLoop (callWith aesProg 1) 3)
  == some (lOut (decRounds lDec1 9 (xor4 (loadSt lCt1) (keyAt lDec1 0))) 40 lCt1 lXkD,
      lHeap 10 lEnc1 lDec1, .fallthrough)
-- AES-256: thirteen middle rounds, `k` ends at 56.
#guard dSum (evalStmt (lSt 14 lEnc3 lDec3 (lEnv lEnc3 lPt lXkE)) encLoop (callWith aesProg 1) 3)
  == some (lOut (encRounds lEnc3 13 (xor4 (loadSt lPt) (keyAt lEnc3 0))) 56 lPt lXkE,
      lHeap 14 lEnc3 lDec3, .fallthrough)
#guard dSum (evalStmt (lSt 14 lEnc3 lDec3 (lEnv lDec3 lCt3 lXkD)) decLoop (callWith aesProg 1) 3)
  == some (lOut (decRounds lDec3 13 (xor4 (loadSt lCt3) (keyAt lDec3 0))) 56 lCt3 lXkD,
      lHeap 14 lEnc3 lDec3, .fallthrough)
-- With the last round, the folds give FIPS 197's ciphertexts and plaintexts.
#guard storeSt (encLastRef (keyAt lEnc1 40) (encRounds lEnc1 9 (xor4 (loadSt lPt) (keyAt lEnc1 0))))
  == lCt1
#guard storeSt (encLastRef (keyAt lEnc1 40) (encRounds lEnc1 9 (xor4 (loadSt lPt) (keyAt lEnc1 0))))
  == Spec.AES.cipher 10 (Spec.AES.keyExpansion 4 10 lKey1) lPt
#guard storeSt (decLastRef (keyAt lDec1 40) (decRounds lDec1 9 (xor4 (loadSt lCt1) (keyAt lDec1 0))))
  == lPt
#guard storeSt (encLastRef (keyAt lEnc3 56) (encRounds lEnc3 13 (xor4 (loadSt lPt) (keyAt lEnc3 0))))
  == lCt3
#guard storeSt (decLastRef (keyAt lDec3 56) (decRounds lDec3 13 (xor4 (loadSt lCt3) (keyAt lDec3 0))))
  == lPt
-- The loop does not read `t`: a different `t` on entry gives the same result.
#guard dSum (evalStmt (lSt 10 lEnc1 lDec1 (cipherEnv (xor4 (loadSt lPt) (keyAt lEnc1 0)) lT 4
    (lW lPt) (lPt.getD 15 0) lXkE lC lDst lSrc)) encLoop (callWith aesProg 1) 3)
  == dSum (evalStmt (lSt 10 lEnc1 lDec1 (lEnv lEnc1 lPt lXkE)) encLoop (callWith aesProg 1) 3)
-- With `Nr = 2` one round runs; the bound is read from the block, not fixed.
#guard dSum (evalStmt (lSt 2 lEnc1 lDec1 (lEnv lEnc1 lPt lXkE)) encLoop (callWith aesProg 1) 3)
  == some (lOut (encRounds lEnc1 1 (xor4 (loadSt lPt) (keyAt lEnc1 0))) 8 lPt lXkE,
      lHeap 2 lEnc1 lDec1, .fallthrough)
-- The indexed invariant: the state at iteration 3 of the AES-128 loop, stepped once by
-- `loopStepC`, is the state at iteration 4.
#guard dSum (loopStepC "r" encRoundBody (callWith aesProg 1) 3 3
    (lSt 10 lEnc1 lDec1 (lOut (encRounds lEnc1 3 (xor4 (loadSt lPt) (keyAt lEnc1 0))) 16 lPt lXkE)))
  == some (lOut (encRounds lEnc1 4 (xor4 (loadSt lPt) (keyAt lEnc1 0))) 20 lPt lXkE,
      lHeap 10 lEnc1 lDec1, .fallthrough)

/-! ## Helpers -/

/-- One more middle encryption round. -/
theorem encRounds_succ (ks : List UInt32) (j : Nat) (s : W4) :
    encRounds ks (j + 1) s = encRoundRef (keyAt ks (4 * (j + 1))) (encRounds ks j s) := by
  simp only [encRounds, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- One more middle decryption round. -/
theorem decRounds_succ (ks : List UInt32) (j : Nat) (s : W4) :
    decRounds ks (j + 1) s = decRoundRef (keyAt ks (4 * (j + 1))) (decRounds ks j s) := by
  simp only [decRounds, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The loop bound `c.rounds - 1`, `c` pointing at an expanded block. -/
theorem rounds_sub1 (st : State) (cb : Nat) (q : List Step) (Nr : Nat) (enc dec : List UInt32)
    (hc : st.env.lookup "c" = some (.hptr cb q))
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (bxValue Nr enc dec))
    (h1 : 1 ≤ Nr) (h64 : Nr < 64) :
    evalExpr st (.bin .sub (.load (.fld (.deref (.var "c")) "rounds")) (.lit 1))
      = some (.i64 (Int64.ofNat (Nr - 1))) := by
  have hb' : readPath (.arr st.heap) (.idx cb :: q) = some (.strct
      [("rounds", .i64 (Int64.ofNat Nr)), ("enc", .arr (enc.map .u32)),
        ("dec", .arr (dec.map .u32))]) := hb
  rw [evalExpr_bin_litr st .sub _ 1 rfl (by intro h; cases h) (by intro h; cases h),
    evalExpr_load_field_at st "c" "rounds" cb q _ hc hb']
  have hs := (i64_small Nr h64 1 (by omega)).2.1 h1
  simp only [List.lookup, coerceLit, Nat.reducePow, Nat.reduceLT, ite_true]
  exact hs

/-- The cipher environment holds `c`. -/
theorem cipherEnv_c (s t : W4) (k : Nat) (w : W4) (b15 : UInt8) (xk vc vd vs : GoValue) :
    (cipherEnv s t k w b15 xk vc vd vs).lookup "c" = some vc := by
  simp [cipherEnv, List.lookup]

/-! ## The round loops -/

/-- **The encryption round loop as a fold.** From `cipherEnv s t 4 …`, the
    loop runs `Nr - 1` middle rounds and leaves the state in both `s` and
    `t`, and `k = 4 Nr`. -/
theorem encLoop_eq (calls : Calls) (fuel : Nat) (sto : Store)
    (fs : List (List (String × GoValue))) (hp : List GoValue) (g : List (String × Nat))
    (s t w : W4) (b15 : UInt8) (cb : Nat) (q : List Step) (Nr : Nat)
    (ks dec : List UInt32) (vd vs : GoValue) (hT : TablesOK hp g) (hks : ks.length = 60)
    (hNr : 2 ≤ Nr) (hNr' : Nr ≤ 14)
    (hb : readPath (.arr hp) (.idx cb :: q) = some (bxValue Nr ks dec)) :
    evalStmt (mkSt (cipherEnv s t 4 w b15 (.hslice cb (q ++ [Step.fld "enc"]) 0 60 60) (.hptr cb q)
        vd vs) sto fs hp g) encLoop calls fuel
      = .ok (mkSt (cipherEnv (encRounds ks (Nr - 1) s) (encRounds ks (Nr - 1) s) (4 * Nr) w b15
          (.hslice cb (q ++ [Step.fld "enc"]) 0 60 60) (.hptr cb q) vd vs) sto fs hp g,
          .fallthrough) := by
  obtain ⟨m, rfl⟩ : ∃ m, Nr = m + 2 := ⟨Nr - 2, by omega⟩
  have hm1 : m + 2 - 1 = m + 1 := by omega
  have hbv := rounds_sub1 (mkSt (cipherEnv s t 4 w b15 (.hslice cb (q ++ [Step.fld "enc"]) 0 60 60)
    (.hptr cb q) vd vs) sto fs hp g) cb q (m + 2) ks dec (cipherEnv_c _ _ _ _ _ _ _ _ _) hb
    (by omega) (by omega)
  rw [hm1] at hbv ⊢
  rw [encLoop]
  refine (forCount_pure_eq_foldl_calls_idx _ "r" _ encRoundBody calls fuel _ (m + 1)
    (fun j _ => mkSt (cipherEnv (encRounds ks (j + 1) s) (encRounds ks (j + 1) s) (4 * (j + 2)) w b15
      (.hslice cb (q ++ [Step.fld "enc"]) 0 60 60) (.hptr cb q) vd vs) sto fs hp g)
    (fun j st' => st' = mkSt (cipherEnv (encRounds ks j s) (if j = 0 then t else encRounds ks j s)
      (4 * (j + 1)) w b15 (.hslice cb (q ++ [Step.fld "enc"]) 0 60 60) (.hptr cb q) vd vs) sto fs hp g)
    encLoop_safe hbv (i64_small_bound (m + 1) (by omega)) rfl ?_).trans ?_
  · intro j st' hj hP
    subst hP
    have hk : 4 * (j + 1) + 3 < 60 := by omega
    refine ⟨?_, ?_⟩
    · rw [encRound_step calls fuel j sto fs hp g (encRounds ks j s) _ w (4 * (j + 1)) b15 cb q (m + 2)
        ks dec vd vs hT hks hk hb, ← encRounds_succ, show 4 * (j + 1) + 4 = 4 * (j + 2) by omega]
    · simp only [Nat.add_one_ne_zero, ite_false]
  · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **The decryption round loop as a fold.** -/
theorem decLoop_eq (calls : Calls) (fuel : Nat) (sto : Store)
    (fs : List (List (String × GoValue))) (hp : List GoValue) (g : List (String × Nat))
    (s t w : W4) (b15 : UInt8) (cb : Nat) (q : List Step) (Nr : Nat)
    (enc ks : List UInt32) (vd vs : GoValue) (hT : TablesOK hp g) (hks : ks.length = 60)
    (hNr : 2 ≤ Nr) (hNr' : Nr ≤ 14)
    (hb : readPath (.arr hp) (.idx cb :: q) = some (bxValue Nr enc ks)) :
    evalStmt (mkSt (cipherEnv s t 4 w b15 (.hslice cb (q ++ [Step.fld "dec"]) 0 60 60) (.hptr cb q)
        vd vs) sto fs hp g) decLoop calls fuel
      = .ok (mkSt (cipherEnv (decRounds ks (Nr - 1) s) (decRounds ks (Nr - 1) s) (4 * Nr) w b15
          (.hslice cb (q ++ [Step.fld "dec"]) 0 60 60) (.hptr cb q) vd vs) sto fs hp g,
          .fallthrough) := by
  obtain ⟨m, rfl⟩ : ∃ m, Nr = m + 2 := ⟨Nr - 2, by omega⟩
  have hm1 : m + 2 - 1 = m + 1 := by omega
  have hbv := rounds_sub1 (mkSt (cipherEnv s t 4 w b15 (.hslice cb (q ++ [Step.fld "dec"]) 0 60 60)
    (.hptr cb q) vd vs) sto fs hp g) cb q (m + 2) enc ks (cipherEnv_c _ _ _ _ _ _ _ _ _) hb
    (by omega) (by omega)
  rw [hm1] at hbv ⊢
  rw [decLoop]
  refine (forCount_pure_eq_foldl_calls_idx _ "r" _ decRoundBody calls fuel _ (m + 1)
    (fun j _ => mkSt (cipherEnv (decRounds ks (j + 1) s) (decRounds ks (j + 1) s) (4 * (j + 2)) w b15
      (.hslice cb (q ++ [Step.fld "dec"]) 0 60 60) (.hptr cb q) vd vs) sto fs hp g)
    (fun j st' => st' = mkSt (cipherEnv (decRounds ks j s) (if j = 0 then t else decRounds ks j s)
      (4 * (j + 1)) w b15 (.hslice cb (q ++ [Step.fld "dec"]) 0 60 60) (.hptr cb q) vd vs) sto fs hp g)
    decLoop_safe hbv (i64_small_bound (m + 1) (by omega)) rfl ?_).trans ?_
  · intro j st' hj hP
    subst hP
    have hk : 4 * (j + 1) + 3 < 60 := by omega
    refine ⟨?_, ?_⟩
    · rw [decRound_step calls fuel j sto fs hp g (decRounds ks j s) _ w (4 * (j + 1)) b15 cb q (m + 2)
        enc ks vd vs hT hks hk hb, ← decRounds_succ, show 4 * (j + 1) + 4 = 4 * (j + 2) by omega]
    · simp only [Nat.add_one_ne_zero, ite_false]
  · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

end Go.Gate.AesLoops
