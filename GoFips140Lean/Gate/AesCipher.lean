/-
  Gate/AesCipher.lean — encryption and decryption of crypto/internal/fips140/aes (go1.24.7)
  over any state: `encryptBlockGeneric`, `encryptBlock` and
  `EncryptBlockInternal` write `encRef Nr ks src` (Gate/AesWords.lean, the
  table form of FIPS 197's Cipher) to the sixteen destination bytes, and
  change the heap nowhere else.

  `encryptBlockGeneric_eq` chains the three parts of the body: the statements
  before the round loop (`encPre_eq`), the loop as a fold (`encLoop_eq`), and
  the last round with the four stores (`encTail_eq`). `encryptBlock` calls it
  on `&c.block.blockExpanded`, `EncryptBlockInternal` calls `encryptBlock`.
  `encryptBlock_cipher` restates `encryptBlock_eq` with FIPS 197's `Cipher`
  for a schedule given as packed FIPS words (`encRef_spec`).

  Go's last round reads `t0`–`t3`, which hold the state only after at least
  one middle round: the theorems need `2 ≤ Nr` (with `Nr = 1` Go encrypts
  zeros; a check below runs that case). Every read comes before the first
  store, so `dst` may be `src`, or share a cell with it.

  Decryption mirrors it: `decryptBlockGeneric` and `decryptBlock` write
  `decRef Nr ks src` (the table form of the Equivalent Inverse Cipher), and,
  for a `dec` array holding the round keys of the Equivalent Inverse Cipher
  last set first, that is FIPS 197's `InvCipher` (`decRef_invCipher`, through
  `decRef_spec` and `eqInvCipher_dwOf`). go1.24.7 has no decryption
  counterpart of `EncryptBlockInternal`.
-/
import GoFips140Lean.Gate.AesLoops
import GoFips140Lean.Spec.AESInv

namespace Go.Gate.AesCipher

open Go Go.Compose Go.Phase2.AES Go.Phase1.Aes.Src Go.Gate.AesTables Go.Gate.AesBody
  Go.Gate.AesWords Go.Gate.AesDeps Go.Gate.AesRound Go.Gate.AesLoops

/-! ## Concrete checks

  The block `New` makes from the keys `00 01 …` of FIPS 197 C.1, C.2 and C.3
  (cell 12; the key is in cell 11), and fresh cells after it. The source is
  the standard's plaintext with a byte before it and two after it, read at
  offset 1; the destination has twenty bytes and is written at offset 2. -/

/-- The block of `New(00 01 … (n-1))` and the state after it. -/
private def cNew (n : Nat) : Option (GoValue × State) :=
  match aesNew (seqBytes n) with
  | some (.block b, st) => some (b, st)
  | _ => none

/-- The state after `New(00 01 … (n-1))`. -/
private def cSt (n : Nat) : State :=
  match cNew n with
  | some (_, st) => st
  | none => mkSt [] ⟨fun _ => #[]⟩ [] [] []

/-- The `enc` and `dec` arrays `New` wrote. -/
private def cKs (n : Nat) : List UInt32 :=
  match cNew n with
  | some (b, st) => match aesRoundKeys b st with
    | some (e, _) => e
    | none => []
  | none => []
private def cDec (n : Nat) : List UInt32 :=
  match cNew n with
  | some (b, st) => match aesRoundKeys b st with
    | some (_, d) => d
    | none => []
  | none => []
/-- The round count of a key of `n` bytes. -/
private def cNr (n : Nat) : Nat := n / 4 + 6

private def cDst : List UInt8 := (List.range 20).map fun i => (0xa0 + i).toUInt8
private def cSrc : List UInt8 := [0x5a] ++ pt ++ [0x77, 0x88]
/-- The source's bytes the slice covers. -/
private def cBs : List UInt8 := (cSrc.drop 1).take 18
private def cCt (n : Nat) : List UInt8 :=
  if n = 16 then unhex "69c4e0d86a7b0430d8cdb78070b4c55a"
  else if n = 24 then unhex "dda97ca4864cdfe06eaf70a0ec0d7191"
  else unhex "8ea2b7ca516745bfeafc49904b496089"

/-- What a call left: the heap, provided it returned nothing and kept the
    caller's frame and globals. -/
private def cOut (st1 : State) : Except GoPanic (Option GoValue × State) → Option (List GoValue)
  | .ok (none, st') =>
      if st'.env == st1.env && st'.frames == st1.frames && st'.globals == st1.globals
      then some st'.heap else none
  | _ => none

/-- The heap the theorems give: cell `cd` replaced by `cell`. -/
private def cWant (st1 : State) (cd : Nat) (cell : List UInt8) : Option (List GoValue) :=
  match modP (.arr st1.heap) [.idx cd] (fun _ => some (byteCell cell)) with
  | some (.arr h) => some h
  | _ => none

/-- `New`'s state with the destination (cell 13) and the source (cell 14). -/
private def cSt2 (n : Nat) : State :=
  { cSt n with heap := (cSt n).heap ++ [byteCell cDst, byteCell cSrc] }
private def cArgs2 (b : GoValue) : List GoValue :=
  [b, .hslice 13 [] 2 18 18, .hslice 14 [] 1 18 18]
/-- The destination array the theorems give, for the key of `n` bytes. -/
private def cRes (n : Nat) : List UInt8 :=
  cDst.take 2 ++ encRef (cNr n) (cKs n) cBs ++ cDst.drop (2 + 16)

/-- `TablesOK`, decided: the eleven names and the eleven literal cells. -/
private def cTabOK (st : State) : Bool :=
  tableIdx.all (fun p => st.globals.lookup p.1 == some p.2) && st.heap.take 11 == tableCells

-- The block's place and contents, as the theorems' hypotheses state them.
#guard [16, 24, 32].all fun n =>
  cTabOK (cSt2 n) && (cNew n).map (·.1) == some (.hptr 12 []) && (cSt2 n).heap.length == 15 &&
  readPath (.arr (cSt2 n).heap) [.idx 12] == some (blockOf (bxValue (cNr n) (cKs n) (cDec n))) &&
  readPath (.arr (cSt2 n).heap) [.idx 12, .fld "block", .fld "blockExpanded"]
    == some (bxValue (cNr n) (cKs n) (cDec n)) &&
  (cKs n).length == 60 && readRange (cSt2 n) 14 [] 1 18 == some (cBs.map .u8) &&
  readPath (.arr (cSt2 n).heap) [.idx 13] == some (.arr (cDst.map .u8))
-- The schedule is FIPS 197's KeyExpansion, packed, and encRef is its Cipher: the
-- published ciphertexts.
#guard [16, 24, 32].all fun n =>
  cKs n == (Spec.AES.keyExpansion (n / 4) (cNr n) (seqBytes n)).map packW
    ++ List.replicate (60 - 4 * (cNr n + 1)) 0 &&
  encRef (cNr n) (cKs n) cBs == cCt n &&
  encRef (cNr n) (cKs n) pt == Spec.AES.cipher (cNr n) (Spec.AES.keyExpansion (n / 4) (cNr n) (seqBytes n)) pt &&
  Spec.AES.cipher (cNr n) (Spec.AES.keyExpansion (n / 4) (cNr n) (seqBytes n)) pt == cCt n

-- `encryptBlock`, `encryptBlockGeneric` (on `&c.block.blockExpanded`) and
-- `EncryptBlockInternal` write `encRef` at offset 2 of the destination, and nothing else.
#guard [16, 24, 32].all fun n =>
  cOut (cSt2 n) (invoke aesProg (callWith aesProg 3) "encryptBlock" (cArgs2 (.hptr 12 [])) (cSt2 n))
    == cWant (cSt2 n) 13 (cRes n) && (cWant (cSt2 n) 13 (cRes n)).isSome
#guard [16, 24, 32].all fun n =>
  cOut (cSt2 n) (invoke aesProg (callWith aesProg 2) "encryptBlockGeneric" (cArgs2 (.hptr 12 bxQ))
    (cSt2 n)) == cWant (cSt2 n) 13 (cRes n) && (cWant (cSt2 n) 13 (cRes n)).isSome
#guard [16, 24, 32].all fun n =>
  cOut (cSt2 n) (invoke aesProg (callWith aesProg 4) "EncryptBlockInternal" (cArgs2 (.hptr 12 []))
    (cSt2 n)) == cWant (cSt2 n) 13 (cRes n) && (cWant (cSt2 n) 13 (cRes n)).isSome
-- The bytes written are the published ciphertexts.
#guard [16, 24, 32].all fun n => ((cRes n).drop 2).take 16 == cCt n
-- The harness (fresh cells, `aesFuel`) agrees.
#guard [16, 24, 32].all fun n =>
  (match cNew n with
   | some (b, st) => aesEncrypt b pt st
   | none => none) == some (encRef (cNr n) (cKs n) pt)

/-- In place: `dst` and `src` the same slice of one cell. -/
private def cStIn (n : Nat) : State := { cSt n with heap := (cSt n).heap ++ [byteCell cDst] }
private def cResIn (n : Nat) : List UInt8 :=
  cDst.take 2 ++ encRef (cNr n) (cKs n) ((cDst.drop 2).take 18) ++ cDst.drop (2 + 16)
#guard [16, 24, 32].all fun n =>
  cTabOK (cStIn n) && readRange (cStIn n) 13 [] 2 18 == some (((cDst.drop 2).take 18).map .u8) &&
  cOut (cStIn n) (invoke aesProg (callWith aesProg 3) "encryptBlock"
    [.hptr 12 [], .hslice 13 [] 2 18 18, .hslice 13 [] 2 18 18] (cStIn n))
    == cWant (cStIn n) 13 (cResIn n) && (cWant (cStIn n) 13 (cResIn n)).isSome
-- Partial overlap, both ways round, in the one cell: `dst` at offset 3 and `src` at
-- offset 2, then `dst` at offset 2 and `src` at offset 3. The block written is the
-- cipher of the bytes the source held before the call.
#guard [16, 24, 32].all fun n =>
  cOut (cStIn n) (invoke aesProg (callWith aesProg 3) "encryptBlock"
    [.hptr 12 [], .hslice 13 [] 3 17 17, .hslice 13 [] 2 18 18] (cStIn n))
    == cWant (cStIn n) 13
      (cDst.take 3 ++ encRef (cNr n) (cKs n) ((cDst.drop 2).take 18) ++ cDst.drop (3 + 16)) &&
  (cWant (cStIn n) 13
      (cDst.take 3 ++ encRef (cNr n) (cKs n) ((cDst.drop 2).take 18) ++ cDst.drop (3 + 16))).isSome &&
  cOut (cStIn n) (invoke aesProg (callWith aesProg 3) "encryptBlock"
    [.hptr 12 [], .hslice 13 [] 2 18 18, .hslice 13 [] 3 17 17] (cStIn n))
    == cWant (cStIn n) 13
      (cDst.take 2 ++ encRef (cNr n) (cKs n) ((cDst.drop 3).take 17) ++ cDst.drop (2 + 16)) &&
  (cWant (cStIn n) 13
      (cDst.take 2 ++ encRef (cNr n) (cKs n) ((cDst.drop 3).take 17) ++ cDst.drop (2 + 16))).isSome

/-- The block inside a larger struct, at the path `[.fld "cipher"]` of cell 13. -/
private def cStS (n : Nat) : State :=
  { cSt n with heap := (cSt n).heap ++
      [.strct [("x", .i64 5), ("cipher", blockOf (bxValue (cNr n) (cKs n) (cDec n)))],
       byteCell cDst, byteCell cSrc] }
#guard [16, 24, 32].all fun n =>
  cTabOK (cStS n) && readPath (.arr (cStS n).heap) [.idx 13, .fld "cipher"]
    == some (blockOf (bxValue (cNr n) (cKs n) (cDec n))) &&
  cOut (cStS n) (invoke aesProg (callWith aesProg 3) "encryptBlock"
    [.hptr 13 [.fld "cipher"], .hslice 14 [] 2 18 18, .hslice 15 [] 1 18 18] (cStS n))
    == cWant (cStS n) 14 (cRes n) && (cWant (cStS n) 14 (cRes n)).isSome

/-- A hand-built block whose round count is 1 (cell 13). -/
private def cSt1 : State :=
  { cSt 16 with heap := (cSt 16).heap ++
      [blockOf (bxValue 1 (cKs 16) (cDec 16)), byteCell cDst, byteCell cSrc] }
#guard cTabOK cSt1 && readPath (.arr cSt1.heap) [.idx 13] == some (blockOf (bxValue 1 (cKs 16) (cDec 16)))
-- With one round Go's last round reads `t0`–`t3`, still zero: the result is NOT
-- `encRef 1`, it is the last round of the zero state, whatever the source.
#guard cOut cSt1 (invoke aesProg (callWith aesProg 3) "encryptBlock"
    [.hptr 13 [], .hslice 14 [] 2 18 18, .hslice 15 [] 1 18 18] cSt1)
    == cWant cSt1 14 (cDst.take 2 ++ storeSt (encLastRef (keyAt (cKs 16) 4) ⟨0, 0, 0, 0⟩)
      ++ cDst.drop 18)
  && (cWant cSt1 14 (cDst.take 2 ++ storeSt (encLastRef (keyAt (cKs 16) 4) ⟨0, 0, 0, 0⟩)
      ++ cDst.drop 18)).isSome
#guard cOut cSt1 (invoke aesProg (callWith aesProg 3) "encryptBlock"
    [.hptr 13 [], .hslice 14 [] 2 18 18, .hslice 15 [] 1 18 18] cSt1)
    != cWant cSt1 14 (cDst.take 2 ++ encRef 1 (cKs 16) cBs ++ cDst.drop 18)
#guard cOut cSt1 (invoke aesProg (callWith aesProg 2) "encryptBlockGeneric"
    [.hptr 13 bxQ, .hslice 14 [] 2 18 18, .hslice 15 [] 1 18 18] cSt1)
    != cWant cSt1 14 (cDst.take 2 ++ encRef 1 (cKs 16) cBs ++ cDst.drop 18)
#guard cOut cSt1 (invoke aesProg (callWith aesProg 2) "encryptBlockGeneric"
    [.hptr 13 bxQ, .hslice 14 [] 2 18 18, .hslice 15 [] 1 18 18] cSt1)
    == cWant cSt1 14 (cDst.take 2 ++ storeSt (encLastRef (keyAt (cKs 16) 4) ⟨0, 0, 0, 0⟩)
      ++ cDst.drop 18)
  && (cWant cSt1 14 (cDst.take 2 ++ storeSt (encLastRef (keyAt (cKs 16) 4) ⟨0, 0, 0, 0⟩)
      ++ cDst.drop 18)).isSome

/-- Fifteen-byte slices: the source of fifteen bytes, then the destination. -/
private def cErr : Except GoPanic (Option GoValue × State) → Bool
  | .error .typeError => true
  | _ => false
#guard cErr (invoke aesProg (callWith aesProg 3) "encryptBlock"
    [.hptr 12 [], .hslice 13 [] 2 18 18, .hslice 14 [] 1 15 15] (cSt2 16))
#guard cErr (invoke aesProg (callWith aesProg 3) "encryptBlock"
    [.hptr 12 [], .hslice 13 [] 2 15 15, .hslice 14 [] 1 18 18] (cSt2 16))
#guard cErr (invoke aesProg (callWith aesProg 2) "encryptBlockGeneric"
    [.hptr 12 bxQ, .hslice 13 [] 2 15 18, .hslice 14 [] 1 18 18] (cSt2 16))

#guard cErr (invoke aesProg (callWith aesProg 2) "encryptBlockGeneric"
    [.hptr 12 bxQ, .hslice 13 [] 2 18 18, .hslice 14 [] 1 15 15] (cSt2 16))
#guard [16, 24, 32].all fun n =>
  cErr (invoke aesProg (callWith aesProg 4) "EncryptBlockInternal"
    [.hptr 12 [], .hslice 13 [] 2 18 18, .hslice 14 [] 1 0 0] (cSt2 n)) &&
  cErr (invoke aesProg (callWith aesProg 4) "EncryptBlockInternal"
    [.hptr 12 [], .hslice 13 [] 2 15 18, .hslice 14 [] 1 18 18] (cSt2 n))
-- After a call the tables and the block are still in place, as `encryptBlock_frame` says.
#guard [16, 24, 32].all fun n =>
  match invoke aesProg (callWith aesProg 3) "encryptBlock" (cArgs2 (.hptr 12 [])) (cSt2 n) with
  | .ok (_, st') => cTabOK st' && readPath (.arr st'.heap) [.idx 12] == readPath (.arr (cSt2 n).heap) [.idx 12]
  | _ => false

/-! ## The theorems -/

/-- **`encryptBlockGeneric` is `encRef`.** From any state holding the tables,
    with `c` pointing at an expanded block of `2 ≤ Nr ≤ 14` rounds, `src` a
    slice of at least sixteen bytes `bs` and `dst` one of at least sixteen
    bytes of the array `ds`, the call returns nothing and changes only the
    destination's sixteen bytes at `offd`, to `encRef Nr ks bs`. -/
theorem encryptBlockGeneric_eq (m : Nat) (st : State) (cb : Nat) (q : List Step) (Nr : Nat)
    (ks dec : List UInt32) (cs : Nat) (qs : List Step) (offs lens caps : Nat) (bs : List UInt8)
    (cd : Nat) (qd : List Step) (offd lend capd : Nat) (ds : List UInt8)
    (hT : TablesOK st.heap st.globals) (hNr : 2 ≤ Nr) (hNr' : Nr ≤ 14) (hks : ks.length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (bxValue Nr ks dec))
    (hsrc : readRange st cs qs offs lens = some (bs.map .u8)) (hls : 16 ≤ lens) (hcs : 16 ≤ caps)
    (hdst : readPath (.arr st.heap) (.idx cd :: qd) = some (.arr (ds.map .u8)))
    (hld : 16 ≤ lend) (hcd : 16 ≤ capd) (hod : offd + lend ≤ ds.length) :
    ∃ heap', modP (.arr st.heap) (.idx cd :: qd)
        (fun _ => some (.arr ((ds.take offd ++ encRef Nr ks bs ++ ds.drop (offd + 16)).map .u8)))
        = some (.arr heap') ∧
      invoke aesProg (callWith aesProg (m + 1)) "encryptBlockGeneric"
          [.hptr cb q, .hslice cd qd offd lend capd, .hslice cs qs offs lens caps] st
        = .ok (none, { st with heap := heap' }) := by
  obtain ⟨e', hp', hm, ht⟩ := encTail_eq m defaultLoopFuel st.store (st.frames ++ [st.env])
    st.heap st.globals (encRounds ks (Nr - 1) (xor4 (loadSt bs) (keyAt ks 0))) (loadSt bs)
    (bs.getD 15 0) cb q Nr ks dec cd qd offd lend capd ds (.hslice cs qs offs lens caps) hT hks
    hNr' hb hdst hld hcd hod
  refine ⟨hp', hm, ?_⟩
  have hsrc0 : readRange (mkSt [] st.store (st.frames ++ [st.env]) st.heap st.globals) cs qs offs
      lens = some (bs.map .u8) := (readRange_of_heap_eq _ st rfl cs qs offs lens).trans hsrc
  refine invoke_S aesProg (callWith aesProg (m + 1)) "encryptBlockGeneric" _
    [.hptr cb q, .hslice cd qd offd lend capd, .hslice cs qs offs lens caps] st none
    [("c", .hptr cb q), ("dst", .hslice cd qd offd lend capd), ("src", .hslice cs qs offs lens caps)]
    e' hp' lookup_encryptBlockGeneric encryptBlockGeneric_distinct rfl ?_
  apply evalStmts_of_fallthrough
  rw [encBody, List.append_assoc, List.append_assoc,
    evalStmtList_append_fuel _ _ _ _ _ _ (encPre_eq m defaultLoopFuel st.store
      (st.frames ++ [st.env]) st.heap st.globals cb q Nr ks dec cs qs offs lens caps bs
      (.hslice cd qd offd lend capd) hks hb hsrc0 hls hcs),
    List.singleton_append,
    evalStmtList_cons _ _ _ _ _ _ (encLoop_eq _ _ st.store (st.frames ++ [st.env]) st.heap
      st.globals _ _ _ _ cb q Nr ks dec _ _ hT hks hNr hNr' hb)]
  exact ht

/-- **`encryptBlock` is `encRef`**, on a `Block` holding the expanded block. -/
theorem encryptBlock_eq (m : Nat) (st : State) (cb : Nat) (q : List Step) (Nr : Nat)
    (ks dec : List UInt32) (cs : Nat) (qs : List Step) (offs lens caps : Nat) (bs : List UInt8)
    (cd : Nat) (qd : List Step) (offd lend capd : Nat) (ds : List UInt8)
    (hT : TablesOK st.heap st.globals) (hNr : 2 ≤ Nr) (hNr' : Nr ≤ 14) (hks : ks.length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (blockOf (bxValue Nr ks dec)))
    (hsrc : readRange st cs qs offs lens = some (bs.map .u8)) (hls : 16 ≤ lens) (hcs : 16 ≤ caps)
    (hdst : readPath (.arr st.heap) (.idx cd :: qd) = some (.arr (ds.map .u8)))
    (hld : 16 ≤ lend) (hcd : 16 ≤ capd) (hod : offd + lend ≤ ds.length) :
    ∃ heap', modP (.arr st.heap) (.idx cd :: qd)
        (fun _ => some (.arr ((ds.take offd ++ encRef Nr ks bs ++ ds.drop (offd + 16)).map .u8)))
        = some (.arr heap') ∧
      invoke aesProg (callWith aesProg (m + 2)) "encryptBlock"
          [.hptr cb q, .hslice cd qd offd lend capd, .hslice cs qs offs lens caps] st
        = .ok (none, { st with heap := heap' }) := by
  have hb' : readPath (.arr st.heap) (.idx cb :: (q ++ [Step.fld "block", Step.fld "blockExpanded"]))
      = some (bxValue Nr ks dec) := by
    rw [readPath_cell_append _ _ _ _ _ hb]
    simp [blockOf, readPath, List.lookup]
  let env : List (String × GoValue) :=
    [("c", .hptr cb q), ("dst", .hslice cd qd offd lend capd), ("src", .hslice cs qs offs lens caps)]
  obtain ⟨hp', hm, hinv⟩ := encryptBlockGeneric_eq m
    (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals) cb
    (q ++ [Step.fld "block", Step.fld "blockExpanded"]) Nr ks dec cs qs offs lens caps bs cd qd offd
    lend capd ds hT hNr hNr' hks hb' ((readRange_of_heap_eq _ st rfl cs qs offs lens).trans hsrc)
    hls hcs hdst hld hcd hod
  refine ⟨hp', hm, ?_⟩
  refine invoke_S aesProg (callWith aesProg (m + 2)) "encryptBlock" _
    [.hptr cb q, .hslice cd qd offd lend capd, .hslice cs qs offs lens caps] st none env env hp'
    lookup_encryptBlock encryptBlock_distinct rfl ?_
  apply evalStmts_of_fallthrough
  unfold encryptBlockBody
  have ha : evalExpr (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals)
      (.addr (.fld (.fld (.deref (.var "c")) "block") "blockExpanded"))
      = some (.hptr cb (q ++ [.fld "block", .fld "blockExpanded"])) :=
    evalExpr_addr_fld2_at _ "c" "block" "blockExpanded" cb q _ _ (bxValue Nr ks dec) rfl hb rfl rfl
  refine (evalStmtList_cons _ _ _ _ _ _ (call_S "encryptBlockGeneric" _
    [.hptr cb (q ++ [.fld "block", .fld "blockExpanded"]), .hslice cd qd offd lend capd,
      .hslice cs qs offs lens caps] none hp' _ _ ?_ (by exact hinv))).trans ?_
  · simp only [evalArgs, ha]
    simp [evalExpr, mkSt, env, List.lookup]
  · simp only [evalStmtList]

/-- **`EncryptBlockInternal` is `encRef`**: it calls `encryptBlock`. -/
theorem encryptBlockInternal_eq (m : Nat) (st : State) (cb : Nat) (q : List Step) (Nr : Nat)
    (ks dec : List UInt32) (cs : Nat) (qs : List Step) (offs lens caps : Nat) (bs : List UInt8)
    (cd : Nat) (qd : List Step) (offd lend capd : Nat) (ds : List UInt8)
    (hT : TablesOK st.heap st.globals) (hNr : 2 ≤ Nr) (hNr' : Nr ≤ 14) (hks : ks.length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (blockOf (bxValue Nr ks dec)))
    (hsrc : readRange st cs qs offs lens = some (bs.map .u8)) (hls : 16 ≤ lens) (hcs : 16 ≤ caps)
    (hdst : readPath (.arr st.heap) (.idx cd :: qd) = some (.arr (ds.map .u8)))
    (hld : 16 ≤ lend) (hcd : 16 ≤ capd) (hod : offd + lend ≤ ds.length) :
    ∃ heap', modP (.arr st.heap) (.idx cd :: qd)
        (fun _ => some (.arr ((ds.take offd ++ encRef Nr ks bs ++ ds.drop (offd + 16)).map .u8)))
        = some (.arr heap') ∧
      invoke aesProg (callWith aesProg (m + 3)) "EncryptBlockInternal"
          [.hptr cb q, .hslice cd qd offd lend capd, .hslice cs qs offs lens caps] st
        = .ok (none, { st with heap := heap' }) := by
  let env : List (String × GoValue) :=
    [("c", .hptr cb q), ("dst", .hslice cd qd offd lend capd), ("src", .hslice cs qs offs lens caps)]
  obtain ⟨hp', hm, hinv⟩ := encryptBlock_eq m
    (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals) cb q Nr ks dec cs qs offs lens
    caps bs cd qd offd lend capd ds hT hNr hNr' hks hb
    ((readRange_of_heap_eq _ st rfl cs qs offs lens).trans hsrc) hls hcs hdst hld hcd hod
  refine ⟨hp', hm, ?_⟩
  refine invoke_S aesProg (callWith aesProg (m + 3)) "EncryptBlockInternal" _
    [.hptr cb q, .hslice cd qd offd lend capd, .hslice cs qs offs lens caps] st none env env hp'
    lookup_encryptBlockInternal encryptBlockInternal_distinct rfl ?_
  apply evalStmts_of_fallthrough
  unfold internalBody
  refine (evalStmtList_cons _ _ _ _ _ _ (call_S "encryptBlock" _
    [.hptr cb q, .hslice cd qd offd lend capd, .hslice cs qs offs lens caps] none hp' _ _ ?_
    (by exact hinv))).trans ?_
  · simp [evalArgs, evalExpr, mkSt, env, List.lookup]
  · simp only [evalStmtList]

/-- **`encryptBlock` is FIPS 197's `Cipher`**, for an `enc` array holding the
    packed words `w` of a schedule (then any padding). -/
theorem encryptBlock_cipher (m : Nat) (st : State) (cb : Nat) (q : List Step) (Nr : Nat)
    (w : List Spec.AES.Word) (pad dec : List UInt32) (cs : Nat) (qs : List Step)
    (offs lens caps : Nat) (bs : List UInt8) (cd : Nat) (qd : List Step) (offd lend capd : Nat)
    (ds : List UInt8) (hT : TablesOK st.heap st.globals) (hNr : 2 ≤ Nr) (hNr' : Nr ≤ 14)
    (hw : w.length = 4 * (Nr + 1)) (hks : (w.map packW ++ pad).length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (blockOf (bxValue Nr (w.map packW ++ pad) dec)))
    (hsrc : readRange st cs qs offs lens = some (bs.map .u8)) (hls : 16 ≤ lens) (hcs : 16 ≤ caps)
    (hdst : readPath (.arr st.heap) (.idx cd :: qd) = some (.arr (ds.map .u8)))
    (hld : 16 ≤ lend) (hcd : 16 ≤ capd) (hod : offd + lend ≤ ds.length) :
    ∃ heap', modP (.arr st.heap) (.idx cd :: qd)
        (fun _ => some (.arr ((ds.take offd ++ Spec.AES.cipher Nr w bs ++ ds.drop (offd + 16)).map
          .u8))) = some (.arr heap') ∧
      invoke aesProg (callWith aesProg (m + 2)) "encryptBlock"
          [.hptr cb q, .hslice cd qd offd lend capd, .hslice cs qs offs lens caps] st
        = .ok (none, { st with heap := heap' }) := by
  rw [← encRef_spec Nr w pad bs hw]
  exact encryptBlock_eq m st cb q Nr (w.map packW ++ pad) dec cs qs offs lens caps bs cd qd offd
    lend capd ds hT hNr hNr' hks hb hsrc hls hcs hdst hld hcd hod


/-- `EncryptBlockInternal` is FIPS 197's `Cipher`, as `encryptBlock_cipher`. -/
theorem encryptBlockInternal_cipher (m : Nat) (st : State) (cb : Nat) (q : List Step) (Nr : Nat)
    (w : List Spec.AES.Word) (pad dec : List UInt32) (cs : Nat) (qs : List Step)
    (offs lens caps : Nat) (bs : List UInt8) (cd : Nat) (qd : List Step) (offd lend capd : Nat)
    (ds : List UInt8) (hT : TablesOK st.heap st.globals) (hNr : 2 ≤ Nr) (hNr' : Nr ≤ 14)
    (hw : w.length = 4 * (Nr + 1)) (hks : (w.map packW ++ pad).length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (blockOf (bxValue Nr (w.map packW ++ pad) dec)))
    (hsrc : readRange st cs qs offs lens = some (bs.map .u8)) (hls : 16 ≤ lens) (hcs : 16 ≤ caps)
    (hdst : readPath (.arr st.heap) (.idx cd :: qd) = some (.arr (ds.map .u8)))
    (hld : 16 ≤ lend) (hcd : 16 ≤ capd) (hod : offd + lend ≤ ds.length) :
    ∃ heap', modP (.arr st.heap) (.idx cd :: qd)
        (fun _ => some (.arr ((ds.take offd ++ Spec.AES.cipher Nr w bs ++ ds.drop (offd + 16)).map
          .u8))) = some (.arr heap') ∧
      invoke aesProg (callWith aesProg (m + 3)) "EncryptBlockInternal"
          [.hptr cb q, .hslice cd qd offd lend capd, .hslice cs qs offs lens caps] st
        = .ok (none, { st with heap := heap' }) := by
  rw [← encRef_spec Nr w pad bs hw]
  exact encryptBlockInternal_eq m st cb q Nr (w.map packW ++ pad) dec cs qs offs lens caps bs cd
    qd offd lend capd ds hT hNr hNr' hks hb hsrc hls hcs hdst hld hcd hod

/-! ## What the call leaves for the next one

  The heap after a call is the `modP` of the destination's cell. When that
  cell is not a table (`11 ≤ cd`) the tables are still in place, and every
  other cell, the block's among them, reads as before. -/

/-- After a write to cell `cd` the tables survive if `11 ≤ cd`, and any other
    cell (the block's, when `cb ≠ cd`) reads as before. -/
theorem encryptBlock_frame (hp hp' : List GoValue) (g : List (String × Nat)) (cd : Nat)
    (qd : List Step) (v : GoValue)
    (hm : modP (.arr hp) (.idx cd :: qd) (fun _ => some v) = some (.arr hp')) :
    (TablesOK hp g → 11 ≤ cd → TablesOK hp' g) ∧
      (∀ (cb : Nat) (q : List Step), cb ≠ cd →
        readPath (.arr hp') (.idx cb :: q) = readPath (.arr hp) (.idx cb :: q)) := by
  obtain ⟨-, hc, ht⟩ := modP_block_after hp hp' cd qd v hm
  refine ⟨fun hT h11 => hT.of_take (ht 11 h11), fun cb q hne => ?_⟩
  simp only [readPath, hc cb hne]

/-! ## The bounds stops

  `encryptBlockGeneric` reads `src[15]` before anything else touches the
  source, and `dst[15]` after the last round, before the first store. A
  slice shorter than sixteen bytes stops there with Go's index panic, which
  the evaluator reports as `.typeError`; an error carries no state, so
  nothing reaches the caller's heap. -/

/-- A body whose statements stop abnormally stops `evalStmts` the same way. -/
theorem evalStmts_error (st : State) (ss : List GoStmt) (calls : Calls) (fuel : Nat) (e : GoPanic)
    (h : evalStmtList st ss calls fuel = .error e) : evalStmts st ss calls fuel = .error e := by
  simp [evalStmts, h, bind, Except.bind]

/-- A statement that stops abnormally stops the list. -/
theorem evalStmtList_cons_error (st : State) (s : GoStmt) (rest : List GoStmt) (calls : Calls)
    (fuel : Nat) (e : GoPanic) (h : evalStmt st s calls fuel = .error e) :
    evalStmtList st (s :: rest) calls fuel = .error e := by
  simp [evalStmtList, h, bind, Except.bind]

/-- A call statement whose callee stops abnormally stops the same way. -/
theorem evalStmt_call_error (st : State) (f : String) (args : List GoExpr) (vs : List GoValue)
    (calls : Calls) (fuel : Nat) (e : GoPanic) (ha : evalArgs st args = some vs)
    (hc : calls f vs st = .error e) : evalStmt st (.call f args) calls fuel = .error e := by
  simp [evalStmt, ha, reqVal, hc, bind, Except.bind]

/-- **A source shorter than sixteen bytes**: `encryptBlockGeneric` stops at
    `_ = src[15]`, before any round. -/
theorem encryptBlockGeneric_short_src (m : Nat) (st : State) (cb : Nat) (q : List Step)
    (Nr : Nat) (ks dec : List UInt32) (cs : Nat) (qs : List Step) (offs lens caps : Nat)
    (vd : GoValue) (hks : ks.length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (bxValue Nr ks dec)) (hls : lens < 16) :
    invoke aesProg (callWith aesProg (m + 1)) "encryptBlockGeneric"
        [.hptr cb q, vd, .hslice cs qs offs lens caps] st = .error .typeError := by
  refine Go.Gate.Sha512Put.invoke_error aesProg (callWith aesProg (m + 1)) "encryptBlockGeneric" _ _ st
    [("c", .hptr cb q), ("dst", vd), ("src", .hslice cs qs offs lens caps)] _
    lookup_encryptBlockGeneric encryptBlockGeneric_distinct rfl ?_
  show evalStmts (mkSt [("c", .hptr cb q), ("dst", vd), ("src", .hslice cs qs offs lens caps)]
    st.store (st.frames ++ [st.env]) st.heap st.globals) encBody (callWith aesProg (m + 1))
    = .error .typeError
  apply evalStmts_error
  rw [encBody, List.append_assoc, List.append_assoc]
  unfold encPre
  simp only [List.cons_append]
  refine (evalStmtList_cons _ _ _ _ _ _ (call_S "checkGenericIsExpected" [] [] none st.heap _ _ rfl
    (by exact checkGeneric_call m _))).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ _ (define_val_S "xk" _
    (.hslice cb (q ++ [.fld "enc"]) 0 60 60) _ _
    (by exact rd_bx_slice_enc _ cb q Nr ks dec hks rfl hb) rfl)).trans ?_
  apply evalStmtList_cons_error
  simp [evalStmt, evalRhs, evalExpr, mkSt, List.lookup, natOperand, litLike, sliceElemLoc,
    show ¬ 15 < lens by omega, reqVal, bind, Except.bind]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The last round of `encryptBlockGeneric` and the final key over a free
    state (as `encTail_free`), with a destination slice shorter than sixteen
    bytes: the bounds check `_ = dst[15]` stops it before the first store. -/
theorem encTail_short_free (m fuel : Nat) (sto : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (k : Nat) (hk : k + 3 < 60)
    (s0 s1 s2 s3 t0 t1 t2 t3 : UInt32) (w2 w3 w4 : GoValue) (tail : List (String × GoValue))
    (S : List UInt8) (hS : S.length = 256)
    (hgS : g.lookup "sbox0" = some 1) (hcS : nth? hp 1 = some (.arr (S.map .u8)))
    (ws : List UInt32) (hws : ws.length = 60) (cb : Nat) (q : List Step)
    (hxk : tail.lookup "xk" = some (.hslice cb q 0 60 60))
    (hr : ∀ e, readRange (mkSt e sto fs hp g) cb q 0 60 = some (ws.map .u32))
    (cd : Nat) (qd : List Step) (offd lend capd : Nat)
    (hdl : tail.lookup "dst" = some (.hslice cd qd offd lend capd)) (hld : lend < 16) :
    evalStmtList (mkSt (rEnv s0 s1 s2 s3 t0 t1 t2 t3 (Int64.ofNat k) w2 w3 w4 tail) sto fs hp g)
        (encLast ++ encPost) (callWith aesProg (m + 1)) fuel = .error .typeError := by
  have hlast : evalStmtList (mkSt (rEnv (s0) (s1) (s2) (s3) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail) sto fs hp g) encLast (callWith aesProg (m + 1)) fuel
      = .ok (mkSt (("%t68", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t67", .hptr 1 []) :: ("%t66", .u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) :: ("%t65", .hptr 1 []) :: ("%t64", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t63", .hptr 1 []) :: ("%t62", .u8 (S.getD ((t3) >>> 24).toNat 0)) :: ("%t61", .hptr 1 []) :: ("%t60", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t59", .hptr 1 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 1 []) :: ("%t56", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 1 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 1 []) :: ("%t52", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t51", .hptr 1 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 1 []) :: ("%t48", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 1 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 1 []) :: ("%t44", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t43", .hptr 1 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 1 []) :: ("%t40", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 1 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 1 []) :: rEnv (u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail) sto fs hp g, .fallthrough) := by
    unfold encLast
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t37" "sbox0" 1 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t38" _ (.u8 (S.getD ((t0) >>> 24).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t37" 1 S hS _ _ (shr24_lt _) rfl hcS (rd_idx_shr24 _ "t0" _ rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t39" "sbox0" 1 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t40" _ (.u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t39" 1 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and_shr _ "t1" _ 16 (by omega) rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t41" "sbox0" 1 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t42" _ (.u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t41" 1 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and_shr _ "t2" _ 8 (by omega) rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t43" "sbox0" 1 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t44" _ (.u8 (S.getD ((t3) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t43" 1 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and _ "t3" _ rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (assign_S "s0" _ (.u32 (u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)))
      (("%t44", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t43", .hptr 1 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 1 []) :: ("%t40", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 1 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 1 []) :: rEnv (u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) (s1) (s2) (s3) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail)
      _ fuel (by exact rd_bytes_word _ "%t38" "%t40" "%t42" "%t44" _ _ _ _ rfl rfl rfl rfl) rfl (by simp [rEnv, envSet, sameKind]))).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t45" "sbox0" 1 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t46" _ (.u8 (S.getD ((t1) >>> 24).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t45" 1 S hS _ _ (shr24_lt _) rfl hcS (rd_idx_shr24 _ "t1" _ rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t47" "sbox0" 1 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t48" _ (.u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t47" 1 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and_shr _ "t2" _ 16 (by omega) rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t49" "sbox0" 1 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t50" _ (.u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t49" 1 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and_shr _ "t3" _ 8 (by omega) rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t51" "sbox0" 1 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t52" _ (.u8 (S.getD ((t0) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t51" 1 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and _ "t0" _ rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (assign_S "s1" _ (.u32 (u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)))
      (("%t52", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t51", .hptr 1 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 1 []) :: ("%t48", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 1 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 1 []) :: ("%t44", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t43", .hptr 1 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 1 []) :: ("%t40", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 1 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 1 []) :: rEnv (u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) (s2) (s3) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail)
      _ fuel (by exact rd_bytes_word _ "%t46" "%t48" "%t50" "%t52" _ _ _ _ rfl rfl rfl rfl) rfl (by simp [rEnv, envSet, sameKind]))).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t53" "sbox0" 1 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t54" _ (.u8 (S.getD ((t2) >>> 24).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t53" 1 S hS _ _ (shr24_lt _) rfl hcS (rd_idx_shr24 _ "t2" _ rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t55" "sbox0" 1 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t56" _ (.u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t55" 1 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and_shr _ "t3" _ 16 (by omega) rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t57" "sbox0" 1 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t58" _ (.u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t57" 1 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and_shr _ "t0" _ 8 (by omega) rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t59" "sbox0" 1 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t60" _ (.u8 (S.getD ((t1) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t59" 1 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and _ "t1" _ rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (assign_S "s2" _ (.u32 (u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)))
      (("%t60", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t59", .hptr 1 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 1 []) :: ("%t56", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 1 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 1 []) :: ("%t52", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t51", .hptr 1 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 1 []) :: ("%t48", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 1 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 1 []) :: ("%t44", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t43", .hptr 1 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 1 []) :: ("%t40", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 1 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 1 []) :: rEnv (u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) (s3) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail)
      _ fuel (by exact rd_bytes_word _ "%t54" "%t56" "%t58" "%t60" _ _ _ _ rfl rfl rfl rfl) rfl (by simp [rEnv, envSet, sameKind]))).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t61" "sbox0" 1 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t62" _ (.u8 (S.getD ((t3) >>> 24).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t61" 1 S hS _ _ (shr24_lt _) rfl hcS (rd_idx_shr24 _ "t3" _ rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t63" "sbox0" 1 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t64" _ (.u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t63" 1 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and_shr _ "t0" _ 16 (by omega) rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t65" "sbox0" 1 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t66" _ (.u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t65" 1 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and_shr _ "t1" _ 8 (by omega) rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t67" "sbox0" 1 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t68" _ (.u8 (S.getD ((t2) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t67" 1 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and _ "t2" _ rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (assign_S "s3" _ (.u32 (u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)))
      (("%t68", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t67", .hptr 1 []) :: ("%t66", .u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) :: ("%t65", .hptr 1 []) :: ("%t64", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t63", .hptr 1 []) :: ("%t62", .u8 (S.getD ((t3) >>> 24).toNat 0)) :: ("%t61", .hptr 1 []) :: ("%t60", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t59", .hptr 1 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 1 []) :: ("%t56", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 1 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 1 []) :: ("%t52", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t51", .hptr 1 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 1 []) :: ("%t48", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 1 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 1 []) :: ("%t44", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t43", .hptr 1 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 1 []) :: ("%t40", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 1 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 1 []) :: rEnv (u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail)
      _ fuel (by exact rd_bytes_word _ "%t62" "%t64" "%t66" "%t68" _ _ _ _ rfl rfl rfl rfl) rfl (by simp [rEnv, envSet, sameKind]))).trans ?_
    simp only [evalStmtList]
  rw [evalStmtList_append_fuel _ _ _ _ _ fuel hlast]
  refine (evalStmtList_cons _ _ _ _ _ fuel (compound_S .xor "s0" (.index (.var "xk") (.bin .add (.var "k") (.lit 0))) (.u32 ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0))
    (("%t68", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t67", .hptr 1 []) :: ("%t66", .u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) :: ("%t65", .hptr 1 []) :: ("%t64", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t63", .hptr 1 []) :: ("%t62", .u8 (S.getD ((t3) >>> 24).toNat 0)) :: ("%t61", .hptr 1 []) :: ("%t60", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t59", .hptr 1 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 1 []) :: ("%t56", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 1 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 1 []) :: ("%t52", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t51", .hptr 1 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 1 []) :: ("%t48", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 1 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 1 []) :: ("%t44", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t43", .hptr 1 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 1 []) :: ("%t40", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 1 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 1 []) :: rEnv ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0) (u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail)
    _ fuel (by exact (rd_xor _ _ _ _ _ rfl rfl rfl (rd_xk _ cb q ws hws k 0 (by omega) (by simp [mkSt, rEnv, List.lookup, hxk]) (hr _) rfl))) (by simp [rEnv, envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (compound_S .xor "s1" (.index (.var "xk") (.bin .add (.var "k") (.lit 1))) (.u32 ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0))
    (("%t68", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t67", .hptr 1 []) :: ("%t66", .u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) :: ("%t65", .hptr 1 []) :: ("%t64", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t63", .hptr 1 []) :: ("%t62", .u8 (S.getD ((t3) >>> 24).toNat 0)) :: ("%t61", .hptr 1 []) :: ("%t60", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t59", .hptr 1 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 1 []) :: ("%t56", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 1 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 1 []) :: ("%t52", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t51", .hptr 1 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 1 []) :: ("%t48", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 1 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 1 []) :: ("%t44", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t43", .hptr 1 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 1 []) :: ("%t40", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 1 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 1 []) :: rEnv ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0) ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0) (u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail)
    _ fuel (by exact (rd_xor _ _ _ _ _ rfl rfl rfl (rd_xk _ cb q ws hws k 1 (by omega) (by simp [mkSt, rEnv, List.lookup, hxk]) (hr _) rfl))) (by simp [rEnv, envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (compound_S .xor "s2" (.index (.var "xk") (.bin .add (.var "k") (.lit 2))) (.u32 ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0))
    (("%t68", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t67", .hptr 1 []) :: ("%t66", .u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) :: ("%t65", .hptr 1 []) :: ("%t64", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t63", .hptr 1 []) :: ("%t62", .u8 (S.getD ((t3) >>> 24).toNat 0)) :: ("%t61", .hptr 1 []) :: ("%t60", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t59", .hptr 1 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 1 []) :: ("%t56", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 1 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 1 []) :: ("%t52", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t51", .hptr 1 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 1 []) :: ("%t48", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 1 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 1 []) :: ("%t44", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t43", .hptr 1 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 1 []) :: ("%t40", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 1 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 1 []) :: rEnv ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0) ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0) ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0) (u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail)
    _ fuel (by exact (rd_xor _ _ _ _ _ rfl rfl rfl (rd_xk _ cb q ws hws k 2 (by omega) (by simp [mkSt, rEnv, List.lookup, hxk]) (hr _) rfl))) (by simp [rEnv, envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (compound_S .xor "s3" (.index (.var "xk") (.bin .add (.var "k") (.lit 3))) (.u32 ((u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 3) 0))
    (("%t68", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t67", .hptr 1 []) :: ("%t66", .u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) :: ("%t65", .hptr 1 []) :: ("%t64", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t63", .hptr 1 []) :: ("%t62", .u8 (S.getD ((t3) >>> 24).toNat 0)) :: ("%t61", .hptr 1 []) :: ("%t60", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t59", .hptr 1 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 1 []) :: ("%t56", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 1 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 1 []) :: ("%t52", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t51", .hptr 1 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 1 []) :: ("%t48", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 1 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 1 []) :: ("%t44", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t43", .hptr 1 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 1 []) :: ("%t40", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 1 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 1 []) :: rEnv ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0) ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0) ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0) ((u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 3) 0) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail)
    _ fuel (by exact (rd_xor _ _ _ _ _ rfl rfl rfl (rd_xk _ cb q ws hws k 3 (by omega) (by simp [mkSt, rEnv, List.lookup, hxk]) (hr _) rfl))) (by simp [rEnv, envSet, sameKind]))).trans ?_
  exact evalStmtList_cons_error _ _ _ _ _ _ (by simp [evalStmt, evalRhs, evalExpr, mkSt,
    rEnv, List.lookup, hdl, natOperand, litLike, sliceElemLoc, show ¬ 15 < lend by omega,
    reqVal, bind, Except.bind])

/-- The last part of `encryptBlockGeneric` with a destination shorter than
    sixteen bytes: it stops at `_ = dst[15]`. -/
theorem encTail_short (m fuel : Nat) (sto : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (s w : W4) (b15 : UInt8) (cb : Nat)
    (q : List Step) (Nr : Nat) (ks dec : List UInt32) (cd : Nat) (qd : List Step)
    (offd lend capd : Nat) (vs : GoValue) (hT : TablesOK hp g)
    (hks : ks.length = 60) (hNr : Nr ≤ 14)
    (hb : readPath (.arr hp) (.idx cb :: q) = some (bxValue Nr ks dec)) (hld : lend < 16) :
    evalStmtList (mkSt (cipherEnv s s (4 * Nr) w b15 (.hslice cb (q ++ [.fld "enc"]) 0 60 60)
        (.hptr cb q) (.hslice cd qd offd lend capd) vs) sto fs hp g) (encLast ++ encPost)
        (callWith aesProg (m + 1)) fuel = .error .typeError := by
  obtain ⟨hgS, hcS, -, -⟩ := tablesOK_sbox hT
  exact encTail_short_free m fuel sto fs hp g (4 * Nr) (by omega) s.s0 s.s1 s.s2 s.s3 s.s0 s.s1
    s.s2 s.s3 (.u32 w.s1) (.u32 w.s2) (.u32 w.s3) [("%t1", .u32 w.s0), ("%t0", .u8 b15),
      ("xk", .hslice cb (q ++ [Step.fld "enc"]) 0 60 60), ("c", .hptr cb q),
      ("dst", .hslice cd qd offd lend capd), ("src", vs)]
    sbox0L sbox0L_length hgS hcS ks hks cb (q ++ [Step.fld "enc"]) rfl
    (bx_enc_range sto fs hp g cb q Nr ks dec hks hb) cd qd offd lend capd rfl hld

/-- **A destination shorter than sixteen bytes**: `encryptBlockGeneric` runs
    every round, then stops at `_ = dst[15]`, before the first store. -/
theorem encryptBlockGeneric_short_dst (m : Nat) (st : State) (cb : Nat) (q : List Step)
    (Nr : Nat) (ks dec : List UInt32) (cs : Nat) (qs : List Step) (offs lens caps : Nat)
    (bs : List UInt8) (cd : Nat) (qd : List Step) (offd lend capd : Nat)
    (hT : TablesOK st.heap st.globals) (hNr : 2 ≤ Nr) (hNr' : Nr ≤ 14) (hks : ks.length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (bxValue Nr ks dec))
    (hsrc : readRange st cs qs offs lens = some (bs.map .u8)) (hls : 16 ≤ lens) (hcs : 16 ≤ caps)
    (hld : lend < 16) :
    invoke aesProg (callWith aesProg (m + 1)) "encryptBlockGeneric"
        [.hptr cb q, .hslice cd qd offd lend capd, .hslice cs qs offs lens caps] st
      = .error .typeError := by
  have hsrc0 : readRange (mkSt [] st.store (st.frames ++ [st.env]) st.heap st.globals) cs qs offs
      lens = some (bs.map .u8) := (readRange_of_heap_eq _ st rfl cs qs offs lens).trans hsrc
  refine Go.Gate.Sha512Put.invoke_error aesProg (callWith aesProg (m + 1)) "encryptBlockGeneric" _ _ st
    [("c", .hptr cb q), ("dst", .hslice cd qd offd lend capd), ("src", .hslice cs qs offs lens caps)]
    _ lookup_encryptBlockGeneric encryptBlockGeneric_distinct rfl ?_
  show evalStmts (mkSt [("c", .hptr cb q), ("dst", .hslice cd qd offd lend capd),
    ("src", .hslice cs qs offs lens caps)] st.store (st.frames ++ [st.env]) st.heap st.globals)
    encBody (callWith aesProg (m + 1)) = .error .typeError
  apply evalStmts_error
  rw [encBody, List.append_assoc, List.append_assoc,
    evalStmtList_append_fuel _ _ _ _ _ _ (encPre_eq m defaultLoopFuel st.store
      (st.frames ++ [st.env]) st.heap st.globals cb q Nr ks dec cs qs offs lens caps bs
      (.hslice cd qd offd lend capd) hks hb hsrc0 hls hcs),
    List.singleton_append,
    evalStmtList_cons _ _ _ _ _ _ (encLoop_eq _ _ st.store (st.frames ++ [st.env]) st.heap
      st.globals _ _ _ _ cb q Nr ks dec _ _ hT hks hNr hNr' hb)]
  exact encTail_short m defaultLoopFuel st.store (st.frames ++ [st.env]) st.heap st.globals _ _ _
    cb q Nr ks dec cd qd offd lend capd _ hT hks hNr' hb hld

/-- `encryptBlock` with a source shorter than sixteen bytes stops at `_ = src[15]`. -/
theorem encryptBlock_short_src (m : Nat) (st : State) (cb : Nat) (q : List Step) (Nr : Nat)
    (ks dec : List UInt32) (cs : Nat) (qs : List Step) (offs lens caps : Nat) (vd : GoValue)
    (hks : ks.length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (blockOf (bxValue Nr ks dec)))
    (hls : lens < 16) :
    invoke aesProg (callWith aesProg (m + 2)) "encryptBlock"
        [.hptr cb q, vd, .hslice cs qs offs lens caps] st = .error .typeError := by
  have hb' : readPath (.arr st.heap) (.idx cb :: (q ++ [Step.fld "block", Step.fld "blockExpanded"]))
      = some (bxValue Nr ks dec) := by
    rw [readPath_cell_append _ _ _ _ _ hb]
    simp [blockOf, readPath, List.lookup]
  let env : List (String × GoValue) := [("c", .hptr cb q), ("dst", vd), ("src", .hslice cs qs offs lens caps)]
  have hinv := encryptBlockGeneric_short_src m
    (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals) cb
    (q ++ [Step.fld "block", Step.fld "blockExpanded"]) Nr ks dec cs qs offs lens caps vd hks hb' hls
  refine Go.Gate.Sha512Put.invoke_error aesProg (callWith aesProg (m + 2)) "encryptBlock" _ _ st env _
    lookup_encryptBlock encryptBlock_distinct rfl ?_
  show evalStmts (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals) encryptBlockBody
    (callWith aesProg (m + 2)) = .error .typeError
  apply evalStmts_error
  unfold encryptBlockBody
  apply evalStmtList_cons_error
  have ha : evalExpr (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals)
      (.addr (.fld (.fld (.deref (.var "c")) "block") "blockExpanded"))
      = some (.hptr cb (q ++ [.fld "block", .fld "blockExpanded"])) :=
    evalExpr_addr_fld2_at _ "c" "block" "blockExpanded" cb q _ _ (bxValue Nr ks dec) rfl hb rfl rfl
  refine evalStmt_call_error _ "encryptBlockGeneric" _
    [.hptr cb (q ++ [.fld "block", .fld "blockExpanded"]), vd, .hslice cs qs offs lens caps] _ _ _
    ?_ (by exact hinv)
  simp only [evalArgs, ha]
  simp [evalExpr, mkSt, env, List.lookup]

/-- `encryptBlock` with a destination shorter than sixteen bytes stops at `_ = dst[15]`. -/
theorem encryptBlock_short_dst (m : Nat) (st : State) (cb : Nat) (q : List Step) (Nr : Nat)
    (ks dec : List UInt32) (cs : Nat) (qs : List Step) (offs lens caps : Nat) (bs : List UInt8)
    (cd : Nat) (qd : List Step) (offd lend capd : Nat)
    (hT : TablesOK st.heap st.globals) (hNr : 2 ≤ Nr) (hNr' : Nr ≤ 14) (hks : ks.length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (blockOf (bxValue Nr ks dec)))
    (hsrc : readRange st cs qs offs lens = some (bs.map .u8)) (hls : 16 ≤ lens) (hcs : 16 ≤ caps)
    (hld : lend < 16) :
    invoke aesProg (callWith aesProg (m + 2)) "encryptBlock"
        [.hptr cb q, .hslice cd qd offd lend capd, .hslice cs qs offs lens caps] st
      = .error .typeError := by
  have hb' : readPath (.arr st.heap) (.idx cb :: (q ++ [Step.fld "block", Step.fld "blockExpanded"]))
      = some (bxValue Nr ks dec) := by
    rw [readPath_cell_append _ _ _ _ _ hb]
    simp [blockOf, readPath, List.lookup]
  let env : List (String × GoValue) :=
    [("c", .hptr cb q), ("dst", .hslice cd qd offd lend capd), ("src", .hslice cs qs offs lens caps)]
  have hinv := encryptBlockGeneric_short_dst m
    (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals) cb
    (q ++ [Step.fld "block", Step.fld "blockExpanded"]) Nr ks dec cs qs offs lens caps bs cd qd offd
    lend capd hT hNr hNr' hks hb' ((readRange_of_heap_eq _ st rfl cs qs offs lens).trans hsrc)
    hls hcs hld
  refine Go.Gate.Sha512Put.invoke_error aesProg (callWith aesProg (m + 2)) "encryptBlock" _ _ st env _
    lookup_encryptBlock encryptBlock_distinct rfl ?_
  show evalStmts (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals) encryptBlockBody
    (callWith aesProg (m + 2)) = .error .typeError
  apply evalStmts_error
  unfold encryptBlockBody
  apply evalStmtList_cons_error
  have ha : evalExpr (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals)
      (.addr (.fld (.fld (.deref (.var "c")) "block") "blockExpanded"))
      = some (.hptr cb (q ++ [.fld "block", .fld "blockExpanded"])) :=
    evalExpr_addr_fld2_at _ "c" "block" "blockExpanded" cb q _ _ (bxValue Nr ks dec) rfl hb rfl rfl
  refine evalStmt_call_error _ "encryptBlockGeneric" _
    [.hptr cb (q ++ [.fld "block", .fld "blockExpanded"]), .hslice cd qd offd lend capd,
      .hslice cs qs offs lens caps] _ _ _ ?_ (by exact hinv)
  simp only [evalArgs, ha]
  simp [evalExpr, mkSt, env, List.lookup]

/-- `EncryptBlockInternal` with a source shorter than sixteen bytes stops at `_ = src[15]`. -/
theorem encryptBlockInternal_short_src (m : Nat) (st : State) (cb : Nat) (q : List Step)
    (Nr : Nat) (ks dec : List UInt32) (cs : Nat) (qs : List Step) (offs lens caps : Nat)
    (vd : GoValue) (hks : ks.length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (blockOf (bxValue Nr ks dec)))
    (hls : lens < 16) :
    invoke aesProg (callWith aesProg (m + 3)) "EncryptBlockInternal"
        [.hptr cb q, vd, .hslice cs qs offs lens caps] st = .error .typeError := by
  let env : List (String × GoValue) := [("c", .hptr cb q), ("dst", vd), ("src", .hslice cs qs offs lens caps)]
  have hinv := encryptBlock_short_src m (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals)
    cb q Nr ks dec cs qs offs lens caps vd hks hb hls
  refine Go.Gate.Sha512Put.invoke_error aesProg (callWith aesProg (m + 3)) "EncryptBlockInternal" _ _ st env _
    lookup_encryptBlockInternal encryptBlockInternal_distinct rfl ?_
  show evalStmts (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals) internalBody
    (callWith aesProg (m + 3)) = .error .typeError
  apply evalStmts_error
  unfold internalBody
  apply evalStmtList_cons_error
  refine evalStmt_call_error _ "encryptBlock" _ [.hptr cb q, vd, .hslice cs qs offs lens caps] _ _ _
    ?_ (by exact hinv)
  simp [evalArgs, evalExpr, mkSt, env, List.lookup]

/-- `EncryptBlockInternal` with a destination shorter than sixteen bytes stops at `_ = dst[15]`. -/
theorem encryptBlockInternal_short_dst (m : Nat) (st : State) (cb : Nat) (q : List Step)
    (Nr : Nat) (ks dec : List UInt32) (cs : Nat) (qs : List Step) (offs lens caps : Nat)
    (bs : List UInt8) (cd : Nat) (qd : List Step) (offd lend capd : Nat)
    (hT : TablesOK st.heap st.globals) (hNr : 2 ≤ Nr) (hNr' : Nr ≤ 14) (hks : ks.length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (blockOf (bxValue Nr ks dec)))
    (hsrc : readRange st cs qs offs lens = some (bs.map .u8)) (hls : 16 ≤ lens) (hcs : 16 ≤ caps)
    (hld : lend < 16) :
    invoke aesProg (callWith aesProg (m + 3)) "EncryptBlockInternal"
        [.hptr cb q, .hslice cd qd offd lend capd, .hslice cs qs offs lens caps] st
      = .error .typeError := by
  let env : List (String × GoValue) :=
    [("c", .hptr cb q), ("dst", .hslice cd qd offd lend capd), ("src", .hslice cs qs offs lens caps)]
  have hinv := encryptBlock_short_dst m (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals)
    cb q Nr ks dec cs qs offs lens caps bs cd qd offd lend capd hT hNr hNr' hks hb
    ((readRange_of_heap_eq _ st rfl cs qs offs lens).trans hsrc) hls hcs hld
  refine Go.Gate.Sha512Put.invoke_error aesProg (callWith aesProg (m + 3)) "EncryptBlockInternal" _ _ st env _
    lookup_encryptBlockInternal encryptBlockInternal_distinct rfl ?_
  show evalStmts (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals) internalBody
    (callWith aesProg (m + 3)) = .error .typeError
  apply evalStmts_error
  unfold internalBody
  apply evalStmtList_cons_error
  refine evalStmt_call_error _ "encryptBlock" _
    [.hptr cb q, .hslice cd qd offd lend capd, .hslice cs qs offs lens caps] _ _ _ ?_ (by exact hinv)
  simp [evalArgs, evalExpr, mkSt, env, List.lookup]


/-! ## Decryption: concrete checks

  The same blocks of `New`, now decrypting: the source holds the standard's
  ciphertext for the key (a byte before it and two after it, read at offset
  1), the destination is the twenty bytes `cDst`, written at offset 2. -/

/-- The source for the key of `n` bytes: its ciphertext, padded. -/
private def cSrcD (n : Nat) : List UInt8 := [0x5a] ++ cCt n ++ [0x77, 0x88]
/-- The source's bytes the slice covers. -/
private def cBsD (n : Nat) : List UInt8 := ((cSrcD n).drop 1).take 18
/-- `New`'s state with the destination (cell 13) and the ciphertext source (cell 14). -/
private def cSt2D (n : Nat) : State :=
  { cSt n with heap := (cSt n).heap ++ [byteCell cDst, byteCell (cSrcD n)] }
/-- The destination array the theorems give, for the key of `n` bytes. -/
private def cResD (n : Nat) : List UInt8 :=
  cDst.take 2 ++ decRef (cNr n) (cDec n) (cBsD n) ++ cDst.drop (2 + 16)
/-- FIPS 197's expanded key for the key `00 01 … (n-1)`. -/
private def cW (n : Nat) : List Spec.AES.Word := Spec.AES.keyExpansion (n / 4) (cNr n) (seqBytes n)

-- The theorems' hypotheses on these instances.
#guard [16, 24, 32].all fun n =>
  cTabOK (cSt2D n) && (cSt2D n).heap.length == 15 &&
  readPath (.arr (cSt2D n).heap) [.idx 12] == some (blockOf (bxValue (cNr n) (cKs n) (cDec n))) &&
  readPath (.arr (cSt2D n).heap) [.idx 12, .fld "block", .fld "blockExpanded"]
    == some (bxValue (cNr n) (cKs n) (cDec n)) &&
  (cDec n).length == 60 && readRange (cSt2D n) 14 [] 1 18 == some ((cBsD n).map .u8) &&
  readPath (.arr (cSt2D n).heap) [.idx 13] == some (.arr (cDst.map .u8))
-- The `dec` schedule is the Equivalent Inverse Cipher's round keys, last set first,
-- packed; `decRef` of the ciphertext is the plaintext, and so is `InvCipher`.
#guard [16, 24, 32].all fun n =>
  cDec n == (revKeys (cNr n) (Spec.AES.keyExpansionEIC (n / 4) (cNr n) (seqBytes n))).map packW
    ++ List.replicate (60 - 4 * (cNr n + 1)) 0 &&
  decRef (cNr n) (cDec n) (cBsD n) == pt &&
  Spec.AES.invCipher (cNr n) (cW n) (cCt n) == pt
-- `decRef_invCipher`'s two sides on C.1–C.3, with the zero padding and with another.
#guard [16, 24, 32].all fun n =>
  decRef (cNr n) ((revKeys (cNr n) (Spec.AES.dwOf (cNr n) (cW n))).map packW
      ++ List.replicate (60 - 4 * (cNr n + 1)) 0) (cCt n)
    == Spec.AES.invCipher (cNr n) (cW n) (cCt n) &&
  decRef (cNr n) ((revKeys (cNr n) (Spec.AES.dwOf (cNr n) (cW n))).map packW ++ [7, 8, 9]) (cCt n)
    == Spec.AES.invCipher (cNr n) (cW n) (cCt n)

-- `decryptBlock` and `decryptBlockGeneric` (on `&c.block.blockExpanded`) write
-- `decRef` at offset 2 of the destination, and nothing else.
#guard [16, 24, 32].all fun n =>
  cOut (cSt2D n) (invoke aesProg (callWith aesProg 3) "decryptBlock" (cArgs2 (.hptr 12 [])) (cSt2D n))
    == cWant (cSt2D n) 13 (cResD n) && (cWant (cSt2D n) 13 (cResD n)).isSome
#guard [16, 24, 32].all fun n =>
  cOut (cSt2D n) (invoke aesProg (callWith aesProg 2) "decryptBlockGeneric" (cArgs2 (.hptr 12 bxQ))
    (cSt2D n)) == cWant (cSt2D n) 13 (cResD n) && (cWant (cSt2D n) 13 (cResD n)).isSome
-- The bytes written are the standard's plaintext.
#guard [16, 24, 32].all fun n => ((cResD n).drop 2).take 16 == pt
-- The harness (fresh cells, `aesFuel`) agrees.
#guard [16, 24, 32].all fun n =>
  (match cNew n with
   | some (b, st) => aesDecrypt b (cCt n) st
   | none => none) == some (decRef (cNr n) (cDec n) (cCt n))

/-- In place: one twenty-byte cell holding the ciphertext at offset 2. -/
private def cDstIn (n : Nat) : List UInt8 := cDst.take 2 ++ cCt n ++ cDst.drop 18
private def cStInD (n : Nat) : State := { cSt n with heap := (cSt n).heap ++ [byteCell (cDstIn n)] }
private def cResInD (n : Nat) : List UInt8 :=
  (cDstIn n).take 2 ++ decRef (cNr n) (cDec n) (((cDstIn n).drop 2).take 18) ++ (cDstIn n).drop (2 + 16)
#guard [16, 24, 32].all fun n =>
  cTabOK (cStInD n) && readRange (cStInD n) 13 [] 2 18 == some ((((cDstIn n).drop 2).take 18).map .u8) &&
  cOut (cStInD n) (invoke aesProg (callWith aesProg 3) "decryptBlock"
    [.hptr 12 [], .hslice 13 [] 2 18 18, .hslice 13 [] 2 18 18] (cStInD n))
    == cWant (cStInD n) 13 (cResInD n) && (cWant (cStInD n) 13 (cResInD n)).isSome &&
  ((cResInD n).drop 2).take 16 == pt
-- Partial overlap, both ways round, in the one cell: `dst` at offset 3 and `src` at
-- offset 2 (the ciphertext, so the block written is the plaintext), then `dst` at
-- offset 2 and `src` at offset 3. The block written is the decryption of the bytes the
-- source held before the call.
#guard [16, 24, 32].all fun n =>
  cOut (cStInD n) (invoke aesProg (callWith aesProg 3) "decryptBlock"
    [.hptr 12 [], .hslice 13 [] 3 17 17, .hslice 13 [] 2 18 18] (cStInD n))
    == cWant (cStInD n) 13 ((cDstIn n).take 3 ++ decRef (cNr n) (cDec n) (((cDstIn n).drop 2).take 18)
      ++ (cDstIn n).drop (3 + 16)) &&
  (cWant (cStInD n) 13 ((cDstIn n).take 3 ++ decRef (cNr n) (cDec n) (((cDstIn n).drop 2).take 18)
      ++ (cDstIn n).drop (3 + 16))).isSome &&
  decRef (cNr n) (cDec n) (((cDstIn n).drop 2).take 18) == pt &&
  cOut (cStInD n) (invoke aesProg (callWith aesProg 3) "decryptBlock"
    [.hptr 12 [], .hslice 13 [] 2 18 18, .hslice 13 [] 3 17 17] (cStInD n))
    == cWant (cStInD n) 13 ((cDstIn n).take 2 ++ decRef (cNr n) (cDec n) (((cDstIn n).drop 3).take 17)
      ++ (cDstIn n).drop (2 + 16)) &&
  (cWant (cStInD n) 13 ((cDstIn n).take 2 ++ decRef (cNr n) (cDec n) (((cDstIn n).drop 3).take 17)
      ++ (cDstIn n).drop (2 + 16))).isSome

/-- The block inside a larger struct, at the path `[.fld "cipher"]` of cell 13. -/
private def cStSD (n : Nat) : State :=
  { cSt n with heap := (cSt n).heap ++
      [.strct [("x", .i64 5), ("cipher", blockOf (bxValue (cNr n) (cKs n) (cDec n)))],
       byteCell cDst, byteCell (cSrcD n)] }
#guard [16, 24, 32].all fun n =>
  cTabOK (cStSD n) && readPath (.arr (cStSD n).heap) [.idx 13, .fld "cipher"]
    == some (blockOf (bxValue (cNr n) (cKs n) (cDec n))) &&
  cOut (cStSD n) (invoke aesProg (callWith aesProg 3) "decryptBlock"
    [.hptr 13 [.fld "cipher"], .hslice 14 [] 2 18 18, .hslice 15 [] 1 18 18] (cStSD n))
    == cWant (cStSD n) 14 (cResD n) && (cWant (cStSD n) 14 (cResD n)).isSome

/-- A hand-built block whose round count is 1 (cell 13). -/
private def cSt1D : State :=
  { cSt 16 with heap := (cSt 16).heap ++
      [blockOf (bxValue 1 (cKs 16) (cDec 16)), byteCell cDst, byteCell (cSrcD 16)] }
#guard cTabOK cSt1D && readPath (.arr cSt1D.heap) [.idx 13] == some (blockOf (bxValue 1 (cKs 16) (cDec 16)))
-- With one round Go's last round reads `t0`–`t3`, still zero: the result is NOT
-- `decRef 1`, it is the last round of the zero state, whatever the source.
#guard cOut cSt1D (invoke aesProg (callWith aesProg 3) "decryptBlock"
    [.hptr 13 [], .hslice 14 [] 2 18 18, .hslice 15 [] 1 18 18] cSt1D)
    == cWant cSt1D 14 (cDst.take 2 ++ storeSt (decLastRef (keyAt (cDec 16) 4) ⟨0, 0, 0, 0⟩)
      ++ cDst.drop 18)
  && (cWant cSt1D 14 (cDst.take 2 ++ storeSt (decLastRef (keyAt (cDec 16) 4) ⟨0, 0, 0, 0⟩)
      ++ cDst.drop 18)).isSome
#guard cOut cSt1D (invoke aesProg (callWith aesProg 3) "decryptBlock"
    [.hptr 13 [], .hslice 14 [] 2 18 18, .hslice 15 [] 1 18 18] cSt1D)
    != cWant cSt1D 14 (cDst.take 2 ++ decRef 1 (cDec 16) (cBsD 16) ++ cDst.drop 18)
#guard cOut cSt1D (invoke aesProg (callWith aesProg 2) "decryptBlockGeneric"
    [.hptr 13 bxQ, .hslice 14 [] 2 18 18, .hslice 15 [] 1 18 18] cSt1D)
    != cWant cSt1D 14 (cDst.take 2 ++ decRef 1 (cDec 16) (cBsD 16) ++ cDst.drop 18)
#guard cOut cSt1D (invoke aesProg (callWith aesProg 2) "decryptBlockGeneric"
    [.hptr 13 bxQ, .hslice 14 [] 2 18 18, .hslice 15 [] 1 18 18] cSt1D)
    == cWant cSt1D 14 (cDst.take 2 ++ storeSt (decLastRef (keyAt (cDec 16) 4) ⟨0, 0, 0, 0⟩)
      ++ cDst.drop 18)
  && (cWant cSt1D 14 (cDst.take 2 ++ storeSt (decLastRef (keyAt (cDec 16) 4) ⟨0, 0, 0, 0⟩)
      ++ cDst.drop 18)).isSome

-- Short slices: a source or a destination of fifteen bytes (or none) stops with the
-- index error, through both entry points.
#guard [16, 24, 32].all fun n =>
  cErr (invoke aesProg (callWith aesProg 3) "decryptBlock"
    [.hptr 12 [], .hslice 13 [] 2 18 18, .hslice 14 [] 1 15 15] (cSt2D n)) &&
  cErr (invoke aesProg (callWith aesProg 3) "decryptBlock"
    [.hptr 12 [], .hslice 13 [] 2 15 15, .hslice 14 [] 1 18 18] (cSt2D n)) &&
  cErr (invoke aesProg (callWith aesProg 3) "decryptBlock"
    [.hptr 12 [], .hslice 13 [] 2 18 18, .hslice 14 [] 1 0 0] (cSt2D n)) &&
  cErr (invoke aesProg (callWith aesProg 2) "decryptBlockGeneric"
    [.hptr 12 bxQ, .hslice 13 [] 2 15 18, .hslice 14 [] 1 18 18] (cSt2D n)) &&
  cErr (invoke aesProg (callWith aesProg 2) "decryptBlockGeneric"
    [.hptr 12 bxQ, .hslice 13 [] 2 18 18, .hslice 14 [] 1 15 15] (cSt2D n))
-- After a call the tables and the block are still in place, as `decryptBlock_frame` says.
#guard [16, 24, 32].all fun n =>
  match invoke aesProg (callWith aesProg 3) "decryptBlock" (cArgs2 (.hptr 12 [])) (cSt2D n) with
  | .ok (_, st') => cTabOK st' && readPath (.arr st'.heap) [.idx 12] == readPath (.arr (cSt2D n).heap) [.idx 12]
  | _ => false

/-! ## Decryption: the theorems -/

/-- **`decryptBlockGeneric` is `decRef`.** From any state holding the tables,
    with `c` pointing at an expanded block of `2 ≤ Nr ≤ 14` rounds, `src` a
    slice of at least sixteen bytes `bs` and `dst` one of at least sixteen
    bytes of the array `ds`, the call returns nothing and changes only the
    destination's sixteen bytes at `offd`, to `decRef Nr ks bs`. -/
theorem decryptBlockGeneric_eq (m : Nat) (st : State) (cb : Nat) (q : List Step) (Nr : Nat)
    (enc ks : List UInt32) (cs : Nat) (qs : List Step) (offs lens caps : Nat) (bs : List UInt8)
    (cd : Nat) (qd : List Step) (offd lend capd : Nat) (ds : List UInt8)
    (hT : TablesOK st.heap st.globals) (hNr : 2 ≤ Nr) (hNr' : Nr ≤ 14) (hks : ks.length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (bxValue Nr enc ks))
    (hsrc : readRange st cs qs offs lens = some (bs.map .u8)) (hls : 16 ≤ lens) (hcs : 16 ≤ caps)
    (hdst : readPath (.arr st.heap) (.idx cd :: qd) = some (.arr (ds.map .u8)))
    (hld : 16 ≤ lend) (hcd : 16 ≤ capd) (hod : offd + lend ≤ ds.length) :
    ∃ heap', modP (.arr st.heap) (.idx cd :: qd)
        (fun _ => some (.arr ((ds.take offd ++ decRef Nr ks bs ++ ds.drop (offd + 16)).map .u8)))
        = some (.arr heap') ∧
      invoke aesProg (callWith aesProg (m + 1)) "decryptBlockGeneric"
          [.hptr cb q, .hslice cd qd offd lend capd, .hslice cs qs offs lens caps] st
        = .ok (none, { st with heap := heap' }) := by
  obtain ⟨e', hp', hm, ht⟩ := decTail_eq m defaultLoopFuel st.store (st.frames ++ [st.env])
    st.heap st.globals (decRounds ks (Nr - 1) (xor4 (loadSt bs) (keyAt ks 0))) (loadSt bs)
    (bs.getD 15 0) cb q Nr enc ks cd qd offd lend capd ds (.hslice cs qs offs lens caps) hT hks
    hNr' hb hdst hld hcd hod
  refine ⟨hp', hm, ?_⟩
  have hsrc0 : readRange (mkSt [] st.store (st.frames ++ [st.env]) st.heap st.globals) cs qs offs
      lens = some (bs.map .u8) := (readRange_of_heap_eq _ st rfl cs qs offs lens).trans hsrc
  refine invoke_S aesProg (callWith aesProg (m + 1)) "decryptBlockGeneric" _
    [.hptr cb q, .hslice cd qd offd lend capd, .hslice cs qs offs lens caps] st none
    [("c", .hptr cb q), ("dst", .hslice cd qd offd lend capd), ("src", .hslice cs qs offs lens caps)]
    e' hp' lookup_decryptBlockGeneric decryptBlockGeneric_distinct rfl ?_
  apply evalStmts_of_fallthrough
  rw [decBody, List.append_assoc, List.append_assoc,
    evalStmtList_append_fuel _ _ _ _ _ _ (decPre_eq m defaultLoopFuel st.store
      (st.frames ++ [st.env]) st.heap st.globals cb q Nr enc ks cs qs offs lens caps bs
      (.hslice cd qd offd lend capd) hks hb hsrc0 hls hcs),
    List.singleton_append,
    evalStmtList_cons _ _ _ _ _ _ (decLoop_eq _ _ st.store (st.frames ++ [st.env]) st.heap
      st.globals _ _ _ _ cb q Nr enc ks _ _ hT hks hNr hNr' hb)]
  exact ht

/-- **`decryptBlock` is `decRef`**, on a `Block` holding the expanded block. -/
theorem decryptBlock_eq (m : Nat) (st : State) (cb : Nat) (q : List Step) (Nr : Nat)
    (enc ks : List UInt32) (cs : Nat) (qs : List Step) (offs lens caps : Nat) (bs : List UInt8)
    (cd : Nat) (qd : List Step) (offd lend capd : Nat) (ds : List UInt8)
    (hT : TablesOK st.heap st.globals) (hNr : 2 ≤ Nr) (hNr' : Nr ≤ 14) (hks : ks.length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (blockOf (bxValue Nr enc ks)))
    (hsrc : readRange st cs qs offs lens = some (bs.map .u8)) (hls : 16 ≤ lens) (hcs : 16 ≤ caps)
    (hdst : readPath (.arr st.heap) (.idx cd :: qd) = some (.arr (ds.map .u8)))
    (hld : 16 ≤ lend) (hcd : 16 ≤ capd) (hod : offd + lend ≤ ds.length) :
    ∃ heap', modP (.arr st.heap) (.idx cd :: qd)
        (fun _ => some (.arr ((ds.take offd ++ decRef Nr ks bs ++ ds.drop (offd + 16)).map .u8)))
        = some (.arr heap') ∧
      invoke aesProg (callWith aesProg (m + 2)) "decryptBlock"
          [.hptr cb q, .hslice cd qd offd lend capd, .hslice cs qs offs lens caps] st
        = .ok (none, { st with heap := heap' }) := by
  have hb' : readPath (.arr st.heap) (.idx cb :: (q ++ [Step.fld "block", Step.fld "blockExpanded"]))
      = some (bxValue Nr enc ks) := by
    rw [readPath_cell_append _ _ _ _ _ hb]
    simp [blockOf, readPath, List.lookup]
  let env : List (String × GoValue) :=
    [("c", .hptr cb q), ("dst", .hslice cd qd offd lend capd), ("src", .hslice cs qs offs lens caps)]
  obtain ⟨hp', hm, hinv⟩ := decryptBlockGeneric_eq m
    (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals) cb
    (q ++ [Step.fld "block", Step.fld "blockExpanded"]) Nr enc ks cs qs offs lens caps bs cd qd offd
    lend capd ds hT hNr hNr' hks hb' ((readRange_of_heap_eq _ st rfl cs qs offs lens).trans hsrc)
    hls hcs hdst hld hcd hod
  refine ⟨hp', hm, ?_⟩
  refine invoke_S aesProg (callWith aesProg (m + 2)) "decryptBlock" _
    [.hptr cb q, .hslice cd qd offd lend capd, .hslice cs qs offs lens caps] st none env env hp'
    lookup_decryptBlock decryptBlock_distinct rfl ?_
  apply evalStmts_of_fallthrough
  unfold decryptBlockBody
  have ha : evalExpr (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals)
      (.addr (.fld (.fld (.deref (.var "c")) "block") "blockExpanded"))
      = some (.hptr cb (q ++ [.fld "block", .fld "blockExpanded"])) :=
    evalExpr_addr_fld2_at _ "c" "block" "blockExpanded" cb q _ _ (bxValue Nr enc ks) rfl hb rfl rfl
  refine (evalStmtList_cons _ _ _ _ _ _ (call_S "decryptBlockGeneric" _
    [.hptr cb (q ++ [.fld "block", .fld "blockExpanded"]), .hslice cd qd offd lend capd,
      .hslice cs qs offs lens caps] none hp' _ _ ?_ (by exact hinv))).trans ?_
  · simp only [evalArgs, ha]
    simp [evalExpr, mkSt, env, List.lookup]
  · simp only [evalStmtList]

/-- **`decRef` is FIPS 197's `InvCipher`** for the round keys of the
    Equivalent Inverse Cipher (`dwOf`), last set first and packed, then any
    padding. No length hypothesis: both sides read the schedule only through
    `getD`. -/
theorem decRef_invCipher (Nr : Nat) (w : List Spec.AES.Word) (pad : List UInt32) (bs : List UInt8) :
    decRef Nr ((revKeys Nr (Spec.AES.dwOf Nr w)).map packW ++ pad) bs = Spec.AES.invCipher Nr w bs := by
  rw [decRef_spec, Spec.AES.eqInvCipher_dwOf]

/-- **`decryptBlockGeneric` is FIPS 197's `InvCipher`**, for a `dec` array
    holding the Equivalent Inverse Cipher's round keys of the schedule `w`,
    last set first (then any padding). -/
theorem decryptBlockGeneric_invCipher (m : Nat) (st : State) (cb : Nat) (q : List Step) (Nr : Nat)
    (w : List Spec.AES.Word) (enc pad : List UInt32) (cs : Nat) (qs : List Step)
    (offs lens caps : Nat) (bs : List UInt8) (cd : Nat) (qd : List Step) (offd lend capd : Nat)
    (ds : List UInt8) (hT : TablesOK st.heap st.globals) (hNr : 2 ≤ Nr) (hNr' : Nr ≤ 14)
    (hks : ((revKeys Nr (Spec.AES.dwOf Nr w)).map packW ++ pad).length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q)
      = some (bxValue Nr enc ((revKeys Nr (Spec.AES.dwOf Nr w)).map packW ++ pad)))
    (hsrc : readRange st cs qs offs lens = some (bs.map .u8)) (hls : 16 ≤ lens) (hcs : 16 ≤ caps)
    (hdst : readPath (.arr st.heap) (.idx cd :: qd) = some (.arr (ds.map .u8)))
    (hld : 16 ≤ lend) (hcd : 16 ≤ capd) (hod : offd + lend ≤ ds.length) :
    ∃ heap', modP (.arr st.heap) (.idx cd :: qd)
        (fun _ => some (.arr ((ds.take offd ++ Spec.AES.invCipher Nr w bs ++ ds.drop (offd + 16)).map
          .u8))) = some (.arr heap') ∧
      invoke aesProg (callWith aesProg (m + 1)) "decryptBlockGeneric"
          [.hptr cb q, .hslice cd qd offd lend capd, .hslice cs qs offs lens caps] st
        = .ok (none, { st with heap := heap' }) := by
  rw [← decRef_invCipher Nr w pad bs]
  exact decryptBlockGeneric_eq m st cb q Nr enc _ cs qs offs lens caps bs cd qd offd lend capd ds
    hT hNr hNr' hks hb hsrc hls hcs hdst hld hcd hod

/-- **`decryptBlock` is FIPS 197's `InvCipher`**, for a `dec` array holding
    the Equivalent Inverse Cipher's round keys of the schedule `w`, last set
    first (then any padding). -/
theorem decryptBlock_invCipher (m : Nat) (st : State) (cb : Nat) (q : List Step) (Nr : Nat)
    (w : List Spec.AES.Word) (enc pad : List UInt32) (cs : Nat) (qs : List Step)
    (offs lens caps : Nat) (bs : List UInt8) (cd : Nat) (qd : List Step) (offd lend capd : Nat)
    (ds : List UInt8) (hT : TablesOK st.heap st.globals) (hNr : 2 ≤ Nr) (hNr' : Nr ≤ 14)
    (hks : ((revKeys Nr (Spec.AES.dwOf Nr w)).map packW ++ pad).length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q)
      = some (blockOf (bxValue Nr enc ((revKeys Nr (Spec.AES.dwOf Nr w)).map packW ++ pad))))
    (hsrc : readRange st cs qs offs lens = some (bs.map .u8)) (hls : 16 ≤ lens) (hcs : 16 ≤ caps)
    (hdst : readPath (.arr st.heap) (.idx cd :: qd) = some (.arr (ds.map .u8)))
    (hld : 16 ≤ lend) (hcd : 16 ≤ capd) (hod : offd + lend ≤ ds.length) :
    ∃ heap', modP (.arr st.heap) (.idx cd :: qd)
        (fun _ => some (.arr ((ds.take offd ++ Spec.AES.invCipher Nr w bs ++ ds.drop (offd + 16)).map
          .u8))) = some (.arr heap') ∧
      invoke aesProg (callWith aesProg (m + 2)) "decryptBlock"
          [.hptr cb q, .hslice cd qd offd lend capd, .hslice cs qs offs lens caps] st
        = .ok (none, { st with heap := heap' }) := by
  rw [← decRef_invCipher Nr w pad bs]
  exact decryptBlock_eq m st cb q Nr enc _ cs qs offs lens caps bs cd qd offd lend capd ds
    hT hNr hNr' hks hb hsrc hls hcs hdst hld hcd hod

/-- What the `modP` of a decryption leaves, for the next call: the same
    statement as `encryptBlock_frame`, which is about the `modP` alone. Used on
    the `modP` conjunct of `decryptBlock_eq` (or of `decryptBlockGeneric_eq`):
    after a write to cell `cd` the tables survive if `11 ≤ cd`, and any other
    cell (the block's, when `cb ≠ cd`) reads as before. -/
theorem decryptBlock_frame (hp hp' : List GoValue) (g : List (String × Nat)) (cd : Nat)
    (qd : List Step) (v : GoValue)
    (hm : modP (.arr hp) (.idx cd :: qd) (fun _ => some v) = some (.arr hp')) :
    (TablesOK hp g → 11 ≤ cd → TablesOK hp' g) ∧
      (∀ (cb : Nat) (q : List Step), cb ≠ cd →
        readPath (.arr hp') (.idx cb :: q) = readPath (.arr hp) (.idx cb :: q)) :=
  encryptBlock_frame hp hp' g cd qd v hm

/-! ## Decryption: the bounds stops

  As for encryption: `src[15]` is read before any round, `dst[15]` after the
  last round, before the first store. -/

/-- **A source shorter than sixteen bytes**: `decryptBlockGeneric` stops at
    `_ = src[15]`, before any round. -/
theorem decryptBlockGeneric_short_src (m : Nat) (st : State) (cb : Nat) (q : List Step)
    (Nr : Nat) (enc ks : List UInt32) (cs : Nat) (qs : List Step) (offs lens caps : Nat)
    (vd : GoValue) (hks : ks.length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (bxValue Nr enc ks)) (hls : lens < 16) :
    invoke aesProg (callWith aesProg (m + 1)) "decryptBlockGeneric"
        [.hptr cb q, vd, .hslice cs qs offs lens caps] st = .error .typeError := by
  refine Go.Gate.Sha512Put.invoke_error aesProg (callWith aesProg (m + 1)) "decryptBlockGeneric" _ _ st
    [("c", .hptr cb q), ("dst", vd), ("src", .hslice cs qs offs lens caps)] _
    lookup_decryptBlockGeneric decryptBlockGeneric_distinct rfl ?_
  show evalStmts (mkSt [("c", .hptr cb q), ("dst", vd), ("src", .hslice cs qs offs lens caps)]
    st.store (st.frames ++ [st.env]) st.heap st.globals) decBody (callWith aesProg (m + 1))
    = .error .typeError
  apply evalStmts_error
  rw [decBody, List.append_assoc, List.append_assoc]
  unfold decPre
  simp only [List.cons_append]
  refine (evalStmtList_cons _ _ _ _ _ _ (call_S "checkGenericIsExpected" [] [] none st.heap _ _ rfl
    (by exact checkGeneric_call m _))).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ _ (define_val_S "xk" _
    (.hslice cb (q ++ [.fld "dec"]) 0 60 60) _ _
    (by exact rd_bx_slice_dec _ cb q Nr enc ks hks rfl hb) rfl)).trans ?_
  apply evalStmtList_cons_error
  simp [evalStmt, evalRhs, evalExpr, mkSt, List.lookup, natOperand, litLike, sliceElemLoc,
    show ¬ 15 < lens by omega, reqVal, bind, Except.bind]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The last round of `decryptBlockGeneric` and the final key over a free
    state (as `decTail_free`), with a destination slice shorter than sixteen
    bytes: the bounds check `_ = dst[15]` stops it before the first store. -/
theorem decTail_short_free (m fuel : Nat) (sto : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (k : Nat) (hk : k + 3 < 60)
    (s0 s1 s2 s3 t0 t1 t2 t3 : UInt32) (w2 w3 w4 : GoValue) (tail : List (String × GoValue))
    (S : List UInt8) (hS : S.length = 256)
    (hgS : g.lookup "sbox1" = some 2) (hcS : nth? hp 2 = some (.arr (S.map .u8)))
    (ws : List UInt32) (hws : ws.length = 60) (cb : Nat) (q : List Step)
    (hxk : tail.lookup "xk" = some (.hslice cb q 0 60 60))
    (hr : ∀ e, readRange (mkSt e sto fs hp g) cb q 0 60 = some (ws.map .u32))
    (cd : Nat) (qd : List Step) (offd lend capd : Nat)
    (hdl : tail.lookup "dst" = some (.hslice cd qd offd lend capd)) (hld : lend < 16) :
    evalStmtList (mkSt (rEnv s0 s1 s2 s3 t0 t1 t2 t3 (Int64.ofNat k) w2 w3 w4 tail) sto fs hp g)
        (decLast ++ decPost) (callWith aesProg (m + 1)) fuel = .error .typeError := by
  have hlast : evalStmtList (mkSt (rEnv (s0) (s1) (s2) (s3) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail) sto fs hp g) decLast (callWith aesProg (m + 1)) fuel
      = .ok (mkSt (("%t68", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t67", .hptr 2 []) :: ("%t66", .u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) :: ("%t65", .hptr 2 []) :: ("%t64", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t63", .hptr 2 []) :: ("%t62", .u8 (S.getD ((t3) >>> 24).toNat 0)) :: ("%t61", .hptr 2 []) :: ("%t60", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t59", .hptr 2 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 2 []) :: ("%t56", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 2 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 2 []) :: ("%t52", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t51", .hptr 2 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 2 []) :: ("%t48", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 2 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 2 []) :: ("%t44", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t43", .hptr 2 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 2 []) :: ("%t40", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 2 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 2 []) :: rEnv (u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail) sto fs hp g, .fallthrough) := by
    unfold decLast
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t37" "sbox1" 2 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t38" _ (.u8 (S.getD ((t0) >>> 24).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t37" 2 S hS _ _ (shr24_lt _) rfl hcS (rd_idx_shr24 _ "t0" _ rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t39" "sbox1" 2 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t40" _ (.u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t39" 2 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and_shr _ "t3" _ 16 (by omega) rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t41" "sbox1" 2 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t42" _ (.u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t41" 2 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and_shr _ "t2" _ 8 (by omega) rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t43" "sbox1" 2 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t44" _ (.u8 (S.getD ((t1) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t43" 2 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and _ "t1" _ rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (assign_S "s0" _ (.u32 (u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)))
      (("%t44", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t43", .hptr 2 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 2 []) :: ("%t40", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 2 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 2 []) :: rEnv (u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) (s1) (s2) (s3) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail)
      _ fuel (by exact rd_bytes_word _ "%t38" "%t40" "%t42" "%t44" _ _ _ _ rfl rfl rfl rfl) rfl (by simp [rEnv, envSet, sameKind]))).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t45" "sbox1" 2 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t46" _ (.u8 (S.getD ((t1) >>> 24).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t45" 2 S hS _ _ (shr24_lt _) rfl hcS (rd_idx_shr24 _ "t1" _ rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t47" "sbox1" 2 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t48" _ (.u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t47" 2 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and_shr _ "t0" _ 16 (by omega) rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t49" "sbox1" 2 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t50" _ (.u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t49" 2 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and_shr _ "t3" _ 8 (by omega) rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t51" "sbox1" 2 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t52" _ (.u8 (S.getD ((t2) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t51" 2 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and _ "t2" _ rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (assign_S "s1" _ (.u32 (u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)))
      (("%t52", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t51", .hptr 2 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 2 []) :: ("%t48", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 2 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 2 []) :: ("%t44", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t43", .hptr 2 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 2 []) :: ("%t40", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 2 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 2 []) :: rEnv (u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) (s2) (s3) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail)
      _ fuel (by exact rd_bytes_word _ "%t46" "%t48" "%t50" "%t52" _ _ _ _ rfl rfl rfl rfl) rfl (by simp [rEnv, envSet, sameKind]))).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t53" "sbox1" 2 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t54" _ (.u8 (S.getD ((t2) >>> 24).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t53" 2 S hS _ _ (shr24_lt _) rfl hcS (rd_idx_shr24 _ "t2" _ rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t55" "sbox1" 2 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t56" _ (.u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t55" 2 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and_shr _ "t1" _ 16 (by omega) rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t57" "sbox1" 2 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t58" _ (.u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t57" 2 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and_shr _ "t0" _ 8 (by omega) rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t59" "sbox1" 2 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t60" _ (.u8 (S.getD ((t3) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t59" 2 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and _ "t3" _ rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (assign_S "s2" _ (.u32 (u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)))
      (("%t60", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t59", .hptr 2 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 2 []) :: ("%t56", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 2 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 2 []) :: ("%t52", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t51", .hptr 2 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 2 []) :: ("%t48", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 2 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 2 []) :: ("%t44", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t43", .hptr 2 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 2 []) :: ("%t40", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 2 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 2 []) :: rEnv (u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) (s3) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail)
      _ fuel (by exact rd_bytes_word _ "%t54" "%t56" "%t58" "%t60" _ _ _ _ rfl rfl rfl rfl) rfl (by simp [rEnv, envSet, sameKind]))).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t61" "sbox1" 2 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t62" _ (.u8 (S.getD ((t3) >>> 24).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t61" 2 S hS _ _ (shr24_lt _) rfl hcS (rd_idx_shr24 _ "t3" _ rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t63" "sbox1" 2 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t64" _ (.u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t63" 2 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and_shr _ "t2" _ 16 (by omega) rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t65" "sbox1" 2 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t66" _ (.u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t65" 2 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and_shr _ "t1" _ 8 (by omega) rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t67" "sbox1" 2 _ fuel hgS)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t68" _ (.u8 (S.getD ((t0) &&& 255).toNat 0)) _ fuel
      (by exact rd_tab8 _ "%t67" 2 S hS _ _ (rd_and255_lt _) rfl hcS (rd_idx_and _ "t0" _ rfl)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (assign_S "s3" _ (.u32 (u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)))
      (("%t68", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t67", .hptr 2 []) :: ("%t66", .u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) :: ("%t65", .hptr 2 []) :: ("%t64", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t63", .hptr 2 []) :: ("%t62", .u8 (S.getD ((t3) >>> 24).toNat 0)) :: ("%t61", .hptr 2 []) :: ("%t60", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t59", .hptr 2 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 2 []) :: ("%t56", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 2 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 2 []) :: ("%t52", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t51", .hptr 2 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 2 []) :: ("%t48", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 2 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 2 []) :: ("%t44", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t43", .hptr 2 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 2 []) :: ("%t40", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 2 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 2 []) :: rEnv (u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail)
      _ fuel (by exact rd_bytes_word _ "%t62" "%t64" "%t66" "%t68" _ _ _ _ rfl rfl rfl rfl) rfl (by simp [rEnv, envSet, sameKind]))).trans ?_
    simp only [evalStmtList]
  rw [evalStmtList_append_fuel _ _ _ _ _ fuel hlast]
  refine (evalStmtList_cons _ _ _ _ _ fuel (compound_S .xor "s0" (.index (.var "xk") (.bin .add (.var "k") (.lit 0))) (.u32 ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0))
    (("%t68", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t67", .hptr 2 []) :: ("%t66", .u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) :: ("%t65", .hptr 2 []) :: ("%t64", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t63", .hptr 2 []) :: ("%t62", .u8 (S.getD ((t3) >>> 24).toNat 0)) :: ("%t61", .hptr 2 []) :: ("%t60", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t59", .hptr 2 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 2 []) :: ("%t56", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 2 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 2 []) :: ("%t52", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t51", .hptr 2 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 2 []) :: ("%t48", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 2 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 2 []) :: ("%t44", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t43", .hptr 2 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 2 []) :: ("%t40", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 2 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 2 []) :: rEnv ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0) (u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail)
    _ fuel (by exact (rd_xor _ _ _ _ _ rfl rfl rfl (rd_xk _ cb q ws hws k 0 (by omega) (by simp [mkSt, rEnv, List.lookup, hxk]) (hr _) rfl))) (by simp [rEnv, envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (compound_S .xor "s1" (.index (.var "xk") (.bin .add (.var "k") (.lit 1))) (.u32 ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0))
    (("%t68", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t67", .hptr 2 []) :: ("%t66", .u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) :: ("%t65", .hptr 2 []) :: ("%t64", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t63", .hptr 2 []) :: ("%t62", .u8 (S.getD ((t3) >>> 24).toNat 0)) :: ("%t61", .hptr 2 []) :: ("%t60", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t59", .hptr 2 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 2 []) :: ("%t56", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 2 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 2 []) :: ("%t52", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t51", .hptr 2 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 2 []) :: ("%t48", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 2 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 2 []) :: ("%t44", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t43", .hptr 2 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 2 []) :: ("%t40", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 2 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 2 []) :: rEnv ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0) ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0) (u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) (u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail)
    _ fuel (by exact (rd_xor _ _ _ _ _ rfl rfl rfl (rd_xk _ cb q ws hws k 1 (by omega) (by simp [mkSt, rEnv, List.lookup, hxk]) (hr _) rfl))) (by simp [rEnv, envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (compound_S .xor "s2" (.index (.var "xk") (.bin .add (.var "k") (.lit 2))) (.u32 ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0))
    (("%t68", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t67", .hptr 2 []) :: ("%t66", .u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) :: ("%t65", .hptr 2 []) :: ("%t64", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t63", .hptr 2 []) :: ("%t62", .u8 (S.getD ((t3) >>> 24).toNat 0)) :: ("%t61", .hptr 2 []) :: ("%t60", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t59", .hptr 2 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 2 []) :: ("%t56", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 2 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 2 []) :: ("%t52", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t51", .hptr 2 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 2 []) :: ("%t48", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 2 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 2 []) :: ("%t44", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t43", .hptr 2 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 2 []) :: ("%t40", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 2 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 2 []) :: rEnv ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0) ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0) ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0) (u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail)
    _ fuel (by exact (rd_xor _ _ _ _ _ rfl rfl rfl (rd_xk _ cb q ws hws k 2 (by omega) (by simp [mkSt, rEnv, List.lookup, hxk]) (hr _) rfl))) (by simp [rEnv, envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (compound_S .xor "s3" (.index (.var "xk") (.bin .add (.var "k") (.lit 3))) (.u32 ((u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 3) 0))
    (("%t68", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t67", .hptr 2 []) :: ("%t66", .u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) :: ("%t65", .hptr 2 []) :: ("%t64", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t63", .hptr 2 []) :: ("%t62", .u8 (S.getD ((t3) >>> 24).toNat 0)) :: ("%t61", .hptr 2 []) :: ("%t60", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t59", .hptr 2 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 2 []) :: ("%t56", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 2 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 2 []) :: ("%t52", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t51", .hptr 2 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 2 []) :: ("%t48", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 2 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 2 []) :: ("%t44", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t43", .hptr 2 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 2 []) :: ("%t40", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 2 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 2 []) :: rEnv ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0) ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0) ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0) ((u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 3) 0) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail)
    _ fuel (by exact (rd_xor _ _ _ _ _ rfl rfl rfl (rd_xk _ cb q ws hws k 3 (by omega) (by simp [mkSt, rEnv, List.lookup, hxk]) (hr _) rfl))) (by simp [rEnv, envSet, sameKind]))).trans ?_
  exact evalStmtList_cons_error _ _ _ _ _ _ (by simp [evalStmt, evalRhs, evalExpr, mkSt,
    rEnv, List.lookup, hdl, natOperand, litLike, sliceElemLoc, show ¬ 15 < lend by omega,
    reqVal, bind, Except.bind])

/-- The last part of `decryptBlockGeneric` with a destination shorter than
    sixteen bytes: it stops at `_ = dst[15]`. -/
theorem decTail_short (m fuel : Nat) (sto : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (s w : W4) (b15 : UInt8) (cb : Nat)
    (q : List Step) (Nr : Nat) (enc ks : List UInt32) (cd : Nat) (qd : List Step)
    (offd lend capd : Nat) (vs : GoValue) (hT : TablesOK hp g)
    (hks : ks.length = 60) (hNr : Nr ≤ 14)
    (hb : readPath (.arr hp) (.idx cb :: q) = some (bxValue Nr enc ks)) (hld : lend < 16) :
    evalStmtList (mkSt (cipherEnv s s (4 * Nr) w b15 (.hslice cb (q ++ [.fld "dec"]) 0 60 60)
        (.hptr cb q) (.hslice cd qd offd lend capd) vs) sto fs hp g) (decLast ++ decPost)
        (callWith aesProg (m + 1)) fuel = .error .typeError := by
  obtain ⟨-, -, hgS, hcS⟩ := tablesOK_sbox hT
  exact decTail_short_free m fuel sto fs hp g (4 * Nr) (by omega) s.s0 s.s1 s.s2 s.s3 s.s0 s.s1
    s.s2 s.s3 (.u32 w.s1) (.u32 w.s2) (.u32 w.s3) [("%t1", .u32 w.s0), ("%t0", .u8 b15),
      ("xk", .hslice cb (q ++ [Step.fld "dec"]) 0 60 60), ("c", .hptr cb q),
      ("dst", .hslice cd qd offd lend capd), ("src", vs)]
    sbox1L sbox1L_length hgS hcS ks hks cb (q ++ [Step.fld "dec"]) rfl
    (bx_dec_range sto fs hp g cb q Nr enc ks hks hb) cd qd offd lend capd rfl hld

/-- **A destination shorter than sixteen bytes**: `decryptBlockGeneric` runs
    every round, then stops at `_ = dst[15]`, before the first store. -/
theorem decryptBlockGeneric_short_dst (m : Nat) (st : State) (cb : Nat) (q : List Step)
    (Nr : Nat) (enc ks : List UInt32) (cs : Nat) (qs : List Step) (offs lens caps : Nat)
    (bs : List UInt8) (cd : Nat) (qd : List Step) (offd lend capd : Nat)
    (hT : TablesOK st.heap st.globals) (hNr : 2 ≤ Nr) (hNr' : Nr ≤ 14) (hks : ks.length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (bxValue Nr enc ks))
    (hsrc : readRange st cs qs offs lens = some (bs.map .u8)) (hls : 16 ≤ lens) (hcs : 16 ≤ caps)
    (hld : lend < 16) :
    invoke aesProg (callWith aesProg (m + 1)) "decryptBlockGeneric"
        [.hptr cb q, .hslice cd qd offd lend capd, .hslice cs qs offs lens caps] st
      = .error .typeError := by
  have hsrc0 : readRange (mkSt [] st.store (st.frames ++ [st.env]) st.heap st.globals) cs qs offs
      lens = some (bs.map .u8) := (readRange_of_heap_eq _ st rfl cs qs offs lens).trans hsrc
  refine Go.Gate.Sha512Put.invoke_error aesProg (callWith aesProg (m + 1)) "decryptBlockGeneric" _ _ st
    [("c", .hptr cb q), ("dst", .hslice cd qd offd lend capd), ("src", .hslice cs qs offs lens caps)]
    _ lookup_decryptBlockGeneric decryptBlockGeneric_distinct rfl ?_
  show evalStmts (mkSt [("c", .hptr cb q), ("dst", .hslice cd qd offd lend capd),
    ("src", .hslice cs qs offs lens caps)] st.store (st.frames ++ [st.env]) st.heap st.globals)
    decBody (callWith aesProg (m + 1)) = .error .typeError
  apply evalStmts_error
  rw [decBody, List.append_assoc, List.append_assoc,
    evalStmtList_append_fuel _ _ _ _ _ _ (decPre_eq m defaultLoopFuel st.store
      (st.frames ++ [st.env]) st.heap st.globals cb q Nr enc ks cs qs offs lens caps bs
      (.hslice cd qd offd lend capd) hks hb hsrc0 hls hcs),
    List.singleton_append,
    evalStmtList_cons _ _ _ _ _ _ (decLoop_eq _ _ st.store (st.frames ++ [st.env]) st.heap
      st.globals _ _ _ _ cb q Nr enc ks _ _ hT hks hNr hNr' hb)]
  exact decTail_short m defaultLoopFuel st.store (st.frames ++ [st.env]) st.heap st.globals _ _ _
    cb q Nr enc ks cd qd offd lend capd _ hT hks hNr' hb hld

/-- `decryptBlock` with a source shorter than sixteen bytes stops at `_ = src[15]`. -/
theorem decryptBlock_short_src (m : Nat) (st : State) (cb : Nat) (q : List Step) (Nr : Nat)
    (enc ks : List UInt32) (cs : Nat) (qs : List Step) (offs lens caps : Nat) (vd : GoValue)
    (hks : ks.length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (blockOf (bxValue Nr enc ks)))
    (hls : lens < 16) :
    invoke aesProg (callWith aesProg (m + 2)) "decryptBlock"
        [.hptr cb q, vd, .hslice cs qs offs lens caps] st = .error .typeError := by
  have hb' : readPath (.arr st.heap) (.idx cb :: (q ++ [Step.fld "block", Step.fld "blockExpanded"]))
      = some (bxValue Nr enc ks) := by
    rw [readPath_cell_append _ _ _ _ _ hb]
    simp [blockOf, readPath, List.lookup]
  let env : List (String × GoValue) := [("c", .hptr cb q), ("dst", vd), ("src", .hslice cs qs offs lens caps)]
  have hinv := decryptBlockGeneric_short_src m
    (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals) cb
    (q ++ [Step.fld "block", Step.fld "blockExpanded"]) Nr enc ks cs qs offs lens caps vd hks hb' hls
  refine Go.Gate.Sha512Put.invoke_error aesProg (callWith aesProg (m + 2)) "decryptBlock" _ _ st env _
    lookup_decryptBlock decryptBlock_distinct rfl ?_
  show evalStmts (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals) decryptBlockBody
    (callWith aesProg (m + 2)) = .error .typeError
  apply evalStmts_error
  unfold decryptBlockBody
  apply evalStmtList_cons_error
  have ha : evalExpr (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals)
      (.addr (.fld (.fld (.deref (.var "c")) "block") "blockExpanded"))
      = some (.hptr cb (q ++ [.fld "block", .fld "blockExpanded"])) :=
    evalExpr_addr_fld2_at _ "c" "block" "blockExpanded" cb q _ _ (bxValue Nr enc ks) rfl hb rfl rfl
  refine evalStmt_call_error _ "decryptBlockGeneric" _
    [.hptr cb (q ++ [.fld "block", .fld "blockExpanded"]), vd, .hslice cs qs offs lens caps] _ _ _
    ?_ (by exact hinv)
  simp only [evalArgs, ha]
  simp [evalExpr, mkSt, env, List.lookup]

/-- `decryptBlock` with a destination shorter than sixteen bytes stops at `_ = dst[15]`. -/
theorem decryptBlock_short_dst (m : Nat) (st : State) (cb : Nat) (q : List Step) (Nr : Nat)
    (enc ks : List UInt32) (cs : Nat) (qs : List Step) (offs lens caps : Nat) (bs : List UInt8)
    (cd : Nat) (qd : List Step) (offd lend capd : Nat)
    (hT : TablesOK st.heap st.globals) (hNr : 2 ≤ Nr) (hNr' : Nr ≤ 14) (hks : ks.length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (blockOf (bxValue Nr enc ks)))
    (hsrc : readRange st cs qs offs lens = some (bs.map .u8)) (hls : 16 ≤ lens) (hcs : 16 ≤ caps)
    (hld : lend < 16) :
    invoke aesProg (callWith aesProg (m + 2)) "decryptBlock"
        [.hptr cb q, .hslice cd qd offd lend capd, .hslice cs qs offs lens caps] st
      = .error .typeError := by
  have hb' : readPath (.arr st.heap) (.idx cb :: (q ++ [Step.fld "block", Step.fld "blockExpanded"]))
      = some (bxValue Nr enc ks) := by
    rw [readPath_cell_append _ _ _ _ _ hb]
    simp [blockOf, readPath, List.lookup]
  let env : List (String × GoValue) :=
    [("c", .hptr cb q), ("dst", .hslice cd qd offd lend capd), ("src", .hslice cs qs offs lens caps)]
  have hinv := decryptBlockGeneric_short_dst m
    (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals) cb
    (q ++ [Step.fld "block", Step.fld "blockExpanded"]) Nr enc ks cs qs offs lens caps bs cd qd offd
    lend capd hT hNr hNr' hks hb' ((readRange_of_heap_eq _ st rfl cs qs offs lens).trans hsrc)
    hls hcs hld
  refine Go.Gate.Sha512Put.invoke_error aesProg (callWith aesProg (m + 2)) "decryptBlock" _ _ st env _
    lookup_decryptBlock decryptBlock_distinct rfl ?_
  show evalStmts (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals) decryptBlockBody
    (callWith aesProg (m + 2)) = .error .typeError
  apply evalStmts_error
  unfold decryptBlockBody
  apply evalStmtList_cons_error
  have ha : evalExpr (mkSt env st.store (st.frames ++ [st.env]) st.heap st.globals)
      (.addr (.fld (.fld (.deref (.var "c")) "block") "blockExpanded"))
      = some (.hptr cb (q ++ [.fld "block", .fld "blockExpanded"])) :=
    evalExpr_addr_fld2_at _ "c" "block" "blockExpanded" cb q _ _ (bxValue Nr enc ks) rfl hb rfl rfl
  refine evalStmt_call_error _ "decryptBlockGeneric" _
    [.hptr cb (q ++ [.fld "block", .fld "blockExpanded"]), .hslice cd qd offd lend capd,
      .hslice cs qs offs lens caps] _ _ _ ?_ (by exact hinv)
  simp only [evalArgs, ha]
  simp [evalExpr, mkSt, env, List.lookup]

end Go.Gate.AesCipher
