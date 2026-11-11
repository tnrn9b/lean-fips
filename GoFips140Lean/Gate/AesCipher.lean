/-
  Gate/AesCipher.lean — encryption of crypto/internal/fips140/aes (go1.24.7)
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
-/
import GoFips140Lean.Gate.AesLoops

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
/-- The destination array the theorems give, for the round count `r`. -/
private def cRes (n : Nat) : List UInt8 :=
  cDst.take 2 ++ encRef (cNr n) (cKs n) cBs ++ cDst.drop (2 + 16)

-- The block's place and contents, as the theorems' hypotheses state them.
#guard [16, 24, 32].all fun n =>
  (cNew n).map (·.1) == some (.hptr 12 []) && (cSt2 n).heap.length == 15 &&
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
    (cSt2 n)) == cWant (cSt2 n) 13 (cRes n)
#guard [16, 24, 32].all fun n =>
  cOut (cSt2 n) (invoke aesProg (callWith aesProg 4) "EncryptBlockInternal" (cArgs2 (.hptr 12 []))
    (cSt2 n)) == cWant (cSt2 n) 13 (cRes n)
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
  readRange (cStIn n) 13 [] 2 18 == some (((cDst.drop 2).take 18).map .u8) &&
  cOut (cStIn n) (invoke aesProg (callWith aesProg 3) "encryptBlock"
    [.hptr 12 [], .hslice 13 [] 2 18 18, .hslice 13 [] 2 18 18] (cStIn n))
    == cWant (cStIn n) 13 (cResIn n) && (cWant (cStIn n) 13 (cResIn n)).isSome

/-- The block inside a larger struct, at the path `[.fld "cipher"]` of cell 13. -/
private def cStS (n : Nat) : State :=
  { cSt n with heap := (cSt n).heap ++
      [.strct [("x", .i64 5), ("cipher", blockOf (bxValue (cNr n) (cKs n) (cDec n)))],
       byteCell cDst, byteCell cSrc] }
#guard [16, 24, 32].all fun n =>
  readPath (.arr (cStS n).heap) [.idx 13, .fld "cipher"]
    == some (blockOf (bxValue (cNr n) (cKs n) (cDec n))) &&
  cOut (cStS n) (invoke aesProg (callWith aesProg 3) "encryptBlock"
    [.hptr 13 [.fld "cipher"], .hslice 14 [] 2 18 18, .hslice 15 [] 1 18 18] (cStS n))
    == cWant (cStS n) 14 (cRes n)

/-- A hand-built block whose round count is 1 (cell 13). -/
private def cSt1 : State :=
  { cSt 16 with heap := (cSt 16).heap ++
      [blockOf (bxValue 1 (cKs 16) (cDec 16)), byteCell cDst, byteCell cSrc] }
-- With one round Go's last round reads `t0`–`t3`, still zero: the result is NOT
-- `encRef 1`, it is the last round of the zero state, whatever the source.
#guard cOut cSt1 (invoke aesProg (callWith aesProg 3) "encryptBlock"
    [.hptr 13 [], .hslice 14 [] 2 18 18, .hslice 15 [] 1 18 18] cSt1)
    == cWant cSt1 14 (cDst.take 2 ++ storeSt (encLastRef (keyAt (cKs 16) 4) ⟨0, 0, 0, 0⟩)
      ++ cDst.drop 18)
#guard cOut cSt1 (invoke aesProg (callWith aesProg 3) "encryptBlock"
    [.hptr 13 [], .hslice 14 [] 2 18 18, .hslice 15 [] 1 18 18] cSt1)
    != cWant cSt1 14 (cDst.take 2 ++ encRef 1 (cKs 16) cBs ++ cDst.drop 18)
#guard cOut cSt1 (invoke aesProg (callWith aesProg 2) "encryptBlockGeneric"
    [.hptr 13 bxQ, .hslice 14 [] 2 18 18, .hslice 15 [] 1 18 18] cSt1)
    != cWant cSt1 14 (cDst.take 2 ++ encRef 1 (cKs 16) cBs ++ cDst.drop 18)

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

end Go.Gate.AesCipher
