/-
  Gate/AesHarness.lean — the AES block cipher of crypto/internal/fips140/aes
  (go1.24.7) as the harness of GoFips140Lean/Phase2/AESProg.lean runs it,
  against FIPS 197.

  `keyedSt key` is the state `aesNew key` leaves for a key of 16, 24 or 32
  bytes: the eleven tables, the key's cell (11) and the block (12), whose
  `enc` holds FIPS 197's `KeyExpansion` and whose `dec` holds the round keys
  of the Equivalent Inverse Cipher, last set first, each word packed
  big-endian (`encWords`, `decWords`), then zero words up to sixty.

  * Key expansion: `aesNew_ok`, `aesRoundKeys_ok`.
  * The ciphers: `aesEncrypt_ok`, `aesEncryptInternal_ok` (FIPS 197's
    `Cipher`), `aesDecrypt_ok` (`InvCipher`), `aes_roundTrip`
    (`Decrypt (Encrypt x) = x`). From the start state in one statement:
    `aesNew_encrypt`, `aesNew_encryptInternal`, `aesNew_decrypt`,
    `aesNew_roundTrip`.
  * A bad key length: `aesNew_bad` (the error, and the zero block left in
    cell 12). A source shorter than sixteen bytes: `aesEncrypt_short`,
    `aesEncryptInternal_short`, `aesDecrypt_short` (Go's index panic). The
    harness's destination always has sixteen bytes, so the short-destination
    stops are not reached from here (Gate/AesCipher.lean states them).
  * Two calls in a row on one state: `aes_encrypt_decrypt_seq`.
  * `aesBlockSize_ok`.
-/
import GoFips140Lean.Gate.AesNew
import GoFips140Lean.Gate.AesSchedule
import GoFips140Lean.Gate.AesCipher

namespace Go.Gate.AesHarness

open Go Go.Compose Go.Phase2.AES Go.Gate.AesTables Go.Gate.AesBody Go.Gate.AesWords
  Go.Gate.AesDeps Go.Gate.AesExpand Go.Gate.AesSchedule Go.Gate.AesCipher Go.Gate.AesNew
open Go.Spec.AES (nkOf nrOf)

/-! ## The state after `New` -/

/-- `enc` after `New(key)`: FIPS 197's `KeyExpansion`, packed, then zeros. -/
def encWords (key : List UInt8) : List UInt32 :=
  (Spec.AES.keyExpansion (nkOf key) (nrOf key) key).map packW
    ++ List.replicate (60 - 4 * (nrOf key + 1)) 0

/-- `dec` after `New(key)`: the Equivalent Inverse Cipher's round keys, last
    set first, packed, then zeros. -/
def decWords (key : List UInt8) : List UInt32 :=
  (revKeys (nrOf key) (Spec.AES.keyExpansionEIC (nkOf key) (nrOf key) key)).map packW
    ++ List.replicate (60 - 4 * (nrOf key + 1)) 0

/-- The state `aesNew key` leaves: the tables, the key's cell, the block. -/
def keyedSt (key : List UInt8) : State :=
  mkSt [] ⟨fun _ => #[]⟩ []
    (tableCells ++ [byteCell key, blockOf (bxValue (nrOf key) (encWords key) (decWords key))])
    tableGlobals

/-! ## Concrete checks: FIPS 197 C.1–C.3 (keys `00 01 …`), bad lengths, short sources -/

/-- The state `aesNew` returned, compared field by field with `st`, and whether
    the result was the block at cell 12. -/
private def hNewIs (key : List UInt8) (st : State) : Bool :=
  match aesNew key with
  | some (.block (.hptr 12 []), st') =>
      st'.env == st.env && st'.frames == st.frames && st'.heap == st.heap &&
        st'.globals == st.globals && (st'.store.arrays 0).size == 0
  | _ => false

private def hCt (n : Nat) : List UInt8 :=
  if n = 16 then unhex "69c4e0d86a7b0430d8cdb78070b4c55a"
  else if n = 24 then unhex "dda97ca4864cdfe06eaf70a0ec0d7191"
  else unhex "8ea2b7ca516745bfeafc49904b496089"

-- Theorem 1: `New` leaves `keyedSt`, the block at cell 12, its schedules FIPS 197's.
#guard [16, 24, 32].all fun n => hNewIs (seqBytes n) (keyedSt (seqBytes n))
#guard [16, 24, 32].all fun n =>
  aesRoundKeys (.hptr 12 []) (keyedSt (seqBytes n)) == some (encWords (seqBytes n), decWords (seqBytes n))
#guard [16, 24, 32].all fun n =>
  (encWords (seqBytes n)).length == 60 && (decWords (seqBytes n)).length == 60
-- Theorem 4: `encryptBlock`, `EncryptBlockInternal` and `decryptBlock` from that
-- state are FIPS 197's Cipher and InvCipher: the published vectors.
#guard [16, 24, 32].all fun n =>
  aesEncrypt (.hptr 12 []) pt (keyedSt (seqBytes n)) == some (Spec.AES.encrypt (seqBytes n) pt) &&
  Spec.AES.encrypt (seqBytes n) pt == hCt n &&
  aesEncryptInternal (.hptr 12 []) pt (keyedSt (seqBytes n)) == some (hCt n) &&
  aesDecrypt (.hptr 12 []) (hCt n) (keyedSt (seqBytes n)) == some (Spec.AES.decrypt (seqBytes n) (hCt n)) &&
  Spec.AES.decrypt (seqBytes n) (hCt n) == pt &&
  aesDecrypt (.hptr 12 []) (Spec.AES.encrypt (seqBytes n) pt) (keyedSt (seqBytes n)) == some pt
-- Other plaintexts and keys.
#guard [16, 24, 32].all fun n =>
  let key := (List.range n).map fun i => (37 * i + 11).toUInt8
  let x := (List.range 16).map fun i => (91 * i + 200).toUInt8
  hNewIs key (keyedSt key) &&
  aesEncrypt (.hptr 12 []) x (keyedSt key) == some (Spec.AES.encrypt key x) &&
  aesDecrypt (.hptr 12 []) (Spec.AES.encrypt key x) (keyedSt key) == some x
-- A bad key length: the error, and the zero block left in cell 12.
#guard [0, 1, 8, 15, 17, 23, 25, 31, 33, 48].all fun n =>
  match aesNew (List.replicate n 9) with
  | some (.keySize k, st') =>
      k == Int64.ofNat n && st'.env == [] && st'.frames == [] && st'.globals == tableGlobals &&
      st'.heap == tableCells ++ [byteCell (List.replicate n 9), blockOf (bxValue 0 zeros60 zeros60)]
  | _ => false
-- A source of fewer than sixteen bytes: Go's index panic, so the harness reads nothing.
#guard [16, 24, 32].all fun n => [0, 1, 15].all fun k =>
  aesEncrypt (.hptr 12 []) (List.replicate k 3) (keyedSt (seqBytes n)) == none &&
  aesEncryptInternal (.hptr 12 []) (List.replicate k 3) (keyedSt (seqBytes n)) == none &&
  aesDecrypt (.hptr 12 []) (List.replicate k 3) (keyedSt (seqBytes n)) == none
-- A longer source: its first sixteen bytes.
#guard aesEncrypt (.hptr 12 []) (pt ++ [1, 2, 3]) (keyedSt (seqBytes 16)) == some (hCt 16)
#guard aesBlockSize == some 16
-- End to end from the start state: `New`, then `encryptBlock` / `decryptBlock` on the
-- block it returned, are Cipher / InvCipher under KeyExpansion (C.1–C.3).
#guard [16, 24, 32].all fun n =>
  (aesNew (seqBytes n) >>= fun r => match r with
    | (.block b, st) => aesEncrypt b pt st
    | _ => none)
    == some (Spec.AES.cipher (n / 4 + 6) (Spec.AES.keyExpansion (n / 4) (n / 4 + 6) (seqBytes n)) pt) &&
  Spec.AES.cipher (n / 4 + 6) (Spec.AES.keyExpansion (n / 4) (n / 4 + 6) (seqBytes n)) pt == hCt n &&
  (aesNew (seqBytes n) >>= fun r => match r with
    | (.block b, st) => aesDecrypt b (hCt n) st
    | _ => none)
    == some (Spec.AES.invCipher (n / 4 + 6) (Spec.AES.keyExpansion (n / 4) (n / 4 + 6) (seqBytes n))
      (hCt n)) &&
  Spec.AES.invCipher (n / 4 + 6) (Spec.AES.keyExpansion (n / 4) (n / 4 + 6) (seqBytes n)) (hCt n) == pt

/-- Cells 13–15 after the block: a zero destination, the source, a second zero
    destination. -/
private def hSeqSt (key src : List UInt8) : State :=
  { keyedSt key with heap := (keyedSt key).heap ++
      [byteCell (List.replicate 16 0), byteCell src, byteCell (List.replicate 16 0)] }
-- Two calls in a row: `encryptBlock` into cell 13, then `decryptBlock` of cell 13
-- into cell 15 on the state the first call left; cell 15 then holds the source.
#guard [16, 24, 32].all fun n =>
  match invoke aesProg (callWith aesProg 6) "encryptBlock"
      [.hptr 12 [], .hslice 13 [] 0 16 16, .hslice 14 [] 0 16 16] (hSeqSt (seqBytes n) pt) with
  | .ok (_, st2) =>
      sliceBytes? st2 (.hslice 13 [] 0 16 16) == some (hCt n) &&
      (match invoke aesProg (callWith aesProg 6) "decryptBlock"
          [.hptr 12 [], .hslice 15 [] 0 16 16, .hslice 13 [] 0 16 16] st2 with
       | .ok (_, st3) => sliceBytes? st3 (.hslice 15 [] 0 16 16) == some pt
       | _ => false)
  | _ => false

/-! ## Helpers -/

/-- The harness runs every call with `aesFuel = 7`: six levels below the top. -/
theorem runProg_aesFuel (f : String) (args : List GoValue) (st : State) :
    runProg aesProg aesFuel f args st = invoke aesProg (callWith aesProg 6) f args st := by
  simp only [aesFuel, runProg]

/-- `some a >>= f` in `Option`. -/
theorem option_some_bind {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

/-- Eleven tables. -/
theorem tableCells_length : tableCells.length = 11 := by
  have h1 := tablesOK_canon.length_le
  have h2 := congrArg List.length tablesOK_canon.2
  rw [List.length_take] at h2
  omega

/-- A list of values read back as words. -/
theorem mapM_u32 (F : GoValue → Option UInt32) (hF : ∀ w, F (.u32 w) = some w) :
    ∀ ws : List UInt32, (ws.map GoValue.u32).mapM F = some ws
  | [] => rfl
  | w :: ws => by simp [List.mapM_cons, hF, mapM_u32 F hF ws]

/-- A list of values read back as bytes. -/
theorem mapM_u8 (F : GoValue → Option UInt8) (hF : ∀ w, F (.u8 w) = some w) :
    ∀ bs : List UInt8, (bs.map GoValue.u8).mapM F = some bs
  | [] => rfl
  | b :: bs => by simp [List.mapM_cons, hF, mapM_u8 F hF bs]

/-- A whole byte cell, as `sliceBytes?` reads a slice of all of it. -/
theorem sliceBytes?_cell (st : State) (c : Nat) (b : List UInt8) (cap : Nat)
    (h : nth? st.heap c = some (byteCell b)) :
    sliceBytes? st (.hslice c [] 0 b.length cap) = some b := by
  simp only [sliceBytes?]
  rw [readRange_eq st c [] 0 b.length (byteCell b) (b.map .u8) h rfl (by simp)]
  simp only [List.drop_zero, Option.bind_some]
  rw [List.take_of_length_le (by simp)]
  exact mapM_u8 _ (fun _ => rfl) b

/-- A whole byte cell, as `readRange` reads it. -/
theorem readRange_cell_all (st : State) (c : Nat) (b : List UInt8)
    (h : nth? st.heap c = some (byteCell b)) :
    readRange st c [] 0 b.length = some (b.map .u8) := by
  rw [readRange_eq st c [] 0 b.length (byteCell b) (b.map .u8) h rfl (by simp), List.drop_zero,
    List.take_of_length_le (by simp)]

/-- What a change at `[.idx c]` leaves in cell `c`. -/
theorem nth?_of_modP (hp hp' : List GoValue) (c : Nat) (v : GoValue)
    (h : modP (.arr hp) [.idx c] (fun _ => some v) = some (.arr hp')) : nth? hp' c = some v := by
  have h1 := (modP_block_after hp hp' c [] v h).1
  rw [readPath_arr] at h1
  cases hx : nth? hp' c with
  | none => rw [hx] at h1; cases h1
  | some x => rw [hx] at h1; simpa [readPath] using h1

/-- The heap of `keyedSt`: thirteen cells. -/
theorem keyedSt_length (key : List UInt8) : (keyedSt key).heap.length = 13 := by
  simp [keyedSt, mkSt, tableCells_length]

/-- Cell 12 of `keyedSt`, the block, with any cells after it. -/
theorem keyedSt_block (key : List UInt8) (xs : List GoValue) :
    nth? ((keyedSt key).heap ++ xs) 12
      = some (blockOf (bxValue (nrOf key) (encWords key) (decWords key))) := by
  rw [nth?_append_left _ _ 12 (by rw [keyedSt_length]; omega)]
  have h := nth?_append_right tableCells [byteCell key,
    blockOf (bxValue (nrOf key) (encWords key) (decWords key))] 1
  rw [tableCells_length] at h
  exact h

/-- The cells after `keyedSt`'s thirteen. -/
theorem keyedSt_after (key : List UInt8) (xs : List GoValue) (i : Nat) (hi : 13 ≤ i) :
    nth? ((keyedSt key).heap ++ xs) i = nth? xs (i - 13) := by
  have h := nth?_append_right (keyedSt key).heap xs (i - 13)
  rw [keyedSt_length, show 13 + (i - 13) = i by omega] at h
  exact h

/-- `keyedSt`, with cells after it, holds the tables. -/
theorem keyedSt_tables (key : List UInt8) (xs : List GoValue) :
    TablesOK ((keyedSt key).heap ++ xs) tableGlobals :=
  (tablesOK_canon.append [byteCell key,
    blockOf (bxValue (nrOf key) (encWords key) (decWords key))]).append xs

/-- The key sizes: `Nk` is 4, 6 or 8. -/
theorem nkOf_cases (key : List UInt8)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    nkOf key = 4 ∨ nkOf key = 6 ∨ nkOf key = 8 := by
  unfold nkOf; omega

/-- The tail of sixty zero words. -/
theorem zeros60_drop (k : Nat) : zeros60.drop k = List.replicate (60 - k) 0 := by
  unfold zeros60
  exact List.drop_replicate

/-- `enc` from zero arrays is `encWords`. -/
theorem expandEncRef_zeros (key : List UInt8)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    expandEncRef (nkOf key) key zeros60 = encWords key := by
  rw [expandEncRef_spec (nkOf key) (nkOf_cases key hk) key zeros60 (by simp [zeros60]),
    zeros60_drop]
  rfl

/-- `dec` from zero arrays is `decWords`. -/
theorem expandDecRef_zeros (key : List UInt8)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    expandDecRef (nkOf key) (expandEncRef (nkOf key) key zeros60) zeros60 = decWords key := by
  rw [expandDecRef_fips (nkOf key) (nkOf_cases key hk) key zeros60 zeros60 (by simp [zeros60])
    (by simp [zeros60]), zeros60_drop]
  rfl

/-- The schedule's length. -/
theorem keyExpansion_len (key : List UInt8) :
    (Spec.AES.keyExpansion (nkOf key) (nrOf key) key).length = 4 * (nrOf key + 1) :=
  keyExpansion_length _ _ key (by unfold nrOf; omega)

theorem encWords_length (key : List UInt8)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) : (encWords key).length = 60 := by
  have h := nkOf_cases key hk
  simp only [encWords, List.length_append, List.length_map, keyExpansion_len key,
    List.length_replicate]
  unfold nrOf; omega

theorem decWords_length (key : List UInt8)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) : (decWords key).length = 60 := by
  have h := nkOf_cases key hk
  simp only [decWords, List.length_append, List.length_map, length_revKeys, List.length_replicate]
  unfold nrOf; omega

/-- `aesCrypt` reads back the destination cell the call left. -/
theorem aesCrypt_of (f : String) (b : GoValue) (src : List UInt8) (st : State) (r : Option GoValue)
    (st' : State) (out : List UInt8)
    (h : invoke aesProg (callWith aesProg 6) f
        [b, .hslice st.heap.length [] 0 16 16, .hslice (st.heap.length + 1) [] 0 src.length src.length]
        { st with heap := st.heap ++ [byteCell (List.replicate 16 0), byteCell src] }
      = .ok (r, st'))
    (hout : nth? st'.heap st.heap.length = some (byteCell out)) (hl : out.length = 16) :
    aesCrypt f b src st = some out := by
  unfold aesCrypt
  simp only []
  rw [runProg_aesFuel, h]
  simp only []
  rw [← hl]
  exact sliceBytes?_cell st' _ out out.length hout

/-- `aesCrypt` reads nothing when the call stops. -/
theorem aesCrypt_err (f : String) (b : GoValue) (src : List UInt8) (st : State) (e : GoPanic)
    (h : invoke aesProg (callWith aesProg 6) f
        [b, .hslice st.heap.length [] 0 16 16, .hslice (st.heap.length + 1) [] 0 src.length src.length]
        { st with heap := st.heap ++ [byteCell (List.replicate 16 0), byteCell src] }
      = .error e) :
    aesCrypt f b src st = none := by
  unfold aesCrypt
  simp only []
  rw [runProg_aesFuel, h]

/-- `Cipher` and `InvCipher` give sixteen bytes. -/
theorem toBytes_length (s : Spec.AES.St) : s.toBytes.length = 16 := by
  simp [Spec.AES.St.toBytes, Spec.AES.Word.bytes]

theorem encrypt_length (key src : List UInt8) : (Spec.AES.encrypt key src).length = 16 := by
  unfold Spec.AES.encrypt Spec.AES.cipher
  exact toBytes_length _

theorem decrypt_length (key src : List UInt8) : (Spec.AES.decrypt key src).length = 16 := by
  unfold Spec.AES.decrypt Spec.AES.invCipher
  exact toBytes_length _

/-- The block at cell 12 of `keyedSt`, with the harness's two fresh cells after it. -/
theorem crypt_block (key : List UInt8) (xs : List GoValue) :
    readPath (.arr ((keyedSt key).heap ++ xs)) (.idx 12 :: [])
      = some (blockOf (bxValue (nrOf key) (encWords key) (decWords key))) := by
  rw [readPath_arr, keyedSt_block]
  rfl

/-- The two fresh cells `aesCrypt` adds: the zero destination and the source. -/
theorem crypt_dst (key src : List UInt8) :
    nth? ((keyedSt key).heap ++ [byteCell (List.replicate 16 0), byteCell src])
      (keyedSt key).heap.length = some (byteCell (List.replicate 16 0)) := by
  have h := nth?_append_right (keyedSt key).heap
    [byteCell (List.replicate 16 0), byteCell src] 0
  rw [Nat.add_zero] at h
  exact h

theorem crypt_src (key src : List UInt8) :
    nth? ((keyedSt key).heap ++ [byteCell (List.replicate 16 0), byteCell src])
      ((keyedSt key).heap.length + 1) = some (byteCell src) :=
  nth?_append_right (keyedSt key).heap [byteCell (List.replicate 16 0), byteCell src] 1

/-- The destination array after the call: the sixteen bytes written. -/
theorem crypt_out (hp hp' : List GoValue) (c : Nat) (out : List UInt8)
    (h : modP (.arr hp) [.idx c] (fun _ => some (.arr (((List.replicate 16 (0 : UInt8)).take 0
      ++ out ++ (List.replicate 16 (0 : UInt8)).drop (0 + 16)).map .u8))) = some (.arr hp')) :
    nth? hp' c = some (byteCell out) := by
  rw [nth?_of_modP _ _ _ _ h]
  simp [byteCell]

/-! ## The theorems -/

/-- **Theorem 1, `New`**: on a key of 16, 24 or 32 bytes the harness's
    `New(key)` returns the block in cell 12 and leaves `keyedSt key`. -/
theorem aesNew_ok (key : List UInt8)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    aesNew key = some (.block (.hptr 12 []), keyedSt key) := by
  have hnk := nkOf_cases key hk
  have hlen : key.length = 4 * nkOf key := by unfold nkOf; omega
  have hc11 : nth? (canonSt.heap ++ [byteCell key]) canonSt.heap.length = some (byteCell key) := by
    have h := nth?_append_right canonSt.heap [byteCell key] 0
    rw [Nat.add_zero] at h
    exact h
  have hkey : readRange { canonSt with heap := canonSt.heap ++ [byteCell key] } canonSt.heap.length []
      0 (4 * nkOf key) = some (key.map .u8) := by
    rw [← hlen]
    exact readRange_cell_all _ _ key hc11
  have h := new_ok 1 { canonSt with heap := canonSt.heap ++ [byteCell key] } canonSt.heap.length []
    0 key.length key (nkOf key) (tablesOK_canon.append _) hnk hkey (by omega)
  rw [← hlen, expandDecRef_zeros key hk, expandEncRef_zeros key hk,
    show (1 + 5 : Nat) = 6 from rfl] at h
  simp only [] at h
  have h12 : (canonSt.heap ++ [byteCell key]).length = 12 := by
    rw [List.length_append, show canonSt.heap = tableCells from rfl, tableCells_length]; rfl
  rw [h12] at h
  unfold aesNew
  rw [startState_eq, option_some_bind]
  simp only []
  rw [runProg_aesFuel, h, List.append_assoc]
  rfl

/-- **Theorem 1, the schedules**: the block's `enc` and `dec`. This only
    reads back what `keyedSt` holds (`encWords`, `decWords`, by definition); the
    substance, that `New` leaves exactly that state, is `aesNew_ok`. The
    key-length hypothesis `_hk` is unused: the arrays read back whatever they
    hold. -/
theorem aesRoundKeys_ok (key : List UInt8)
    (_hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    aesRoundKeys (.hptr 12 []) (keyedSt key) = some (encWords key, decWords key) := by
  have hb : nth? (keyedSt key).heap 12
      = some (blockOf (bxValue (nrOf key) (encWords key) (decWords key))) := by
    have h := keyedSt_block key []
    rw [List.append_nil] at h
    exact h
  have he : readPath (blockOf (bxValue (nrOf key) (encWords key) (decWords key)))
      [.fld "block", .fld "blockExpanded", .fld "enc"] = some (.arr ((encWords key).map .u32)) := by
    simp [blockOf, bxValue, readPath, List.lookup]
  have hd : readPath (blockOf (bxValue (nrOf key) (encWords key) (decWords key)))
      [.fld "block", .fld "blockExpanded", .fld "dec"] = some (.arr ((decWords key).map .u32)) := by
    simp [blockOf, bxValue, readPath, List.lookup]
  unfold aesRoundKeys
  simp only [readLoc, List.nil_append, hb, bind, Option.bind, he, hd]
  rw [mapM_u32 _ ?_, mapM_u32 _ ?_]
  all_goals first | rfl | (intro w; rfl)

/-- **Theorem 4, `encryptBlock`** is FIPS 197's `Cipher`. -/
theorem aesEncrypt_ok (key src : List UInt8)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) (hs : src.length = 16) :
    aesEncrypt (.hptr 12 []) src (keyedSt key) = some (Spec.AES.encrypt key src) := by
  have hnk := nkOf_cases key hk
  obtain ⟨heap', hm, hinv⟩ := encryptBlock_cipher 4
    { keyedSt key with heap := (keyedSt key).heap ++
        [byteCell (List.replicate 16 0), byteCell src] } 12 [] (nrOf key)
    (Spec.AES.keyExpansion (nkOf key) (nrOf key) key) (List.replicate (60 - 4 * (nrOf key + 1)) 0)
    (decWords key) ((keyedSt key).heap.length + 1) [] 0 src.length src.length src
    (keyedSt key).heap.length [] 0 16 16 (List.replicate 16 0)
    (keyedSt_tables key _) (by unfold nrOf; omega) (by unfold nrOf; omega) (keyExpansion_len key)
    (encWords_length key hk) (crypt_block key _) (readRange_cell_all _ _ src (crypt_src key src))
    (by omega) (by omega) (by rw [readPath_arr, crypt_dst]; rfl) (by omega) (by omega) (by simp)
  exact aesCrypt_of "encryptBlock" (.hptr 12 []) src (keyedSt key) none _ _ hinv
    (crypt_out _ _ _ _ hm) (encrypt_length key src)

/-- **Theorem 4, `EncryptBlockInternal`** is FIPS 197's `Cipher`. -/
theorem aesEncryptInternal_ok (key src : List UInt8)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) (hs : src.length = 16) :
    aesEncryptInternal (.hptr 12 []) src (keyedSt key) = some (Spec.AES.encrypt key src) := by
  have hnk := nkOf_cases key hk
  obtain ⟨heap', hm, hinv⟩ := encryptBlockInternal_cipher 3
    { keyedSt key with heap := (keyedSt key).heap ++
        [byteCell (List.replicate 16 0), byteCell src] } 12 [] (nrOf key)
    (Spec.AES.keyExpansion (nkOf key) (nrOf key) key) (List.replicate (60 - 4 * (nrOf key + 1)) 0)
    (decWords key) ((keyedSt key).heap.length + 1) [] 0 src.length src.length src
    (keyedSt key).heap.length [] 0 16 16 (List.replicate 16 0)
    (keyedSt_tables key _) (by unfold nrOf; omega) (by unfold nrOf; omega) (keyExpansion_len key)
    (encWords_length key hk) (crypt_block key _) (readRange_cell_all _ _ src (crypt_src key src))
    (by omega) (by omega) (by rw [readPath_arr, crypt_dst]; rfl) (by omega) (by omega) (by simp)
  exact aesCrypt_of "EncryptBlockInternal" (.hptr 12 []) src (keyedSt key) none _ _ hinv
    (crypt_out _ _ _ _ hm) (encrypt_length key src)

/-- **Theorem 4, `decryptBlock`** is FIPS 197's `InvCipher`. -/
theorem aesDecrypt_ok (key src : List UInt8)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) (hs : src.length = 16) :
    aesDecrypt (.hptr 12 []) src (keyedSt key) = some (Spec.AES.decrypt key src) := by
  have hnk := nkOf_cases key hk
  obtain ⟨heap', hm, hinv⟩ := decryptBlock_invCipher 4
    { keyedSt key with heap := (keyedSt key).heap ++
        [byteCell (List.replicate 16 0), byteCell src] } 12 [] (nrOf key)
    (Spec.AES.keyExpansion (nkOf key) (nrOf key) key) (encWords key)
    (List.replicate (60 - 4 * (nrOf key + 1)) 0)
    ((keyedSt key).heap.length + 1) [] 0 src.length src.length src
    (keyedSt key).heap.length [] 0 16 16 (List.replicate 16 0)
    (keyedSt_tables key _) (by unfold nrOf; omega) (by unfold nrOf; omega)
    (decWords_length key hk) (crypt_block key _) (readRange_cell_all _ _ src (crypt_src key src))
    (by omega) (by omega) (by rw [readPath_arr, crypt_dst]; rfl) (by omega) (by omega) (by simp)
  exact aesCrypt_of "decryptBlock" (.hptr 12 []) src (keyedSt key) none _ _ hinv
    (crypt_out _ _ _ _ hm) (decrypt_length key src)

/-- **End to end, encryption**: from the harness's start state, `New(key)` on a
    key of 16, 24 or 32 bytes, then `encryptBlock` on the block it returns, is
    FIPS 197's `Cipher` under `KeyExpansion` of the key. -/
theorem aesNew_encrypt (key src : List UInt8)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) (hs : src.length = 16) :
    (aesNew key >>= fun r => match r with
      | (.block b, st) => aesEncrypt b src st
      | _ => none)
      = some (Spec.AES.cipher (nrOf key) (Spec.AES.keyExpansion (nkOf key) (nrOf key) key) src) := by
  rw [aesNew_ok key hk, option_some_bind]
  simp only []
  exact aesEncrypt_ok key src hk hs

/-- **End to end, decryption**: from the harness's start state, `New(key)` then
    `decryptBlock` on the block it returns is FIPS 197's `InvCipher` under
    `KeyExpansion` of the key. -/
theorem aesNew_decrypt (key src : List UInt8)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) (hs : src.length = 16) :
    (aesNew key >>= fun r => match r with
      | (.block b, st) => aesDecrypt b src st
      | _ => none)
      = some (Spec.AES.invCipher (nrOf key) (Spec.AES.keyExpansion (nkOf key) (nrOf key) key)
          src) := by
  rw [aesNew_ok key hk, option_some_bind]
  simp only []
  exact aesDecrypt_ok key src hk hs

-- `New`, then `EncryptBlockInternal`, from the start state: Cipher (C.1–C.3).
#guard [16, 24, 32].all fun n =>
  (aesNew (seqBytes n) >>= fun r => match r with
    | (.block b, st) => aesEncryptInternal b pt st
    | _ => none)
    == some (Spec.AES.cipher (n / 4 + 6) (Spec.AES.keyExpansion (n / 4) (n / 4 + 6) (seqBytes n)) pt) &&
  Spec.AES.cipher (n / 4 + 6) (Spec.AES.keyExpansion (n / 4) (n / 4 + 6) (seqBytes n)) pt == hCt n

/-- **End to end, `EncryptBlockInternal`**: from the harness's start state,
    `New(key)` then `EncryptBlockInternal` on the block it returns is FIPS 197's
    `Cipher` under `KeyExpansion` of the key. -/
theorem aesNew_encryptInternal (key src : List UInt8)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) (hs : src.length = 16) :
    (aesNew key >>= fun r => match r with
      | (.block b, st) => aesEncryptInternal b src st
      | _ => none)
      = some (Spec.AES.cipher (nrOf key) (Spec.AES.keyExpansion (nkOf key) (nrOf key) key) src) := by
  rw [aesNew_ok key hk, option_some_bind]
  simp only []
  exact aesEncryptInternal_ok key src hk hs

/-- **Theorem 4, `Decrypt (Encrypt x) = x`.** -/
theorem aes_roundTrip (key src : List UInt8)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) (hs : src.length = 16) :
    aesDecrypt (.hptr 12 []) (Spec.AES.encrypt key src) (keyedSt key) = some src := by
  rw [aesDecrypt_ok key _ hk (encrypt_length key src), Spec.AES.decrypt_encrypt key src hs]

-- `New`, then `encryptBlock`, then `decryptBlock` of its output on the state
-- `New` left: the source again (C.1–C.3).
#guard [16, 24, 32].all fun n =>
  (aesNew (seqBytes n) >>= fun r => match r with
    | (.block b, st) => aesEncrypt b pt st >>= fun ct => aesDecrypt b ct st
    | _ => none)
    == some pt

/-- **End to end, round trip**: from the harness's start state, `New(key)`, then
    `encryptBlock` of a 16-byte `src` on the block it returns, then
    `decryptBlock` of that ciphertext on the same state (the harness's calls
    leave no state behind), gives back `src`. -/
theorem aesNew_roundTrip (key src : List UInt8)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) (hs : src.length = 16) :
    (aesNew key >>= fun r => match r with
      | (.block b, st) => aesEncrypt b src st >>= fun ct => aesDecrypt b ct st
      | _ => none)
      = some src := by
  rw [aesNew_ok key hk, option_some_bind]
  simp only []
  rw [aesEncrypt_ok key src hk hs, option_some_bind]
  exact aes_roundTrip key src hk hs

/-- **Theorem 4, a bad key length**: `KeySizeError(len)`, and the zero block
    `New` allocated before the check left in cell 12. -/
theorem aesNew_bad (key : List UInt8) (h16 : key.length ≠ 16) (h24 : key.length ≠ 24)
    (h32 : key.length ≠ 32) (hl : key.length < 2 ^ 63) :
    aesNew key = some (.keySize (Int64.ofNat key.length), mkSt [] ⟨fun _ => #[]⟩ []
      (tableCells ++ [byteCell key, blockOf (bxValue 0 zeros60 zeros60)]) tableGlobals) := by
  have h := new_badKey 5 { canonSt with heap := canonSt.heap ++ [byteCell key] } canonSt.heap.length
    [] 0 key.length key.length h16 h24 h32 hl
  rw [show (5 + 1 : Nat) = 6 from rfl] at h
  simp only [] at h
  unfold aesNew
  rw [startState_eq, option_some_bind]
  simp only []
  rw [runProg_aesFuel, h, List.append_assoc]
  rfl

/-- A source shorter than sixteen bytes: `encryptBlock` stops, the harness reads nothing. -/
theorem aesEncrypt_short (key src : List UInt8)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) (hs : src.length < 16) :
    aesEncrypt (.hptr 12 []) src (keyedSt key) = none :=
  aesCrypt_err "encryptBlock" (.hptr 12 []) src (keyedSt key) .typeError
    (encryptBlock_short_src 4 _ 12 [] (nrOf key) (encWords key) (decWords key) _ [] 0 src.length
      src.length _ (encWords_length key hk) (crypt_block key _) hs)

/-- A source shorter than sixteen bytes: `EncryptBlockInternal` stops. -/
theorem aesEncryptInternal_short (key src : List UInt8)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) (hs : src.length < 16) :
    aesEncryptInternal (.hptr 12 []) src (keyedSt key) = none :=
  aesCrypt_err "EncryptBlockInternal" (.hptr 12 []) src (keyedSt key) .typeError
    (encryptBlockInternal_short_src 3 _ 12 [] (nrOf key) (encWords key) (decWords key) _ [] 0
      src.length src.length _ (encWords_length key hk) (crypt_block key _) hs)

/-- A source shorter than sixteen bytes: `decryptBlock` stops. -/
theorem aesDecrypt_short (key src : List UInt8)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) (hs : src.length < 16) :
    aesDecrypt (.hptr 12 []) src (keyedSt key) = none :=
  aesCrypt_err "decryptBlock" (.hptr 12 []) src (keyedSt key) .typeError
    (decryptBlock_short_src 4 _ 12 [] (nrOf key) (encWords key) (decWords key) _ [] 0 src.length
      src.length _ (decWords_length key hk) (crypt_block key _) hs)

/-- **Two calls on one state**: after `New`, `encryptBlock` of `src` (cell 14)
    into cell 13, then `decryptBlock` of cell 13 into cell 15 from the state
    the first call left: cell 13 holds `Cipher` of `src`, and cell 15 holds
    `src` again. The second call's hypotheses come from the first call's
    `modP` by `encryptBlock_frame`: the tables and the block are where they
    were, and so is cell 15. -/
theorem aes_encrypt_decrypt_seq (key src : List UInt8)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) (hs : src.length = 16) :
    ∃ st2 st3,
      invoke aesProg (callWith aesProg 6) "encryptBlock"
          [.hptr 12 [], .hslice 13 [] 0 16 16, .hslice 14 [] 0 16 16]
          { keyedSt key with heap := (keyedSt key).heap ++
              [byteCell (List.replicate 16 0), byteCell src, byteCell (List.replicate 16 0)] }
        = .ok (none, st2) ∧
      sliceBytes? st2 (.hslice 13 [] 0 16 16) = some (Spec.AES.encrypt key src) ∧
      invoke aesProg (callWith aesProg 6) "decryptBlock"
          [.hptr 12 [], .hslice 15 [] 0 16 16, .hslice 13 [] 0 16 16] st2 = .ok (none, st3) ∧
      sliceBytes? st3 (.hslice 15 [] 0 16 16) = some src := by
  have hnk := nkOf_cases key hk
  let xs : List GoValue :=
    [byteCell (List.replicate 16 0), byteCell src, byteCell (List.replicate 16 0)]
  have h13 : nth? ((keyedSt key).heap ++ xs) 13 = some (byteCell (List.replicate 16 0)) := by
    rw [keyedSt_after key xs 13 (by omega)]; rfl
  have h14 : nth? ((keyedSt key).heap ++ xs) 14 = some (byteCell src) := by
    rw [keyedSt_after key xs 14 (by omega)]; rfl
  have h15 : nth? ((keyedSt key).heap ++ xs) 15 = some (byteCell (List.replicate 16 0)) := by
    rw [keyedSt_after key xs 15 (by omega)]; rfl
  have hsrc : readRange { keyedSt key with heap := (keyedSt key).heap ++ xs } 14 [] 0 16
      = some (src.map .u8) := by
    rw [← hs]; exact readRange_cell_all _ _ src h14
  obtain ⟨hp2, hm2, hinv2⟩ := encryptBlock_cipher 4
    { keyedSt key with heap := (keyedSt key).heap ++ xs } 12 [] (nrOf key)
    (Spec.AES.keyExpansion (nkOf key) (nrOf key) key) (List.replicate (60 - 4 * (nrOf key + 1)) 0)
    (decWords key) 14 [] 0 16 16 src 13 [] 0 16 16 (List.replicate 16 0)
    (keyedSt_tables key _) (by unfold nrOf; omega) (by unfold nrOf; omega) (keyExpansion_len key)
    (encWords_length key hk) (crypt_block key _) hsrc (by omega) (by omega)
    (by rw [readPath_arr, h13]; rfl) (by omega) (by omega) (by simp)
  have hc2 : nth? hp2 13 = some (byteCell (Spec.AES.encrypt key src)) := crypt_out _ _ _ _ hm2
  obtain ⟨hT2, hr2⟩ := encryptBlock_frame _ hp2 tableGlobals 13 [] _ hm2
  have hsrc2 : readRange { keyedSt key with heap := hp2 } 13 [] 0 16
      = some ((Spec.AES.encrypt key src).map .u8) := by
    rw [← encrypt_length key src]; exact readRange_cell_all _ _ _ hc2
  have hb2 : readPath (.arr hp2) (.idx 12 :: [])
      = some (blockOf (bxValue (nrOf key) (encWords key) (decWords key))) :=
    (hr2 12 [] (by omega)).trans (crypt_block key xs)
  have hd2 : readPath (.arr hp2) (.idx 15 :: []) = some (byteCell (List.replicate 16 0)) := by
    rw [hr2 15 [] (by omega), readPath_arr, h15]; rfl
  obtain ⟨hp3, hm3, hinv3⟩ := decryptBlock_invCipher 4 { keyedSt key with heap := hp2 } 12 []
    (nrOf key) (Spec.AES.keyExpansion (nkOf key) (nrOf key) key) (encWords key)
    (List.replicate (60 - 4 * (nrOf key + 1)) 0) 13 [] 0 16 16 (Spec.AES.encrypt key src)
    15 [] 0 16 16 (List.replicate 16 0)
    (hT2 (keyedSt_tables key xs) (by omega)) (by unfold nrOf; omega) (by unfold nrOf; omega)
    (decWords_length key hk) hb2 hsrc2 (by omega) (by omega) hd2 (by omega) (by omega) (by simp)
  have hc3 : nth? hp3 15 = some (byteCell (Spec.AES.decrypt key (Spec.AES.encrypt key src))) :=
    crypt_out _ _ _ _ hm3
  rw [Spec.AES.decrypt_encrypt key src hs] at hc3
  refine ⟨{ keyedSt key with heap := hp2 }, { keyedSt key with heap := hp3 }, hinv2, ?_, hinv3, ?_⟩
  · rw [← encrypt_length key src]; exact sliceBytes?_cell _ 13 _ 16 hc2
  · rw [← hs]; exact sliceBytes?_cell _ 15 _ 16 hc3

/-- `Block.BlockSize` is 16. -/
theorem aesBlockSize_ok : aesBlockSize = some 16 := by
  have hbs : invoke aesProg (callWith aesProg 6) "Block.BlockSize" [.hptr 12 []]
      (keyedSt (List.replicate 16 0))
      = .ok (some (.i64 (Int64.ofNat 16)), { keyedSt (List.replicate 16 0) with
          heap := (keyedSt (List.replicate 16 0)).heap }) := by
    refine invoke_S aesProg (callWith aesProg 6) "Block.BlockSize" _ [.hptr 12 []] _ _
      [("c", .hptr 12 [])] [("c", .hptr 12 [])] _ lookup_blockSize blockSize_distinct rfl ?_
    apply evalStmts_of_returned
    unfold blockSizeBody
    refine evalStmtList_cons_returned _ _ _ _ _ _ _ (ret_S _ _ _ _ ?_ (by rfl))
    simp [evalExpr, litLike, coerceLitToType, coerceLit]
  unfold aesBlockSize
  rw [aesNew_ok _ (Or.inl (by simp)), option_some_bind]
  simp only []
  rw [runProg_aesFuel, hbs]
  rfl

end Go.Gate.AesHarness
