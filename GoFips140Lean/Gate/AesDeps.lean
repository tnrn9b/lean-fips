/-
  Gate/AesDeps.lean — the calls the AES block code makes, and the writes to
  the expanded block, from any state.

  No kernel check here runs a body that calls: each callee is given a call
  lemma `invoke aesProg (callWith aesProg n) f args st = .ok (…)` for every
  `n` and every state, proved by the S-form statement lemmas over its pinned
  body (Gate/AesBody.lean). A caller then uses it through `call_S` or
  `callTo_fresh_S`.

  * `checkGenericIsExpected`: nothing.
  * `byteorder.BEUint32`: the big-endian word of the slice's first four
    bytes (`be32`); a slice shorter than four bytes stops at the bounds
    check.
  * `byteorder.BEPutUint32`: the four bytes `beBytes32 v` spliced into the
    array at the slice's offset; nothing else changes.
  * `subw`: four reads of `sbox0`, given the table invariant (`subwRef`).
  * `rotw`: `rotwRef`.
  * `blockExpanded.roundKeysSize`: `4 * (rounds + 1)`.

  The expanded block, `bxValue rounds enc dec`, sits at a path `q` of a heap
  cell `cb` (`&c.block.blockExpanded` gives `q = [.fld "block",
  .fld "blockExpanded"]`). The three stores the key schedule makes to it
  (`c.enc[i] = …`, `c.dec[i] = …`, `c.rounds = r`) are given over a state in
  normal form; each puts a new block at the same place, and
  `modP_block_after` says what such a heap still holds.
-/
import GoFips140Lean.Gate.AesBody
import GoFips140Lean.Gate.AesWords
import GoFips140Lean.Gate.Sha512Put

namespace Go.Gate.AesDeps

open Go Go.Compose Go.Phase2.AES Go.Gate.AesTables Go.Gate.AesBody Go.Gate.AesWords

/-! ## The expanded block -/

/-- `blockExpanded` with `rounds`, and the two schedules as words. -/
def bxValue (rounds : Nat) (enc dec : List UInt32) : GoValue :=
  .strct [("rounds", .i64 (Int64.ofNat rounds)), ("enc", .arr (enc.map .u32)),
    ("dec", .arr (dec.map .u32))]

/-- `Block`, holding an expanded block. -/
def blockOf (bx : GoValue) : GoValue := .strct [("block", .strct [("blockExpanded", bx)])]

/-- Sixty zero words. -/
def zeros60 : List UInt32 := List.replicate 60 0

#guard zeroVal blockT == some (blockOf (bxValue 0 zeros60 zeros60))
/-- `new(Block)`: a block of zeros. -/
theorem zeroVal_block : zeroVal blockT = some (blockOf (bxValue 0 zeros60 zeros60)) := by decide

/-- `subw`, as words: each byte through `sbox0`. -/
def subwRef (w : UInt32) : UInt32 :=
  (sbox0n (w >>> 24).toNat).toUInt32 <<< 24 ||| (sbox0n (w >>> 16 &&& 255).toNat).toUInt32 <<< 16 |||
    (sbox0n (w >>> 8 &&& 255).toNat).toUInt32 <<< 8 ||| (sbox0n (w &&& 255).toNat).toUInt32

/-- `rotw`. -/
def rotwRef (w : UInt32) : UInt32 := w <<< 8 ||| w >>> 24

/-! ## Checks on concrete states -/

/-- A state with heap `h`, the tables' globals and a caller environment of
    its own. -/
def dSt (h : List GoValue) : State := mkSt [("x", .i64 1)] ⟨fun _ => #[]⟩ [] h tableGlobals

/-- A call's value, the caller's environment and frames, and the heap. -/
def dOut : Except GoPanic (Option GoValue × State) →
    Option (Option GoValue × List (String × GoValue) × List (List (String × GoValue)) × List GoValue)
  | .ok (r, s) => some (r, s.env, s.frames, s.heap)
  | .error _ => none

/-- A call with one unit of fuel to spare. -/
def dCall (f : String) (args : List GoValue) (st : State) : Except GoPanic (Option GoValue × State) :=
  invoke aesProg (callWith aesProg 1) f args st

/-- `n` bytes, the `i`-th being `a * i + b`. -/
def dBytes (n a b : Nat) : List UInt8 := (List.range n).map fun i => UInt8.ofNat (a * i + b)

/-- Twenty bytes with `1, 2, 3, 4` at offset 5. -/
def d20 : List UInt8 := dBytes 5 7 9 ++ [1, 2, 3, 4] ++ dBytes 11 3 2

#guard dOut (dCall "checkGenericIsExpected" [] (dSt [])) == some (none, [("x", .i64 1)], [], [])

-- `BEUint32` at offset 5 of a 20-byte cell, and inside a struct field.
#guard dOut (dCall "byteorder.BEUint32" [.hslice 0 [] 5 15 15] (dSt [.arr (d20.map .u8)]))
  == some (some (.u32 0x01020304), [("x", .i64 1)], [], [.arr (d20.map .u8)])
#guard dOut (dCall "byteorder.BEUint32" [.hslice 1 [.fld "k"] 5 4 15]
    (dSt [.arr [], .strct [("n", .i64 3), ("k", .arr (d20.map .u8))]]))
  == some (some (.u32 0x01020304), [("x", .i64 1)], [],
      [.arr [], .strct [("n", .i64 3), ("k", .arr (d20.map .u8))]])
#guard dOut (dCall "byteorder.BEUint32" [.hslice 0 [] 5 15 15] (dSt [.arr (d20.map .u8)]))
  == some (some (.u32 (be32 (d20.getD 5 0) (d20.getD 6 0) (d20.getD 7 0) (d20.getD 8 0))),
      [("x", .i64 1)], [], [.arr (d20.map .u8)])
-- Three bytes: the bounds check stops the call.
#guard match dCall "byteorder.BEUint32" [.hslice 0 [] 5 3 15] (dSt [.arr (d20.map .u8)]) with
  | .error .typeError => true
  | _ => false

/-- 144 bytes. -/
def d144 : List UInt8 := dBytes 144 5 3

-- `BEPutUint32` at offset 37 of a 144-byte cell, and inside a struct field.
#guard dOut (dCall "byteorder.BEPutUint32" [.hslice 0 [] 37 107 107, .u32 0x0a0b0c0d]
    (dSt [.arr (d144.map .u8)]))
  == some (none, [("x", .i64 1)], [], [.arr ((d144.take 37 ++ [10, 11, 12, 13] ++ d144.drop 41).map .u8)])
#guard dOut (dCall "byteorder.BEPutUint32" [.hslice 0 [] 37 107 107, .u32 0x0a0b0c0d]
    (dSt [.arr (d144.map .u8)]))
  == some (none, [("x", .i64 1)], [],
      [.arr ((d144.take 37 ++ beBytes32 0x0a0b0c0d ++ d144.drop (37 + 4)).map .u8)])
#guard dOut (dCall "byteorder.BEPutUint32" [.hslice 1 [.fld "k"] 4 4 16, .u32 0xf1f2f3f4]
    (dSt [.arr [], .strct [("k", .arr (d20.map .u8))]]))
  == some (none, [("x", .i64 1)], [],
      [.arr [], .strct [("k", .arr ((d20.take 4 ++ [0xf1, 0xf2, 0xf3, 0xf4] ++ d20.drop 8).map .u8))]])
-- `len = 3`: the bounds check stops the call before any write.
#guard match dCall "byteorder.BEPutUint32" [.hslice 0 [] 37 3 107, .u32 1] (dSt [.arr (d144.map .u8)]) with
  | .error .typeError => true
  | _ => false

-- `subw` and `rotw`.
#guard dOut (dCall "subw" [.u32 0x00102030] (dSt tableCells))
  == some (some (.u32 0x63cab704), [("x", .i64 1)], [], tableCells)
#guard subwRef 0x00102030 == 0x63cab704
#guard dOut (dCall "rotw" [.u32 0x01020304] (dSt []))
  == some (some (.u32 0x02030401), [("x", .i64 1)], [], [])
#guard rotwRef 0x01020304 == 0x02030401

/-- A key schedule of words `a * i + b`. -/
def dWords (a b : Nat) : List UInt32 := (List.range 60).map fun i => UInt32.ofNat (a * i + b)

/-- The path `&c.block.blockExpanded` gives. -/
def bxQ : List Step := [.fld "block", .fld "blockExpanded"]

-- `roundKeysSize` on a block at a path inside a cell, and on a whole cell.
#guard dOut (dCall "blockExpanded.roundKeysSize" [.hptr 1 bxQ]
    (dSt [.arr [], blockOf (bxValue 12 (dWords 3 1) (dWords 5 2))]))
  == some (some (.i64 52), [("x", .i64 1)], [], [.arr [], blockOf (bxValue 12 (dWords 3 1) (dWords 5 2))])
#guard dOut (dCall "blockExpanded.roundKeysSize" [.hptr 0 []] (dSt [bxValue 10 zeros60 zeros60]))
  == some (some (.i64 (Int64.ofNat (4 * (10 + 1)))), [("x", .i64 1)], [], [bxValue 10 zeros60 zeros60])

-- The three stores through `c = .hptr 1 bxQ`.
/-- The environment of a key-schedule step: `c` and a value `v`. -/
def dEnv : List (String × GoValue) := [("v", .u32 0xdeadbeef), ("c", .hptr 1 bxQ)]

def dHeap : List GoValue := [.arr [], blockOf (bxValue 12 (dWords 3 1) (dWords 5 2))]

/-- A statement's environment, heap and flow. -/
def dSum : Except GoPanic (State × Flow) → Option (List (String × GoValue) × List GoValue × Flow)
  | .ok (st, fl) => some (st.env, st.heap, fl)
  | .error _ => none

#guard dSum (evalStmt (mkSt dEnv ⟨fun _ => #[]⟩ [] dHeap [])
    (.store (.idx (.fld (.deref (.var "c")) "enc") (.lit 7)) (.var "v")) Calls.none 3)
  == some (dEnv, [.arr [], blockOf (bxValue 12 ((dWords 3 1).set 7 0xdeadbeef) (dWords 5 2))],
      .fallthrough)
#guard dSum (evalStmt (mkSt dEnv ⟨fun _ => #[]⟩ [] dHeap [])
    (.store (.idx (.fld (.deref (.var "c")) "dec") (.lit 59)) (.var "v")) Calls.none 3)
  == some (dEnv, [.arr [], blockOf (bxValue 12 (dWords 3 1) ((dWords 5 2).set 59 0xdeadbeef))],
      .fallthrough)
#guard dSum (evalStmt (mkSt dEnv ⟨fun _ => #[]⟩ [] dHeap [])
    (.store (.fld (.deref (.var "c")) "rounds") (.conv .int (.lit 12))) Calls.none 3)
  == some (dEnv, [.arr [], blockOf (bxValue 12 (dWords 3 1) (dWords 5 2))], .fallthrough)
#guard dSum (evalStmt (mkSt dEnv ⟨fun _ => #[]⟩ [] [.arr [], blockOf (bxValue 0 zeros60 zeros60)] [])
    (.store (.fld (.deref (.var "c")) "rounds") (.conv .int (.lit 12))) Calls.none 3)
  == some (dEnv, [.arr [], blockOf (bxValue 12 zeros60 zeros60)], .fallthrough)
-- An index of 60 is past the end.
#guard (dSum (evalStmt (mkSt dEnv ⟨fun _ => #[]⟩ [] dHeap [])
    (.store (.idx (.fld (.deref (.var "c")) "enc") (.lit 60)) (.var "v")) Calls.none 3)).isNone
-- The block put back at its place, as `modP` does it.
#guard modP (.arr dHeap) (.idx 1 :: bxQ) (fun _ => some (bxValue 12 ((dWords 3 1).set 7 0xdeadbeef) (dWords 5 2)))
  == some (.arr [.arr [], blockOf (bxValue 12 ((dWords 3 1).set 7 0xdeadbeef) (dWords 5 2))])
-- Two writes at one place are the second.
#guard (modP (.arr dHeap) (.idx 1 :: bxQ) (fun _ => some (bxValue 1 zeros60 zeros60))).bind
    (fun v => modP v (.idx 1 :: bxQ) (fun _ => some (bxValue 2 zeros60 zeros60)))
  == modP (.arr dHeap) (.idx 1 :: bxQ) (fun _ => some (bxValue 2 zeros60 zeros60))

/-! ## Expressions and lists -/

/-- A conversion of an expression that is not a bare constant. -/
theorem evalExpr_conv_nonlit (st : State) (t : GoType) (x : GoExpr) (h : litLike x = none) :
    evalExpr st (.conv t x) = (evalExpr st x).bind (convVal t) := by
  simp only [evalExpr, h]
  rfl

/-- `l << n` for a constant count. -/
theorem evalExpr_shl_lit (st : State) (l : GoExpr) (n : Nat) (hn : n < 2 ^ 64) :
    evalExpr st (.bin .shl l (.lit n)) = (evalExpr st l).bind fun a => shlVal a n := by
  simp only [evalExpr, natOperand, litLike, hn, ite_true]
  cases evalExpr st l <;> rfl

/-- `l | r` on two operands that are not bare constants. -/
theorem evalExpr_or_nonlit (st : State) (l r : GoExpr) (hl : litLike l = none)
    (hr : litLike r = none) :
    evalExpr st (.bin .or l r)
      = (evalExpr st l).bind fun a => (evalExpr st r).bind fun b => binVal .or a b :=
  evalExpr_bin_plain st .or l r hl hr nofun nofun

/-- A constant below `2^63` given the type `int`. -/
theorem coerceLit_i64 (n : Nat) (h : n < 2 ^ 63) (v : Int64) :
    coerceLit n (.i64 v) = some (.i64 (Int64.ofNat n)) := by
  simp [coerceLit, h]

/-- `setNth?` of a mapped list within its length. -/
theorem setNth?_map_set {α β : Type} (f : α → β) :
    ∀ (l : List α) (i : Nat) (b : α), i < l.length → setNth? (l.map f) i (f b) = some ((l.set i b).map f)
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => rfl
  | x :: as, i + 1, b, h => by
      simp only [List.length_cons] at h
      simp [setNth?, setNth?_map_set f as i b (by omega)]

/-- A successful `readRange` has the length asked for. -/
theorem readRange_len {st : State} {c : Nat} {q : List Step} {off n : Nat} {vs : List GoValue}
    (h : readRange st c q off n = some vs) : vs.length = n := by
  obtain ⟨_, es, _, _, hl, rfl⟩ := readRange_inv h
  simp only [List.length_take, List.length_drop]
  omega

/-- A write to a heap location, given as the change of the heap read as one
    array. -/
theorem writeLoc_heap_modP (st : State) (c : Nat) (p : List Step) (v : GoValue)
    (hp' : List GoValue) (h : modP (.arr st.heap) (.idx c :: p) (wleaf v) = some (.arr hp')) :
    writeLoc st (.heap c p) v = some { st with heap := hp' } := by
  rcases modP_cons h with ⟨es, i, x, e1, es', h1, h2, h3, h4, h5, h6⟩ | ⟨_, _, _, _, _, h1, _⟩
  · cases h1; cases h2; cases h6
    exact writeLoc_heap_path st c p x v e1 hp' h3 (by rw [writePath_eq_modP]; exact h4) h5
  · cases h1

/-- `sbox0[ix]` through a local bound to the table's cell, with the tables in
    place. -/
theorem sbox0_read (e : List (String × GoValue)) (s : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (x : String) (ix : GoExpr) (j : Nat)
    (hx : e.lookup x = some (.hptr 1 [])) (hT : TablesOK hp g)
    (hk : natOperand ix (evalExpr (mkSt e s fs hp g) ix) = some j) (hj : j < 256) :
    evalExpr (mkSt e s fs hp g) (.load (.idx (.deref (.var x)) ix)) = some (.u8 (sbox0n j)) := by
  have hc : nth? (mkSt e s fs hp g).heap 1 = some (.arr (sbox0L.map .u8)) := by
    show nth? hp 1 = _
    rw [hT.cell 1 (by omega)]
    rfl
  rw [evalExpr_load_deref_idx _ x 1 _ ix j hx hc hk]
  exact nth?_map_getD _ _ _ _ (by rw [sbox0L_length]; exact hj)

/-- The block with word `i` of `enc` replaced. -/
theorem modP_bx_enc (Nr : Nat) (enc dec : List UInt32) (i : Nat) (v : UInt32)
    (hi : i < enc.length) :
    modP (bxValue Nr enc dec) [.fld "enc", .idx i] (wleaf (.u32 v))
      = some (bxValue Nr (enc.set i v) dec) := by
  simp [bxValue, modP, wleaf, sameKind, List.lookup, setField?, nth?_map_getD _ enc i 0 hi,
    setNth?_map_set _ enc i v hi]

/-- The block with word `i` of `dec` replaced. -/
theorem modP_bx_dec (Nr : Nat) (enc dec : List UInt32) (i : Nat) (v : UInt32)
    (hi : i < dec.length) :
    modP (bxValue Nr enc dec) [.fld "dec", .idx i] (wleaf (.u32 v))
      = some (bxValue Nr enc (dec.set i v)) := by
  simp [bxValue, modP, wleaf, sameKind, List.lookup, setField?, nth?_map_getD _ dec i 0 hi,
    setNth?_map_set _ dec i v hi]

/-- The block with its round count replaced. -/
theorem modP_bx_rounds (Nr : Nat) (enc dec : List UInt32) (r : Nat) :
    modP (bxValue Nr enc dec) [.fld "rounds"] (wleaf (.i64 (Int64.ofNat r)))
      = some (bxValue r enc dec) := by
  simp [bxValue, modP, wleaf, sameKind, List.lookup, setField?]

/-! ## The calls -/

/-- `byte(v >> n)` for a `uint32` `v`, `n < 32`. -/
theorem evalExpr_byte_shr32 (st : State) (v : UInt32) (n : Nat)
    (hv : st.env.lookup "v" = some (.u32 v)) (hn : n < 32) :
    evalExpr st (.conv .byte (.bin .shr (.var "v") (.lit n)))
      = some (.u8 (u32_to_u8 (v >>> UInt32.ofNat n))) := by
  have h64 : n < 2 ^ 64 := by omega
  have hn' : ¬ (32 ≤ n) := by omega
  simp [evalExpr, litLike, natOperand, hv, shrVal, h64, hn', convVal]

/-- `byte(v)` for a `uint32` `v`. -/
theorem evalExpr_byte_v32 (st : State) (v : UInt32) (hv : st.env.lookup "v" = some (.u32 v)) :
    evalExpr st (.conv .byte (.var "v")) = some (.u8 (u32_to_u8 v)) := by
  simp [evalExpr, litLike, hv, convVal]

/-- `BEPutUint32`'s four stores are `writeRange` of the four bytes at `off`. -/
theorem put4_run (st st' : State) (env0 : List (String × GoValue)) (c : Nat) (q : List Step)
    (off len cap : Nat) (v : UInt32) (calls : Calls) (fuel : Nat)
    (henv : st.env = env0) (hp : env0.lookup "b" = some (.hslice c q off len cap))
    (hv : env0.lookup "v" = some (.u32 v)) (h4 : 4 ≤ len)
    (hw : writeRange c q st off ((beBytes32 v).map .u8) = some st') :
    evalStmtList st (bePutUint32Body.drop 1) calls fuel = .ok (st', .fallthrough) := by
  simp only [beBytes32, List.map_cons, List.map_nil, writeRange_cons] at hw
  obtain ⟨s1, w1, hw⟩ := Go.Gate.Sha512Put.bind_eq_some_inv hw
  obtain ⟨s2, w2, hw⟩ := Go.Gate.Sha512Put.bind_eq_some_inv hw
  obtain ⟨s3, w3, hw⟩ := Go.Gate.Sha512Put.bind_eq_some_inv hw
  obtain ⟨s4, w4, hw⟩ := Go.Gate.Sha512Put.bind_eq_some_inv hw
  simp only [writeRange, Option.some.injEq] at hw
  subst hw
  have e1 := (Go.Gate.Sha512Put.writeLoc_heap_env w1).trans henv
  have e2 := (Go.Gate.Sha512Put.writeLoc_heap_env w2).trans e1
  have e3 := (Go.Gate.Sha512Put.writeLoc_heap_env w3).trans e2
  have v0 : st.env.lookup "v" = some (.u32 v) := by rw [henv]; exact hv
  have v1 : s1.env.lookup "v" = some (.u32 v) := by rw [e1]; exact hv
  have v2 : s2.env.lookup "v" = some (.u32 v) := by rw [e2]; exact hv
  have v3 : s3.env.lookup "v" = some (.u32 v) := by rw [e3]; exact hv
  rw [show bePutUint32Body.drop 1 =
      [.store (.sliceIdx (.var "b") (.lit 0)) (.conv .byte (.bin .shr (.var "v") (.lit 24))),
       .store (.sliceIdx (.var "b") (.lit 1)) (.conv .byte (.bin .shr (.var "v") (.lit 16))),
       .store (.sliceIdx (.var "b") (.lit 2)) (.conv .byte (.bin .shr (.var "v") (.lit 8))),
       .store (.sliceIdx (.var "b") (.lit 3)) (.conv .byte (.var "v"))] from rfl,
    Go.Gate.Sha512Put.put_store st s1 env0 c q off len cap 0 _ _ _ calls fuel henv hp (by omega)
      (by omega) (evalExpr_byte_shr32 st v 24 v0 (by omega)) w1,
    Go.Gate.Sha512Put.put_store s1 s2 env0 c q off len cap 1 _ _ _ calls fuel e1 hp (by omega)
      (by omega) (evalExpr_byte_shr32 s1 v 16 v1 (by omega)) w2,
    Go.Gate.Sha512Put.put_store s2 s3 env0 c q off len cap 2 _ _ _ calls fuel e2 hp (by omega)
      (by omega) (evalExpr_byte_shr32 s2 v 8 v2 (by omega)) w3,
    Go.Gate.Sha512Put.put_store s3 s4 env0 c q off len cap 3 _ _ _ calls fuel e3 hp (by omega)
      (by omega) (evalExpr_byte_v32 s3 v v3) w4]
  simp only [evalStmtList]

/-- The environment `subw`'s body ends with: the four table pointers and the
    four bytes read. -/
def subwEnv (w : UInt32) : List (String × GoValue) :=
  [("%t7", .u8 (sbox0n (w &&& 255).toNat)), ("%t6", .hptr 1 []),
   ("%t5", .u8 (sbox0n (w >>> 8 &&& 255).toNat)), ("%t4", .hptr 1 []),
   ("%t3", .u8 (sbox0n (w >>> 16 &&& 255).toNat)), ("%t2", .hptr 1 []),
   ("%t1", .u8 (sbox0n (w >>> 24).toNat)), ("%t0", .hptr 1 []), ("w", .u32 w)]

/-- `subw`'s body, with the tables in place. -/
theorem subw_body (w : UInt32) (s : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (calls : Calls) (fuel : Nat)
    (hT : TablesOK hp g) :
    evalStmtList (mkSt [("w", .u32 w)] s fs hp g) subwBody calls fuel
      = .ok (mkSt (subwEnv w) s fs hp g, .returned (some (.u32 (subwRef w)))) := by
  have hg : g.lookup "sbox0" = some 1 := hT.lookup "sbox0" 1 (by simp [tableIdx, tableGlobals])
  have k0 : (w >>> 24).toNat < 256 := shr24_lt w
  have k1 : (w >>> 16 &&& 255).toNat < 256 := by rw [toNat_and255]; exact UInt8.toNat_lt _
  have k2 : (w >>> 8 &&& 255).toNat < 256 := by rw [toNat_and255]; exact UInt8.toNat_lt _
  have k3 : (w &&& 255).toNat < 256 := by rw [toNat_and255]; exact UInt8.toNat_lt _
  have hv : evalExpr (mkSt (subwEnv w) s fs hp g)
      (.bin .or
        (.bin .or
          (.bin .or (.bin .shl (.conv .uint32 (.var "%t1")) (.lit 24))
            (.bin .shl (.conv .uint32 (.var "%t3")) (.lit 16)))
          (.bin .shl (.conv .uint32 (.var "%t5")) (.lit 8)))
        (.conv .uint32 (.var "%t7"))) = some (.u32 (subwRef w)) := by
    simp [evalExpr, mkSt, subwEnv, List.lookup, litLike, natOperand, convVal, u8_to_u32, shlVal,
      binVal, applyIntOp, u32Ops, subwRef]
  have hret := ret_S (e := subwEnv w) (s := s) (fs := fs) (hp := hp) (g := g) _ _ calls fuel hv rfl
  rw [subwBody,
    evalStmtList_cons _ _ _ _ _ _
      (define_global_S (e := [("w", .u32 w)]) (s := s) (fs := fs) (hp := hp) "%t0" "sbox0" 1
        calls fuel hg),
    evalStmtList_cons _ _ _ _ _ _
      (define_val_S (e := [("%t0", .hptr 1 []), ("w", .u32 w)]) (s := s) (fs := fs) (hp := hp)
        (g := g) "%t1" _ _ calls fuel
        (sbox0_read _ s fs hp g "%t0" _ _ rfl hT
          (by simp [natOperand, litLike, evalExpr, mkSt, List.lookup, shrVal, countOf]) k0) rfl),
    evalStmtList_cons _ _ _ _ _ _
      (define_global_S (e := [("%t1", .u8 (sbox0n (w >>> 24).toNat)), ("%t0", .hptr 1 []),
        ("w", .u32 w)]) (s := s) (fs := fs) (hp := hp) "%t2" "sbox0" 1 calls fuel hg),
    evalStmtList_cons _ _ _ _ _ _
      (define_val_S (e := [("%t2", .hptr 1 []), ("%t1", .u8 (sbox0n (w >>> 24).toNat)),
        ("%t0", .hptr 1 []), ("w", .u32 w)]) (s := s) (fs := fs) (hp := hp) (g := g) "%t3" _ _
        calls fuel
        (sbox0_read _ s fs hp g "%t2" _ _ rfl hT
          (by simp [natOperand, litLike, evalExpr, mkSt, List.lookup, shrVal, countOf, binVal,
            applyIntOp, u32Ops, coerceLit]) k1) rfl),
    evalStmtList_cons _ _ _ _ _ _
      (define_global_S (e := [("%t3", .u8 (sbox0n (w >>> 16 &&& 255).toNat)), ("%t2", .hptr 1 []),
        ("%t1", .u8 (sbox0n (w >>> 24).toNat)), ("%t0", .hptr 1 []), ("w", .u32 w)]) (s := s)
        (fs := fs) (hp := hp) "%t4" "sbox0" 1 calls fuel hg),
    evalStmtList_cons _ _ _ _ _ _
      (define_val_S (e := [("%t4", .hptr 1 []), ("%t3", .u8 (sbox0n (w >>> 16 &&& 255).toNat)),
        ("%t2", .hptr 1 []), ("%t1", .u8 (sbox0n (w >>> 24).toNat)), ("%t0", .hptr 1 []),
        ("w", .u32 w)]) (s := s) (fs := fs) (hp := hp) (g := g) "%t5" _ _ calls fuel
        (sbox0_read _ s fs hp g "%t4" _ _ rfl hT
          (by simp [natOperand, litLike, evalExpr, mkSt, List.lookup, shrVal, countOf, binVal,
            applyIntOp, u32Ops, coerceLit]) k2) rfl),
    evalStmtList_cons _ _ _ _ _ _
      (define_global_S (e := [("%t5", .u8 (sbox0n (w >>> 8 &&& 255).toNat)), ("%t4", .hptr 1 []),
        ("%t3", .u8 (sbox0n (w >>> 16 &&& 255).toNat)), ("%t2", .hptr 1 []),
        ("%t1", .u8 (sbox0n (w >>> 24).toNat)), ("%t0", .hptr 1 []), ("w", .u32 w)]) (s := s)
        (fs := fs) (hp := hp) "%t6" "sbox0" 1 calls fuel hg),
    evalStmtList_cons _ _ _ _ _ _
      (define_val_S (e := [("%t6", .hptr 1 []), ("%t5", .u8 (sbox0n (w >>> 8 &&& 255).toNat)),
        ("%t4", .hptr 1 []), ("%t3", .u8 (sbox0n (w >>> 16 &&& 255).toNat)), ("%t2", .hptr 1 []),
        ("%t1", .u8 (sbox0n (w >>> 24).toNat)), ("%t0", .hptr 1 []), ("w", .u32 w)]) (s := s)
        (fs := fs) (hp := hp) (g := g) "%t7" _ _ calls fuel
        (sbox0_read _ s fs hp g "%t6" _ _ rfl hT
          (by simp [natOperand, litLike, evalExpr, mkSt, List.lookup, countOf, binVal,
            applyIntOp, u32Ops, coerceLit]) k3) rfl)]
  simp only [evalStmtList, subwEnv] at hret ⊢
  simp only [hret, bind, Except.bind]

section Calls

variable (n : Nat) (st : State)

/-- `checkGenericIsExpected()`: nothing. -/
theorem checkGeneric_call :
    invoke aesProg (callWith aesProg n) "checkGenericIsExpected" [] st = .ok (none, st) :=
  invoke_S aesProg (callWith aesProg n) "checkGenericIsExpected" { params := [], body := [] } [] st
    none [] [] st.heap lookup_checkGenericIsExpected rfl rfl
    (evalStmts_of_fallthrough _ _ _ _ _ (by simp only [evalStmtList]))

/-- `byteorder.BEUint32(b)` on a slice of four bytes or more: the
    big-endian word of its first four. -/
theorem beUint32_call (c : Nat) (q : List Step) (off len cap : Nat) (bs : List UInt8)
    (hr : readRange st c q off len = some (bs.map .u8)) (h4 : 4 ≤ len) :
    invoke aesProg (callWith aesProg n) "byteorder.BEUint32" [.hslice c q off len cap] st
      = .ok (some (.u32 (be32 (bs.getD 0 0) (bs.getD 1 0) (bs.getD 2 0) (bs.getD 3 0))), st) := by
  have hbl : bs.length = len := by simpa using readRange_len hr
  have hidx : ∀ (e' : List (String × GoValue)) (k : Nat),
      e'.lookup "b" = some (.hslice c q off len cap) → k < 4 →
      evalExpr (mkSt e' st.store (st.frames ++ [st.env]) st.heap st.globals)
        (.conv .uint32 (.index (.var "b") (.lit k))) = some (.u32 (bs.getD k 0).toUInt32) := by
    intro e' k hb hk
    have hR : readRange (mkSt e' st.store (st.frames ++ [st.env]) st.heap st.globals) c q off len
        = some (bs.map .u8) := (readRange_of_heap_eq _ st rfl c q off len).trans hr
    rw [evalExpr_conv_nonlit _ _ _ rfl,
      evalExpr_index_hslice_nat _ "b" c q off len cap _ (.lit k) k hb hR
        (by simp [natOperand, litLike]; omega) (by omega),
      nth?_map_getD _ _ _ 0 (by omega)]
    rfl
  have hdef : evalStmt (mkSt [("b", .hslice c q off len cap)] st.store (st.frames ++ [st.env])
      st.heap st.globals) (.define "%t0" (.index (.var "b") (.lit 3))) (callWith aesProg n)
      defaultLoopFuel = .ok (mkSt [("%t0", .u8 (bs.getD 3 0)), ("b", .hslice c q off len cap)]
        st.store (st.frames ++ [st.env]) st.heap st.globals, .fallthrough) := by
    refine define_val_S "%t0" _ _ _ _ ?_ rfl
    have hR : readRange (mkSt [("b", .hslice c q off len cap)] st.store (st.frames ++ [st.env])
        st.heap st.globals) c q off len = some (bs.map .u8) :=
      (readRange_of_heap_eq _ st rfl c q off len).trans hr
    rw [evalExpr_index_hslice_nat _ "b" c q off len cap _ (.lit 3) 3 rfl hR
        (by simp [natOperand, litLike]) (by omega),
      nth?_map_getD _ _ _ 0 (by omega)]
  have hv : evalExpr (mkSt [("%t0", .u8 (bs.getD 3 0)), ("b", .hslice c q off len cap)]
      st.store (st.frames ++ [st.env]) st.heap st.globals)
      (.bin .or
        (.bin .or
          (.bin .or (.conv .uint32 (.index (.var "b") (.lit 3)))
            (.bin .shl (.conv .uint32 (.index (.var "b") (.lit 2))) (.lit 8)))
          (.bin .shl (.conv .uint32 (.index (.var "b") (.lit 1))) (.lit 16)))
        (.bin .shl (.conv .uint32 (.index (.var "b") (.lit 0))) (.lit 24)))
      = some (.u32 (be32 (bs.getD 0 0) (bs.getD 1 0) (bs.getD 2 0) (bs.getD 3 0))) := by
    rw [evalExpr_or_nonlit _ _ _ rfl rfl, evalExpr_or_nonlit _ _ _ rfl rfl,
      evalExpr_or_nonlit _ _ _ rfl rfl, evalExpr_shl_lit _ _ 24 (by omega),
      evalExpr_shl_lit _ _ 16 (by omega), evalExpr_shl_lit _ _ 8 (by omega),
      hidx _ 0 rfl (by omega), hidx _ 1 rfl (by omega), hidx _ 2 rfl (by omega),
      hidx _ 3 rfl (by omega)]
    rfl
  have hret := ret_S (e := [("%t0", .u8 (bs.getD 3 0)), ("b", .hslice c q off len cap)])
    (s := st.store) (fs := st.frames ++ [st.env]) (hp := st.heap) (g := st.globals) _ _
    (callWith aesProg n) defaultLoopFuel hv rfl
  exact invoke_S aesProg (callWith aesProg n) "byteorder.BEUint32" _ _ st _
    [("b", .hslice c q off len cap)] [("%t0", .u8 (bs.getD 3 0)), ("b", .hslice c q off len cap)]
    st.heap lookup_beUint32 beUint32_distinct rfl
    (evalStmts_of_returned _ _ _ _ _ _ (by
      rw [show ({ params := beGetParams, body := beUint32Body } : GoFunc).body = beUint32Body
        from rfl, beUint32Body, evalStmtList_cons _ _ _ _ _ _ hdef]
      simp only [evalStmtList, hret, bind, Except.bind]))

/-- `byteorder.BEUint32(b)` on a slice shorter than four bytes stops at the
    bounds check `_ = b[3]`. -/
theorem beUint32_short (c : Nat) (q : List Step) (off len cap : Nat) (bs : List UInt8)
    (_hr : readRange st c q off len = some (bs.map .u8)) (h4 : len < 4) :
    invoke aesProg (callWith aesProg n) "byteorder.BEUint32" [.hslice c q off len cap] st
      = .error .typeError := by
  let env : List (String × GoValue) := [("b", .hslice c q off len cap)]
  let st0 : State := { st with env := env, frames := st.frames ++ [st.env] }
  have hidx : evalExpr st0 (.index (.var "b") (.lit 3)) = none := by
    simp [st0, env, evalExpr, natOperand, litLike, sliceElemLoc, show ¬ 3 < len by omega]
  have hdef : evalStmt st0 (.define "%t0" (.index (.var "b") (.lit 3))) (callWith aesProg n)
      defaultLoopFuel = .error .typeError := by
    simp [evalStmt, evalRhs, hidx, reqVal, bind, Except.bind]
  have hb : evalStmts st0 beUint32Body (callWith aesProg n) = .error .typeError := by
    simp only [evalStmts, beUint32Body, evalStmtList, hdef, bind, Except.bind]
  exact Go.Gate.Sha512Put.invoke_error aesProg (callWith aesProg n) _
    { params := beGetParams, body := beUint32Body } _ st env _ lookup_beUint32 beUint32_distinct
    rfl hb

/-- `byteorder.BEPutUint32(b, v)` on a slice of four bytes or more of a byte
    array at heap cell `c`, path `q`: the array becomes
    `bs.take off ++ beBytes32 v ++ bs.drop (off + 4)`, nothing else changes,
    and the call returns nothing. -/
theorem bePutUint32_call (c : Nat) (q : List Step) (off len cap : Nat) (bs : List UInt8)
    (v : UInt32)
    (hc : readPath (.arr st.heap) (.idx c :: q) = some (.arr (bs.map .u8)))
    (h4 : 4 ≤ len) (hl : off + len ≤ bs.length) :
    ∃ heap',
      modP (.arr st.heap) (.idx c :: q)
        (fun _ => some (.arr ((bs.take off ++ beBytes32 v ++ bs.drop (off + 4)).map .u8)))
          = some (.arr heap') ∧
      readPath (.arr heap') (.idx c :: q)
        = some (.arr ((bs.take off ++ beBytes32 v ++ bs.drop (off + 4)).map .u8)) ∧
      invoke aesProg (callWith aesProg n) "byteorder.BEPutUint32"
          [.hslice c q off len cap, .u32 v] st
        = .ok (none, { st with heap := heap' }) := by
  obtain ⟨heap', hh⟩ := Go.Gate.Sha512Put.modP_heap_of_read st.heap c q _
    (.arr ((bs.take off ++ beBytes32 v ++ bs.drop (off + 4)).map .u8)) hc
  obtain ⟨a, b, -, hb, hr⟩ := readPath_modP _ _ _ _ hh
  simp only [Option.some.injEq] at hb
  subst hb
  refine ⟨heap', hh, hr, ?_⟩
  rw [readPath_arr] at hc
  obtain ⟨x0, hx0, hq⟩ := Go.Gate.Sha512Put.bind_eq_some_inv hc
  rcases modP_cons hh with ⟨es, i, x, e1, es', m1, m2, m3, m4, m5, m6⟩ | ⟨_, _, _, _, _, m1, _⟩
  rotate_left
  · cases m1
  cases m1; cases m2; cases m6
  rw [hx0] at m3; cases m3
  let env : List (String × GoValue) := [("b", .hslice c q off len cap), ("v", .u32 v)]
  let st0 : State := { st with env := env, frames := st.frames ++ [st.env] }
  have hr0 : readRange st0 c q off len = some (((bs.map GoValue.u8).drop off).take len) :=
    readRange_eq st0 c q off len x0 _ hx0 hq (by simp; omega)
  have hidx : evalExpr st0 (.index (.var "b") (.lit 3)) = some (.u8 (bs[off + 3]'(by omega))) := by
    rw [evalExpr_index_hslice_nat st0 "b" c q off len cap _ (.lit 3) 3 rfl hr0
      (by simp [natOperand, litLike]) (by omega), nth?_eq_getElem?]
    simp [List.getElem?_drop, show 3 < len by omega]
  have hdef := define_val_eq st0 "%t0" _ _ (callWith aesProg n) defaultLoopFuel hidx rfl
  let st1 : State := { st0 with env := ("%t0", .u8 (bs[off + 3]'(by omega))) :: st0.env }
  have hw : writeRange c q st1 off ((beBytes32 v).map .u8) = some { st1 with heap := heap' } := by
    refine writeRange_splice c q _ st1 off x0 (bs.map .u8) e1 heap' hx0 hq ?_ ?_ ?_ m5
    · simp [beBytes32]; omega
    · have hk : ((bs.map GoValue.u8).drop off).take ((beBytes32 v).map GoValue.u8).length
          = ((bs.drop off).take 4).map GoValue.u8 := by
        simp [beBytes32, List.map_drop, List.map_take]
      rw [hk]
      exact Go.Gate.Sha512Put.sameKindList_u8 _ _ (by simp [beBytes32]; omega)
    · have hs : (bs.map GoValue.u8).take off ++ (beBytes32 v).map GoValue.u8 ++
          (bs.map GoValue.u8).drop (off + ((beBytes32 v).map GoValue.u8).length)
          = (bs.take off ++ beBytes32 v ++ bs.drop (off + 4)).map GoValue.u8 := by
        simp [beBytes32, List.map_take, List.map_drop]
      rw [hs]
      exact m4
  have hst := put4_run st1 _ st1.env c q off len cap v (callWith aesProg n) defaultLoopFuel rfl rfl
    rfl h4 hw
  have hb : evalStmts st0 bePutUint32Body (callWith aesProg n)
      = .ok ({ st1 with heap := heap' }, none) := by
    refine evalStmts_of_fallthrough _ _ _ _ _ ?_
    rw [show bePutUint32Body = .define "%t0" (.index (.var "b") (.lit 3)) :: bePutUint32Body.drop 1
      from rfl, evalStmtList_cons _ _ _ _ _ _ hdef]
    exact hst
  exact (invoke_eq aesProg (callWith aesProg n) _ { params := bePutParams, body := bePutUint32Body }
    _ st _ none env lookup_bePutUint32 bePutUint32_distinct rfl hb rfl).trans rfl

/-- `subw(w)`, with the tables in place. -/
theorem subw_call (w : UInt32) (hT : TablesOK st.heap st.globals) :
    invoke aesProg (callWith aesProg n) "subw" [.u32 w] st = .ok (some (.u32 (subwRef w)), st) :=
  invoke_S aesProg (callWith aesProg n) "subw" _ [.u32 w] st _ [("w", .u32 w)] (subwEnv w) st.heap
    lookup_subw subw_distinct rfl
    (evalStmts_of_returned _ _ _ _ _ _
      (subw_body w st.store (st.frames ++ [st.env]) st.heap st.globals _ _ hT))

/-- `rotw(w)`. -/
theorem rotw_call (w : UInt32) :
    invoke aesProg (callWith aesProg n) "rotw" [.u32 w] st = .ok (some (.u32 (rotwRef w)), st) := by
  have hv : evalExpr (mkSt [("w", .u32 w)] st.store (st.frames ++ [st.env]) st.heap st.globals)
      (.bin .or (.bin .shl (.var "w") (.lit 8)) (.bin .shr (.var "w") (.lit 24)))
      = some (.u32 (rotwRef w)) := by
    simp [evalExpr, mkSt, litLike, natOperand, shlVal, shrVal, binVal, applyIntOp, u32Ops, rotwRef]
  have hret := ret_S (e := [("w", .u32 w)]) (s := st.store) (fs := st.frames ++ [st.env])
    (hp := st.heap) (g := st.globals) _ _ (callWith aesProg n) defaultLoopFuel hv rfl
  exact invoke_S aesProg (callWith aesProg n) "rotw" _ [.u32 w] st _ [("w", .u32 w)]
    [("w", .u32 w)] st.heap lookup_rotw rotw_distinct rfl
    (evalStmts_of_returned _ _ _ _ _ _ (by simp only [rotwBody, evalStmtList, hret, bind, Except.bind]))

/-- `b.roundKeysSize()` for an expanded block at cell `cb`, path `q`. -/
theorem roundKeysSize_call (cb : Nat) (q : List Step) (Nr : Nat) (enc dec : List UInt32)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (bxValue Nr enc dec)) (hNr : Nr ≤ 14) :
    invoke aesProg (callWith aesProg n) "blockExpanded.roundKeysSize" [.hptr cb q] st
      = .ok (some (.i64 (Int64.ofNat (4 * (Nr + 1)))), st) := by
  have hl : evalExpr (mkSt [("b", .hptr cb q)] st.store (st.frames ++ [st.env]) st.heap st.globals)
      (.load (.fld (.deref (.var "b")) "rounds")) = some (.i64 (Int64.ofNat Nr)) := by
    rw [evalExpr_load_field_at
      (mkSt [("b", .hptr cb q)] st.store (st.frames ++ [st.env]) st.heap st.globals) "b" "rounds"
      cb q _ rfl hb]
    simp [List.lookup]
  have h1 := (i64_small Nr (by omega) 1 (by omega)).1
  have h2 := (i64_small (Nr + 1) (by omega) 4 (by omega)).2.2.1
  have hv : evalExpr (mkSt [("b", .hptr cb q)] st.store (st.frames ++ [st.env]) st.heap st.globals)
      (.bin .mul (.bin .add (.load (.fld (.deref (.var "b")) "rounds")) (.lit 1)) (.lit 4))
      = some (.i64 (Int64.ofNat (4 * (Nr + 1)))) := by
    rw [evalExpr_bin_litr _ .mul _ 4 rfl nofun nofun, evalExpr_bin_litr _ .add _ 1 rfl nofun nofun,
      hl]
    simp only [Option.bind_some, coerceLit_i64 1 (by omega), h1, coerceLit_i64 4 (by omega), h2]
    rw [Nat.mul_comm]
  have hret := ret_S (e := [("b", .hptr cb q)]) (s := st.store) (fs := st.frames ++ [st.env])
    (hp := st.heap) (g := st.globals) _ _ (callWith aesProg n) defaultLoopFuel hv rfl
  exact invoke_S aesProg (callWith aesProg n) _ _ [.hptr cb q] st _ [("b", .hptr cb q)]
    [("b", .hptr cb q)] st.heap lookup_roundKeysSize roundKeysSize_distinct rfl
    (evalStmts_of_returned _ _ _ _ _ _ (by simp only [rksBody, evalStmtList, hret, bind, Except.bind]))

end Calls

/-! ## The block's stores -/

/-- What a heap holds after a block was put at `(cb, q)`: the block there,
    every other cell as it was, and the cells before `cb` as they were. -/
theorem modP_block_after (hp hp' : List GoValue) (cb : Nat) (q : List Step) (v : GoValue)
    (h : modP (.arr hp) (.idx cb :: q) (fun _ => some v) = some (.arr hp')) :
    readPath (.arr hp') (.idx cb :: q) = some v ∧ (∀ c, c ≠ cb → nth? hp' c = nth? hp c) ∧
      (∀ n, n ≤ cb → hp'.take n = hp.take n) := by
  obtain ⟨a, b, -, hb, hr⟩ := readPath_modP _ _ _ _ h
  simp only [Option.some.injEq] at hb
  subst hb
  refine ⟨hr, ?_, fun n hn => modP_heap_take hp hp' cb q _ n hn h⟩
  intro c hc
  rcases modP_cons h with ⟨es, i, x, e1, es', h1, h2, _, _, h5, h6⟩ | ⟨_, _, _, _, _, h1, _⟩
  · cases h1; cases h2; cases h6
    rw [nth?_setNth? _ _ _ _ _ h5]
    simp [Ne.symm hc]
  · cases h1

/-- Two values put at one place in turn: the second, put once. -/
theorem modP_const_trans (hp hp1 hp2 : List GoValue) (c : Nat) (q : List Step) (v1 v2 : GoValue)
    (h1 : modP (.arr hp) (.idx c :: q) (fun _ => some v1) = some (.arr hp1))
    (h2 : modP (.arr hp1) (.idx c :: q) (fun _ => some v2) = some (.arr hp2)) :
    modP (.arr hp) (.idx c :: q) (fun _ => some v2) = some (.arr hp2) := by
  rw [modP_modP _ _ _ _ _ h1] at h2
  simpa using h2

section Stores

variable {e : List (String × GoValue)} {s : Store} {fs : List (List (String × GoValue))}
  {hp : List GoValue} {g : List (String × Nat)}

/-- `c.enc[k] = ex`: word `i` of `enc` becomes `v`. -/
theorem store_enc_at (cb : Nat) (q : List Step) (Nr : Nat) (enc dec : List UInt32)
    (k ex : GoExpr) (i : Nat) (v : UInt32) (calls : Calls) (fuel : Nat)
    (hc : e.lookup "c" = some (.hptr cb q))
    (hb : readPath (.arr hp) (.idx cb :: q) = some (bxValue Nr enc dec))
    (hk : natOperand k (evalExpr (mkSt e s fs hp g) k) = some i) (hi : i < 60)
    (hl : enc.length = 60) (hv : evalExpr (mkSt e s fs hp g) ex = some (.u32 v)) :
    ∃ hp', modP (.arr hp) (.idx cb :: q) (fun _ => some (bxValue Nr (enc.set i v) dec))
        = some (.arr hp') ∧
      evalStmt (mkSt e s fs hp g) (.store (.idx (.fld (.deref (.var "c")) "enc") k) ex) calls fuel
        = .ok (mkSt e s fs hp' g, .fallthrough) := by
  have hlen : i < enc.length := by omega
  obtain ⟨hp', hm⟩ := Go.Gate.Sha512Put.modP_heap_of_read hp cb q _
    (bxValue Nr (enc.set i v) dec) hb
  refine ⟨hp', hm, ?_⟩
  have hc' : (mkSt e s fs hp g).env.lookup "c" = some (.hptr cb q) := hc
  have hres : resolvePlace (mkSt e s fs hp g) (.idx (.fld (.deref (.var "c")) "enc") k)
      = some (.heap cb (q ++ [.fld "enc", .idx i])) := by
    simp [resolvePlace, evalExpr, hc', hk, Loc.push]
  have hw : writeLoc (mkSt e s fs hp g) (.heap cb (q ++ [.fld "enc", .idx i])) (.u32 v)
      = some (mkSt e s fs hp' g) := by
    refine writeLoc_heap_modP (mkSt e s fs hp g) cb _ (.u32 v) hp' ?_
    show modP (.arr hp) (.idx cb :: (q ++ [.fld "enc", .idx i])) (wleaf (.u32 v)) = some (.arr hp')
    rw [← List.cons_append, modP_append,
      modP_congr_at (.idx cb :: q) (.arr hp) (bxValue Nr enc dec) _
        (fun _ => some (bxValue Nr (enc.set i v) dec)) hb (modP_bx_enc Nr enc dec i v hlen)]
    exact hm
  exact store_S _ _ (.u32 v) _ hp' calls fuel hv rfl hres hw

/-- `c.dec[k] = ex`: word `i` of `dec` becomes `v`. -/
theorem store_dec_at (cb : Nat) (q : List Step) (Nr : Nat) (enc dec : List UInt32)
    (k ex : GoExpr) (i : Nat) (v : UInt32) (calls : Calls) (fuel : Nat)
    (hc : e.lookup "c" = some (.hptr cb q))
    (hb : readPath (.arr hp) (.idx cb :: q) = some (bxValue Nr enc dec))
    (hk : natOperand k (evalExpr (mkSt e s fs hp g) k) = some i) (hi : i < 60)
    (hl : dec.length = 60) (hv : evalExpr (mkSt e s fs hp g) ex = some (.u32 v)) :
    ∃ hp', modP (.arr hp) (.idx cb :: q) (fun _ => some (bxValue Nr enc (dec.set i v)))
        = some (.arr hp') ∧
      evalStmt (mkSt e s fs hp g) (.store (.idx (.fld (.deref (.var "c")) "dec") k) ex) calls fuel
        = .ok (mkSt e s fs hp' g, .fallthrough) := by
  have hlen : i < dec.length := by omega
  obtain ⟨hp', hm⟩ := Go.Gate.Sha512Put.modP_heap_of_read hp cb q _
    (bxValue Nr enc (dec.set i v)) hb
  refine ⟨hp', hm, ?_⟩
  have hc' : (mkSt e s fs hp g).env.lookup "c" = some (.hptr cb q) := hc
  have hres : resolvePlace (mkSt e s fs hp g) (.idx (.fld (.deref (.var "c")) "dec") k)
      = some (.heap cb (q ++ [.fld "dec", .idx i])) := by
    simp [resolvePlace, evalExpr, hc', hk, Loc.push]
  have hw : writeLoc (mkSt e s fs hp g) (.heap cb (q ++ [.fld "dec", .idx i])) (.u32 v)
      = some (mkSt e s fs hp' g) := by
    refine writeLoc_heap_modP (mkSt e s fs hp g) cb _ (.u32 v) hp' ?_
    show modP (.arr hp) (.idx cb :: (q ++ [.fld "dec", .idx i])) (wleaf (.u32 v)) = some (.arr hp')
    rw [← List.cons_append, modP_append,
      modP_congr_at (.idx cb :: q) (.arr hp) (bxValue Nr enc dec) _
        (fun _ => some (bxValue Nr enc (dec.set i v))) hb (modP_bx_dec Nr enc dec i v hlen)]
    exact hm
  exact store_S _ _ (.u32 v) _ hp' calls fuel hv rfl hres hw

/-- `c.rounds = r`. -/
theorem store_rounds_at (cb : Nat) (q : List Step) (Nr : Nat) (enc dec : List UInt32) (r : Nat)
    (calls : Calls) (fuel : Nat)
    (hc : e.lookup "c" = some (.hptr cb q))
    (hb : readPath (.arr hp) (.idx cb :: q) = some (bxValue Nr enc dec)) (hr : r < 2 ^ 63) :
    ∃ hp', modP (.arr hp) (.idx cb :: q) (fun _ => some (bxValue r enc dec)) = some (.arr hp') ∧
      evalStmt (mkSt e s fs hp g) (.store (.fld (.deref (.var "c")) "rounds") (.conv .int (.lit r)))
        calls fuel = .ok (mkSt e s fs hp' g, .fallthrough) := by
  obtain ⟨hp', hm⟩ := Go.Gate.Sha512Put.modP_heap_of_read hp cb q _ (bxValue r enc dec) hb
  refine ⟨hp', hm, ?_⟩
  have hc' : (mkSt e s fs hp g).env.lookup "c" = some (.hptr cb q) := hc
  have hres : resolvePlace (mkSt e s fs hp g) (.fld (.deref (.var "c")) "rounds")
      = some (.heap cb (q ++ [.fld "rounds"])) := by
    simp [resolvePlace, evalExpr, hc', Loc.push]
  have hv : evalExpr (mkSt e s fs hp g) (.conv .int (.lit r)) = some (.i64 (Int64.ofNat r)) := by
    simp [evalExpr, litLike, coerceLitToType, coerceLit, hr]
  have hw : writeLoc (mkSt e s fs hp g) (.heap cb (q ++ [.fld "rounds"])) (.i64 (Int64.ofNat r))
      = some (mkSt e s fs hp' g) := by
    refine writeLoc_heap_modP (mkSt e s fs hp g) cb _ _ hp' ?_
    show modP (.arr hp) (.idx cb :: (q ++ [.fld "rounds"])) (wleaf (.i64 (Int64.ofNat r)))
      = some (.arr hp')
    rw [← List.cons_append, modP_append,
      modP_congr_at (.idx cb :: q) (.arr hp) (bxValue Nr enc dec) _
        (fun _ => some (bxValue r enc dec)) hb (modP_bx_rounds Nr enc dec r)]
    exact hm
  exact store_S _ _ _ _ hp' calls fuel hv rfl hres hw

end Stores

/-! ## The lemmas on the concrete states of the checks above -/

example : dCall "checkGenericIsExpected" [] (dSt []) = .ok (none, dSt []) := checkGeneric_call 1 _
example : dCall "rotw" [.u32 0x01020304] (dSt []) = .ok (some (.u32 (rotwRef 0x01020304)), dSt []) :=
  rotw_call 1 _ _
example : dCall "subw" [.u32 0x00102030] (dSt tableCells)
    = .ok (some (.u32 (subwRef 0x00102030)), dSt tableCells) :=
  subw_call 1 _ _ tablesOK_canon
example : dCall "byteorder.BEUint32" [.hslice 0 [] 5 15 15] (dSt [.arr (d20.map .u8)])
    = .ok (some (.u32 (be32 ((d20.drop 5).getD 0 0) ((d20.drop 5).getD 1 0) ((d20.drop 5).getD 2 0)
        ((d20.drop 5).getD 3 0))), dSt [.arr (d20.map .u8)]) :=
  beUint32_call 1 _ 0 [] 5 15 15 (d20.drop 5) rfl (by omega)
example : dCall "byteorder.BEUint32" [.hslice 0 [] 5 3 15] (dSt [.arr (d20.map .u8)])
    = .error .typeError :=
  beUint32_short 1 _ 0 [] 5 3 15 ((d20.drop 5).take 3) rfl (by omega)
example : ∃ heap', modP (.arr (dSt [.arr (d144.map .u8)]).heap) [.idx 0]
        (fun _ => some (.arr ((d144.take 37 ++ beBytes32 0x0a0b0c0d ++ d144.drop (37 + 4)).map .u8)))
          = some (.arr heap') ∧
      readPath (.arr heap') [.idx 0]
        = some (.arr ((d144.take 37 ++ beBytes32 0x0a0b0c0d ++ d144.drop (37 + 4)).map .u8)) ∧
      dCall "byteorder.BEPutUint32" [.hslice 0 [] 37 107 107, .u32 0x0a0b0c0d] (dSt [.arr (d144.map .u8)])
        = .ok (none, { dSt [.arr (d144.map .u8)] with heap := heap' }) :=
  bePutUint32_call 1 _ 0 [] 37 107 107 d144 0x0a0b0c0d rfl (by omega) (by simp [d144, dBytes])
example : dCall "blockExpanded.roundKeysSize" [.hptr 1 bxQ]
      (dSt [.arr [], blockOf (bxValue 12 (dWords 3 1) (dWords 5 2))])
    = .ok (some (.i64 (Int64.ofNat (4 * (12 + 1)))),
        dSt [.arr [], blockOf (bxValue 12 (dWords 3 1) (dWords 5 2))]) :=
  roundKeysSize_call 1 _ 1 bxQ 12 (dWords 3 1) (dWords 5 2) rfl (by omega)
example : ∃ hp', modP (.arr dHeap) (.idx 1 :: bxQ)
        (fun _ => some (bxValue 12 ((dWords 3 1).set 7 0xdeadbeef) (dWords 5 2))) = some (.arr hp') ∧
      evalStmt (mkSt dEnv ⟨fun _ => #[]⟩ [] dHeap [])
        (.store (.idx (.fld (.deref (.var "c")) "enc") (.lit 7)) (.var "v")) Calls.none 3
        = .ok (mkSt dEnv ⟨fun _ => #[]⟩ [] hp' [], .fallthrough) :=
  store_enc_at 1 bxQ 12 (dWords 3 1) (dWords 5 2) (.lit 7) (.var "v") 7 0xdeadbeef Calls.none 3 rfl
    rfl (by simp [natOperand, litLike]) (by omega) (by simp [dWords]) rfl
example : ∃ hp', modP (.arr dHeap) (.idx 1 :: bxQ)
        (fun _ => some (bxValue 12 (dWords 3 1) ((dWords 5 2).set 59 0xdeadbeef))) = some (.arr hp') ∧
      evalStmt (mkSt dEnv ⟨fun _ => #[]⟩ [] dHeap [])
        (.store (.idx (.fld (.deref (.var "c")) "dec") (.lit 59)) (.var "v")) Calls.none 3
        = .ok (mkSt dEnv ⟨fun _ => #[]⟩ [] hp' [], .fallthrough) :=
  store_dec_at 1 bxQ 12 (dWords 3 1) (dWords 5 2) (.lit 59) (.var "v") 59 0xdeadbeef Calls.none 3 rfl
    rfl (by simp [natOperand, litLike]) (by omega) (by simp [dWords]) rfl
example : ∃ hp', modP (.arr dHeap) (.idx 1 :: bxQ)
        (fun _ => some (bxValue 12 (dWords 3 1) (dWords 5 2))) = some (.arr hp') ∧
      evalStmt (mkSt dEnv ⟨fun _ => #[]⟩ [] dHeap [])
        (.store (.fld (.deref (.var "c")) "rounds") (.conv .int (.lit 12))) Calls.none 3
        = .ok (mkSt dEnv ⟨fun _ => #[]⟩ [] hp' [], .fallthrough) :=
  store_rounds_at 1 bxQ 12 (dWords 3 1) (dWords 5 2) 12 Calls.none 3 rfl rfl (by omega)

end Go.Gate.AesDeps
