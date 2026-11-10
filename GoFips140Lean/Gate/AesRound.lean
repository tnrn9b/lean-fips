/-
  Gate/AesRound.lean — the block ciphers of crypto/internal/fips140/aes
  (go1.24.7) one part at a time, over a symbolic state.

  `encryptBlockGeneric` and `decryptBlockGeneric` are a first part (read the
  source block, XOR the first round key), a counted loop of middle rounds, a
  last round and the stores to the destination. This file runs each part in
  the evaluator from any state of the right shape:

  * `encRound_free`, `decRound_free`: the 38 statements of a middle round,
    with the four tables and the round keys free (lists of words in some
    heap cells, under the tables' names), over the cipher's environment
    `rEnv`. `encTail_free`, `decTail_free`: the last round and the four
    `BEPutUint32` stores, with the S-box free. Each is one chain of the
    statement lemmas of Compose/StateForm.lean.
  * `encRound_step`, `decRound_step`: one iteration of the round loop
    (`loopStepC`), with the tables given by `TablesOK` and the environment
    by `cipherEnv`; the round is Gate/AesWords.lean's `encRoundRef` or
    `decRoundRef`. `encTail_eq`, `decTail_eq`: the last part, the destination
    receiving `storeSt (encLastRef …)` or `storeSt (decLastRef …)`.
  * `encPre_eq`, `decPre_eq`: the first part, from the three parameters to
    `cipherEnv`.

  The last round reads `t0`–`t3`, not `s0`–`s3`: at loop exit the two agree
  only after at least one middle round, which is why `encTail_eq` starts from
  `cipherEnv s s …`.
-/
import GoFips140Lean.Gate.AesDeps
import GoFips140Lean.Compose.LoopFold

namespace Go.Gate.AesRound

open Go Go.Compose Go.Phase2.AES Go.Phase1.Aes.Src Go.Gate.AesTables Go.Gate.AesBody
  Go.Gate.AesWords Go.Gate.AesDeps

/-! ## The environment -/

/-- A cipher's environment from its four `var t` declarations to the last
    round, most recent first: the round's words `t0`–`t3`, the round-key index
    `k`, the state words `s0`–`s3` between the big-endian words `%t2`–`%t4`,
    and `tail` (`%t1`, `%t0`, `xk` and the parameters). -/
def rEnv (s0 s1 s2 s3 t0 t1 t2 t3 : UInt32) (kv : Int64) (w2 w3 w4 : GoValue)
    (tail : List (String × GoValue)) : List (String × GoValue) :=
  ("t3", .u32 t3) :: ("t2", .u32 t2) :: ("t1", .u32 t1) :: ("t0", .u32 t0) :: ("k", .i64 kv)
  :: ("s3", .u32 s3) :: ("%t4", w4) :: ("s2", .u32 s2) :: ("%t3", w3) :: ("s1", .u32 s1)
  :: ("%t2", w2) :: ("s0", .u32 s0) :: tail

/-- The frame of either cipher from the four `var` declarations to the last
    round: most recent first, the four big-endian words `%t1`–`%t4` between
    the state words. -/
def cipherEnv (s t : W4) (k : Nat) (w : W4) (b15 : UInt8) (xk vc vd vs : GoValue) :
    List (String × GoValue) :=
  [("t3", .u32 t.s3), ("t2", .u32 t.s2), ("t1", .u32 t.s1), ("t0", .u32 t.s0),
   ("k", .i64 (Int64.ofNat k)), ("s3", .u32 s.s3), ("%t4", .u32 w.s3), ("s2", .u32 s.s2),
   ("%t3", .u32 w.s2), ("s1", .u32 s.s1), ("%t2", .u32 w.s1), ("s0", .u32 s.s0),
   ("%t1", .u32 w.s0), ("%t0", .u8 b15), ("xk", xk), ("c", vc), ("dst", vd), ("src", vs)]

/-- `cipherEnv` in the form the free lemmas take. -/
theorem cipherEnv_rEnv (s t : W4) (k : Nat) (w : W4) (b15 : UInt8) (xk vc vd vs : GoValue) :
    cipherEnv s t k w b15 xk vc vd vs
      = rEnv s.s0 s.s1 s.s2 s.s3 t.s0 t.s1 t.s2 t.s3 (Int64.ofNat k) (.u32 w.s1) (.u32 w.s2)
          (.u32 w.s3) [("%t1", .u32 w.s0), ("%t0", .u8 b15), ("xk", xk), ("c", vc), ("dst", vd),
            ("src", vs)] := rfl

/-! ## Concrete checks

  A heap of the eleven tables, an expanded block in cell 11 (reached as
  `&c.block.blockExpanded`), a 20-byte source in cell 12 and a 20-byte
  destination in cell 13; the source block at offset 1, the destination at
  offset 2. -/

private def rKs : List UInt32 := dWords 3 1
private def rDec : List UInt32 := dWords 5 2
private def rSrcB : List UInt8 := dBytes 20 7 3
private def rDstB : List UInt8 := dBytes 20 11 5
private def rHeap : List GoValue :=
  tableCells ++ [blockOf (bxValue 10 rKs rDec), .arr (rSrcB.map .u8), .arr (rDstB.map .u8)]
private def rC : GoValue := .hptr 11 bxQ
private def rXkE : GoValue := .hslice 11 (bxQ ++ [.fld "enc"]) 0 60 60
private def rXkD : GoValue := .hslice 11 (bxQ ++ [.fld "dec"]) 0 60 60
private def rSrc : GoValue := .hslice 12 [] 1 16 19
private def rDst : GoValue := .hslice 13 [] 2 16 18
private def rBs : List UInt8 := (rSrcB.drop 1).take 16
private def rS : W4 := ⟨0x00112233, 0x44556677, 0x8899aabb, 0xccddeeff⟩
private def rT : W4 := ⟨0x01020304, 0x05060708, 0x090a0b0c, 0x0d0e0f10⟩
private def rW : W4 := ⟨0xdeadbeef, 0x01234567, 0x89abcdef, 0x0f1e2d3c⟩
private def rSt (e : List (String × GoValue)) : State :=
  mkSt e ⟨fun _ => #[]⟩ [] rHeap tableGlobals
private def rHeapOut (out : List UInt8) : List GoValue :=
  tableCells ++ [blockOf (bxValue 10 rKs rDec), .arr (rSrcB.map .u8),
    .arr ((rDstB.take 2 ++ out ++ rDstB.drop 18).map .u8)]

-- The environment at the round loop, as the evaluator builds it: the
-- parameters bound by `bindParams`, then the body's first 20 statements.
#guard bindParams (encryptBlockGenericFn.params.map Prod.fst) [rC, rDst, rSrc]
  == some [("c", rC), ("dst", rDst), ("src", rSrc)]
#guard encryptBlockGenericFn.body.take 20 == encPre
#guard encryptBlockGenericFn.body[20]? == some encLoop
#guard dSum (evalStmtList (rSt [("c", rC), ("dst", rDst), ("src", rSrc)])
    (encryptBlockGenericFn.body.take 20) (callWith aesProg 1) 3)
  == some (cipherEnv (xor4 (loadSt rBs) (keyAt rKs 0)) ⟨0, 0, 0, 0⟩ 4 (loadSt rBs) (rBs.getD 15 0)
      rXkE rC rDst rSrc, rHeap, .fallthrough)
#guard bindParams (decryptBlockGenericFn.params.map Prod.fst) [rC, rDst, rSrc]
  == some [("c", rC), ("dst", rDst), ("src", rSrc)]
#guard decryptBlockGenericFn.body.take 20 == decPre
#guard decryptBlockGenericFn.body[20]? == some decLoop
#guard dSum (evalStmtList (rSt [("c", rC), ("dst", rDst), ("src", rSrc)])
    (decryptBlockGenericFn.body.take 20) (callWith aesProg 1) 3)
  == some (cipherEnv (xor4 (loadSt rBs) (keyAt rDec 0)) ⟨0, 0, 0, 0⟩ 4 (loadSt rBs) (rBs.getD 15 0)
      rXkD rC rDst rSrc, rHeap, .fallthrough)
-- The last part is the body's 45 statements after the loop.
#guard encryptBlockGenericFn.body.drop 21 == encLast ++ encPost
#guard decryptBlockGenericFn.body.drop 21 == decLast ++ decPost

-- One middle round from `cipherEnv s t 8 …` (round keys 8–11).
#guard dSum (loopStepC "r" encRoundBody Calls.none 3 0 (rSt (cipherEnv rS rT 8 rW 7 rXkE rC rDst rSrc)))
  == some (cipherEnv (encRoundRef (keyAt rKs 8) rS) (encRoundRef (keyAt rKs 8) rS) 12 rW 7 rXkE rC
      rDst rSrc, rHeap, .fallthrough)
#guard dSum (loopStepC "r" decRoundBody Calls.none 3 0 (rSt (cipherEnv rS rT 8 rW 7 rXkD rC rDst rSrc)))
  == some (cipherEnv (decRoundRef (keyAt rDec 8) rS) (decRoundRef (keyAt rDec 8) rS) 12 rW 7 rXkD rC
      rDst rSrc, rHeap, .fallthrough)
-- The round index does not matter, and the loop's `r` is gone afterwards.
#guard dSum (loopStepC "r" encRoundBody Calls.none 3 5 (rSt (cipherEnv rS rT 8 rW 7 rXkE rC rDst rSrc)))
  == dSum (loopStepC "r" encRoundBody Calls.none 3 0 (rSt (cipherEnv rS rT 8 rW 7 rXkE rC rDst rSrc)))

-- The first part: the source block at offset 1 of cell 12.
#guard dSum (evalStmtList (rSt [("c", rC), ("dst", rDst), ("src", rSrc)]) encPre (callWith aesProg 1) 3)
  == some (cipherEnv (xor4 (loadSt rBs) (keyAt rKs 0)) ⟨0, 0, 0, 0⟩ 4 (loadSt rBs) (rBs.getD 15 0)
      rXkE rC rDst rSrc, rHeap, .fallthrough)
#guard dSum (evalStmtList (rSt [("c", rC), ("dst", rDst), ("src", rSrc)]) decPre (callWith aesProg 1) 3)
  == some (cipherEnv (xor4 (loadSt rBs) (keyAt rDec 0)) ⟨0, 0, 0, 0⟩ 4 (loadSt rBs) (rBs.getD 15 0)
      rXkD rC rDst rSrc, rHeap, .fallthrough)

-- The last part: round keys 40–43 (`Nr = 10`), the output at offset 2 of cell 13.
#guard (dSum (evalStmtList (rSt (cipherEnv rS rS 40 rW 7 rXkE rC rDst rSrc)) (encLast ++ encPost)
    (callWith aesProg 1) 3)).map (fun x => (x.2.1, x.2.2))
  == some (rHeapOut (storeSt (encLastRef (keyAt rKs 40) rS)), .fallthrough)
#guard (dSum (evalStmtList (rSt (cipherEnv rS rS 40 rW 7 rXkD rC rDst rSrc)) (decLast ++ decPost)
    (callWith aesProg 1) 3)).map (fun x => (x.2.1, x.2.2))
  == some (rHeapOut (storeSt (decLastRef (keyAt rDec 40) rS)), .fallthrough)
-- The same heap, as the single change of cell 13 that `encTail_eq` states.
#guard modP (.arr rHeap) [.idx 13]
    (fun _ => some (.arr ((rDstB.take 2 ++ storeSt (encLastRef (keyAt rKs 40) rS) ++ rDstB.drop 18).map .u8)))
  == some (.arr (rHeapOut (storeSt (encLastRef (keyAt rKs 40) rS))))
-- With `s ≠ t` the last round reads `t`, not `s`.
#guard (dSum (evalStmtList (rSt (cipherEnv rT rS 40 rW 7 rXkE rC rDst rSrc)) (encLast ++ encPost)
    (callWith aesProg 1) 3)).map (fun x => (x.2.1, x.2.2))
  == some (rHeapOut (storeSt (encLastRef (keyAt rKs 40) rS)), .fallthrough)

/-! ## Expressions -/

/-- `uint8(x >> n)` as an index. -/
theorem rd_idx_shr8 (st : State) (x : String) (w : UInt32) (n : Nat) (hn : n < 32)
    (hx : st.env.lookup x = some (.u32 w)) :
    natOperand (.conv .uint8 (.bin .shr (.var x) (.lit n)))
      (evalExpr st (.conv .uint8 (.bin .shr (.var x) (.lit n))))
      = some (u32_to_u8 (w >>> UInt32.ofNat n)).toNat := by
  have : ¬ (32 ≤ n) := by omega
  have h64 : n < 18446744073709551616 := by omega
  simp [natOperand, litLike, evalExpr, hx, shrVal, convVal, countOf, this, h64]

/-- `uint8(x)` as an index. -/
theorem rd_idx_u8var (st : State) (x : String) (w : UInt32)
    (hx : st.env.lookup x = some (.u32 w)) :
    natOperand (.conv .uint8 (.var x)) (evalExpr st (.conv .uint8 (.var x)))
      = some (u32_to_u8 w).toNat := by
  simp [natOperand, litLike, evalExpr, hx, convVal, countOf]

/-- A read of a `uint32` table through a pointer to its cell. -/
theorem rd_tab (st : State) (x : String) (c : Nat) (T : List UInt32) (hT : T.length = 256)
    (ie : GoExpr) (b : UInt8)
    (hx : st.env.lookup x = some (.hptr c [])) (hc : nth? st.heap c = some (.arr (T.map .u32)))
    (hi : natOperand ie (evalExpr st ie) = some b.toNat) :
    evalExpr st (.load (.idx (.deref (.var x)) ie)) = some (.u32 (T.getD b.toNat 0)) := by
  rw [evalExpr_load_deref_idx st x c _ ie _ hx hc hi,
    nth?_map_getD _ _ _ 0 (by rw [hT]; exact b.toNat_lt)]

/-- `x >> 24` as an index. -/
theorem rd_idx_shr24 (st : State) (x : String) (w : UInt32)
    (hx : st.env.lookup x = some (.u32 w)) :
    natOperand (.bin .shr (.var x) (.lit 24)) (evalExpr st (.bin .shr (.var x) (.lit 24)))
      = some (w >>> 24).toNat := by
  simp [natOperand, litLike, evalExpr, hx, shrVal, countOf]

/-- `x >> n & 0xff` as an index. -/
theorem rd_idx_and_shr (st : State) (x : String) (w : UInt32) (n : Nat) (hn : n < 32)
    (hx : st.env.lookup x = some (.u32 w)) :
    natOperand (.bin .and (.bin .shr (.var x) (.lit n)) (.lit 255))
      (evalExpr st (.bin .and (.bin .shr (.var x) (.lit n)) (.lit 255)))
      = some ((w >>> UInt32.ofNat n) &&& 255).toNat := by
  have : ¬ (32 ≤ n) := by omega
  have h64 : n < 18446744073709551616 := by omega
  simp [natOperand, litLike, evalExpr, hx, shrVal, countOf, coerceLit, binVal, applyIntOp, u32Ops,
    this, h64]

/-- `x & 0xff` as an index. -/
theorem rd_idx_and (st : State) (x : String) (w : UInt32)
    (hx : st.env.lookup x = some (.u32 w)) :
    natOperand (.bin .and (.var x) (.lit 255)) (evalExpr st (.bin .and (.var x) (.lit 255)))
      = some (w &&& 255).toNat := by
  simp [natOperand, litLike, evalExpr, hx, countOf, coerceLit, binVal, applyIntOp, u32Ops]

/-- `x & 0xff` is below 256. -/
theorem rd_and255_lt (w : UInt32) : (w &&& 255).toNat < 256 := by
  rw [toNat_and255]
  exact UInt8.toNat_lt _

/-- A read of a byte table through a pointer to its cell. -/
theorem rd_tab8 (st : State) (x : String) (c : Nat) (T : List UInt8) (hT : T.length = 256)
    (ie : GoExpr) (w : UInt32) (hw : w.toNat < 256)
    (hx : st.env.lookup x = some (.hptr c [])) (hc : nth? st.heap c = some (.arr (T.map .u8)))
    (hi : natOperand ie (evalExpr st ie) = some w.toNat) :
    evalExpr st (.load (.idx (.deref (.var x)) ie)) = some (.u8 (T.getD w.toNat 0)) := by
  rw [evalExpr_load_deref_idx st x c _ ie _ hx hc hi,
    nth?_map_getD _ _ _ 0 (by rw [hT]; exact hw)]

/-- `xk[k + j]`, the round keys a slice of 60 words. -/
theorem rd_xk (st : State) (cb : Nat) (q : List Step) (ws : List UInt32)
    (hws : ws.length = 60) (k j : Nat) (hk : k + j < 60)
    (hp : st.env.lookup "xk" = some (.hslice cb q 0 60 60))
    (hr : readRange st cb q 0 60 = some (ws.map .u32))
    (hkv : st.env.lookup "k" = some (.i64 (Int64.ofNat k))) :
    evalExpr st (.index (.var "xk") (.bin .add (.var "k") (.lit j)))
      = some (.u32 (ws.getD (k + j) 0)) := by
  have hi : natOperand (.bin .add (.var "k") (.lit j)) (evalExpr st (.bin .add (.var "k") (.lit j)))
      = some (k + j) := by
    have := countOf_i64_add k j (by omega)
    simpa [natOperand, litLike, evalExpr, hkv, binVal, coerceLit, applyIntOp, i64Ops,
      show j < 2 ^ 63 by omega] using this
  rw [evalExpr_index_hslice_nat st "xk" cb q 0 60 60 _ _ (k + j) hp hr hi (by omega),
    nth?_map_getD _ _ _ 0 (by omega)]

/-- `xk[j]` for a constant `j`. -/
theorem rd_xk_lit (st : State) (cb : Nat) (q : List Step) (ws : List UInt32)
    (hws : ws.length = 60) (j : Nat) (hj : j < 60)
    (hp : st.env.lookup "xk" = some (.hslice cb q 0 60 60))
    (hr : readRange st cb q 0 60 = some (ws.map .u32)) :
    evalExpr st (.index (.var "xk") (.lit j)) = some (.u32 (ws.getD j 0)) := by
  rw [evalExpr_index_hslice_nat st "xk" cb q 0 60 60 _ (.lit j) j hp hr
      (by simp [natOperand, litLike]; omega) hj,
    nth?_map_getD _ _ _ 0 (by omega)]

/-- `l ^ r` on two `uint32` operands that are not bare constants. -/
theorem rd_xor (st : State) (l r : GoExpr) (a b : UInt32) (hl : litLike l = none)
    (hr : litLike r = none) (ha : evalExpr st l = some (.u32 a))
    (hb : evalExpr st r = some (.u32 b)) :
    evalExpr st (.bin .xor l r) = some (.u32 (a ^^^ b)) := by
  rw [evalExpr_bin_plain st .xor l r hl hr (by intro h; cases h) (by intro h; cases h), ha, hb]
  simp [binVal, applyIntOp, u32Ops]

/-- `k + n` for the `int` `k`. -/
theorem rd_k_add (st : State) (kv : Int64) (n : Nat) (hkv : st.env.lookup "k" = some (.i64 kv))
    (hn : n < 2 ^ 63 := by omega) :
    evalExpr st (.bin .add (.var "k") (.lit n)) = some (.i64 (kv + Int64.ofNat n)) := by
  simp [evalExpr, litLike, hkv, coerceLit, binVal, applyIntOp, i64Ops, hn]

/-- The four bytes of a word, as Go's last round writes them. -/
theorem rd_bytes_word (st : State) (a b c d : String) (xa xb xc xd : UInt8)
    (ha : st.env.lookup a = some (.u8 xa)) (hb : st.env.lookup b = some (.u8 xb))
    (hc : st.env.lookup c = some (.u8 xc)) (hd : st.env.lookup d = some (.u8 xd)) :
    evalExpr st (.bin .or (.bin .or (.bin .or (.bin .shl (.conv .uint32 (.var a)) (.lit 24))
      (.bin .shl (.conv .uint32 (.var b)) (.lit 16))) (.bin .shl (.conv .uint32 (.var c)) (.lit 8)))
      (.conv .uint32 (.var d)))
      = some (.u32 (u8_to_u32 xa <<< 24 ||| u8_to_u32 xb <<< 16 ||| u8_to_u32 xc <<< 8
          ||| u8_to_u32 xd)) := by
  simp [evalExpr, litLike, natOperand, ha, hb, hc, hd, shlVal, convVal, binVal, applyIntOp, u32Ops]

/-- `int(n)` for a constant `n`. -/
theorem rd_conv_int_lit (st : State) (n : Nat) (hn : n < 2 ^ 63) :
    evalExpr st (.conv .int (.lit n)) = some (.i64 (Int64.ofNat n)) := by
  simp [evalExpr, litLike, coerceLitToType, coerceLit_i64 n hn]

/-- `x[j]` for a byte slice `x` and a constant `j`. -/
theorem rd_index_u8 (st : State) (x : String) (c : Nat) (q : List Step) (off len cap : Nat)
    (bs : List UInt8) (hx : st.env.lookup x = some (.hslice c q off len cap))
    (hr : readRange st c q off len = some (bs.map .u8)) (j : Nat) (hj : j < len)
    (hj' : j < 2 ^ 64) :
    evalExpr st (.index (.var x) (.lit j)) = some (.u8 (bs.getD j 0)) := by
  have hbl : bs.length = len := by simpa using readRange_len hr
  rw [evalExpr_index_hslice_nat st x c q off len cap _ (.lit j) j hx hr
      (by simp [natOperand, litLike]; omega) hj,
    nth?_map_getD _ _ _ 0 (by omega)]

/-- The argument list `(x[a:b])`. -/
theorem rd_args_slice (st : State) (x : String) (c : Nat) (q : List Step) (off len cap a n b : Nat)
    (hx : st.env.lookup x = some (.hslice c q off len cap)) (hab : a + n = b) (hbc : b ≤ cap)
    (hb : b < 2 ^ 64) :
    evalArgs st [.slice (.var x) (.lit a) (.lit b)] = some [.hslice c q (off + a) n (cap - a)] := by
  have h := evalExpr_slice_hslice st x c q off len cap (.lit a) (.lit b) a b hx
    (by simp [natOperand, litLike]; omega) (by simp [natOperand, litLike]; omega) (by omega) hbc
  rw [show b - a = n by omega] at h
  simp [evalArgs, h]

/-- The argument list `(x[a:b], y)`. -/
theorem rd_args_put (st : State) (x : String) (c : Nat) (q : List Step) (off len cap a n b : Nat)
    (y : String) (v : GoValue)
    (hx : st.env.lookup x = some (.hslice c q off len cap)) (hy : st.env.lookup y = some v)
    (hab : a + n = b) (hbc : b ≤ cap) (hb : b < 2 ^ 64) :
    evalArgs st [.slice (.var x) (.lit a) (.lit b), .var y]
      = some [.hslice c q (off + a) n (cap - a), v] := by
  have h := evalExpr_slice_hslice st x c q off len cap (.lit a) (.lit b) a b hx
    (by simp [natOperand, litLike]; omega) (by simp [natOperand, litLike]; omega) (by omega) hbc
  rw [show b - a = n by omega] at h
  simp only [evalArgs, h, show evalExpr st (.var y) = some v from hy]
  rfl

/-- `byteorder.BEUint32` on the four bytes at `a` of a byte slice read as `bs`. -/
theorem rd_be32_at (m : Nat) (st : State) (c : Nat) (q : List Step) (off len cap : Nat)
    (bs : List UInt8) (hr : readRange st c q off len = some (bs.map .u8)) (a : Nat)
    (ha : a + 4 ≤ len) :
    invoke aesProg (callWith aesProg m) "byteorder.BEUint32" [.hslice c q (off + a) 4 (cap - a)] st
      = .ok (some (.u32 (be32 (bs.getD a 0) (bs.getD (a + 1) 0) (bs.getD (a + 2) 0)
          (bs.getD (a + 3) 0))), st) := by
  have hbl : bs.length = len := by simpa using readRange_len hr
  have h1 := readRange_sub st c q off len _ a 4 hr ha
  have h2 : readRange st c q (off + a) 4 = some (((bs.drop a).take 4).map .u8) := by
    rw [h1]; simp [List.map_take, List.map_drop]
  rw [beUint32_call m st c q (off + a) 4 (cap - a) _ h2 (Nat.le_refl 4)]
  have hg : ∀ i, i < 4 → ((bs.drop a).take 4).getD i 0 = bs.getD (a + i) 0 := by
    intro i hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop, hi]
  rw [hg 0 (by omega), hg 1 (by omega), hg 2 (by omega), hg 3 (by omega), Nat.add_zero]

/-! ## Heap facts -/

/-- The tables `te0`–`te3`, given `TablesOK`. -/
theorem tablesOK_te {hp : List GoValue} {g : List (String × Nat)} (h : TablesOK hp g) :
    g.lookup "te0" = some 3 ∧ g.lookup "te1" = some 4 ∧ g.lookup "te2" = some 5 ∧
    g.lookup "te3" = some 6 ∧ nth? hp 3 = some (.arr (te0L.map .u32)) ∧
    nth? hp 4 = some (.arr (te1L.map .u32)) ∧ nth? hp 5 = some (.arr (te2L.map .u32)) ∧
    nth? hp 6 = some (.arr (te3L.map .u32)) := by
  refine ⟨h.lookup _ _ (by simp [tableIdx, tableGlobals]), h.lookup _ _ (by simp [tableIdx, tableGlobals]),
    h.lookup _ _ (by simp [tableIdx, tableGlobals]), h.lookup _ _ (by simp [tableIdx, tableGlobals]),
    ?_, ?_, ?_, ?_⟩
  · rw [h.cell 3 (by omega)]; rfl
  · rw [h.cell 4 (by omega)]; rfl
  · rw [h.cell 5 (by omega)]; rfl
  · rw [h.cell 6 (by omega)]; rfl

/-- The tables `td0`–`td3`, given `TablesOK`. -/
theorem tablesOK_td {hp : List GoValue} {g : List (String × Nat)} (h : TablesOK hp g) :
    g.lookup "td0" = some 7 ∧ g.lookup "td1" = some 8 ∧ g.lookup "td2" = some 9 ∧
    g.lookup "td3" = some 10 ∧ nth? hp 7 = some (.arr (td0L.map .u32)) ∧
    nth? hp 8 = some (.arr (td1L.map .u32)) ∧ nth? hp 9 = some (.arr (td2L.map .u32)) ∧
    nth? hp 10 = some (.arr (td3L.map .u32)) := by
  refine ⟨h.lookup _ _ (by simp [tableIdx, tableGlobals]), h.lookup _ _ (by simp [tableIdx, tableGlobals]),
    h.lookup _ _ (by simp [tableIdx, tableGlobals]), h.lookup _ _ (by simp [tableIdx, tableGlobals]),
    ?_, ?_, ?_, ?_⟩
  · rw [h.cell 7 (by omega)]; rfl
  · rw [h.cell 8 (by omega)]; rfl
  · rw [h.cell 9 (by omega)]; rfl
  · rw [h.cell 10 (by omega)]; rfl

/-- The S-boxes, given `TablesOK`. -/
theorem tablesOK_sbox {hp : List GoValue} {g : List (String × Nat)} (h : TablesOK hp g) :
    g.lookup "sbox0" = some 1 ∧ nth? hp 1 = some (.arr (sbox0L.map .u8)) ∧
    g.lookup "sbox1" = some 2 ∧ nth? hp 2 = some (.arr (sbox1L.map .u8)) := by
  refine ⟨h.lookup _ _ (by simp [tableIdx, tableGlobals]), ?_,
    h.lookup _ _ (by simp [tableIdx, tableGlobals]), ?_⟩
  · rw [h.cell 1 (by omega)]; rfl
  · rw [h.cell 2 (by omega)]; rfl

/-- The words of a byte array at a heap place, as a range. -/
theorem rd_range_of_path (st : State) (c : Nat) (q : List Step) (ds : List UInt8)
    (hc : readPath (.arr st.heap) (.idx c :: q) = some (.arr (ds.map .u8))) (off len : Nat)
    (h : off + len ≤ ds.length) :
    readRange st c q off len = some (((ds.drop off).take len).map .u8) := by
  rw [readPath_arr] at hc
  cases hn : nth? st.heap c with
  | none => rw [hn] at hc; cases hc
  | some v0 =>
    rw [hn] at hc
    rw [readRange_eq st c q off len v0 _ hn hc (by simp; omega)]
    simp [List.map_drop, List.map_take]

/-- `c.enc` as a range of 60 words. -/
theorem bx_enc_range (sto : Store) (fs : List (List (String × GoValue))) (hp : List GoValue)
    (g : List (String × Nat)) (cb : Nat) (q : List Step) (Nr : Nat) (ks dec : List UInt32)
    (hks : ks.length = 60) (hb : readPath (.arr hp) (.idx cb :: q) = some (bxValue Nr ks dec)) :
    ∀ e, readRange (mkSt e sto fs hp g) cb (q ++ [.fld "enc"]) 0 60 = some (ks.map .u32) := by
  intro e
  rw [readPath_arr] at hb
  cases hn : nth? hp cb with
  | none => rw [hn] at hb; cases hb
  | some v0 =>
    rw [hn] at hb
    have hq : readPath v0 (q ++ [.fld "enc"]) = some (.arr (ks.map .u32)) := by
      rw [readPath_append]
      simp only [Option.bind_some] at hb
      rw [hb]
      simp [bxValue, readPath, List.lookup]
    rw [readRange_eq (mkSt e sto fs hp g) cb _ 0 60 v0 _ hn hq (by simp [hks]), List.drop_zero,
      List.take_of_length_le (by simp [hks])]

/-- `c.dec` as a range of 60 words. -/
theorem bx_dec_range (sto : Store) (fs : List (List (String × GoValue))) (hp : List GoValue)
    (g : List (String × Nat)) (cb : Nat) (q : List Step) (Nr : Nat) (enc ks : List UInt32)
    (hks : ks.length = 60) (hb : readPath (.arr hp) (.idx cb :: q) = some (bxValue Nr enc ks)) :
    ∀ e, readRange (mkSt e sto fs hp g) cb (q ++ [.fld "dec"]) 0 60 = some (ks.map .u32) := by
  intro e
  rw [readPath_arr] at hb
  cases hn : nth? hp cb with
  | none => rw [hn] at hb; cases hb
  | some v0 =>
    rw [hn] at hb
    have hq : readPath v0 (q ++ [.fld "dec"]) = some (.arr (ks.map .u32)) := by
      rw [readPath_append]
      simp only [Option.bind_some] at hb
      rw [hb]
      simp [bxValue, readPath, List.lookup]
    rw [readRange_eq (mkSt e sto fs hp g) cb _ 0 60 v0 _ hn hq (by simp [hks]), List.drop_zero,
      List.take_of_length_le (by simp [hks])]

/-- `c.enc[0:60]`. -/
theorem rd_bx_slice_enc (st : State) (cb : Nat) (q : List Step) (Nr : Nat) (ks dec : List UInt32)
    (hks : ks.length = 60) (hc : st.env.lookup "c" = some (.hptr cb q))
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (bxValue Nr ks dec)) :
    evalExpr st (.slice (.addr (.fld (.deref (.var "c")) "enc")) (.lit 0) (.lit 60))
      = some (.hslice cb (q ++ [.fld "enc"]) 0 60 60) := by
  rw [evalExpr_slice_field_at st "c" "enc" cb q _ (ks.map .u32) (.lit 0) (.lit 60) 0 60 hc hb
    (by simp [List.lookup]) (by simp [natOperand, litLike]) (by simp [natOperand, litLike])
    (by omega) (by simp [hks])]
  simp [hks]

/-- `c.dec[0:60]`. -/
theorem rd_bx_slice_dec (st : State) (cb : Nat) (q : List Step) (Nr : Nat) (enc ks : List UInt32)
    (hks : ks.length = 60) (hc : st.env.lookup "c" = some (.hptr cb q))
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (bxValue Nr enc ks)) :
    evalExpr st (.slice (.addr (.fld (.deref (.var "c")) "dec")) (.lit 0) (.lit 60))
      = some (.hslice cb (q ++ [.fld "dec"]) 0 60 60) := by
  rw [evalExpr_slice_field_at st "c" "dec" cb q _ (ks.map .u32) (.lit 0) (.lit 60) 0 60 hc hb
    (by simp [List.lookup]) (by simp [natOperand, litLike]) (by simp [natOperand, litLike])
    (by omega) (by simp [hks])]
  simp [hks]

/-- One splice after another: `B` written at `o + |A|` after `A` was
    written at `o`. -/
theorem rd_splice_step {α : Type} (L A B : List α) (o : Nat) (ho : o ≤ L.length) :
    (L.take o ++ A ++ L.drop (o + A.length)).take (o + A.length) ++ B
        ++ (L.take o ++ A ++ L.drop (o + A.length)).drop (o + A.length + B.length)
      = L.take o ++ (A ++ B) ++ L.drop (o + (A ++ B).length) := by
  have hP : (L.take o ++ A).length = o + A.length := by simp; omega
  have e1 : (L.take o ++ A ++ L.drop (o + A.length)).take (o + A.length) = L.take o ++ A := by
    rw [← hP]; exact List.take_left' rfl
  have e2 : (L.take o ++ A ++ L.drop (o + A.length)).drop (o + A.length + B.length)
      = L.drop (o + A.length + B.length) := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hP]; omega), List.nil_append,
      List.drop_drop, hP]
    congr 1
    omega
  rw [e1, e2]
  simp [List.append_assoc, Nat.add_assoc]

/-- The four stores of a block, as one splice of sixteen bytes. -/
theorem rd_splice4 {α : Type} (L : List α) (o : Nat) (B0 B1 B2 B3 : List α)
    (h0 : B0.length = 4) (h1 : B1.length = 4) (h2 : B2.length = 4) (h3 : B3.length = 4)
    (ho : o + 16 ≤ L.length) (L1 L2 L3 : List α)
    (e1 : L1 = L.take (o + 0) ++ B0 ++ L.drop (o + 0 + 4))
    (e2 : L2 = L1.take (o + 4) ++ B1 ++ L1.drop (o + 4 + 4))
    (e3 : L3 = L2.take (o + 8) ++ B2 ++ L2.drop (o + 8 + 4)) :
    L3.take (o + 12) ++ B3 ++ L3.drop (o + 12 + 4)
      = L.take o ++ (B0 ++ B1 ++ B2 ++ B3) ++ L.drop (o + 16) := by
  have s1 : L1 = L.take o ++ B0 ++ L.drop (o + B0.length) := by rw [e1, h0, Nat.add_zero]
  have s2 : L2 = L.take o ++ (B0 ++ B1) ++ L.drop (o + (B0 ++ B1).length) := by
    have := rd_splice_step L B0 B1 o (by omega)
    rw [← this, e2, s1, h0, h1]
  have s3 : L3 = L.take o ++ (B0 ++ B1 ++ B2) ++ L.drop (o + (B0 ++ B1 ++ B2).length) := by
    have := rd_splice_step L (B0 ++ B1) B2 o (by omega)
    rw [← this, e3, s2]
    simp only [List.length_append, h0, h1, h2]
  have := rd_splice_step L (B0 ++ B1 ++ B2) B3 o (by omega)
  rw [s3]
  simp only [List.length_append, h0, h1, h2, h3] at this ⊢
  exact this

/-! ## A loop iteration in the normal form -/

/-- One iteration of a counted loop over a state in the normal form: the body
    run with the counter bound, then the iteration's bindings dropped. -/
theorem loopStepC_mkSt (i : String) (body : List GoStmt) (calls : Calls) (fuel k : Nat)
    (e e2 pre : List (String × GoValue)) (sto : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat))
    (h : evalStmtList (mkSt ((i, .i64 (Int64.ofNat k)) :: e) sto fs hp g) body calls fuel
      = .ok (mkSt pre sto fs hp g, .fallthrough))
    (he : scopeOut e.length pre = e2) :
    loopStepC i body calls fuel k (mkSt e sto fs hp g) = .ok (mkSt e2 sto fs hp g, .fallthrough) := by
  unfold loopStepC
  show (do
      let (stOut, fl) ← evalStmtList (mkSt ((i, .i64 (Int64.ofNat k)) :: e) sto fs hp g) body calls fuel
      .ok ({ stOut with env := scopeOut e.length stOut.env }, fl)) = _
  rw [h]
  simp only [bind, Except.bind]
  rw [← he]
  rfl

/-! ## The middle rounds over a free state -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- One middle round of `encryptBlockGeneric` (its 38 statements) over a free state: the four tables `T0`–`T3` in cells 3–6 under the names `te0`–`te3`, the round keys `ws` behind `xk`. The round leaves its 32 temporaries, binds `t0`–`t3` to the round and copies them to `s0`–`s3`. -/
theorem encRound_free (sto : Store) (fs : List (List (String × GoValue))) (hp : List GoValue)
    (g : List (String × Nat)) (r k : Nat) (hk : k + 3 < 60)
    (s0 s1 s2 s3 t0 t1 t2 t3 : UInt32) (w2 w3 w4 : GoValue) (tail : List (String × GoValue))
    (calls : Calls) (fuel : Nat)
    (T0 T1 T2 T3 : List UInt32) (hT0 : T0.length = 256) (hT1 : T1.length = 256)
    (hT2 : T2.length = 256) (hT3 : T3.length = 256)
    (ws : List UInt32) (hws : ws.length = 60) (cb : Nat) (q : List Step)
    (hg0 : g.lookup "te0" = some 3)
    (hg1 : g.lookup "te1" = some 4)
    (hg2 : g.lookup "te2" = some 5)
    (hg3 : g.lookup "te3" = some 6)
    (hc0 : nth? hp 3 = some (.arr (T0.map .u32)))
    (hc1 : nth? hp 4 = some (.arr (T1.map .u32)))
    (hc2 : nth? hp 5 = some (.arr (T2.map .u32)))
    (hc3 : nth? hp 6 = some (.arr (T3.map .u32)))
    (hxk : tail.lookup "xk" = some (.hslice cb q 0 60 60))
    (hr : ∀ e, readRange (mkSt e sto fs hp g) cb q 0 60 = some (ws.map .u32)) :
    evalStmtList (mkSt (("r", .i64 (Int64.ofNat r)) :: rEnv (s0) (s1) (s2) (s3) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail) sto fs hp g) encRoundBody calls fuel
      = .ok (mkSt (("%t36", .u32 (T3.getD (u32_to_u8 (s2)).toNat 0)) :: ("%t35", .hptr 6 []) :: ("%t34", .u32 (T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0)) :: ("%t33", .hptr 5 []) :: ("%t32", .u32 (T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0)) :: ("%t31", .hptr 4 []) :: ("%t30", .u32 (T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0)) :: ("%t29", .hptr 3 []) :: ("%t28", .u32 (T3.getD (u32_to_u8 (s1)).toNat 0)) :: ("%t27", .hptr 6 []) :: ("%t26", .u32 (T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0)) :: ("%t25", .hptr 5 []) :: ("%t24", .u32 (T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0)) :: ("%t23", .hptr 4 []) :: ("%t22", .u32 (T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0)) :: ("%t21", .hptr 3 []) :: ("%t20", .u32 (T3.getD (u32_to_u8 (s0)).toNat 0)) :: ("%t19", .hptr 6 []) :: ("%t18", .u32 (T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0)) :: ("%t17", .hptr 5 []) :: ("%t16", .u32 (T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0)) :: ("%t15", .hptr 4 []) :: ("%t14", .u32 (T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0)) :: ("%t13", .hptr 3 []) :: ("%t12", .u32 (T3.getD (u32_to_u8 (s3)).toNat 0)) :: ("%t11", .hptr 6 []) :: ("%t10", .u32 (T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0)) :: ("%t9", .hptr 5 []) :: ("%t8", .u32 (T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0)) :: ("%t7", .hptr 4 []) :: ("%t6", .u32 (T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0)) :: ("%t5", .hptr 3 []) :: ("r", .i64 (Int64.ofNat r)) :: rEnv (ws.getD (k + 0) 0 ^^^ T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s3)).toNat 0) (ws.getD (k + 1) 0 ^^^ T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s0)).toNat 0) (ws.getD (k + 2) 0 ^^^ T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s1)).toNat 0) (ws.getD (k + 3) 0 ^^^ T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s2)).toNat 0) (ws.getD (k + 0) 0 ^^^ T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s3)).toNat 0) (ws.getD (k + 1) 0 ^^^ T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s0)).toNat 0) (ws.getD (k + 2) 0 ^^^ T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s1)).toNat 0) (ws.getD (k + 3) 0 ^^^ T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s2)).toNat 0) (Int64.ofNat (k + 4)) w2 w3 w4 tail) sto fs hp g, .fallthrough) := by
  unfold encRoundBody
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t5" "te0" 3 calls fuel hg0)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t6" _ (.u32 (T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t5" 3 T0 hT0 _ _ rfl hc0 (rd_idx_shr8 _ "s0" _ 24 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t7" "te1" 4 calls fuel hg1)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t8" _ (.u32 (T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t7" 4 T1 hT1 _ _ rfl hc1 (rd_idx_shr8 _ "s1" _ 16 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t9" "te2" 5 calls fuel hg2)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t10" _ (.u32 (T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t9" 5 T2 hT2 _ _ rfl hc2 (rd_idx_shr8 _ "s2" _ 8 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t11" "te3" 6 calls fuel hg3)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t12" _ (.u32 (T3.getD (u32_to_u8 (s3)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t11" 6 T3 hT3 _ _ rfl hc3 (rd_idx_u8var _ "s3" _ rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (assign_S "t0" _ (.u32 (ws.getD (k + 0) 0 ^^^ T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s3)).toNat 0))
    (("%t12", .u32 (T3.getD (u32_to_u8 (s3)).toNat 0)) :: ("%t11", .hptr 6 []) :: ("%t10", .u32 (T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0)) :: ("%t9", .hptr 5 []) :: ("%t8", .u32 (T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0)) :: ("%t7", .hptr 4 []) :: ("%t6", .u32 (T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0)) :: ("%t5", .hptr 3 []) :: ("r", .i64 (Int64.ofNat r)) :: rEnv (s0) (s1) (s2) (s3) (ws.getD (k + 0) 0 ^^^ T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s3)).toNat 0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail)
    calls fuel (by exact (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xk _ cb q ws hws k 0 (by omega) (by simp [mkSt, rEnv, List.lookup, hxk]) (hr _) rfl) rfl) rfl) rfl) rfl)) rfl (by simp [rEnv, envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t13" "te0" 3 calls fuel hg0)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t14" _ (.u32 (T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t13" 3 T0 hT0 _ _ rfl hc0 (rd_idx_shr8 _ "s1" _ 24 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t15" "te1" 4 calls fuel hg1)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t16" _ (.u32 (T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t15" 4 T1 hT1 _ _ rfl hc1 (rd_idx_shr8 _ "s2" _ 16 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t17" "te2" 5 calls fuel hg2)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t18" _ (.u32 (T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t17" 5 T2 hT2 _ _ rfl hc2 (rd_idx_shr8 _ "s3" _ 8 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t19" "te3" 6 calls fuel hg3)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t20" _ (.u32 (T3.getD (u32_to_u8 (s0)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t19" 6 T3 hT3 _ _ rfl hc3 (rd_idx_u8var _ "s0" _ rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (assign_S "t1" _ (.u32 (ws.getD (k + 1) 0 ^^^ T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s0)).toNat 0))
    (("%t20", .u32 (T3.getD (u32_to_u8 (s0)).toNat 0)) :: ("%t19", .hptr 6 []) :: ("%t18", .u32 (T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0)) :: ("%t17", .hptr 5 []) :: ("%t16", .u32 (T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0)) :: ("%t15", .hptr 4 []) :: ("%t14", .u32 (T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0)) :: ("%t13", .hptr 3 []) :: ("%t12", .u32 (T3.getD (u32_to_u8 (s3)).toNat 0)) :: ("%t11", .hptr 6 []) :: ("%t10", .u32 (T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0)) :: ("%t9", .hptr 5 []) :: ("%t8", .u32 (T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0)) :: ("%t7", .hptr 4 []) :: ("%t6", .u32 (T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0)) :: ("%t5", .hptr 3 []) :: ("r", .i64 (Int64.ofNat r)) :: rEnv (s0) (s1) (s2) (s3) (ws.getD (k + 0) 0 ^^^ T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s3)).toNat 0) (ws.getD (k + 1) 0 ^^^ T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s0)).toNat 0) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail)
    calls fuel (by exact (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xk _ cb q ws hws k 1 (by omega) (by simp [mkSt, rEnv, List.lookup, hxk]) (hr _) rfl) rfl) rfl) rfl) rfl)) rfl (by simp [rEnv, envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t21" "te0" 3 calls fuel hg0)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t22" _ (.u32 (T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t21" 3 T0 hT0 _ _ rfl hc0 (rd_idx_shr8 _ "s2" _ 24 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t23" "te1" 4 calls fuel hg1)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t24" _ (.u32 (T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t23" 4 T1 hT1 _ _ rfl hc1 (rd_idx_shr8 _ "s3" _ 16 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t25" "te2" 5 calls fuel hg2)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t26" _ (.u32 (T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t25" 5 T2 hT2 _ _ rfl hc2 (rd_idx_shr8 _ "s0" _ 8 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t27" "te3" 6 calls fuel hg3)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t28" _ (.u32 (T3.getD (u32_to_u8 (s1)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t27" 6 T3 hT3 _ _ rfl hc3 (rd_idx_u8var _ "s1" _ rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (assign_S "t2" _ (.u32 (ws.getD (k + 2) 0 ^^^ T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s1)).toNat 0))
    (("%t28", .u32 (T3.getD (u32_to_u8 (s1)).toNat 0)) :: ("%t27", .hptr 6 []) :: ("%t26", .u32 (T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0)) :: ("%t25", .hptr 5 []) :: ("%t24", .u32 (T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0)) :: ("%t23", .hptr 4 []) :: ("%t22", .u32 (T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0)) :: ("%t21", .hptr 3 []) :: ("%t20", .u32 (T3.getD (u32_to_u8 (s0)).toNat 0)) :: ("%t19", .hptr 6 []) :: ("%t18", .u32 (T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0)) :: ("%t17", .hptr 5 []) :: ("%t16", .u32 (T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0)) :: ("%t15", .hptr 4 []) :: ("%t14", .u32 (T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0)) :: ("%t13", .hptr 3 []) :: ("%t12", .u32 (T3.getD (u32_to_u8 (s3)).toNat 0)) :: ("%t11", .hptr 6 []) :: ("%t10", .u32 (T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0)) :: ("%t9", .hptr 5 []) :: ("%t8", .u32 (T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0)) :: ("%t7", .hptr 4 []) :: ("%t6", .u32 (T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0)) :: ("%t5", .hptr 3 []) :: ("r", .i64 (Int64.ofNat r)) :: rEnv (s0) (s1) (s2) (s3) (ws.getD (k + 0) 0 ^^^ T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s3)).toNat 0) (ws.getD (k + 1) 0 ^^^ T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s0)).toNat 0) (ws.getD (k + 2) 0 ^^^ T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s1)).toNat 0) (t3) (Int64.ofNat k) w2 w3 w4 tail)
    calls fuel (by exact (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xk _ cb q ws hws k 2 (by omega) (by simp [mkSt, rEnv, List.lookup, hxk]) (hr _) rfl) rfl) rfl) rfl) rfl)) rfl (by simp [rEnv, envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t29" "te0" 3 calls fuel hg0)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t30" _ (.u32 (T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t29" 3 T0 hT0 _ _ rfl hc0 (rd_idx_shr8 _ "s3" _ 24 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t31" "te1" 4 calls fuel hg1)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t32" _ (.u32 (T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t31" 4 T1 hT1 _ _ rfl hc1 (rd_idx_shr8 _ "s0" _ 16 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t33" "te2" 5 calls fuel hg2)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t34" _ (.u32 (T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t33" 5 T2 hT2 _ _ rfl hc2 (rd_idx_shr8 _ "s1" _ 8 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t35" "te3" 6 calls fuel hg3)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t36" _ (.u32 (T3.getD (u32_to_u8 (s2)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t35" 6 T3 hT3 _ _ rfl hc3 (rd_idx_u8var _ "s2" _ rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (assign_S "t3" _ (.u32 (ws.getD (k + 3) 0 ^^^ T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s2)).toNat 0))
    (("%t36", .u32 (T3.getD (u32_to_u8 (s2)).toNat 0)) :: ("%t35", .hptr 6 []) :: ("%t34", .u32 (T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0)) :: ("%t33", .hptr 5 []) :: ("%t32", .u32 (T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0)) :: ("%t31", .hptr 4 []) :: ("%t30", .u32 (T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0)) :: ("%t29", .hptr 3 []) :: ("%t28", .u32 (T3.getD (u32_to_u8 (s1)).toNat 0)) :: ("%t27", .hptr 6 []) :: ("%t26", .u32 (T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0)) :: ("%t25", .hptr 5 []) :: ("%t24", .u32 (T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0)) :: ("%t23", .hptr 4 []) :: ("%t22", .u32 (T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0)) :: ("%t21", .hptr 3 []) :: ("%t20", .u32 (T3.getD (u32_to_u8 (s0)).toNat 0)) :: ("%t19", .hptr 6 []) :: ("%t18", .u32 (T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0)) :: ("%t17", .hptr 5 []) :: ("%t16", .u32 (T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0)) :: ("%t15", .hptr 4 []) :: ("%t14", .u32 (T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0)) :: ("%t13", .hptr 3 []) :: ("%t12", .u32 (T3.getD (u32_to_u8 (s3)).toNat 0)) :: ("%t11", .hptr 6 []) :: ("%t10", .u32 (T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0)) :: ("%t9", .hptr 5 []) :: ("%t8", .u32 (T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0)) :: ("%t7", .hptr 4 []) :: ("%t6", .u32 (T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0)) :: ("%t5", .hptr 3 []) :: ("r", .i64 (Int64.ofNat r)) :: rEnv (s0) (s1) (s2) (s3) (ws.getD (k + 0) 0 ^^^ T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s3)).toNat 0) (ws.getD (k + 1) 0 ^^^ T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s0)).toNat 0) (ws.getD (k + 2) 0 ^^^ T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s1)).toNat 0) (ws.getD (k + 3) 0 ^^^ T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s2)).toNat 0) (Int64.ofNat k) w2 w3 w4 tail)
    calls fuel (by exact (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xk _ cb q ws hws k 3 (by omega) (by simp [mkSt, rEnv, List.lookup, hxk]) (hr _) rfl) rfl) rfl) rfl) rfl)) rfl (by simp [rEnv, envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (compound_S .add "k" (.lit 4) (.i64 (Int64.ofNat (k + 4)))
    (("%t36", .u32 (T3.getD (u32_to_u8 (s2)).toNat 0)) :: ("%t35", .hptr 6 []) :: ("%t34", .u32 (T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0)) :: ("%t33", .hptr 5 []) :: ("%t32", .u32 (T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0)) :: ("%t31", .hptr 4 []) :: ("%t30", .u32 (T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0)) :: ("%t29", .hptr 3 []) :: ("%t28", .u32 (T3.getD (u32_to_u8 (s1)).toNat 0)) :: ("%t27", .hptr 6 []) :: ("%t26", .u32 (T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0)) :: ("%t25", .hptr 5 []) :: ("%t24", .u32 (T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0)) :: ("%t23", .hptr 4 []) :: ("%t22", .u32 (T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0)) :: ("%t21", .hptr 3 []) :: ("%t20", .u32 (T3.getD (u32_to_u8 (s0)).toNat 0)) :: ("%t19", .hptr 6 []) :: ("%t18", .u32 (T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0)) :: ("%t17", .hptr 5 []) :: ("%t16", .u32 (T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0)) :: ("%t15", .hptr 4 []) :: ("%t14", .u32 (T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0)) :: ("%t13", .hptr 3 []) :: ("%t12", .u32 (T3.getD (u32_to_u8 (s3)).toNat 0)) :: ("%t11", .hptr 6 []) :: ("%t10", .u32 (T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0)) :: ("%t9", .hptr 5 []) :: ("%t8", .u32 (T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0)) :: ("%t7", .hptr 4 []) :: ("%t6", .u32 (T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0)) :: ("%t5", .hptr 3 []) :: ("r", .i64 (Int64.ofNat r)) :: rEnv (s0) (s1) (s2) (s3) (ws.getD (k + 0) 0 ^^^ T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s3)).toNat 0) (ws.getD (k + 1) 0 ^^^ T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s0)).toNat 0) (ws.getD (k + 2) 0 ^^^ T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s1)).toNat 0) (ws.getD (k + 3) 0 ^^^ T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s2)).toNat 0) (Int64.ofNat (k + 4)) w2 w3 w4 tail)
    calls fuel (by rw [Int64.ofNat_add]; exact rd_k_add _ _ 4 rfl) (by simp [rEnv, envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (storeN_S _ _
    [.frame ⟨fs.length, "s0", []⟩, .frame ⟨fs.length, "s1", []⟩, .frame ⟨fs.length, "s2", []⟩, .frame ⟨fs.length, "s3", []⟩]
    [.u32 (ws.getD (k + 0) 0 ^^^ T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s3)).toNat 0), .u32 (ws.getD (k + 1) 0 ^^^ T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s0)).toNat 0), .u32 (ws.getD (k + 2) 0 ^^^ T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s1)).toNat 0), .u32 (ws.getD (k + 3) 0 ^^^ T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s2)).toNat 0)]
    (("%t36", .u32 (T3.getD (u32_to_u8 (s2)).toNat 0)) :: ("%t35", .hptr 6 []) :: ("%t34", .u32 (T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0)) :: ("%t33", .hptr 5 []) :: ("%t32", .u32 (T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0)) :: ("%t31", .hptr 4 []) :: ("%t30", .u32 (T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0)) :: ("%t29", .hptr 3 []) :: ("%t28", .u32 (T3.getD (u32_to_u8 (s1)).toNat 0)) :: ("%t27", .hptr 6 []) :: ("%t26", .u32 (T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0)) :: ("%t25", .hptr 5 []) :: ("%t24", .u32 (T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0)) :: ("%t23", .hptr 4 []) :: ("%t22", .u32 (T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0)) :: ("%t21", .hptr 3 []) :: ("%t20", .u32 (T3.getD (u32_to_u8 (s0)).toNat 0)) :: ("%t19", .hptr 6 []) :: ("%t18", .u32 (T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0)) :: ("%t17", .hptr 5 []) :: ("%t16", .u32 (T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0)) :: ("%t15", .hptr 4 []) :: ("%t14", .u32 (T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0)) :: ("%t13", .hptr 3 []) :: ("%t12", .u32 (T3.getD (u32_to_u8 (s3)).toNat 0)) :: ("%t11", .hptr 6 []) :: ("%t10", .u32 (T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0)) :: ("%t9", .hptr 5 []) :: ("%t8", .u32 (T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0)) :: ("%t7", .hptr 4 []) :: ("%t6", .u32 (T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0)) :: ("%t5", .hptr 3 []) :: ("r", .i64 (Int64.ofNat r)) :: rEnv (ws.getD (k + 0) 0 ^^^ T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s3)).toNat 0) (ws.getD (k + 1) 0 ^^^ T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s0)).toNat 0) (ws.getD (k + 2) 0 ^^^ T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s1)).toNat 0) (ws.getD (k + 3) 0 ^^^ T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s2)).toNat 0) (ws.getD (k + 0) 0 ^^^ T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s3)).toNat 0) (ws.getD (k + 1) 0 ^^^ T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s0)).toNat 0) (ws.getD (k + 2) 0 ^^^ T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s1)).toNat 0) (ws.getD (k + 3) 0 ^^^ T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s2)).toNat 0) (Int64.ofNat (k + 4)) w2 w3 w4 tail) hp calls fuel rfl rfl rfl
    (by simp [writeLocs, writeLoc, writePtr, mkSt, rEnv, updVar, writePath, sameKind]))).trans ?_
  simp only [evalStmtList]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- One middle round of `decryptBlockGeneric` (its 38 statements) over a free state: the four tables `T0`–`T3` in cells 7–10 under the names `td0`–`td3`, the round keys `ws` behind `xk`. -/
theorem decRound_free (sto : Store) (fs : List (List (String × GoValue))) (hp : List GoValue)
    (g : List (String × Nat)) (r k : Nat) (hk : k + 3 < 60)
    (s0 s1 s2 s3 t0 t1 t2 t3 : UInt32) (w2 w3 w4 : GoValue) (tail : List (String × GoValue))
    (calls : Calls) (fuel : Nat)
    (T0 T1 T2 T3 : List UInt32) (hT0 : T0.length = 256) (hT1 : T1.length = 256)
    (hT2 : T2.length = 256) (hT3 : T3.length = 256)
    (ws : List UInt32) (hws : ws.length = 60) (cb : Nat) (q : List Step)
    (hg0 : g.lookup "td0" = some 7)
    (hg1 : g.lookup "td1" = some 8)
    (hg2 : g.lookup "td2" = some 9)
    (hg3 : g.lookup "td3" = some 10)
    (hc0 : nth? hp 7 = some (.arr (T0.map .u32)))
    (hc1 : nth? hp 8 = some (.arr (T1.map .u32)))
    (hc2 : nth? hp 9 = some (.arr (T2.map .u32)))
    (hc3 : nth? hp 10 = some (.arr (T3.map .u32)))
    (hxk : tail.lookup "xk" = some (.hslice cb q 0 60 60))
    (hr : ∀ e, readRange (mkSt e sto fs hp g) cb q 0 60 = some (ws.map .u32)) :
    evalStmtList (mkSt (("r", .i64 (Int64.ofNat r)) :: rEnv (s0) (s1) (s2) (s3) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail) sto fs hp g) decRoundBody calls fuel
      = .ok (mkSt (("%t36", .u32 (T3.getD (u32_to_u8 (s0)).toNat 0)) :: ("%t35", .hptr 10 []) :: ("%t34", .u32 (T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0)) :: ("%t33", .hptr 9 []) :: ("%t32", .u32 (T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0)) :: ("%t31", .hptr 8 []) :: ("%t30", .u32 (T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0)) :: ("%t29", .hptr 7 []) :: ("%t28", .u32 (T3.getD (u32_to_u8 (s3)).toNat 0)) :: ("%t27", .hptr 10 []) :: ("%t26", .u32 (T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0)) :: ("%t25", .hptr 9 []) :: ("%t24", .u32 (T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0)) :: ("%t23", .hptr 8 []) :: ("%t22", .u32 (T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0)) :: ("%t21", .hptr 7 []) :: ("%t20", .u32 (T3.getD (u32_to_u8 (s2)).toNat 0)) :: ("%t19", .hptr 10 []) :: ("%t18", .u32 (T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0)) :: ("%t17", .hptr 9 []) :: ("%t16", .u32 (T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0)) :: ("%t15", .hptr 8 []) :: ("%t14", .u32 (T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0)) :: ("%t13", .hptr 7 []) :: ("%t12", .u32 (T3.getD (u32_to_u8 (s1)).toNat 0)) :: ("%t11", .hptr 10 []) :: ("%t10", .u32 (T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0)) :: ("%t9", .hptr 9 []) :: ("%t8", .u32 (T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0)) :: ("%t7", .hptr 8 []) :: ("%t6", .u32 (T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0)) :: ("%t5", .hptr 7 []) :: ("r", .i64 (Int64.ofNat r)) :: rEnv (ws.getD (k + 0) 0 ^^^ T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s1)).toNat 0) (ws.getD (k + 1) 0 ^^^ T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s2)).toNat 0) (ws.getD (k + 2) 0 ^^^ T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s3)).toNat 0) (ws.getD (k + 3) 0 ^^^ T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s0)).toNat 0) (ws.getD (k + 0) 0 ^^^ T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s1)).toNat 0) (ws.getD (k + 1) 0 ^^^ T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s2)).toNat 0) (ws.getD (k + 2) 0 ^^^ T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s3)).toNat 0) (ws.getD (k + 3) 0 ^^^ T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s0)).toNat 0) (Int64.ofNat (k + 4)) w2 w3 w4 tail) sto fs hp g, .fallthrough) := by
  unfold decRoundBody
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t5" "td0" 7 calls fuel hg0)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t6" _ (.u32 (T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t5" 7 T0 hT0 _ _ rfl hc0 (rd_idx_shr8 _ "s0" _ 24 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t7" "td1" 8 calls fuel hg1)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t8" _ (.u32 (T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t7" 8 T1 hT1 _ _ rfl hc1 (rd_idx_shr8 _ "s3" _ 16 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t9" "td2" 9 calls fuel hg2)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t10" _ (.u32 (T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t9" 9 T2 hT2 _ _ rfl hc2 (rd_idx_shr8 _ "s2" _ 8 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t11" "td3" 10 calls fuel hg3)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t12" _ (.u32 (T3.getD (u32_to_u8 (s1)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t11" 10 T3 hT3 _ _ rfl hc3 (rd_idx_u8var _ "s1" _ rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (assign_S "t0" _ (.u32 (ws.getD (k + 0) 0 ^^^ T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s1)).toNat 0))
    (("%t12", .u32 (T3.getD (u32_to_u8 (s1)).toNat 0)) :: ("%t11", .hptr 10 []) :: ("%t10", .u32 (T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0)) :: ("%t9", .hptr 9 []) :: ("%t8", .u32 (T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0)) :: ("%t7", .hptr 8 []) :: ("%t6", .u32 (T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0)) :: ("%t5", .hptr 7 []) :: ("r", .i64 (Int64.ofNat r)) :: rEnv (s0) (s1) (s2) (s3) (ws.getD (k + 0) 0 ^^^ T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s1)).toNat 0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail)
    calls fuel (by exact (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xk _ cb q ws hws k 0 (by omega) (by simp [mkSt, rEnv, List.lookup, hxk]) (hr _) rfl) rfl) rfl) rfl) rfl)) rfl (by simp [rEnv, envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t13" "td0" 7 calls fuel hg0)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t14" _ (.u32 (T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t13" 7 T0 hT0 _ _ rfl hc0 (rd_idx_shr8 _ "s1" _ 24 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t15" "td1" 8 calls fuel hg1)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t16" _ (.u32 (T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t15" 8 T1 hT1 _ _ rfl hc1 (rd_idx_shr8 _ "s0" _ 16 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t17" "td2" 9 calls fuel hg2)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t18" _ (.u32 (T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t17" 9 T2 hT2 _ _ rfl hc2 (rd_idx_shr8 _ "s3" _ 8 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t19" "td3" 10 calls fuel hg3)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t20" _ (.u32 (T3.getD (u32_to_u8 (s2)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t19" 10 T3 hT3 _ _ rfl hc3 (rd_idx_u8var _ "s2" _ rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (assign_S "t1" _ (.u32 (ws.getD (k + 1) 0 ^^^ T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s2)).toNat 0))
    (("%t20", .u32 (T3.getD (u32_to_u8 (s2)).toNat 0)) :: ("%t19", .hptr 10 []) :: ("%t18", .u32 (T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0)) :: ("%t17", .hptr 9 []) :: ("%t16", .u32 (T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0)) :: ("%t15", .hptr 8 []) :: ("%t14", .u32 (T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0)) :: ("%t13", .hptr 7 []) :: ("%t12", .u32 (T3.getD (u32_to_u8 (s1)).toNat 0)) :: ("%t11", .hptr 10 []) :: ("%t10", .u32 (T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0)) :: ("%t9", .hptr 9 []) :: ("%t8", .u32 (T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0)) :: ("%t7", .hptr 8 []) :: ("%t6", .u32 (T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0)) :: ("%t5", .hptr 7 []) :: ("r", .i64 (Int64.ofNat r)) :: rEnv (s0) (s1) (s2) (s3) (ws.getD (k + 0) 0 ^^^ T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s1)).toNat 0) (ws.getD (k + 1) 0 ^^^ T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s2)).toNat 0) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail)
    calls fuel (by exact (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xk _ cb q ws hws k 1 (by omega) (by simp [mkSt, rEnv, List.lookup, hxk]) (hr _) rfl) rfl) rfl) rfl) rfl)) rfl (by simp [rEnv, envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t21" "td0" 7 calls fuel hg0)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t22" _ (.u32 (T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t21" 7 T0 hT0 _ _ rfl hc0 (rd_idx_shr8 _ "s2" _ 24 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t23" "td1" 8 calls fuel hg1)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t24" _ (.u32 (T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t23" 8 T1 hT1 _ _ rfl hc1 (rd_idx_shr8 _ "s1" _ 16 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t25" "td2" 9 calls fuel hg2)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t26" _ (.u32 (T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t25" 9 T2 hT2 _ _ rfl hc2 (rd_idx_shr8 _ "s0" _ 8 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t27" "td3" 10 calls fuel hg3)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t28" _ (.u32 (T3.getD (u32_to_u8 (s3)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t27" 10 T3 hT3 _ _ rfl hc3 (rd_idx_u8var _ "s3" _ rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (assign_S "t2" _ (.u32 (ws.getD (k + 2) 0 ^^^ T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s3)).toNat 0))
    (("%t28", .u32 (T3.getD (u32_to_u8 (s3)).toNat 0)) :: ("%t27", .hptr 10 []) :: ("%t26", .u32 (T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0)) :: ("%t25", .hptr 9 []) :: ("%t24", .u32 (T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0)) :: ("%t23", .hptr 8 []) :: ("%t22", .u32 (T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0)) :: ("%t21", .hptr 7 []) :: ("%t20", .u32 (T3.getD (u32_to_u8 (s2)).toNat 0)) :: ("%t19", .hptr 10 []) :: ("%t18", .u32 (T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0)) :: ("%t17", .hptr 9 []) :: ("%t16", .u32 (T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0)) :: ("%t15", .hptr 8 []) :: ("%t14", .u32 (T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0)) :: ("%t13", .hptr 7 []) :: ("%t12", .u32 (T3.getD (u32_to_u8 (s1)).toNat 0)) :: ("%t11", .hptr 10 []) :: ("%t10", .u32 (T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0)) :: ("%t9", .hptr 9 []) :: ("%t8", .u32 (T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0)) :: ("%t7", .hptr 8 []) :: ("%t6", .u32 (T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0)) :: ("%t5", .hptr 7 []) :: ("r", .i64 (Int64.ofNat r)) :: rEnv (s0) (s1) (s2) (s3) (ws.getD (k + 0) 0 ^^^ T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s1)).toNat 0) (ws.getD (k + 1) 0 ^^^ T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s2)).toNat 0) (ws.getD (k + 2) 0 ^^^ T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s3)).toNat 0) (t3) (Int64.ofNat k) w2 w3 w4 tail)
    calls fuel (by exact (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xk _ cb q ws hws k 2 (by omega) (by simp [mkSt, rEnv, List.lookup, hxk]) (hr _) rfl) rfl) rfl) rfl) rfl)) rfl (by simp [rEnv, envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t29" "td0" 7 calls fuel hg0)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t30" _ (.u32 (T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t29" 7 T0 hT0 _ _ rfl hc0 (rd_idx_shr8 _ "s3" _ 24 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t31" "td1" 8 calls fuel hg1)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t32" _ (.u32 (T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t31" 8 T1 hT1 _ _ rfl hc1 (rd_idx_shr8 _ "s2" _ 16 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t33" "td2" 9 calls fuel hg2)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t34" _ (.u32 (T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t33" 9 T2 hT2 _ _ rfl hc2 (rd_idx_shr8 _ "s1" _ 8 (by omega) rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t35" "td3" 10 calls fuel hg3)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t36" _ (.u32 (T3.getD (u32_to_u8 (s0)).toNat 0)) calls fuel
    (by exact rd_tab _ "%t35" 10 T3 hT3 _ _ rfl hc3 (rd_idx_u8var _ "s0" _ rfl)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (assign_S "t3" _ (.u32 (ws.getD (k + 3) 0 ^^^ T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s0)).toNat 0))
    (("%t36", .u32 (T3.getD (u32_to_u8 (s0)).toNat 0)) :: ("%t35", .hptr 10 []) :: ("%t34", .u32 (T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0)) :: ("%t33", .hptr 9 []) :: ("%t32", .u32 (T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0)) :: ("%t31", .hptr 8 []) :: ("%t30", .u32 (T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0)) :: ("%t29", .hptr 7 []) :: ("%t28", .u32 (T3.getD (u32_to_u8 (s3)).toNat 0)) :: ("%t27", .hptr 10 []) :: ("%t26", .u32 (T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0)) :: ("%t25", .hptr 9 []) :: ("%t24", .u32 (T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0)) :: ("%t23", .hptr 8 []) :: ("%t22", .u32 (T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0)) :: ("%t21", .hptr 7 []) :: ("%t20", .u32 (T3.getD (u32_to_u8 (s2)).toNat 0)) :: ("%t19", .hptr 10 []) :: ("%t18", .u32 (T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0)) :: ("%t17", .hptr 9 []) :: ("%t16", .u32 (T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0)) :: ("%t15", .hptr 8 []) :: ("%t14", .u32 (T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0)) :: ("%t13", .hptr 7 []) :: ("%t12", .u32 (T3.getD (u32_to_u8 (s1)).toNat 0)) :: ("%t11", .hptr 10 []) :: ("%t10", .u32 (T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0)) :: ("%t9", .hptr 9 []) :: ("%t8", .u32 (T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0)) :: ("%t7", .hptr 8 []) :: ("%t6", .u32 (T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0)) :: ("%t5", .hptr 7 []) :: ("r", .i64 (Int64.ofNat r)) :: rEnv (s0) (s1) (s2) (s3) (ws.getD (k + 0) 0 ^^^ T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s1)).toNat 0) (ws.getD (k + 1) 0 ^^^ T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s2)).toNat 0) (ws.getD (k + 2) 0 ^^^ T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s3)).toNat 0) (ws.getD (k + 3) 0 ^^^ T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s0)).toNat 0) (Int64.ofNat k) w2 w3 w4 tail)
    calls fuel (by exact (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xor _ _ _ _ _ rfl rfl (rd_xk _ cb q ws hws k 3 (by omega) (by simp [mkSt, rEnv, List.lookup, hxk]) (hr _) rfl) rfl) rfl) rfl) rfl)) rfl (by simp [rEnv, envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (compound_S .add "k" (.lit 4) (.i64 (Int64.ofNat (k + 4)))
    (("%t36", .u32 (T3.getD (u32_to_u8 (s0)).toNat 0)) :: ("%t35", .hptr 10 []) :: ("%t34", .u32 (T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0)) :: ("%t33", .hptr 9 []) :: ("%t32", .u32 (T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0)) :: ("%t31", .hptr 8 []) :: ("%t30", .u32 (T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0)) :: ("%t29", .hptr 7 []) :: ("%t28", .u32 (T3.getD (u32_to_u8 (s3)).toNat 0)) :: ("%t27", .hptr 10 []) :: ("%t26", .u32 (T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0)) :: ("%t25", .hptr 9 []) :: ("%t24", .u32 (T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0)) :: ("%t23", .hptr 8 []) :: ("%t22", .u32 (T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0)) :: ("%t21", .hptr 7 []) :: ("%t20", .u32 (T3.getD (u32_to_u8 (s2)).toNat 0)) :: ("%t19", .hptr 10 []) :: ("%t18", .u32 (T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0)) :: ("%t17", .hptr 9 []) :: ("%t16", .u32 (T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0)) :: ("%t15", .hptr 8 []) :: ("%t14", .u32 (T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0)) :: ("%t13", .hptr 7 []) :: ("%t12", .u32 (T3.getD (u32_to_u8 (s1)).toNat 0)) :: ("%t11", .hptr 10 []) :: ("%t10", .u32 (T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0)) :: ("%t9", .hptr 9 []) :: ("%t8", .u32 (T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0)) :: ("%t7", .hptr 8 []) :: ("%t6", .u32 (T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0)) :: ("%t5", .hptr 7 []) :: ("r", .i64 (Int64.ofNat r)) :: rEnv (s0) (s1) (s2) (s3) (ws.getD (k + 0) 0 ^^^ T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s1)).toNat 0) (ws.getD (k + 1) 0 ^^^ T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s2)).toNat 0) (ws.getD (k + 2) 0 ^^^ T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s3)).toNat 0) (ws.getD (k + 3) 0 ^^^ T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s0)).toNat 0) (Int64.ofNat (k + 4)) w2 w3 w4 tail)
    calls fuel (by rw [Int64.ofNat_add]; exact rd_k_add _ _ 4 rfl) (by simp [rEnv, envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (storeN_S _ _
    [.frame ⟨fs.length, "s0", []⟩, .frame ⟨fs.length, "s1", []⟩, .frame ⟨fs.length, "s2", []⟩, .frame ⟨fs.length, "s3", []⟩]
    [.u32 (ws.getD (k + 0) 0 ^^^ T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s1)).toNat 0), .u32 (ws.getD (k + 1) 0 ^^^ T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s2)).toNat 0), .u32 (ws.getD (k + 2) 0 ^^^ T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s3)).toNat 0), .u32 (ws.getD (k + 3) 0 ^^^ T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s0)).toNat 0)]
    (("%t36", .u32 (T3.getD (u32_to_u8 (s0)).toNat 0)) :: ("%t35", .hptr 10 []) :: ("%t34", .u32 (T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0)) :: ("%t33", .hptr 9 []) :: ("%t32", .u32 (T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0)) :: ("%t31", .hptr 8 []) :: ("%t30", .u32 (T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0)) :: ("%t29", .hptr 7 []) :: ("%t28", .u32 (T3.getD (u32_to_u8 (s3)).toNat 0)) :: ("%t27", .hptr 10 []) :: ("%t26", .u32 (T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0)) :: ("%t25", .hptr 9 []) :: ("%t24", .u32 (T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0)) :: ("%t23", .hptr 8 []) :: ("%t22", .u32 (T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0)) :: ("%t21", .hptr 7 []) :: ("%t20", .u32 (T3.getD (u32_to_u8 (s2)).toNat 0)) :: ("%t19", .hptr 10 []) :: ("%t18", .u32 (T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0)) :: ("%t17", .hptr 9 []) :: ("%t16", .u32 (T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0)) :: ("%t15", .hptr 8 []) :: ("%t14", .u32 (T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0)) :: ("%t13", .hptr 7 []) :: ("%t12", .u32 (T3.getD (u32_to_u8 (s1)).toNat 0)) :: ("%t11", .hptr 10 []) :: ("%t10", .u32 (T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0)) :: ("%t9", .hptr 9 []) :: ("%t8", .u32 (T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0)) :: ("%t7", .hptr 8 []) :: ("%t6", .u32 (T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0)) :: ("%t5", .hptr 7 []) :: ("r", .i64 (Int64.ofNat r)) :: rEnv (ws.getD (k + 0) 0 ^^^ T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s1)).toNat 0) (ws.getD (k + 1) 0 ^^^ T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s2)).toNat 0) (ws.getD (k + 2) 0 ^^^ T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s3)).toNat 0) (ws.getD (k + 3) 0 ^^^ T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s0)).toNat 0) (ws.getD (k + 0) 0 ^^^ T0.getD (u32_to_u8 ((s0) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s3) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s2) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s1)).toNat 0) (ws.getD (k + 1) 0 ^^^ T0.getD (u32_to_u8 ((s1) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s0) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s3) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s2)).toNat 0) (ws.getD (k + 2) 0 ^^^ T0.getD (u32_to_u8 ((s2) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s1) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s0) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s3)).toNat 0) (ws.getD (k + 3) 0 ^^^ T0.getD (u32_to_u8 ((s3) >>> 24)).toNat 0 ^^^ T1.getD (u32_to_u8 ((s2) >>> 16)).toNat 0 ^^^ T2.getD (u32_to_u8 ((s1) >>> 8)).toNat 0 ^^^ T3.getD (u32_to_u8 (s0)).toNat 0) (Int64.ofNat (k + 4)) w2 w3 w4 tail) hp calls fuel rfl rfl rfl
    (by simp [writeLocs, writeLoc, writePtr, mkSt, rEnv, updVar, writePath, sameKind]))).trans ?_
  simp only [evalStmtList]

/-! ## The last round and the stores over a free state -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The last round of `encryptBlockGeneric` and its stores over a free state: the S-box `S` in cell 1 under the name `sbox0`, the round keys `ws` behind `xk`, the destination a byte array `ds` at heap cell `cd`, path `qd`. The round reads `t0`–`t3`; the sixteen bytes go to `dst` at `offd`. -/
theorem encTail_free (m fuel : Nat) (sto : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (k : Nat) (hk : k + 3 < 60)
    (s0 s1 s2 s3 t0 t1 t2 t3 : UInt32) (w2 w3 w4 : GoValue) (tail : List (String × GoValue))
    (S : List UInt8) (hS : S.length = 256)
    (hgS : g.lookup "sbox0" = some 1) (hcS : nth? hp 1 = some (.arr (S.map .u8)))
    (ws : List UInt32) (hws : ws.length = 60) (cb : Nat) (q : List Step)
    (hxk : tail.lookup "xk" = some (.hslice cb q 0 60 60))
    (hr : ∀ e, readRange (mkSt e sto fs hp g) cb q 0 60 = some (ws.map .u32))
    (cd : Nat) (qd : List Step) (offd lend capd : Nat) (ds : List UInt8)
    (hdl : tail.lookup "dst" = some (.hslice cd qd offd lend capd))
    (hdst : readPath (.arr hp) (.idx cd :: qd) = some (.arr (ds.map .u8)))
    (hld : 16 ≤ lend) (hcd : 16 ≤ capd) (hod : offd + lend ≤ ds.length) :
    ∃ e' hp', modP (.arr hp) (.idx cd :: qd)
        (fun _ => some (.arr ((ds.take offd ++ (beBytes32 ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0) ++ beBytes32 ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0) ++ beBytes32 ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0) ++ beBytes32 ((u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 3) 0)) ++ ds.drop (offd + 16)).map .u8))) = some (.arr hp') ∧
      evalStmtList (mkSt (rEnv (s0) (s1) (s2) (s3) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail) sto fs hp g) (encLast ++ encPost)
        (callWith aesProg (m + 1)) fuel = .ok (mkSt e' sto fs hp' g, .fallthrough) := by
  have hdr : ∀ e, readRange (mkSt e sto fs hp g) cd qd offd lend
      = some (((ds.drop offd).take lend).map .u8) := fun e =>
    rd_range_of_path (mkSt e sto fs hp g) cd qd ds hdst offd lend hod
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
  have hl4 : ∀ v : UInt32, (beBytes32 v).length = 4 := fun _ => rfl
  obtain ⟨hp1, hm1, hd1, hc1⟩ := bePutUint32_call m (mkSt (("%t69", .u8 (((ds.drop offd).take lend).getD 15 0)) :: ("%t68", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t67", .hptr 1 []) :: ("%t66", .u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) :: ("%t65", .hptr 1 []) :: ("%t64", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t63", .hptr 1 []) :: ("%t62", .u8 (S.getD ((t3) >>> 24).toNat 0)) :: ("%t61", .hptr 1 []) :: ("%t60", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t59", .hptr 1 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 1 []) :: ("%t56", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 1 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 1 []) :: ("%t52", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t51", .hptr 1 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 1 []) :: ("%t48", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 1 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 1 []) :: ("%t44", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t43", .hptr 1 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 1 []) :: ("%t40", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 1 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 1 []) :: rEnv ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0) ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0) ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0) ((u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 3) 0) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail) sto fs hp g) cd qd (offd + 0) 4 (capd - 0) ds ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0) hdst (by omega) (by omega)
  obtain ⟨hp2, hm2, hd2, hc2⟩ := bePutUint32_call m (mkSt (("%t69", .u8 (((ds.drop offd).take lend).getD 15 0)) :: ("%t68", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t67", .hptr 1 []) :: ("%t66", .u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) :: ("%t65", .hptr 1 []) :: ("%t64", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t63", .hptr 1 []) :: ("%t62", .u8 (S.getD ((t3) >>> 24).toNat 0)) :: ("%t61", .hptr 1 []) :: ("%t60", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t59", .hptr 1 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 1 []) :: ("%t56", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 1 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 1 []) :: ("%t52", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t51", .hptr 1 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 1 []) :: ("%t48", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 1 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 1 []) :: ("%t44", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t43", .hptr 1 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 1 []) :: ("%t40", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 1 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 1 []) :: rEnv ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0) ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0) ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0) ((u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 3) 0) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail) sto fs hp1 g) cd qd (offd + 4) 4 (capd - 4) _ ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0) hd1 (by omega) (by simp only [List.length_append, List.length_take, List.length_drop, hl4]; omega)
  obtain ⟨hp3, hm3, hd3, hc3⟩ := bePutUint32_call m (mkSt (("%t69", .u8 (((ds.drop offd).take lend).getD 15 0)) :: ("%t68", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t67", .hptr 1 []) :: ("%t66", .u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) :: ("%t65", .hptr 1 []) :: ("%t64", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t63", .hptr 1 []) :: ("%t62", .u8 (S.getD ((t3) >>> 24).toNat 0)) :: ("%t61", .hptr 1 []) :: ("%t60", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t59", .hptr 1 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 1 []) :: ("%t56", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 1 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 1 []) :: ("%t52", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t51", .hptr 1 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 1 []) :: ("%t48", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 1 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 1 []) :: ("%t44", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t43", .hptr 1 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 1 []) :: ("%t40", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 1 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 1 []) :: rEnv ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0) ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0) ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0) ((u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 3) 0) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail) sto fs hp2 g) cd qd (offd + 8) 4 (capd - 8) _ ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0) hd2 (by omega) (by simp only [List.length_append, List.length_take, List.length_drop, hl4]; omega)
  obtain ⟨hp4, hm4, -, hc4⟩ := bePutUint32_call m (mkSt (("%t69", .u8 (((ds.drop offd).take lend).getD 15 0)) :: ("%t68", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t67", .hptr 1 []) :: ("%t66", .u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) :: ("%t65", .hptr 1 []) :: ("%t64", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t63", .hptr 1 []) :: ("%t62", .u8 (S.getD ((t3) >>> 24).toNat 0)) :: ("%t61", .hptr 1 []) :: ("%t60", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t59", .hptr 1 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 1 []) :: ("%t56", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 1 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 1 []) :: ("%t52", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t51", .hptr 1 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 1 []) :: ("%t48", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 1 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 1 []) :: ("%t44", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t43", .hptr 1 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 1 []) :: ("%t40", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 1 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 1 []) :: rEnv ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0) ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0) ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0) ((u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 3) 0) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail) sto fs hp3 g) cd qd (offd + 12) 4 (capd - 12) _ ((u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 3) 0) hd3 (by omega) (by simp only [List.length_append, List.length_take, List.length_drop, hl4]; omega)
  refine ⟨(("%t69", .u8 (((ds.drop offd).take lend).getD 15 0)) :: ("%t68", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t67", .hptr 1 []) :: ("%t66", .u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) :: ("%t65", .hptr 1 []) :: ("%t64", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t63", .hptr 1 []) :: ("%t62", .u8 (S.getD ((t3) >>> 24).toNat 0)) :: ("%t61", .hptr 1 []) :: ("%t60", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t59", .hptr 1 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 1 []) :: ("%t56", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 1 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 1 []) :: ("%t52", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t51", .hptr 1 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 1 []) :: ("%t48", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 1 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 1 []) :: ("%t44", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t43", .hptr 1 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 1 []) :: ("%t40", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 1 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 1 []) :: rEnv ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0) ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0) ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0) ((u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 3) 0) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail), hp4, ?_, ?_⟩
  · have h := modP_const_trans _ _ _ _ _ _ _ (modP_const_trans _ _ _ _ _ _ _ (modP_const_trans _ _ _ _ _ _ _ hm1 hm2) hm3) hm4
    rw [rd_splice4 ds offd (beBytes32 ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0)) (beBytes32 ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0)) (beBytes32 ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0)) (beBytes32 ((u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 3) 0)) (hl4 _) (hl4 _) (hl4 _) (hl4 _) (by omega) _ _ _ rfl rfl rfl] at h
    exact h
  · refine (evalStmtList_cons _ _ _ _ _ fuel (compound_S .xor "s0" (.index (.var "xk") (.bin .add (.var "k") (.lit 0))) (.u32 ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0))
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
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t69" _ (.u8 (((ds.drop offd).take lend).getD 15 0)) _ fuel
      (by exact rd_index_u8 _ "dst" cd qd offd lend capd _ (by simp [mkSt, rEnv, List.lookup, hdl]) (hdr _) 15 (by omega) (by omega)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (call_S "byteorder.BEPutUint32" _ [.hslice cd qd (offd + 0) 4 (capd - 0), .u32 ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0)] none hp1 _ fuel
      (by exact rd_args_put _ "dst" cd qd offd lend capd 0 4 (0 + 4) "s0" _ (by simp [mkSt, rEnv, List.lookup, hdl]) rfl rfl (by omega) (by omega)) (by exact hc1))).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (call_S "byteorder.BEPutUint32" _ [.hslice cd qd (offd + 4) 4 (capd - 4), .u32 ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0)] none hp2 _ fuel
      (by exact rd_args_put _ "dst" cd qd offd lend capd 4 4 (4 + 4) "s1" _ (by simp [mkSt, rEnv, List.lookup, hdl]) rfl rfl (by omega) (by omega)) (by exact hc2))).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (call_S "byteorder.BEPutUint32" _ [.hslice cd qd (offd + 8) 4 (capd - 8), .u32 ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0)] none hp3 _ fuel
      (by exact rd_args_put _ "dst" cd qd offd lend capd 8 4 (8 + 4) "s2" _ (by simp [mkSt, rEnv, List.lookup, hdl]) rfl rfl (by omega) (by omega)) (by exact hc3))).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (call_S "byteorder.BEPutUint32" _ [.hslice cd qd (offd + 12) 4 (capd - 12), .u32 ((u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 3) 0)] none hp4 _ fuel
      (by exact rd_args_put _ "dst" cd qd offd lend capd 12 4 (12 + 4) "s3" _ (by simp [mkSt, rEnv, List.lookup, hdl]) rfl rfl (by omega) (by omega)) (by exact hc4))).trans ?_
    simp only [evalStmtList]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The last round of `decryptBlockGeneric` and its stores over a free state: the S-box `S` in cell 2 under the name `sbox1`, the round keys `ws` behind `xk`, the destination a byte array `ds` at heap cell `cd`, path `qd`. The round reads `t0`–`t3`; the sixteen bytes go to `dst` at `offd`. -/
theorem decTail_free (m fuel : Nat) (sto : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (k : Nat) (hk : k + 3 < 60)
    (s0 s1 s2 s3 t0 t1 t2 t3 : UInt32) (w2 w3 w4 : GoValue) (tail : List (String × GoValue))
    (S : List UInt8) (hS : S.length = 256)
    (hgS : g.lookup "sbox1" = some 2) (hcS : nth? hp 2 = some (.arr (S.map .u8)))
    (ws : List UInt32) (hws : ws.length = 60) (cb : Nat) (q : List Step)
    (hxk : tail.lookup "xk" = some (.hslice cb q 0 60 60))
    (hr : ∀ e, readRange (mkSt e sto fs hp g) cb q 0 60 = some (ws.map .u32))
    (cd : Nat) (qd : List Step) (offd lend capd : Nat) (ds : List UInt8)
    (hdl : tail.lookup "dst" = some (.hslice cd qd offd lend capd))
    (hdst : readPath (.arr hp) (.idx cd :: qd) = some (.arr (ds.map .u8)))
    (hld : 16 ≤ lend) (hcd : 16 ≤ capd) (hod : offd + lend ≤ ds.length) :
    ∃ e' hp', modP (.arr hp) (.idx cd :: qd)
        (fun _ => some (.arr ((ds.take offd ++ (beBytes32 ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0) ++ beBytes32 ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0) ++ beBytes32 ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0) ++ beBytes32 ((u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 3) 0)) ++ ds.drop (offd + 16)).map .u8))) = some (.arr hp') ∧
      evalStmtList (mkSt (rEnv (s0) (s1) (s2) (s3) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail) sto fs hp g) (decLast ++ decPost)
        (callWith aesProg (m + 1)) fuel = .ok (mkSt e' sto fs hp' g, .fallthrough) := by
  have hdr : ∀ e, readRange (mkSt e sto fs hp g) cd qd offd lend
      = some (((ds.drop offd).take lend).map .u8) := fun e =>
    rd_range_of_path (mkSt e sto fs hp g) cd qd ds hdst offd lend hod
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
  have hl4 : ∀ v : UInt32, (beBytes32 v).length = 4 := fun _ => rfl
  obtain ⟨hp1, hm1, hd1, hc1⟩ := bePutUint32_call m (mkSt (("%t69", .u8 (((ds.drop offd).take lend).getD 15 0)) :: ("%t68", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t67", .hptr 2 []) :: ("%t66", .u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) :: ("%t65", .hptr 2 []) :: ("%t64", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t63", .hptr 2 []) :: ("%t62", .u8 (S.getD ((t3) >>> 24).toNat 0)) :: ("%t61", .hptr 2 []) :: ("%t60", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t59", .hptr 2 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 2 []) :: ("%t56", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 2 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 2 []) :: ("%t52", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t51", .hptr 2 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 2 []) :: ("%t48", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 2 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 2 []) :: ("%t44", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t43", .hptr 2 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 2 []) :: ("%t40", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 2 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 2 []) :: rEnv ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0) ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0) ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0) ((u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 3) 0) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail) sto fs hp g) cd qd (offd + 0) 4 (capd - 0) ds ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0) hdst (by omega) (by omega)
  obtain ⟨hp2, hm2, hd2, hc2⟩ := bePutUint32_call m (mkSt (("%t69", .u8 (((ds.drop offd).take lend).getD 15 0)) :: ("%t68", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t67", .hptr 2 []) :: ("%t66", .u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) :: ("%t65", .hptr 2 []) :: ("%t64", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t63", .hptr 2 []) :: ("%t62", .u8 (S.getD ((t3) >>> 24).toNat 0)) :: ("%t61", .hptr 2 []) :: ("%t60", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t59", .hptr 2 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 2 []) :: ("%t56", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 2 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 2 []) :: ("%t52", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t51", .hptr 2 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 2 []) :: ("%t48", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 2 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 2 []) :: ("%t44", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t43", .hptr 2 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 2 []) :: ("%t40", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 2 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 2 []) :: rEnv ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0) ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0) ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0) ((u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 3) 0) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail) sto fs hp1 g) cd qd (offd + 4) 4 (capd - 4) _ ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0) hd1 (by omega) (by simp only [List.length_append, List.length_take, List.length_drop, hl4]; omega)
  obtain ⟨hp3, hm3, hd3, hc3⟩ := bePutUint32_call m (mkSt (("%t69", .u8 (((ds.drop offd).take lend).getD 15 0)) :: ("%t68", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t67", .hptr 2 []) :: ("%t66", .u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) :: ("%t65", .hptr 2 []) :: ("%t64", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t63", .hptr 2 []) :: ("%t62", .u8 (S.getD ((t3) >>> 24).toNat 0)) :: ("%t61", .hptr 2 []) :: ("%t60", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t59", .hptr 2 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 2 []) :: ("%t56", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 2 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 2 []) :: ("%t52", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t51", .hptr 2 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 2 []) :: ("%t48", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 2 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 2 []) :: ("%t44", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t43", .hptr 2 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 2 []) :: ("%t40", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 2 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 2 []) :: rEnv ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0) ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0) ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0) ((u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 3) 0) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail) sto fs hp2 g) cd qd (offd + 8) 4 (capd - 8) _ ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0) hd2 (by omega) (by simp only [List.length_append, List.length_take, List.length_drop, hl4]; omega)
  obtain ⟨hp4, hm4, -, hc4⟩ := bePutUint32_call m (mkSt (("%t69", .u8 (((ds.drop offd).take lend).getD 15 0)) :: ("%t68", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t67", .hptr 2 []) :: ("%t66", .u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) :: ("%t65", .hptr 2 []) :: ("%t64", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t63", .hptr 2 []) :: ("%t62", .u8 (S.getD ((t3) >>> 24).toNat 0)) :: ("%t61", .hptr 2 []) :: ("%t60", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t59", .hptr 2 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 2 []) :: ("%t56", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 2 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 2 []) :: ("%t52", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t51", .hptr 2 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 2 []) :: ("%t48", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 2 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 2 []) :: ("%t44", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t43", .hptr 2 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 2 []) :: ("%t40", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 2 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 2 []) :: rEnv ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0) ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0) ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0) ((u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 3) 0) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail) sto fs hp3 g) cd qd (offd + 12) 4 (capd - 12) _ ((u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 3) 0) hd3 (by omega) (by simp only [List.length_append, List.length_take, List.length_drop, hl4]; omega)
  refine ⟨(("%t69", .u8 (((ds.drop offd).take lend).getD 15 0)) :: ("%t68", .u8 (S.getD ((t0) &&& 255).toNat 0)) :: ("%t67", .hptr 2 []) :: ("%t66", .u8 (S.getD (((t1) >>> 8) &&& 255).toNat 0)) :: ("%t65", .hptr 2 []) :: ("%t64", .u8 (S.getD (((t2) >>> 16) &&& 255).toNat 0)) :: ("%t63", .hptr 2 []) :: ("%t62", .u8 (S.getD ((t3) >>> 24).toNat 0)) :: ("%t61", .hptr 2 []) :: ("%t60", .u8 (S.getD ((t3) &&& 255).toNat 0)) :: ("%t59", .hptr 2 []) :: ("%t58", .u8 (S.getD (((t0) >>> 8) &&& 255).toNat 0)) :: ("%t57", .hptr 2 []) :: ("%t56", .u8 (S.getD (((t1) >>> 16) &&& 255).toNat 0)) :: ("%t55", .hptr 2 []) :: ("%t54", .u8 (S.getD ((t2) >>> 24).toNat 0)) :: ("%t53", .hptr 2 []) :: ("%t52", .u8 (S.getD ((t2) &&& 255).toNat 0)) :: ("%t51", .hptr 2 []) :: ("%t50", .u8 (S.getD (((t3) >>> 8) &&& 255).toNat 0)) :: ("%t49", .hptr 2 []) :: ("%t48", .u8 (S.getD (((t0) >>> 16) &&& 255).toNat 0)) :: ("%t47", .hptr 2 []) :: ("%t46", .u8 (S.getD ((t1) >>> 24).toNat 0)) :: ("%t45", .hptr 2 []) :: ("%t44", .u8 (S.getD ((t1) &&& 255).toNat 0)) :: ("%t43", .hptr 2 []) :: ("%t42", .u8 (S.getD (((t2) >>> 8) &&& 255).toNat 0)) :: ("%t41", .hptr 2 []) :: ("%t40", .u8 (S.getD (((t3) >>> 16) &&& 255).toNat 0)) :: ("%t39", .hptr 2 []) :: ("%t38", .u8 (S.getD ((t0) >>> 24).toNat 0)) :: ("%t37", .hptr 2 []) :: rEnv ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0) ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0) ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0) ((u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 3) 0) (t0) (t1) (t2) (t3) (Int64.ofNat k) w2 w3 w4 tail), hp4, ?_, ?_⟩
  · have h := modP_const_trans _ _ _ _ _ _ _ (modP_const_trans _ _ _ _ _ _ _ (modP_const_trans _ _ _ _ _ _ _ hm1 hm2) hm3) hm4
    rw [rd_splice4 ds offd (beBytes32 ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0)) (beBytes32 ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0)) (beBytes32 ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0)) (beBytes32 ((u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 3) 0)) (hl4 _) (hl4 _) (hl4 _) (hl4 _) (by omega) _ _ _ rfl rfl rfl] at h
    exact h
  · refine (evalStmtList_cons _ _ _ _ _ fuel (compound_S .xor "s0" (.index (.var "xk") (.bin .add (.var "k") (.lit 0))) (.u32 ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0))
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
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t69" _ (.u8 (((ds.drop offd).take lend).getD 15 0)) _ fuel
      (by exact rd_index_u8 _ "dst" cd qd offd lend capd _ (by simp [mkSt, rEnv, List.lookup, hdl]) (hdr _) 15 (by omega) (by omega)) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (call_S "byteorder.BEPutUint32" _ [.hslice cd qd (offd + 0) 4 (capd - 0), .u32 ((u8_to_u32 (S.getD ((t0) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t3) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t2) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t1) &&& 255).toNat 0)) ^^^ ws.getD (k + 0) 0)] none hp1 _ fuel
      (by exact rd_args_put _ "dst" cd qd offd lend capd 0 4 (0 + 4) "s0" _ (by simp [mkSt, rEnv, List.lookup, hdl]) rfl rfl (by omega) (by omega)) (by exact hc1))).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (call_S "byteorder.BEPutUint32" _ [.hslice cd qd (offd + 4) 4 (capd - 4), .u32 ((u8_to_u32 (S.getD ((t1) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t0) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t3) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t2) &&& 255).toNat 0)) ^^^ ws.getD (k + 1) 0)] none hp2 _ fuel
      (by exact rd_args_put _ "dst" cd qd offd lend capd 4 4 (4 + 4) "s1" _ (by simp [mkSt, rEnv, List.lookup, hdl]) rfl rfl (by omega) (by omega)) (by exact hc2))).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (call_S "byteorder.BEPutUint32" _ [.hslice cd qd (offd + 8) 4 (capd - 8), .u32 ((u8_to_u32 (S.getD ((t2) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t1) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t0) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t3) &&& 255).toNat 0)) ^^^ ws.getD (k + 2) 0)] none hp3 _ fuel
      (by exact rd_args_put _ "dst" cd qd offd lend capd 8 4 (8 + 4) "s2" _ (by simp [mkSt, rEnv, List.lookup, hdl]) rfl rfl (by omega) (by omega)) (by exact hc3))).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (call_S "byteorder.BEPutUint32" _ [.hslice cd qd (offd + 12) 4 (capd - 12), .u32 ((u8_to_u32 (S.getD ((t3) >>> 24).toNat 0) <<< 24 ||| u8_to_u32 (S.getD (((t2) >>> 16) &&& 255).toNat 0) <<< 16 ||| u8_to_u32 (S.getD (((t1) >>> 8) &&& 255).toNat 0) <<< 8 ||| u8_to_u32 (S.getD ((t0) &&& 255).toNat 0)) ^^^ ws.getD (k + 3) 0)] none hp4 _ fuel
      (by exact rd_args_put _ "dst" cd qd offd lend capd 12 4 (12 + 4) "s3" _ (by simp [mkSt, rEnv, List.lookup, hdl]) rfl rfl (by omega) (by omega)) (by exact hc4))).trans ?_
    simp only [evalStmtList]

/-! ## The first part -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The statements of `encryptBlockGeneric` before the round loop, from the three parameters: `xk` is `c.enc[0:60]`, `s0`–`s3` the source's words XORed with the first round key, `k` is 4, and the frame is `cipherEnv`. -/
theorem encPre_eq (m fuel : Nat) (sto : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (cb : Nat) (q : List Step) (Nr : Nat)
    (ks dec : List UInt32) (cs : Nat) (qs : List Step) (offs lens caps : Nat)
    (bs : List UInt8) (vd : GoValue) (hks : ks.length = 60)
    (hb : readPath (.arr hp) (.idx cb :: q) = some (bxValue Nr ks dec))
    (hsrc : readRange (mkSt [] sto fs hp g) cs qs offs lens = some (bs.map .u8))
    (hls : 16 ≤ lens) (hcs : 16 ≤ caps) :
    evalStmtList (mkSt [("c", .hptr cb q), ("dst", vd), ("src", (.hslice cs qs offs lens caps))] sto fs hp g)
        encPre (callWith aesProg (m + 1)) fuel
      = .ok (mkSt (cipherEnv (xor4 (loadSt bs) (keyAt ks 0)) ⟨0, 0, 0, 0⟩ 4 (loadSt bs) (bs.getD 15 0)
          (.hslice cb (q ++ [.fld "enc"]) 0 60 60) (.hptr cb q) vd (.hslice cs qs offs lens caps)) sto fs hp g, .fallthrough) := by
  have hrs : ∀ e, readRange (mkSt e sto fs hp g) cs qs offs lens = some (bs.map .u8) :=
    fun e => (readRange_of_heap_eq _ _ rfl cs qs offs lens).trans hsrc
  have hxr := bx_enc_range sto fs hp g cb q Nr ks dec hks hb
  unfold encPre
  refine (evalStmtList_cons _ _ _ _ _ fuel (call_S "checkGenericIsExpected" [] [] none hp _ fuel rfl (by exact checkGeneric_call m _))).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "xk" _ (.hslice cb (q ++ [.fld "enc"]) 0 60 60) _ fuel (by exact rd_bx_slice_enc _ cb q Nr ks dec hks rfl hb) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t0" _ (.u8 (bs.getD 15 0)) _ fuel (by exact rd_index_u8 _ "src" cs qs offs lens caps bs rfl (hrs _) 15 (by omega) (by omega)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (callTo_fresh_S "%t1" "byteorder.BEUint32" _ [.hslice cs qs (offs + 0) 4 (caps - 0)] (.u32 (be32 (bs.getD 0 0) (bs.getD (0 + 1) 0) (bs.getD (0 + 2) 0) (bs.getD (0 + 3) 0))) hp _ fuel
    (by exact rd_args_slice _ "src" cs qs offs lens caps 0 4 (0 + 4) rfl rfl (by omega) (by omega))
    (by exact rd_be32_at m _ cs qs offs lens caps bs (hrs _) 0 (by omega)) rfl rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "s0" _ (.u32 (be32 (bs.getD 0 0) (bs.getD (0 + 1) 0) (bs.getD (0 + 2) 0) (bs.getD (0 + 3) 0))) _ fuel rfl rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (callTo_fresh_S "%t2" "byteorder.BEUint32" _ [.hslice cs qs (offs + 4) 4 (caps - 4)] (.u32 (be32 (bs.getD 4 0) (bs.getD (4 + 1) 0) (bs.getD (4 + 2) 0) (bs.getD (4 + 3) 0))) hp _ fuel
    (by exact rd_args_slice _ "src" cs qs offs lens caps 4 4 (4 + 4) rfl rfl (by omega) (by omega))
    (by exact rd_be32_at m _ cs qs offs lens caps bs (hrs _) 4 (by omega)) rfl rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "s1" _ (.u32 (be32 (bs.getD 4 0) (bs.getD (4 + 1) 0) (bs.getD (4 + 2) 0) (bs.getD (4 + 3) 0))) _ fuel rfl rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (callTo_fresh_S "%t3" "byteorder.BEUint32" _ [.hslice cs qs (offs + 8) 4 (caps - 8)] (.u32 (be32 (bs.getD 8 0) (bs.getD (8 + 1) 0) (bs.getD (8 + 2) 0) (bs.getD (8 + 3) 0))) hp _ fuel
    (by exact rd_args_slice _ "src" cs qs offs lens caps 8 4 (8 + 4) rfl rfl (by omega) (by omega))
    (by exact rd_be32_at m _ cs qs offs lens caps bs (hrs _) 8 (by omega)) rfl rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "s2" _ (.u32 (be32 (bs.getD 8 0) (bs.getD (8 + 1) 0) (bs.getD (8 + 2) 0) (bs.getD (8 + 3) 0))) _ fuel rfl rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (callTo_fresh_S "%t4" "byteorder.BEUint32" _ [.hslice cs qs (offs + 12) 4 (caps - 12)] (.u32 (be32 (bs.getD 12 0) (bs.getD (12 + 1) 0) (bs.getD (12 + 2) 0) (bs.getD (12 + 3) 0))) hp _ fuel
    (by exact rd_args_slice _ "src" cs qs offs lens caps 12 4 (12 + 4) rfl rfl (by omega) (by omega))
    (by exact rd_be32_at m _ cs qs offs lens caps bs (hrs _) 12 (by omega)) rfl rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "s3" _ (.u32 (be32 (bs.getD 12 0) (bs.getD (12 + 1) 0) (bs.getD (12 + 2) 0) (bs.getD (12 + 3) 0))) _ fuel rfl rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (compound_S .xor "s0" (.index (.var "xk") (.lit 0)) (.u32 ((be32 (bs.getD 0 0) (bs.getD (0 + 1) 0) (bs.getD (0 + 2) 0) (bs.getD (0 + 3) 0)) ^^^ ks.getD 0 0)) [("s3", .u32 (be32 (bs.getD 12 0) (bs.getD (12 + 1) 0) (bs.getD (12 + 2) 0) (bs.getD (12 + 3) 0))), ("%t4", .u32 (be32 (bs.getD 12 0) (bs.getD (12 + 1) 0) (bs.getD (12 + 2) 0) (bs.getD (12 + 3) 0))), ("s2", .u32 (be32 (bs.getD 8 0) (bs.getD (8 + 1) 0) (bs.getD (8 + 2) 0) (bs.getD (8 + 3) 0))), ("%t3", .u32 (be32 (bs.getD 8 0) (bs.getD (8 + 1) 0) (bs.getD (8 + 2) 0) (bs.getD (8 + 3) 0))), ("s1", .u32 (be32 (bs.getD 4 0) (bs.getD (4 + 1) 0) (bs.getD (4 + 2) 0) (bs.getD (4 + 3) 0))), ("%t2", .u32 (be32 (bs.getD 4 0) (bs.getD (4 + 1) 0) (bs.getD (4 + 2) 0) (bs.getD (4 + 3) 0))), ("s0", .u32 ((be32 (bs.getD 0 0) (bs.getD (0 + 1) 0) (bs.getD (0 + 2) 0) (bs.getD (0 + 3) 0)) ^^^ ks.getD 0 0)), ("%t1", .u32 (be32 (bs.getD 0 0) (bs.getD (0 + 1) 0) (bs.getD (0 + 2) 0) (bs.getD (0 + 3) 0))), ("%t0", .u8 (bs.getD 15 0)), ("xk", (.hslice cb (q ++ [.fld "enc"]) 0 60 60)), ("c", (.hptr cb q)), ("dst", vd), ("src", (.hslice cs qs offs lens caps))] _ fuel
    (by exact rd_xor _ _ _ _ _ rfl rfl rfl (rd_xk_lit _ cb (q ++ [.fld "enc"]) ks hks 0 (by omega) rfl (hxr _)))
    (by simp [envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (compound_S .xor "s1" (.index (.var "xk") (.lit 1)) (.u32 ((be32 (bs.getD 4 0) (bs.getD (4 + 1) 0) (bs.getD (4 + 2) 0) (bs.getD (4 + 3) 0)) ^^^ ks.getD 1 0)) [("s3", .u32 (be32 (bs.getD 12 0) (bs.getD (12 + 1) 0) (bs.getD (12 + 2) 0) (bs.getD (12 + 3) 0))), ("%t4", .u32 (be32 (bs.getD 12 0) (bs.getD (12 + 1) 0) (bs.getD (12 + 2) 0) (bs.getD (12 + 3) 0))), ("s2", .u32 (be32 (bs.getD 8 0) (bs.getD (8 + 1) 0) (bs.getD (8 + 2) 0) (bs.getD (8 + 3) 0))), ("%t3", .u32 (be32 (bs.getD 8 0) (bs.getD (8 + 1) 0) (bs.getD (8 + 2) 0) (bs.getD (8 + 3) 0))), ("s1", .u32 ((be32 (bs.getD 4 0) (bs.getD (4 + 1) 0) (bs.getD (4 + 2) 0) (bs.getD (4 + 3) 0)) ^^^ ks.getD 1 0)), ("%t2", .u32 (be32 (bs.getD 4 0) (bs.getD (4 + 1) 0) (bs.getD (4 + 2) 0) (bs.getD (4 + 3) 0))), ("s0", .u32 ((be32 (bs.getD 0 0) (bs.getD (0 + 1) 0) (bs.getD (0 + 2) 0) (bs.getD (0 + 3) 0)) ^^^ ks.getD 0 0)), ("%t1", .u32 (be32 (bs.getD 0 0) (bs.getD (0 + 1) 0) (bs.getD (0 + 2) 0) (bs.getD (0 + 3) 0))), ("%t0", .u8 (bs.getD 15 0)), ("xk", (.hslice cb (q ++ [.fld "enc"]) 0 60 60)), ("c", (.hptr cb q)), ("dst", vd), ("src", (.hslice cs qs offs lens caps))] _ fuel
    (by exact rd_xor _ _ _ _ _ rfl rfl rfl (rd_xk_lit _ cb (q ++ [.fld "enc"]) ks hks 1 (by omega) rfl (hxr _)))
    (by simp [envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (compound_S .xor "s2" (.index (.var "xk") (.lit 2)) (.u32 ((be32 (bs.getD 8 0) (bs.getD (8 + 1) 0) (bs.getD (8 + 2) 0) (bs.getD (8 + 3) 0)) ^^^ ks.getD 2 0)) [("s3", .u32 (be32 (bs.getD 12 0) (bs.getD (12 + 1) 0) (bs.getD (12 + 2) 0) (bs.getD (12 + 3) 0))), ("%t4", .u32 (be32 (bs.getD 12 0) (bs.getD (12 + 1) 0) (bs.getD (12 + 2) 0) (bs.getD (12 + 3) 0))), ("s2", .u32 ((be32 (bs.getD 8 0) (bs.getD (8 + 1) 0) (bs.getD (8 + 2) 0) (bs.getD (8 + 3) 0)) ^^^ ks.getD 2 0)), ("%t3", .u32 (be32 (bs.getD 8 0) (bs.getD (8 + 1) 0) (bs.getD (8 + 2) 0) (bs.getD (8 + 3) 0))), ("s1", .u32 ((be32 (bs.getD 4 0) (bs.getD (4 + 1) 0) (bs.getD (4 + 2) 0) (bs.getD (4 + 3) 0)) ^^^ ks.getD 1 0)), ("%t2", .u32 (be32 (bs.getD 4 0) (bs.getD (4 + 1) 0) (bs.getD (4 + 2) 0) (bs.getD (4 + 3) 0))), ("s0", .u32 ((be32 (bs.getD 0 0) (bs.getD (0 + 1) 0) (bs.getD (0 + 2) 0) (bs.getD (0 + 3) 0)) ^^^ ks.getD 0 0)), ("%t1", .u32 (be32 (bs.getD 0 0) (bs.getD (0 + 1) 0) (bs.getD (0 + 2) 0) (bs.getD (0 + 3) 0))), ("%t0", .u8 (bs.getD 15 0)), ("xk", (.hslice cb (q ++ [.fld "enc"]) 0 60 60)), ("c", (.hptr cb q)), ("dst", vd), ("src", (.hslice cs qs offs lens caps))] _ fuel
    (by exact rd_xor _ _ _ _ _ rfl rfl rfl (rd_xk_lit _ cb (q ++ [.fld "enc"]) ks hks 2 (by omega) rfl (hxr _)))
    (by simp [envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (compound_S .xor "s3" (.index (.var "xk") (.lit 3)) (.u32 ((be32 (bs.getD 12 0) (bs.getD (12 + 1) 0) (bs.getD (12 + 2) 0) (bs.getD (12 + 3) 0)) ^^^ ks.getD 3 0)) [("s3", .u32 ((be32 (bs.getD 12 0) (bs.getD (12 + 1) 0) (bs.getD (12 + 2) 0) (bs.getD (12 + 3) 0)) ^^^ ks.getD 3 0)), ("%t4", .u32 (be32 (bs.getD 12 0) (bs.getD (12 + 1) 0) (bs.getD (12 + 2) 0) (bs.getD (12 + 3) 0))), ("s2", .u32 ((be32 (bs.getD 8 0) (bs.getD (8 + 1) 0) (bs.getD (8 + 2) 0) (bs.getD (8 + 3) 0)) ^^^ ks.getD 2 0)), ("%t3", .u32 (be32 (bs.getD 8 0) (bs.getD (8 + 1) 0) (bs.getD (8 + 2) 0) (bs.getD (8 + 3) 0))), ("s1", .u32 ((be32 (bs.getD 4 0) (bs.getD (4 + 1) 0) (bs.getD (4 + 2) 0) (bs.getD (4 + 3) 0)) ^^^ ks.getD 1 0)), ("%t2", .u32 (be32 (bs.getD 4 0) (bs.getD (4 + 1) 0) (bs.getD (4 + 2) 0) (bs.getD (4 + 3) 0))), ("s0", .u32 ((be32 (bs.getD 0 0) (bs.getD (0 + 1) 0) (bs.getD (0 + 2) 0) (bs.getD (0 + 3) 0)) ^^^ ks.getD 0 0)), ("%t1", .u32 (be32 (bs.getD 0 0) (bs.getD (0 + 1) 0) (bs.getD (0 + 2) 0) (bs.getD (0 + 3) 0))), ("%t0", .u8 (bs.getD 15 0)), ("xk", (.hslice cb (q ++ [.fld "enc"]) 0 60 60)), ("c", (.hptr cb q)), ("dst", vd), ("src", (.hslice cs qs offs lens caps))] _ fuel
    (by exact rd_xor _ _ _ _ _ rfl rfl rfl (rd_xk_lit _ cb (q ++ [.fld "enc"]) ks hks 3 (by omega) rfl (hxr _)))
    (by simp [envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "k" _ (.i64 (Int64.ofNat 4)) _ fuel (by exact rd_conv_int_lit _ 4 (by omega)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (varDecl_S "t0" .uint32 (.u32 0) _ fuel rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (varDecl_S "t1" .uint32 (.u32 0) _ fuel rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (varDecl_S "t2" .uint32 (.u32 0) _ fuel rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (varDecl_S "t3" .uint32 (.u32 0) _ fuel rfl)).trans ?_
  simp only [evalStmtList]
  all_goals rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The statements of `decryptBlockGeneric` before the round loop, from the three parameters: `xk` is `c.dec[0:60]`, `s0`–`s3` the source's words XORed with the first round key, `k` is 4, and the frame is `cipherEnv`. -/
theorem decPre_eq (m fuel : Nat) (sto : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (cb : Nat) (q : List Step) (Nr : Nat)
    (enc ks : List UInt32) (cs : Nat) (qs : List Step) (offs lens caps : Nat)
    (bs : List UInt8) (vd : GoValue) (hks : ks.length = 60)
    (hb : readPath (.arr hp) (.idx cb :: q) = some (bxValue Nr enc ks))
    (hsrc : readRange (mkSt [] sto fs hp g) cs qs offs lens = some (bs.map .u8))
    (hls : 16 ≤ lens) (hcs : 16 ≤ caps) :
    evalStmtList (mkSt [("c", .hptr cb q), ("dst", vd), ("src", (.hslice cs qs offs lens caps))] sto fs hp g)
        decPre (callWith aesProg (m + 1)) fuel
      = .ok (mkSt (cipherEnv (xor4 (loadSt bs) (keyAt ks 0)) ⟨0, 0, 0, 0⟩ 4 (loadSt bs) (bs.getD 15 0)
          (.hslice cb (q ++ [.fld "dec"]) 0 60 60) (.hptr cb q) vd (.hslice cs qs offs lens caps)) sto fs hp g, .fallthrough) := by
  have hrs : ∀ e, readRange (mkSt e sto fs hp g) cs qs offs lens = some (bs.map .u8) :=
    fun e => (readRange_of_heap_eq _ _ rfl cs qs offs lens).trans hsrc
  have hxr := bx_dec_range sto fs hp g cb q Nr enc ks hks hb
  unfold decPre
  refine (evalStmtList_cons _ _ _ _ _ fuel (call_S "checkGenericIsExpected" [] [] none hp _ fuel rfl (by exact checkGeneric_call m _))).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "xk" _ (.hslice cb (q ++ [.fld "dec"]) 0 60 60) _ fuel (by exact rd_bx_slice_dec _ cb q Nr enc ks hks rfl hb) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t0" _ (.u8 (bs.getD 15 0)) _ fuel (by exact rd_index_u8 _ "src" cs qs offs lens caps bs rfl (hrs _) 15 (by omega) (by omega)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (callTo_fresh_S "%t1" "byteorder.BEUint32" _ [.hslice cs qs (offs + 0) 4 (caps - 0)] (.u32 (be32 (bs.getD 0 0) (bs.getD (0 + 1) 0) (bs.getD (0 + 2) 0) (bs.getD (0 + 3) 0))) hp _ fuel
    (by exact rd_args_slice _ "src" cs qs offs lens caps 0 4 (0 + 4) rfl rfl (by omega) (by omega))
    (by exact rd_be32_at m _ cs qs offs lens caps bs (hrs _) 0 (by omega)) rfl rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "s0" _ (.u32 (be32 (bs.getD 0 0) (bs.getD (0 + 1) 0) (bs.getD (0 + 2) 0) (bs.getD (0 + 3) 0))) _ fuel rfl rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (callTo_fresh_S "%t2" "byteorder.BEUint32" _ [.hslice cs qs (offs + 4) 4 (caps - 4)] (.u32 (be32 (bs.getD 4 0) (bs.getD (4 + 1) 0) (bs.getD (4 + 2) 0) (bs.getD (4 + 3) 0))) hp _ fuel
    (by exact rd_args_slice _ "src" cs qs offs lens caps 4 4 (4 + 4) rfl rfl (by omega) (by omega))
    (by exact rd_be32_at m _ cs qs offs lens caps bs (hrs _) 4 (by omega)) rfl rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "s1" _ (.u32 (be32 (bs.getD 4 0) (bs.getD (4 + 1) 0) (bs.getD (4 + 2) 0) (bs.getD (4 + 3) 0))) _ fuel rfl rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (callTo_fresh_S "%t3" "byteorder.BEUint32" _ [.hslice cs qs (offs + 8) 4 (caps - 8)] (.u32 (be32 (bs.getD 8 0) (bs.getD (8 + 1) 0) (bs.getD (8 + 2) 0) (bs.getD (8 + 3) 0))) hp _ fuel
    (by exact rd_args_slice _ "src" cs qs offs lens caps 8 4 (8 + 4) rfl rfl (by omega) (by omega))
    (by exact rd_be32_at m _ cs qs offs lens caps bs (hrs _) 8 (by omega)) rfl rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "s2" _ (.u32 (be32 (bs.getD 8 0) (bs.getD (8 + 1) 0) (bs.getD (8 + 2) 0) (bs.getD (8 + 3) 0))) _ fuel rfl rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (callTo_fresh_S "%t4" "byteorder.BEUint32" _ [.hslice cs qs (offs + 12) 4 (caps - 12)] (.u32 (be32 (bs.getD 12 0) (bs.getD (12 + 1) 0) (bs.getD (12 + 2) 0) (bs.getD (12 + 3) 0))) hp _ fuel
    (by exact rd_args_slice _ "src" cs qs offs lens caps 12 4 (12 + 4) rfl rfl (by omega) (by omega))
    (by exact rd_be32_at m _ cs qs offs lens caps bs (hrs _) 12 (by omega)) rfl rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "s3" _ (.u32 (be32 (bs.getD 12 0) (bs.getD (12 + 1) 0) (bs.getD (12 + 2) 0) (bs.getD (12 + 3) 0))) _ fuel rfl rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (compound_S .xor "s0" (.index (.var "xk") (.lit 0)) (.u32 ((be32 (bs.getD 0 0) (bs.getD (0 + 1) 0) (bs.getD (0 + 2) 0) (bs.getD (0 + 3) 0)) ^^^ ks.getD 0 0)) [("s3", .u32 (be32 (bs.getD 12 0) (bs.getD (12 + 1) 0) (bs.getD (12 + 2) 0) (bs.getD (12 + 3) 0))), ("%t4", .u32 (be32 (bs.getD 12 0) (bs.getD (12 + 1) 0) (bs.getD (12 + 2) 0) (bs.getD (12 + 3) 0))), ("s2", .u32 (be32 (bs.getD 8 0) (bs.getD (8 + 1) 0) (bs.getD (8 + 2) 0) (bs.getD (8 + 3) 0))), ("%t3", .u32 (be32 (bs.getD 8 0) (bs.getD (8 + 1) 0) (bs.getD (8 + 2) 0) (bs.getD (8 + 3) 0))), ("s1", .u32 (be32 (bs.getD 4 0) (bs.getD (4 + 1) 0) (bs.getD (4 + 2) 0) (bs.getD (4 + 3) 0))), ("%t2", .u32 (be32 (bs.getD 4 0) (bs.getD (4 + 1) 0) (bs.getD (4 + 2) 0) (bs.getD (4 + 3) 0))), ("s0", .u32 ((be32 (bs.getD 0 0) (bs.getD (0 + 1) 0) (bs.getD (0 + 2) 0) (bs.getD (0 + 3) 0)) ^^^ ks.getD 0 0)), ("%t1", .u32 (be32 (bs.getD 0 0) (bs.getD (0 + 1) 0) (bs.getD (0 + 2) 0) (bs.getD (0 + 3) 0))), ("%t0", .u8 (bs.getD 15 0)), ("xk", (.hslice cb (q ++ [.fld "dec"]) 0 60 60)), ("c", (.hptr cb q)), ("dst", vd), ("src", (.hslice cs qs offs lens caps))] _ fuel
    (by exact rd_xor _ _ _ _ _ rfl rfl rfl (rd_xk_lit _ cb (q ++ [.fld "dec"]) ks hks 0 (by omega) rfl (hxr _)))
    (by simp [envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (compound_S .xor "s1" (.index (.var "xk") (.lit 1)) (.u32 ((be32 (bs.getD 4 0) (bs.getD (4 + 1) 0) (bs.getD (4 + 2) 0) (bs.getD (4 + 3) 0)) ^^^ ks.getD 1 0)) [("s3", .u32 (be32 (bs.getD 12 0) (bs.getD (12 + 1) 0) (bs.getD (12 + 2) 0) (bs.getD (12 + 3) 0))), ("%t4", .u32 (be32 (bs.getD 12 0) (bs.getD (12 + 1) 0) (bs.getD (12 + 2) 0) (bs.getD (12 + 3) 0))), ("s2", .u32 (be32 (bs.getD 8 0) (bs.getD (8 + 1) 0) (bs.getD (8 + 2) 0) (bs.getD (8 + 3) 0))), ("%t3", .u32 (be32 (bs.getD 8 0) (bs.getD (8 + 1) 0) (bs.getD (8 + 2) 0) (bs.getD (8 + 3) 0))), ("s1", .u32 ((be32 (bs.getD 4 0) (bs.getD (4 + 1) 0) (bs.getD (4 + 2) 0) (bs.getD (4 + 3) 0)) ^^^ ks.getD 1 0)), ("%t2", .u32 (be32 (bs.getD 4 0) (bs.getD (4 + 1) 0) (bs.getD (4 + 2) 0) (bs.getD (4 + 3) 0))), ("s0", .u32 ((be32 (bs.getD 0 0) (bs.getD (0 + 1) 0) (bs.getD (0 + 2) 0) (bs.getD (0 + 3) 0)) ^^^ ks.getD 0 0)), ("%t1", .u32 (be32 (bs.getD 0 0) (bs.getD (0 + 1) 0) (bs.getD (0 + 2) 0) (bs.getD (0 + 3) 0))), ("%t0", .u8 (bs.getD 15 0)), ("xk", (.hslice cb (q ++ [.fld "dec"]) 0 60 60)), ("c", (.hptr cb q)), ("dst", vd), ("src", (.hslice cs qs offs lens caps))] _ fuel
    (by exact rd_xor _ _ _ _ _ rfl rfl rfl (rd_xk_lit _ cb (q ++ [.fld "dec"]) ks hks 1 (by omega) rfl (hxr _)))
    (by simp [envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (compound_S .xor "s2" (.index (.var "xk") (.lit 2)) (.u32 ((be32 (bs.getD 8 0) (bs.getD (8 + 1) 0) (bs.getD (8 + 2) 0) (bs.getD (8 + 3) 0)) ^^^ ks.getD 2 0)) [("s3", .u32 (be32 (bs.getD 12 0) (bs.getD (12 + 1) 0) (bs.getD (12 + 2) 0) (bs.getD (12 + 3) 0))), ("%t4", .u32 (be32 (bs.getD 12 0) (bs.getD (12 + 1) 0) (bs.getD (12 + 2) 0) (bs.getD (12 + 3) 0))), ("s2", .u32 ((be32 (bs.getD 8 0) (bs.getD (8 + 1) 0) (bs.getD (8 + 2) 0) (bs.getD (8 + 3) 0)) ^^^ ks.getD 2 0)), ("%t3", .u32 (be32 (bs.getD 8 0) (bs.getD (8 + 1) 0) (bs.getD (8 + 2) 0) (bs.getD (8 + 3) 0))), ("s1", .u32 ((be32 (bs.getD 4 0) (bs.getD (4 + 1) 0) (bs.getD (4 + 2) 0) (bs.getD (4 + 3) 0)) ^^^ ks.getD 1 0)), ("%t2", .u32 (be32 (bs.getD 4 0) (bs.getD (4 + 1) 0) (bs.getD (4 + 2) 0) (bs.getD (4 + 3) 0))), ("s0", .u32 ((be32 (bs.getD 0 0) (bs.getD (0 + 1) 0) (bs.getD (0 + 2) 0) (bs.getD (0 + 3) 0)) ^^^ ks.getD 0 0)), ("%t1", .u32 (be32 (bs.getD 0 0) (bs.getD (0 + 1) 0) (bs.getD (0 + 2) 0) (bs.getD (0 + 3) 0))), ("%t0", .u8 (bs.getD 15 0)), ("xk", (.hslice cb (q ++ [.fld "dec"]) 0 60 60)), ("c", (.hptr cb q)), ("dst", vd), ("src", (.hslice cs qs offs lens caps))] _ fuel
    (by exact rd_xor _ _ _ _ _ rfl rfl rfl (rd_xk_lit _ cb (q ++ [.fld "dec"]) ks hks 2 (by omega) rfl (hxr _)))
    (by simp [envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (compound_S .xor "s3" (.index (.var "xk") (.lit 3)) (.u32 ((be32 (bs.getD 12 0) (bs.getD (12 + 1) 0) (bs.getD (12 + 2) 0) (bs.getD (12 + 3) 0)) ^^^ ks.getD 3 0)) [("s3", .u32 ((be32 (bs.getD 12 0) (bs.getD (12 + 1) 0) (bs.getD (12 + 2) 0) (bs.getD (12 + 3) 0)) ^^^ ks.getD 3 0)), ("%t4", .u32 (be32 (bs.getD 12 0) (bs.getD (12 + 1) 0) (bs.getD (12 + 2) 0) (bs.getD (12 + 3) 0))), ("s2", .u32 ((be32 (bs.getD 8 0) (bs.getD (8 + 1) 0) (bs.getD (8 + 2) 0) (bs.getD (8 + 3) 0)) ^^^ ks.getD 2 0)), ("%t3", .u32 (be32 (bs.getD 8 0) (bs.getD (8 + 1) 0) (bs.getD (8 + 2) 0) (bs.getD (8 + 3) 0))), ("s1", .u32 ((be32 (bs.getD 4 0) (bs.getD (4 + 1) 0) (bs.getD (4 + 2) 0) (bs.getD (4 + 3) 0)) ^^^ ks.getD 1 0)), ("%t2", .u32 (be32 (bs.getD 4 0) (bs.getD (4 + 1) 0) (bs.getD (4 + 2) 0) (bs.getD (4 + 3) 0))), ("s0", .u32 ((be32 (bs.getD 0 0) (bs.getD (0 + 1) 0) (bs.getD (0 + 2) 0) (bs.getD (0 + 3) 0)) ^^^ ks.getD 0 0)), ("%t1", .u32 (be32 (bs.getD 0 0) (bs.getD (0 + 1) 0) (bs.getD (0 + 2) 0) (bs.getD (0 + 3) 0))), ("%t0", .u8 (bs.getD 15 0)), ("xk", (.hslice cb (q ++ [.fld "dec"]) 0 60 60)), ("c", (.hptr cb q)), ("dst", vd), ("src", (.hslice cs qs offs lens caps))] _ fuel
    (by exact rd_xor _ _ _ _ _ rfl rfl rfl (rd_xk_lit _ cb (q ++ [.fld "dec"]) ks hks 3 (by omega) rfl (hxr _)))
    (by simp [envSet, sameKind]))).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "k" _ (.i64 (Int64.ofNat 4)) _ fuel (by exact rd_conv_int_lit _ 4 (by omega)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (varDecl_S "t0" .uint32 (.u32 0) _ fuel rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (varDecl_S "t1" .uint32 (.u32 0) _ fuel rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (varDecl_S "t2" .uint32 (.u32 0) _ fuel rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (varDecl_S "t3" .uint32 (.u32 0) _ fuel rfl)).trans ?_
  simp only [evalStmtList]
  all_goals rfl

/-! ## With the tables and the block in place -/

/-- One iteration of `encryptBlockGeneric`'s round loop: the state becomes
    `encRoundRef` of the round key at `k`, in `s0`–`s3` and `t0`–`t3`, and
    `k` advances by 4. -/
theorem encRound_step (calls : Calls) (fuel r : Nat) (sto : Store)
    (fs : List (List (String × GoValue))) (hp : List GoValue) (g : List (String × Nat))
    (s t w : W4) (k : Nat) (b15 : UInt8) (cb : Nat) (q : List Step) (Nr : Nat)
    (ks dec : List UInt32) (vd vs : GoValue) (hT : TablesOK hp g) (hks : ks.length = 60)
    (hk : k + 3 < 60) (hb : readPath (.arr hp) (.idx cb :: q) = some (bxValue Nr ks dec)) :
    loopStepC "r" encRoundBody calls fuel r
        (mkSt (cipherEnv s t k w b15 (.hslice cb (q ++ [.fld "enc"]) 0 60 60) (.hptr cb q) vd vs)
          sto fs hp g)
      = .ok (mkSt (cipherEnv (encRoundRef (keyAt ks k) s) (encRoundRef (keyAt ks k) s) (k + 4) w
          b15 (.hslice cb (q ++ [.fld "enc"]) 0 60 60) (.hptr cb q) vd vs) sto fs hp g,
          .fallthrough) := by
  obtain ⟨hg0, hg1, hg2, hg3, hc0, hc1, hc2, hc3⟩ := tablesOK_te hT
  exact loopStepC_mkSt "r" encRoundBody calls fuel r _ _ _ sto fs hp g
    (encRound_free sto fs hp g r k hk s.s0 s.s1 s.s2 s.s3 t.s0 t.s1 t.s2 t.s3 (.u32 w.s1)
      (.u32 w.s2) (.u32 w.s3) [("%t1", .u32 w.s0), ("%t0", .u8 b15),
        ("xk", .hslice cb (q ++ [Step.fld "enc"]) 0 60 60), ("c", .hptr cb q), ("dst", vd), ("src", vs)]
      calls fuel te0L te1L te2L te3L te0L_length te1L_length te2L_length te3L_length ks hks cb
      (q ++ [Step.fld "enc"]) hg0 hg1 hg2 hg3 hc0 hc1 hc2 hc3 rfl
      (bx_enc_range sto fs hp g cb q Nr ks dec hks hb))
    rfl

/-- One iteration of `decryptBlockGeneric`'s round loop: the state becomes
    `decRoundRef` of the round key at `k`. -/
theorem decRound_step (calls : Calls) (fuel r : Nat) (sto : Store)
    (fs : List (List (String × GoValue))) (hp : List GoValue) (g : List (String × Nat))
    (s t w : W4) (k : Nat) (b15 : UInt8) (cb : Nat) (q : List Step) (Nr : Nat)
    (enc ks : List UInt32) (vd vs : GoValue) (hT : TablesOK hp g) (hks : ks.length = 60)
    (hk : k + 3 < 60) (hb : readPath (.arr hp) (.idx cb :: q) = some (bxValue Nr enc ks)) :
    loopStepC "r" decRoundBody calls fuel r
        (mkSt (cipherEnv s t k w b15 (.hslice cb (q ++ [.fld "dec"]) 0 60 60) (.hptr cb q) vd vs)
          sto fs hp g)
      = .ok (mkSt (cipherEnv (decRoundRef (keyAt ks k) s) (decRoundRef (keyAt ks k) s) (k + 4) w
          b15 (.hslice cb (q ++ [.fld "dec"]) 0 60 60) (.hptr cb q) vd vs) sto fs hp g,
          .fallthrough) := by
  obtain ⟨hg0, hg1, hg2, hg3, hc0, hc1, hc2, hc3⟩ := tablesOK_td hT
  exact loopStepC_mkSt "r" decRoundBody calls fuel r _ _ _ sto fs hp g
    (decRound_free sto fs hp g r k hk s.s0 s.s1 s.s2 s.s3 t.s0 t.s1 t.s2 t.s3 (.u32 w.s1)
      (.u32 w.s2) (.u32 w.s3) [("%t1", .u32 w.s0), ("%t0", .u8 b15),
        ("xk", .hslice cb (q ++ [Step.fld "dec"]) 0 60 60), ("c", .hptr cb q), ("dst", vd), ("src", vs)]
      calls fuel td0L td1L td2L td3L td0L_length td1L_length td2L_length td3L_length ks hks cb
      (q ++ [Step.fld "dec"]) hg0 hg1 hg2 hg3 hc0 hc1 hc2 hc3 rfl
      (bx_dec_range sto fs hp g cb q Nr enc ks hks hb))
    rfl

/-- The last part of `encryptBlockGeneric` (the last round, the final key and
    the four stores): the destination's sixteen bytes at `offd` become
    `storeSt (encLastRef …)`, and the heap changes nowhere else. -/
theorem encTail_eq (m fuel : Nat) (sto : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (s w : W4) (b15 : UInt8) (cb : Nat)
    (q : List Step) (Nr : Nat) (ks dec : List UInt32) (cd : Nat) (qd : List Step)
    (offd lend capd : Nat) (ds : List UInt8) (vs : GoValue) (hT : TablesOK hp g)
    (hks : ks.length = 60) (hNr : Nr ≤ 14)
    (hb : readPath (.arr hp) (.idx cb :: q) = some (bxValue Nr ks dec))
    (hdst : readPath (.arr hp) (.idx cd :: qd) = some (.arr (ds.map .u8)))
    (hld : 16 ≤ lend) (hcd : 16 ≤ capd) (hod : offd + lend ≤ ds.length) :
    ∃ e' hp', modP (.arr hp) (.idx cd :: qd)
        (fun _ => some (.arr ((ds.take offd ++ storeSt (encLastRef (keyAt ks (4 * Nr)) s)
          ++ ds.drop (offd + 16)).map .u8))) = some (.arr hp') ∧
      evalStmtList (mkSt (cipherEnv s s (4 * Nr) w b15 (.hslice cb (q ++ [.fld "enc"]) 0 60 60)
          (.hptr cb q) (.hslice cd qd offd lend capd) vs) sto fs hp g) (encLast ++ encPost)
          (callWith aesProg (m + 1)) fuel = .ok (mkSt e' sto fs hp' g, .fallthrough) := by
  obtain ⟨hgS, hcS, -, -⟩ := tablesOK_sbox hT
  exact encTail_free m fuel sto fs hp g (4 * Nr) (by omega) s.s0 s.s1 s.s2 s.s3 s.s0 s.s1 s.s2 s.s3
    (.u32 w.s1) (.u32 w.s2) (.u32 w.s3) [("%t1", .u32 w.s0), ("%t0", .u8 b15),
      ("xk", .hslice cb (q ++ [Step.fld "enc"]) 0 60 60), ("c", .hptr cb q),
      ("dst", .hslice cd qd offd lend capd), ("src", vs)]
    sbox0L sbox0L_length hgS hcS ks hks cb (q ++ [Step.fld "enc"]) rfl
    (bx_enc_range sto fs hp g cb q Nr ks dec hks hb) cd qd offd lend capd ds rfl hdst hld hcd hod

/-- The last part of `decryptBlockGeneric`: the destination's sixteen bytes
    become `storeSt (decLastRef …)`. -/
theorem decTail_eq (m fuel : Nat) (sto : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (s w : W4) (b15 : UInt8) (cb : Nat)
    (q : List Step) (Nr : Nat) (enc ks : List UInt32) (cd : Nat) (qd : List Step)
    (offd lend capd : Nat) (ds : List UInt8) (vs : GoValue) (hT : TablesOK hp g)
    (hks : ks.length = 60) (hNr : Nr ≤ 14)
    (hb : readPath (.arr hp) (.idx cb :: q) = some (bxValue Nr enc ks))
    (hdst : readPath (.arr hp) (.idx cd :: qd) = some (.arr (ds.map .u8)))
    (hld : 16 ≤ lend) (hcd : 16 ≤ capd) (hod : offd + lend ≤ ds.length) :
    ∃ e' hp', modP (.arr hp) (.idx cd :: qd)
        (fun _ => some (.arr ((ds.take offd ++ storeSt (decLastRef (keyAt ks (4 * Nr)) s)
          ++ ds.drop (offd + 16)).map .u8))) = some (.arr hp') ∧
      evalStmtList (mkSt (cipherEnv s s (4 * Nr) w b15 (.hslice cb (q ++ [.fld "dec"]) 0 60 60)
          (.hptr cb q) (.hslice cd qd offd lend capd) vs) sto fs hp g) (decLast ++ decPost)
          (callWith aesProg (m + 1)) fuel = .ok (mkSt e' sto fs hp' g, .fallthrough) := by
  obtain ⟨-, -, hgS, hcS⟩ := tablesOK_sbox hT
  exact decTail_free m fuel sto fs hp g (4 * Nr) (by omega) s.s0 s.s1 s.s2 s.s3 s.s0 s.s1 s.s2 s.s3
    (.u32 w.s1) (.u32 w.s2) (.u32 w.s3) [("%t1", .u32 w.s0), ("%t0", .u8 b15),
      ("xk", .hslice cb (q ++ [Step.fld "dec"]) 0 60 60), ("c", .hptr cb q),
      ("dst", .hslice cd qd offd lend capd), ("src", vs)]
    sbox1L sbox1L_length hgS hcS ks hks cb (q ++ [Step.fld "dec"]) rfl
    (bx_dec_range sto fs hp g cb q Nr enc ks hks hb) cd qd offd lend capd ds rfl hdst hld hcd hod

end Go.Gate.AesRound
