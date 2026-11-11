/-
  Gate/AesExpand.lean — the key expansion of crypto/internal/fips140/aes
  (go1.24.7), `expandKeyGeneric`, over a symbolic state.

  The function is `checkGenericIsExpected()`, `var i int`,
  `nk := len(key) / 4`, then three loops (Gate/AesBody.lean's `expLoop1`,
  `expLoop2`, `expLoop3`) with `n := c.roundKeysSize()` between the second
  and the third:

  * the key words: `for i = 0; i < nk; i++ { c.enc[i] = BEUint32(key[4*i:]) }`
    (`loadKeyRef`);
  * the schedule: `for ; i < c.roundKeysSize(); i++ { … }`, lowered to a
    condition loop whose condition is `true` and which is left by `break`
    (`encStep`, folded into `expandEncRef`);
  * the decryption schedule: `for i := 0; i < n; i += 4 { ei := n - i - 4;
    for j := 0; j < 4; j++ { … } }`, the inner loop a counted loop of four
    (`decWord`, folded into `expandDecRef`).

  Each reference is written in Go's shape over the sixty words of `enc` and
  `dec`; the entries the function does not write keep what the array held.
  Each loop is read through an invariant indexed by the iteration number
  (Compose/LoopBreak.lean's `forCond_pure_idx`, `forCond_break_idx`,
  `forCount_exists_idx`): at iteration `j` the block holds the reference
  folded `j` times, written in one `modP` from the heap the loop started
  from. The key is read through a slice of another cell (`ck ≠ cb`), so the
  writes to the block leave it as it was; the block lies past the tables
  (`11 ≤ cb`), so the writes leave them too.
-/
import GoFips140Lean.Gate.AesLoops

namespace Go.Gate.AesExpand

open Go Go.Compose Go.Phase2.AES Go.Gate.AesTables Go.Gate.AesBody Go.Gate.AesWords
  Go.Gate.AesDeps Go.Gate.AesRound

/-! ## The references, in Go's shape -/

/-- The first loop: the key's big-endian words into `enc[0 … nk-1]`. -/
def loadKeyRef (nk : Nat) (key : List UInt8) (enc : List UInt32) : List UInt32 :=
  (List.range nk).foldl (fun e i => e.set i (be32 (key.getD (4 * i) 0) (key.getD (4 * i + 1) 0)
    (key.getD (4 * i + 2) 0) (key.getD (4 * i + 3) 0))) enc

/-- One iteration of the second loop, at word `i`. -/
def encStep (nk : Nat) (enc : List UInt32) (i : Nat) : List UInt32 :=
  let t := enc.getD (i - 1) 0
  let t := if i % nk = 0 then subwRef (rotwRef t) ^^^ ((powxn (i / nk - 1)).toUInt32 <<< 24)
    else if nk > 6 ∧ i % nk = 4 then subwRef t else t
  enc.set i (enc.getD (i - nk) 0 ^^^ t)

/-- The encryption schedule: the key words, then words `nk … 4 (nk + 7) - 1`. -/
def expandEncRef (nk : Nat) (key : List UInt8) (enc0 : List UInt32) : List UInt32 :=
  (List.range (4 * (nk + 7) - nk)).foldl (fun e j => encStep nk e (nk + j)) (loadKeyRef nk key enc0)

/-- `InvMixColumns` of a word, as Go computes it from the tables. -/
def invMixRef (x : UInt32) : UInt32 :=
  td0w (sbox0n (x >>> 24).toNat) ^^^ td1w (sbox0n (x >>> 16 &&& 255).toNat) ^^^
    td2w (sbox0n (x >>> 8 &&& 255).toNat) ^^^ td3w (sbox0n (x &&& 255).toNat)

/-- Word `i + j` of the decryption schedule: word `n - i - 4 + j` of `enc`,
    through `invMixRef` except for the first and the last four. -/
def decWord (n : Nat) (enc : List UInt32) (i j : Nat) : UInt32 :=
  let x := enc.getD (n - i - 4 + j) 0
  if 0 < i ∧ i + 4 < n then invMixRef x else x

/-- The decryption schedule: `nk + 7` groups of four words. -/
def expandDecRef (nk : Nat) (enc dec0 : List UInt32) : List UInt32 :=
  (List.range (nk + 7)).foldl (fun d r => (List.range 4).foldl
    (fun d j => d.set (4 * r + j) (decWord (4 * (nk + 7)) enc (4 * r) j)) d) dec0

/-- The frame after `nk := len(key) / 4`. -/
def expandEnv (i nk : Nat) (vc vk : GoValue) : List (String × GoValue) :=
  [("nk", .i64 (Int64.ofNat nk)), ("i", .i64 (Int64.ofNat i)), ("c", vc), ("key", vk)]

/-! ## Concrete checks

  FIPS 197 Appendix A's three keys. The words the evaluator's `New` leaves in
  `enc` and `dec` (from a block of zeros) are the references; the last word of
  each expanded key is the standard's (A.1 `w43`, A.2 `w51`, A.3 `w59`). Then
  `expandKeyGeneric` alone, on a block whose two arrays hold `0xdeadbeef`:
  the words past `4 (nk + 7)` keep it. Then each loop on its own, for
  `nk = 8`. -/

private def kA1 : List UInt8 :=
  [0x2b, 0x7e, 0x15, 0x16, 0x28, 0xae, 0xd2, 0xa6, 0xab, 0xf7, 0x15, 0x88, 0x09, 0xcf, 0x4f, 0x3c]
private def kA2 : List UInt8 :=
  [0x8e, 0x73, 0xb0, 0xf7, 0xda, 0x0e, 0x64, 0x52, 0xc8, 0x10, 0xf3, 0x2b, 0x80, 0x90, 0x79, 0xe5,
   0x62, 0xf8, 0xea, 0xd2, 0x52, 0x2c, 0x6b, 0x7b]
private def kA3 : List UInt8 :=
  [0x60, 0x3d, 0xeb, 0x10, 0x15, 0xca, 0x71, 0xbe, 0x2b, 0x73, 0xae, 0xf0, 0x85, 0x7d, 0x77, 0x81,
   0x1f, 0x35, 0x2c, 0x07, 0x3b, 0x61, 0x08, 0xd7, 0x2d, 0x98, 0x10, 0xa3, 0x09, 0x14, 0xdf, 0xf4]

/-- `New(key)`, then the block's `enc` and `dec`. -/
private def goKeys (key : List UInt8) : Option (List UInt32 × List UInt32) := do
  let (r, st) ← aesNew key
  match r with
  | .block b => aesRoundKeys b st
  | _ => none

private def refKeys (nk : Nat) (key : List UInt8) (e0 d0 : List UInt32) :
    List UInt32 × List UInt32 :=
  (expandEncRef nk key e0, expandDecRef nk (expandEncRef nk key e0) d0)

#guard goKeys kA1 == some (refKeys 4 kA1 zeros60 zeros60)
#guard goKeys kA2 == some (refKeys 6 kA2 zeros60 zeros60)
#guard goKeys kA3 == some (refKeys 8 kA3 zeros60 zeros60)
#guard (expandEncRef 4 kA1 zeros60).getD 43 0 == 0xb6630ca6
#guard (expandEncRef 6 kA2 zeros60).getD 51 0 == 0x01002202
#guard (expandEncRef 8 kA3 zeros60).getD 59 0 == 0x706c631e
#guard (expandEncRef 4 kA1 zeros60).take 44 == (Spec.AES.keyExpansion 4 10 kA1).map packW
#guard (expandEncRef 6 kA2 zeros60).take 52 == (Spec.AES.keyExpansion 6 12 kA2).map packW
#guard (expandEncRef 8 kA3 zeros60) == (Spec.AES.keyExpansion 8 14 kA3).map packW

private def dead60 : List UInt32 := List.replicate 60 0xdeadbeef
private def xHeap (nk : Nat) (key : List UInt8) (enc dec : List UInt32) : List GoValue :=
  tableCells ++ [blockOf (bxValue (nk + 6) enc dec), byteCell key]
private def xSt (e : List (String × GoValue)) (nk : Nat) (key : List UInt8) (enc dec : List UInt32) :
    State :=
  mkSt e ⟨fun _ => #[]⟩ [] (xHeap nk key enc dec) tableGlobals
private def xC : GoValue := .hptr 11 bxQ
private def xK (key : List UInt8) : GoValue := .hslice 12 [] 0 key.length key.length
/-- A call's result: no value, the caller's frame, the heap. -/
private def xCall : Except GoPanic (Option GoValue × State) →
    Option (List (String × GoValue) × List GoValue)
  | .ok (none, st) => if st.frames.isEmpty then some (st.env, st.heap) else none
  | _ => none

-- The whole function, on a block of `0xdeadbeef`s with `rounds` set.
#guard xCall (invoke aesProg (callWith aesProg 2) "expandKeyGeneric" [xC, xK kA1]
    (xSt [("x", .i64 1)] 4 kA1 dead60 dead60))
  == some ([("x", .i64 1)], xHeap 4 kA1 (refKeys 4 kA1 dead60 dead60).1 (refKeys 4 kA1 dead60 dead60).2)
#guard xCall (invoke aesProg (callWith aesProg 2) "expandKeyGeneric" [xC, xK kA2]
    (xSt [("x", .i64 1)] 6 kA2 dead60 dead60))
  == some ([("x", .i64 1)], xHeap 6 kA2 (refKeys 6 kA2 dead60 dead60).1 (refKeys 6 kA2 dead60 dead60).2)
#guard xCall (invoke aesProg (callWith aesProg 2) "expandKeyGeneric" [xC, xK kA3]
    (xSt [("x", .i64 1)] 8 kA3 dead60 dead60))
  == some ([("x", .i64 1)], xHeap 8 kA3 (refKeys 8 kA3 dead60 dead60).1 (refKeys 8 kA3 dead60 dead60).2)
-- Past `4 (nk + 7)` the arrays keep what they held.
#guard (refKeys 4 kA1 dead60 dead60).1.drop 44 == List.replicate 16 0xdeadbeef
#guard (refKeys 4 kA1 dead60 dead60).2.drop 44 == List.replicate 16 0xdeadbeef
#guard (refKeys 6 kA2 dead60 dead60).1.drop 52 == List.replicate 8 0xdeadbeef
#guard (refKeys 6 kA2 dead60 dead60).2.drop 52 == List.replicate 8 0xdeadbeef
-- Below it, they do not depend on what the arrays held.
#guard (refKeys 4 kA1 dead60 dead60).1.take 44 == (refKeys 4 kA1 zeros60 zeros60).1.take 44
#guard (refKeys 4 kA1 dead60 dead60).2.take 44 == (refKeys 4 kA1 zeros60 zeros60).2.take 44
#guard (refKeys 6 kA2 dead60 dead60).1.take 52 == (refKeys 6 kA2 zeros60 zeros60).1.take 52
#guard (refKeys 6 kA2 dead60 dead60).2.take 52 == (refKeys 6 kA2 zeros60 zeros60).2.take 52
#guard (refKeys 8 kA3 dead60 dead60).1 == (refKeys 8 kA3 zeros60 zeros60).1
#guard (refKeys 8 kA3 dead60 dead60).2 == (refKeys 8 kA3 zeros60 zeros60).2

-- The three loops for `nk = 8`, each from the state the previous one leaves.
private def x8Enc1 : List UInt32 := loadKeyRef 8 kA3 dead60
private def x8Enc2 : List UInt32 := (List.range (4 * (8 + 7) - 8)).foldl (fun e j => encStep 8 e (8 + j)) x8Enc1
private def x8Env3 (i1 : Nat) : List (String × GoValue) :=
  ("n", .i64 (Int64.ofNat 60)) :: ("%t7", .i64 (Int64.ofNat 60)) :: expandEnv i1 8 xC (xK kA3)

#guard dSum (evalStmt (xSt (expandEnv 5 8 xC (xK kA3)) 8 kA3 dead60 dead60) expLoop1
    (callWith aesProg 1) 100)
  == some (expandEnv 8 8 xC (xK kA3), xHeap 8 kA3 x8Enc1 dead60, .fallthrough)
#guard dSum (evalStmt (xSt (expandEnv 8 8 xC (xK kA3)) 8 kA3 x8Enc1 dead60) expLoop2
    (callWith aesProg 1) 100)
  == some (expandEnv 60 8 xC (xK kA3), xHeap 8 kA3 x8Enc2 dead60, .fallthrough)
#guard dSum (evalStmt (xSt (x8Env3 60) 8 kA3 x8Enc2 dead60) expLoop3 (callWith aesProg 1) 100)
  == some (x8Env3 60, xHeap 8 kA3 x8Enc2 (expandDecRef 8 x8Enc2 dead60), .fallthrough)
#guard x8Enc2 == (refKeys 8 kA3 dead60 dead60).1
-- The outer `i` is not the third loop's: any value is kept.
#guard dSum (evalStmt (xSt (x8Env3 3) 8 kA3 x8Enc2 dead60) expLoop3 (callWith aesProg 1) 100)
  == some (x8Env3 3, xHeap 8 kA3 x8Enc2 (expandDecRef 8 x8Enc2 dead60), .fallthrough)
-- The fuel: the first loop needs `nk`, the second `4 (nk + 7) - nk + 1` (the
-- breaking pass included), the third `nk + 7`.
#guard dSum (evalStmt (xSt (expandEnv 5 8 xC (xK kA3)) 8 kA3 dead60 dead60) expLoop1
    (callWith aesProg 1) 8) == some (expandEnv 8 8 xC (xK kA3), xHeap 8 kA3 x8Enc1 dead60, .fallthrough)
#guard isOutOfFuel (evalStmt (xSt (expandEnv 5 8 xC (xK kA3)) 8 kA3 dead60 dead60) expLoop1
    (callWith aesProg 1) 7)
#guard dSum (evalStmt (xSt (expandEnv 8 8 xC (xK kA3)) 8 kA3 x8Enc1 dead60) expLoop2
    (callWith aesProg 1) 53)
  == some (expandEnv 60 8 xC (xK kA3), xHeap 8 kA3 x8Enc2 dead60, .fallthrough)
#guard isOutOfFuel (evalStmt (xSt (expandEnv 8 8 xC (xK kA3)) 8 kA3 x8Enc1 dead60) expLoop2
    (callWith aesProg 1) 52)
#guard dSum (evalStmt (xSt (x8Env3 60) 8 kA3 x8Enc2 dead60) expLoop3 (callWith aesProg 1) 15)
  == some (x8Env3 60, xHeap 8 kA3 x8Enc2 (expandDecRef 8 x8Enc2 dead60), .fallthrough)
#guard isOutOfFuel (evalStmt (xSt (x8Env3 60) 8 kA3 x8Enc2 dead60) expLoop3 (callWith aesProg 1) 14)

/-! ## Helpers -/

/-- Word `i` of the key, big-endian. -/
def keyWord (key : List UInt8) (i : Nat) : UInt32 :=
  be32 (key.getD (4 * i) 0) (key.getD (4 * i + 1) 0) (key.getD (4 * i + 2) 0) (key.getD (4 * i + 3) 0)

/-- The first loop's body. -/
def expLoop1Body : List GoStmt :=
  [.callTo (some (.var "%t0")) "byteorder.BEUint32"
      [.slice (.var "key") (.bin .mul (.lit 4) (.var "i")) (.len (.var "key"))],
   .store (.idx (.fld (.deref (.var "c")) "enc") (.var "i")) (.var "%t0"),
   .compound .add "i" (.lit 1)]

#guard expLoop1 == .ifElse (.boolLit true)
    [.assign "i" (.conv .int (.lit 0)), .forCond (.bin .lt (.var "i") (.var "nk")) expLoop1Body] []

/-- The first loop, with its body named. -/
theorem expLoop1_def : expLoop1 = .ifElse (.boolLit true)
    [.assign "i" (.conv .int (.lit 0)), .forCond (.bin .lt (.var "i") (.var "nk")) expLoop1Body] [] :=
  rfl

/-- `getD` past a `drop`. -/
theorem getD_drop {α : Type} (l : List α) (a i : Nat) (d : α) :
    (l.drop a).getD i d = l.getD (a + i) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- A fold of length-keeping steps keeps the length. -/
theorem foldl_len {β : Type} (f : List UInt32 → β → List UInt32)
    (hf : ∀ e b, (f e b).length = e.length) :
    ∀ (bs : List β) (e : List UInt32), (bs.foldl f e).length = e.length
  | [], _ => rfl
  | b :: bs, e => by rw [List.foldl_cons, foldl_len f hf bs (f e b), hf]

/-- One more step of a fold over `List.range`. -/
theorem foldl_range_succ {β : Type} (f : β → Nat → β) (j : Nat) (b : β) :
    (List.range (j + 1)).foldl f b = f ((List.range j).foldl f b) j := by
  simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A condition whose value is a `bool`. -/
theorem condOf_of (c : GoExpr) (s : State) (b : Bool) (h : evalExpr s c = some (.bool b)) :
    condOf c s = .ok b := by
  unfold condOf
  rw [h]
  rfl

/-- One pass of a condition loop over a state in normal form. -/
theorem condStep_mkSt (body : List GoStmt) (calls : Calls) (fuel : Nat)
    (e e2 pre : List (String × GoValue)) (sto : Store) (fs : List (List (String × GoValue)))
    (hp hp' : List GoValue) (g : List (String × Nat)) (fl : Flow)
    (h : evalStmtList (mkSt e sto fs hp g) body calls fuel = .ok (mkSt pre sto fs hp' g, fl))
    (he : scopeOut e.length pre = e2) :
    condStep body calls fuel (mkSt e sto fs hp g) = .ok (mkSt e2 sto fs hp' g, fl) := by
  unfold condStep
  rw [h]
  simp only [bind, Except.bind]
  rw [← he]
  rfl

/-- One iteration of a counted loop over a state in normal form, the body
    changing the heap. -/
theorem loopStepC_mkSt' (i : String) (body : List GoStmt) (calls : Calls) (fuel k : Nat)
    (e e2 pre : List (String × GoValue)) (sto : Store) (fs : List (List (String × GoValue)))
    (hp hp' : List GoValue) (g : List (String × Nat))
    (h : evalStmtList (mkSt ((i, .i64 (Int64.ofNat k)) :: e) sto fs hp g) body calls fuel
      = .ok (mkSt pre sto fs hp' g, .fallthrough))
    (he : scopeOut e.length pre = e2) :
    loopStepC i body calls fuel k (mkSt e sto fs hp g) = .ok (mkSt e2 sto fs hp' g, .fallthrough) := by
  unfold loopStepC
  show (do
      let (stOut, fl) ← evalStmtList (mkSt ((i, .i64 (Int64.ofNat k)) :: e) sto fs hp g) body calls fuel
      .ok ({ stOut with env := scopeOut e.length stOut.env }, fl)) = _
  rw [h]
  simp only [bind, Except.bind]
  rw [← he]
  rfl

/-- `l op r` on two `int`s. -/
theorem ev_i64_bin (st : State) (op : GoBinOp) (l r : GoExpr) (x y : Nat)
    (hl : litLike l = none) (hr : litLike r = none)
    (hx : evalExpr st l = some (.i64 (Int64.ofNat x)))
    (hy : evalExpr st r = some (.i64 (Int64.ofNat y))) (h1 : op ≠ .shl) (h2 : op ≠ .shr) :
    evalExpr st (.bin op l r) = binVal op (.i64 (Int64.ofNat x)) (.i64 (Int64.ofNat y)) := by
  rw [evalExpr_bin_plain st op l r hl hr h1 h2, hx, hy]
  rfl

/-- `l op n` on an `int` and a constant. -/
theorem ev_i64_litr (st : State) (op : GoBinOp) (l : GoExpr) (x n : Nat)
    (hl : litLike l = none) (hx : evalExpr st l = some (.i64 (Int64.ofNat x))) (hn : n < 2 ^ 63)
    (h1 : op ≠ .shl) (h2 : op ≠ .shr) :
    evalExpr st (.bin op l (.lit n)) = binVal op (.i64 (Int64.ofNat x)) (.i64 (Int64.ofNat n)) := by
  rw [evalExpr_bin_litr st op l n hl h1 h2, hx]
  simp only [Option.bind_some, coerceLit_i64 n hn]

/-- `n op r` on a constant and an `int`. -/
theorem ev_i64_litl (st : State) (op : GoBinOp) (r : GoExpr) (y n : Nat)
    (hr : litLike r = none) (hy : evalExpr st r = some (.i64 (Int64.ofNat y))) (hn : n < 2 ^ 63)
    (h1 : op ≠ .shl) (h2 : op ≠ .shr) :
    evalExpr st (.bin op (.lit n) r) = binVal op (.i64 (Int64.ofNat n)) (.i64 (Int64.ofNat y)) := by
  have e : evalExpr st (.bin op (.lit n) r)
      = (evalExpr st r).bind fun b => (coerceLit n b).bind fun a => binVal op a b := by
    cases op <;> simp_all [evalExpr, litLike]
  rw [e, hy]
  simp only [Option.bind_some, coerceLit_i64 n hn]

/-- What a write of the block leaves: the block, the tables, every other
    cell. -/
theorem bx_after (hp h : List GoValue) (g : List (String × Nat)) (cb : Nat) (q : List Step)
    (v : GoValue) (hcb : 11 ≤ cb) (hT : TablesOK hp g)
    (hm : modP (.arr hp) (.idx cb :: q) (fun _ => some v) = some (.arr h)) :
    readPath (.arr h) (.idx cb :: q) = some v ∧ TablesOK h g ∧ ∀ c, c ≠ cb → nth? h c = nth? hp c := by
  obtain ⟨h1, h2, h3⟩ := modP_block_after hp h cb q v hm
  exact ⟨h1, hT.of_take (h3 11 hcb), h2⟩

/-! ## The first loop's iteration -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- One iteration of the first loop: word `j` of the key into `enc[j]`. -/
theorem exp1_step (m fuel j : Nat) (sto : Store) (fs : List (List (String × GoValue)))
    (h : List GoValue) (g : List (String × Nat)) (cb : Nat) (q : List Step) (ck : Nat)
    (qk : List Step) (offk capk : Nat) (key : List UInt8) (nk : Nat) (L dec : List UInt32)
    (hj : j < nk) (hnk : nk ≤ 8) (hL : L.length = 60)
    (hb : readPath (.arr h) (.idx cb :: q) = some (bxValue (nk + 6) L dec))
    (hkey : ∀ e, readRange (mkSt e sto fs h g) ck qk offk (4 * nk) = some (key.map .u8))
    (hcap : 4 * nk ≤ capk) :
    ∃ h', modP (.arr h) (.idx cb :: q) (fun _ => some (bxValue (nk + 6) (L.set j (keyWord key j)) dec))
        = some (.arr h') ∧
      condStep expLoop1Body (callWith aesProg (m + 1)) fuel
          (mkSt (expandEnv j nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk)) sto fs h g)
        = .ok (mkSt (expandEnv (j + 1) nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk)) sto fs h' g,
            .fallthrough) := by
  have hkl : key.length = 4 * nk := by simpa using readRange_len (hkey [])
  have hw : ∀ e, invoke aesProg (callWith aesProg m) "byteorder.BEUint32"
      [.hslice ck qk (offk + 4 * j) (4 * nk - 4 * j) (capk - 4 * j)] (mkSt e sto fs h g)
      = .ok (some (.u32 (keyWord key j)), mkSt e sto fs h g) := by
    intro e
    have hr := readRange_sub _ ck qk offk (4 * nk) _ (4 * j) (4 * nk - 4 * j) (hkey e) (by omega)
    have hr' : readRange (mkSt e sto fs h g) ck qk (offk + 4 * j) (4 * nk - 4 * j)
        = some ((key.drop (4 * j)).map .u8) := by
      rw [hr, List.take_of_length_le (by simp [hkl])]
      simp [List.map_drop]
    rw [beUint32_call m _ ck qk _ _ _ _ hr' (by omega), getD_drop, getD_drop, getD_drop, getD_drop,
      Nat.add_zero]
    rfl
  have hi : ∀ e, e.lookup "i" = some (.i64 (Int64.ofNat j)) →
      natOperand (.var "i") (evalExpr (mkSt e sto fs h g) (.var "i")) = some j :=
    fun e he => natOperand_i64 _ _ j he (by omega)
  have hlo : natOperand (.bin .mul (.lit 4) (.var "i"))
      (evalExpr (mkSt (expandEnv j nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk)) sto fs h g)
        (.bin .mul (.lit 4) (.var "i"))) = some (4 * j) := by
    refine natOperand_i64 _ _ _ ?_ (by omega)
    rw [ev_i64_litl _ .mul (.var "i") j 4 rfl (by simp [evalExpr, mkSt, expandEnv, List.lookup])
      (by omega) nofun nofun]
    rw [(i64_small 4 (by omega) j (by omega)).2.2.1]
  have hhi : natOperand (.len (.var "key"))
      (evalExpr (mkSt (expandEnv j nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk)) sto fs h g)
        (.len (.var "key"))) = some (4 * nk) :=
    natOperand_i64 _ _ _ (evalExpr_len_hslice _ "key" ck qk offk (4 * nk) capk
      (by simp [mkSt, expandEnv, List.lookup]) (by omega)) (by omega)
  have ha : evalArgs (mkSt (expandEnv j nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk)) sto fs h g)
      [.slice (.var "key") (.bin .mul (.lit 4) (.var "i")) (.len (.var "key"))]
      = some [.hslice ck qk (offk + 4 * j) (4 * nk - 4 * j) (capk - 4 * j)] := by
    have hs := evalExpr_slice_hslice _ "key" ck qk offk (4 * nk) capk _ _ (4 * j) (4 * nk)
      (by simp [mkSt, expandEnv, List.lookup]) hlo hhi (by omega) hcap
    simp [evalArgs, hs]
  obtain ⟨h', hm, hst⟩ := store_enc_at
    (e := ("%t0", .u32 (keyWord key j)) :: expandEnv j nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk))
    (s := sto) (fs := fs) (hp := h) (g := g) cb q (nk + 6) L dec (.var "i") (.var "%t0") j
    (keyWord key j) (callWith aesProg (m + 1)) fuel (by simp [expandEnv, List.lookup]) hb
    (hi _ (by simp [expandEnv, List.lookup])) (by omega) hL
    (by simp [evalExpr, mkSt])
  refine ⟨h', hm, condStep_mkSt _ _ _ _ _
    (("%t0", .u32 (keyWord key j)) :: expandEnv (j + 1) nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk))
    sto fs h h' g _ ?_ (by simp [scopeOut, expandEnv])⟩
  unfold expLoop1Body
  refine (evalStmtList_cons _ _ _ _ _ fuel (callTo_fresh_S "%t0" "byteorder.BEUint32" _ _
    (.u32 (keyWord key j)) h _ fuel ha (by exact hw _) rfl rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel hst).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (compound_S .add "i" (.lit 1) (.i64 (Int64.ofNat (j + 1)))
    (("%t0", .u32 (keyWord key j)) :: expandEnv (j + 1) nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk))
    _ fuel ?_ (by simp [expandEnv, envSet, sameKind]))).trans ?_
  · rw [ev_i64_litr _ .add (.var "i") j 1 rfl (by simp [evalExpr, mkSt, expandEnv, List.lookup])
      (by omega) nofun nofun]
    exact (i64_small j (by omega) 1 (by omega)).1
  · simp only [evalStmtList]

/-! ## The second loop's iteration -/

/-- The word `t` the second loop XORs into `enc[i]`, from `t = enc[i-1]`. -/
def encTw (nk i : Nat) (t : UInt32) : UInt32 :=
  if i % nk = 0 then subwRef (rotwRef t) ^^^ ((powxn (i / nk - 1)).toUInt32 <<< 24)
  else if nk > 6 ∧ i % nk = 4 then subwRef t else t

/-- `encStep` through `encTw`. -/
theorem encStep_eq (nk : Nat) (E : List UInt32) (i : Nat) :
    encStep nk E i = E.set i (E.getD (i - nk) 0 ^^^ encTw nk i (E.getD (i - 1) 0)) := rfl

/-- The `if` of the second loop's body that computes `t`. -/
def expIf2 : GoStmt :=
  .ifElse
     (.bin .eq (.bin .mod (.var "i") (.var "nk")) (.lit 0))
     [.callTo (some (.var "%t2")) "rotw" [.var "t"],
      .callTo (some (.var "%t3")) "subw" [.var "%t2"],
      .define "%t4" (.global "powx"),
      .define
        "%t5"
        (.load
          (.idx (.deref (.var "%t4")) (.bin .sub (.bin .div (.var "i") (.var "nk")) (.lit 1)))),
      .assign "t" (.bin .xor (.var "%t3") (.bin .shl (.conv .uint32 (.var "%t5")) (.lit 24)))]
     [.ifElse
        (.bin
          .and
          (.bin .gt (.var "nk") (.lit 6))
          (.bin .eq (.bin .mod (.var "i") (.var "nk")) (.lit 4)))
        [.callTo (some (.var "%t6")) "subw" [.var "t"], .assign "t" (.var "%t6")]
        []]

#guard expLoop2Body ==
  [.callTo (some (.var "%t1")) "blockExpanded.roundKeysSize" [.var "c"],
   .ifElse (.bin .lt (.var "i") (.var "%t1")) [] [.brk],
   .define "t" (.load (.idx (.fld (.deref (.var "c")) "enc") (.bin .sub (.var "i") (.lit 1)))),
   expIf2,
   .store (.idx (.fld (.deref (.var "c")) "enc") (.var "i"))
     (.bin .xor (.load (.idx (.fld (.deref (.var "c")) "enc") (.bin .sub (.var "i") (.var "nk"))))
       (.var "t")),
   .compound .add "i" (.lit 1)]

/-- The second loop's body, with its `if` named. -/
theorem expLoop2Body_def : expLoop2Body =
    [.callTo (some (.var "%t1")) "blockExpanded.roundKeysSize" [.var "c"],
     .ifElse (.bin .lt (.var "i") (.var "%t1")) [] [.brk],
     .define "t" (.load (.idx (.fld (.deref (.var "c")) "enc") (.bin .sub (.var "i") (.lit 1)))),
     expIf2,
     .store (.idx (.fld (.deref (.var "c")) "enc") (.var "i"))
       (.bin .xor (.load (.idx (.fld (.deref (.var "c")) "enc") (.bin .sub (.var "i") (.var "nk"))))
         (.var "t")),
     .compound .add "i" (.lit 1)] := rfl

/-- `c.enc[k]`, `c` pointing at an expanded block. -/
theorem rd_enc_at (st : State) (cb : Nat) (q : List Step) (Nr : Nat) (enc dec : List UInt32)
    (k : GoExpr) (n : Nat) (hc : st.env.lookup "c" = some (.hptr cb q))
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (bxValue Nr enc dec))
    (hk : natOperand k (evalExpr st k) = some n) (hn : n < enc.length) :
    evalExpr st (.load (.idx (.fld (.deref (.var "c")) "enc") k)) = some (.u32 (enc.getD n 0)) := by
  rw [evalExpr_load_field_idx_at st "c" "enc" cb q
    [("rounds", .i64 (Int64.ofNat Nr)), ("enc", .arr (enc.map .u32)), ("dec", .arr (dec.map .u32))]
    (enc.map .u32) k n hc hb (by simp [List.lookup]) hk]
  exact nth?_map_getD _ _ _ _ hn

/-- `if c {} else { … }` with `c` true. -/
theorem ifElse_nil_true {e : List (String × GoValue)} {s : Store}
    {fs : List (List (String × GoValue))} {hp : List GoValue} {g : List (String × Nat)}
    (c : GoExpr) (el : List GoStmt) (calls : Calls) (fuel : Nat)
    (hc : evalExpr (mkSt e s fs hp g) c = some (.bool true)) :
    evalStmt (mkSt e s fs hp g) (.ifElse c [] el) calls fuel = .ok (mkSt e s fs hp g, .fallthrough) := by
  rw [ifElse_true_S c [] el e hp .fallthrough calls fuel hc rfl]
  simp [scopeOut]

/-- `if c { … }` with `c` false and no `else`. -/
theorem ifElse_nil_false {e : List (String × GoValue)} {s : Store}
    {fs : List (List (String × GoValue))} {hp : List GoValue} {g : List (String × Nat)}
    (c : GoExpr) (t : List GoStmt) (calls : Calls) (fuel : Nat)
    (hc : evalExpr (mkSt e s fs hp g) c = some (.bool false)) :
    evalStmt (mkSt e s fs hp g) (.ifElse c t []) calls fuel = .ok (mkSt e s fs hp g, .fallthrough) := by
  rw [ifElse_false_S c t [] e hp .fallthrough calls fuel hc rfl]
  simp [scopeOut]

/-- A statement that is not a loop and reports `broke` leaves the list. -/
theorem evalStmtList_cons_broke (st st' : State) (s : GoStmt) (rest : List GoStmt) (calls : Calls)
    (fuel : Nat) (hl : s.isLoop = false) (h : evalStmt st s calls fuel = .ok (st', .broke)) :
    evalStmtList st (s :: rest) calls fuel = .ok (st', .broke) := by
  simp [evalStmtList, h, hl, bind, Except.bind]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The second loop's `if`: `t` becomes `encTw nk i t`. -/
theorem exp2_if (m fuel i : Nat) (sto : Store) (fs : List (List (String × GoValue)))
    (h : List GoValue) (g : List (String × Nat)) (nk : Nat) (t0 : UInt32) (w1 vc vk : GoValue)
    (hT : TablesOK h g) (hnk : nk = 4 ∨ nk = 6 ∨ nk = 8) (hi1 : nk ≤ i) (hi2 : i < 4 * (nk + 7)) :
    evalStmt (mkSt (("t", .u32 t0) :: ("%t1", w1) :: expandEnv i nk vc vk) sto fs h g) expIf2
        (callWith aesProg (m + 1)) fuel
      = .ok (mkSt (("t", .u32 (encTw nk i t0)) :: ("%t1", w1) :: expandEnv i nk vc vk) sto fs h g,
          .fallthrough) := by
  have hn60 : 4 * (nk + 7) ≤ 60 := by omega
  have hnk0 : 0 < nk := by omega
  have hvi : ∀ e', e' = ("t", .u32 t0) :: ("%t1", w1) :: expandEnv i nk vc vk →
      evalExpr (mkSt e' sto fs h g) (.bin .mod (.var "i") (.var "nk"))
        = some (.i64 (Int64.ofNat (i % nk))) := by
    intro e' he'
    subst he'
    exact (ev_i64_bin _ .mod (.var "i") (.var "nk") i nk rfl rfl
      (by simp [evalExpr, mkSt, expandEnv, List.lookup])
      (by simp [evalExpr, mkSt, expandEnv, List.lookup]) nofun nofun).trans
      ((i64_small i (by omega) nk (by omega)).2.2.2.2.1 hnk0)
  have hmod := hvi _ rfl
  have heq0 : evalExpr (mkSt (("t", .u32 t0) :: ("%t1", w1) :: expandEnv i nk vc vk) sto fs h g)
      (.bin .eq (.bin .mod (.var "i") (.var "nk")) (.lit 0)) = some (.bool (decide (i % nk = 0))) :=
    (ev_i64_litr _ .eq _ (i % nk) 0 rfl hmod (by omega) nofun nofun).trans
      (i64_small (i % nk) (by have := Nat.mod_lt i hnk0; omega) 0 (by omega)).2.2.2.2.2.2.2
  have hand : evalExpr (mkSt (("t", .u32 t0) :: ("%t1", w1) :: expandEnv i nk vc vk) sto fs h g)
      (.bin .and (.bin .gt (.var "nk") (.lit 6)) (.bin .eq (.bin .mod (.var "i") (.var "nk")) (.lit 4)))
      = some (.bool (decide (nk > 6 ∧ i % nk = 4))) := by
    have hgt := (ev_i64_litr (mkSt (("t", .u32 t0) :: ("%t1", w1) :: expandEnv i nk vc vk) sto fs h g)
      .gt (.var "nk") nk 6 rfl (by simp [evalExpr, mkSt, expandEnv, List.lookup]) (by omega)
      nofun nofun).trans (i64_small nk (by omega) 6 (by omega)).2.2.2.2.2.2.1
    have he4 := (ev_i64_litr _ .eq _ (i % nk) 4 rfl hmod (by omega) nofun nofun).trans
      (i64_small (i % nk) (by have := Nat.mod_lt i hnk0; omega) 4 (by omega)).2.2.2.2.2.2.2
    rw [evalExpr_bin_plain _ .and _ _ rfl rfl nofun nofun, hgt, he4]
    simp [binVal]
  unfold expIf2
  by_cases h0 : i % nk = 0
  · have hv : encTw nk i t0 = subwRef (rotwRef t0) ^^^ ((powxn (i / nk - 1)).toUInt32 <<< 24) := by
      simp [encTw, h0]
    rw [hv]
    have hidx : 1 ≤ i / nk ∧ i / nk - 1 < 16 := by
      rcases hnk with rfl | rfl | rfl <;> omega
    have hg0 : g.lookup "powx" = some 0 := hT.lookup "powx" 0 (by simp [tableIdx, tableGlobals])
    have hc0 : nth? h 0 = some (.arr (powxL.map .u8)) := by rw [hT.cell 0 (by omega)]; rfl
    refine (ifElse_true_S _ _ _ (("%t5", .u8 (powxn (i / nk - 1)))
      :: ("%t4", .hptr 0 []) :: ("%t3", .u32 (subwRef (rotwRef t0))) :: ("%t2", .u32 (rotwRef t0))
      :: ("t", .u32 (subwRef (rotwRef t0) ^^^ ((powxn (i / nk - 1)).toUInt32 <<< 24)))
      :: ("%t1", w1) :: expandEnv i nk vc vk)
      h .fallthrough _ fuel (by rw [heq0, decide_eq_true h0]) ?_).trans (by simp [scopeOut, expandEnv])
    refine (evalStmtList_cons _ _ _ _ _ fuel (callTo_fresh_S "%t2" "rotw" _ [.u32 t0]
      (.u32 (rotwRef t0)) h _ fuel (by simp [evalArgs, evalExpr, mkSt])
      (by exact rotw_call m _ t0) rfl rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (callTo_fresh_S "%t3" "subw" _ [.u32 (rotwRef t0)]
      (.u32 (subwRef (rotwRef t0))) h _ fuel (by simp [evalArgs, evalExpr, mkSt])
      (by exact subw_call m _ (rotwRef t0) hT) (by simp [expandEnv, List.lookup]) rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_global_S "%t4" "powx" 0 _ fuel hg0)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "%t5" _ (.u8 (powxn (i / nk - 1))) _ fuel
      ?_ rfl)).trans ?_
    · rw [evalExpr_load_deref_idx _ "%t4" 0 _ _ (i / nk - 1) (by simp [mkSt]) hc0]
      · exact nth?_map_getD _ _ _ _ (by rw [powxL_length]; exact hidx.2)
      · refine natOperand_i64 _ _ _ ?_ (by omega)
        have hdiv := (ev_i64_bin (mkSt (("%t4", .hptr 0 []) :: ("%t3", .u32 (subwRef (rotwRef t0)))
          :: ("%t2", .u32 (rotwRef t0)) :: ("t", .u32 t0) :: ("%t1", w1) :: expandEnv i nk vc vk)
          sto fs h g) .div (.var "i") (.var "nk") i nk rfl rfl
          (by simp [evalExpr, mkSt, expandEnv, List.lookup])
          (by simp [evalExpr, mkSt, expandEnv, List.lookup]) nofun nofun).trans
          ((i64_small i (by omega) nk (by omega)).2.2.2.1 hnk0)
        exact (ev_i64_litr _ .sub _ (i / nk) 1 rfl hdiv (by omega) nofun nofun).trans
          ((i64_small (i / nk) (by omega) 1 (by omega)).2.1 hidx.1)
    refine (evalStmtList_cons _ _ _ _ _ fuel (assign_S "t" _
      (.u32 (subwRef (rotwRef t0) ^^^ ((powxn (i / nk - 1)).toUInt32 <<< 24))) _ _ fuel
      (by simp [evalExpr, mkSt, List.lookup, litLike, natOperand, convVal, u8_to_u32, shlVal, binVal,
        applyIntOp, u32Ops]) rfl (by simp [envSet, sameKind]; rfl))).trans ?_
    simp only [evalStmtList]
  · by_cases h4 : nk > 6 ∧ i % nk = 4
    · have hv : encTw nk i t0 = subwRef t0 := by simp [encTw, h4]
      rw [hv]
      refine (ifElse_false_S _ _ _ (("t", .u32 (subwRef t0)) :: ("%t1", w1) :: expandEnv i nk vc vk)
        h .fallthrough _ fuel (by rw [heq0, decide_eq_false h0]) ?_).trans (by simp [scopeOut, expandEnv])
      refine (evalStmtList_cons _ _ _ _ _ fuel (ifElse_true_S _ _ _
        (("%t6", .u32 (subwRef t0)) :: ("t", .u32 (subwRef t0)) :: ("%t1", w1) :: expandEnv i nk vc vk)
        h .fallthrough _ fuel (by rw [hand, decide_eq_true h4]) ?_)).trans ?_
      · refine (evalStmtList_cons _ _ _ _ _ fuel (callTo_fresh_S "%t6" "subw" _ [.u32 t0]
          (.u32 (subwRef t0)) h _ fuel (by simp [evalArgs, evalExpr, mkSt])
          (by exact subw_call m _ t0 hT) (by simp [expandEnv, List.lookup]) rfl)).trans ?_
        refine (evalStmtList_cons _ _ _ _ _ fuel (assign_S "t" (.var "%t6") (.u32 (subwRef t0)) _ _ fuel
          (by simp [evalExpr, mkSt]) rfl (by simp [envSet, sameKind]; rfl))).trans ?_
        simp only [evalStmtList]
      · simp [evalStmtList, scopeOut, expandEnv]
    · have hv : encTw nk i t0 = t0 := by simp [encTw, h0, h4]
      rw [hv]
      refine (ifElse_false_S _ _ _ (("t", .u32 t0) :: ("%t1", w1) :: expandEnv i nk vc vk)
        h .fallthrough _ fuel (by rw [heq0, decide_eq_false h0]) ?_).trans (by simp [scopeOut, expandEnv])
      refine (evalStmtList_cons _ _ _ _ _ fuel (ifElse_nil_false _ _ _ fuel
        (by rw [hand, decide_eq_false h4]))).trans ?_
      simp only [evalStmtList]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- One full iteration of the second loop, at word `i < 4 (nk + 7)`. -/
theorem exp2_step (m fuel i : Nat) (sto : Store) (fs : List (List (String × GoValue)))
    (h : List GoValue) (g : List (String × Nat)) (cb : Nat) (q : List Step) (vk : GoValue)
    (nk : Nat) (E dec : List UInt32)
    (hT : TablesOK h g) (hnk : nk = 4 ∨ nk = 6 ∨ nk = 8) (hi1 : nk ≤ i) (hi2 : i < 4 * (nk + 7))
    (hE : E.length = 60) (hb : readPath (.arr h) (.idx cb :: q) = some (bxValue (nk + 6) E dec)) :
    ∃ h', modP (.arr h) (.idx cb :: q) (fun _ => some (bxValue (nk + 6) (encStep nk E i) dec))
        = some (.arr h') ∧
      condStep expLoop2Body (callWith aesProg (m + 1)) fuel
          (mkSt (expandEnv i nk (.hptr cb q) vk) sto fs h g)
        = .ok (mkSt (expandEnv (i + 1) nk (.hptr cb q) vk) sto fs h' g, .fallthrough) := by
  have hn60 : 4 * (nk + 7) ≤ 60 := by omega
  have hw1 : (4 * (nk + 6 + 1) : Nat) = 4 * (nk + 7) := rfl
  obtain ⟨h', hm, hst⟩ := store_enc_at
    (e := ("t", .u32 (encTw nk i (E.getD (i - 1) 0))) :: ("%t1", .i64 (Int64.ofNat (4 * (nk + 6 + 1))))
      :: expandEnv i nk (.hptr cb q) vk)
    (s := sto) (fs := fs) (hp := h) (g := g) cb q (nk + 6) E dec (.var "i")
    (.bin .xor (.load (.idx (.fld (.deref (.var "c")) "enc") (.bin .sub (.var "i") (.var "nk"))))
      (.var "t")) i
    (E.getD (i - nk) 0 ^^^ encTw nk i (E.getD (i - 1) 0)) (callWith aesProg (m + 1)) fuel
    (by simp [expandEnv, List.lookup]) hb
    (natOperand_i64 _ _ i (by simp [evalExpr, mkSt, expandEnv, List.lookup]) (by omega)) (by omega) hE
    (rd_xor _ _ _ _ _ rfl rfl
      (rd_enc_at _ cb q (nk + 6) E dec _ (i - nk) (by simp [mkSt, expandEnv, List.lookup]) hb
        (natOperand_i64 _ _ _ ((ev_i64_bin _ .sub (.var "i") (.var "nk") i nk rfl rfl
          (by simp [evalExpr, mkSt, expandEnv, List.lookup])
          (by simp [evalExpr, mkSt, expandEnv, List.lookup]) nofun nofun).trans
          ((i64_small i (by omega) nk (by omega)).2.1 hi1)) (by omega)) (by omega))
      (by simp [evalExpr, mkSt]))
  refine ⟨h', hm, condStep_mkSt _ _ _ _ _
    (("t", .u32 (encTw nk i (E.getD (i - 1) 0))) :: ("%t1", .i64 (Int64.ofNat (4 * (nk + 6 + 1))))
      :: expandEnv (i + 1) nk (.hptr cb q) vk)
    sto fs h h' g _ ?_ (by simp [scopeOut, expandEnv])⟩
  rw [expLoop2Body_def]
  refine (evalStmtList_cons _ _ _ _ _ fuel (callTo_fresh_S "%t1" "blockExpanded.roundKeysSize" _
    [.hptr cb q] (.i64 (Int64.ofNat (4 * (nk + 6 + 1)))) h _ fuel
    (by simp [evalArgs, evalExpr, mkSt, expandEnv, List.lookup])
    (by exact roundKeysSize_call m _ cb q (nk + 6) E dec hb (by omega)) rfl rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (ifElse_nil_true _ _ _ fuel ?_)).trans ?_
  · rw [hw1]
    exact (ev_i64_bin _ .lt (.var "i") (.var "%t1") i (4 * (nk + 7)) rfl rfl
      (by simp [evalExpr, mkSt, expandEnv, List.lookup]) (by simp [evalExpr, mkSt])
      nofun nofun).trans
      (by rw [(i64_small i (by omega) (4 * (nk + 7)) (by omega)).2.2.2.2.2.1, decide_eq_true hi2])
  refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "t" _ (.u32 (E.getD (i - 1) 0)) _ fuel
    (rd_enc_at _ cb q (nk + 6) E dec _ (i - 1) (by simp [mkSt, expandEnv, List.lookup]) hb
      (natOperand_i64 _ _ _ ((ev_i64_litr _ .sub (.var "i") i 1 rfl
        (by simp [evalExpr, mkSt, expandEnv, List.lookup]) (by omega) nofun nofun).trans
        ((i64_small i (by omega) 1 (by omega)).2.1 (by omega))) (by omega)) (by omega)) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (exp2_if m fuel i sto fs h g nk (E.getD (i - 1) 0) _ _ _
    hT hnk hi1 hi2)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel hst).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ fuel (compound_S .add "i" (.lit 1) (.i64 (Int64.ofNat (i + 1)))
    (("t", .u32 (encTw nk i (E.getD (i - 1) 0))) :: ("%t1", .i64 (Int64.ofNat (4 * (nk + 6 + 1))))
      :: expandEnv (i + 1) nk (.hptr cb q) vk) _ fuel ?_ (by simp [expandEnv, envSet, sameKind]))).trans ?_
  · rw [ev_i64_litr _ .add (.var "i") i 1 rfl (by simp [evalExpr, mkSt, expandEnv, List.lookup])
      (by omega) nofun nofun]
    exact (i64_small i (by omega) 1 (by omega)).1
  · simp only [evalStmtList]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The second loop's last pass, at `i = 4 (nk + 7)`: `roundKeysSize`, then
    `break`; the state is as it was. -/
theorem exp2_brk (m fuel : Nat) (sto : Store) (fs : List (List (String × GoValue)))
    (h : List GoValue) (g : List (String × Nat)) (cb : Nat) (q : List Step) (vk : GoValue)
    (nk : Nat) (E dec : List UInt32) (hnk : nk = 4 ∨ nk = 6 ∨ nk = 8)
    (hb : readPath (.arr h) (.idx cb :: q) = some (bxValue (nk + 6) E dec)) :
    condStep expLoop2Body (callWith aesProg (m + 1)) fuel
        (mkSt (expandEnv (4 * (nk + 7)) nk (.hptr cb q) vk) sto fs h g)
      = .ok (mkSt (expandEnv (4 * (nk + 7)) nk (.hptr cb q) vk) sto fs h g, .broke) := by
  have hn60 : 4 * (nk + 7) ≤ 60 := by omega
  have hw1 : (4 * (nk + 6 + 1) : Nat) = 4 * (nk + 7) := rfl
  refine condStep_mkSt _ _ _ _ _
    (("%t1", .i64 (Int64.ofNat (4 * (nk + 6 + 1)))) :: expandEnv (4 * (nk + 7)) nk (.hptr cb q) vk)
    sto fs h h g _ ?_ (by simp [scopeOut, expandEnv])
  rw [expLoop2Body_def]
  refine (evalStmtList_cons _ _ _ _ _ fuel (callTo_fresh_S "%t1" "blockExpanded.roundKeysSize" _
    [.hptr cb q] (.i64 (Int64.ofNat (4 * (nk + 6 + 1)))) h _ fuel
    (by simp [evalArgs, evalExpr, mkSt, expandEnv, List.lookup])
    (by exact roundKeysSize_call m _ cb q (nk + 6) E dec hb (by omega)) rfl rfl)).trans ?_
  refine evalStmtList_cons_broke _ _ _ _ _ fuel rfl ?_
  refine (ifElse_false_S _ _ _ (("%t1", .i64 (Int64.ofNat (4 * (nk + 6 + 1))))
    :: expandEnv (4 * (nk + 7)) nk (.hptr cb q) vk) h .broke _ fuel ?_ rfl).trans
    (by simp [scopeOut, expandEnv])
  rw [hw1]
  exact (ev_i64_bin _ .lt (.var "i") (.var "%t1") (4 * (nk + 7)) (4 * (nk + 7)) rfl rfl
    (by simp [evalExpr, mkSt, expandEnv, List.lookup]) (by simp [evalExpr, mkSt])
    nofun nofun).trans
    (by rw [(i64_small _ (by omega) (4 * (nk + 7)) (by omega)).2.2.2.2.2.1,
      decide_eq_false (Nat.lt_irrefl _)])

/-! ## The third loop's iterations -/

/-- The `InvMixColumns` branch of the third loop's inner body. -/
def mixBody : List GoStmt :=
  [.define "%t8" (.global "sbox0"),
   .define "%t9" (.load (.idx (.deref (.var "%t8")) (.bin .shr (.var "x") (.lit 24)))),
   .define "%t10" (.global "td0"),
   .define "%t11" (.load (.idx (.deref (.var "%t10")) (.var "%t9"))),
   .define "%t12" (.global "sbox0"),
   .define "%t13"
     (.load (.idx (.deref (.var "%t12")) (.bin .and (.bin .shr (.var "x") (.lit 16)) (.lit 255)))),
   .define "%t14" (.global "td1"),
   .define "%t15" (.load (.idx (.deref (.var "%t14")) (.var "%t13"))),
   .define "%t16" (.global "sbox0"),
   .define "%t17"
     (.load (.idx (.deref (.var "%t16")) (.bin .and (.bin .shr (.var "x") (.lit 8)) (.lit 255)))),
   .define "%t18" (.global "td2"),
   .define "%t19" (.load (.idx (.deref (.var "%t18")) (.var "%t17"))),
   .define "%t20" (.global "sbox0"),
   .define "%t21" (.load (.idx (.deref (.var "%t20")) (.bin .and (.var "x") (.lit 255)))),
   .define "%t22" (.global "td3"),
   .define "%t23" (.load (.idx (.deref (.var "%t22")) (.var "%t21"))),
   .assign "x"
     (.bin .xor (.bin .xor (.bin .xor (.var "%t11") (.var "%t15")) (.var "%t19")) (.var "%t23"))]

/-- The inner body's condition, `i > 0 && i + 4 < n`. -/
def expCond3 : GoExpr :=
  .bin .and (.bin .gt (.var "i") (.lit 0)) (.bin .lt (.bin .add (.var "i") (.lit 4)) (.var "n"))

#guard expInner ==
  [.define "x" (.load (.idx (.fld (.deref (.var "c")) "enc") (.bin .add (.var "ei") (.var "j")))),
   .ifElse expCond3 mixBody [],
   .store (.idx (.fld (.deref (.var "c")) "dec") (.bin .add (.var "i") (.var "j"))) (.var "x")]

/-- The inner body, its branch named. -/
theorem expInner_def : expInner =
    [.define "x" (.load (.idx (.fld (.deref (.var "c")) "enc") (.bin .add (.var "ei") (.var "j")))),
     .ifElse expCond3 mixBody [],
     .store (.idx (.fld (.deref (.var "c")) "dec") (.bin .add (.var "i") (.var "j"))) (.var "x")] :=
  rfl

/-- The sixteen bindings the branch leaves before `x`, most recent first. -/
def mixTemps (x : UInt32) : List (String × GoValue) :=
  [("%t23", .u32 (td3w (sbox0n (x &&& 255).toNat))), ("%t22", .hptr 10 []),
   ("%t21", .u8 (sbox0n (x &&& 255).toNat)), ("%t20", .hptr 1 []),
   ("%t19", .u32 (td2w (sbox0n (x >>> 8 &&& 255).toNat))), ("%t18", .hptr 9 []),
   ("%t17", .u8 (sbox0n (x >>> 8 &&& 255).toNat)), ("%t16", .hptr 1 []),
   ("%t15", .u32 (td1w (sbox0n (x >>> 16 &&& 255).toNat))), ("%t14", .hptr 8 []),
   ("%t13", .u8 (sbox0n (x >>> 16 &&& 255).toNat)), ("%t12", .hptr 1 []),
   ("%t11", .u32 (td0w (sbox0n (x >>> 24).toNat))), ("%t10", .hptr 7 []),
   ("%t9", .u8 (sbox0n (x >>> 24).toNat)), ("%t8", .hptr 1 [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The branch: `x` becomes `invMixRef x`, with the tables in place. -/
theorem exp3_mix (calls : Calls) (fuel : Nat) (sto : Store) (fs : List (List (String × GoValue)))
    (h : List GoValue) (g : List (String × Nat)) (rest : List (String × GoValue)) (x0 : UInt32)
    (hT : TablesOK h g) :
    evalStmtList (mkSt (("x", .u32 x0) :: rest) sto fs h g) mixBody calls fuel
      = .ok (mkSt (mixTemps x0 ++ ("x", .u32 (invMixRef x0)) :: rest) sto fs h g, .fallthrough) := by
  obtain ⟨gd0, gd1, gd2, gd3, cd0, cd1, cd2, cd3⟩ := tablesOK_td hT
  obtain ⟨gs0, -, -, -⟩ := tablesOK_sbox hT
  have k0 : (x0 >>> 24).toNat < 256 := shr24_lt x0
  have k1 : (x0 >>> 16 &&& 255).toNat < 256 := by rw [toNat_and255]; exact UInt8.toNat_lt _
  have k2 : (x0 >>> 8 &&& 255).toNat < 256 := by rw [toNat_and255]; exact UInt8.toNat_lt _
  have k3 : (x0 &&& 255).toNat < 256 := by rw [toNat_and255]; exact UInt8.toNat_lt _
  unfold mixBody
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t8" "sbox0" 1 calls fuel gs0)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t9" _ (.u8 (sbox0n (x0 >>> 24).toNat))
    calls fuel (sbox0_read _ sto fs h g "%t8" _ _ (by simp [List.lookup]) hT
      (by simp [natOperand, litLike, evalExpr, mkSt, List.lookup, shrVal, countOf]) k0) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t10" "td0" 7 calls fuel gd0)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t11" _
    (.u32 (td0w (sbox0n (x0 >>> 24).toNat))) calls fuel
    (rd_tab _ "%t10" 7 td0L td0L_length _ _ (by simp [mkSt]) cd0
      (by simp [natOperand, litLike, evalExpr, mkSt, List.lookup, countOf])) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t12" "sbox0" 1 calls fuel gs0)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t13" _
    (.u8 (sbox0n (x0 >>> 16 &&& 255).toNat)) calls fuel
    (sbox0_read _ sto fs h g "%t12" _ _ (by simp [List.lookup]) hT
      (by simp [natOperand, litLike, evalExpr, mkSt, List.lookup, shrVal, countOf, binVal,
        applyIntOp, u32Ops, coerceLit]) k1) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t14" "td1" 8 calls fuel gd1)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t15" _
    (.u32 (td1w (sbox0n (x0 >>> 16 &&& 255).toNat))) calls fuel
    (rd_tab _ "%t14" 8 td1L td1L_length _ _ (by simp [mkSt]) cd1
      (by simp [natOperand, litLike, evalExpr, mkSt, List.lookup, countOf])) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t16" "sbox0" 1 calls fuel gs0)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t17" _
    (.u8 (sbox0n (x0 >>> 8 &&& 255).toNat)) calls fuel
    (sbox0_read _ sto fs h g "%t16" _ _ (by simp [List.lookup]) hT
      (by simp [natOperand, litLike, evalExpr, mkSt, List.lookup, shrVal, countOf, binVal,
        applyIntOp, u32Ops, coerceLit]) k2) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t18" "td2" 9 calls fuel gd2)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t19" _
    (.u32 (td2w (sbox0n (x0 >>> 8 &&& 255).toNat))) calls fuel
    (rd_tab _ "%t18" 9 td2L td2L_length _ _ (by simp [mkSt]) cd2
      (by simp [natOperand, litLike, evalExpr, mkSt, List.lookup, countOf])) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t20" "sbox0" 1 calls fuel gs0)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t21" _
    (.u8 (sbox0n (x0 &&& 255).toNat)) calls fuel
    (sbox0_read _ sto fs h g "%t20" _ _ (by simp [List.lookup]) hT
      (by simp [natOperand, litLike, evalExpr, mkSt, List.lookup, countOf, binVal,
        applyIntOp, u32Ops, coerceLit]) k3) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_global_S "%t22" "td3" 10 calls fuel gd3)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "%t23" _
    (.u32 (td3w (sbox0n (x0 &&& 255).toNat))) calls fuel
    (rd_tab _ "%t22" 10 td3L td3L_length _ _ (by simp [mkSt]) cd3
      (by simp [natOperand, litLike, evalExpr, mkSt, List.lookup, countOf])) rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (assign_S "x" _ (.u32 (invMixRef x0))
    (mixTemps x0 ++ ("x", .u32 (invMixRef x0)) :: rest) calls fuel
    (by simp [evalExpr, mkSt, List.lookup, litLike, binVal, applyIntOp, u32Ops, invMixRef]) rfl
    (by simp [mixTemps, envSet, sameKind]))).trans ?_
  simp only [evalStmtList]

/-- The third loop's frame inside its body: `ei`, the loop's `i`, then `n`,
    `%t7` and the function's frame. -/
def env3 (ei i n i1 nk : Nat) (vc vk : GoValue) : List (String × GoValue) :=
  ("ei", .i64 (Int64.ofNat ei)) :: ("i", .i64 (Int64.ofNat i)) :: ("n", .i64 (Int64.ofNat n))
    :: ("%t7", .i64 (Int64.ofNat n)) :: expandEnv i1 nk vc vk

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- One iteration of the counted loop of four: `dec[4r + j]` is `decWord`. -/
theorem exp3_inner (calls : Calls) (fuel r jj : Nat) (sto : Store)
    (fs : List (List (String × GoValue))) (h : List GoValue) (g : List (String × Nat)) (cb : Nat)
    (q : List Step) (vk : GoValue) (i1 nk : Nat) (enc D : List UInt32)
    (hT : TablesOK h g) (hnk : nk = 4 ∨ nk = 6 ∨ nk = 8) (hr : r < nk + 7) (hjj : jj < 4)
    (he : enc.length = 60) (hD : D.length = 60)
    (hb : readPath (.arr h) (.idx cb :: q) = some (bxValue (nk + 6) enc D)) :
    ∃ h', modP (.arr h) (.idx cb :: q) (fun _ => some (bxValue (nk + 6) enc
          (D.set (4 * r + jj) (decWord (4 * (nk + 7)) enc (4 * r) jj)))) = some (.arr h') ∧
      loopStepC "j" expInner calls fuel jj
          (mkSt (env3 (4 * (nk + 7) - 4 * r - 4) (4 * r) (4 * (nk + 7)) i1 nk (.hptr cb q) vk) sto fs h g)
        = .ok (mkSt (env3 (4 * (nk + 7) - 4 * r - 4) (4 * r) (4 * (nk + 7)) i1 nk (.hptr cb q) vk)
            sto fs h' g, .fallthrough) := by
  have hn60 : 4 * (nk + 7) ≤ 60 := by omega
  have key3 : ∀ S : State, S.env.lookup "i" = some (.i64 (Int64.ofNat (4 * r))) →
      S.env.lookup "n" = some (.i64 (Int64.ofNat (4 * (nk + 7)))) →
      evalExpr S expCond3 = some (.bool (decide (0 < 4 * r ∧ 4 * r + 4 < 4 * (nk + 7)))) := by
    intro S hi hn
    have hgt := (ev_i64_litr S .gt (.var "i") (4 * r) 0 rfl hi (by omega) nofun nofun).trans
      (i64_small (4 * r) (by omega) 0 (by omega)).2.2.2.2.2.2.1
    have hadd := (ev_i64_litr S .add (.var "i") (4 * r) 4 rfl hi (by omega) nofun nofun).trans
      (i64_small (4 * r) (by omega) 4 (by omega)).1
    have hlt := (ev_i64_bin S .lt _ (.var "n") (4 * r + 4) (4 * (nk + 7)) rfl rfl hadd hn
      nofun nofun).trans (i64_small (4 * r + 4) (by omega) (4 * (nk + 7)) (by omega)).2.2.2.2.2.1
    unfold expCond3
    rw [evalExpr_bin_plain _ .and _ _ rfl rfl nofun nofun, hgt, hlt]
    simp [binVal]
  have hc3 := key3 (mkSt (("x", .u32 (enc.getD (4 * (nk + 7) - 4 * r - 4 + jj) 0)) :: ("j", .i64 (Int64.ofNat jj))
      :: env3 (4 * (nk + 7) - 4 * r - 4) (4 * r) (4 * (nk + 7)) i1 nk (.hptr cb q) vk) sto fs h g)
    (by simp [mkSt, env3, List.lookup]) (by simp [mkSt, env3, List.lookup])
  have hx := rd_enc_at (mkSt (("j", .i64 (Int64.ofNat jj))
      :: env3 (4 * (nk + 7) - 4 * r - 4) (4 * r) (4 * (nk + 7)) i1 nk (.hptr cb q) vk) sto fs h g)
    cb q (nk + 6) enc D (.bin .add (.var "ei") (.var "j")) (4 * (nk + 7) - 4 * r - 4 + jj)
    (by simp [mkSt, env3, expandEnv, List.lookup]) hb
    (natOperand_i64 _ _ _ ((ev_i64_bin _ .add (.var "ei") (.var "j") _ jj rfl rfl
      (by simp [evalExpr, mkSt, env3, List.lookup]) (by simp [evalExpr, mkSt])
      nofun nofun).trans (i64_small _ (by omega) jj (by omega)).1) (by omega)) (by omega)
  obtain ⟨h', hm, hst⟩ := store_dec_at
    (e := ("x", .u32 (decWord (4 * (nk + 7)) enc (4 * r) jj)) :: ("j", .i64 (Int64.ofNat jj))
      :: env3 (4 * (nk + 7) - 4 * r - 4) (4 * r) (4 * (nk + 7)) i1 nk (.hptr cb q) vk)
    (s := sto) (fs := fs) (hp := h) (g := g) cb q (nk + 6) enc D (.bin .add (.var "i") (.var "j"))
    (.var "x") (4 * r + jj) (decWord (4 * (nk + 7)) enc (4 * r) jj) calls fuel
    (by simp [env3, expandEnv, List.lookup]) hb
    (natOperand_i64 _ _ _ ((ev_i64_bin _ .add (.var "i") (.var "j") (4 * r) jj rfl rfl
      (by simp [evalExpr, mkSt, env3, List.lookup]) (by simp [evalExpr, mkSt, List.lookup])
      nofun nofun).trans (i64_small (4 * r) (by omega) jj (by omega)).1) (by omega)) (by omega) hD
    (by simp [evalExpr, mkSt])
  refine ⟨h', hm, loopStepC_mkSt' "j" expInner calls fuel jj _ _
    (("x", .u32 (decWord (4 * (nk + 7)) enc (4 * r) jj)) :: ("j", .i64 (Int64.ofNat jj))
      :: env3 (4 * (nk + 7) - 4 * r - 4) (4 * r) (4 * (nk + 7)) i1 nk (.hptr cb q) vk)
    sto fs h h' g ?_ (by simp [scopeOut, env3, expandEnv])⟩
  rw [expInner_def]
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "x" _
    (.u32 (enc.getD (4 * (nk + 7) - 4 * r - 4 + jj) 0)) calls fuel hx rfl)).trans ?_
  by_cases hc : 0 < 4 * r ∧ 4 * r + 4 < 4 * (nk + 7)
  · have hv : decWord (4 * (nk + 7)) enc (4 * r) jj
        = invMixRef (enc.getD (4 * (nk + 7) - 4 * r - 4 + jj) 0) := by
      simp [decWord, hc]
    rw [hv] at hst ⊢
    refine (evalStmtList_cons _ _ _ _ calls fuel (ifElse_true_S _ _ _ _ h .fallthrough calls fuel
      (by rw [hc3, decide_eq_true hc]) (exp3_mix calls fuel sto fs h g _ _ hT))).trans ?_
    rw [show scopeOut (("x", GoValue.u32 (enc.getD (4 * (nk + 7) - 4 * r - 4 + jj) 0))
        :: ("j", .i64 (Int64.ofNat jj))
        :: env3 (4 * (nk + 7) - 4 * r - 4) (4 * r) (4 * (nk + 7)) i1 nk (.hptr cb q) vk).length
        (mixTemps (enc.getD (4 * (nk + 7) - 4 * r - 4 + jj) 0)
          ++ ("x", .u32 (invMixRef (enc.getD (4 * (nk + 7) - 4 * r - 4 + jj) 0))) :: ("j", .i64 (Int64.ofNat jj))
          :: env3 (4 * (nk + 7) - 4 * r - 4) (4 * r) (4 * (nk + 7)) i1 nk (.hptr cb q) vk)
        = ("x", .u32 (invMixRef (enc.getD (4 * (nk + 7) - 4 * r - 4 + jj) 0))) :: ("j", .i64 (Int64.ofNat jj))
          :: env3 (4 * (nk + 7) - 4 * r - 4) (4 * r) (4 * (nk + 7)) i1 nk (.hptr cb q) vk
        by simp [scopeOut, mixTemps, env3, expandEnv]]
    refine (evalStmtList_cons _ _ _ _ calls fuel hst).trans ?_
    simp only [evalStmtList]
  · have hv : decWord (4 * (nk + 7)) enc (4 * r) jj = enc.getD (4 * (nk + 7) - 4 * r - 4 + jj) 0 :=
      ite_eq_right_of_eq_false _ _ (eq_false hc)
    rw [hv] at hst ⊢
    refine (evalStmtList_cons _ _ _ _ calls fuel (ifElse_nil_false _ _ calls fuel
      (by rw [hc3, decide_eq_false hc]))).trans ?_
    refine (evalStmtList_cons _ _ _ _ calls fuel hst).trans ?_
    simp only [evalStmtList]

/-- One group of four in the decryption schedule. -/
def decGroup (n : Nat) (enc : List UInt32) (d : List UInt32) (r : Nat) : List UInt32 :=
  (List.range 4).foldl (fun d j => d.set (4 * r + j) (decWord n enc (4 * r) j)) d

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- One iteration of the third loop: four words of `dec`, `i` up by four. -/
theorem exp3_step (calls : Calls) (fuel r : Nat) (sto : Store)
    (fs : List (List (String × GoValue))) (h : List GoValue) (g : List (String × Nat)) (cb : Nat)
    (q : List Step) (vk : GoValue) (i1 nk : Nat) (enc D : List UInt32) (hcb : 11 ≤ cb)
    (hT : TablesOK h g) (hnk : nk = 4 ∨ nk = 6 ∨ nk = 8) (hr : r < nk + 7)
    (he : enc.length = 60) (hD : D.length = 60)
    (hb : readPath (.arr h) (.idx cb :: q) = some (bxValue (nk + 6) enc D)) :
    ∃ h', modP (.arr h) (.idx cb :: q) (fun _ => some (bxValue (nk + 6) enc
          (decGroup (4 * (nk + 7)) enc D r))) = some (.arr h') ∧
      condStep expLoop3Body calls fuel
          (mkSt (("i", .i64 (Int64.ofNat (4 * r))) :: ("n", .i64 (Int64.ofNat (4 * (nk + 7))))
            :: ("%t7", .i64 (Int64.ofNat (4 * (nk + 7)))) :: expandEnv i1 nk (.hptr cb q) vk) sto fs h g)
        = .ok (mkSt (("i", .i64 (Int64.ofNat (4 * (r + 1)))) :: ("n", .i64 (Int64.ofNat (4 * (nk + 7))))
            :: ("%t7", .i64 (Int64.ofNat (4 * (nk + 7)))) :: expandEnv i1 nk (.hptr cb q) vk)
            sto fs h' g, .fallthrough) := by
  have hn60 : 4 * (nk + 7) ≤ 60 := by omega
  have hsub := (ev_i64_bin (mkSt (("i", .i64 (Int64.ofNat (4 * r))) :: ("n", .i64 (Int64.ofNat (4 * (nk + 7))))
      :: ("%t7", .i64 (Int64.ofNat (4 * (nk + 7)))) :: expandEnv i1 nk (.hptr cb q) vk) sto fs h g)
    .sub (.var "n") (.var "i") (4 * (nk + 7)) (4 * r) rfl rfl
    (by simp [evalExpr, mkSt, List.lookup]) (by simp [evalExpr, mkSt]) nofun nofun).trans
    ((i64_small (4 * (nk + 7)) (by omega) (4 * r) (by omega)).2.1 (by omega))
  have hei := (ev_i64_litr _ .sub _ (4 * (nk + 7) - 4 * r) 4 rfl hsub (by omega) nofun nofun).trans
    ((i64_small (4 * (nk + 7) - 4 * r) (by omega) 4 (by omega)).2.1 (by omega))
  obtain ⟨st', hl, h2, hs, hm2⟩ := forCount_exists_idx
    (mkSt (env3 (4 * (nk + 7) - 4 * r - 4) (4 * r) (4 * (nk + 7)) i1 nk (.hptr cb q) vk) sto fs h g)
    "j" (.conv .int (.lit 4)) expInner calls fuel (.i64 (Int64.ofNat 4)) 4
    (fun jj s => ∃ h2, s = mkSt (env3 (4 * (nk + 7) - 4 * r - 4) (4 * r) (4 * (nk + 7)) i1 nk
        (.hptr cb q) vk) sto fs h2 g ∧
      modP (.arr h) (.idx cb :: q) (fun _ => some (bxValue (nk + 6) enc
        ((List.range jj).foldl (fun d j => d.set (4 * r + j) (decWord (4 * (nk + 7)) enc (4 * r) j)) D)))
        = some (.arr h2))
    expInner_safe (rd_conv_int_lit _ 4 (by omega)) (i64_small_bound 4 (by omega))
    ⟨h, rfl, modP_self _ _ _ hb⟩
    (by
      intro jj s hjj hP
      obtain ⟨h2, hs, hm⟩ := hP
      subst hs
      obtain ⟨hbh, hTh, -⟩ := bx_after h h2 g cb q _ hcb hT hm
      obtain ⟨h3, hm3, hst⟩ := exp3_inner calls fuel r jj sto fs h2 g cb q vk i1 nk enc _ hTh hnk hr
        hjj he ((foldl_len (fun d j => d.set (4 * r + j) (decWord (4 * (nk + 7)) enc (4 * r) j))
          (fun d b => by simp) _ _).trans hD) hbh
      refine ⟨_, hst, h3, rfl, ?_⟩
      rw [foldl_range_succ]
      exact modP_const_trans _ _ _ _ _ _ _ hm hm3)
  subst hs
  refine ⟨h2, hm2, condStep_mkSt _ _ _ _ _
    (env3 (4 * (nk + 7) - 4 * r - 4) (4 * (r + 1)) (4 * (nk + 7)) i1 nk (.hptr cb q) vk)
    sto fs h h2 g _ ?_ (by simp [scopeOut, env3, expandEnv])⟩
  unfold expLoop3Body
  refine (evalStmtList_cons _ _ _ _ calls fuel (define_val_S "ei" _
    (.i64 (Int64.ofNat (4 * (nk + 7) - 4 * r - 4))) calls fuel hei rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel hl).trans ?_
  refine (evalStmtList_cons _ _ _ _ calls fuel (compound_S .add "i" (.lit 4)
    (.i64 (Int64.ofNat (4 * (r + 1))))
    (env3 (4 * (nk + 7) - 4 * r - 4) (4 * (r + 1)) (4 * (nk + 7)) i1 nk (.hptr cb q) vk) calls fuel ?_
    (by simp [env3, envSet, sameKind]))).trans ?_
  · rw [ev_i64_litr _ .add (.var "i") (4 * r) 4 rfl (by simp [evalExpr, mkSt, env3, List.lookup])
      (by omega) nofun nofun]
    exact (i64_small (4 * r) (by omega) 4 (by omega)).1
  · simp only [evalStmtList]

/-! ## The three loops -/

/-- **The first loop**: the key's words into `enc`. -/
theorem expLoop1_eq (m fuel : Nat) (sto : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (cb : Nat) (q : List Step) (ck : Nat)
    (qk : List Step) (offk capk : Nat) (key : List UInt8) (nk : Nat) (enc dec : List UInt32)
    (i0 : Nat) (_hi0 : i0 < 64)
    (hnk : nk = 4 ∨ nk = 6 ∨ nk = 8) (hT : TablesOK hp g) (hne : ck ≠ cb) (hcb : 11 ≤ cb)
    (hkey : readRange (mkSt [] sto fs hp g) ck qk offk (4 * nk) = some (key.map .u8))
    (hcap : 4 * nk ≤ capk) (he : enc.length = 60) (_hd : dec.length = 60)
    (hb : readPath (.arr hp) (.idx cb :: q) = some (bxValue (nk + 6) enc dec))
    (hfuel : nk ≤ fuel) :
    ∃ hp', modP (.arr hp) (.idx cb :: q) (fun _ => some (bxValue (nk + 6) (loadKeyRef nk key enc) dec))
        = some (.arr hp') ∧
      evalStmt (mkSt (expandEnv i0 nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk)) sto fs hp g)
          expLoop1 (callWith aesProg (m + 1)) fuel
        = .ok (mkSt (expandEnv nk nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk)) sto fs hp' g,
            .fallthrough) := by
  obtain ⟨st', hl, hf, hs, hfm⟩ := forCond_pure_idx
    (mkSt (expandEnv 0 nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk)) sto fs hp g)
    (.bin .lt (.var "i") (.var "nk")) expLoop1Body (callWith aesProg (m + 1)) fuel nk
    (fun j s => ∃ h, s = mkSt (expandEnv j nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk)) sto fs h g ∧
      modP (.arr hp) (.idx cb :: q) (fun _ => some (bxValue (nk + 6)
        ((List.range j).foldl (fun e i => e.set i (keyWord key i)) enc) dec)) = some (.arr h))
    (by
      intro j s hj hP
      obtain ⟨h, hs, -⟩ := hP
      subst hs
      exact condOf_of _ _ _ ((ev_i64_bin _ .lt (.var "i") (.var "nk") j nk rfl rfl
        (by simp [evalExpr, mkSt, expandEnv, List.lookup])
        (by simp [evalExpr, mkSt, expandEnv]) nofun nofun).trans
        (i64_small j (by omega) nk (by omega)).2.2.2.2.2.1))
    (by
      intro j s hj hP
      obtain ⟨h, hs, hm⟩ := hP
      subst hs
      obtain ⟨hbh, -, hc⟩ := bx_after hp h g cb q _ hcb hT hm
      obtain ⟨h', hm', hst⟩ := exp1_step m fuel j sto fs h g cb q ck qk offk capk key nk _ dec hj
        (by omega)
        ((foldl_len (fun e i => e.set i (keyWord key i)) (fun e b => by simp) _ _).trans he) hbh
        (fun e => (readRange_cell _ (mkSt [] sto fs hp g) ck qk offk (4 * nk) (hc ck hne)).trans hkey)
        hcap
      refine ⟨_, hst, h', rfl, ?_⟩
      rw [foldl_range_succ]
      exact modP_const_trans _ _ _ _ _ _ _ hm hm')
    ⟨hp, rfl, modP_self _ _ _ hb⟩ hfuel
  subst hs
  refine ⟨hf, hfm, ?_⟩
  rw [expLoop1_def]
  refine (ifElse_true_S _ _ _ (expandEnv nk nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk)) hf
    .fallthrough _ fuel rfl ?_).trans (by simp [scopeOut, expandEnv])
  refine (evalStmtList_cons _ _ _ _ _ fuel (assign_S "i" _ (.i64 (Int64.ofNat 0))
    (expandEnv 0 nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk)) _ fuel
    (rd_conv_int_lit _ 0 (by omega)) rfl (by simp [expandEnv, envSet, sameKind]))).trans ?_
  simp only [evalStmtList, hl, bind, Except.bind]

/-- **The second loop**: the schedule words `nk … 4 (nk + 7) - 1`, the loop
    left by `break` once `i` reaches `c.roundKeysSize()`. -/
theorem expLoop2_eq (m fuel : Nat) (sto : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (cb : Nat) (q : List Step) (ck : Nat)
    (qk : List Step) (offk capk : Nat) (key : List UInt8) (nk : Nat) (enc dec : List UInt32)
    (hnk : nk = 4 ∨ nk = 6 ∨ nk = 8) (hT : TablesOK hp g) (_hne : ck ≠ cb) (hcb : 11 ≤ cb)
    (_hkey : readRange (mkSt [] sto fs hp g) ck qk offk (4 * nk) = some (key.map .u8))
    (_hcap : 4 * nk ≤ capk) (he : enc.length = 60) (_hd : dec.length = 60)
    (hb : readPath (.arr hp) (.idx cb :: q) = some (bxValue (nk + 6) enc dec))
    (hfuel : 4 * (nk + 7) - nk < fuel) :
    ∃ hp', modP (.arr hp) (.idx cb :: q) (fun _ => some (bxValue (nk + 6)
          ((List.range (4 * (nk + 7) - nk)).foldl (fun e j => encStep nk e (nk + j)) enc) dec))
        = some (.arr hp') ∧
      evalStmt (mkSt (expandEnv nk nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk)) sto fs hp g)
          expLoop2 (callWith aesProg (m + 1)) fuel
        = .ok (mkSt (expandEnv (4 * (nk + 7)) nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk))
            sto fs hp' g, .fallthrough) := by
  have hN : nk + (4 * (nk + 7) - nk) = 4 * (nk + 7) := by omega
  obtain ⟨st', hl, hf, hs, hfm⟩ := forCond_break_idx
    (mkSt (expandEnv nk nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk)) sto fs hp g)
    (.boolLit true) expLoop2Body (callWith aesProg (m + 1)) fuel (4 * (nk + 7) - nk)
    (fun j s => ∃ h, s = mkSt (expandEnv (nk + j) nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk))
        sto fs h g ∧
      modP (.arr hp) (.idx cb :: q) (fun _ => some (bxValue (nk + 6)
        ((List.range j).foldl (fun e j => encStep nk e (nk + j)) enc) dec)) = some (.arr h))
    (fun s => ∃ h, s = mkSt (expandEnv (nk + (4 * (nk + 7) - nk)) nk (.hptr cb q)
        (.hslice ck qk offk (4 * nk) capk)) sto fs h g ∧
      modP (.arr hp) (.idx cb :: q) (fun _ => some (bxValue (nk + 6)
        ((List.range (4 * (nk + 7) - nk)).foldl (fun e j => encStep nk e (nk + j)) enc) dec))
        = some (.arr h))
    (fun _ s _ _ => condOf_of _ s true (by simp [evalExpr]))
    (by
      intro j s hj hP
      obtain ⟨h, hs, hm⟩ := hP
      subst hs
      obtain ⟨hbh, hTh, -⟩ := bx_after hp h g cb q _ hcb hT hm
      obtain ⟨h', hm', hst⟩ := exp2_step m fuel (nk + j) sto fs h g cb q
        (.hslice ck qk offk (4 * nk) capk) nk _ dec hTh hnk (by omega) (by omega)
        ((foldl_len (fun e j => encStep nk e (nk + j)) (fun e b => by simp [encStep]) _ _).trans he)
        hbh
      refine ⟨_, hst, h', rfl, ?_⟩
      rw [foldl_range_succ]
      exact modP_const_trans _ _ _ _ _ _ _ hm hm')
    (by
      intro s hP
      obtain ⟨h, hs, hm⟩ := hP
      subst hs
      obtain ⟨hbh, -, -⟩ := bx_after hp h g cb q _ hcb hT hm
      rw [hN]
      exact ⟨_, exp2_brk m fuel sto fs h g cb q _ nk _ dec hnk hbh, h, rfl, hm⟩)
    ⟨hp, rfl, modP_self _ _ _ hb⟩ hfuel
  subst hs
  rw [hN] at hl
  refine ⟨hf, hfm, ?_⟩
  unfold expLoop2
  refine (ifElse_true_S _ _ _ (expandEnv (4 * (nk + 7)) nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk))
    hf .fallthrough _ fuel rfl ?_).trans (by simp [scopeOut, expandEnv])
  rw [evalStmtList_loop_broke _ _ _ _ _ fuel rfl hl]
  simp only [evalStmtList]

/-- **The third loop**: the decryption schedule. -/
theorem expLoop3_eq (m fuel : Nat) (sto : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (cb : Nat) (q : List Step) (ck : Nat)
    (qk : List Step) (offk capk : Nat) (key : List UInt8) (nk : Nat) (enc dec : List UInt32)
    (i1 : Nat) (_hi1 : i1 < 64)
    (hnk : nk = 4 ∨ nk = 6 ∨ nk = 8) (hT : TablesOK hp g) (_hne : ck ≠ cb) (hcb : 11 ≤ cb)
    (_hkey : readRange (mkSt [] sto fs hp g) ck qk offk (4 * nk) = some (key.map .u8))
    (_hcap : 4 * nk ≤ capk) (he : enc.length = 60) (hd : dec.length = 60)
    (hb : readPath (.arr hp) (.idx cb :: q) = some (bxValue (nk + 6) enc dec))
    (hfuel : nk + 7 ≤ fuel) :
    ∃ hp', modP (.arr hp) (.idx cb :: q) (fun _ => some (bxValue (nk + 6) enc (expandDecRef nk enc dec)))
        = some (.arr hp') ∧
      evalStmt (mkSt (("n", .i64 (Int64.ofNat (4 * (nk + 7)))) :: ("%t7", .i64 (Int64.ofNat (4 * (nk + 7))))
          :: expandEnv i1 nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk)) sto fs hp g)
          expLoop3 (callWith aesProg (m + 1)) fuel
        = .ok (mkSt (("n", .i64 (Int64.ofNat (4 * (nk + 7)))) :: ("%t7", .i64 (Int64.ofNat (4 * (nk + 7))))
            :: expandEnv i1 nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk)) sto fs hp' g,
            .fallthrough) := by
  have hn60 : 4 * (nk + 7) ≤ 60 := by omega
  have hDl : ∀ r, ((List.range r).foldl (decGroup (4 * (nk + 7)) enc) dec).length = 60 := fun r =>
    (foldl_len (decGroup (4 * (nk + 7)) enc) (fun d r => by
      unfold decGroup
      exact foldl_len _ (fun d j => by simp) _ d) _ _).trans hd
  obtain ⟨st', hl, hf, hs, hfm⟩ := forCond_pure_idx
    (mkSt (("i", .i64 (Int64.ofNat (4 * 0))) :: ("n", .i64 (Int64.ofNat (4 * (nk + 7))))
      :: ("%t7", .i64 (Int64.ofNat (4 * (nk + 7))))
      :: expandEnv i1 nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk)) sto fs hp g)
    (.bin .lt (.var "i") (.var "n")) expLoop3Body (callWith aesProg (m + 1)) fuel (nk + 7)
    (fun r s => ∃ h, s = mkSt (("i", .i64 (Int64.ofNat (4 * r))) :: ("n", .i64 (Int64.ofNat (4 * (nk + 7))))
        :: ("%t7", .i64 (Int64.ofNat (4 * (nk + 7))))
        :: expandEnv i1 nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk)) sto fs h g ∧
      modP (.arr hp) (.idx cb :: q) (fun _ => some (bxValue (nk + 6) enc
        ((List.range r).foldl (decGroup (4 * (nk + 7)) enc) dec))) = some (.arr h))
    (by
      intro r s hr hP
      obtain ⟨h, hs, -⟩ := hP
      subst hs
      have hdec : decide (4 * r < 4 * (nk + 7)) = decide (r < nk + 7) := by
        by_cases h1 : r < nk + 7
        · rw [decide_eq_true h1, decide_eq_true (by omega)]
        · rw [decide_eq_false h1, decide_eq_false (by omega)]
      refine condOf_of _ _ _ ((ev_i64_bin _ .lt (.var "i") (.var "n") (4 * r) (4 * (nk + 7)) rfl rfl
        (by simp [evalExpr, mkSt]) (by simp [evalExpr, mkSt, List.lookup])
        nofun nofun).trans ?_)
      rw [(i64_small (4 * r) (by omega) (4 * (nk + 7)) (by omega)).2.2.2.2.2.1, hdec])
    (by
      intro r s hr hP
      obtain ⟨h, hs, hm⟩ := hP
      subst hs
      obtain ⟨hbh, hTh, -⟩ := bx_after hp h g cb q _ hcb hT hm
      obtain ⟨h', hm', hst⟩ := exp3_step (callWith aesProg (m + 1)) fuel r sto fs h g cb q
        (.hslice ck qk offk (4 * nk) capk) i1 nk enc _ hcb hTh hnk hr he (hDl r) hbh
      refine ⟨_, hst, h', rfl, ?_⟩
      rw [foldl_range_succ]
      exact modP_const_trans _ _ _ _ _ _ _ hm hm')
    ⟨hp, rfl, modP_self _ _ _ hb⟩ hfuel
  subst hs
  refine ⟨hf, hfm, ?_⟩
  unfold expLoop3
  refine (ifElse_true_S _ _ _ (("i", .i64 (Int64.ofNat (4 * (nk + 7)))) :: ("n", .i64 (Int64.ofNat (4 * (nk + 7))))
      :: ("%t7", .i64 (Int64.ofNat (4 * (nk + 7))))
      :: expandEnv i1 nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk)) hf .fallthrough _ fuel rfl ?_).trans
    (by simp [scopeOut, expandEnv])
  refine (evalStmtList_cons _ _ _ _ _ fuel (define_val_S "i" _ (.i64 (Int64.ofNat (4 * 0))) _ fuel
    (rd_conv_int_lit _ 0 (by omega)) rfl)).trans ?_
  simp only [evalStmtList, hl, bind, Except.bind]

/-! ## The function -/

/-- **`expandKeyGeneric` from any state**: the block at `(cb, q)` receives the
    encryption schedule `expandEncRef` and the decryption schedule
    `expandDecRef` of it; nothing else changes. -/
theorem expandKeyGeneric_eq (m : Nat) (st : State) (cb : Nat) (q : List Step) (ck : Nat)
    (qk : List Step) (offk capk : Nat) (key : List UInt8) (nk : Nat) (enc0 dec0 : List UInt32)
    (hT : TablesOK st.heap st.globals) (hnk : nk = 4 ∨ nk = 6 ∨ nk = 8)
    (he : enc0.length = 60) (hd : dec0.length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (bxValue (nk + 6) enc0 dec0))
    (hkey : readRange st ck qk offk (4 * nk) = some (key.map .u8)) (hcap : 4 * nk ≤ capk)
    (hne : ck ≠ cb) (hcb : 11 ≤ cb) :
    ∃ heap', modP (.arr st.heap) (.idx cb :: q) (fun _ => some (bxValue (nk + 6)
          (expandEncRef nk key enc0) (expandDecRef nk (expandEncRef nk key enc0) dec0)))
        = some (.arr heap') ∧
      invoke aesProg (callWith aesProg (m + 1)) "expandKeyGeneric"
          [.hptr cb q, .hslice ck qk offk (4 * nk) capk] st
        = .ok (none, { st with heap := heap' }) := by
  have hn60 : 4 * (nk + 7) ≤ 60 := by omega
  have hF : ∀ k, k < 64 → k < defaultLoopFuel := fun k hk => by unfold defaultLoopFuel; omega
  have hkey0 : readRange (mkSt [] st.store (st.frames ++ [st.env]) st.heap st.globals) ck qk offk (4 * nk)
      = some (key.map .u8) := (readRange_of_heap_eq _ st rfl ck qk offk (4 * nk)).trans hkey
  obtain ⟨h1, hm1, hl1⟩ := expLoop1_eq m defaultLoopFuel st.store (st.frames ++ [st.env]) st.heap
    st.globals cb q ck qk offk capk key nk enc0 dec0 0 (by omega) hnk hT hne hcb hkey0 hcap he hd hb
    (Nat.le_of_lt (hF nk (by omega)))
  obtain ⟨hb1, hT1, hc1⟩ := bx_after _ _ _ cb q _ hcb hT hm1
  have hE1 : (loadKeyRef nk key enc0).length = 60 :=
    (foldl_len (fun e i => e.set i (keyWord key i)) (fun _ _ => by simp) _ _).trans he
  obtain ⟨h2, hm2, hl2⟩ := expLoop2_eq m defaultLoopFuel st.store (st.frames ++ [st.env]) h1
    st.globals cb q ck qk offk capk key nk (loadKeyRef nk key enc0) dec0 hnk hT1 hne hcb
    ((readRange_cell _ _ ck qk offk (4 * nk) (hc1 ck hne)).trans hkey0) hcap hE1 hd hb1
    (hF _ (by omega))
  obtain ⟨hb2, hT2, hc2⟩ := bx_after _ _ _ cb q _ hcb hT1 hm2
  have hE2 : (expandEncRef nk key enc0).length = 60 :=
    (foldl_len (fun e j => encStep nk e (nk + j)) (fun _ _ => by simp [encStep]) _ _).trans hE1
  obtain ⟨h3, hm3, hl3⟩ := expLoop3_eq m defaultLoopFuel st.store (st.frames ++ [st.env]) h2
    st.globals cb q ck qk offk capk key nk (expandEncRef nk key enc0) dec0 (4 * (nk + 7)) (by omega)
    hnk hT2 hne hcb
    ((readRange_cell _ _ ck qk offk (4 * nk) ((hc2 ck hne).trans (hc1 ck hne))).trans hkey0) hcap
    hE2 hd hb2 (Nat.le_of_lt (hF _ (by omega)))
  refine ⟨h3, modP_const_trans _ _ _ _ _ _ _ (modP_const_trans _ _ _ _ _ _ _ hm1 hm2) hm3, ?_⟩
  refine invoke_S aesProg (callWith aesProg (m + 1)) "expandKeyGeneric" _
    [.hptr cb q, .hslice ck qk offk (4 * nk) capk] st none
    [("c", .hptr cb q), ("key", .hslice ck qk offk (4 * nk) capk)]
    (("n", .i64 (Int64.ofNat (4 * (nk + 7)))) :: ("%t7", .i64 (Int64.ofNat (4 * (nk + 7))))
      :: expandEnv (4 * (nk + 7)) nk (.hptr cb q) (.hslice ck qk offk (4 * nk) capk)) h3
    lookup_expandKeyGeneric expandKeyGeneric_distinct rfl ?_
  apply evalStmts_of_fallthrough
  unfold expandBody
  refine (evalStmtList_cons _ _ _ _ _ _ (call_S "checkGenericIsExpected" [] [] none st.heap _ _ rfl
    (by exact checkGeneric_call m _))).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ _ (varDecl_S "i" .int (.i64 (Int64.ofNat 0)) _ _ rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ _ (define_val_S "nk" _ (.i64 (Int64.ofNat nk)) _ _ ?_ rfl)).trans ?_
  · refine (ev_i64_litr _ .div (.len (.var "key")) (4 * nk) 4 rfl
      (evalExpr_len_hslice _ "key" ck qk offk (4 * nk) capk (by simp [mkSt, List.lookup]) (by omega))
      (by omega) nofun nofun).trans ?_
    rw [(i64_small (4 * nk) (by omega) 4 (by omega)).2.2.2.1 (by omega),
      Nat.mul_div_cancel_left nk (by omega : 0 < 4)]
  refine (evalStmtList_cons _ _ _ _ _ _ hl1).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ _ hl2).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ _ (callTo_fresh_S "%t7" "blockExpanded.roundKeysSize" _
    [.hptr cb q] (.i64 (Int64.ofNat (4 * (nk + 7)))) h2 _ _
    (by simp [evalArgs, evalExpr, mkSt, expandEnv, List.lookup])
    (by exact roundKeysSize_call m _ cb q (nk + 6) _ _ hb2 (by omega)) rfl rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ _ (define_val_S "n" (.var "%t7")
    (.i64 (Int64.ofNat (4 * (nk + 7)))) _ _ rfl rfl)).trans ?_
  refine (evalStmtList_cons _ _ _ _ _ _ hl3).trans ?_
  simp only [evalStmtList]

end Go.Gate.AesExpand
