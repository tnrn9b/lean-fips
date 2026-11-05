/-
  Gate/Sha512Block.lean — `blockGeneric` on one 128-byte block, from any
  state, is FIPS 180-4's compression of that block.

  * The message load (`load_step`, `load_loop`) is proved by rewriting with
    the statement lemmas of Compose/Slices.lean over a symbolic state: the
    block is a heap slice at any cell, path and offset (`d.x[:]` is a field
    path of the digest cell, `p[:n]` after `p = p[n:]` an offset into a
    message cell), which the kernel cannot read. Each iteration stores the
    big-endian word of eight bytes (`Spec.SHA512.be64`), and the sixteen
    iterations leave FIPS 180-4's parse of the block in `w[0..15]`
    (`loadSets_parse`).
  * The schedule and the rounds are Gate/Sha512Kernel.lean's kernel checks,
    taken at any eighty words and three or five frames by splitting the
    lists into their elements (`list80`, `frames35`, `sched_any`,
    `rounds_any`), under the program's real calls (`rotCalls_eq`).
  * `blockIter_run` is one block as the condition loop's body runs it (the
    eight working variables still bound), `blockIter_eq` the same as the
    condition loop's iteration (`condStep`, which cuts them back off): the
    hash words become `Spec.SHA512.compress` of the parsed block
    (`midRef_eq_compress`), `w` holds the block's schedule and `p` moves on
    by 128 bytes.
  * **One block**, `blockGeneric_one`: the call `blockGeneric(d, p)` on a
    128-byte heap slice, from any state with `_K` first in the globals and
    its cell first in the heap and two or four frames below the caller,
    leaves the digest cell holding the compressed words and changes nothing
    else.
-/
import GoFips140Lean.Gate.Sha512Kernel
import GoFips140Lean.Compose.LoopFold

namespace Go.Gate.Sha512Block

open Go Go.Compose Go.Phase2.SHA512 Go.Gate.Sha512Body Go.Gate.Sha512Kernel

/-- A `Digest` cell: the hash words `H`, the buffer `xs`, its fill `nx`, the
    length `len` and the output size `size`. -/
def digestValue (H : Spec.SHA512.Vars) (xs : List UInt8) (nx len size : Nat) : GoValue :=
  .strct [ ("h", .arr [.u64 H.a, .u64 H.b, .u64 H.c, .u64 H.d, .u64 H.e, .u64 H.f, .u64 H.g,
                       .u64 H.h])
         , ("x", .arr (xs.map .u8)), ("nx", .i64 (Int64.ofNat nx)), ("len", .u64 (UInt64.ofNat len))
         , ("size", .i64 (Int64.ofNat size)) ]

/-! ## Tests -/

/-- A buffer of 128 distinct-looking bytes. -/
def tBuf : List UInt8 := (List.range 128).map fun i => UInt8.ofNat (7 * i + 3)

/-- A message cell of 202 bytes. -/
def tMsg : List UInt8 := (List.range 202).map fun i => UInt8.ofNat (11 * i + 5)

/-- The heap behind `_K`'s cell: a digest (cell 1) and a message (cell 2). -/
def tHeap : List GoValue := [digestValue tv tBuf 0 0 64, .arr (tMsg.map .u8)]

/-- The block-loop state with the slice `pv`. -/
def tLoadSt (pv : GoValue) (ws : List UInt64) : State :=
  blockSt (envH tv.a tv.b tv.c tv.d tv.e tv.f tv.g tv.h ws (.hptr 1 []) pv)
    ⟨fun _ => #[]⟩ (tFrames 3) tHeap [("z", 3)]

-- The load loop on a block inside the digest cell (`d.x[:]`).
#guard sameRes
  (evalStmt (tLoadSt (.hslice 1 [.fld "x"] 0 128 128) tw) loadStmt (callWith sha512Prog 3) 7)
  (.ok (tLoadSt (.hslice 1 [.fld "x"] 0 128 128) (Spec.SHA512.parseBlock tBuf ++ tw.drop 16),
    .fallthrough))
-- The load loop on a block at offset 37 of a 202-byte message cell.
#guard sameRes
  (evalStmt (tLoadSt (.hslice 2 [] 37 128 165) tw) loadStmt (callWith sha512Prog 3) 7)
  (.ok (tLoadSt (.hslice 2 [] 37 128 165)
      (Spec.SHA512.parseBlock ((tMsg.drop 37).take 128) ++ tw.drop 16), .fallthrough))

/-- "abc", padded by FIPS 180-4 §5.1.2: one block. -/
def abcBlock : List UInt8 := Spec.SHA512.pad "abc".toUTF8.toList

#guard abcBlock.length == 128

/-- A caller of `blockGeneric` with `fr` frames below it, the digest at
    `iv512` in cell 1 and the padded "abc" in cell 2. -/
def abcSt (fr : List (List (String × GoValue))) : State :=
  { env := [("q", .i64 1)], store := ⟨fun _ => #[]⟩, frames := fr
  , heap := [kCell, digestValue Spec.SHA512.iv512 tBuf 5 3 64, .arr (abcBlock.map .u8)]
  , globals := [("_K", 0)] }

/-- `blockGeneric`'s outcome checked against cell 1 holding `H'`, everything
    else as before. -/
def abcOk (fr : List (List (String × GoValue))) (H' : Spec.SHA512.Vars) :
    Except GoPanic (Option GoValue × State) → Bool
  | .ok (none, st) =>
      st.env == (abcSt fr).env && st.frames == fr && st.globals == [("_K", 0)] &&
        st.heap == [kCell, digestValue H' tBuf 5 3 64, .arr (abcBlock.map .u8)]
  | _ => false

-- `blockGeneric` on the padded "abc" from SHA-512's initial value, at both
-- depths: FIPS 180-4's compression, whose bytes are SHA-512("abc").
#guard abcOk [[], []] (Spec.SHA512.compress Spec.SHA512.iv512 (Spec.SHA512.parseBlock abcBlock))
  (invoke sha512Prog (callWith sha512Prog 3) "blockGeneric" [.hptr 1 [], .hslice 2 [] 0 128 128]
    (abcSt [[], []]))
#guard abcOk [[], [], [], []]
  (Spec.SHA512.compress Spec.SHA512.iv512 (Spec.SHA512.parseBlock abcBlock))
  (invoke sha512Prog (callWith sha512Prog 3) "blockGeneric" [.hptr 1 [], .hslice 2 [] 0 128 128]
    (abcSt [[], [], [], []]))
#guard Spec.SHA512.varsBytes
    (Spec.SHA512.compress Spec.SHA512.iv512 (Spec.SHA512.parseBlock abcBlock)) ==
  Spec.SHA512.sha512 "abc".toUTF8.toList

/-! ## Expressions of the message load -/

/-- `x op t` for an `int` local `x` holding `a` and a constant `t`. -/
theorem evalExpr_i64_lit (st : State) (op : GoBinOp) (x : String) (a : Int64) (t : Nat)
    (hx : st.env.lookup x = some (.i64 a)) (ht : t < 2 ^ 63) (hs : op ≠ .shl) (hs' : op ≠ .shr) :
    evalExpr st (.bin op (.var x) (.lit t)) = binVal op (.i64 a) (.i64 (Int64.ofNat t)) := by
  cases op <;> simp_all [evalExpr, litLike, coerceLit]

/-- `l op t` for an `int` operand `l` that is not a bare constant. -/
theorem evalExpr_bin_lit (st : State) (op : GoBinOp) (l : GoExpr) (a : Int64) (t : Nat)
    (hl : evalExpr st l = some (.i64 a)) (hl' : litLike l = none) (ht : t < 2 ^ 63)
    (hs : op ≠ .shl) (hs' : op ≠ .shr) :
    evalExpr st (.bin op l (.lit t)) = binVal op (.i64 a) (.i64 (Int64.ofNat t)) := by
  cases op <;> simp_all [evalExpr, litLike, coerceLit]

/-- `x + t` for an `int` local `x` holding `n`. -/
theorem evalExpr_add_lit (st : State) (x : String) (n t : Nat)
    (hx : st.env.lookup x = some (.i64 (Int64.ofNat n))) (ht : n + t < 2 ^ 63) :
    evalExpr st (.bin .add (.var x) (.lit t)) = some (.i64 (Int64.ofNat (n + t))) := by
  rw [evalExpr_i64_lit st .add x _ t hx (by omega) nofun nofun, Int64.ofNat_add]
  rfl

/-- `x * 8` for an `int` local `x` holding `k`. -/
theorem evalExpr_mul8 (st : State) (x : String) (k : Nat)
    (hx : st.env.lookup x = some (.i64 (Int64.ofNat k))) :
    evalExpr st (.bin .mul (.var x) (.lit 8)) = some (.i64 (Int64.ofNat (8 * k))) := by
  rw [evalExpr_i64_lit st .mul x _ 8 hx (by omega) nofun nofun, Nat.mul_comm, Int64.ofNat_mul]
  rfl

/-- A conversion of an expression that is not a bare constant. -/
theorem evalExpr_conv_of (st : State) (t : GoType) (e : GoExpr) (h : litLike e = none) :
    evalExpr st (.conv t e) = (evalExpr st e).bind (convVal t) := by
  simp only [evalExpr, h]
  rfl

/-- `l | r` on two `uint64` operands that are not bare constants. -/
theorem evalExpr_or_u64 (st : State) (l r : GoExpr) (a b : UInt64)
    (hl : evalExpr st l = some (.u64 a)) (hr : evalExpr st r = some (.u64 b))
    (hl' : litLike l = none) (hr' : litLike r = none) :
    evalExpr st (.bin .or l r) = some (.u64 (a ||| b)) := by
  simp only [evalExpr, hl', hr', hl, hr]
  rfl

/-- `l << n` on a `uint64` operand and a constant count below 64. -/
theorem evalExpr_shl_u64 (st : State) (l : GoExpr) (a : UInt64) (n : Nat)
    (hl : evalExpr st l = some (.u64 a)) (hn : n < 64) :
    evalExpr st (.bin .shl l (.lit n)) = some (.u64 (a <<< UInt64.ofNat n)) := by
  simp [evalExpr, hl, natOperand, litLike, shlVal, show n < 2 ^ 64 by omega,
    show ¬ 64 ≤ n by omega]

/-- The length of what `readRange` reads is the count asked for. -/
theorem readRange_length {st : State} {c : Nat} {q : List Step} {off n : Nat}
    {vs : List GoValue} (h : readRange st c q off n = some vs) : vs.length = n := by
  obtain ⟨_, es, _, _, hl, rfl⟩ := readRange_inv h
  simp only [List.length_take, List.length_drop]
  omega

/-- `uint64(p[e])` for a heap slice `p` of bytes `bs` and an `int` index. -/
theorem evalExpr_byte (st : State) (p : String) (c : Nat) (q : List Step) (off len cap : Nat)
    (bs : List UInt8) (e : GoExpr) (j : Nat)
    (hp : st.env.lookup p = some (.hslice c q off len cap))
    (hr : readRange st c q off len = some (bs.map .u8))
    (he : evalExpr st e = some (.i64 (Int64.ofNat j))) (hj : j < len) (hj' : j < 2 ^ 63) :
    evalExpr st (.conv .uint64 (.index (.var p) e)) = some (.u64 (bs.getD j 0).toUInt64) := by
  have hbl : bs.length = len := by simpa using readRange_length hr
  rw [evalExpr_conv_of st _ _ rfl,
    evalExpr_index_hslice st p c q off len cap _ e j hp hr he hj hj', nth?_eq_getElem?]
  simp [List.getD_eq_getElem?_getD, hbl, hj, convVal, u8_to_u64]

/-- `readRange` reads the heap only. -/
theorem readRange_heap (st st' : State) (h : st.heap = st'.heap) {c : Nat} {q : List Step}
    {off n : Nat} : readRange st c q off n = readRange st' c q off n := by
  simp [readRange, readLoc, h]

/-- `setNth?` within the list is `List.set`. -/
theorem setNth?_eq_set {α : Type} : ∀ (l : List α) (i : Nat) (b : α), i < l.length →
    setNth? l i b = some (l.set i b)
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => rfl
  | x :: as, i + 1, b, h => by
      simp only [List.length_cons] at h
      simp [setNth?, setNth?_eq_set as i b (by omega)]

/-- The word the message load stores at `w[i]`: the big-endian word of
    `p[j..j+7]`. -/
def loadWord : GoExpr :=
  .bin .or
    (.bin .or
      (.bin .or
        (.bin .or
          (.bin .or
            (.bin .or
              (.bin .or
                (.bin .shl (.conv .uint64 (.index (.var "p") (.var "j"))) (.lit 56))
                (.bin .shl (.conv .uint64 (.index (.var "p") (.bin .add (.var "j") (.lit 1))))
                  (.lit 48)))
              (.bin .shl (.conv .uint64 (.index (.var "p") (.bin .add (.var "j") (.lit 2))))
                (.lit 40)))
            (.bin .shl (.conv .uint64 (.index (.var "p") (.bin .add (.var "j") (.lit 3))))
              (.lit 32)))
          (.bin .shl (.conv .uint64 (.index (.var "p") (.bin .add (.var "j") (.lit 4))))
            (.lit 24)))
        (.bin .shl (.conv .uint64 (.index (.var "p") (.bin .add (.var "j") (.lit 5))))
          (.lit 16)))
      (.bin .shl (.conv .uint64 (.index (.var "p") (.bin .add (.var "j") (.lit 6))))
        (.lit 8)))
    (.conv .uint64 (.index (.var "p") (.bin .add (.var "j") (.lit 7))))

theorem loadBody_eq :
    loadBody = [.define "j" (.bin .mul (.var "i") (.lit 8)),
      .store (.idx (.var "w") (.var "i")) loadWord] := rfl

/-- One iteration of a counted loop whose body falls through. -/
theorem loopStepC_ok (i : String) (body : List GoStmt) (calls : Calls) (fuel k : Nat)
    (stk st' : State)
    (h : evalStmtList { stk with env := (i, .i64 (Int64.ofNat k)) :: stk.env } body calls fuel
      = .ok (st', .fallthrough)) :
    loopStepC i body calls fuel k stk
      = .ok ({ st' with env := scopeOut stk.env.length st'.env }, .fallthrough) := by
  simp [loopStepC, h, bind, Except.bind]

/-- One iteration of a condition loop whose body falls through. -/
theorem condStep_ok (body : List GoStmt) (calls : Calls) (fuel : Nat) (stk st' : State)
    (h : evalStmtList stk body calls fuel = .ok (st', .fallthrough)) :
    condStep body calls fuel stk
      = .ok ({ st' with env := scopeOut stk.env.length st'.env }, .fallthrough) := by
  simp [condStep, h, bind, Except.bind]

/-! ## The message load, one iteration -/

/-- One iteration of the message load, at word `k < 16`, from any eighty
    words and a heap slice of at least 128 bytes `bs` at any cell `c`, path
    `q` and offset `off`: `w[k]` becomes the big-endian word of bytes `8 k`,
    …, `8 k + 7`; nothing else changes. -/
theorem load_step (k : Nat) (hk : k < 16) (calls : Calls) (fuel : Nat) (s : Store)
    (fs : List (List (String × GoValue))) (hp : List GoValue) (g : List (String × Nat))
    (dv : GoValue) (h0 h1 h2 h3 h4 h5 h6 h7 : UInt64) (ws : List UInt64) (hw : ws.length = 80)
    (c : Nat) (q : List Step) (off len cap : Nat) (bs : List UInt8)
    (hr : readRange (blockSt (envH h0 h1 h2 h3 h4 h5 h6 h7 ws dv (.hslice c q off len cap))
      s fs hp g) c q off len = some (bs.map .u8))
    (hl : 128 ≤ len) (hlt : len < 2 ^ 63) :
    loopStepC "i" loadBody calls fuel k
        (blockSt (envH h0 h1 h2 h3 h4 h5 h6 h7 ws dv (.hslice c q off len cap)) s fs hp g)
      = .ok (blockSt (envH h0 h1 h2 h3 h4 h5 h6 h7 (ws.set k (Spec.SHA512.be64 bs (8 * k))) dv
          (.hslice c q off len cap)) s fs hp g, .fallthrough) := by
  -- the frame inside the iteration: `i`, then `j := i * 8`
  let P : GoValue := .hslice c q off len cap
  let E := envH h0 h1 h2 h3 h4 h5 h6 h7 ws dv P
  let vi : GoValue := .i64 (Int64.ofNat k)
  let vj : GoValue := .i64 (Int64.ofNat (8 * k))
  let st1 := blockSt (("i", vi) :: E) s fs hp g
  let st2 := blockSt (("j", vj) :: ("i", vi) :: E) s fs hp g
  have hj1 : evalExpr st1 (.bin .mul (.var "i") (.lit 8)) = some vj :=
    evalExpr_mul8 st1 "i" k (by simp [st1, blockSt, vi])
  have hdef : evalStmt st1 (.define "j" (.bin .mul (.var "i") (.lit 8))) calls fuel
      = .ok (st2, .fallthrough) := define_val_eq st1 "j" _ vj calls fuel hj1 rfl
  -- the sixteen bytes `p[j + t]`
  have hp2 : st2.env.lookup "p" = some P := by simp [st2, blockSt, E, envH, List.lookup]
  have hr2 : readRange st2 c q off len = some (bs.map .u8) := by
    rw [readRange_heap st2 _ rfl]; exact hr
  have hjv : st2.env.lookup "j" = some vj := by simp [st2, blockSt]
  have hb : ∀ t, t < 8 → ∀ e, evalExpr st2 e = some (.i64 (Int64.ofNat (8 * k + t))) →
      evalExpr st2 (.conv .uint64 (.index (.var "p") e))
        = some (.u64 (bs.getD (8 * k + t) 0).toUInt64) := fun t ht e he =>
    evalExpr_byte st2 "p" c q off len cap bs e (8 * k + t) hp2 hr2 he (by omega) (by omega)
  have ha : ∀ t, t < 8 → evalExpr st2 (.bin .add (.var "j") (.lit t))
      = some (.i64 (Int64.ofNat (8 * k + t))) := fun t ht =>
    evalExpr_add_lit st2 "j" (8 * k) t hjv (by omega)
  have b0 := hb 0 (by omega) (.var "j") (by simp only [evalExpr, Nat.add_zero]; exact hjv)
  have b1 := hb 1 (by omega) _ (ha 1 (by omega))
  have b2 := hb 2 (by omega) _ (ha 2 (by omega))
  have b3 := hb 3 (by omega) _ (ha 3 (by omega))
  have b4 := hb 4 (by omega) _ (ha 4 (by omega))
  have b5 := hb 5 (by omega) _ (ha 5 (by omega))
  have b6 := hb 6 (by omega) _ (ha 6 (by omega))
  have b7 := hb 7 (by omega) _ (ha 7 (by omega))
  simp only [Nat.add_zero] at b0
  let x := Spec.SHA512.be64 bs (8 * k)
  have hv : evalExpr st2 loadWord = some (.u64 x) :=
    (evalExpr_or_u64 st2 _ _ _ _
      (evalExpr_or_u64 st2 _ _ _ _
        (evalExpr_or_u64 st2 _ _ _ _
          (evalExpr_or_u64 st2 _ _ _ _
            (evalExpr_or_u64 st2 _ _ _ _
              (evalExpr_or_u64 st2 _ _ _ _
                (evalExpr_or_u64 st2 _ _ _ _
                  (evalExpr_shl_u64 st2 _ _ 56 b0 (by omega))
                  (evalExpr_shl_u64 st2 _ _ 48 b1 (by omega)) rfl rfl)
                (evalExpr_shl_u64 st2 _ _ 40 b2 (by omega)) rfl rfl)
              (evalExpr_shl_u64 st2 _ _ 32 b3 (by omega)) rfl rfl)
            (evalExpr_shl_u64 st2 _ _ 24 b4 (by omega)) rfl rfl)
          (evalExpr_shl_u64 st2 _ _ 16 b5 (by omega)) rfl rfl)
        (evalExpr_shl_u64 st2 _ _ 8 b6 (by omega)) rfl rfl)
      b7 rfl rfl).trans rfl
  -- the store `w[i] = …` in the current frame
  let E' := envH h0 h1 h2 h3 h4 h5 h6 h7 (ws.set k x) dv P
  let st3 := blockSt (("j", vj) :: ("i", vi) :: E') s fs hp g
  have hloc : resolvePlace st2 (.idx (.var "w") (.var "i"))
      = some (.frame ⟨fs.length, "w", [.idx k]⟩) := by
    have hn := natOperand_i64 st2 (.var "i") k
      (by simp [evalExpr, st2, blockSt, List.lookup, vi]) (by omega)
    simp only [resolvePlace]
    rw [hn]
    rfl
  have hk' : k < ws.length := by omega
  have hwr : writeLoc st2 (.frame ⟨fs.length, "w", [.idx k]⟩) (.u64 x) = some st3 := by
    simp [writeLoc, writePtr, st2, st3, blockSt, E, E', envH, updVar, writePath,
      nth?_eq_getElem?, hk', setNth?_eq_set, sameKind, List.map_set]
  have hst : evalStmt st2 (.store (.idx (.var "w") (.var "i")) loadWord) calls fuel
      = .ok (st3, .fallthrough) := store_eq st2 st3 _ _ _ _ calls fuel hv rfl hloc hwr
  have hlist : evalStmtList st1 loadBody calls fuel = .ok (st3, .fallthrough) := by
    rw [loadBody_eq, evalStmtList_cons _ _ _ _ _ _ hdef, evalStmtList_cons _ _ _ _ _ _ hst]
    rfl
  have hst1 : st1 = { blockSt E s fs hp g with
      env := ("i", .i64 (Int64.ofNat k)) :: (blockSt E s fs hp g).env } := rfl
  rw [hst1] at hlist
  rw [loopStepC_ok "i" loadBody calls fuel k _ st3 hlist]
  have hsc : scopeOut (blockSt E s fs hp g).env.length st3.env = E' := by
    show scopeOut E.length (("j", vj) :: ("i", vi) :: E') = E'
    rw [show E.length = E'.length by simp [E, E', envH]]
    exact scopeOut_append [("j", vj), ("i", vi)] E'
  rw [hsc]
  rfl

/-! ## Lists of eighty words, frames of three or five -/

/-- A list of length `n + 1` is a head and a tail of length `n`. -/
theorem cons_of_length_succ {α : Type} {l : List α} {n : Nat} (h : l.length = n + 1) :
    ∃ a t, l = a :: t ∧ t.length = n := by
  cases l with
  | nil => simp at h
  | cons a t => exact ⟨a, t, rfl, by simpa using h⟩

/-- A list of eighty elements, element by element: the kernel checks take the
    words as eighty free variables. -/
theorem list80 {α : Type} (l : List α) (h : l.length = 80) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24
    w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 w39 w40 w41 w42 w43 w44 w45 w46 w47
    w48 w49 w50 w51 w52 w53 w54 w55 w56 w57 w58 w59 w60 w61 w62 w63 w64 w65 w66 w67 w68 w69 w70
    w71 w72 w73 w74 w75 w76 w77 w78 w79 : α,
      l = [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18,
      w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36,
      w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51, w52, w53, w54,
      w55, w56, w57, w58, w59, w60, w61, w62, w63, w64, w65, w66, w67, w68, w69, w70, w71, w72,
      w73, w74, w75, w76, w77, w78, w79] := by
  iterate 80
    obtain _ | ⟨_, l⟩ := l
    · simp at h
    replace h := Nat.succ.inj h
  obtain _ | ⟨_, _⟩ := l
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  · simp at h

/-- Three or five frames, frame by frame. -/
theorem frames35 {α : Type} (l : List α) (h : l.length = 3 ∨ l.length = 5) :
    (∃ f1 f2 f3, l = [f1, f2, f3]) ∨ (∃ f1 f2 f3 f4 f5, l = [f1, f2, f3, f4, f5]) := by
  match l, h with
  | [f1, f2, f3], _ => exact Or.inl ⟨f1, f2, f3, rfl⟩
  | [f1, f2, f3, f4, f5], _ => exact Or.inr ⟨f1, f2, f3, f4, f5, rfl⟩
  | [], h | [_], h | [_, _], h | [_, _, _, _], h | _ :: _ :: _ :: _ :: _ :: _ :: _, h =>
    simp at h

/-! ## The schedule and the rounds from any eighty words, at either depth -/

/-- The schedule loop from any eighty words, with three or five frames below
    `blockGeneric`'s, under the program's real calls: `sched_loop_d3` or
    `sched_loop_d5` at the words and frames taken apart. -/
theorem sched_any (m fuel : Nat) (s : Store) (fs : List (List (String × GoValue)))
    (hfs : fs.length = 3 ∨ fs.length = 5) (hp : List GoValue) (g : List (String × Nat))
    (dv pv : GoValue) (h0 h1 h2 h3 h4 h5 h6 h7 : UInt64) (ws : List UInt64)
    (hw : ws.length = 80) :
    evalStmt (blockSt (envH h0 h1 h2 h3 h4 h5 h6 h7 ws dv pv) s fs hp g) schedStmt
        (callWith sha512Prog (m + 1)) fuel
      = .ok (blockSt (envH h0 h1 h2 h3 h4 h5 h6 h7 (schedFromRef ws 64) dv pv)
          s fs hp g, .fallthrough) := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18,
    w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36,
    w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51, w52, w53, w54,
    w55, w56, w57, w58, w59, w60, w61, w62, w63, w64, w65, w66, w67, w68, w69, w70, w71, w72,
    w73, w74, w75, w76, w77, w78, w79, rfl⟩ := list80 ws hw
  rw [← rotCalls_eq]
  rcases frames35 fs hfs with ⟨f1, f2, f3, rfl⟩ | ⟨f1, f2, f3, f4, f5, rfl⟩
  · exact sched_loop_d3 m fuel s f1 f2 f3 hp g dv pv h0 h1 h2 h3 h4 h5 h6 h7 w0 w1 w2 w3 w4 w5
      w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28
      w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 w39 w40 w41 w42 w43 w44 w45 w46 w47 w48 w49 w50
      w51 w52 w53 w54 w55 w56 w57 w58 w59 w60 w61 w62 w63 w64 w65 w66 w67 w68 w69 w70 w71 w72
      w73 w74 w75 w76 w77 w78 w79
  · exact sched_loop_d5 m fuel s f1 f2 f3 f4 f5 hp g dv pv h0 h1 h2 h3 h4 h5 h6 h7 w0 w1 w2 w3
      w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27
      w28 w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 w39 w40 w41 w42 w43 w44 w45 w46 w47 w48 w49
      w50 w51 w52 w53 w54 w55 w56 w57 w58 w59 w60 w61 w62 w63 w64 w65 w66 w67 w68 w69 w70 w71
      w72 w73 w74 w75 w76 w77 w78 w79

/-- The defines, the eighty rounds and the additions from any eighty words,
    with three or five frames below `blockGeneric`'s, under the program's real
    calls: `rounds_part_d3` or `rounds_part_d5`. -/
theorem rounds_any (m fuel : Nat) (s : Store) (fs : List (List (String × GoValue)))
    (hfs : fs.length = 3 ∨ fs.length = 5) (hp : List GoValue) (g : List (String × Nat))
    (dv pv : GoValue) (h0 h1 h2 h3 h4 h5 h6 h7 : UInt64) (ws : List UInt64)
    (hw : ws.length = 80) :
    evalStmtList (blockSt (envH h0 h1 h2 h3 h4 h5 h6 h7 ws dv pv) s fs hp g) roundsPart
        (callWith sha512Prog (m + 1)) fuel
      = .ok (blockSt (envPost ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ ws dv pv)
          s fs hp g, .fallthrough) := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18,
    w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36,
    w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51, w52, w53, w54,
    w55, w56, w57, w58, w59, w60, w61, w62, w63, w64, w65, w66, w67, w68, w69, w70, w71, w72,
    w73, w74, w75, w76, w77, w78, w79, rfl⟩ := list80 ws hw
  rw [← rotCalls_eq]
  rcases frames35 fs hfs with ⟨f1, f2, f3, rfl⟩ | ⟨f1, f2, f3, f4, f5, rfl⟩
  · exact rounds_part_d3 m fuel s f1 f2 f3 hp g dv pv h0 h1 h2 h3 h4 h5 h6 h7 w0 w1 w2 w3 w4 w5
      w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28
      w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 w39 w40 w41 w42 w43 w44 w45 w46 w47 w48 w49 w50
      w51 w52 w53 w54 w55 w56 w57 w58 w59 w60 w61 w62 w63 w64 w65 w66 w67 w68 w69 w70 w71 w72
      w73 w74 w75 w76 w77 w78 w79
  · exact rounds_part_d5 m fuel s f1 f2 f3 f4 f5 hp g dv pv h0 h1 h2 h3 h4 h5 h6 h7 w0 w1 w2 w3
      w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27
      w28 w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 w39 w40 w41 w42 w43 w44 w45 w46 w47 w48 w49
      w50 w51 w52 w53 w54 w55 w56 w57 w58 w59 w60 w61 w62 w63 w64 w65 w66 w67 w68 w69 w70 w71
      w72 w73 w74 w75 w76 w77 w78 w79

/-! ## The message load as a loop -/

/-- The message load's iterations `j`, …, `j + n - 1`: word `i` set to the
    big-endian word of bytes `8 i`, …, `8 i + 7`. -/
def loadSets (bs : List UInt8) : List UInt64 → Nat → Nat → List UInt64
  | ws, _, 0 => ws
  | ws, j, n + 1 => loadSets bs (ws.set j (Spec.SHA512.be64 bs (8 * j))) (j + 1) n

/-- What the iterations `j`, …, `j + n - 1` leave at each position. -/
theorem loadSets_getElem? (bs : List UInt8) : ∀ (n : Nat) (ws : List UInt64) (j i : Nat),
    (loadSets bs ws j n)[i]? =
      if j ≤ i ∧ i < j + n ∧ i < ws.length then some (Spec.SHA512.be64 bs (8 * i)) else ws[i]?
  | 0, ws, j, i => by
      simp only [loadSets]
      rw [ite_eq_right (by omega)]
  | n + 1, ws, j, i => by
      simp only [loadSets]
      rw [loadSets_getElem? bs n, List.length_set, List.getElem?_set]
      by_cases h1 : j + 1 ≤ i ∧ i < j + 1 + n ∧ i < ws.length
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1]
        by_cases h2 : j = i
        · subst h2
          by_cases h3 : j < ws.length
          · rw [ite_eq_left rfl, ite_eq_left h3, ite_eq_left (by omega)]
          · rw [ite_eq_left rfl, ite_eq_right h3, ite_eq_right (by omega),
              List.getElem?_eq_none (by omega)]
        · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- The sixteen iterations from any eighty words: the parsed block, then the
    words the load leaves alone. -/
theorem loadSets_parse (bs : List UInt8) (ws : List UInt64) (hw : ws.length = 80) :
    loadSets bs ws 0 16 = Spec.SHA512.parseBlock bs ++ ws.drop 16 := by
  have hpl : (Spec.SHA512.parseBlock bs).length = 16 := by simp [Spec.SHA512.parseBlock]
  apply List.ext_getElem?
  intro i
  rw [loadSets_getElem?]
  by_cases hi : i < 16
  · rw [ite_eq_left (by omega), List.getElem?_append_left (by omega)]
    simp [Spec.SHA512.parseBlock, hi]
  · rw [ite_eq_right (by omega), List.getElem?_append_right (by omega), hpl, List.getElem?_drop]
    congr 1
    omega

#guard loopBoundSafe "i" (.conv .int (.lit 16)) loadBody
kernel_rfl load_safe : loopBoundSafe "i" (.conv .int (.lit 16)) loadBody = true

#guard evalExpr canonSt (.conv .int (.lit 16)) == some (.i64 (Int64.ofNat 16))
kernel_rfl load_bound : ∀ st : State,
    evalExpr st (.conv .int (.lit 16)) = some (.i64 (Int64.ofNat 16))

#guard loopBound (.i64 (Int64.ofNat 16)) == some 16
kernel_rfl load_count : loopBound (.i64 (Int64.ofNat 16)) = some 16

/-- The load loop's iterations from `j`, while they stay below sixteen. -/
theorem load_iter (calls : Calls) (fuel : Nat) (s : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (dv : GoValue) (h0 h1 h2 h3 h4 h5 h6 h7 : UInt64)
    (c : Nat) (q : List Step) (off len cap : Nat) (bs : List UInt8)
    (hr : readRange (blockSt [] s fs hp g) c q off len = some (bs.map .u8))
    (hl : 128 ≤ len) (hlt : len < 2 ^ 63) :
    ∀ (n j : Nat) (ws : List UInt64), ws.length = 80 → j + n ≤ 16 →
      iterate (loopStepC "i" loadBody calls fuel) j n
          (blockSt (envH h0 h1 h2 h3 h4 h5 h6 h7 ws dv (.hslice c q off len cap)) s fs hp g)
        = .ok (blockSt (envH h0 h1 h2 h3 h4 h5 h6 h7 (loadSets bs ws j n) dv
            (.hslice c q off len cap)) s fs hp g, .fallthrough)
  | 0, _, _, _, _ => rfl
  | n + 1, j, ws, hw, hjn => by
      have hstep := load_step j (by omega) calls fuel s fs hp g dv h0 h1 h2 h3 h4 h5 h6 h7 ws hw
        c q off len cap bs ((readRange_heap _ _ rfl).trans hr) hl hlt
      simp only [iterate, hstep, bind, Except.bind]
      exact load_iter calls fuel s fs hp g dv h0 h1 h2 h3 h4 h5 h6 h7 c q off len cap bs hr hl hlt
        n (j + 1) _ (by simp [hw]) (by omega)

/-- **The message load** from any eighty words and a heap slice of at least
    128 bytes `bs` at any cell, path and offset: words 0 to 15 are FIPS
    180-4's parse of the block, words 16 to 79 are left as they were. -/
theorem load_loop (calls : Calls) (fuel : Nat) (s : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (dv : GoValue) (h0 h1 h2 h3 h4 h5 h6 h7 : UInt64)
    (ws : List UInt64) (hw : ws.length = 80) (c : Nat) (q : List Step) (off len cap : Nat)
    (bs : List UInt8)
    (hr : readRange (blockSt (envH h0 h1 h2 h3 h4 h5 h6 h7 ws dv (.hslice c q off len cap))
      s fs hp g) c q off len = some (bs.map .u8))
    (hl : 128 ≤ len) (hlt : len < 2 ^ 63) :
    evalStmt (blockSt (envH h0 h1 h2 h3 h4 h5 h6 h7 ws dv (.hslice c q off len cap)) s fs hp g)
        loadStmt calls fuel
      = .ok (blockSt (envH h0 h1 h2 h3 h4 h5 h6 h7 (Spec.SHA512.parseBlock bs ++ ws.drop 16) dv
          (.hslice c q off len cap)) s fs hp g, .fallthrough) := by
  rw [show loadStmt = .forCount "i" (.conv .int (.lit 16)) loadBody from rfl,
    forCount_iterate_calls _ "i" _ loadBody calls fuel _ 16 load_safe (load_bound _) load_count,
    load_iter calls fuel s fs hp g dv h0 h1 h2 h3 h4 h5 h6 h7 c q off len cap bs
      ((readRange_heap _ _ rfl).trans hr) hl hlt 16 0 ws hw (by omega),
    loadSets_parse bs ws hw]

/-! ## One block -/

/-- `p = p[128:]` on a heap slice of at least 128 bytes. -/
theorem reslice_eq (v : Spec.SHA512.Vars) (a0 a1 a2 a3 a4 a5 a6 a7 : UInt64) (ws : List UInt64)
    (dv : GoValue) (s : Store) (fs : List (List (String × GoValue))) (hp : List GoValue)
    (g : List (String × Nat)) (c : Nat) (q : List Step) (off len cap : Nat) (calls : Calls)
    (fuel : Nat) (hl : 128 ≤ len) (hcap : len ≤ cap) (hlt : len < 2 ^ 63) :
    evalStmt (blockSt (envAbc v ++ envH a0 a1 a2 a3 a4 a5 a6 a7 ws dv (.hslice c q off len cap))
        s fs hp g) resliceStmt calls fuel
      = .ok (blockSt (envAbc v ++ envH a0 a1 a2 a3 a4 a5 a6 a7 ws dv
          (.hslice c q (off + 128) (len - 128) (cap - 128))) s fs hp g, .fallthrough) := by
  have hpv : (blockSt (envAbc v ++ envH a0 a1 a2 a3 a4 a5 a6 a7 ws dv (.hslice c q off len cap))
      s fs hp g).env.lookup "p" = some (.hslice c q off len cap) := by
    simp [blockSt, envAbc, envH, List.lookup]
  have hlen := evalExpr_len_hslice _ "p" c q off len cap hpv hlt
  have hv := evalExpr_slice_hslice _ "p" c q off len cap (.lit 128) (.len (.var "p")) 128 len hpv
    (by simp [natOperand, litLike]) (natOperand_i64 _ _ len hlen hlt) hl hcap
  exact assign_eq _ "p" _ _ _ calls fuel hv rfl (by simp [blockSt, envAbc, envH, envSet, sameKind])

/-- A block body that pushes the eight working variables: run as the
    condition loop's iteration, they are cut back off. -/
theorem condStep_abc (body : List GoStmt) (calls : Calls) (fuel : Nat) (v : Spec.SHA512.Vars)
    (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : UInt64) (ws ws' : List UInt64)
    (dv pv pv' : GoValue) (s : Store) (fs : List (List (String × GoValue))) (hp : List GoValue)
    (g : List (String × Nat))
    (h : evalStmtList (blockSt (envH a0 a1 a2 a3 a4 a5 a6 a7 ws dv pv) s fs hp g) body calls fuel
      = .ok (blockSt (envAbc v ++ envH b0 b1 b2 b3 b4 b5 b6 b7 ws' dv pv') s fs hp g,
          .fallthrough)) :
    condStep body calls fuel (blockSt (envH a0 a1 a2 a3 a4 a5 a6 a7 ws dv pv) s fs hp g)
      = .ok (blockSt (envH b0 b1 b2 b3 b4 b5 b6 b7 ws' dv pv') s fs hp g, .fallthrough) := by
  rw [condStep_ok _ _ _ _ _ h]
  rfl

/-- One block as the statement list runs it: the load, the schedule, the
    defines, the rounds, the additions and the reslice, with three or five
    frames below. The eight working variables are still bound in front. -/
theorem blockIter_run (m fuel : Nat) (s : Store) (fs : List (List (String × GoValue)))
    (hfs : fs.length = 3 ∨ fs.length = 5) (hp : List GoValue) (g : List (String × Nat))
    (dv : GoValue) (h0 h1 h2 h3 h4 h5 h6 h7 : UInt64) (ws : List UInt64) (hw : ws.length = 80)
    (c : Nat) (q : List Step) (off len cap : Nat) (bs : List UInt8)
    (hr : readRange (blockSt (envH h0 h1 h2 h3 h4 h5 h6 h7 ws dv (.hslice c q off len cap))
      s fs hp g) c q off len = some (bs.map .u8))
    (hl : 128 ≤ len) (hcap : len ≤ cap) (hlt : len < 2 ^ 63) :
    evalStmtList (blockSt (envH h0 h1 h2 h3 h4 h5 h6 h7 ws dv (.hslice c q off len cap)) s fs hp g)
        blockIter (callWith sha512Prog (m + 1)) fuel
      = .ok (blockSt
          (envAbc (roundsRef Spec.SHA512.K
              (schedFromRef (Spec.SHA512.parseBlock bs ++ ws.drop 16) 64)
              ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩) ++
            envH
              (Spec.SHA512.compress ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ (Spec.SHA512.parseBlock bs)).a
              (Spec.SHA512.compress ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ (Spec.SHA512.parseBlock bs)).b
              (Spec.SHA512.compress ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ (Spec.SHA512.parseBlock bs)).c
              (Spec.SHA512.compress ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ (Spec.SHA512.parseBlock bs)).d
              (Spec.SHA512.compress ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ (Spec.SHA512.parseBlock bs)).e
              (Spec.SHA512.compress ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ (Spec.SHA512.parseBlock bs)).f
              (Spec.SHA512.compress ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ (Spec.SHA512.parseBlock bs)).g
              (Spec.SHA512.compress ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ (Spec.SHA512.parseBlock bs)).h
              (schedFromRef (Spec.SHA512.parseBlock bs ++ ws.drop 16) 64) dv
              (.hslice c q (off + 128) (len - 128) (cap - 128)))
          s fs hp g, .fallthrough) := by
  have hpl : (Spec.SHA512.parseBlock bs).length = 16 := by simp [Spec.SHA512.parseBlock]
  have hW : (Spec.SHA512.parseBlock bs ++ ws.drop 16).length = 80 := by simp [hpl, hw]
  have hSW : (schedFromRef (Spec.SHA512.parseBlock bs ++ ws.drop 16) 64).length = 80 := by
    rw [schedFromRef_length, hW]
  have hmid : addRef ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ (roundsRef Spec.SHA512.K
      (schedFromRef (Spec.SHA512.parseBlock bs ++ ws.drop 16) 64) ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩)
      = Spec.SHA512.compress ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ (Spec.SHA512.parseBlock bs) := by
    have := midRef_eq_compress ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ _ hW
    rw [List.take_left' hpl] at this
    exact this
  show evalStmtList _ (loadStmt :: schedStmt :: (roundsPart ++ [resliceStmt])) _ _ = _
  rw [evalStmtList_cons _ _ _ _ _ _ (load_loop (callWith sha512Prog (m + 1)) fuel s fs hp g dv
      h0 h1 h2 h3 h4 h5 h6 h7 ws hw c q off len cap bs hr hl hlt),
    evalStmtList_cons _ _ _ _ _ _
      (sched_any m fuel s fs hfs hp g dv _ h0 h1 h2 h3 h4 h5 h6 h7 _ hW),
    evalStmtList_append_fuel _ _ _ _ _ _
      (rounds_any m fuel s fs hfs hp g dv _ h0 h1 h2 h3 h4 h5 h6 h7 _ hSW)]
  simp only [envPost]
  rw [evalStmtList_cons _ _ _ _ _ _
      (reslice_eq _ _ _ _ _ _ _ _ _ _ _ s fs hp g c q off len cap _ fuel hl hcap hlt), hmid]
  rfl

/-- **One block**, as the condition loop runs it: from any hash words, any
    eighty words and a heap slice of at least 128 bytes at any cell, path and
    offset, with three or five frames below, the hash words become FIPS
    180-4's compression of the block, `w` holds the block's schedule and `p`
    moves on by 128 bytes; nothing else changes. -/
theorem blockIter_eq (m fuel : Nat) (s : Store) (fs : List (List (String × GoValue)))
    (hfs : fs.length = 3 ∨ fs.length = 5) (hp : List GoValue) (g : List (String × Nat))
    (dv : GoValue) (h0 h1 h2 h3 h4 h5 h6 h7 : UInt64) (ws : List UInt64) (hw : ws.length = 80)
    (c : Nat) (q : List Step) (off len cap : Nat) (bs : List UInt8)
    (hr : readRange (blockSt (envH h0 h1 h2 h3 h4 h5 h6 h7 ws dv (.hslice c q off len cap))
      s fs hp g) c q off len = some (bs.map .u8))
    (hl : 128 ≤ len) (hcap : len ≤ cap) (hlt : len < 2 ^ 63) :
    condStep blockIter (callWith sha512Prog (m + 1)) fuel
        (blockSt (envH h0 h1 h2 h3 h4 h5 h6 h7 ws dv (.hslice c q off len cap)) s fs hp g)
      = .ok (blockSt
          (envH
            (Spec.SHA512.compress ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ (Spec.SHA512.parseBlock bs)).a
            (Spec.SHA512.compress ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ (Spec.SHA512.parseBlock bs)).b
            (Spec.SHA512.compress ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ (Spec.SHA512.parseBlock bs)).c
            (Spec.SHA512.compress ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ (Spec.SHA512.parseBlock bs)).d
            (Spec.SHA512.compress ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ (Spec.SHA512.parseBlock bs)).e
            (Spec.SHA512.compress ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ (Spec.SHA512.parseBlock bs)).f
            (Spec.SHA512.compress ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ (Spec.SHA512.parseBlock bs)).g
            (Spec.SHA512.compress ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ (Spec.SHA512.parseBlock bs)).h
            (schedFromRef (Spec.SHA512.parseBlock bs ++ ws.drop 16) 64) dv
            (.hslice c q (off + 128) (len - 128) (cap - 128)))
          s fs hp g, .fallthrough) :=
  condStep_abc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s fs hp g
    (blockIter_run m fuel s fs hfs hp g dv h0 h1 h2 h3 h4 h5 h6 h7 ws hw c q off len cap bs hr hl
      hcap hlt)

/-! ## `blockGeneric` on one block -/

#guard allDistinct (blockParams.map Prod.fst) &&
  addrShadowFree (blockParams.map Prod.fst) blockGenericBody
kernel_rfl blockGeneric_distinct :
    (allDistinct (blockParams.map Prod.fst) &&
      addrShadowFree (blockParams.map Prod.fst) blockGenericBody) = true

/-- `x := dig.h[k]`, through the digest pointer `dig`. -/
theorem define_hk (e : List (String × GoValue)) (s : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (x : String) (k : Nat) (hk : k < 8) (w : UInt64)
    (cd : Nat) (H : Spec.SHA512.Vars) (xs : List UInt8) (nx len size : Nat) (calls : Calls)
    (fuel : Nat) (hdig : e.lookup "dig" = some (.hptr cd []))
    (hc : nth? (kCell :: hp) cd = some (digestValue H xs nx len size))
    (hw : nth? [GoValue.u64 H.a, .u64 H.b, .u64 H.c, .u64 H.d, .u64 H.e, .u64 H.f, .u64 H.g,
      .u64 H.h] k = some (.u64 w)) :
    evalStmt (blockSt e s fs hp g) (.define x (.load (digH k))) calls fuel
      = .ok (blockSt ((x, .u64 w) :: e) s fs hp g, .fallthrough) := by
  refine define_val_eq _ x _ (.u64 w) calls fuel ?_ rfl
  rw [digH, evalExpr_load_field_idx (blockSt e s fs hp g) "dig" "h" cd _
    [.u64 H.a, .u64 H.b, .u64 H.c, .u64 H.d, .u64 H.e, .u64 H.f, .u64 H.g, .u64 H.h] (.lit k) k
    hdig hc (by simp [List.lookup]) (by simp [natOperand, litLike]; omega)]
  exact hw

/-- `h0 := dig.h[0]`, …, `h7 := dig.h[7]`: the hash words pushed in front of
    the frame, `h7` first. -/
theorem defines_eq (e : List (String × GoValue)) (s : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) (cd : Nat) (H : Spec.SHA512.Vars)
    (xs : List UInt8) (nx len size : Nat) (rest : List GoStmt) (calls : Calls) (fuel : Nat)
    (hdig : e.lookup "dig" = some (.hptr cd []))
    (hc : nth? (kCell :: hp) cd = some (digestValue H xs nx len size)) :
    evalStmtList (blockSt e s fs hp g)
        ([ .define "h0" (.load (digH 0)), .define "h1" (.load (digH 1))
         , .define "h2" (.load (digH 2)), .define "h3" (.load (digH 3))
         , .define "h4" (.load (digH 4)), .define "h5" (.load (digH 5))
         , .define "h6" (.load (digH 6)), .define "h7" (.load (digH 7)) ] ++ rest) calls fuel
      = evalStmtList (blockSt ([ ("h7", .u64 H.h), ("h6", .u64 H.g), ("h5", .u64 H.f)
          , ("h4", .u64 H.e), ("h3", .u64 H.d), ("h2", .u64 H.c), ("h1", .u64 H.b)
          , ("h0", .u64 H.a) ] ++ e) s fs hp g) rest calls fuel := by
  simp only [List.cons_append, List.nil_append]
  rw [evalStmtList_cons _ _ _ _ _ _
      (define_hk _ s fs hp g "h0" 0 (by omega) H.a cd H xs nx len size calls fuel ?_ hc rfl),
    evalStmtList_cons _ _ _ _ _ _
      (define_hk _ s fs hp g "h1" 1 (by omega) H.b cd H xs nx len size calls fuel ?_ hc rfl),
    evalStmtList_cons _ _ _ _ _ _
      (define_hk _ s fs hp g "h2" 2 (by omega) H.c cd H xs nx len size calls fuel ?_ hc rfl),
    evalStmtList_cons _ _ _ _ _ _
      (define_hk _ s fs hp g "h3" 3 (by omega) H.d cd H xs nx len size calls fuel ?_ hc rfl),
    evalStmtList_cons _ _ _ _ _ _
      (define_hk _ s fs hp g "h4" 4 (by omega) H.e cd H xs nx len size calls fuel ?_ hc rfl),
    evalStmtList_cons _ _ _ _ _ _
      (define_hk _ s fs hp g "h5" 5 (by omega) H.f cd H xs nx len size calls fuel ?_ hc rfl),
    evalStmtList_cons _ _ _ _ _ _
      (define_hk _ s fs hp g "h6" 6 (by omega) H.g cd H xs nx len size calls fuel ?_ hc rfl),
    evalStmtList_cons _ _ _ _ _ _
      (define_hk _ s fs hp g "h7" 7 (by omega) H.h cd H xs nx len size calls fuel ?_ hc rfl)]
  all_goals simp [List.lookup, hdig]

/-- `len(p) >= 128` on a heap slice of length `n`. -/
theorem condOf_len_ge (st : State) (c : Nat) (q : List Step) (off n cap : Nat)
    (hpv : st.env.lookup "p" = some (.hslice c q off n cap)) (hn : n < 2 ^ 63) :
    condOf (.bin .ge (.len (.var "p")) (.lit 128)) st = .ok (decide (0 < n / 128)) := by
  have hlen := evalExpr_len_hslice st "p" c q off n cap hpv hn
  have hv : evalExpr st (.bin .ge (.len (.var "p")) (.lit 128))
      = some (.bool (!decide (Int64.ofNat n < Int64.ofNat 128))) := by
    rw [evalExpr_bin_lit st .ge _ _ 128 hlen rfl (by omega) nofun nofun]
    rfl
  simp only [Int64.ofNat_lt_iff_lt hn (by omega : 128 < 2 ^ 63)] at hv
  have hd : (!decide (n < 128)) = decide (0 < n / 128) := by
    by_cases h : n < 128 <;> simp [h] <;> omega
  simp [condOf, hv, hd, reqVal, bind, Except.bind]

/-- **`blockGeneric` on one block.** Called on a digest at `cd` and a heap
    slice of 128 bytes `bs` at any cell, path and offset, from any state
    with `_K` first in the globals and its cell first in the heap, and two or
    four frames below the caller's (the two depths of the hashing path):
    the digest's hash words become FIPS 180-4's compression of the block
    from them; every other cell, the buffer, the counts, the store, the
    frames, the caller's frame and the globals are as before. -/
theorem blockGeneric_one (m : Nat) (st : State) (g : List (String × Nat)) (cd c : Nat)
    (q : List Step) (off cap : Nat) (bs : List UInt8) (H : Spec.SHA512.Vars) (xs : List UInt8)
    (nx len size : Nat) (hfr : st.frames.length = 2 ∨ st.frames.length = 4)
    (hK : st.globals = ("_K", 0) :: g) (hK0 : nth? st.heap 0 = some kCell)
    (hd : nth? st.heap cd = some (digestValue H xs nx len size))
    (hb : readRange st c q off 128 = some (bs.map .u8)) (hcap : 128 ≤ cap) :
    ∃ heap', setNth? st.heap cd
        (digestValue (Spec.SHA512.compress H (Spec.SHA512.parseBlock bs)) xs nx len size)
          = some heap' ∧
      invoke sha512Prog (callWith sha512Prog (m + 1)) "blockGeneric"
          [.hptr cd [], .hslice c q off 128 cap] st
        = .ok (none, { st with heap := heap' }) := by
  obtain ⟨env0, s0, fr0, heap0, gl0⟩ := st
  simp only at hfr hK hK0 hd hb ⊢
  subst hK
  obtain ⟨hp, rfl⟩ : ∃ hp, heap0 = kCell :: hp := by
    cases heap0 with
    | nil => simp [nth?] at hK0
    | cons a hp =>
      simp only [nth?, Option.some.injEq] at hK0
      exact ⟨hp, by rw [hK0]⟩
  obtain ⟨heap', hh⟩ := setNth?_of_nth? _ cd _
    (digestValue (Spec.SHA512.compress H (Spec.SHA512.parseBlock bs)) xs nx len size) hd
  refine ⟨heap', hh, ?_⟩
  have hfs : (fr0 ++ [env0]).length = 3 ∨ (fr0 ++ [env0]).length = 5 := by
    simp only [List.length_append, List.length_singleton]
    omega
  -- the condition loop: one iteration, then `len(p) = 0`
  let zs : List UInt64 := List.replicate 80 0
  let ws' := schedFromRef (Spec.SHA512.parseBlock bs ++ zs.drop 16) 64
  let H' := Spec.SHA512.compress H (Spec.SHA512.parseBlock bs)
  let Sin := blockSt (envH H.a H.b H.c H.d H.e H.f H.g H.h zs (.hptr cd [])
    (.hslice c q off 128 cap)) s0 (fr0 ++ [env0]) hp g
  let Sout := blockSt (envH H'.a H'.b H'.c H'.d H'.e H'.f H'.g H'.h ws' (.hptr cd [])
    (.hslice c q (off + 128) (128 - 128) (cap - 128))) s0 (fr0 ++ [env0]) hp g
  have hit : condStep blockIter (callWith sha512Prog (m + 1)) defaultLoopFuel Sin
      = .ok (Sout, .fallthrough) :=
    blockIter_eq m defaultLoopFuel s0 (fr0 ++ [env0]) hfs hp g (.hptr cd []) H.a H.b H.c H.d
      H.e H.f H.g H.h zs (by simp [zs]) c q off 128 cap bs ((readRange_heap _ _ rfl).trans hb)
      (by omega) hcap (by omega)
  let μ : State → Nat := fun st =>
    match st.env.lookup "p" with
    | some (.hslice _ _ _ n _) => n / 128
    | _ => 0
  have hμin : μ Sin = 1 := by simp [μ, Sin, blockSt, envH, List.lookup]
  have hμout : μ Sout = 0 := by simp [μ, Sout, blockSt, envH, List.lookup]
  have hloop : evalStmt Sin (.forCond (.bin .ge (.len (.var "p")) (.lit 128)) blockIter)
      (callWith sha512Prog (m + 1)) defaultLoopFuel = .ok (Sout, .fallthrough) := by
    rw [forCond_pure_eq Sin _ blockIter (callWith sha512Prog (m + 1)) defaultLoopFuel
      (fun _ => Sout) μ (fun st => st = Sin ∨ st = Sout) ?_ ?_ (Or.inl rfl)
      (by rw [hμin]; unfold defaultLoopFuel; omega), hμin]
    · rfl
    · rintro st (rfl | rfl)
      · rw [condOf_len_ge _ c q off 128 cap (by simp [Sin, blockSt, envH, List.lookup])
          (by omega), hμin]
      · rw [condOf_len_ge _ c q (off + 128) (128 - 128) (cap - 128)
          (by simp [Sout, blockSt, envH, List.lookup]) (by omega), hμout]
    · rintro st (rfl | rfl) hpos
      · exact ⟨hit, Or.inr rfl, by simp only [hμin, hμout]⟩
      · rw [hμout] at hpos
        exact absurd hpos (Nat.lt_irrefl 0)
  -- the final stores `dig.h[0], … = h0, …`
  have hstore : evalStmt Sout
      (.storeN [digH 0, digH 1, digH 2, digH 3, digH 4, digH 5, digH 6, digH 7]
        [.var "h0", .var "h1", .var "h2", .var "h3", .var "h4", .var "h5", .var "h6", .var "h7"])
      (callWith sha512Prog (m + 1)) defaultLoopFuel
        = .ok ({ Sout with heap := heap' }, .fallthrough) :=
    storeN_fields_eq Sout "dig" "h" cd _ _
      [.u64 H.a, .u64 H.b, .u64 H.c, .u64 H.d, .u64 H.e, .u64 H.f, .u64 H.g, .u64 H.h]
      [.u64 H'.a, .u64 H'.b, .u64 H'.c, .u64 H'.d, .u64 H'.e, .u64 H'.f, .u64 H'.g, .u64 H'.h]
      _ heap' (callWith sha512Prog (m + 1)) defaultLoopFuel
      (by simp [Sout, blockSt, envH, List.lookup]) hd (by simp [List.lookup])
      (by simp [evalArgs, evalExpr, Sout, blockSt, envH, List.lookup]) rfl (by simp) (by simp)
      rfl rfl (by simp [setField?, H']) hh
  -- the body: `var w`, the eight defines, the loop, the stores
  have hbody : evalStmts (blockSt [("dig", .hptr cd []), ("p", .hslice c q off 128 cap)] s0
      (fr0 ++ [env0]) hp g) blockGenericBody (callWith sha512Prog (m + 1))
        = .ok ({ Sout with heap := heap' }, none) := by
    apply evalStmts_of_fallthrough
    have hw : evalStmt (blockSt [("dig", .hptr cd []), ("p", .hslice c q off 128 cap)] s0
        (fr0 ++ [env0]) hp g) (.varDecl "w" (.array 80 .uint64)) (callWith sha512Prog (m + 1))
        defaultLoopFuel
          = .ok (blockSt [("w", .arr (zs.map .u64)), ("dig", .hptr cd []),
              ("p", .hslice c q off 128 cap)] s0 (fr0 ++ [env0]) hp g, .fallthrough) :=
      varDecl_val_eq _ "w" _ _ _ _ (by simp [zeroVal, zs])
    refine (evalStmtList_cons _ _ _ _ _ _ hw).trans ?_
    refine (defines_eq _ s0 (fr0 ++ [env0]) hp g cd H xs nx len size _ _ defaultLoopFuel
      (by simp [List.lookup]) hd).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ _ hloop).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ _ hstore).trans ?_
    rfl
  exact invoke_eq sha512Prog (callWith sha512Prog (m + 1)) "blockGeneric"
    { params := blockParams, body := blockGenericBody } [.hptr cd [], .hslice c q off 128 cap]
    { env := env0, store := s0, frames := fr0, heap := kCell :: hp, globals := ("_K", 0) :: g }
    { Sout with heap := heap' } none [("dig", .hptr cd []), ("p", .hslice c q off 128 cap)]
    (by rw [lookup_blockGeneric, blockGenericFn_eq]) blockGeneric_distinct rfl hbody rfl

end Go.Gate.Sha512Block
