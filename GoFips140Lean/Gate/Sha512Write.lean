/-
  Gate/Sha512Write.lean — `Digest.Write` keeps a digest on the streaming
  model of FIPS 180-4, for every piece.

  * `Streaming a msg H xs nx len`: after the bytes `msg`, the digest's hash
    words are the compression of `msg`'s whole blocks from `a`'s initial
    value, its 128-byte buffer starts with the bytes after them, `nx`
    counts those bytes and `len` counts all of `msg`.
  * `block_many`: `block(d, p)` on a slice of whole blocks, from the frame of
    a caller one or three frames deep (`Write`'s two depths), is
    `blockGeneric_many` one frame further down.
  * `Write`'s body is split as it runs (`writeBody_eq`): the first four
    statements (`pre_eq`: `nn`, `err`, `d.len += len(p)`); the first branch,
    taken when the buffer holds bytes, in its three cases (`front_zero`: an
    empty buffer; `front_part`: `p` does not reach the buffer's end, all of
    it is buffered; `front_full`: the buffer is completed and compressed by
    `block(d, d.x[:])`); then the whole blocks left in `p` (`blocks_eq`,
    `block(d, p[:n])` with `n = len(p) &^ 127`, `andNot_int`), the rest
    buffered (`rest_pos`, `rest_zero`) and the return (`tail_eq`). Every
    statement is rewritten with the lemmas of Compose/Slices.lean over a
    symbolic state; the heap is tracked as the caller's with the digest cell
    alone replaced (`setNth?`), so the message cell is read unchanged.
  * The model by the same three cases, as list arithmetic (`stream_tail`,
    `stream_part`, `stream_full`, with `absorb_append`).
  * **`write_streaming`**: `d.Write(p)` on a digest on the streaming model
    of `msg`, with `p` a heap slice of the bytes `piece` at any cell, path
    and offset, returns `len(p)` and a nil error, changes the digest cell
    only, and leaves it on the streaming model of `msg ++ piece`.
-/
import GoFips140Lean.Gate.Sha512Block

namespace Go.Gate.Sha512Write

open Go Go.Compose Go.Phase2.SHA512 Go.Gate.Sha512Body Go.Gate.Sha512Kernel Go.Gate.Sha512Block

/-- The streaming model: after the bytes `msg`, the hash words `H` are the
    compression of `msg`'s whole blocks from `a`'s initial value, the
    128-byte buffer `xs` starts with the `msg.length % 128` bytes after
    them, `nx` is that count and `len` is `msg.length`. -/
def Streaming (a : Spec.SHA512.Alg) (msg : List UInt8) (H : Spec.SHA512.Vars) (xs : List UInt8)
    (nx len : Nat) : Prop :=
  H = Spec.SHA512.absorb a.iv (msg.take (128 * (msg.length / 128))) ∧ xs.length = 128 ∧
    xs.take (msg.length % 128) = msg.drop (128 * (msg.length / 128)) ∧
    nx = msg.length % 128 ∧ len = msg.length

/-! ## Tests -/

/-- A caller of `Write` with `fr` frames below it, the digest `dig` in
    cell 1 and the bytes `cell` in cell 2. -/
def wCaller (fr : List (List (String × GoValue))) (dig : GoValue) (cell : List UInt8) : State :=
  { env := [("q", .i64 1)], store := ⟨fun _ => #[]⟩, frames := fr
  , heap := [kCell, dig, .arr (cell.map .u8)], globals := [("_K", 0)] }

/-- `Write`'s outcome checked against the streaming model of `msg ++ piece`
    for the algorithm `a`: `len(piece)` and a nil error returned, the
    caller's frame, the frames, the globals and cells 0 and 2 unchanged, and
    cell 1 a digest whose words, buffer prefix, fill, length and size are the
    model's. -/
def writeOkA (a : Spec.SHA512.Alg) (fr : List (List (String × GoValue)))
    (cell msg piece : List UInt8) : Except GoPanic (Option GoValue × State) → Bool
  | .ok (some v, st) =>
      let M := msg ++ piece
      let k := M.length / 128
      let H := Spec.SHA512.absorb a.iv (M.take (128 * k))
      v == .strct [("%r0", .i64 (Int64.ofNat piece.length)), ("%r1", .err none)] &&
      st.env == [("q", .i64 1)] && st.frames == fr && st.globals == [("_K", 0)] &&
      match st.heap with
      | [k0, .strct [("h", hv), ("x", .arr xv), ("nx", nxv), ("len", lv), ("size", sv)], m] =>
          k0 == kCell && m == .arr (cell.map .u8) &&
          hv == .arr [.u64 H.a, .u64 H.b, .u64 H.c, .u64 H.d, .u64 H.e, .u64 H.f, .u64 H.g,
            .u64 H.h] &&
          xv.length == 128 && xv.take (M.length % 128) == (M.drop (128 * k)).map .u8 &&
          nxv == .i64 (Int64.ofNat (M.length % 128)) && lv == .u64 (UInt64.ofNat M.length) &&
          sv == .i64 (Int64.ofNat a.size)
      | _ => false
  | _ => false

/-- `writeOkA` for SHA-512. -/
def writeOk : List (List (String × GoValue)) → List UInt8 → List UInt8 → List UInt8 →
    Except GoPanic (Option GoValue × State) → Bool := writeOkA .sha512

/-- 300 message bytes. -/
def wBytes : List UInt8 := (List.range 300).map fun i => UInt8.ofNat (13 * i + 1)

/-- A fresh SHA-512 digest (`nx = 0`, nothing written). -/
def dig0 : GoValue := digestValue Spec.SHA512.iv512 tBuf 0 0 64

/-- `Write(piece)` on `dig0`, the piece the first `n` bytes of `wBytes` in
    cell 2. -/
def write0 (fr : List (List (String × GoValue))) (n : Nat) :
    Except GoPanic (Option GoValue × State) :=
  invoke sha512Prog (callWith sha512Prog 4) "Digest.Write" [.hptr 1 [], .hslice 2 [] 0 n n]
    (wCaller fr dig0 (wBytes.take n))

-- `nx = 0`: an empty piece (nothing changes but nothing breaks), three bytes
-- (buffered), one block (`nx` back to 0), one block and two bytes buffered.
#guard writeOk [] (wBytes.take 0) [] (wBytes.take 0) (write0 [] 0)
#guard writeOk [] (wBytes.take 3) [] (wBytes.take 3) (write0 [] 3)
#guard writeOk [] (wBytes.take 128) [] (wBytes.take 128) (write0 [] 128)
#guard writeOk [] (wBytes.take 130) [] (wBytes.take 130) (write0 [] 130)
-- two whole blocks, nothing left over.
#guard writeOk [] (wBytes.take 256) [] (wBytes.take 256) (write0 [] 256)
-- the same from two frames below (the `Sum` path's depth).
#guard writeOk [[], []] (wBytes.take 130) [] (wBytes.take 130) (write0 [[], []] 130)

-- a piece at offset 7 of a 300-byte cell, capacity to the cell's end.
#guard writeOk [] wBytes [] ((wBytes.drop 7).take 130)
  (invoke sha512Prog (callWith sha512Prog 4) "Digest.Write" [.hptr 1 [], .hslice 2 [] 7 130 293]
    (wCaller [] dig0 wBytes))

/-- A SHA-512 digest after the 100 bytes `wBytes.take 100`: buffered, the
    rest of its buffer left over from earlier. -/
def dig100 : GoValue :=
  digestValue Spec.SHA512.iv512 (wBytes.take 100 ++ tBuf.drop 100) 100 100 64

/-- `Write(piece)` on `dig100`, the piece the `n` bytes of `wBytes` from 100
    in cell 2. -/
def write100 (fr : List (List (String × GoValue))) (n : Nat) :
    Except GoPanic (Option GoValue × State) :=
  invoke sha512Prog (callWith sha512Prog 4) "Digest.Write" [.hptr 1 [], .hslice 2 [] 0 n n]
    (wCaller fr dig100 ((wBytes.drop 100).take n))

-- `nx = 100`: a piece short of the buffer's end, one that fills it exactly
-- (one block), and 200 bytes (fills it, one block more, 44 bytes buffered).
#guard writeOk [] ((wBytes.drop 100).take 20) (wBytes.take 100) ((wBytes.drop 100).take 20)
  (write100 [] 20)
#guard writeOk [] ((wBytes.drop 100).take 28) (wBytes.take 100) ((wBytes.drop 100).take 28)
  (write100 [] 28)
#guard writeOk [] ((wBytes.drop 100).take 200) (wBytes.take 100) ((wBytes.drop 100).take 200)
  (write100 [] 200)
#guard writeOk [[], []] ((wBytes.drop 100).take 200) (wBytes.take 100)
  ((wBytes.drop 100).take 200) (write100 [[], []] 200)
-- 156 bytes: fills the buffer, then one whole block, nothing left over.
#guard writeOk [] ((wBytes.drop 100).take 156) (wBytes.take 100) ((wBytes.drop 100).take 156)
  (write100 [] 156)
-- and 300 bytes after 100, from a longer cell: two blocks after the first.
#guard writeOk [] (wBytes ++ wBytes) (wBytes.take 100) (((wBytes ++ wBytes).drop 100).take 300)
  (invoke sha512Prog (callWith sha512Prog 4) "Digest.Write" [.hptr 1 [], .hslice 2 [] 100 300 500]
    (wCaller [] dig100 (wBytes ++ wBytes)))

/-- A SHA-384 digest after the 100 bytes `wBytes.take 100`. -/
def dig384 : GoValue :=
  digestValue Spec.SHA512.iv384 (wBytes.take 100 ++ tBuf.drop 100) 100 100 48

-- SHA-384 (size 48): 200 bytes after 100, filling the buffer, one block
-- more, 44 bytes buffered; `Write` does not look at the size.
#guard writeOkA .sha384 [] ((wBytes.drop 100).take 200) (wBytes.take 100)
  ((wBytes.drop 100).take 200)
  (invoke sha512Prog (callWith sha512Prog 4) "Digest.Write" [.hptr 1 [], .hslice 2 [] 0 200 200]
    (wCaller [] dig384 ((wBytes.drop 100).take 200)))

/-! ## `block` on whole blocks -/

/-- **`block` on many blocks**, from the frame of a caller one or three
    frames deep: `blockGeneric_many` one frame further down, through
    `block_heap`. -/
theorem block_many (m : Nat) (st : State) (g : List (String × Nat)) (cd c : Nat)
    (q : List Step) (off cap n : Nat) (bs : List UInt8) (H : Spec.SHA512.Vars) (xs : List UInt8)
    (nx len size : Nat) (hfr : st.frames.length = 1 ∨ st.frames.length = 3)
    (hK : st.globals = ("_K", 0) :: g) (hK0 : nth? st.heap 0 = some kCell)
    (hd : nth? st.heap cd = some (digestValue H xs nx len size))
    (hb : readRange st c q off (128 * n) = some (bs.map .u8)) (hcap : 128 * n ≤ cap)
    (hn : n ≤ 2 ^ 32) (hlt : 128 * n < 2 ^ 63) :
    ∃ heap', setNth? st.heap cd (digestValue (Spec.SHA512.absorb H bs) xs nx len size)
          = some heap' ∧
      invoke sha512Prog (callWith sha512Prog (m + 2)) "block"
          [.hptr cd [], .hslice c q off (128 * n) cap] st
        = .ok (none, { st with heap := heap' }) := by
  let st1 : State := { st with env := [("dig", .hptr cd []), ("p", .hslice c q off (128 * n) cap)]
                               frames := st.frames ++ [st.env] }
  obtain ⟨heap', hh, hinv⟩ := blockGeneric_many m st1 g cd c q off cap n bs H xs nx len size
    (by simp only [st1, List.length_append, List.length_singleton]; omega) hK hK0 hd
    ((readRange_heap st1 st rfl).trans hb) hcap hn hlt
  exact ⟨heap', hh, block_heap m st _ _ none heap' hinv⟩

/-! ## `Write`'s body -/

/-- The digest cell's fields. -/
def digestFields (H : Spec.SHA512.Vars) (xs : List UInt8) (nx len size : Nat) :
    List (String × GoValue) :=
  [ ("h", .arr [.u64 H.a, .u64 H.b, .u64 H.c, .u64 H.d, .u64 H.e, .u64 H.f, .u64 H.g, .u64 H.h])
  , ("x", .arr (xs.map .u8)), ("nx", .i64 (Int64.ofNat nx)), ("len", .u64 (UInt64.ofNat len))
  , ("size", .i64 (Int64.ofNat size)) ]

theorem digestValue_eq (H : Spec.SHA512.Vars) (xs : List UInt8) (nx len size : Nat) :
    digestValue H xs nx len size = .strct (digestFields H xs nx len size) := rfl

/-- `if d.nx > 0 { n := copy(d.x[d.nx:], p); d.nx += n; …; p = p[n:] }`: the
    statements of the branch. -/
def wFill : List GoStmt :=
  [ .copyTo (some (.var "%t0")) (.slice (.addr (dFld "x")) (.load (dFld "nx")) (.lit 128)) (.var "p")
  , .define "n" (.var "%t0")
  , .store (dFld "nx") (.bin .add (.load (dFld "nx")) (.var "n"))
  , .ifElse (.bin .eq (.load (dFld "nx")) (.lit 128))
      [ .call "block" [.var "d", .slice (.addr (dFld "x")) (.lit 0) (.lit 128)]
      , .store (dFld "nx") (.conv .int (.lit 0)) ]
      []
  , .assign "p" (.slice (.var "p") (.var "n") (.len (.var "p"))) ]

/-- The buffer filled up first, if it held bytes. -/
def wFront : GoStmt := .ifElse (.bin .gt (.load (dFld "nx")) (.lit 0)) wFill []

/-- The whole blocks left in `p`, compressed in place. -/
def wBlocks : GoStmt :=
  .ifElse (.bin .ge (.len (.var "p")) (.lit 128))
    [ .define "n" (.bin .andNot (.len (.var "p")) (.lit 127))
    , .call "block" [.var "d", .slice (.var "p") (.lit 0) (.var "n")]
    , .assign "p" (.slice (.var "p") (.var "n") (.len (.var "p"))) ]
    []

/-- The bytes left after them, buffered. -/
def wRest : GoStmt :=
  .ifElse (.bin .gt (.len (.var "p")) (.lit 0))
    [.copyTo (some (dFld "nx")) (.slice (.addr (dFld "x")) (.lit 0) (.lit 128)) (.var "p")]
    []

/-- `return nn, err`. -/
def wRet : GoStmt := .ret (.strctLit [("%r0", .var "nn"), ("%r1", .var "err")])

/-- `nn = len(p)` and `d.len += uint64(nn)`, after the two result
    declarations. -/
def wPre : List GoStmt :=
  [ .varDecl "nn" .int
  , .varDecl "err" .error
  , .assign "nn" (.len (.var "p"))
  , .store (dFld "len") (.bin .add (.load (dFld "len")) (.conv .uint64 (.var "nn"))) ]

theorem writeBody_eq : writeBody = wPre ++ [wFront, wBlocks, wRest, wRet] := rfl

/-- A state inside `Write` called from `st`: frame `e`, heap `hp`. -/
def wSt (st : State) (e : List (String × GoValue)) (hp : List GoValue) : State :=
  { env := e, store := st.store, frames := st.frames ++ [st.env], heap := hp, globals := st.globals }

/-- `Write`'s frame after its first statements: `err`, `nn`, `d`, `p`. -/
def wEnv (L cd : Nat) (pv : GoValue) : List (String × GoValue) :=
  [("err", .err none), ("nn", .i64 (Int64.ofNat L)), ("d", .hptr cd []), ("p", pv)]

/-- The first four statements: `nn` is `len(p)`, `err` nil, and the digest's
    `len` grows by `len(p)`. -/
theorem pre_eq (st : State) (calls : Calls) (fuel : Nat) (cd c : Nat) (q : List Step)
    (off L cap : Nat) (H : Spec.SHA512.Vars) (xs : List UInt8) (nx len size : Nat)
    (hp : List GoValue) (hL : L < 2 ^ 63)
    (hd : nth? st.heap cd = some (digestValue H xs nx len size))
    (hh : setNth? st.heap cd (digestValue H xs nx (len + L) size) = some hp)
    (rest : List GoStmt) :
    evalStmtList (wSt st [("d", .hptr cd []), ("p", .hslice c q off L cap)] st.heap)
        (wPre ++ rest) calls fuel
      = evalStmtList (wSt st (wEnv L cd (.hslice c q off L cap)) hp) rest calls fuel := by
  have h1 : evalStmtList (wSt st [("d", .hptr cd []), ("p", .hslice c q off L cap)] st.heap)
      wPre calls fuel = .ok (wSt st (wEnv L cd (.hslice c q off L cap)) hp, .fallthrough) := by
    refine (evalStmtList_cons _ _ _ _ _ _ (varDecl_val_eq _ "nn" .int (.i64 0) calls fuel rfl)).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ _
      (varDecl_val_eq _ "err" .error (.err none) calls fuel rfl)).trans ?_
    refine (evalStmtList_cons _ (wSt st (wEnv L cd (.hslice c q off L cap)) st.heap) _ _ _ _
      (assign_eq _ "nn" _ (.i64 (Int64.ofNat L)) _ calls fuel
        (evalExpr_len_hslice _ "p" c q off L cap (by simp [wSt, List.lookup]) hL) rfl
        (by simp [wSt, envSet, sameKind, wEnv]))).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ _ (store_field_eq
      (wSt st (wEnv L cd (.hslice c q off L cap)) st.heap) "d" "len" cd _
      (.u64 (UInt64.ofNat (len + L))) (.u64 (UInt64.ofNat len)) (digestFields H xs nx len size)
      (digestFields H xs nx (len + L) size) hp calls fuel (by simp [wSt, wEnv, List.lookup])
      hd ?_ rfl (by simp [digestFields, List.lookup]) rfl
      (by simp [setField?, digestFields]) hh)).trans ?_
    · simp [evalExpr, wSt, wEnv, dFld, List.lookup, readLoc, resolvePlace, Loc.push, hd,
        digestValue_eq, digestFields, readPath, litLike, convVal, binVal, applyIntOp, u64Ops,
        int_to_u64, UInt64.ofNat_add]
    · rfl
  exact evalStmtList_append_fuel _ _ _ _ _ _ h1

/-! ## The heap: one cell changed -/

theorem nth?_of_setNth? {l l' : List GoValue} {i : Nat} {b : GoValue}
    (h : setNth? l i b = some l') : nth? l' i = some b := by
  rw [nth?_setNth? l i i b l' h]; simp

theorem nth?_of_setNth?_ne {l l' : List GoValue} {i j : Nat} {b : GoValue}
    (h : setNth? l i b = some l') (hj : j ≠ i) : nth? l' j = nth? l j := by
  rw [nth?_setNth? l i j b l' h]; simp [Ne.symm hj]

theorem setNth?_trans {l l1 l2 : List GoValue} {i : Nat} {b b' : GoValue}
    (h1 : setNth? l i b = some l1) (h2 : setNth? l1 i b' = some l2) : setNth? l i b' = some l2 := by
  rw [← setNth?_setNth? l i b b' l1 h1]; exact h2

/-- `readRange` reads one cell only. -/
theorem readRange_cell {s s' : State} {c : Nat} (h : nth? s.heap c = nth? s'.heap c)
    (q : List Step) (o n : Nat) : readRange s c q o n = readRange s' c q o n := by
  simp [readRange, readLoc, h]

theorem sameKindList_u8 : ∀ (a b : List UInt8), a.length = b.length →
    sameKindList (a.map .u8) (b.map .u8) = true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: a, _ :: b, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [sameKindList, sameKind, sameKindList_u8 a b h]

/-- `vs` written into the digest's buffer from element `k`. -/
theorem writeRange_x (s : State) (cd k : Nat) (H : Spec.SHA512.Vars) (xs : List UInt8)
    (nx len size : Nat) (vs : List UInt8) (hp' : List GoValue) (hx : xs.length = 128)
    (hk : k + vs.length ≤ 128) (hc : nth? s.heap cd = some (digestValue H xs nx len size))
    (hh : setNth? s.heap cd
      (digestValue H (xs.take k ++ vs ++ xs.drop (k + vs.length)) nx len size) = some hp') :
    writeRange cd [.fld "x"] s k (vs.map .u8) = some { s with heap := hp' } := by
  refine writeRange_splice cd [.fld "x"] (vs.map .u8) s k _ (xs.map .u8) _ hp' hc
    (by simp [digestValue, readPath, List.lookup]) (by simp; omega) ?_ ?_ hh
  · rw [← List.map_drop, ← List.map_take, List.length_map]
    exact sameKindList_u8 _ _ (by simp; omega)
  · simp [modP, digestValue, List.lookup, setField?, List.map_take, List.map_drop]

/-! ## Filling the buffer -/

/-- The bytes `copy(d.x[nx:], p)` moves: up to the buffer's end. -/
def fillN (nx L : Nat) : Nat := min (128 - nx) L

/-- The buffer after `copy(d.x[nx:], p)` from the bytes `P`. -/
def fillX (xs : List UInt8) (nx : Nat) (P : List UInt8) : List UInt8 :=
  xs.take nx ++ P.take (fillN nx P.length) ++ xs.drop (nx + fillN nx P.length)

theorem lookup_d (st : State) (L cd : Nat) (pv : GoValue) (hp : List GoValue)
    (pre : List (String × GoValue)) (hpre : pre.lookup "d" = none) :
    (wSt st (pre ++ wEnv L cd pv) hp).env.lookup "d" = some (.hptr cd []) := by
  simp [wSt, wEnv, List.lookup_append, hpre, List.lookup]

/-- `n := copy(d.x[d.nx:], p); d.nx += n`: the first bytes of `p` go into the
    buffer after its `nx`, and `nx` grows by their count. -/
theorem fill3_eq (st : State) (calls : Calls) (fuel : Nat) (cd c : Nat) (q : List Step)
    (o cp : Nat) (P : List UInt8) (H : Spec.SHA512.Vars) (xs : List UInt8) (nx len size : Nat)
    (hp : List GoValue) (hx : xs.length = 128) (hnx : nx < 128) (hc : c ≠ cd)
    (hh : setNth? st.heap cd (digestValue H xs nx len size) = some hp)
    (hr : readRange st c q o P.length = some (P.map .u8)) (hL : P.length < 2 ^ 63)
    (rest : List GoStmt) :
    ∃ hp', setNth? st.heap cd (digestValue H (fillX xs nx P) (nx + fillN nx P.length) len size)
        = some hp' ∧
      evalStmtList (wSt st (wEnv P.length cd (.hslice c q o P.length cp)) hp)
          (wFill.take 3 ++ rest) calls fuel
        = evalStmtList (wSt st ([("n", .i64 (Int64.ofNat (fillN nx P.length))),
            ("%t0", .i64 (Int64.ofNat (fillN nx P.length)))] ++
            wEnv P.length cd (.hslice c q o P.length cp)) hp') rest calls fuel := by
  have hd := nth?_of_setNth? hh
  have hn1 : fillN nx P.length ≤ P.length := Nat.min_le_right _ _
  have hn2 : fillN nx P.length ≤ 128 - nx := Nat.min_le_left _ _
  have htl : (P.take (fillN nx P.length)).length = fillN nx P.length := by simp; omega
  -- after the copy
  obtain ⟨hp2, hh2⟩ := setNth?_of_nth? hp cd _ (digestValue H (fillX xs nx P) nx len size) hd
  -- after `d.nx += n`
  obtain ⟨hp3, hh3⟩ := setNth?_of_nth? hp2 cd _
    (digestValue H (fillX xs nx P) (nx + fillN nx P.length) len size) (nth?_of_setNth? hh2)
  refine ⟨hp3, setNth?_trans (setNth?_trans hh hh2) hh3, ?_⟩
  let pv : GoValue := .hslice c q o P.length cp
  have hrr : readRange (wSt st (wEnv P.length cd pv) hp) c q o
      (fillN nx P.length + (P.length - fillN nx P.length)) = some (P.map .u8) := by
    rw [readRange_cell (s' := st) (by simp [wSt, nth?_of_setNth?_ne hh hc]),
      show fillN nx P.length + (P.length - fillN nx P.length) = P.length by omega]
    exact hr
  have hcopy : evalStmt (wSt st (wEnv P.length cd pv) hp) (wFill[0]'(by simp [wFill])) calls fuel
      = .ok (wSt st ([("%t0", .i64 (Int64.ofNat (fillN nx P.length)))] ++
          wEnv P.length cd pv) hp2, .fallthrough) := by
    refine copyTo_some_eq (wSt st (wEnv P.length cd pv) hp) (wSt st (wEnv P.length cd pv) hp2) _
      (.var "%t0") (.frame ⟨(st.frames ++ [st.env]).length, "%t0", []⟩) _ _ cd [.fld "x"] nx
      (128 - nx) ((xs.map GoValue.u8).length - nx) c q o P.length cp ((P.take (fillN nx P.length)).map .u8) calls fuel rfl ?_
      (by simp [evalExpr, wSt, wEnv, pv, List.lookup]) ?_ ?_ ?_
    · refine evalExpr_slice_field _ "d" "x" cd (digestFields H xs nx len size) (xs.map .u8) _ _ nx
        128 (by simp [wSt, wEnv, List.lookup]) hd (by simp [digestFields, List.lookup]) ?_
        (by simp [natOperand, litLike]) (by omega) (by simp [hx])
      exact natOperand_i64 _ _ nx ((evalExpr_load_field _ "d" "nx" cd
        (digestFields H xs nx len size) (by simp [wSt, wEnv, List.lookup]) hd).trans
        (by simp [digestFields, List.lookup])) (by omega)
    · change readRange _ c q o (fillN nx P.length) = _
      rw [(readRange_split hrr).1, List.map_take]
    · refine writeRange_x _ cd nx H xs nx len size _ hp2 hx (by omega) hd ?_
      rw [htl]; exact hh2
    · change writeResult _ _ _ (intOfLen (fillN nx P.length)) = _
      simp only [intOfLen, show fillN nx P.length < 2 ^ 63 by omega, ite_true]
      exact writeResult_fresh (wSt st (wEnv P.length cd pv) hp2) "%t0" _ _
        (by simp [wSt, wEnv, List.lookup]) rfl
  have hdef : evalStmt (wSt st ([("%t0", .i64 (Int64.ofNat (fillN nx P.length)))] ++
        wEnv P.length cd pv) hp2) (wFill[1]'(by simp [wFill])) calls fuel
      = .ok (wSt st ([("n", .i64 (Int64.ofNat (fillN nx P.length))),
          ("%t0", .i64 (Int64.ofNat (fillN nx P.length)))] ++ wEnv P.length cd pv) hp2,
          .fallthrough) :=
    define_val_eq _ "n" (.var "%t0") _ calls fuel (by simp [evalExpr, wSt]) rfl
  have hstore : evalStmt (wSt st ([("n", .i64 (Int64.ofNat (fillN nx P.length))),
        ("%t0", .i64 (Int64.ofNat (fillN nx P.length)))] ++ wEnv P.length cd pv) hp2)
        (wFill[2]'(by simp [wFill])) calls fuel
      = .ok (wSt st ([("n", .i64 (Int64.ofNat (fillN nx P.length))),
          ("%t0", .i64 (Int64.ofNat (fillN nx P.length)))] ++ wEnv P.length cd pv) hp3,
          .fallthrough) := by
    refine store_field_eq _ "d" "nx" cd _ (.i64 (Int64.ofNat (nx + fillN nx P.length)))
      (.i64 (Int64.ofNat nx)) (digestFields H (fillX xs nx P) nx len size)
      (digestFields H (fillX xs nx P) (nx + fillN nx P.length) len size) hp3 calls fuel
      (by simp [wSt, wEnv, List.lookup]) (nth?_of_setNth? hh2) ?_ rfl
      (by simp [digestFields, List.lookup]) rfl (by simp [setField?, digestFields]) hh3
    simp [evalExpr, wSt, wEnv, dFld, List.lookup, readLoc, resolvePlace, Loc.push,
      nth?_of_setNth? hh2, digestValue_eq, digestFields, readPath, litLike, binVal, applyIntOp,
      i64Ops, Int64.ofNat_add]
  have h3 : evalStmtList (wSt st (wEnv P.length cd pv) hp) (wFill.take 3) calls fuel
      = .ok (wSt st ([("n", .i64 (Int64.ofNat (fillN nx P.length))),
          ("%t0", .i64 (Int64.ofNat (fillN nx P.length)))] ++ wEnv P.length cd pv) hp3,
          .fallthrough) := by
    refine (evalStmtList_cons _ _ _ _ _ _ hcopy).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ _ hdef).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ _ hstore).trans ?_
    rfl
  exact evalStmtList_append_fuel _ _ _ _ _ _ h3

/-! ## Comparisons of `int`s, and the call to `block` -/

theorem binVal_gt_i64 (a b : Nat) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    binVal .gt (.i64 (Int64.ofNat a)) (.i64 (Int64.ofNat b)) = some (.bool (decide (b < a))) := by
  simp [binVal, applyIntOp, i64Ops, Int64.ofNat_lt_iff_lt hb ha]

theorem binVal_ge_i64 (a b : Nat) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    binVal .ge (.i64 (Int64.ofNat a)) (.i64 (Int64.ofNat b)) = some (.bool (decide (b ≤ a))) := by
  simp only [binVal, applyIntOp, i64Ops, Int64.ofNat_lt_iff_lt ha hb, Option.some.injEq,
    GoValue.bool.injEq]
  by_cases h : b ≤ a <;> simp [h] <;> omega

theorem binVal_eq_i64 (a b : Nat) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    binVal .eq (.i64 (Int64.ofNat a)) (.i64 (Int64.ofNat b)) = some (.bool (decide (a = b))) := by
  have h : (Int64.ofNat a = Int64.ofNat b) ↔ a = b := by
    constructor
    · intro e
      have := congrArg Int64.toInt e
      rw [toInt_ofNat_of_lt a ha, toInt_ofNat_of_lt b hb] at this
      exact Int.ofNat.inj this
    · intro e; rw [e]
  simp only [binVal, applyIntOp, i64Ops, Option.some.injEq, GoValue.bool.injEq]
  by_cases e : a = b
  · subst e; simp
  · have hne : Int64.ofNat a ≠ Int64.ofNat b := fun x => e (h.mp x)
    simp [e, hne]

/-- `d.nx`, read through `d`. -/
theorem evalExpr_nx (st : State) (pre : List (String × GoValue)) (L cd : Nat) (pv : GoValue)
    (hp : List GoValue) (H : Spec.SHA512.Vars) (xs : List UInt8) (nx len size : Nat)
    (hpre : pre.lookup "d" = none) (hd : nth? hp cd = some (digestValue H xs nx len size)) :
    evalExpr (wSt st (pre ++ wEnv L cd pv) hp) (.load (dFld "nx")) = some (.i64 (Int64.ofNat nx)) :=
  (evalExpr_load_field _ "d" "nx" cd (digestFields H xs nx len size)
    (lookup_d st L cd pv hp pre hpre) hd).trans (by simp [digestFields, List.lookup])

/-- `d.nx op t` for a constant `t`. -/
theorem evalExpr_nx_cmp (st : State) (pre : List (String × GoValue)) (L cd : Nat) (pv : GoValue)
    (hp : List GoValue) (H : Spec.SHA512.Vars) (xs : List UInt8) (nx len size : Nat) (op : GoBinOp)
    (t : Nat) (hpre : pre.lookup "d" = none) (hd : nth? hp cd = some (digestValue H xs nx len size))
    (ht : t < 2 ^ 63) (hs : op ≠ .shl) (hs' : op ≠ .shr) :
    evalExpr (wSt st (pre ++ wEnv L cd pv) hp) (.bin op (.load (dFld "nx")) (.lit t))
      = binVal op (.i64 (Int64.ofNat nx)) (.i64 (Int64.ofNat t)) :=
  evalExpr_bin_lit _ op _ _ t (evalExpr_nx st pre L cd pv hp H xs nx len size hpre hd) rfl ht hs hs'

/-- The call `block(d, s)` on `n` whole blocks, from inside `Write`. -/
theorem call_block (m fuel : Nat) (S : State) (args : List GoExpr) (g : List (String × Nat))
    (cd c : Nat) (q : List Step) (off cap n : Nat) (bs : List UInt8) (H : Spec.SHA512.Vars)
    (xs : List UInt8) (nx len size : Nat) (hfr : S.frames.length = 1 ∨ S.frames.length = 3)
    (hK : S.globals = ("_K", 0) :: g) (hK0 : nth? S.heap 0 = some kCell)
    (hd : nth? S.heap cd = some (digestValue H xs nx len size))
    (ha : evalArgs S args = some [.hptr cd [], .hslice c q off (128 * n) cap])
    (hb : readRange S c q off (128 * n) = some (bs.map .u8)) (hcap : 128 * n ≤ cap)
    (hn : n ≤ 2 ^ 32) (hlt : 128 * n < 2 ^ 63) :
    ∃ heap', setNth? S.heap cd (digestValue (Spec.SHA512.absorb H bs) xs nx len size)
          = some heap' ∧
      evalStmt S (.call "block" args) (callWith sha512Prog (m + 3)) fuel
        = .ok ({ S with heap := heap' }, .fallthrough) := by
  obtain ⟨heap', hh, hi⟩ :=
    block_many m S g cd c q off cap n bs H xs nx len size hfr hK hK0 hd hb hcap hn hlt
  exact ⟨heap', hh, call_eq S _ "block" args _ none _ fuel ha hi⟩

/-! ## The first branch: the buffer filled up -/

theorem fillX_length (xs : List UInt8) (nx : Nat) (P : List UInt8) (hx : xs.length = 128)
    (hnx : nx ≤ 128) : (fillX xs nx P).length = 128 := by
  have h1 := Nat.min_le_left (128 - nx) P.length
  have h2 := Nat.min_le_right (128 - nx) P.length
  simp only [fillX, fillN, List.length_append, List.length_take, List.length_drop, hx]
  omega

/-- The frames inside `Write`. -/
theorem wSt_frames (st : State) (e : List (String × GoValue)) (hp : List GoValue)
    (hfr : st.frames.length = 0 ∨ st.frames.length = 2) :
    (wSt st e hp).frames.length = 1 ∨ (wSt st e hp).frames.length = 3 := by
  simp only [wSt, List.length_append, List.length_singleton]; omega

/-- `p = p[n:]` after the fill. -/
theorem reslice_p (st : State) (calls : Calls) (fuel : Nat) (c : Nat) (q : List Step)
    (o L cp cd k : Nat) (hp : List GoValue) (hk : k ≤ L) (hcp : L ≤ cp) (hL : L < 2 ^ 63) :
    evalStmt (wSt st ([("n", .i64 (Int64.ofNat k)), ("%t0", .i64 (Int64.ofNat k))] ++
        wEnv L cd (.hslice c q o L cp)) hp)
        (.assign "p" (.slice (.var "p") (.var "n") (.len (.var "p")))) calls fuel
      = .ok (wSt st ([("n", .i64 (Int64.ofNat k)), ("%t0", .i64 (Int64.ofNat k))] ++
        wEnv L cd (.hslice c q (o + k) (L - k) (cp - k))) hp, .fallthrough) := by
  refine assign_eq _ "p" _ (.hslice c q (o + k) (L - k) (cp - k)) _ calls fuel ?_ rfl
    (by simp [wSt, wEnv, envSet, sameKind])
  refine evalExpr_slice_hslice _ "p" c q o L cp _ _ k L (by simp [wSt, wEnv, List.lookup])
    (natOperand_i64 _ _ k (by simp [evalExpr, wSt]) (by omega))
    (natOperand_i64 _ _ L (evalExpr_len_hslice _ "p" c q o L cp
      (by simp [wSt, wEnv, List.lookup]) hL) hL) hk hcp

/-- **The buffer filled up.** With `nx > 0` and enough bytes in `p` to reach
    the buffer's end: the first `128 - nx` bytes complete the buffer, it is
    compressed (`block(d, d.x[:])`), `nx` is reset to 0 and `p` moves past
    them. -/
theorem front_full (m : Nat) (st : State) (g : List (String × Nat)) (fuel cd c : Nat)
    (q : List Step) (o cp : Nat) (P : List UInt8) (H : Spec.SHA512.Vars) (xs : List UInt8)
    (nx len size : Nat) (hp : List GoValue) (hfr : st.frames.length = 0 ∨ st.frames.length = 2)
    (hK : st.globals = ("_K", 0) :: g) (hK0 : nth? st.heap 0 = some kCell) (hcd : 0 ≠ cd)
    (hx : xs.length = 128) (hnx0 : 0 < nx) (hnx : nx < 128) (hc : c ≠ cd)
    (hh : setNth? st.heap cd (digestValue H xs nx len size) = some hp)
    (hr : readRange st c q o P.length = some (P.map .u8)) (hcp : P.length ≤ cp)
    (hL : P.length < 2 ^ 63) (hfull : 128 ≤ nx + P.length) :
    ∃ hp', setNth? st.heap cd
        (digestValue (Spec.SHA512.absorb H (fillX xs nx P)) (fillX xs nx P) 0 len size) = some hp' ∧
      evalStmt (wSt st (wEnv P.length cd (.hslice c q o P.length cp)) hp) wFront
          (callWith sha512Prog (m + 3)) fuel
        = .ok (wSt st (wEnv P.length cd
            (.hslice c q (o + (128 - nx)) (P.length - (128 - nx)) (cp - (128 - nx)))) hp',
            .fallthrough) := by
  have hn1 : fillN nx P.length = 128 - nx := by simp only [fillN]; omega
  have hX := fillX_length xs nx P hx (by omega)
  obtain ⟨hp3, hh3, hfill⟩ := fill3_eq st (callWith sha512Prog (m + 3)) fuel cd c q o cp P H xs nx
    len size hp hx hnx hc hh hr hL (wFill.drop 3)
  rw [hn1, show nx + (128 - nx) = 128 by omega] at hh3
  rw [hn1] at hfill
  have hd3 := nth?_of_setNth? hh3
  let e3 : List (String × GoValue) := [("n", .i64 (Int64.ofNat (128 - nx))),
    ("%t0", .i64 (Int64.ofNat (128 - nx)))]
  -- `block(d, d.x[:])`
  have hxs : evalExpr (wSt st (e3 ++ wEnv P.length cd (.hslice c q o P.length cp)) hp3)
      (.slice (.addr (dFld "x")) (.lit 0) (.lit 128)) = some (.hslice cd [.fld "x"] 0 128 128) := by
    have := evalExpr_slice_field (wSt st (e3 ++ wEnv P.length cd (.hslice c q o P.length cp)) hp3)
      "d" "x" cd (digestFields H (fillX xs nx P) 128 len size) ((fillX xs nx P).map .u8) (.lit 0)
      (.lit 128) 0 128 (lookup_d st _ cd _ hp3 e3 rfl) hd3 (by simp [digestFields, List.lookup])
      (by simp [natOperand, litLike]) (by simp [natOperand, litLike]) (by omega) (by simp [hX])
    simp only [List.length_map, hX, Nat.sub_zero] at this
    exact this
  obtain ⟨hp4, hh4, hblk⟩ := call_block m fuel
    (wSt st (e3 ++ wEnv P.length cd (.hslice c q o P.length cp)) hp3)
    [.var "d", .slice (.addr (dFld "x")) (.lit 0) (.lit 128)] g cd cd [.fld "x"] 0 128 1
    (fillX xs nx P) H (fillX xs nx P) 128 len size (wSt_frames st _ _ hfr) hK
    (by simp only [wSt]; rw [nth?_of_setNth?_ne hh3 hcd]; exact hK0) hd3
    (by simp only [evalArgs, hxs, Option.bind_eq_bind, Option.bind_some]
        simp [evalExpr, wSt, e3, wEnv, List.lookup])
    (by rw [readRange_eq _ cd [.fld "x"] 0 (128 * 1) _ ((fillX xs nx P).map .u8) hd3
          (by simp [digestValue, readPath, List.lookup]) (by simp [hX])]
        simp [List.take_of_length_le, hX])
    (by omega) (by omega) (by omega)
  -- `d.nx = 0`
  obtain ⟨hp5, hh5⟩ := setNth?_of_nth? hp4 cd _
    (digestValue (Spec.SHA512.absorb H (fillX xs nx P)) (fillX xs nx P) 0 len size)
    (nth?_of_setNth? hh4)
  have hz : evalStmt (wSt st (e3 ++ wEnv P.length cd (.hslice c q o P.length cp)) hp4)
      (.store (dFld "nx") (.conv .int (.lit 0))) (callWith sha512Prog (m + 3)) fuel
      = .ok (wSt st (e3 ++ wEnv P.length cd (.hslice c q o P.length cp)) hp5, .fallthrough) :=
    store_field_eq _ "d" "nx" cd _ (.i64 (Int64.ofNat 0)) (.i64 (Int64.ofNat 128))
      (digestFields (Spec.SHA512.absorb H (fillX xs nx P)) (fillX xs nx P) 128 len size)
      (digestFields (Spec.SHA512.absorb H (fillX xs nx P)) (fillX xs nx P) 0 len size) hp5 _ fuel
      (lookup_d st _ cd _ hp4 e3 rfl) (nth?_of_setNth? hh4) rfl rfl
      (by simp [digestFields, List.lookup]) rfl (by simp [setField?, digestFields]) hh5
  have hinner : evalStmt (wSt st (e3 ++ wEnv P.length cd (.hslice c q o P.length cp)) hp3)
      (wFill[3]'(by simp [wFill])) (callWith sha512Prog (m + 3)) fuel
      = .ok (wSt st (e3 ++ wEnv P.length cd (.hslice c q o P.length cp)) hp5, .fallthrough) := by
    refine (ifElse_true _ (wSt st (e3 ++ wEnv P.length cd (.hslice c q o P.length cp)) hp5) _ _ _
      .fallthrough _ fuel ?_ ?_).trans ?_
    · rw [evalExpr_nx_cmp st e3 _ cd _ hp3 _ _ 128 len size .eq 128 rfl hd3 (by omega) nofun nofun,
        binVal_eq_i64 128 128 (by omega) (by omega)]
      rfl
    · refine (evalStmtList_cons _ _ _ _ _ _ hblk).trans ?_
      refine (evalStmtList_cons _ _ _ _ _ _ hz).trans ?_
      rfl
    · simp [wSt, scopeOut]
  have hthen : evalStmtList (wSt st (wEnv P.length cd (.hslice c q o P.length cp)) hp) wFill
      (callWith sha512Prog (m + 3)) fuel
      = .ok (wSt st (e3 ++ wEnv P.length cd
          (.hslice c q (o + (128 - nx)) (P.length - (128 - nx)) (cp - (128 - nx)))) hp5,
          .fallthrough) := by
    refine (hfill.trans ?_)
    refine (evalStmtList_cons _ _ _ _ _ _ hinner).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ _
      (reslice_p st _ fuel c q o P.length cp cd (128 - nx) hp5 (by omega) hcp hL)).trans ?_
    rfl
  refine ⟨hp5, setNth?_trans (setNth?_trans hh3 hh4) hh5, ?_⟩
  refine (ifElse_true _ _ _ _ _ _ _ fuel ?_ hthen).trans ?_
  · refine (evalExpr_nx_cmp st [] _ cd _ hp _ _ nx len size .gt 0 rfl (nth?_of_setNth? hh)
      (by omega) nofun nofun).trans ?_
    rw [binVal_gt_i64 nx 0 (by omega) (by omega)]
    simp [hnx0]
  · simp [wSt, wEnv, scopeOut]

/-- **The buffer not filled.** With `nx > 0` and too few bytes in `p` to
    reach the buffer's end: all of `p` goes into the buffer after its `nx`
    bytes, `nx` grows by `len(p)` and `p` is left empty. -/
theorem front_part (st : State) (calls : Calls) (fuel cd c : Nat) (q : List Step) (o cp : Nat)
    (P : List UInt8) (H : Spec.SHA512.Vars) (xs : List UInt8) (nx len size : Nat)
    (hp : List GoValue) (hx : xs.length = 128) (hnx0 : 0 < nx) (hc : c ≠ cd)
    (hh : setNth? st.heap cd (digestValue H xs nx len size) = some hp)
    (hr : readRange st c q o P.length = some (P.map .u8)) (hcp : P.length ≤ cp)
    (hpart : nx + P.length < 128) :
    ∃ hp', setNth? st.heap cd (digestValue H (fillX xs nx P) (nx + P.length) len size)
        = some hp' ∧
      evalStmt (wSt st (wEnv P.length cd (.hslice c q o P.length cp)) hp) wFront calls fuel
        = .ok (wSt st (wEnv P.length cd (.hslice c q (o + P.length) 0 (cp - P.length))) hp',
            .fallthrough) := by
  have hn1 : fillN nx P.length = P.length := by simp only [fillN]; omega
  obtain ⟨hp3, hh3, hfill⟩ := fill3_eq st calls fuel cd c q o cp P H xs nx len size hp hx
    (by omega) hc hh hr (by omega) (wFill.drop 3)
  rw [hn1] at hh3 hfill
  have hd3 := nth?_of_setNth? hh3
  let e3 : List (String × GoValue) := [("n", .i64 (Int64.ofNat P.length)),
    ("%t0", .i64 (Int64.ofNat P.length))]
  have hinner : evalStmt (wSt st (e3 ++ wEnv P.length cd (.hslice c q o P.length cp)) hp3)
      (wFill[3]'(by simp [wFill])) calls fuel
      = .ok (wSt st (e3 ++ wEnv P.length cd (.hslice c q o P.length cp)) hp3, .fallthrough) := by
    refine (ifElse_false _ (wSt st (e3 ++ wEnv P.length cd (.hslice c q o P.length cp)) hp3) _ _ _
      .fallthrough _ fuel ?_ rfl).trans ?_
    · rw [evalExpr_nx_cmp st e3 _ cd _ hp3 _ _ _ len size .eq 128 rfl hd3 (by omega) nofun nofun,
        binVal_eq_i64 _ 128 (by omega) (by omega)]
      simp only [Option.some.injEq, GoValue.bool.injEq, decide_eq_false_iff_not]
      omega
    · simp [wSt, scopeOut]
  have hthen : evalStmtList (wSt st (wEnv P.length cd (.hslice c q o P.length cp)) hp) wFill
      calls fuel
      = .ok (wSt st (e3 ++ wEnv P.length cd
          (.hslice c q (o + P.length) (P.length - P.length) (cp - P.length))) hp3,
          .fallthrough) := by
    refine (hfill.trans ?_)
    refine (evalStmtList_cons _ _ _ _ _ _ hinner).trans ?_
    refine (evalStmtList_cons _ _ _ _ _ _
      (reslice_p st _ fuel c q o P.length cp cd P.length hp3 (Nat.le_refl _) hcp
        (by omega))).trans ?_
    rfl
  refine ⟨hp3, hh3, ?_⟩
  refine (ifElse_true _ _ _ _ _ _ _ fuel ?_ hthen).trans ?_
  · refine (evalExpr_nx_cmp st [] _ cd _ hp _ _ nx len size .gt 0 rfl (nth?_of_setNth? hh)
      (by omega) nofun nofun).trans ?_
    rw [binVal_gt_i64 nx 0 (by omega) (by omega)]
    simp [hnx0]
  · simp [wSt, wEnv, scopeOut]

/-- **An empty buffer.** With `nx = 0` the first branch is skipped. -/
theorem front_zero (st : State) (calls : Calls) (fuel cd : Nat) (L : Nat) (pv : GoValue)
    (H : Spec.SHA512.Vars) (xs : List UInt8) (len size : Nat) (hp : List GoValue)
    (hd : nth? hp cd = some (digestValue H xs 0 len size)) :
    evalStmt (wSt st (wEnv L cd pv) hp) wFront calls fuel
      = .ok (wSt st (wEnv L cd pv) hp, .fallthrough) := by
  refine (ifElse_false _ _ _ _ _ .fallthrough _ fuel ?_ rfl).trans ?_
  · refine (evalExpr_nx_cmp st [] _ cd _ hp _ _ 0 len size .gt 0 rfl hd (by omega) nofun
      nofun).trans ?_
    rw [binVal_gt_i64 0 0 (by omega) (by omega)]
    rfl
  · simp [wSt, scopeOut]

/-! ## The whole blocks, the rest, the return -/

/-- `L &&& ~~~127` on 64 bits is `L` rounded down to a multiple of 128. -/
theorem andNot127 (L : Nat) (h : L < 2 ^ 64) : L &&& 18446744073709551488 = 128 * (L / 128) := by
  have e1 : (18446744073709551488 : Nat) = (2 ^ 57 - 1) <<< 7 := rfl
  have e2 : 128 * (L / 128) = (L >>> 7) <<< 7 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  rw [e1, e2]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftRight]
  by_cases hi : 7 ≤ i
  · by_cases hj : i < 64
    · simp [hi, show i - 7 < 57 by omega, show 7 + (i - 7) = i by omega]
    · have hl : L.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))
      have hl2 : L.testBit (7 + (i - 7)) = false := by rw [show 7 + (i - 7) = i by omega]; exact hl
      simp [hl, hl2]
  · simp [hi]

/-- Go's `n &^ 127` on an `int` below `2 ^ 63`. -/
theorem andNot_int (L : Nat) (h : L < 2 ^ 63) :
    Int64.ofNat L &&& ~~~(Int64.ofNat 127) = Int64.ofNat (128 * (L / 128)) := by
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_and, Int64.toBitVec_not]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (show L < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 128 * (L / 128) < 2 ^ 64 by omega), andNot127 L (by omega)]

theorem absorb_nil (H : Spec.SHA512.Vars) : Spec.SHA512.absorb H [] = H := rfl

/-- `len(p) op t` for a constant `t`. -/
theorem evalExpr_lenp_cmp (S : State) (c : Nat) (q : List Step) (o n cp : Nat) (op : GoBinOp)
    (t : Nat) (hp : S.env.lookup "p" = some (.hslice c q o n cp)) (hn : n < 2 ^ 63)
    (ht : t < 2 ^ 63) (hs : op ≠ .shl) (hs' : op ≠ .shr) :
    evalExpr S (.bin op (.len (.var "p")) (.lit t))
      = binVal op (.i64 (Int64.ofNat n)) (.i64 (Int64.ofNat t)) :=
  evalExpr_bin_lit S op _ _ t (evalExpr_len_hslice S "p" c q o n cp hp hn) rfl ht hs hs'

/-- **The whole blocks.** `if len(p) >= 128 { n := len(p) &^ 127; block(d,
    p[:n]); p = p[n:] }`: the `len(p) / 128` whole blocks of `p` are
    compressed into the digest's words and `p` moves past them. -/
theorem blocks_eq (m : Nat) (st : State) (g : List (String × Nat)) (fuel cd c : Nat)
    (q : List Step) (o cp L : Nat) (R : List UInt8) (H : Spec.SHA512.Vars) (xs : List UInt8)
    (nx len size : Nat) (hp : List GoValue) (hfr : st.frames.length = 0 ∨ st.frames.length = 2)
    (hK : st.globals = ("_K", 0) :: g) (hK0 : nth? st.heap 0 = some kCell) (hcd : 0 ≠ cd)
    (hc : c ≠ cd) (hh : setNth? st.heap cd (digestValue H xs nx len size) = some hp)
    (hr : readRange st c q o R.length = some (R.map .u8)) (hcp : R.length ≤ cp)
    (hR : R.length ≤ 2 ^ 39) :
    ∃ hp', setNth? st.heap cd
        (digestValue (Spec.SHA512.absorb H (R.take (128 * (R.length / 128)))) xs nx len size)
        = some hp' ∧
      evalStmt (wSt st (wEnv L cd (.hslice c q o R.length cp)) hp) wBlocks
          (callWith sha512Prog (m + 3)) fuel
        = .ok (wSt st (wEnv L cd (.hslice c q (o + 128 * (R.length / 128))
            (R.length - 128 * (R.length / 128)) (cp - 128 * (R.length / 128)))) hp',
            .fallthrough) := by
  have hd := nth?_of_setNth? hh
  by_cases hk : 128 ≤ R.length
  · let k := R.length / 128
    let e1 : List (String × GoValue) := [("n", .i64 (Int64.ofNat (128 * k)))]
    have hpl : ∀ (e : List (String × GoValue)) (hq : List GoValue), e.lookup "p" = none →
        (wSt st (e ++ wEnv L cd (.hslice c q o R.length cp)) hq).env.lookup "p"
          = some (.hslice c q o R.length cp) := by
      intro e hq he
      simp [wSt, wEnv, List.lookup_append, he, List.lookup]
    -- `n := len(p) &^ 127`
    have hdef : evalStmt (wSt st (wEnv L cd (.hslice c q o R.length cp)) hp)
        (.define "n" (.bin .andNot (.len (.var "p")) (.lit 127))) (callWith sha512Prog (m + 3)) fuel
        = .ok (wSt st (e1 ++ wEnv L cd (.hslice c q o R.length cp)) hp, .fallthrough) := by
      refine define_val_eq _ "n" _ _ _ fuel ?_ rfl
      rw [evalExpr_lenp_cmp _ c q o R.length cp .andNot 127 (by simp [wSt, wEnv, List.lookup]) (by omega) (by omega)
        nofun nofun]
      simp only [binVal, applyIntOp, i64Ops]
      rw [andNot_int R.length (by omega)]
    -- `block(d, p[:n])`
    have hrr : readRange (wSt st (e1 ++ wEnv L cd (.hslice c q o R.length cp)) hp) c q o
        (128 * k + (R.length - 128 * k)) = some (R.map .u8) := by
      rw [readRange_cell (s' := st) (by simp [wSt, nth?_of_setNth?_ne hh hc]),
        show 128 * k + (R.length - 128 * k) = R.length by omega]
      exact hr
    obtain ⟨hp1, hh1, hblk⟩ := call_block m fuel
      (wSt st (e1 ++ wEnv L cd (.hslice c q o R.length cp)) hp)
      [.var "d", .slice (.var "p") (.lit 0) (.var "n")] g cd c q o cp k (R.take (128 * k)) H xs nx
      len size (wSt_frames st _ _ hfr) hK
      (by simp only [wSt]; rw [nth?_of_setNth?_ne hh hcd]; exact hK0) hd
      (by
        have hs := evalExpr_slice_hslice (wSt st (e1 ++ wEnv L cd (.hslice c q o R.length cp)) hp)
          "p" c q o R.length cp (.lit 0) (.var "n") 0 (128 * k) (hpl e1 hp rfl)
          (by simp [natOperand, litLike])
          (natOperand_i64 _ _ (128 * k) (by simp [evalExpr, wSt, e1]) (by omega))
          (by omega) (by omega)
        simp only [Nat.add_zero, Nat.sub_zero] at hs
        simp only [evalArgs, hs, Option.bind_eq_bind, Option.bind_some]
        simp [evalExpr, wSt, e1, wEnv, List.lookup])
      (by rw [(readRange_split hrr).1, List.map_take])
      (by omega) (by omega) (by omega)
    -- `p = p[n:]`
    have hres : evalStmt (wSt st (e1 ++ wEnv L cd (.hslice c q o R.length cp)) hp1)
        (.assign "p" (.slice (.var "p") (.var "n") (.len (.var "p")))) (callWith sha512Prog (m + 3))
        fuel
        = .ok (wSt st (e1 ++ wEnv L cd (.hslice c q (o + 128 * k) (R.length - 128 * k)
            (cp - 128 * k))) hp1, .fallthrough) := by
      refine assign_eq _ "p" _ (.hslice c q (o + 128 * k) (R.length - 128 * k) (cp - 128 * k)) _
        _ fuel ?_ rfl (by simp [wSt, wEnv, e1, envSet, sameKind])
      exact evalExpr_slice_hslice _ "p" c q o R.length cp _ _ (128 * k) R.length (hpl e1 hp1 rfl)
        (natOperand_i64 _ _ (128 * k) (by simp [evalExpr, wSt, e1]) (by omega))
        (natOperand_i64 _ _ R.length (evalExpr_len_hslice _ "p" c q o R.length cp
          (hpl e1 hp1 rfl) (by omega)) (by omega)) (by omega) hcp
    refine ⟨hp1, setNth?_trans hh hh1, ?_⟩
    refine (ifElse_true _ (wSt st (e1 ++ wEnv L cd (.hslice c q (o + 128 * k) (R.length - 128 * k)
      (cp - 128 * k))) hp1) _ _ _ .fallthrough _ fuel ?_ ?_).trans ?_
    · rw [evalExpr_lenp_cmp _ c q o R.length cp .ge 128 (by simp [wSt, wEnv, List.lookup]) (by omega) (by omega)
        nofun nofun, binVal_ge_i64 R.length 128 (by omega) (by omega)]
      simp [hk]
    · refine (evalStmtList_cons _ _ _ _ _ _ hdef).trans ?_
      refine (evalStmtList_cons _ _ _ _ _ _ hblk).trans ?_
      refine (evalStmtList_cons _ _ _ _ _ _ hres).trans ?_
      rfl
    · simp [wSt, wEnv, e1, scopeOut]
      exact ⟨rfl, rfl, rfl⟩
  · have hk0 : R.length / 128 = 0 := by omega
    refine ⟨hp, ?_, ?_⟩
    · rw [hk0, Nat.mul_zero, List.take_zero, absorb_nil]; exact hh
    · rw [hk0]
      simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero]
      refine (ifElse_false _ _ _ _ _ .fallthrough _ fuel ?_ rfl).trans ?_
      · rw [evalExpr_lenp_cmp _ c q o R.length cp .ge 128 (by simp [wSt, wEnv, List.lookup])
          (by omega) (by omega) nofun nofun, binVal_ge_i64 R.length 128 (by omega) (by omega)]
        simp [hk]
      · simp [wSt, scopeOut]

/-- **The rest buffered.** `if len(p) > 0 { d.nx = copy(d.x[:], p) }` with
    `0 < len(p) < 128`: the bytes of `p` start the buffer and `nx` is their
    count. -/
theorem rest_pos (st : State) (calls : Calls) (fuel cd c : Nat) (q : List Step) (o cp L : Nat)
    (Rr : List UInt8) (H : Spec.SHA512.Vars) (xs : List UInt8) (nx len size : Nat)
    (hp : List GoValue) (hx : xs.length = 128) (hc : c ≠ cd)
    (hh : setNth? st.heap cd (digestValue H xs nx len size) = some hp)
    (hr : readRange st c q o Rr.length = some (Rr.map .u8)) (hpos : 0 < Rr.length)
    (hlt : Rr.length < 128) :
    ∃ hp', setNth? st.heap cd (digestValue H (Rr ++ xs.drop Rr.length) Rr.length len size)
        = some hp' ∧
      evalStmt (wSt st (wEnv L cd (.hslice c q o Rr.length cp)) hp) wRest calls fuel
        = .ok (wSt st (wEnv L cd (.hslice c q o Rr.length cp)) hp', .fallthrough) := by
  have hd := nth?_of_setNth? hh
  let S := wSt st (wEnv L cd (.hslice c q o Rr.length cp)) hp
  obtain ⟨hp2, hh2⟩ := setNth?_of_nth? hp cd _
    (digestValue H (Rr ++ xs.drop Rr.length) nx len size) hd
  obtain ⟨hp3, hh3⟩ := setNth?_of_nth? hp2 cd _
    (digestValue H (Rr ++ xs.drop Rr.length) Rr.length len size) (nth?_of_setNth? hh2)
  have hmin : min (128 - 0) Rr.length = Rr.length := by omega
  have hcopy : evalStmt S
      (.copyTo (some (dFld "nx")) (.slice (.addr (dFld "x")) (.lit 0) (.lit 128)) (.var "p"))
      calls fuel = .ok (wSt st (wEnv L cd (.hslice c q o Rr.length cp)) hp3, .fallthrough) := by
    refine copyTo_some_eq S (wSt st (wEnv L cd (.hslice c q o Rr.length cp)) hp2) _ _
      (.heap cd [.fld "nx"]) _ _ cd [.fld "x"] 0 (128 - 0) ((xs.map GoValue.u8).length - 0) c q o
      Rr.length cp (Rr.map .u8) calls fuel
      (by simp [S, resolvePlace, evalExpr, dFld, wSt, wEnv, List.lookup, Loc.push]) ?_
      (by simp [S, evalExpr, wSt, wEnv, List.lookup]) ?_ ?_ ?_
    · exact evalExpr_slice_field S "d" "x" cd (digestFields H xs nx len size) (xs.map .u8) _ _ 0
        128 (by simp [S, wSt, wEnv, List.lookup]) hd (by simp [digestFields, List.lookup])
        (by simp [natOperand, litLike]) (by simp [natOperand, litLike]) (by omega) (by simp [hx])
    · rw [hmin, readRange_cell (s' := st) (by simp [S, wSt, nth?_of_setNth?_ne hh hc])]
      exact hr
    · refine writeRange_x S cd 0 H xs nx len size Rr hp2 hx (by omega) hd ?_
      simp only [List.take_zero, List.nil_append, Nat.zero_add]
      exact hh2
    · rw [hmin]
      simp only [intOfLen, show Rr.length < 2 ^ 63 by omega, ite_true]
      refine writeResult_loc _ _ (dFld "nx") _ _ (fun x h => by simp [dFld] at h) rfl ?_
      exact writeLoc_field _ cd (digestFields H (Rr ++ xs.drop Rr.length) nx len size)
        (digestFields H (Rr ++ xs.drop Rr.length) Rr.length len size) "nx" (.i64 (Int64.ofNat nx))
        (.i64 (Int64.ofNat Rr.length)) hp3
        (nth?_of_setNth? hh2) (by simp [digestFields, List.lookup]) rfl
        (by simp [setField?, digestFields]) hh3
  refine ⟨hp3, setNth?_trans (setNth?_trans hh hh2) hh3, ?_⟩
  refine (ifElse_true _ (wSt st (wEnv L cd (.hslice c q o Rr.length cp)) hp3) _ _ _ .fallthrough _
    fuel ?_ ?_).trans ?_
  · rw [evalExpr_lenp_cmp _ c q o Rr.length cp .gt 0 (by simp [wSt, wEnv, List.lookup])
      (by omega) (by omega) nofun nofun, binVal_gt_i64 Rr.length 0 (by omega) (by omega)]
    simp [hpos]
  · exact (evalStmtList_cons _ _ _ _ _ _ hcopy).trans rfl
  · simp [wSt, scopeOut]

/-- **Nothing left.** With `len(p) = 0` the last branch is skipped. -/
theorem rest_zero (st : State) (calls : Calls) (fuel cd c : Nat) (q : List Step) (o cp L : Nat)
    (hp : List GoValue) :
    evalStmt (wSt st (wEnv L cd (.hslice c q o 0 cp)) hp) wRest calls fuel
      = .ok (wSt st (wEnv L cd (.hslice c q o 0 cp)) hp, .fallthrough) := by
  refine (ifElse_false _ _ _ _ _ .fallthrough _ fuel ?_ rfl).trans ?_
  · rw [evalExpr_lenp_cmp _ c q o 0 cp .gt 0 (by simp [wSt, wEnv, List.lookup])
      (by omega) (by omega) nofun nofun, binVal_gt_i64 0 0 (by omega) (by omega)]
    rfl
  · simp [wSt, scopeOut]

/-- `return nn, err`. -/
theorem wRet_eq (st : State) (calls : Calls) (fuel L cd : Nat) (pv : GoValue) (hp : List GoValue) :
    evalStmt (wSt st (wEnv L cd pv) hp) wRet calls fuel
      = .ok (wSt st (wEnv L cd pv) hp,
          .returned (some (.strct [("%r0", .i64 (Int64.ofNat L)), ("%r1", .err none)]))) :=
  ret_eq _ _ _ calls fuel (by simp [evalExpr, evalFields, wSt, wEnv, List.lookup])
    (by simp [GoValue.ptrsBelow, GoValue.ptrsBelowFields])

/-- A statement that returns ends the list. -/
theorem evalStmtList_ret (st st' : State) (s : GoStmt) (rest : List GoStmt) (calls : Calls)
    (fuel : Nat) (v : Option GoValue) (h : evalStmt st s calls fuel = .ok (st', .returned v)) :
    evalStmtList st (s :: rest) calls fuel = .ok (st', .returned v) := by
  simp [evalStmtList, h, bind, Except.bind]

/-- The hash words after the whole blocks of `R`. -/
def tailH (H : Spec.SHA512.Vars) (R : List UInt8) : Spec.SHA512.Vars :=
  Spec.SHA512.absorb H (R.take (128 * (R.length / 128)))

/-- The buffer after the bytes `R`: unchanged if `R` is whole blocks, else
    the bytes after them, then what the buffer held after those. -/
def tailX (xs R : List UInt8) : List UInt8 :=
  if R.length % 128 = 0 then xs
  else R.drop (128 * (R.length / 128)) ++ xs.drop (R.length % 128)

/-- The fill after the bytes `R`: unchanged if `R` is whole blocks, else the
    count of the bytes after them. -/
def tailN (nx : Nat) (R : List UInt8) : Nat :=
  if R.length % 128 = 0 then nx else R.length % 128

/-- **The last three statements**, with `p` the bytes `R`: the whole blocks
    of `R` compressed, the rest buffered, `nn, err` returned. -/
theorem tail_eq (m : Nat) (st : State) (g : List (String × Nat)) (fuel cd c : Nat)
    (q : List Step) (o cp L : Nat) (R : List UInt8) (H : Spec.SHA512.Vars) (xs : List UInt8)
    (nx len size : Nat) (hp : List GoValue) (hfr : st.frames.length = 0 ∨ st.frames.length = 2)
    (hK : st.globals = ("_K", 0) :: g) (hK0 : nth? st.heap 0 = some kCell) (hcd : 0 ≠ cd)
    (hc : c ≠ cd) (hx : xs.length = 128)
    (hh : setNth? st.heap cd (digestValue H xs nx len size) = some hp)
    (hr : readRange st c q o R.length = some (R.map .u8)) (hcp : R.length ≤ cp)
    (hR : R.length ≤ 2 ^ 39) :
    ∃ hp' e', setNth? st.heap cd (digestValue (tailH H R) (tailX xs R) (tailN nx R) len size)
        = some hp' ∧
      evalStmtList (wSt st (wEnv L cd (.hslice c q o R.length cp)) hp) [wBlocks, wRest, wRet]
          (callWith sha512Prog (m + 3)) fuel
        = .ok (wSt st e' hp',
            .returned (some (.strct [("%r0", .i64 (Int64.ofNat L)), ("%r1", .err none)]))) := by
  obtain ⟨hp1, hh1, hb⟩ := blocks_eq m st g fuel cd c q o cp L R H xs nx len size hp hfr hK hK0
    hcd hc hh hr hcp hR
  obtain ⟨Rr, hRr⟩ : ∃ Rr, Rr = R.drop (128 * (R.length / 128)) := ⟨_, rfl⟩
  have hRl : Rr.length = R.length - 128 * (R.length / 128) := by rw [hRr, List.length_drop]
  have hRm : Rr.length = R.length % 128 := by rw [hRl]; omega
  have hrr : readRange st c q (o + 128 * (R.length / 128)) Rr.length = some (Rr.map .u8) := by
    have hr' : readRange st c q o (128 * (R.length / 128) + (R.length - 128 * (R.length / 128)))
        = some (R.map .u8) := by
      rw [show 128 * (R.length / 128) + (R.length - 128 * (R.length / 128)) = R.length by omega]
      exact hr
    rw [hRl, hRr, List.map_drop]
    exact (readRange_split hr').2
  rw [← hRl] at hb
  by_cases h0 : R.length % 128 = 0
  · have hz : Rr.length = 0 := by omega
    rw [hz] at hb
    refine ⟨hp1, wEnv L cd (.hslice c q (o + 128 * (R.length / 128)) 0
      (cp - 128 * (R.length / 128))), ?_, ?_⟩
    · simp only [tailH, tailX, tailN, h0, ite_true]; exact hh1
    · refine (evalStmtList_cons _ _ _ _ _ _ hb).trans ?_
      refine (evalStmtList_cons _ _ _ _ _ _ (rest_zero st _ fuel cd c q _ _ L hp1)).trans ?_
      exact evalStmtList_ret _ _ _ _ _ _ _ (wRet_eq st _ fuel L cd _ hp1)
  · obtain ⟨hp2, hh2, hrest⟩ := rest_pos st (callWith sha512Prog (m + 3)) fuel cd c q _
      (cp - 128 * (R.length / 128)) L Rr _ xs nx len size hp1 hx hc hh1 hrr (by omega) (by omega)
    refine ⟨hp2, wEnv L cd (.hslice c q (o + 128 * (R.length / 128)) Rr.length
      (cp - 128 * (R.length / 128))), ?_, ?_⟩
    · simp only [tailH, tailX, tailN, h0, ite_false]
      rw [← hRr, ← hRm]; exact hh2
    · refine (evalStmtList_cons _ _ _ _ _ _ hb).trans ?_
      refine (evalStmtList_cons _ _ _ _ _ _ hrest).trans ?_
      exact evalStmtList_ret _ _ _ _ _ _ _ (wRet_eq st _ fuel L cd _ hp2)

/-! ## The streaming model, by cases -/

/-- The fold over whole blocks then more bytes is the fold over both. -/
theorem absorb_append : ∀ (n : Nat) (H : Spec.SHA512.Vars) (A B : List UInt8),
    A.length = 128 * n →
    Spec.SHA512.absorb H (A ++ B) = Spec.SHA512.absorb (Spec.SHA512.absorb H A) B
  | 0, H, A, B, h => by
      have : A = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; rfl
  | n + 1, H, A, B, h => by
      rw [absorb_cons H (A ++ B) (by simp; omega), absorb_cons H A (by omega),
        List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
      exact absorb_append n _ (A.drop 128) B (by simp; omega)

/-- **After an empty buffer:** the model of `M` with `nx = 0`, then the bytes
    `R` through the last three statements, is the model of `M ++ R`. -/
theorem stream_tail (a : Spec.SHA512.Alg) (M : List UInt8) (H : Spec.SHA512.Vars)
    (xs : List UInt8) (lenM : Nat) (R : List UInt8) (lenF : Nat)
    (hs : Streaming a M H xs 0 lenM) (hlenF : lenF = M.length + R.length) :
    Streaming a (M ++ R) (tailH H R) (tailX xs R) (tailN 0 R) lenF := by
  obtain ⟨hH, hx, -, h0, -⟩ := hs
  have hM : M.length = 128 * (M.length / 128) := by omega
  have hq : (M ++ R).length / 128 = M.length / 128 + R.length / 128 := by
    simp only [List.length_append]; omega
  have hr : (M ++ R).length % 128 = R.length % 128 := by simp only [List.length_append]; omega
  have hdrop : (M ++ R).drop (128 * ((M ++ R).length / 128)) = R.drop (128 * (R.length / 128)) := by
    rw [hq, List.drop_append, List.drop_eq_nil_of_le (by omega)]
    simp only [List.nil_append]
    congr 1; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hq, List.take_append, List.take_of_length_le (by omega),
      show 128 * (M.length / 128 + R.length / 128) - M.length = 128 * (R.length / 128) by omega,
      absorb_append (M.length / 128) _ M _ hM, tailH, hH, List.take_of_length_le (by omega)]
  · unfold tailX
    split
    · exact hx
    · simp only [List.length_append, List.length_drop, hx]; omega
  · rw [hr, hdrop]
    unfold tailX
    split
    · rename_i h
      rw [List.drop_eq_nil_of_le (by omega), h]; rfl
    · rw [List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega)]
  · rw [hr]; unfold tailN; split <;> omega
  · simp only [List.length_append]; omega

/-- **The buffer not filled:** the model of `M` with `0 < nx`, then the bytes
    `P` with `nx + len(P) < 128`, all buffered, is the model of `M ++ P`. -/
theorem stream_part (a : Spec.SHA512.Alg) (M : List UInt8) (H : Spec.SHA512.Vars)
    (xs : List UInt8) (nx len : Nat) (P : List UInt8) (hs : Streaming a M H xs nx len)
    (hpart : nx + P.length < 128) :
    Streaming a (M ++ P) H (fillX xs nx P) (nx + P.length) (len + P.length) := by
  obtain ⟨hH, hx, htk, hnx, hlen⟩ := hs
  have hq : (M ++ P).length / 128 = M.length / 128 := by simp only [List.length_append]; omega
  have hr : (M ++ P).length % 128 = nx + P.length := by simp only [List.length_append]; omega
  have hn1 : fillN nx P.length = P.length := by simp only [fillN]; omega
  refine ⟨?_, fillX_length xs nx P hx (by omega), ?_, hr.symm, by simp [hlen]⟩
  · rw [hq, List.take_append_of_le_length (by omega)]; exact hH
  · rw [← hnx] at htk
    rw [hr, hq, List.drop_append_of_le_length (by omega), ← htk]
    have hl : (xs.take nx ++ P).length = nx + P.length := by simp; omega
    rw [fillX, hn1, List.take_of_length_le (Nat.le_refl _)]
    exact List.take_left' hl

/-- **The buffer filled:** the model of `M` with `0 < nx`, then the
    `128 - nx` bytes of `P` that complete the buffer and its compression, is
    the model of `M ++ P.take (128 - nx)` with an empty buffer. -/
theorem stream_full (a : Spec.SHA512.Alg) (M : List UInt8) (H : Spec.SHA512.Vars)
    (xs : List UInt8) (nx len : Nat) (P : List UInt8) (hs : Streaming a M H xs nx len)
    (h0 : 0 < nx) (hfull : 128 ≤ nx + P.length) :
    Streaming a (M ++ P.take (128 - nx)) (Spec.SHA512.absorb H (fillX xs nx P)) (fillX xs nx P) 0
      (len + (128 - nx)) := by
  obtain ⟨hH, hx, htk, hnx, hlen⟩ := hs
  have hn1 : fillN nx P.length = 128 - nx := by simp only [fillN]; omega
  have hX : fillX xs nx P = M.drop (128 * (M.length / 128)) ++ P.take (128 - nx) := by
    rw [← hnx] at htk
    rw [fillX, hn1, show nx + (128 - nx) = 128 by omega, List.drop_eq_nil_of_le (by omega),
      List.append_nil, htk]
  have hl : (M ++ P.take (128 - nx)).length = 128 * (M.length / 128 + 1) := by
    simp only [List.length_append, List.length_take]; omega
  refine ⟨?_, fillX_length xs nx P hx (by omega), ?_, ?_, ?_⟩
  · rw [hl, Nat.mul_div_cancel_left _ (by omega), List.take_of_length_le (by omega), hH, hX,
      ← absorb_append (M.length / 128) _ _ _ (by simp; omega), ← List.append_assoc,
      List.take_append_drop]
  · rw [hl, Nat.mul_mod_right, List.drop_eq_nil_of_le (by omega)]; rfl
  · rw [hl, Nat.mul_mod_right]
  · rw [List.length_append, List.length_take]; omega

/-! ## `Write` -/

#guard allDistinct ([("d", GoType.ptr digestT), ("p", GoType.slice .byte)].map Prod.fst) &&
  addrShadowFree ([("d", GoType.ptr digestT), ("p", GoType.slice .byte)].map Prod.fst) writeBody
kernel_rfl write_distinct :
    (allDistinct ([("d", GoType.ptr digestT), ("p", GoType.slice .byte)].map Prod.fst) &&
      addrShadowFree ([("d", GoType.ptr digestT), ("p", GoType.slice .byte)].map Prod.fst)
        writeBody) = true

/-- `Write` as its body runs it: the first statements, a first branch that
    leaves `p` the bytes `R` and the digest at `HF`, `XF`, `NF`, then the
    last three statements. -/
theorem write_run (m : Nat) (st : State) (g : List (String × Nat)) (cd c : Nat) (q : List Step)
    (off cap : Nat) (piece : List UInt8) (H : Spec.SHA512.Vars) (xs : List UInt8)
    (nx len size : Nat) (hp1 : List GoValue) (o' cp' : Nat) (R : List UInt8)
    (HF : Spec.SHA512.Vars) (XF : List UInt8) (NF : Nat) (hpF : List GoValue)
    (hfr : st.frames.length = 0 ∨ st.frames.length = 2) (hK : st.globals = ("_K", 0) :: g)
    (hK0 : nth? st.heap 0 = some kCell) (hcd : 0 ≠ cd) (hc : c ≠ cd)
    (hd : nth? st.heap cd = some (digestValue H xs nx len size))
    (hh1 : setNth? st.heap cd (digestValue H xs nx (len + piece.length) size) = some hp1)
    (hL : piece.length < 2 ^ 63)
    (hfront : evalStmt (wSt st (wEnv piece.length cd (.hslice c q off piece.length cap)) hp1)
        wFront (callWith sha512Prog (m + 3)) defaultLoopFuel
      = .ok (wSt st (wEnv piece.length cd (.hslice c q o' R.length cp')) hpF, .fallthrough))
    (hhF : setNth? st.heap cd (digestValue HF XF NF (len + piece.length) size) = some hpF)
    (hXF : XF.length = 128) (hr : readRange st c q o' R.length = some (R.map .u8))
    (hcp : R.length ≤ cp') (hR : R.length ≤ 2 ^ 39) :
    ∃ heap',
      invoke sha512Prog (callWith sha512Prog (m + 3)) "Digest.Write"
          [.hptr cd [], .hslice c q off piece.length cap] st
        = .ok (some (.strct [("%r0", .i64 (Int64.ofNat piece.length)), ("%r1", .err none)]),
            { st with heap := heap' }) ∧
      setNth? st.heap cd
        (digestValue (tailH HF R) (tailX XF R) (tailN NF R) (len + piece.length) size)
        = some heap' := by
  obtain ⟨hp', e', hh', ht⟩ := tail_eq m st g defaultLoopFuel cd c q o' cp' piece.length R HF XF
    NF (len + piece.length) size hpF hfr hK hK0 hcd hc hXF hhF hr hcp hR
  refine ⟨hp', ?_, hh'⟩
  have hb : evalStmts { st with env := [("d", .hptr cd []), ("p", .hslice c q off piece.length cap)]
                                frames := st.frames ++ [st.env] }
      writeBody (callWith sha512Prog (m + 3))
      = .ok (wSt st e' hp',
          some (.strct [("%r0", .i64 (Int64.ofNat piece.length)), ("%r1", .err none)])) := by
    apply evalStmts_of_returned
    rw [writeBody_eq]
    refine (pre_eq st _ _ cd c q off piece.length cap H xs nx len size hp1 hL hd hh1 _).trans ?_
    exact (evalStmtList_cons _ _ _ _ _ _ hfront).trans ht
  exact invoke_eq sha512Prog _ "Digest.Write"
    { params := [("d", .ptr digestT), ("p", .slice .byte)], body := writeBody } _ st
    (wSt st e' hp') _ _ (by rw [lookup_write, digestWriteFn_eq]) write_distinct rfl hb rfl

/-- **`Write` keeps the streaming model.** `d.Write(p)` on a digest at `cd`
    on the streaming model of `msg`, with `p` a heap slice of the bytes
    `piece` at any cell `c ≠ cd`, path and offset, from a caller with `_K`
    first in the globals and its cell first in the heap and no or two frames
    below it: returns `len(p)` and a nil error, changes the digest cell only,
    and leaves it on the streaming model of `msg ++ piece`. A piece is at
    most `2 ^ 39` bytes (`2 ^ 32` blocks, the condition loop's fuel). No
    bound on the message is needed: the digest's `len` is a `uint64` that
    `Write` only adds to, and the model counts in `Nat`.

    `c ≠ cd` is a convenience of the proof, not a fact about Go: Go allows
    `p` to alias the digest's buffer, and the proof re-reads `p` from the
    caller's heap after the digest cell has changed. The hashing path never
    aliases them (the harness's message and `checkSum`'s padding are cells
    allocated after the digest's). -/
theorem write_streaming (m : Nat) (st : State) (g : List (String × Nat)) (cd c : Nat)
    (q : List Step) (off cap : Nat) (piece : List UInt8) (a : Spec.SHA512.Alg)
    (msg : List UInt8) (H : Spec.SHA512.Vars) (xs : List UInt8) (nx len : Nat)
    (hfr : st.frames.length = 0 ∨ st.frames.length = 2)
    (hK : st.globals = ("_K", 0) :: g) (hK0 : nth? st.heap 0 = some kCell)
    (hd : nth? st.heap cd = some (digestValue H xs nx len a.size))
    (hs : Streaming a msg H xs nx len)
    (hp : readRange st c q off piece.length = some (piece.map .u8))
    (hcap : piece.length ≤ cap) (hc : c ≠ cd) (hL : piece.length ≤ 2 ^ 39) :
    ∃ H' xs' nx' len' heap',
      invoke sha512Prog (callWith sha512Prog (m + 3)) "Digest.Write"
          [.hptr cd [], .hslice c q off piece.length cap] st
        = .ok (some (.strct [("%r0", .i64 (Int64.ofNat piece.length)), ("%r1", .err none)]),
            { st with heap := heap' }) ∧
      setNth? st.heap cd (digestValue H' xs' nx' len' a.size) = some heap' ∧
      Streaming a (msg ++ piece) H' xs' nx' len' := by
  obtain ⟨_, hx, _, hnx, hlen⟩ := id hs
  have hcd : 0 ≠ cd := by
    intro h; subst h; rw [hK0] at hd; simp [kCell, digestValue] at hd
  have hL63 : piece.length < 2 ^ 63 := by omega
  have hnx128 : nx < 128 := by rw [hnx]; exact Nat.mod_lt _ (by omega)
  obtain ⟨hp1, hh1⟩ := setNth?_of_nth? st.heap cd _
    (digestValue H xs nx (len + piece.length) a.size) hd
  by_cases h0 : nx = 0
  · -- an empty buffer: the first branch is skipped
    subst h0
    obtain ⟨heap', hinv, hh'⟩ := write_run m st g cd c q off cap piece H xs 0 len a.size hp1 off
      cap piece H xs 0 hp1 hfr hK hK0 hcd hc hd hh1 hL63
      (front_zero st _ _ cd _ _ H xs (len + piece.length) a.size hp1 (nth?_of_setNth? hh1)) hh1 hx
      hp hcap hL
    exact ⟨_, _, _, _, heap', hinv, hh',
      stream_tail a msg H xs len piece (len + piece.length) hs (by omega)⟩
  · by_cases hf : 128 ≤ nx + piece.length
    · -- the buffer filled and compressed, then the rest of the piece
      obtain ⟨hpF, hhF, hfront⟩ := front_full m st g defaultLoopFuel cd c q off cap piece H xs nx
        (len + piece.length) a.size hp1 hfr hK hK0 hcd hx (by omega) hnx128 hc hh1 hp hcap hL63 hf
      have hRl : (piece.drop (128 - nx)).length = piece.length - (128 - nx) := List.length_drop
      rw [← hRl] at hfront
      have hrR : readRange st c q (off + (128 - nx)) (piece.drop (128 - nx)).length
          = some ((piece.drop (128 - nx)).map .u8) := by
        have hp' : readRange st c q off ((128 - nx) + (piece.length - (128 - nx)))
            = some (piece.map .u8) := by
          rw [show (128 - nx) + (piece.length - (128 - nx)) = piece.length by omega]; exact hp
        rw [hRl, List.map_drop]; exact (readRange_split hp').2
      obtain ⟨heap', hinv, hh'⟩ := write_run m st g cd c q off cap piece H xs nx len a.size hp1
        (off + (128 - nx)) (cap - (128 - nx)) (piece.drop (128 - nx))
        (Spec.SHA512.absorb H (fillX xs nx piece)) (fillX xs nx piece) 0 hpF hfr hK hK0 hcd hc hd
        hh1 hL63 hfront hhF (fillX_length xs nx piece hx (by omega)) hrR (by rw [hRl]; omega)
        (by rw [hRl]; omega)
      refine ⟨_, _, _, _, heap', hinv, hh', ?_⟩
      have h3 := stream_full a msg H xs nx len piece hs (by omega) hf
      have h4 := stream_tail a _ _ _ _ (piece.drop (128 - nx)) (len + piece.length) h3
        (by simp only [List.length_append, List.length_take, List.length_drop]; omega)
      rwa [List.append_assoc, List.take_append_drop] at h4
    · -- the buffer not filled: all of the piece buffered
      obtain ⟨hpF, hhF, hfront⟩ := front_part st _ defaultLoopFuel cd c q off cap piece H xs nx
        (len + piece.length) a.size hp1 hx (by omega) hc hh1 hp hcap (by omega)
      have hr0 : readRange st c q (off + piece.length) ([] : List UInt8).length
          = some (([] : List UInt8).map .u8) := by
        have hp' : readRange st c q off (piece.length + 0) = some (piece.map .u8) := hp
        have := (readRange_split hp').2
        rw [List.drop_eq_nil_of_le (by simp)] at this
        exact this
      obtain ⟨heap', hinv, hh'⟩ := write_run m st g cd c q off cap piece H xs nx len a.size hp1
        (off + piece.length) (cap - piece.length) [] H (fillX xs nx piece) (nx + piece.length) hpF
        hfr hK hK0 hcd hc hd hh1 hL63 hfront hhF (fillX_length xs nx piece hx (by omega)) hr0
        (by simp) (by simp)
      refine ⟨_, _, _, _, heap', hinv, hh', ?_⟩
      have e1 : tailH H ([] : List UInt8) = H := rfl
      have e2 : tailX (fillX xs nx piece) ([] : List UInt8) = fillX xs nx piece := rfl
      have e3 : tailN (nx + piece.length) ([] : List UInt8) = nx + piece.length := rfl
      rw [e1, e2, e3]
      exact stream_part a msg H xs nx len piece hs (by omega)

end Go.Gate.Sha512Write
