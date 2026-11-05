/-
  Gate/Sha512Put.lean — `byteorder.BEPutUint64` at any offset and length.

  Gate/Sha512Deps.lean proves the call on two fixed windows (a[0:8] and
  a[1:10]). The hashing path calls it on heap slices whose cell, path,
  offset and length are all symbolic: `checkSum` writes the length words
  into `tmp[t:]` and `tmp[t+8:]` and the state words into `digest[i*8:]`. So
  here the call is proved for any slice `.hslice c q off len cap` of an
  array of bytes at heap cell `c`, path `q`, from any state:

  * `bePutUint64_any`: with `8 ≤ len` and the window inside the array, the
    call returns nothing and changes only the heap, where the array becomes
    `bs.take off ++ beBytes v ++ bs.drop (off + 8)`: the eight big-endian
    bytes of `v` at `off`, every other byte as it was. The new heap is
    named by the change at the path (`modP` of the heap as an array at
    `.idx c :: q`), as Compose/Paths.lean writes a heap update.
  * `bePutUint64_short`: with `len < 8` the early bounds check `_ = b[7]`
    stops the call (`.typeError`, the evaluator's refusal, where Go panics).

  The function's body is pinned as a literal (`bePutUint64Fn_eq`, checked by
  the kernel), and the proofs rewrite with the statement lemmas of
  Compose/Slices.lean over the literal: the bounds check by
  `evalExpr_index_hslice_nat`, each store by `store_sliceIdx_eq`, and the
  eight stores together by `writeRange_splice`.
-/
import GoFips140Lean.Phase2.SHA512Prog
import GoFips140Lean.Gate.Sha512Deps
import GoFips140Lean.Compose.Slices

namespace Go.Gate.Sha512Put

open Go Go.Compose Go.Phase2.SHA512 Go.Gate.Sha512Deps

/-! ## The body, pinned -/

/-- The eight stores `b[k] = byte(v >> (56 - 8k))`. -/
def putStores : List GoStmt :=
  [ .store (.sliceIdx (.var "b") (.lit 0)) (.conv .byte (.bin .shr (.var "v") (.lit 56)))
  , .store (.sliceIdx (.var "b") (.lit 1)) (.conv .byte (.bin .shr (.var "v") (.lit 48)))
  , .store (.sliceIdx (.var "b") (.lit 2)) (.conv .byte (.bin .shr (.var "v") (.lit 40)))
  , .store (.sliceIdx (.var "b") (.lit 3)) (.conv .byte (.bin .shr (.var "v") (.lit 32)))
  , .store (.sliceIdx (.var "b") (.lit 4)) (.conv .byte (.bin .shr (.var "v") (.lit 24)))
  , .store (.sliceIdx (.var "b") (.lit 5)) (.conv .byte (.bin .shr (.var "v") (.lit 16)))
  , .store (.sliceIdx (.var "b") (.lit 6)) (.conv .byte (.bin .shr (.var "v") (.lit 8)))
  , .store (.sliceIdx (.var "b") (.lit 7)) (.conv .byte (.var "v")) ]

/-- `BEPutUint64`'s nine lowered statements: the bounds check `_ = b[7]`,
    lowered as a definition of a temporary, then the eight stores. -/
def putBody : List GoStmt :=
  .define "%t0" (.index (.var "b") (.lit 7)) :: putStores

/-- `BEPutUint64`, written out. -/
def putFn : GoFunc := { params := [("b", .slice .byte), ("v", .uint64)], body := putBody }

#guard Go.Phase1.Byteorder.byteorderBEPutUint64Fn.body == putBody
#guard Go.Phase1.Byteorder.byteorderBEPutUint64Fn.params == putFn.params

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl bePutUint64Fn_eq : Go.Phase1.Byteorder.byteorderBEPutUint64Fn =
    { params := [("b", .slice .byte), ("v", .uint64)], body := putBody }

-- The program finds the translation under the qualified name: the claim of
-- `put_lookup_raw`, compared field by field (`GoFunc` has no `BEq`; its two
-- fields, `params` and `body`, are all of it).
#guard match sha512Prog.lookup "byteorder.BEPutUint64",
    some Go.Phase1.Byteorder.byteorderBEPutUint64Fn with
  | some f, some g => f.params == g.params && f.body == g.body
  | none, none => true
  | _, _ => false

kernel_rfl put_lookup_raw : sha512Prog.lookup "byteorder.BEPutUint64" =
    some Go.Phase1.Byteorder.byteorderBEPutUint64Fn

/-- The program's `byteorder.BEPutUint64` is `putFn`. -/
theorem put_lookup : sha512Prog.lookup "byteorder.BEPutUint64" = some putFn := by
  rw [put_lookup_raw, bePutUint64Fn_eq]; rfl

-- The parameters are distinct and the body takes no address.
#guard (allDistinct (putFn.params.map Prod.fst) && addrShadowFree (putFn.params.map Prod.fst) putFn.body)
theorem put_distinct :
    (allDistinct (putFn.params.map Prod.fst) && addrShadowFree (putFn.params.map Prod.fst) putFn.body)
      = true := by decide

/-! ## Tests: the call on concrete slices -/

/-- `n` bytes, the `i`-th being `a * i + b`. -/
def tBytes (n a b : Nat) : List UInt8 := (List.range n).map fun i => UInt8.ofNat (a * i + b)

/-- A state with the heap `h` and a caller environment of its own. -/
def tSt (h : List GoValue) : State :=
  { env := [("x", .i64 1), ("b", .u64 9)], store := { arrays := fun _ => #[] }, heap := h }

/-- A call's value, environment, frames and heap, when it returns. -/
def tOut : Except GoPanic (Option GoValue × State) →
    Option (Option GoValue × List (String × GoValue) × List (List (String × GoValue)) × List GoValue)
  | .ok (r, s) => some (r, s.env, s.frames, s.heap)
  | .error _ => none

/-- `byteorder.BEPutUint64(s, v)` in the hashing path's program. -/
def tPut (s : GoValue) (v : UInt64) (st : State) : Except GoPanic (Option GoValue × State) :=
  invoke sha512Prog (callWith sha512Prog 1) "byteorder.BEPutUint64" [s, .u64 v] st

def tA : List UInt8 := tBytes 144 5 3

-- `a[37:144]` of a 144-byte array: bytes 37..44 written, every other byte kept.
#guard tOut (tPut (.hslice 0 [] 37 107 107) 0x0102030405060708 (tSt [.arr (tA.map .u8)]))
  == some (none, (tSt []).env, [], [.arr ((tA.take 37 ++ [1, 2, 3, 4, 5, 6, 7, 8] ++ tA.drop 45).map .u8)])

-- The last eight bytes, `len = 8` exactly, with a larger capacity.
#guard tOut (tPut (.hslice 1 [] 120 8 24) 0xa1b2c3d4e5f60718 (tSt [.arr [], .arr (tA.map .u8)]))
  == some (none, (tSt []).env, [],
      [.arr [], .arr ((tA.take 120 ++ [0xa1, 0xb2, 0xc3, 0xd4, 0xe5, 0xf6, 0x07, 0x18] ++ tA.drop 128).map .u8)])

def tX : List UInt8 := tBytes 64 7 1

-- Inside a struct field, at offset 8 of the field's array.
#guard tOut (tPut (.hslice 1 [.fld "x"] 8 56 56) 0xfedcba9876543210
    (tSt [.arr [], .strct [("h", .u64 4), ("x", .arr (tX.map .u8)), ("n", .i64 2)]]))
  == some (none, (tSt []).env, [],
      [.arr [], .strct [("h", .u64 4),
        ("x", .arr ((tX.take 8 ++ [0xfe, 0xdc, 0xba, 0x98, 0x76, 0x54, 0x32, 0x10] ++ tX.drop 16).map .u8)),
        ("n", .i64 2)]])

-- Seven bytes: the bounds check stops the call, before any write.
#guard match tPut (.hslice 0 [] 37 7 107) 1 (tSt [.arr (tA.map .u8)]) with
  | .error .typeError => true
  | _ => false
-- And a window of eight bytes past the array's end is refused too.
#guard (tOut (tPut (.hslice 0 [] 140 8 8) 1 (tSt [.arr (tA.map .u8)]))).isNone

/-! ## The pieces -/

theorem bind_eq_some_inv {α β : Type} {o : Option α} {g : α → Option β} {b : β}
    (h : o.bind g = some b) : ∃ a, o = some a ∧ g a = some b := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl, h⟩

/-- A write to the heap leaves the environment as it was. -/
theorem writeLoc_heap_env {st st1 : State} {c : Nat} {p : List Step} {x : GoValue}
    (h : writeLoc st (.heap c p) x = some st1) : st1.env = st.env := by
  simp only [writeLoc] at h
  cases h1 : nth? st.heap c with
  | none => simp [h1] at h
  | some w0 =>
    cases h2 : writePath w0 p x with
    | none => simp [h1, h2] at h
    | some w =>
      cases h3 : setNth? st.heap c w with
      | none => simp [h1, h2, h3] at h
      | some hp =>
        simp [h1, h2, h3] at h
        subst h
        rfl

/-- Elementwise, bytes are bytes. -/
theorem sameKindList_u8 : ∀ (xs ys : List UInt8), xs.length = ys.length →
    sameKindList (xs.map .u8) (ys.map .u8) = true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: xs, _ :: ys, h => by
      simp only [List.map_cons, sameKindList, Bool.and_eq_true]
      exact ⟨rfl, sameKindList_u8 xs ys (by simpa using h)⟩

/-- `byte(v >> n)`, `n < 64`. -/
theorem evalExpr_byte_shr (st : State) (v : UInt64) (n : Nat)
    (hv : st.env.lookup "v" = some (.u64 v)) (hn : n < 64) :
    evalExpr st (.conv .byte (.bin .shr (.var "v") (.lit n)))
      = some (.u8 (u64_to_u8 (v >>> UInt64.ofNat n))) := by
  have h64 : n < 2 ^ 64 := by omega
  have hn' : ¬ (64 ≤ n) := by omega
  simp [evalExpr, litLike, natOperand, hv, shrVal, h64, hn', convVal]

/-- `byte(v)`. -/
theorem evalExpr_byte_v (st : State) (v : UInt64) (hv : st.env.lookup "v" = some (.u64 v)) :
    evalExpr st (.conv .byte (.var "v")) = some (.u8 (u64_to_u8 v)) := by
  simp [evalExpr, litLike, hv, convVal]

/-- One store `b[k] = e` of a byte, written at element `off + k`. -/
theorem put_store (st st1 : State) (env0 : List (String × GoValue)) (c : Nat) (q : List Step)
    (off len cap k : Nat) (e : GoExpr) (x : UInt8) (rest : List GoStmt) (calls : Calls)
    (fuel : Nat) (henv : st.env = env0)
    (hp : env0.lookup "b" = some (.hslice c q off len cap)) (hk : k < len) (hk8 : k < 8)
    (he : evalExpr st e = some (.u8 x))
    (hw : writeLoc st (.heap c (q ++ [.idx (off + k)])) (.u8 x) = some st1) :
    evalStmtList st (.store (.sliceIdx (.var "b") (.lit k)) e :: rest) calls fuel
      = evalStmtList st1 rest calls fuel := by
  have hk64 : k < 2 ^ 64 := by omega
  refine evalStmtList_cons st st1 _ rest calls fuel ?_
  exact store_sliceIdx_eq st st1 "b" c q off len cap (.lit k) e k (.u8 x) calls fuel
    (by rw [henv]; exact hp) (by simp [natOperand, litLike, hk64]) hk he rfl hw

/-- The eight stores are `writeRange` of the eight bytes at `off`. -/
theorem putStores_run (st st' : State) (env0 : List (String × GoValue)) (c : Nat)
    (q : List Step) (off len cap : Nat) (v : UInt64) (calls : Calls) (fuel : Nat)
    (henv : st.env = env0) (hp : env0.lookup "b" = some (.hslice c q off len cap))
    (hv : env0.lookup "v" = some (.u64 v)) (h8 : 8 ≤ len)
    (hw : writeRange c q st off ((beBytes v).map .u8) = some st') :
    evalStmtList st putStores calls fuel = .ok (st', .fallthrough) := by
  simp only [beBytes, List.map_cons, List.map_nil, writeRange_cons] at hw
  obtain ⟨s1, w1, hw⟩ := bind_eq_some_inv hw
  obtain ⟨s2, w2, hw⟩ := bind_eq_some_inv hw
  obtain ⟨s3, w3, hw⟩ := bind_eq_some_inv hw
  obtain ⟨s4, w4, hw⟩ := bind_eq_some_inv hw
  obtain ⟨s5, w5, hw⟩ := bind_eq_some_inv hw
  obtain ⟨s6, w6, hw⟩ := bind_eq_some_inv hw
  obtain ⟨s7, w7, hw⟩ := bind_eq_some_inv hw
  obtain ⟨s8, w8, hw⟩ := bind_eq_some_inv hw
  simp only [writeRange, Option.some.injEq] at hw
  subst hw
  have e1 := (writeLoc_heap_env w1).trans henv
  have e2 := (writeLoc_heap_env w2).trans e1
  have e3 := (writeLoc_heap_env w3).trans e2
  have e4 := (writeLoc_heap_env w4).trans e3
  have e5 := (writeLoc_heap_env w5).trans e4
  have e6 := (writeLoc_heap_env w6).trans e5
  have e7 := (writeLoc_heap_env w7).trans e6
  have v0 : st.env.lookup "v" = some (.u64 v) := by rw [henv]; exact hv
  have v1 : s1.env.lookup "v" = some (.u64 v) := by rw [e1]; exact hv
  have v2 : s2.env.lookup "v" = some (.u64 v) := by rw [e2]; exact hv
  have v3 : s3.env.lookup "v" = some (.u64 v) := by rw [e3]; exact hv
  have v4 : s4.env.lookup "v" = some (.u64 v) := by rw [e4]; exact hv
  have v5 : s5.env.lookup "v" = some (.u64 v) := by rw [e5]; exact hv
  have v6 : s6.env.lookup "v" = some (.u64 v) := by rw [e6]; exact hv
  have v7 : s7.env.lookup "v" = some (.u64 v) := by rw [e7]; exact hv
  rw [putStores,
    put_store st s1 env0 c q off len cap 0 _ _ _ calls fuel henv hp (by omega) (by omega)
      (evalExpr_byte_shr st v 56 v0 (by omega)) w1,
    put_store s1 s2 env0 c q off len cap 1 _ _ _ calls fuel e1 hp (by omega) (by omega)
      (evalExpr_byte_shr s1 v 48 v1 (by omega)) w2,
    put_store s2 s3 env0 c q off len cap 2 _ _ _ calls fuel e2 hp (by omega) (by omega)
      (evalExpr_byte_shr s2 v 40 v2 (by omega)) w3,
    put_store s3 s4 env0 c q off len cap 3 _ _ _ calls fuel e3 hp (by omega) (by omega)
      (evalExpr_byte_shr s3 v 32 v3 (by omega)) w4,
    put_store s4 s5 env0 c q off len cap 4 _ _ _ calls fuel e4 hp (by omega) (by omega)
      (evalExpr_byte_shr s4 v 24 v4 (by omega)) w5,
    put_store s5 s6 env0 c q off len cap 5 _ _ _ calls fuel e5 hp (by omega) (by omega)
      (evalExpr_byte_shr s5 v 16 v5 (by omega)) w6,
    put_store s6 s7 env0 c q off len cap 6 _ _ _ calls fuel e6 hp (by omega) (by omega)
      (evalExpr_byte_shr s6 v 8 v6 (by omega)) w7,
    put_store s7 s8 env0 c q off len cap 7 _ _ _ calls fuel e7 hp (by omega) (by omega)
      (evalExpr_byte_v s7 v v7) w8]
  rfl

/-- A call whose body stops abnormally stops the same way. -/
theorem invoke_error (prog : Program) (calls : Calls) (f : String) (fn : GoFunc)
    (args : List GoValue) (st : State) (env : List (String × GoValue)) (e : GoPanic)
    (hf : prog.lookup f = some fn)
    (hd : (allDistinct (fn.params.map Prod.fst) && addrShadowFree (fn.params.map Prod.fst) fn.body)
      = true)
    (he : bindParams (fn.params.map Prod.fst) args = some env)
    (hb : evalStmts { st with env := env, frames := st.frames ++ [st.env] } fn.body calls
      = .error e) :
    invoke prog calls f args st = .error e := by
  simp only [Bool.and_eq_true] at hd
  simp [invoke, hf, reqVal, hd.1, hd.2, he, hb, bind, Except.bind]

/-- The bounds check: `b[7]` of a slice of eight bytes or more of a byte
    array is a byte. -/
theorem nth_seven (bs : List UInt8) (off len : Nat) (h8 : 8 ≤ len) (hl : off + len ≤ bs.length) :
    nth? (((bs.map GoValue.u8).drop off).take len) 7 = some (.u8 (bs[off + 7]'(by omega))) := by
  rw [nth?_eq_getElem?]
  simp [List.getElem?_drop, show 7 < len by omega]

/-! ## The call at any offset and length -/

/-- `byteorder.BEPutUint64(b, v)` on a slice of eight bytes or more of a
    byte array at heap cell `c`, path `q`: it returns nothing and the array
    becomes `bs.take off ++ beBytes v ++ bs.drop (off + 8)`; nothing else
    changes. `heap'` is the heap with that array put at the path. -/
theorem bePutUint64_any (n : Nat) (st : State) (c : Nat) (q : List Step) (off len cap : Nat)
    (bs : List UInt8) (v : UInt64) (heap' : List GoValue)
    (hc : readPath (.arr st.heap) (.idx c :: q) = some (.arr (bs.map .u8)))
    (h8 : 8 ≤ len) (hl : off + len ≤ bs.length)
    (hh : modP (.arr st.heap) (.idx c :: q)
      (fun _ => some (.arr ((bs.take off ++ beBytes v ++ bs.drop (off + 8)).map .u8)))
        = some (.arr heap')) :
    invoke sha512Prog (callWith sha512Prog n) "byteorder.BEPutUint64"
        [.hslice c q off len cap, .u64 v] st
      = .ok (none, { st with heap := heap' }) := by
  -- The array at the path, and the change there.
  rw [readPath_arr] at hc
  obtain ⟨x0, hx0, hq⟩ := bind_eq_some_inv hc
  rcases modP_cons hh with ⟨es, i, x, e1, es', h1, h2, h3, h4, h5, h6⟩ | ⟨_, _, _, _, _, h1, _⟩
  -- The struct alternative of `modP_cons` cannot happen: the heap is an
  -- array (`h1 : .arr st.heap = .strct _`), and the first step is `.idx c`.
  rotate_left
  · cases h1
  cases h1; cases h2; cases h6
  rw [hx0] at h3; cases h3
  -- The callee's frame.
  let env : List (String × GoValue) := [("b", .hslice c q off len cap), ("v", .u64 v)]
  let st0 : State := { st with env := env, frames := st.frames ++ [st.env] }
  -- `_ = b[7]`: a byte, bound to a temporary.
  have hr : readRange st0 c q off len = some (((bs.map GoValue.u8).drop off).take len) :=
    readRange_eq st0 c q off len x0 _ hx0 hq (by simp; omega)
  have hidx : evalExpr st0 (.index (.var "b") (.lit 7)) = some (.u8 (bs[off + 7]'(by omega))) := by
    rw [evalExpr_index_hslice_nat st0 "b" c q off len cap _ (.lit 7) 7 rfl hr
      (by simp [natOperand, litLike]) (by omega)]
    exact nth_seven bs off len h8 hl
  have hdef := define_val_eq st0 "%t0" _ _ (callWith sha512Prog n) defaultLoopFuel hidx rfl
  let st1 : State := { st0 with env := ("%t0", .u8 (bs[off + 7]'(by omega))) :: st0.env }
  -- The eight stores: the eight bytes spliced in at `off`.
  have hw : writeRange c q st1 off ((beBytes v).map .u8) = some { st1 with heap := heap' } := by
    refine writeRange_splice c q _ st1 off x0 (bs.map .u8) e1 heap' hx0 hq ?_ ?_ ?_ h5
    · simp [beBytes]; omega
    · have hk : ((bs.map GoValue.u8).drop off).take ((beBytes v).map GoValue.u8).length
          = ((bs.drop off).take 8).map GoValue.u8 := by
        simp [beBytes, List.map_drop, List.map_take]
      rw [hk]
      exact sameKindList_u8 _ _ (by simp [beBytes]; omega)
    · have hs : (bs.map GoValue.u8).take off ++ (beBytes v).map GoValue.u8 ++
          (bs.map GoValue.u8).drop (off + ((beBytes v).map GoValue.u8).length)
          = (bs.take off ++ beBytes v ++ bs.drop (off + 8)).map GoValue.u8 := by
        simp [beBytes, List.map_take, List.map_drop]
      rw [hs]
      exact h4
  have hst := putStores_run st1 _ st1.env c q off len cap v (callWith sha512Prog n)
    defaultLoopFuel rfl rfl rfl h8 hw
  have hb : evalStmts st0 putFn.body (callWith sha512Prog n)
      = .ok ({ st1 with heap := heap' }, none) := by
    refine evalStmts_of_fallthrough _ _ _ _ _ ?_
    show evalStmtList st0 putBody _ _ = _
    rw [putBody, evalStmtList_cons _ _ _ _ _ _ hdef]
    exact hst
  exact (invoke_eq sha512Prog (callWith sha512Prog n) _ putFn _ st _ none env put_lookup
    put_distinct rfl hb rfl).trans rfl

/-- `byteorder.BEPutUint64(b, v)` on a slice shorter than eight bytes stops
    at the bounds check `_ = b[7]`, from any state. -/
theorem bePutUint64_short (n : Nat) (st : State) (c : Nat) (q : List Step) (off len cap : Nat)
    (v : UInt64) (hl : len < 8) :
    invoke sha512Prog (callWith sha512Prog n) "byteorder.BEPutUint64"
        [.hslice c q off len cap, .u64 v] st
      = .error .typeError := by
  let env : List (String × GoValue) := [("b", .hslice c q off len cap), ("v", .u64 v)]
  let st0 : State := { st with env := env, frames := st.frames ++ [st.env] }
  have hidx : evalExpr st0 (.index (.var "b") (.lit 7)) = none := by
    simp [st0, env, evalExpr, natOperand, litLike, sliceElemLoc, show ¬ 7 < len by omega]
  have hdef : evalStmt st0 (.define "%t0" (.index (.var "b") (.lit 7))) (callWith sha512Prog n)
      defaultLoopFuel = .error .typeError := by
    simp [evalStmt, evalRhs, hidx, reqVal, bind, Except.bind]
  have hb : evalStmts st0 putFn.body (callWith sha512Prog n) = .error .typeError := by
    show evalStmts st0 putBody _ _ = _
    simp only [evalStmts, putBody, evalStmtList, hdef, bind, Except.bind]
  exact invoke_error sha512Prog (callWith sha512Prog n) _ putFn _ st env _ put_lookup
    put_distinct rfl hb

/-! ## The heap update as an existence, and the spliced length -/

/-- Putting a value at a path of a heap cell that can be read gives a heap
    again: the heap, as an array, stays an array. -/
theorem modP_heap_of_read (heap : List GoValue) (c : Nat) (q : List Step) (a b : GoValue)
    (hc : readPath (.arr heap) (.idx c :: q) = some a) :
    ∃ heap', modP (.arr heap) (.idx c :: q) (fun _ => some b) = some (.arr heap') := by
  rw [readPath_arr] at hc
  obtain ⟨x, hx, hq⟩ := bind_eq_some_inv hc
  obtain ⟨e, he⟩ := modP_of_read q x (fun _ => some b) a b hq rfl
  obtain ⟨heap', hs⟩ := setNth?_of_nth? heap c x e hx
  exact ⟨heap', modP_arr_of hx he hs⟩

theorem beBytes_length (v : UInt64) : (beBytes v).length = 8 := rfl

/-- The splice keeps the array's length, so calls on one array chain. -/
theorem splice_length (bs : List UInt8) (off : Nat) (v : UInt64) (h : off + 8 ≤ bs.length) :
    (bs.take off ++ beBytes v ++ bs.drop (off + 8)).length = bs.length := by
  simp only [List.length_append, List.length_take, List.length_drop, beBytes_length]
  omega

/-- `bePutUint64_any` with the new heap found rather than given: there is a
    heap `heap'`, the old one with the spliced array put at `(c, q)` (where
    it reads back), and the call returns nothing with that heap. -/
theorem bePutUint64_any' (n : Nat) (st : State) (c : Nat) (q : List Step) (off len cap : Nat)
    (bs : List UInt8) (v : UInt64)
    (hc : readPath (.arr st.heap) (.idx c :: q) = some (.arr (bs.map .u8)))
    (h8 : 8 ≤ len) (hl : off + len ≤ bs.length) :
    ∃ heap',
      modP (.arr st.heap) (.idx c :: q)
        (fun _ => some (.arr ((bs.take off ++ beBytes v ++ bs.drop (off + 8)).map .u8)))
          = some (.arr heap') ∧
      readPath (.arr heap') (.idx c :: q)
        = some (.arr ((bs.take off ++ beBytes v ++ bs.drop (off + 8)).map .u8)) ∧
      invoke sha512Prog (callWith sha512Prog n) "byteorder.BEPutUint64"
          [.hslice c q off len cap, .u64 v] st
        = .ok (none, { st with heap := heap' }) := by
  obtain ⟨heap', hh⟩ := modP_heap_of_read st.heap c q _
    (.arr ((bs.take off ++ beBytes v ++ bs.drop (off + 8)).map .u8)) hc
  obtain ⟨a, b, -, hb, hr⟩ := readPath_modP _ _ _ _ hh
  simp only [Option.some.injEq] at hb
  subst hb
  exact ⟨heap', hh, hr, bePutUint64_any n st c q off len cap bs v heap' hc h8 hl hh⟩

end Go.Gate.Sha512Put
