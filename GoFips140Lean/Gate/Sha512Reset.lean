/-
  Gate/Sha512Reset.lean — `Reset`, `Size` and `BlockSize` from any state.

  * The bodies of `Digest.Size` and `Digest.BlockSize` pinned as statement
    lists (`digestSizeFn_eq`, `digestBlockSizeFn_eq`) and found by the
    program under their keys (`lookup_size`, `lookup_blockSize`).
  * `storesH_run`: any list of stores `d.h[k] = uint64(w)` over a digest
    whose words are a free list, by induction on the list; Reset's eight
    stores in each branch are one instance (`setH_storesH`), and the words
    they leave are the algorithm's initial hash value (`applyH_ivNat`).
  * `reset_eq`: `d.Reset()` on any digest of one of the four sizes sets its
    words to the initial hash value of that size (48: SHA-384, 28:
    SHA-512/224, 32: SHA-512/256, 64: SHA-512), `nx` and `len` to zero, and
    keeps the buffer `x` (Go does not clear it); no other cell changes.
    `reset_streaming`: that digest is on the streaming model of the empty
    message.
  * `size_eq`, `blockSize_eq`: `d.Size()` returns the digest's size and
    `d.BlockSize()` returns 128, the state unchanged.
-/
import GoFips140Lean.Gate.Sha512Hash
import GoFips140Lean.Compose.StateForm

namespace Go.Gate.Sha512Reset

open Go Go.Compose Go.Phase2.SHA512 Go.Gate.Sha512Body Go.Gate.Sha512Block Go.Gate.Sha512Hash
  Go.Gate.Sha512Write

/-! ## The bodies -/

/-- `d.Size()`: `return d.size`. -/
def sizeBody : List GoStmt := [.ret (.load (dFld "size"))]

/-- `d.BlockSize()`: `return blockSize`, the constant 128. -/
def blockSizeBody : List GoStmt := [.ret (.conv .int (.lit 128))]

open Go.Phase1.Sha512.Src in
#guard sameFn (some digestSizeFn) (some { params := recvParams, body := sizeBody })
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl digestSizeFn_eq :
    Go.Phase1.Sha512.Src.digestSizeFn = { params := recvParams, body := sizeBody }

open Go.Phase1.Sha512.Src in
#guard sameFn (some digestBlockSizeFn) (some { params := recvParams, body := blockSizeBody })
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl digestBlockSizeFn_eq :
    Go.Phase1.Sha512.Src.digestBlockSizeFn = { params := recvParams, body := blockSizeBody }

#guard sameFn (sha512Prog.lookup "Digest.Size") (some Go.Phase1.Sha512.Src.digestSizeFn)
kernel_rfl lookup_size : sha512Prog.lookup "Digest.Size" = some Go.Phase1.Sha512.Src.digestSizeFn

#guard sameFn (sha512Prog.lookup "Digest.BlockSize") (some Go.Phase1.Sha512.Src.digestBlockSizeFn)
kernel_rfl lookup_blockSize :
    sha512Prog.lookup "Digest.BlockSize" = some Go.Phase1.Sha512.Src.digestBlockSizeFn

#guard (allDistinct ["d"] && addrShadowFree ["d"] resetBody) = true
kernel_rfl reset_distinct : (allDistinct ["d"] && addrShadowFree ["d"] resetBody) = true

#guard (allDistinct ["d"] && addrShadowFree ["d"] sizeBody) = true
kernel_rfl size_distinct : (allDistinct ["d"] && addrShadowFree ["d"] sizeBody) = true

#guard (allDistinct ["d"] && addrShadowFree ["d"] blockSizeBody) = true
kernel_rfl blockSize_distinct : (allDistinct ["d"] && addrShadowFree ["d"] blockSizeBody) = true

/-! ## The digest with its words as a list -/

/-- A `Digest` cell whose hash words are the list `ws`. -/
def digestW (ws : List UInt64) (xs : List UInt8) (nx len size : Nat) : GoValue :=
  .strct [ ("h", .arr (ws.map .u64)), ("x", .arr (xs.map .u8)), ("nx", .i64 (Int64.ofNat nx))
         , ("len", .u64 (UInt64.ofNat len)), ("size", .i64 (Int64.ofNat size)) ]

theorem digestValue_eq_W (H : Spec.SHA512.Vars) (xs : List UInt8) (nx len size : Nat) :
    digestValue H xs nx len size = digestW [H.a, H.b, H.c, H.d, H.e, H.f, H.g, H.h] xs nx len size :=
  rfl

/-- The eight literals of `resetBody`'s branch for the algorithm's size. -/
def ivNat : Spec.SHA512.Alg → List Nat
  | .sha384 =>
      [0xcbbb9d5dc1059ed8, 0x629a292a367cd507, 0x9159015a3070dd17, 0x152fecd8f70e5939,
       0x67332667ffc00b31, 0x8eb44a8768581511, 0xdb0c2e0d64f98fa7, 0x47b5481dbefa4fa4]
  | .sha512_224 =>
      [0x8c3d37c819544da2, 0x73e1996689dcd4d6, 0x1dfab7ae32ff9c82, 0x679dd514582f9fcf,
       0x0f6d2b697bd44da8, 0x77e36f7304c48942, 0x3f9d85a86a1d36c8, 0x1112e6ad91d692a1]
  | .sha512_256 =>
      [0x22312194fc2bf72c, 0x9f555fa3c84c64c2, 0x2393b86b6f53b151, 0x963877195940eabd,
       0x96283ee2a88effe3, 0xbe5e1e2553863992, 0x2b0199fc2c85b8aa, 0x0eb72ddc81c52ca2]
  | .sha512 =>
      [0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
       0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

/-! ## Tests -/

/-- Eight distinct nonzero words. -/
def tH : Spec.SHA512.Vars := ⟨11, 22, 33, 44, 55, 66, 77, 88⟩

/-- 128 nonzero bytes. -/
def resetX : List UInt8 := (List.range 128).map fun i => UInt8.ofNat (i + 1)

/-- A caller with frames `fr` and the digest `dig` in cell 1. -/
def rCaller (fr : List (List (String × GoValue))) (dig : GoValue) : State :=
  { env := [("q", .i64 1)], store := ⟨fun _ => #[]⟩, frames := fr
  , heap := [kCell, dig], globals := [("_K", 0)] }

/-- `Reset` on a digest of size `size` with nonzero words, a nonzero buffer,
    `nx = 5` and `len = 133`: whether it returns no value and leaves the
    heap `[kCell, want]`, the rest of the caller's state unchanged (field by
    field: `State` has no `BEq`). -/
def resetOk (fr : List (List (String × GoValue))) (size : Nat) (want : GoValue) : Bool :=
  let st := rCaller fr (digestValue tH resetX 5 133 size)
  match invoke sha512Prog (callWith sha512Prog 1) "Digest.Reset" [.hptr 1 []] st with
  | .ok (v, st') => v == none && st'.heap == [kCell, want] && st'.env == st.env &&
      st'.frames == st.frames && st'.globals == st.globals
  | .error _ => false

#guard (resetX.all (· != 0)) && resetX.length == 128
#guard [Spec.SHA512.Alg.sha384, .sha512, .sha512_224, .sha512_256].all fun a =>
  resetOk [] a.size (digestValue a.iv resetX 0 0 a.size)
#guard [Spec.SHA512.Alg.sha384, .sha512, .sha512_224, .sha512_256].all fun a =>
  resetOk [[], []] a.size (digestValue a.iv resetX 0 0 a.size)
-- The size picks the initial value: 48 is SHA-384's, not SHA-512's.
#guard !resetOk [] 48 (digestValue Spec.SHA512.iv512 resetX 0 0 48)
-- Any other size panics, as `ifPanic` does.
#guard match invoke sha512Prog (callWith sha512Prog 1) "Digest.Reset" [.hptr 1 []]
    (rCaller [] (digestValue tH resetX 5 133 40)) with
  | .error (.msg m) => m == "unknown size"
  | _ => false

/-- `Size` on a digest of size `size`. -/
def sizeOk (size : Nat) : Bool :=
  let st := rCaller [] (digestValue tH resetX 5 133 size)
  match invoke sha512Prog (callWith sha512Prog 1) "Digest.Size" [.hptr 1 []] st with
  | .ok (v, st') => v == some (.i64 (Int64.ofNat size)) && st'.heap == st.heap &&
      st'.env == st.env && st'.frames == st.frames && st'.globals == st.globals
  | .error _ => false

#guard [48, 28, 32, 64, 7].all sizeOk

#guard match invoke sha512Prog (callWith sha512Prog 1) "Digest.BlockSize" [.hptr 1 []]
    (rCaller [] (digestValue tH resetX 5 133 64)) with
  | .ok (v, st') => v == some (.i64 128) && st'.heap == [kCell, digestValue tH resetX 5 133 64] &&
      st'.env == [("q", .i64 1)] && st'.frames == []
  | .error _ => false

#guard [Spec.SHA512.Alg.sha384, .sha512, .sha512_224, .sha512_256].all fun a =>
  (((List.range 8).zip (ivNat a)).map Prod.snd |>.map UInt64.ofNat)
    == [a.iv.a, a.iv.b, a.iv.c, a.iv.d, a.iv.e, a.iv.f, a.iv.g, a.iv.h]
#guard [Spec.SHA512.Alg.sha384, .sha512, .sha512_224, .sha512_256].all fun a =>
  (ivNat a).all (· < 2 ^ 64) && (ivNat a).length == 8

/-! ## Stores into the words -/

theorem nth?_map_u64 : ∀ (ws : List UInt64) (k : Nat), k < ws.length →
    nth? (ws.map GoValue.u64) k = some (.u64 (ws.getD k 0))
  | [], _, h => by simp at h
  | a :: ws, 0, _ => by simp [nth?]
  | a :: ws, k + 1, h => by
      have := nth?_map_u64 ws k (by simp at h; omega)
      simp [nth?, this]

theorem setNth?_map_u64 : ∀ (ws : List UInt64) (k : Nat) (w : UInt64), k < ws.length →
    setNth? (ws.map GoValue.u64) k (.u64 w) = some ((ws.set k w).map .u64)
  | [], _, _, h => by simp at h
  | a :: ws, 0, w, _ => by simp [setNth?]
  | a :: ws, k + 1, w, h => by
      have := setNth?_map_u64 ws k w (by simp at h; omega)
      simp [setNth?, this]

/-- `d.f[k] = e` through a heap pointer to a struct whose field `f` is an
    array. -/
theorem store_field_idx_eq (st : State) (d f : String) (cd k : Nat) (e : GoExpr) (v old : GoValue)
    (fs fs' : List (String × GoValue)) (es es' : List GoValue) (heap' : List GoValue)
    (calls : Calls) (fuel : Nat)
    (hd : st.env.lookup d = some (.hptr cd [])) (hc : nth? st.heap cd = some (.strct fs))
    (hf : fs.lookup f = some (.arr es)) (hk : k < 2 ^ 64)
    (hv : evalExpr st e = some v) (hp : v.hasPtr = false)
    (he : nth? es k = some old) (hkd : sameKind old v = true) (hs : setNth? es k v = some es')
    (hsf : setField? fs f (.arr es') = some fs') (hh : setNth? st.heap cd (.strct fs') = some heap') :
    evalStmt st (.store (.idx (.fld (.deref (.var d)) f) (.lit k)) e) calls fuel
      = .ok ({ st with heap := heap' }, .fallthrough) :=
  store_eq st _ _ e v (.heap cd ([.fld f] ++ [.idx k])) calls fuel hv hp
    (by simp [resolvePlace, evalExpr, hd, Loc.push, natOperand, litLike, hk])
    (by simp [writeLoc, hc, writePath, hf, he, hkd, hs, hsf, hh])

/-- One store of a constant word. -/
theorem storeH_step (st : State) (e : List (String × GoValue)) (hp : List GoValue) (cd k w : Nat)
    (ws : List UInt64) (xs : List UInt8) (nx len size : Nat) (calls : Calls) (fuel : Nat)
    (hd : e.lookup "d" = some (.hptr cd [])) (hc : nth? hp cd = some (digestW ws xs nx len size))
    (hk : k < ws.length) (hk64 : k < 2 ^ 64) (hw : w < 2 ^ 64) :
    ∃ hp', setNth? hp cd (digestW (ws.set k (UInt64.ofNat w)) xs nx len size) = some hp' ∧
      evalStmt (cSt st e hp) (.store (dH k) (.conv .uint64 (.lit w))) calls fuel
        = .ok (cSt st e hp', .fallthrough) := by
  obtain ⟨hp', hh⟩ := setNth?_of_nth? hp cd _
    (digestW (ws.set k (UInt64.ofNat w)) xs nx len size) hc
  refine ⟨hp', hh, ?_⟩
  exact store_field_idx_eq (cSt st e hp) "d" "h" cd k (.conv .uint64 (.lit w))
    (.u64 (UInt64.ofNat w)) (.u64 (ws.getD k 0)) _ _ (ws.map .u64)
    ((ws.set k (UInt64.ofNat w)).map .u64) hp' calls fuel hd hc rfl hk64
    (by simp [evalExpr, litLike, coerceLitToType, coerceLit, hw]) rfl
    (nth?_map_u64 ws k hk) rfl (setNth?_map_u64 ws k _ hk) rfl hh

/-- The stores `d.h[k] = w` for `(k, w)` in `ps`, in order. -/
def storesH (ps : List (Nat × Nat)) : List GoStmt :=
  ps.map fun p => .store (dH p.1) (.conv .uint64 (.lit p.2))

/-- The words after the stores `ps`. -/
def applyH (ws : List UInt64) (ps : List (Nat × Nat)) : List UInt64 :=
  ps.foldl (fun ws p => ws.set p.1 (UInt64.ofNat p.2)) ws

theorem storesH_run (st : State) (e : List (String × GoValue)) (xs : List UInt8)
    (nx len size cd : Nat) (rest : List GoStmt) (calls : Calls) (fuel : Nat)
    (hd : e.lookup "d" = some (.hptr cd [])) :
    ∀ (ps : List (Nat × Nat)) (ws : List UInt64) (hp : List GoValue),
      (∀ p ∈ ps, p.1 < ws.length ∧ p.1 < 2 ^ 64 ∧ p.2 < 2 ^ 64) →
      nth? hp cd = some (digestW ws xs nx len size) →
      ∃ hp', setNth? hp cd (digestW (applyH ws ps) xs nx len size) = some hp' ∧
        evalStmtList (cSt st e hp) (storesH ps ++ rest) calls fuel
          = evalStmtList (cSt st e hp') rest calls fuel
  | [], ws, hp, _, hc => ⟨hp, setNth?_self hp cd _ hc, by simp only [storesH, List.map_nil, List.nil_append]⟩
  | p :: ps, ws, hp, hb, hc => by
      obtain ⟨h1, h2, h3⟩ := hb p List.mem_cons_self
      obtain ⟨hp1, hh1, hs1⟩ := storeH_step st e hp cd p.1 p.2 ws xs nx len size calls fuel hd hc
        h1 h2 h3
      have hc1 : nth? hp1 cd = some (digestW (ws.set p.1 (UInt64.ofNat p.2)) xs nx len size) := by
        rw [nth?_setNth? _ _ _ _ _ hh1]; simp
      obtain ⟨hp2, hh2, hs2⟩ := storesH_run st e xs nx len size cd rest calls fuel hd ps
        (ws.set p.1 (UInt64.ofNat p.2)) hp1
        (fun q hq => by have := hb q (List.mem_cons_of_mem _ hq); simpa using this) hc1
      refine ⟨hp2, ?_, ?_⟩
      · rw [← hh2]; simp only [applyH, List.foldl_cons]
        rw [setNth?_setNth? _ _ _ _ _ hh1]
      · simp only [storesH, List.map_cons, List.cons_append]
        rw [evalStmtList_cons _ _ _ _ _ _ hs1]; exact hs2

theorem setH_storesH (v0 v1 v2 v3 v4 v5 v6 v7 : Nat) :
    setH v0 v1 v2 v3 v4 v5 v6 v7
      = storesH [(0, v0), (1, v1), (2, v2), (3, v3), (4, v4), (5, v5), (6, v6), (7, v7)] := rfl

theorem applyH_ivNat (a : Spec.SHA512.Alg) (ws : List UInt64) (hw : ws.length = 8) :
    applyH ws ((List.range 8).zip (ivNat a))
      = [a.iv.a, a.iv.b, a.iv.c, a.iv.d, a.iv.e, a.iv.f, a.iv.g, a.iv.h] := by
  match ws, hw with
  | [_, _, _, _, _, _, _, _], _ => cases a <;> rfl

/-! ## `Reset` -/

/-- Reset's size tests: `d.size == n` on a digest of size `size`. -/
theorem reset_size_test (S : State) (cd : Nat) (H : Spec.SHA512.Vars) (xs : List UInt8)
    (nx len size n : Nat) (hd : S.env.lookup "d" = some (.hptr cd []))
    (hc : nth? S.heap cd = some (digestValue H xs nx len size)) :
    evalExpr S (.bin .eq (.load (dFld "size")) (.lit n))
      = (coerceLit n (.i64 (Int64.ofNat size))).bind fun b => binVal .eq (.i64 (Int64.ofNat size)) b := by
  rw [evalExpr_bin_litr S .eq (.load (dFld "size")) n rfl nofun nofun, dFld,
    evalExpr_load_field S "d" "size" cd _ hd hc]
  rfl

/-- `if c { t } else { … }` with `c` true, inside a method: the block's
    scope closes on the method's frame. -/
theorem reset_ifT (st : State) (e : List (String × GoValue)) (hp hp' : List GoValue) (c : GoExpr)
    (t el : List GoStmt) (calls : Calls) (fuel : Nat)
    (hc : evalExpr (cSt st e hp) c = some (.bool true))
    (ht : evalStmtList (cSt st e hp) t calls fuel = .ok (cSt st e hp', .fallthrough)) :
    evalStmt (cSt st e hp) (.ifElse c t el) calls fuel = .ok (cSt st e hp', .fallthrough) := by
  rw [ifElse_true _ _ _ _ _ _ _ _ hc ht]
  simp only [cSt, scopeOut_self]

/-- `if c { … } else { el }` with `c` false, inside a method. -/
theorem reset_ifF (st : State) (e : List (String × GoValue)) (hp hp' : List GoValue) (c : GoExpr)
    (t el : List GoStmt) (calls : Calls) (fuel : Nat)
    (hc : evalExpr (cSt st e hp) c = some (.bool false))
    (he : evalStmtList (cSt st e hp) el calls fuel = .ok (cSt st e hp', .fallthrough)) :
    evalStmt (cSt st e hp) (.ifElse c t el) calls fuel = .ok (cSt st e hp', .fallthrough) := by
  rw [ifElse_false _ _ _ _ _ _ _ _ hc he]
  simp only [cSt, scopeOut_self]

/-- A one-statement list that falls through. -/
theorem reset_single_eq (S S' : State) (s : GoStmt) (calls : Calls) (fuel : Nat)
    (h : evalStmt S s calls fuel = .ok (S', .fallthrough)) :
    evalStmtList S [s] calls fuel = .ok (S', .fallthrough) := by
  rw [evalStmtList_cons _ _ _ _ _ _ h]; simp only [evalStmtList]

/-- Reset's eight stores for the algorithm `a`: the words become `a`'s
    initial hash value. -/
theorem branch_run (st : State) (e : List (String × GoValue)) (hp : List GoValue) (cd : Nat)
    (a : Spec.SHA512.Alg) (H : Spec.SHA512.Vars) (xs : List UInt8) (nx len size : Nat)
    (calls : Calls) (fuel : Nat)
    (hd : e.lookup "d" = some (.hptr cd [])) (hc : nth? hp cd = some (digestValue H xs nx len size)) :
    ∃ hp', setNth? hp cd (digestValue a.iv xs nx len size) = some hp' ∧
      evalStmtList (cSt st e hp) (storesH ((List.range 8).zip (ivNat a))) calls fuel
        = .ok (cSt st e hp', .fallthrough) := by
  rw [digestValue_eq_W] at hc
  have hb : ∀ p ∈ (List.range 8).zip (ivNat a),
      p.1 < [H.a, H.b, H.c, H.d, H.e, H.f, H.g, H.h].length ∧ p.1 < 2 ^ 64 ∧ p.2 < 2 ^ 64 := by
    intro p hp
    cases a <;> simp [ivNat, List.range_succ] at hp <;>
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨hp', hh, hs⟩ := storesH_run st e xs nx len size cd [] calls fuel hd _ _ hp hb hc
  refine ⟨hp', ?_, ?_⟩
  · rw [digestValue_eq_W, ← applyH_ivNat a [H.a, H.b, H.c, H.d, H.e, H.f, H.g, H.h] rfl]; exact hh
  · rw [← List.append_nil (storesH _), hs]; simp only [evalStmtList]

/-- Reset's last two stores: `d.nx = 0`, `d.len = 0`. -/
theorem zero_run (st : State) (e : List (String × GoValue)) (hp : List GoValue) (cd : Nat)
    (G : Spec.SHA512.Vars) (xs : List UInt8) (nx len size : Nat) (calls : Calls) (fuel : Nat)
    (hd : e.lookup "d" = some (.hptr cd [])) (hc : nth? hp cd = some (digestValue G xs nx len size)) :
    ∃ hp', setNth? hp cd (digestValue G xs 0 0 size) = some hp' ∧
      evalStmtList (cSt st e hp)
        [.store (dFld "nx") (.conv .int (.lit 0)), .store (dFld "len") (.conv .uint64 (.lit 0))]
        calls fuel = .ok (cSt st e hp', .fallthrough) := by
  obtain ⟨hp1, hh1⟩ := setNth?_of_nth? hp cd _ (digestValue G xs 0 len size) hc
  obtain ⟨hp2, hh2⟩ := setNth?_of_nth? hp1 cd (digestValue G xs 0 len size) (digestValue G xs 0 0 size)
    (by rw [nth?_setNth? _ _ _ _ _ hh1]; simp)
  refine ⟨hp2, by rw [← hh2, setNth?_setNth? _ _ _ _ _ hh1], ?_⟩
  have hc1 : nth? hp1 cd = some (digestValue G xs 0 len size) := by
    rw [nth?_setNth? _ _ _ _ _ hh1]; simp
  have h1 : evalStmt (cSt st e hp) (.store (dFld "nx") (.conv .int (.lit 0))) calls fuel
      = .ok (cSt st e hp1, .fallthrough) :=
    store_field_eq (cSt st e hp) "d" "nx" cd _ (.i64 0) (.i64 (Int64.ofNat nx)) _ _ hp1 calls fuel
      hd hc (by simp [evalExpr, litLike, coerceLitToType, coerceLit]) rfl rfl rfl rfl hh1
  have h2 : evalStmt (cSt st e hp1) (.store (dFld "len") (.conv .uint64 (.lit 0))) calls fuel
      = .ok (cSt st e hp2, .fallthrough) :=
    store_field_eq (cSt st e hp1) "d" "len" cd _ (.u64 0) (.u64 (UInt64.ofNat len)) _ _ hp2 calls
      fuel hd hc1
      (by simp [evalExpr, litLike, coerceLitToType, coerceLit]) rfl rfl rfl rfl hh2
  rw [evalStmtList_cons _ _ _ _ _ _ h1]; exact reset_single_eq _ _ _ _ _ h2

/-- Reset's `if` chain picks the branch of the digest's size. -/
theorem chain_run (st : State) (e : List (String × GoValue)) (hp : List GoValue) (cd : Nat)
    (a : Spec.SHA512.Alg) (H : Spec.SHA512.Vars) (xs : List UInt8) (nx len : Nat)
    (calls : Calls) (fuel : Nat)
    (hd : e.lookup "d" = some (.hptr cd []))
    (hc : nth? hp cd = some (digestValue H xs nx len a.size)) :
    ∃ hp', setNth? hp cd (digestValue a.iv xs nx len a.size) = some hp' ∧
      evalStmtList (cSt st e hp) resetBody calls fuel
        = evalStmtList (cSt st e hp')
            [.store (dFld "nx") (.conv .int (.lit 0)), .store (dFld "len") (.conv .uint64 (.lit 0))]
            calls fuel := by
  obtain ⟨hp', hh, hs⟩ := branch_run st e hp cd a H xs nx len a.size calls fuel hd hc
  refine ⟨hp', hh, ?_⟩
  have ht : ∀ n, evalExpr (cSt st e hp) (.bin .eq (.load (dFld "size")) (.lit n))
      = (coerceLit n (.i64 (Int64.ofNat a.size))).bind
          fun b => binVal .eq (.i64 (Int64.ofNat a.size)) b :=
    fun n => reset_size_test _ cd H xs nx len a.size n hd hc
  have hsn : ∀ s, evalStmt (cSt st e hp) s calls fuel = .ok (cSt st e hp', .fallthrough) →
      evalStmtList (cSt st e hp) (s :: [.store (dFld "nx") (.conv .int (.lit 0)),
        .store (dFld "len") (.conv .uint64 (.lit 0))]) calls fuel
        = evalStmtList (cSt st e hp')
            [.store (dFld "nx") (.conv .int (.lit 0)), .store (dFld "len") (.conv .uint64 (.lit 0))]
            calls fuel :=
    fun s h => evalStmtList_cons _ _ _ _ _ _ h
  unfold resetBody
  apply hsn
  cases a
  · exact reset_ifT _ _ _ _ _ _ _ _ _ (by rw [ht]; rfl) (by rw [setH_storesH]; exact hs)
  · refine reset_ifF _ _ _ _ _ _ _ _ _ (by rw [ht]; rfl) (reset_single_eq _ _ _ _ _ ?_)
    refine reset_ifF _ _ _ _ _ _ _ _ _ (by rw [ht]; rfl) (reset_single_eq _ _ _ _ _ ?_)
    refine reset_ifF _ _ _ _ _ _ _ _ _ (by rw [ht]; rfl) (reset_single_eq _ _ _ _ _ ?_)
    exact reset_ifT _ _ _ _ _ _ _ _ _ (by rw [ht]; rfl) (by rw [setH_storesH]; exact hs)
  · refine reset_ifF _ _ _ _ _ _ _ _ _ (by rw [ht]; rfl) (reset_single_eq _ _ _ _ _ ?_)
    exact reset_ifT _ _ _ _ _ _ _ _ _ (by rw [ht]; rfl) (by rw [setH_storesH]; exact hs)
  · refine reset_ifF _ _ _ _ _ _ _ _ _ (by rw [ht]; rfl) (reset_single_eq _ _ _ _ _ ?_)
    refine reset_ifF _ _ _ _ _ _ _ _ _ (by rw [ht]; rfl) (reset_single_eq _ _ _ _ _ ?_)
    exact reset_ifT _ _ _ _ _ _ _ _ _ (by rw [ht]; rfl) (by rw [setH_storesH]; exact hs)

/-- **`Reset` from any state.** `d.Reset()` on a digest of one of the four
    sizes, whatever its words, buffer, fill and length, gives the initial
    hash value of that size, `nx` and `len` zero, and the same buffer; no
    other cell of the heap changes, and nothing is returned. -/
theorem reset_eq (m : Nat) (st : State) (cd : Nat) (a : Spec.SHA512.Alg) (H : Spec.SHA512.Vars)
    (xs : List UInt8) (nx len : Nat)
    (hd : nth? st.heap cd = some (digestValue H xs nx len a.size)) :
    ∃ heap', setNth? st.heap cd (digestValue a.iv xs 0 0 a.size) = some heap' ∧
      invoke sha512Prog (callWith sha512Prog m) "Digest.Reset" [.hptr cd []] st
        = .ok (none, { st with heap := heap' }) := by
  have hdd : [("d", GoValue.hptr cd [])].lookup "d" = some (.hptr cd []) := by simp [List.lookup]
  obtain ⟨hp1, hh1, hs1⟩ := chain_run st [("d", .hptr cd [])] st.heap cd a H xs nx len
    (callWith sha512Prog m) defaultLoopFuel hdd hd
  obtain ⟨hp2, hh2, hs2⟩ := zero_run st [("d", .hptr cd [])] hp1 cd a.iv xs nx len a.size
    (callWith sha512Prog m) defaultLoopFuel hdd (by rw [nth?_setNth? _ _ _ _ _ hh1]; simp)
  refine ⟨hp2, by rw [← hh2, setNth?_setNth? _ _ _ _ _ hh1], ?_⟩
  have hb : evalStmts { st with env := [("d", .hptr cd [])], frames := st.frames ++ [st.env] }
      resetBody (callWith sha512Prog m) = .ok (cSt st [("d", .hptr cd [])] hp2, none) := by
    apply evalStmts_of_fallthrough
    show evalStmtList (cSt st [("d", .hptr cd [])] st.heap) _ _ _ = _
    rw [hs1, hs2]
  exact invoke_eq sha512Prog _ "Digest.Reset" { params := recvParams, body := resetBody }
    [.hptr cd []] st (cSt st [("d", .hptr cd [])] hp2) none [("d", .hptr cd [])]
    (by rw [lookup_reset, digestResetFn_eq]) reset_distinct rfl hb rfl

/-- The digest `Reset` leaves is on the streaming model of the empty
    message. -/
theorem reset_streaming (a : Spec.SHA512.Alg) (xs : List UInt8) (hx : xs.length = 128) :
    Streaming a [] a.iv xs 0 0 := by
  simp [Streaming, Spec.SHA512.absorb, Spec.SHA512.chunks, hx]

/-! ## `Size` and `BlockSize` -/

/-- **`Size`.** `d.Size()` returns the digest's size; the state is
    unchanged. -/
theorem size_eq (m : Nat) (st : State) (cd : Nat) (H : Spec.SHA512.Vars) (xs : List UInt8)
    (nx len size : Nat) (hd : nth? st.heap cd = some (digestValue H xs nx len size)) :
    invoke sha512Prog (callWith sha512Prog m) "Digest.Size" [.hptr cd []] st
      = .ok (some (.i64 (Int64.ofNat size)), st) := by
  have hb : evalStmts { st with env := [("d", .hptr cd [])], frames := st.frames ++ [st.env] }
      sizeBody (callWith sha512Prog m)
      = .ok (cSt st [("d", .hptr cd [])] st.heap, some (.i64 (Int64.ofNat size))) := by
    apply evalStmts_of_returned
    show evalStmtList (cSt st [("d", .hptr cd [])] st.heap) _ _ _ = _
    refine evalStmtList_ret _ _ _ _ _ _ _ (ret_eq _ _ _ _ _ ?_ ?_)
    · rw [dFld, evalExpr_load_field (cSt st [("d", .hptr cd [])] st.heap) "d" "size" cd _
        (by simp [cSt]) hd]; rfl
    · rfl
  exact invoke_eq sha512Prog _ "Digest.Size" { params := recvParams, body := sizeBody }
    [.hptr cd []] st (cSt st [("d", .hptr cd [])] st.heap) _ [("d", .hptr cd [])]
    (by rw [lookup_size, digestSizeFn_eq]) size_distinct rfl hb rfl

/-- **`BlockSize`.** `d.BlockSize()` returns 128; the state is unchanged. -/
theorem blockSize_eq (m : Nat) (st : State) (cd : Nat) :
    invoke sha512Prog (callWith sha512Prog m) "Digest.BlockSize" [.hptr cd []] st
      = .ok (some (.i64 128), st) := by
  have hb : evalStmts { st with env := [("d", .hptr cd [])], frames := st.frames ++ [st.env] }
      blockSizeBody (callWith sha512Prog m)
      = .ok (cSt st [("d", .hptr cd [])] st.heap, some (.i64 128)) := by
    apply evalStmts_of_returned
    show evalStmtList (cSt st [("d", .hptr cd [])] st.heap) _ _ _ = _
    refine evalStmtList_ret _ _ _ _ _ _ _ (ret_eq _ _ _ _ _ ?_ ?_)
    · simp [evalExpr, litLike, coerceLitToType, coerceLit]
    · rfl
  exact invoke_eq sha512Prog _ "Digest.BlockSize" { params := recvParams, body := blockSizeBody }
    [.hptr cd []] st (cSt st [("d", .hptr cd [])] st.heap) _ [("d", .hptr cd [])]
    (by rw [lookup_blockSize, digestBlockSizeFn_eq]) blockSize_distinct rfl hb rfl

end Go.Gate.Sha512Reset
