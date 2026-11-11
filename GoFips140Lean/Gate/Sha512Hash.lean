/-
  Gate/Sha512Hash.lean — `checkSum` and `Sum` return the FIPS 180-4 hash,
  and the four constructors' results.

  * `pad_arith`: `checkSum`'s padding count `t` brings `len + t + 16` to a
    multiple of 128 on both branches (`len % 128 < 112` and above), and
    `padlen_eq`: the bytes `checkSum` writes after the message are FIPS
    180-4's padding (§5.1.2) after the message. Both branches would make
    whole blocks at 111 bytes; the boundary at 112 is the one where `t`
    stays within `1 … 128`, so that `tmp[:t+16]` fits the 144-byte `tmp`
    (`padT_bounds`).
  * `checkSum`'s body in three parts, each rewritten with the statement
    lemmas of Compose/Slices.lean over a symbolic state: the first seven
    statements (`cs_front`), the length put after `t + 8` bytes, `Write` of
    the padding by `write_streaming` and the `d.nx != 0` check (`cs_mid`),
    and the digest bytes, one `BEPutUint64` per word (`cs_tail`,
    `puts_run`).
  * `checkSum_eq`: `d.checkSum()` on a digest on the streaming model of
    `msg` returns the 64 bytes of the hash words of `msg` (the last 16 zero
    for SHA-384, whose `checkSum` writes only six words), and changes no
    cell of the caller's heap but the digest's.
  * `sum_eq`: `d.Sum(in)`, `in` an empty slice over an empty cell (`nil`, as
    the harness passes it), returns a slice whose bytes are the FIPS 180-4
    hash of `msg`; the digest cell and every other cell of the caller's heap
    are left as they were (`Sum` works on a copy).
  * `shaNew_eq`: each constructor, from the canonical state, gives a fresh
    digest in cell 1 holding the variant's initial hash value.
  * `sha_hash` (and `sha384_hash`, `sha512_hash`, `sha512_224_hash`,
    `sha512_256_hash`): the harness's `New`, the message written in any
    split into pieces of at most `2^39` bytes, then `Sum(nil)`, returns the
    FIPS 180-4 hash of any message shorter than `2^61` bytes; by induction
    on the pieces (`steps_hash`), each `Write` by `write_streaming` and the
    final `Sum` by `sum_eq`.
-/
import GoFips140Lean.Gate.Sha512Write
import GoFips140Lean.Gate.Sha512Put
import GoFips140Lean.Gate.Indicator

namespace Go.Gate.Sha512Hash

open Go Go.Compose Go.Phase2.SHA512 Go.Gate.Sha512Body Go.Gate.Sha512Kernel Go.Gate.Sha512Block
  Go.Gate.Indicator
  Go.Gate.Sha512Write Go.Gate.Sha512Put Go.Gate.Sha512Deps

/-- The FIPS 180-4 algorithm a harness variant computes. -/
def _root_.Go.Phase2.SHA512.Variant.alg : Variant → Spec.SHA512.Alg
  | .sha384 => .sha384
  | .sha512 => .sha512
  | .sha512_224 => .sha512_224
  | .sha512_256 => .sha512_256

/-- `checkSum`'s padding count: the bytes from the message's end to the
    start of the 16-byte length. -/
def padT (len : Nat) : Nat := if len % 128 < 112 then 112 - len % 128 else 240 - len % 128

/-- The 64 bytes `checkSum` returns from the hash words `H`: all eight words
    big-endian, or for SHA-384 (size 48) the first six and 16 zero bytes. -/
def digestBytes (a : Spec.SHA512.Alg) (H : Spec.SHA512.Vars) : List UInt8 :=
  if a.size = 48 then (Spec.SHA512.varsBytes H).take 48 ++ List.replicate 16 0
  else Spec.SHA512.varsBytes H

/-! ## Tests -/

-- The padding count on both branches, at every length up to 300.
#guard (List.range 301).all fun len =>
  (len + (if len % 128 < 112 then 112 - len % 128 else 240 - len % 128) + 16) % 128 == 0
-- Both branches would make whole blocks at 111 bytes; the boundary is pinned
-- by `t` fitting `tmp`: `1 ≤ t ≤ 128`, so `t + 16 ≤ 144`, at every length.
#guard (List.range 301).all fun len => 1 ≤ padT len && padT len ≤ 128
-- And the padding written is FIPS 180-4's, at every length up to 300.
#guard (List.range 301).all fun n =>
  let msg := List.replicate n (7 : UInt8)
  0x80 :: List.replicate (padT n - 1) 0 ++ List.replicate 8 0 ++ beBytes (UInt64.ofNat (8 * n))
    == (Spec.SHA512.pad msg).drop msg.length

/-- A fresh digest of the algorithm `a`, its buffer zero. -/
def freshDigest (a : Spec.SHA512.Alg) : GoValue :=
  digestValue a.iv (List.replicate 128 0) 0 0 a.size

/-- The caller's state after `Write(msg)` on a fresh digest of `a` in cell 1
    (the message in cell 2), with the frames `fr` below it. -/
def afterWrite (a : Spec.SHA512.Alg) (msg : List UInt8) (fr : List (List (String × GoValue))) :
    Option State :=
  let st0 : State := { env := [("q", .i64 1)], store := ⟨fun _ => #[]⟩, frames := []
                     , heap := [kCell, freshDigest a, .arr (msg.map .u8)], globals := [("_K", 0)] }
  match invoke sha512Prog (callWith sha512Prog 4) "Digest.Write"
      [.hptr 1 [], .hslice 2 [] 0 msg.length msg.length] st0 with
  | .ok (_, st) => some { st with frames := fr }
  | .error _ => none

/-- `checkSum` from one frame deep (`Sum`'s), after `Write(msg)`: its value,
    and whether the caller's cells other than the digest's are unchanged. -/
def csRun (a : Spec.SHA512.Alg) (msg : List UInt8) : Option (GoValue × Bool) := do
  let st ← afterWrite a msg [[]]
  match invoke sha512Prog (callWith sha512Prog 5) "Digest.checkSum" [.hptr 1 []] st with
  | .ok (some v, st') =>
      some (v, st'.env == st.env && st'.frames == st.frames && st'.globals == st.globals &&
        st'.heap.length == st.heap.length + 2 && nth? st'.heap 0 == nth? st.heap 0 &&
        nth? st'.heap 2 == nth? st.heap 2)
  | _ => none

/-- `checkSum`'s value as the hash words of `msg` say it is. -/
def csWant (a : Spec.SHA512.Alg) (msg : List UInt8) : Option (GoValue × Bool) :=
  some (.arr ((digestBytes a (Spec.SHA512.hashWords a.iv msg)).map .u8), true)

-- The padding boundary: lengths 0, 3, 111 (one block), 112 (the length no
-- longer fits: two blocks), 127, 128 (a whole block written, buffer empty).
#guard csRun .sha512 (wBytes.take 0) == csWant .sha512 (wBytes.take 0)
#guard csRun .sha512 (wBytes.take 3) == csWant .sha512 (wBytes.take 3)
#guard csRun .sha512 (wBytes.take 111) == csWant .sha512 (wBytes.take 111)
#guard csRun .sha512 (wBytes.take 112) == csWant .sha512 (wBytes.take 112)
#guard csRun .sha512 (wBytes.take 127) == csWant .sha512 (wBytes.take 127)
#guard csRun .sha512 (wBytes.take 128) == csWant .sha512 (wBytes.take 128)
-- SHA-384 writes six words, the other three sizes all eight.
#guard csRun .sha384 (wBytes.take 112) == csWant .sha384 (wBytes.take 112)
#guard csRun .sha512_224 (wBytes.take 200) == csWant .sha512_224 (wBytes.take 200)
#guard csRun .sha512_256 (wBytes.take 5) == csWant .sha512_256 (wBytes.take 5)

/-- `Sum(nil)` after `Write(msg)`, `nil` an empty slice of an empty cell 3:
    the bytes of the slice returned, and whether every cell of the caller's
    heap (the digest's included), its frame and its globals are unchanged. -/
def sumRun (a : Spec.SHA512.Alg) (msg : List UInt8) : Option (List UInt8 × Bool) := do
  let st1 ← afterWrite a msg []
  let st := { st1 with heap := st1.heap ++ [.arr []] }
  match invoke sha512Prog (callWith sha512Prog 6) "Digest.Sum"
      [.hptr 1 [], .hslice 3 [] 0 0 0] st with
  | .ok (some r, st') =>
      let b ← sliceBytes? st' r
      some (b, st'.env == st.env && st'.frames == st.frames && st'.globals == st.globals &&
        st'.heap.take 4 == st.heap)
  | _ => none

-- FIPS 180-4's "abc" for each variant, and longer messages.
#guard sumRun .sha512 abc == some (Spec.SHA512.hash .sha512 abc, true)
#guard sumRun .sha384 abc == some (Spec.SHA512.hash .sha384 abc, true)
#guard sumRun .sha512_224 abc == some (Spec.SHA512.hash .sha512_224 abc, true)
#guard sumRun .sha512_256 abc == some (Spec.SHA512.hash .sha512_256 abc, true)
#guard sumRun .sha384 (wBytes.take 112) == some (Spec.SHA512.hash .sha384 (wBytes.take 112), true)
#guard sumRun .sha512 (wBytes.take 256) == some (Spec.SHA512.hash .sha512 (wBytes.take 256), true)
#guard sumRun .sha512_224 [] == some (Spec.SHA512.hash .sha512_224 [], true)

/-- `shaNew v` as `shaNew_eq` states it, field by field (`State` has no
    `BEq`). The store is a function, so it is compared at index 0 only
    (as Gate/Sha512Body.lean's `startState` guard does); the `kernel_rfl`s
    at the end of the file compare all of it. The guards stand next to
    them. -/
def newOk (v : Variant) : Bool :=
  match shaNew v with
  | some (d, st) =>
      d == .hptr 1 [] && st.env == [] && st.frames == [] && st.globals == [("_K", 0)] &&
      st.heap == [kCell, freshDigest v.alg] && (st.store.arrays 0).size == 0
  | none => false

/-! ## The padding -/

/-- **The padding boundary.** On both branches of `checkSum`'s `t`
    (`padT`), the message, `t` bytes and the 16-byte length make whole
    blocks. -/
theorem pad_arith (len : Nat) : (len + padT len + 16) % 128 = 0 := by
  unfold padT; split <;> omega

theorem padT_bounds (len : Nat) : 1 ≤ padT len ∧ padT len ≤ 128 := by
  unfold padT; split <;> omega

/-- A `Nat` below `2 ^ 64` shifted right by `k < 64`, truncated to a byte. -/
theorem shr_ofNat_toUInt8 (l k : Nat) (hl : l < 2 ^ 64) (hk : k < 64) :
    UInt8.ofNat (l >>> k) = (UInt64.ofNat l >>> UInt64.ofNat k).toUInt8 := by
  apply UInt8.toNat_inj.mp
  simp [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hl,
    Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt hk]

/-- FIPS 180-4's 128-bit length of a message below `2 ^ 64` bits: eight zero
    bytes, then the 64-bit length big-endian. -/
theorem lenBytes_eq (l : Nat) (hl : l < 2 ^ 64) :
    ((List.range 16).map fun i => UInt8.ofNat (l >>> (8 * (15 - i))))
      = List.replicate 8 0 ++ beBytes (UInt64.ofNat l) := by
  have z : ∀ k, 64 ≤ k → UInt8.ofNat (l >>> k) = 0 := by
    intro k hk
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hl
      (Nat.pow_le_pow_right (by omega) hk))]
    rfl
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil]
  simp [beBytes, u64_to_u8, z, shr_ofNat_toUInt8 l _ hl]

/-- **The padding `checkSum` writes** after the message (`0x80`, `t - 1`
    zero bytes, then the 128-bit bit length) is FIPS 180-4's (§5.1.2). -/
theorem padlen_eq (msg : List UInt8) (h : msg.length < 2 ^ 61) :
    0x80 :: List.replicate (padT msg.length - 1) 0 ++ List.replicate 8 0 ++
        beBytes (UInt64.ofNat (8 * msg.length))
      = (Spec.SHA512.pad msg).drop msg.length := by
  have ht : padT msg.length - 1 = (239 - msg.length % 128) % 128 := by
    unfold padT; split <;> omega
  simp only [Spec.SHA512.pad, List.append_assoc]
  rw [List.drop_left, lenBytes_eq _ (by omega), ht]
  simp

/-- The digest's bytes: the eight words big-endian. -/
theorem varsBytes_eq (H : Spec.SHA512.Vars) :
    Spec.SHA512.varsBytes H = beBytes H.a ++ beBytes H.b ++ beBytes H.c ++ beBytes H.d ++
      beBytes H.e ++ beBytes H.f ++ beBytes H.g ++ beBytes H.h := by
  simp [Spec.SHA512.varsBytes, beBytes, u64_to_u8, List.range, List.range.loop]

/-! ## Heap cells -/

theorem nth?_snoc_lt {α : Type} (l : List α) (x : α) (i : Nat) (h : i < l.length) :
    nth? (l ++ [x]) i = nth? l i := by
  rw [nth?_eq_getElem?, nth?_eq_getElem?, List.getElem?_append_left h]

theorem nth?_snoc_len {α : Type} (l : List α) (x : α) : nth? (l ++ [x]) l.length = some x := by
  rw [nth?_eq_getElem?]; simp

theorem setNth?_snoc {α : Type} (l : List α) (x y : α) :
    setNth? (l ++ [x]) l.length y = some (l ++ [y]) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [setNth?, ih]

/-- A change at a path below heap cell `c` changes that cell only. -/
theorem modP_heap_other {h h' : List GoValue} {c : Nat} {q : List Step}
    {f : GoValue → Option GoValue} (hm : modP (.arr h) (.idx c :: q) f = some (.arr h')) :
    h'.length = h.length ∧ ∀ i, i ≠ c → nth? h' i = nth? h i := by
  rcases modP_cons hm with ⟨es, i, x, e, es', h1, h2, _, _, h5, h6⟩ | ⟨_, _, _, _, _, h1, _⟩
  · cases h1; cases h2; cases h6
    refine ⟨setNth?_length _ _ _ _ h5, fun j hj => ?_⟩
    rw [nth?_setNth? _ _ _ _ _ h5]; simp [Ne.symm hj]
  · cases h1

theorem readPath_cell {h : List GoValue} {c : Nat} {v : GoValue}
    (hr : readPath (.arr h) [.idx c] = some v) : nth? h c = some v := by
  rw [readPath_arr] at hr
  cases hc : nth? h c <;> simp_all [readPath]

theorem readPath_of_cell {h : List GoValue} {c : Nat} {v : GoValue} (hc : nth? h c = some v) :
    readPath (.arr h) [.idx c] = some v := by
  rw [readPath_arr, hc]; rfl

theorem ptrsBelow_u8 (k : Nat) : ∀ bs : List UInt8, GoValue.ptrsBelowList k (bs.map .u8) = true
  | [] => rfl
  | _ :: bs => by simp [GoValue.ptrsBelowList, GoValue.ptrsBelow, ptrsBelow_u8 k bs]

/-! ## `uint64` arithmetic -/

theorem u64_mod128 (L : Nat) (h : L < 2 ^ 64) :
    UInt64.ofNat L % 128 = UInt64.ofNat (L % 128) := by
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_mod, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show L % 128 < 2 ^ 64 by omega)]

theorem u64_sub (a b : Nat) (hb : b ≤ a) (ha : a < 2 ^ 64) :
    UInt64.ofNat a - UInt64.ofNat b = UInt64.ofNat (a - b) := by
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_sub, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)]
  omega

theorem u64_shl3 (L : Nat) : UInt64.ofNat L <<< UInt64.ofNat 3 = UInt64.ofNat (8 * L) := by
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-! ## `checkSum`'s body -/

/-- A state inside a method called from `st`: frame `e`, heap `hp`. -/
def cSt (st : State) (e : List (String × GoValue)) (hp : List GoValue) : State :=
  { env := e, store := st.store, frames := st.frames ++ [st.env], heap := hp, globals := st.globals }

/-- The first seven statements: `len`, `tmp` with its `0x80`, `t`, `len <<= 3`
    and `padlen := tmp[:t+16]`. -/
def csFront : List GoStmt :=
  [ .define "len" (.load (dFld "len"))
  , .varDeclHeap "tmp" (.array 144 .byte)
  , .store (.idx (.deref (.var "tmp")) (.lit 0)) (.conv .byte (.lit 128))
  , .varDecl "t" .uint64
  , .ifElse (.bin .lt (.bin .mod (.var "len") (.lit 128)) (.lit 112))
      [.assign "t" (.bin .sub (.lit 112) (.bin .mod (.var "len") (.lit 128)))]
      [.assign "t" (.bin .sub (.lit 240) (.bin .mod (.var "len") (.lit 128)))]
  , .compound .shl "len" (.lit 3)
  , .define "padlen"
      (.slice (.addr (.deref (.var "tmp"))) (.lit 0) (.bin .add (.var "t") (.lit 16))) ]

/-- `BEPutUint64(padlen[t+8:], len)`. -/
def csPut : GoStmt :=
  .call "byteorder.BEPutUint64"
    [.slice (.var "padlen") (.bin .add (.var "t") (.lit 8)) (.len (.var "padlen")), .var "len"]

/-- `d.Write(padlen)`. -/
def csWrite : GoStmt := .call "Digest.Write" [.var "d", .var "padlen"]

/-- `if d.nx != 0 { panic(…) }`. -/
def csPanic : GoStmt := .ifPanic (.bin .ne (.load (dFld "nx")) (.lit 0)) "d.nx != 0"

/-- `var digest [64]byte`, on the heap. -/
def csDigest : GoStmt := .varDeclHeap "digest" (.array 64 .byte)

/-- The last two words, unless the size is 48. -/
def csSize : GoStmt := .ifElse (.bin .ne (.load (dFld "size")) (.lit 48)) [putH 6, putH 7] []

/-- `return digest`. -/
def csRet : GoStmt := .ret (.load (.deref (.var "digest")))

theorem checkSumBody_eq :
    checkSumBody = csFront ++ csPut :: csWrite :: csPanic :: csDigest ::
      ((List.range' 0 6).map putH ++ [csSize, csRet]) := rfl

/-- `tmp` after `tmp[0] = 0x80`. -/
def B0 : List UInt8 := 0x80 :: List.replicate 143 0

/-- The frame from `t` on: `t`, `tmp`, `len`, `d`. -/
def eT (cd N L t : Nat) : List (String × GoValue) :=
  [("t", .u64 (UInt64.ofNat t)), ("tmp", .hptr N []), ("len", .u64 (UInt64.ofNat L)),
   ("d", .hptr cd [])]

/-- The frame after `padlen`. -/
def eP (cd N L : Nat) : List (String × GoValue) :=
  ("padlen", .hslice N [] 0 (padT L + 16) 144) :: eT cd N (8 * L) (padT L)

/-- `l op t` for a `uint64` operand `l` that is not a bare constant. -/
theorem evalExpr_bin_lit_u64 (S : State) (op : GoBinOp) (l : GoExpr) (a : UInt64) (t : Nat)
    (hl : evalExpr S l = some (.u64 a)) (hl' : litLike l = none) (ht : t < 2 ^ 64)
    (hs : op ≠ .shl) (hs' : op ≠ .shr) :
    evalExpr S (.bin op l (.lit t)) = binVal op (.u64 a) (.u64 (UInt64.ofNat t)) := by
  cases op <;> simp_all [evalExpr, litLike, coerceLit]

/-- `t op l` for a `uint64` operand `l` that is not a bare constant. -/
theorem evalExpr_lit_bin_u64 (S : State) (op : GoBinOp) (l : GoExpr) (a : UInt64) (t : Nat)
    (hl : evalExpr S l = some (.u64 a)) (hl' : litLike l = none) (ht : t < 2 ^ 64)
    (hs : op ≠ .shl) (hs' : op ≠ .shr) :
    evalExpr S (.bin op (.lit t) l) = binVal op (.u64 (UInt64.ofNat t)) (.u64 a) := by
  cases op <;> simp_all [evalExpr, litLike, coerceLit]

/-- `len % 128` on a `uint64` local holding `L`. -/
theorem evalExpr_len_mod (S : State) (L : Nat) (hl : S.env.lookup "len" = some (.u64 (UInt64.ofNat L)))
    (hL : L < 2 ^ 64) :
    evalExpr S (.bin .mod (.var "len") (.lit 128)) = some (.u64 (UInt64.ofNat (L % 128))) := by
  rw [evalExpr_bin_lit_u64 S .mod (.var "len") _ 128 hl rfl (by omega) nofun nofun]
  simp [binVal, applyIntOp, u64Ops, u64_mod128 L hL]

/-- `if len%128 < 112 { t = 112 - len%128 } else { t = 240 - len%128 }`. -/
theorem cs_t (st : State) (calls : Calls) (fuel cd N L : Nat) (hp : List GoValue)
    (hL : L < 2 ^ 64) :
    evalStmt (cSt st (eT cd N L 0) hp) (csFront[4]'(by simp [csFront])) calls fuel
      = .ok (cSt st (eT cd N L (padT L)) hp, .fallthrough) := by
  have hm := evalExpr_len_mod (cSt st (eT cd N L 0) hp) L (by simp [cSt, eT, List.lookup]) hL
  have hr : L % 128 < 128 := Nat.mod_lt _ (by omega)
  have hc : evalExpr (cSt st (eT cd N L 0) hp)
      (.bin .lt (.bin .mod (.var "len") (.lit 128)) (.lit 112))
      = some (.bool (decide (L % 128 < 112))) := by
    rw [evalExpr_bin_lit_u64 _ .lt _ _ 112 hm rfl (by omega) nofun nofun]
    simp [binVal, applyIntOp, u64Ops, UInt64.lt_iff_toNat_lt,
      Nat.mod_eq_of_lt (show L % 128 < 2 ^ 64 by omega)]
  have hsub : ∀ k, L % 128 ≤ k → k < 2 ^ 64 → evalExpr (cSt st (eT cd N L 0) hp)
      (.bin .sub (.lit k) (.bin .mod (.var "len") (.lit 128)))
      = some (.u64 (UInt64.ofNat (k - L % 128))) := by
    intro k hk hk'
    rw [evalExpr_lit_bin_u64 _ .sub _ _ k hm rfl hk' nofun nofun]
    simp [binVal, applyIntOp, u64Ops, u64_sub k (L % 128) hk hk']
  by_cases h : L % 128 < 112
  · refine (ifElse_true _ (cSt st (eT cd N L (padT L)) hp) _ _ _ .fallthrough _ fuel
      (by rw [hc]; simp [h]) ?_).trans ?_
    · refine (evalStmtList_cons _ _ _ _ _ _ (assign_eq _ "t" _ (.u64 (UInt64.ofNat (padT L))) _
        calls fuel ?_ rfl rfl)).trans rfl
      rw [hsub 112 (by omega) (by omega)]
      simp [padT, h]
    · simp [cSt, eT, scopeOut]
  · refine (ifElse_false _ (cSt st (eT cd N L (padT L)) hp) _ _ _ .fallthrough _ fuel
      (by rw [hc]; simp [h]) ?_).trans ?_
    · refine (evalStmtList_cons _ _ _ _ _ _ (assign_eq _ "t" _ (.u64 (UInt64.ofNat (padT L))) _
        calls fuel ?_ rfl rfl)).trans rfl
      rw [hsub 240 (by omega) (by omega)]
      simp [padT, h]
    · simp [cSt, eT, scopeOut]

/-- **The first seven statements.** `len` is the digest's length times 8,
    `t` the padding count, and `padlen` the first `t + 16` bytes of a fresh
    144-byte cell starting with `0x80`. -/
theorem cs_front (st : State) (calls : Calls) (fuel cd : Nat) (H : Spec.SHA512.Vars)
    (xs : List UInt8) (nx L size : Nat)
    (hd : nth? st.heap cd = some (digestValue H xs nx L size)) (hL : L < 2 ^ 61)
    (rest : List GoStmt) :
    evalStmtList (cSt st [("d", .hptr cd [])] st.heap) (csFront ++ rest) calls fuel
      = evalStmtList (cSt st (eP cd st.heap.length L) (st.heap ++ [.arr (B0.map .u8)])) rest
          calls fuel := by
  simp only [eP]
  have hT := padT_bounds L
  let N := st.heap.length
  let z : GoValue := .arr (List.replicate 144 (.u8 0))
  let e2 : List (String × GoValue) :=
    [("tmp", .hptr N []), ("len", .u64 (UInt64.ofNat L)), ("d", .hptr cd [])]
  have h1 : evalStmt (cSt st [("d", .hptr cd [])] st.heap) (csFront[0]'(by simp [csFront]))
      calls fuel = .ok (cSt st (e2.drop 1) st.heap, .fallthrough) :=
    define_val_eq _ "len" _ (.u64 (UInt64.ofNat L)) calls fuel
      ((evalExpr_load_field (cSt st [("d", .hptr cd [])] st.heap) "d" "len" cd
        (digestFields H xs nx L size) (by simp [cSt]) hd).trans
        (by simp [digestFields, List.lookup])) rfl
  have h2 : evalStmt (cSt st (e2.drop 1) st.heap) (csFront[1]'(by simp [csFront])) calls fuel
      = .ok (cSt st e2 (st.heap ++ [z]), .fallthrough) :=
    varDeclHeap_eq _ "tmp" _ z calls fuel rfl
  have h3 : evalStmt (cSt st e2 (st.heap ++ [z])) (csFront[2]'(by simp [csFront])) calls fuel
      = .ok (cSt st e2 (st.heap ++ [.arr (B0.map .u8)]), .fallthrough) :=
    store_deref_idx_eq _ "tmp" N _ _ 0 (.u8 128) (.u8 0) (List.replicate 144 (.u8 0))
      (B0.map .u8) _ calls fuel (by simp [cSt, e2]) (nth?_snoc_len _ _)
      (by simp [natOperand, litLike]) (by simp [evalExpr, litLike, coerceLitToType, coerceLit])
      rfl rfl rfl rfl (setNth?_snoc _ _ _)
  have h4 : evalStmt (cSt st e2 (st.heap ++ [.arr (B0.map .u8)])) (csFront[3]'(by simp [csFront]))
      calls fuel = .ok (cSt st (eT cd N L 0) (st.heap ++ [.arr (B0.map .u8)]), .fallthrough) :=
    varDecl_val_eq _ "t" .uint64 (.u64 0) calls fuel rfl
  have h5 := cs_t st calls fuel cd N L (st.heap ++ [.arr (B0.map .u8)]) (by omega)
  have h6 : evalStmt (cSt st (eT cd N L (padT L)) (st.heap ++ [.arr (B0.map .u8)]))
      (csFront[5]'(by simp [csFront])) calls fuel
      = .ok (cSt st (eT cd N (8 * L) (padT L)) (st.heap ++ [.arr (B0.map .u8)]), .fallthrough) := by
    refine compound_eq _ .shl "len" (.lit 3) (.u64 (UInt64.ofNat (8 * L))) _ calls fuel ?_ rfl
    rw [evalExpr_shl_u64 _ (.var "len") (UInt64.ofNat L) 3 (by simp [evalExpr, cSt, eT, List.lookup])
      (by omega), u64_shl3]
  have h7 : evalStmt (cSt st (eT cd N (8 * L) (padT L)) (st.heap ++ [.arr (B0.map .u8)]))
      (csFront[6]'(by simp [csFront])) calls fuel
      = .ok (cSt st (("padlen", .hslice N [] 0 (padT L + 16) 144) :: eT cd N (8 * L) (padT L))
          (st.heap ++ [.arr (B0.map .u8)]), .fallthrough) := by
    refine define_val_eq _ "padlen" _ _ calls fuel ?_ rfl
    have := evalExpr_slice_deref
      (cSt st (eT cd N (8 * L) (padT L)) (st.heap ++ [GoValue.arr (B0.map GoValue.u8)]))
      "tmp" N (B0.map .u8) (.lit 0) (.bin .add (.var "t") (.lit 16)) 0 (padT L + 16)
      (by simp [cSt, eT, List.lookup]) (nth?_snoc_len st.heap (.arr (B0.map .u8)))
      (by simp [natOperand, litLike])
      (by
        refine (natOperand_u64 _ _ (UInt64.ofNat (padT L + 16)) ?_).trans ?_
        · rw [evalExpr_bin_lit_u64 _ .add (.var "t") (UInt64.ofNat (padT L)) 16
            (by simp [evalExpr, cSt, eT]) rfl (by omega) nofun nofun]
          simp [binVal, applyIntOp, u64Ops]
        · simp [Nat.mod_eq_of_lt (show padT L + 16 < 2 ^ 64 by omega)])
      (by omega) (by simp [B0]; omega)
    simpa [B0] using this
  rw [show csFront ++ rest = csFront[0] :: csFront[1] :: csFront[2] :: csFront[3] :: csFront[4] ::
      csFront[5] :: csFront[6] :: rest from rfl, evalStmtList_cons _ _ _ _ _ _ h1,
    evalStmtList_cons _ _ _ _ _ _ h2, evalStmtList_cons _ _ _ _ _ _ h3,
    evalStmtList_cons _ _ _ _ _ _ h4, evalStmtList_cons _ _ _ _ _ _ h5,
    evalStmtList_cons _ _ _ _ _ _ h6, evalStmtList_cons _ _ _ _ _ _ h7]

/-- `padlen` after `BEPutUint64(padlen[t+8:], len)`: `0x80`, zeros, then
    the bit length, as `padlen_eq` writes it. -/
theorem B1_take (T : Nat) (w : UInt64) (h1 : 1 ≤ T) (h2 : T ≤ 128) :
    (B0.take (0 + (T + 8)) ++ beBytes w ++ B0.drop (0 + (T + 8) + 8)).take (T + 16)
      = 0x80 :: List.replicate (T - 1) 0 ++ List.replicate 8 0 ++ beBytes w := by
  have hb : B0.take (0 + (T + 8)) = 0x80 :: List.replicate (T + 7) 0 := by
    rw [Nat.zero_add, show T + 8 = (T + 7) + 1 by omega, B0, List.take_succ_cons,
      List.take_replicate, Nat.min_eq_left (by omega)]
  have hl : (0x80 :: List.replicate (T + 7) (0 : UInt8) ++ beBytes w).length = T + 16 := by
    simp only [List.length_cons, List.length_append, List.length_replicate, beBytes_length]
  rw [hb, List.take_append_of_le_length (by omega)]
  rw [List.take_of_length_le (by omega)]
  rw [show T + 7 = (T - 1) + 8 by omega, ← List.replicate_append_replicate]
  simp

/-- The message and the padding `checkSum` writes are FIPS 180-4's padded
    message. -/
theorem pad_split (msg : List UInt8) : msg ++ (Spec.SHA512.pad msg).drop msg.length = Spec.SHA512.pad msg := by
  simp only [Spec.SHA512.pad, List.append_assoc, List.drop_left]

theorem pad_length_mod (msg : List UInt8) : (Spec.SHA512.pad msg).length % 128 = 0 := by
  simp only [Spec.SHA512.pad, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate, List.length_map, List.length_range]
  omega

/-- The model after the whole padded message: no bytes buffered and the hash
    words are FIPS 180-4's. -/
theorem stream_pad (a : Spec.SHA512.Alg) (msg : List UInt8) (H : Spec.SHA512.Vars)
    (xs : List UInt8) (nx len : Nat) (hs : Streaming a (Spec.SHA512.pad msg) H xs nx len) :
    H = Spec.SHA512.hashWords a.iv msg ∧ xs.length = 128 ∧ nx = 0 := by
  obtain ⟨hH, hx, -, hnx, -⟩ := hs
  have h0 := pad_length_mod msg
  refine ⟨?_, hx, by rw [hnx, h0]⟩
  rw [hH, show 128 * ((Spec.SHA512.pad msg).length / 128) = (Spec.SHA512.pad msg).length by omega,
    List.take_length]
  rfl

/-- **The length, the `Write` and the check.** `BEPutUint64` puts the bit
    length after `t + 8` bytes, `d.Write(padlen)` brings the digest to the
    whole padded message (the buffer empty, the words FIPS 180-4's), and
    `d.nx != 0` is false. -/
theorem cs_mid (m : Nat) (st : State) (g : List (String × Nat)) (fuel cd : Nat)
    (a : Spec.SHA512.Alg) (msg : List UInt8) (H : Spec.SHA512.Vars) (xs : List UInt8) (nx : Nat)
    (hfr : st.frames.length = 1) (hK : st.globals = ("_K", 0) :: g)
    (hK0 : nth? st.heap 0 = some kCell)
    (hd : nth? st.heap cd = some (digestValue H xs nx msg.length a.size))
    (hs : Streaming a msg H xs nx msg.length) (hm : msg.length < 2 ^ 61) (rest : List GoStmt) :
    ∃ xs' len' heap5, xs'.length = 128 ∧ heap5.length = st.heap.length + 1 ∧
      nth? heap5 cd = some (digestValue (Spec.SHA512.hashWords a.iv msg) xs' 0 len' a.size) ∧
      (∀ i, i ≠ cd → i < st.heap.length → nth? heap5 i = nth? st.heap i) ∧
      evalStmtList (cSt st (eP cd st.heap.length msg.length) (st.heap ++ [.arr (B0.map .u8)]))
          (csPut :: csWrite :: csPanic :: rest) (callWith sha512Prog (m + 4)) fuel
        = evalStmtList (cSt st (eP cd st.heap.length msg.length) heap5) rest
          (callWith sha512Prog (m + 4)) fuel := by
  let N := st.heap.length
  let L := msg.length
  let T := padT L
  let w : UInt64 := UInt64.ofNat (8 * L)
  have hT : 1 ≤ T ∧ T ≤ 128 := padT_bounds L
  have hN0 : 0 < N := nth?_lt _ _ _ hK0
  have hcdN : cd < N := nth?_lt _ _ _ hd
  let S7 := cSt st (eP cd N L) (st.heap ++ [GoValue.arr (B0.map GoValue.u8)])
  -- `BEPutUint64(padlen[t+8:], len)`
  have hB0 : B0.length = 144 := by simp [B0]
  obtain ⟨heap4, hmod, hread, hinv⟩ := bePutUint64_any' (m + 3) S7 N [] (0 + (T + 8))
    (T + 16 - (T + 8)) (144 - (T + 8)) B0 w (readPath_of_cell (nth?_snoc_len _ _)) (by omega)
    (by rw [hB0]; omega)
  have hpl7 : S7.env.lookup "padlen" = some (.hslice N [] 0 (T + 16) 144) := by
    simp [S7, cSt, eP, T, N]
  have ha : evalArgs S7
      [.slice (.var "padlen") (.bin .add (.var "t") (.lit 8)) (.len (.var "padlen")), .var "len"]
      = some [.hslice N [] (0 + (T + 8)) (T + 16 - (T + 8)) (144 - (T + 8)), .u64 w] := by
    have hsl := evalExpr_slice_hslice S7 "padlen" N [] 0 (T + 16) 144
      (.bin .add (.var "t") (.lit 8)) (.len (.var "padlen")) (T + 8) (T + 16) hpl7
      (by
        refine (natOperand_u64 _ _ (UInt64.ofNat (T + 8)) ?_).trans ?_
        · rw [evalExpr_bin_lit_u64 _ .add (.var "t") (UInt64.ofNat T) 8
            (by simp [evalExpr, S7, cSt, eP, eT, List.lookup, T, L]) rfl (by omega) nofun nofun]
          simp [binVal, applyIntOp, u64Ops]
        · simp [Nat.mod_eq_of_lt (show T + 8 < 2 ^ 64 by omega)])
      (natOperand_i64 _ _ (T + 16) (evalExpr_len_hslice _ "padlen" N [] 0 (T + 16) 144 hpl7
        (by omega)) (by omega)) (by omega) (by omega)
    simp only [evalArgs, hsl, Option.bind_eq_bind, Option.bind_some]
    simp [evalExpr, S7, cSt, eP, eT, List.lookup, w, L, T, N]
  have hput : evalStmt S7 csPut (callWith sha512Prog (m + 4)) fuel
      = .ok (cSt st (eP cd N L) heap4, .fallthrough) :=
    call_eq S7 _ _ _ _ none _ fuel ha hinv
  -- the heap after it
  obtain ⟨hl4, ho4⟩ := modP_heap_other hmod
  have hN4 := readPath_cell hread
  let B1 := B0.take (0 + (T + 8)) ++ beBytes w ++ B0.drop (0 + (T + 8) + 8)
  have hB1 : B1.length = 144 := by
    simp only [B1]; rw [splice_length B0 (0 + (T + 8)) w (by rw [hB0]; omega), hB0]
  -- `d.Write(padlen)`, the piece being FIPS 180-4's padding
  let piece : List UInt8 := 0x80 :: List.replicate (T - 1) 0 ++ List.replicate 8 0 ++ beBytes w
  have hpl : piece.length = T + 16 := by simp [piece, beBytes_length]; omega
  have hpc : piece = (Spec.SHA512.pad msg).drop msg.length := padlen_eq msg hm
  let S8 := cSt st (eP cd N L) heap4
  have hp : readRange S8 N [] 0 piece.length = some (piece.map .u8) := by
    rw [readRange_eq S8 N [] 0 piece.length _ (B1.map .u8) hN4 rfl (by simp [hB1, hpl]; omega)]
    rw [List.drop_zero, ← List.map_take, hpl, B1_take T w hT.1 hT.2]
  have hK04 : nth? heap4 0 = some kCell := by
    rw [ho4 0 (by omega)]; simp only [S7, cSt]; rw [nth?_snoc_lt _ _ 0 hN0]; exact hK0
  have hd4 : nth? heap4 cd = some (digestValue H xs nx msg.length a.size) := by
    rw [ho4 cd (by omega)]; simp only [S7, cSt]; rw [nth?_snoc_lt _ _ cd hcdN]; exact hd
  obtain ⟨H', xs', nx', len', heap5, hinvW, hset, hstr⟩ := write_streaming m S8 g cd N [] 0 144
    piece a msg H xs nx msg.length (Or.inr (by simp [S8, cSt, hfr])) hK hK04 hd4 hs hp
    (by omega) (by omega) (by omega)
  have haW : evalArgs S8 [.var "d", .var "padlen"] = some [.hptr cd [], .hslice N [] 0 piece.length 144] := by
    rw [hpl]; simp [evalArgs, evalExpr, S8, cSt, eP, eT, List.lookup, T, L, N]
  have hwrite : evalStmt S8 csWrite (callWith sha512Prog (m + 4)) fuel
      = .ok (cSt st (eP cd N L) heap5, .fallthrough) :=
    call_eq S8 _ _ _ _ _ _ fuel haW hinvW
  rw [hpc, pad_split] at hstr
  obtain ⟨hH', hx', hnx'⟩ := stream_pad a msg H' xs' nx' len' hstr
  subst hH' hnx'
  have hd5 := nth?_of_setNth? hset
  -- `if d.nx != 0 { panic }`
  have hpanic : evalStmt (cSt st (eP cd N L) heap5) csPanic (callWith sha512Prog (m + 4)) fuel
      = .ok (cSt st (eP cd N L) heap5, .fallthrough) := by
    refine ifPanic_false _ _ _ _ fuel ?_
    rw [evalExpr_bin_lit _ .ne (.load (dFld "nx")) (Int64.ofNat 0) 0
      ((evalExpr_load_field _ "d" "nx" cd (digestFields _ xs' 0 len' a.size)
        (by simp [cSt, eP, eT, List.lookup]) hd5).trans (by simp [digestFields, List.lookup]))
      rfl (by omega) nofun nofun]
    rfl
  refine ⟨xs', len', heap5, hx', ?_, hd5, ?_, ?_⟩
  · rw [setNth?_length _ _ _ _ hset]
    show heap4.length = _
    rw [hl4]; simp [S7, cSt, N]
  · intro i hi hiN
    rw [nth?_of_setNth?_ne hset hi]
    show nth? heap4 i = _
    rw [ho4 i (by omega)]; simp only [S7, cSt]; rw [nth?_snoc_lt _ _ i hiN]
  · rw [evalStmtList_cons _ _ _ _ _ _ hput, evalStmtList_cons _ _ _ _ _ _ hwrite,
      evalStmtList_cons _ _ _ _ _ _ hpanic]

/-! ### The digest bytes -/

/-- The eight hash words, in order. -/
def wordsOf (H : Spec.SHA512.Vars) : List UInt64 := [H.a, H.b, H.c, H.d, H.e, H.f, H.g, H.h]

/-- `digest` after the words `ws` are written: their bytes, then zeros. -/
def dBytes (ws : List UInt64) : List UInt8 :=
  ws.flatMap beBytes ++ List.replicate (64 - 8 * ws.length) 0

theorem flatMap_beBytes_length : ∀ ws : List UInt64, (ws.flatMap beBytes).length = 8 * ws.length
  | [] => rfl
  | w :: ws => by
      simp only [List.flatMap_cons, List.length_append, beBytes_length, flatMap_beBytes_length ws,
        List.length_cons]
      omega

theorem dBytes_length (ws : List UInt64) (h : ws.length ≤ 8) : (dBytes ws).length = 64 := by
  simp only [dBytes, List.length_append, flatMap_beBytes_length, List.length_replicate]; omega

/-- One more word written. -/
theorem dBytes_snoc (ws : List UInt64) (w : UInt64) (h : ws.length < 8) :
    (dBytes ws).take (8 * ws.length) ++ beBytes w ++ (dBytes ws).drop (8 * ws.length + 8)
      = dBytes (ws ++ [w]) := by
  have hl := flatMap_beBytes_length ws
  simp only [dBytes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, List.length_singleton]
  rw [List.take_left' hl, List.drop_append, List.drop_eq_nil_of_le (by omega),
    List.nil_append, hl, List.drop_replicate,
    show 64 - 8 * ws.length - (8 * ws.length + 8 - 8 * ws.length) = 64 - 8 * (ws.length + 1)
      by omega, List.append_assoc]

/-- The digest's `h` field. -/
theorem digest_h (H : Spec.SHA512.Vars) :
    [GoValue.u64 H.a, .u64 H.b, .u64 H.c, .u64 H.d, .u64 H.e, .u64 H.f, .u64 H.g, .u64 H.h]
      = (wordsOf H).map .u64 := rfl

/-- `BEPutUint64(digest[8k:], d.h[k])`: word `k` written after the words
    `ws`. -/
theorem put_step (n : Nat) (st : State) (e : List (String × GoValue)) (hp : List GoValue)
    (fuel Dc cd : Nat) (H : Spec.SHA512.Vars) (xs : List UInt8) (nx len size : Nat)
    (ws : List UInt64) (k : Nat) (hk : k < 8) (hws : ws.length = k)
    (hdig : e.lookup "digest" = some (.hptr Dc [])) (hdd : e.lookup "d" = some (.hptr cd []))
    (hcd : nth? hp cd = some (digestValue H xs nx len size))
    (hD : nth? hp Dc = some (.arr ((dBytes ws).map .u8))) :
    ∃ hp', evalStmt (cSt st e hp) (putH k) (callWith sha512Prog (n + 1)) fuel
        = .ok (cSt st e hp', .fallthrough) ∧
      nth? hp' Dc = some (.arr ((dBytes (ws ++ [(wordsOf H).getD k 0])).map .u8)) ∧
      hp'.length = hp.length ∧ ∀ i, i ≠ Dc → nth? hp' i = nth? hp i := by
  have hlen : (dBytes ws).length = 64 := dBytes_length ws (by omega)
  let w := (wordsOf H).getD k 0
  obtain ⟨hp', hmod, hread, hinv⟩ := bePutUint64_any' n (cSt st e hp) Dc [] (8 * k) (64 - 8 * k)
    (64 - 8 * k) (dBytes ws) w (readPath_of_cell hD) (by omega) (by omega)
  have hw : nth? ((wordsOf H).map GoValue.u64) k = some (.u64 w) := by
    obtain _ | _ | _ | _ | _ | _ | _ | _ | k := k <;> first | rfl | omega
  have ha : evalArgs (cSt st e hp)
      [.slice (.addr (.deref (.var "digest"))) (.lit (8 * k)) (.lit 64), .load (dH k)]
      = some [.hslice Dc [] (8 * k) (64 - 8 * k) (64 - 8 * k), .u64 w] := by
    have hs := evalExpr_slice_deref (cSt st e hp) "digest" Dc ((dBytes ws).map .u8) (.lit (8 * k))
      (.lit 64) (8 * k) 64 hdig hD (by simp [natOperand, litLike]; omega)
      (by simp [natOperand, litLike]) (by omega) (by simp [hlen])
    have hl := evalExpr_load_field_idx (cSt st e hp) "d" "h" cd (digestFields H xs nx len size)
      ((wordsOf H).map .u64) (.lit k) k hdd hcd rfl (by simp [natOperand, litLike]; omega)
    simp only [List.length_map, hlen] at hs
    simp only [evalArgs, hs, dH, dFld, hl, hw, Option.bind_eq_bind, Option.bind_some]
  refine ⟨hp', call_eq _ _ _ _ _ none _ fuel ha hinv, ?_, ?_⟩
  · rw [readPath_cell hread, ← dBytes_snoc ws w (by omega), hws]
  · exact modP_heap_other hmod

/-- The words `k`, …, `k + cnt - 1` written, one `BEPutUint64` each. -/
theorem puts_run (n : Nat) (st : State) (e : List (String × GoValue)) (fuel Dc cd : Nat)
    (H : Spec.SHA512.Vars) (xs : List UInt8) (nx len size : Nat) (rest : List GoStmt)
    (hdig : e.lookup "digest" = some (.hptr Dc [])) (hdd : e.lookup "d" = some (.hptr cd []))
    (hne : Dc ≠ cd) :
    ∀ (cnt k : Nat) (ws : List UInt64) (hp : List GoValue), k + cnt ≤ 8 → ws.length = k →
      nth? hp cd = some (digestValue H xs nx len size) →
      nth? hp Dc = some (.arr ((dBytes ws).map .u8)) →
      ∃ hp', evalStmtList (cSt st e hp) ((List.range' k cnt).map putH ++ rest)
          (callWith sha512Prog (n + 1)) fuel
        = evalStmtList (cSt st e hp') rest (callWith sha512Prog (n + 1)) fuel ∧
        nth? hp' Dc = some (.arr ((dBytes (ws ++ ((wordsOf H).drop k).take cnt)).map .u8)) ∧
        hp'.length = hp.length ∧ ∀ i, i ≠ Dc → nth? hp' i = nth? hp i
  | 0, k, ws, hp, _, _, _, hD => ⟨hp, rfl, by simpa using hD, rfl, fun _ _ => rfl⟩
  | cnt + 1, k, ws, hp, hk, hws, hcd, hD => by
      obtain ⟨hp1, h1, hD1, hl1, ho1⟩ := put_step n st e hp fuel Dc cd H xs nx len size ws k
        (by omega) hws hdig hdd hcd hD
      obtain ⟨hp2, h2, hD2, hl2, ho2⟩ := puts_run n st e fuel Dc cd H xs nx len size rest hdig hdd
        hne cnt (k + 1) (ws ++ [(wordsOf H).getD k 0]) hp1 (by omega) (by simp [hws])
        (by rw [ho1 cd (Ne.symm hne)]; exact hcd) hD1
      refine ⟨hp2, ?_, ?_, by rw [hl2, hl1], fun i hi => by rw [ho2 i hi, ho1 i hi]⟩
      · rw [List.range'_succ, List.map_cons, List.cons_append, evalStmtList_cons _ _ _ _ _ _ h1, h2]
      · have hk8 : k < (wordsOf H).length := by simp [wordsOf]; omega
        rw [hD2, List.drop_eq_getElem_cons hk8, List.take_succ_cons, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hk8, Option.getD_some, List.append_assoc, List.singleton_append]

/-- `if d.size != 48 { … }`'s condition. -/
theorem size_cond (S : State) (cd : Nat) (H : Spec.SHA512.Vars) (xs : List UInt8) (nx len : Nat)
    (a : Spec.SHA512.Alg) (hdd : S.env.lookup "d" = some (.hptr cd []))
    (hcd : nth? S.heap cd = some (digestValue H xs nx len a.size)) :
    evalExpr S (.bin .ne (.load (dFld "size")) (.lit 48)) = some (.bool (decide (a.size ≠ 48))) := by
  rw [evalExpr_bin_lit S .ne (.load (dFld "size")) (Int64.ofNat a.size) 48
    ((evalExpr_load_field S "d" "size" cd (digestFields H xs nx len a.size) hdd hcd).trans
      (by simp [digestFields, List.lookup])) rfl (by omega) nofun nofun]
  cases a <;> rfl

theorem dBytes_all (H : Spec.SHA512.Vars) :
    dBytes ([] ++ ((wordsOf H).drop 0).take 6 ++ ((wordsOf H).drop 6).take 2)
      = Spec.SHA512.varsBytes H := by
  simp [dBytes, wordsOf, varsBytes_eq]

theorem dBytes_six (H : Spec.SHA512.Vars) :
    dBytes ([] ++ ((wordsOf H).drop 0).take 6)
      = (Spec.SHA512.varsBytes H).take 48 ++ List.replicate 16 0 := by
  have h6 : (beBytes H.a ++ beBytes H.b ++ beBytes H.c ++ beBytes H.d ++ beBytes H.e ++
      beBytes H.f).length = 48 := by simp [beBytes_length]
  rw [varsBytes_eq, show beBytes H.a ++ beBytes H.b ++ beBytes H.c ++ beBytes H.d ++
      beBytes H.e ++ beBytes H.f ++ beBytes H.g ++ beBytes H.h
      = (beBytes H.a ++ beBytes H.b ++ beBytes H.c ++ beBytes H.d ++ beBytes H.e ++
        beBytes H.f) ++ (beBytes H.g ++ beBytes H.h) by simp, List.take_left' h6]
  simp [dBytes, wordsOf]

/-- **The digest bytes.** `var digest [64]byte`, the six words, the last two
    unless the size is 48, and `return digest`. -/
theorem cs_tail (m : Nat) (st : State) (e : List (String × GoValue)) (hp : List GoValue)
    (fuel cd : Nat) (a : Spec.SHA512.Alg) (Hw : Spec.SHA512.Vars) (xs : List UInt8) (len : Nat)
    (hdd : e.lookup "d" = some (.hptr cd []))
    (hcd : nth? hp cd = some (digestValue Hw xs 0 len a.size)) :
    ∃ e' hp', evalStmtList (cSt st e hp)
        (csDigest :: ((List.range' 0 6).map putH ++ [csSize, csRet])) (callWith sha512Prog (m + 4))
        fuel = .ok (cSt st e' hp', .returned (some (.arr ((digestBytes a Hw).map .u8)))) ∧
      hp.length ≤ hp'.length ∧ ∀ i, i < hp.length → nth? hp' i = nth? hp i := by
  let Dc := hp.length
  have hcdD : cd < Dc := nth?_lt _ _ _ hcd
  let e1 := ("digest", GoValue.hptr Dc []) :: e
  have hdig1 : e1.lookup "digest" = some (.hptr Dc []) := by simp [e1, List.lookup]
  have hdd1 : e1.lookup "d" = some (.hptr cd []) := by simp [e1, List.lookup, hdd]
  have hdecl : evalStmt (cSt st e hp) csDigest (callWith sha512Prog (m + 4)) fuel
      = .ok (cSt st e1 (hp ++ [.arr ((dBytes []).map .u8)]), .fallthrough) :=
    varDeclHeap_eq _ "digest" _ _ _ fuel rfl
  obtain ⟨hp6, h6, hD6, hl6, ho6⟩ := puts_run (m + 3) st e1 fuel Dc cd Hw xs 0 len a.size
    [csSize, csRet] hdig1 hdd1 (by omega) 6 0 [] (hp ++ [.arr ((dBytes []).map .u8)]) (by omega) rfl
    (by rw [nth?_snoc_lt _ _ _ hcdD]; exact hcd) (nth?_snoc_len _ _)
  have hret : ∀ (hq : List GoValue) (bs : List UInt8), nth? hq Dc = some (.arr (bs.map .u8)) →
      evalStmtList (cSt st e1 hq) [csRet] (callWith sha512Prog (m + 4)) fuel
        = .ok (cSt st e1 hq, .returned (some (.arr (bs.map .u8)))) := by
    intro hq bs hq'
    refine evalStmtList_ret _ _ _ _ _ _ _ (ret_eq _ _ _ _ fuel ?_ ?_)
    · rw [evalExpr_load_deref _ "digest" Dc hdig1]; exact hq'
    · simp [GoValue.ptrsBelow, ptrsBelow_u8]
  have hkeep : ∀ hq : List GoValue, hq.length = hp.length + 1 →
      (∀ i, i ≠ Dc → nth? hq i = nth? (hp ++ [.arr ((dBytes []).map .u8)]) i) →
      hp.length ≤ hq.length ∧ ∀ i, i < hp.length → nth? hq i = nth? hp i := by
    intro hq hl ho
    exact ⟨by omega, fun i hi => by rw [ho i (by omega), nth?_snoc_lt _ _ _ hi]⟩
  have hcd6 : nth? hp6 cd = some (digestValue Hw xs 0 len a.size) := by
    rw [ho6 cd (by omega), nth?_snoc_lt _ _ _ hcdD]; exact hcd
  have hsz := size_cond (cSt st e1 hp6) cd Hw xs 0 len a hdd1 hcd6
  by_cases h48 : a.size = 48
  · refine ⟨e1, hp6, ?_, hkeep hp6 (by simp [hl6]) ho6⟩
    have hsize : evalStmt (cSt st e1 hp6) csSize (callWith sha512Prog (m + 4)) fuel
        = .ok (cSt st e1 hp6, .fallthrough) :=
      (ifElse_false _ (cSt st e1 hp6) _ _ _ .fallthrough _ fuel (by rw [hsz]; simp [h48])
        rfl).trans (by simp [cSt, scopeOut])
    rw [evalStmtList_cons _ _ _ _ _ _ hdecl, h6, evalStmtList_cons _ _ _ _ _ _ hsize,
      hret hp6 _ hD6, dBytes_six]
    simp [digestBytes, h48]
  · obtain ⟨hp8, h8, hD8, hl8, ho8⟩ := puts_run (m + 3) st e1 fuel Dc cd Hw xs 0 len a.size []
      hdig1 hdd1 (by omega) 2 6 ([] ++ ((wordsOf Hw).drop 0).take 6) hp6 (by omega) rfl hcd6 hD6
    refine ⟨e1, hp8, ?_, hkeep hp8 (by simp [hl8, hl6])
      (fun i hi => by rw [ho8 i hi, ho6 i hi])⟩
    have hsize : evalStmt (cSt st e1 hp6) csSize (callWith sha512Prog (m + 4)) fuel
        = .ok (cSt st e1 hp8, .fallthrough) :=
      (ifElse_true _ (cSt st e1 hp8) _ _ _ .fallthrough _ fuel (by rw [hsz]; simp [h48])
        (h8.trans rfl)).trans (by simp [cSt, scopeOut])
    rw [evalStmtList_cons _ _ _ _ _ _ hdecl, h6, evalStmtList_cons _ _ _ _ _ _ hsize,
      hret hp8 _ hD8, dBytes_all]
    simp [digestBytes, h48]

/-! ### The call -/

#guard allDistinct (recvParams.map Prod.fst) &&
  addrShadowFree (recvParams.map Prod.fst) checkSumBody
kernel_rfl checkSum_distinct :
    (allDistinct (recvParams.map Prod.fst) &&
      addrShadowFree (recvParams.map Prod.fst) checkSumBody) = true

/-- **`checkSum` is the FIPS 180-4 hash.** `d.checkSum()` on a digest at
    `cd` on the streaming model of `msg`, from a caller one frame deep
    (`Sum`'s) with `_K` first in the globals and its cell first in the heap,
    returns the 64 bytes of the hash words of `msg` (for SHA-384 the first
    48, then 16 zero bytes, as Go's `checkSum` leaves them), adds cells to the
    heap and changes no cell of the caller's but the digest's. A message is
    below `2 ^ 61` bytes: Go's `len <<= 3` counts its bits in 64. -/
theorem checkSum_eq (m : Nat) (st : State) (g : List (String × Nat)) (cd : Nat)
    (a : Spec.SHA512.Alg) (msg : List UInt8) (H : Spec.SHA512.Vars) (xs : List UInt8)
    (nx : Nat) (hfr : st.frames.length = 1)
    (hK : st.globals = ("_K", 0) :: g) (hK0 : nth? st.heap 0 = some kCell)
    (hd : nth? st.heap cd = some (digestValue H xs nx msg.length a.size))
    (hs : Streaming a msg H xs nx msg.length) (hm : msg.length < 2 ^ 61) :
    ∃ heap',
      invoke sha512Prog (callWith sha512Prog (m + 4)) "Digest.checkSum" [.hptr cd []] st
        = .ok (some (.arr ((digestBytes a (Spec.SHA512.hashWords a.iv msg)).map .u8)),
            { st with heap := heap' }) ∧
      st.heap.length ≤ heap'.length ∧
      ∀ i, i ≠ cd → i < st.heap.length → nth? heap' i = nth? st.heap i := by
  obtain ⟨xs', len', heap5, -, hl5, hd5, ho5, hmid⟩ := cs_mid m st g defaultLoopFuel cd a msg H xs
    nx hfr hK hK0 hd hs hm (csDigest :: ((List.range' 0 6).map putH ++ [csSize, csRet]))
  obtain ⟨e', hpF, htail, hlF, hoF⟩ := cs_tail m st (eP cd st.heap.length msg.length) heap5
    defaultLoopFuel cd a (Spec.SHA512.hashWords a.iv msg) xs' len'
    (by simp [eP, eT, List.lookup]) hd5
  refine ⟨hpF, ?_, by omega, fun i hi hiN => by rw [hoF i (by omega), ho5 i hi hiN]⟩
  have hb : evalStmts { st with env := [("d", .hptr cd [])], frames := st.frames ++ [st.env] }
      checkSumBody (callWith sha512Prog (m + 4))
      = .ok (cSt st e' hpF, some (.arr ((digestBytes a (Spec.SHA512.hashWords a.iv msg)).map .u8))) := by
    apply evalStmts_of_returned
    rw [checkSumBody_eq]
    show evalStmtList (cSt st [("d", .hptr cd [])] st.heap) _ _ _ = _
    rw [cs_front st _ _ cd H xs nx msg.length a.size hd hm, hmid]
    exact htail
  exact invoke_eq sha512Prog _ "Digest.checkSum" { params := recvParams, body := checkSumBody } _ st
    (cSt st e' hpF) _ _ (by rw [lookup_checkSum, digestCheckSumFn_eq]) checkSum_distinct rfl hb rfl

/-! ## `Sum` -/

-- `Sum` calls `fips140.RecordApproved`, which is DECLARED, not derived
-- (Phase2/Indicator.lean: a no-op on the functional state, written by hand
-- from its documented behaviour). The lookup is stated by value, so no
-- statement names the declared definition. `recordApproved_eq` rests on it
-- (through `indicatorNoop_of_lookup`); `sum_eq_of` takes the no-op as the
-- hypothesis `IndicatorNoop` and does not; `sum_eq` and the hash theorems
-- built on it discharge that hypothesis through `recordApproved_eq`.
-- Tests/SHA512Indicator.lean pins which proofs use the declared body.
#guard sameFn (sha512Prog.lookup "fips140.RecordApproved") (some { params := [], body := [] })
kernel_rfl lookup_recordApproved :
    sha512Prog.lookup "fips140.RecordApproved" = some { params := [], body := [] }

#guard allDistinct (["d", "in"]) && addrShadowFree ["d", "in"] sumBody
kernel_rfl sum_distinct : (allDistinct ["d", "in"] && addrShadowFree ["d", "in"] sumBody) = true

/-- `fips140.RecordApproved()` changes nothing. This rests on the declared
    no-op `fips140.RecordApproved` (`lookup_recordApproved`), not on Go
    source; `lookup_recordApproved` identifies the linked entry with the empty
    function (kernel-checked), `indicatorNoop_of_lookup` runs it, and this
    theorem joins them. -/
theorem recordApproved_eq (n : Nat) (S : State) :
    callWith sha512Prog (n + 1) "fips140.RecordApproved" [] S = .ok (none, S) :=
  indicatorNoop_of_lookup sha512Prog lookup_recordApproved n S

theorem any_hasPtr_u8 : ∀ bs : List UInt8, (bs.map GoValue.u8).any GoValue.hasPtr = false
  | [] => rfl
  | b :: bs => by
      show (GoValue.hasPtr (.u8 b) || (bs.map GoValue.u8).any GoValue.hasPtr) = false
      rw [any_hasPtr_u8 bs]; rfl

theorem all_sameKind_u8 (b : UInt8) :
    ∀ bs : List UInt8, (bs.map GoValue.u8).all (sameKind (.u8 b)) = true
  | [] => rfl
  | c :: bs => by
      show (sameKind (.u8 b) (.u8 c) && (bs.map GoValue.u8).all (sameKind (.u8 b))) = true
      rw [all_sameKind_u8 b bs]; rfl

/-- Bytes may be appended to an empty slice. -/
theorem appendKindOk_u8 : ∀ bs : List UInt8, appendKindOk none (bs.map .u8) = true
  | [] => rfl
  | b :: bs => by
      show (!((b :: bs).map GoValue.u8).any GoValue.hasPtr &&
        (bs.map GoValue.u8).all (sameKind (.u8 b))) = true
      rw [any_hasPtr_u8, all_sameKind_u8]; rfl

/-- The bytes of a heap slice over a whole array of bytes. -/
theorem sliceBytes_cell (st : State) (c : Nat) (q : List Step) (bs : List UInt8) (v0 : GoValue)
    (cap : Nat) (hc : nth? st.heap c = some v0) (hq : readPath v0 q = some (.arr (bs.map .u8))) :
    sliceBytes? st (.hslice c q 0 bs.length cap) = some bs := by
  simp only [sliceBytes?, readRange_eq st c q 0 bs.length v0 _ hc hq (by simp), List.drop_zero,
    Option.bind_some]
  clear hq hc
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [List.mapM_cons, ih]

theorem varsBytes_length (H : Spec.SHA512.Vars) : (Spec.SHA512.varsBytes H).length = 64 := by
  simp [varsBytes_eq, beBytes_length]

theorem digestBytes_length (a : Spec.SHA512.Alg) (H : Spec.SHA512.Vars) :
    (digestBytes a H).length = 64 := by
  unfold digestBytes; split <;> simp [varsBytes_length]

/-- The first `size` bytes of what `checkSum` returns are the hash. -/
theorem digestBytes_take (a : Spec.SHA512.Alg) (H : Spec.SHA512.Vars) :
    (digestBytes a H).take a.size = (Spec.SHA512.varsBytes H).take a.size := by
  cases a
  · show ((Spec.SHA512.varsBytes H).take 48 ++ List.replicate 16 0).take 48 = _
    exact List.take_left' (by simp [varsBytes_length])
  all_goals rfl

/-- `Sum`'s frame after `d0 := new(Digest)`: `d0`, `d`, `in`. -/
def eS (cd cin N : Nat) : List (String × GoValue) :=
  [("d0", .hptr N []), ("d", .hptr cd []), ("in", .hslice cin [] 0 0 0)]

/-- **`Sum` returns the FIPS 180-4 hash.** `d.Sum(in)` on a digest at `cd`
    on the streaming model of `msg`, `in` an empty slice over an empty cell
    (`nil`, as the harness passes it), from a caller with no frame below it,
    `_K` first in the globals and its cell first in the heap, returns a slice
    whose bytes are the hash of `msg`; the caller's frame, frames and globals
    and every cell of its heap (the digest's included: `Sum` works on a copy)
    are as they were. (The conjuncts on cell `cd`, cell 0 and the globals
    follow from the last two; they are kept for callers that want them by
    name.)

    `Sum` calls `fips140.RecordApproved` first. This form takes what that
    call does as the hypothesis `hra : IndicatorNoop sha512Prog` (it returns
    nothing and changes nothing modelled; Go's function sets only the
    per-goroutine FIPS service indicator), so its proof does not use the
    declared body. `sum_eq` discharges the hypothesis. The hypothesis is a
    closed true proposition about `sha512Prog`, so this form is not a theorem
    about any other indicator implementation. -/
theorem sum_eq_of (hra : IndicatorNoop sha512Prog) (m : Nat) (st : State)
    (g : List (String × Nat)) (cd cin : Nat)
    (a : Spec.SHA512.Alg) (msg : List UInt8) (H : Spec.SHA512.Vars) (xs : List UInt8)
    (nx : Nat) (hfr : st.frames.length = 0)
    (hK : st.globals = ("_K", 0) :: g) (hK0 : nth? st.heap 0 = some kCell)
    (hd : nth? st.heap cd = some (digestValue H xs nx msg.length a.size))
    (hs : Streaming a msg H xs nx msg.length) (hm : msg.length < 2 ^ 61)
    (hin : nth? st.heap cin = some (.arr [])) :
    ∃ r st',
      invoke sha512Prog (callWith sha512Prog (m + 5)) "Digest.Sum"
          [.hptr cd [], .hslice cin [] 0 0 0] st = .ok (some r, st') ∧
      sliceBytes? st' r = some (Spec.SHA512.hash a msg) ∧
      nth? st'.heap cd = nth? st.heap cd ∧ nth? st'.heap 0 = nth? st.heap 0 ∧
      st'.globals = st.globals ∧ st' = { st with heap := st'.heap } ∧
      ∀ i, i < st.heap.length → nth? st'.heap i = nth? st.heap i := by
  obtain ⟨-, hx, -, -, -⟩ := id hs
  let N := st.heap.length
  have hN0 : 0 < N := nth?_lt _ _ _ hK0
  have hcdN : cd < N := nth?_lt _ _ _ hd
  have hcinN : cin < N := nth?_lt _ _ _ hin
  let calls := callWith sha512Prog (m + 5)
  let fuel := defaultLoopFuel
  let D := digestValue H xs nx msg.length a.size
  let z : GoValue := digestValue ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ (List.replicate 128 0) 0 0 0
  let e0 : List (String × GoValue) := [("d", .hptr cd []), ("in", .hslice cin [] 0 0 0)]
  -- `fips140.RecordApproved()`
  have h1 : evalStmt (cSt st e0 st.heap) (.call "fips140.RecordApproved" []) calls fuel
      = .ok (cSt st e0 st.heap, .fallthrough) :=
    call_eq _ _ _ _ [] none calls fuel rfl (hra (m + 4) _)
  -- `d0 := new(Digest)`; `*d0 = *d`
  have h2 : evalStmt (cSt st e0 st.heap) (.define "d0" (.newObj digestT)) calls fuel
      = .ok (cSt st (eS cd cin N) (st.heap ++ [z]), .fallthrough) :=
    define_newObj_eq _ "d0" digestT z calls fuel rfl
  have h3 : evalStmt (cSt st (eS cd cin N) (st.heap ++ [z]))
      (.store (.deref (.var "d0")) (.load (.deref (.var "d")))) calls fuel
      = .ok (cSt st (eS cd cin N) (st.heap ++ [D]), .fallthrough) := by
    refine store_deref_eq _ "d0" N _ D z _ calls fuel rfl (nth?_snoc_len _ _) ?_ ?_ ?_
      (setNth?_snoc _ _ _)
    · rw [evalExpr_load_deref _ "d" cd rfl]
      show nth? (st.heap ++ [z]) cd = _
      rw [nth?_snoc_lt _ _ _ hcdN]; exact hd
    · simp [D, GoValue.hasPtr, digestValue, GoValue.ptrsBelow, GoValue.ptrsBelowFields,
        GoValue.ptrsBelowList, ptrsBelow_u8]
    · simp only [z, D, digestValue, sameKind, sameKindFields, sameKindList, Bool.and_true,
        Bool.true_and, beq_self_eq_true]
      exact Go.Gate.Sha512Put.sameKindList_u8 _ _ (by simp [hx])
  -- `%t0 := d0.checkSum()`
  have hd0 : nth? (st.heap ++ [D]) N = some (digestValue H xs nx msg.length a.size) := nth?_snoc_len _ _
  obtain ⟨hC, hcs, hlC, hoC⟩ := checkSum_eq m (cSt st (eS cd cin N) (st.heap ++ [D])) g N a msg H
    xs nx (by simp [cSt, hfr]) hK (by simp only [cSt]; rw [nth?_snoc_lt _ _ _ hN0]; exact hK0)
    hd0 hs hm
  let bytes := digestBytes a (Spec.SHA512.hashWords a.iv msg)
  let v : GoValue := .arr (bytes.map .u8)
  let e4 := ("%t0", v) :: eS cd cin N
  have h4 : evalStmt (cSt st (eS cd cin N) (st.heap ++ [D]))
      (.callTo (some (.var "%t0")) "Digest.checkSum" [.var "d0"]) calls fuel
      = .ok (cSt st e4 hC, .fallthrough) :=
    callTo_fresh_eq _ (cSt st (eS cd cin N) hC) "%t0" _ _ [.hptr N []] v calls fuel rfl hcs
      (by simp [cSt, eS, List.lookup]) (by simp [v, GoValue.ptrsBelow, ptrsBelow_u8])
  -- the caller's cells after it
  have hlC' : N + 1 ≤ hC.length := by simpa [cSt] using hlC
  have hoC' : ∀ i, i < N → nth? hC i = nth? st.heap i := fun i hi => by
    rw [hoC i (by omega) (by simp [cSt]; omega)]
    show nth? (st.heap ++ [D]) i = _
    rw [nth?_snoc_lt _ _ _ hi]
  -- `var hash [64]byte`; `*hash = %t0`
  let Hc := hC.length
  let z64 : GoValue := .arr ((List.replicate 64 (0 : UInt8)).map .u8)
  let e5 := ("hash", GoValue.hptr Hc []) :: e4
  have h5 : evalStmt (cSt st e4 hC) (.varDeclHeap "hash" (.array 64 .byte)) calls fuel
      = .ok (cSt st e5 (hC ++ [z64]), .fallthrough) :=
    varDeclHeap_eq _ "hash" _ z64 calls fuel rfl
  have hbl : bytes.length = 64 := digestBytes_length _ _
  have h6 : evalStmt (cSt st e5 (hC ++ [z64])) (.store (.deref (.var "hash")) (.var "%t0")) calls fuel
      = .ok (cSt st e5 (hC ++ [v]), .fallthrough) :=
    store_deref_eq _ "hash" Hc _ v z64 _ calls fuel rfl (nth?_snoc_len _ _)
      (by simp [evalExpr, cSt, e5, e4, List.lookup])
      (by simp [v, GoValue.hasPtr, GoValue.ptrsBelow, ptrsBelow_u8])
      (Go.Gate.Sha512Put.sameKindList_u8 _ _ (by simp [hbl])) (setNth?_snoc _ _ _)
  -- `%t1 := append(in, hash[:d.size]...)`
  have hcd6 : nth? (hC ++ [v]) cd = some D := by
    rw [nth?_snoc_lt _ _ _ (by omega), hoC' cd hcdN]; exact hd
  have hsz : a.size ≤ 64 := by cases a <;> simp [Spec.SHA512.Alg.size]
  have hsz0 : 0 < a.size := by cases a <;> simp [Spec.SHA512.Alg.size]
  have hsrc : evalExpr (cSt st e5 (hC ++ [v]))
      (.slice (.addr (.deref (.var "hash"))) (.lit 0) (.load (dFld "size")))
      = some (.hslice Hc [] 0 a.size 64) := by
    have := evalExpr_slice_deref (cSt st e5 (hC ++ [v])) "hash" Hc (bytes.map .u8) (.lit 0)
      (.load (dFld "size")) 0 a.size rfl (nth?_snoc_len _ _) (by simp [natOperand, litLike])
      (natOperand_i64 _ _ a.size ((evalExpr_load_field _ "d" "size" cd
        (digestFields H xs nx msg.length a.size) (by simp [cSt, e5, e4, eS, List.lookup]) hcd6).trans
        (by simp [digestFields, List.lookup])) (by omega)) (by omega) (by simp [hbl, hsz])
    simpa [hbl] using this
  let vs := (bytes.take a.size).map GoValue.u8
  have hr : readRange (cSt st e5 (hC ++ [v])) Hc [] 0 a.size = some vs := by
    rw [readRange_eq _ Hc [] 0 a.size v (bytes.map .u8) (nth?_snoc_len _ _) rfl (by simp [hbl, hsz])]
    simp [vs, List.map_take]
  have hvl : vs.length = a.size := by simp [vs, hbl, hsz]
  have h7 := appendSpread_empty_eq (cSt st e5 (hC ++ [v])) "%t1" "in" _ cin Hc [] 0 a.size 64 vs
    calls fuel (by simp [cSt, e5, e4, eS, List.lookup])
    (by show nth? (hC ++ [v]) cin = _
        rw [nth?_snoc_lt _ _ _ (by omega), hoC' cin hcinN]; exact hin) hsrc hr
    (fun h => by rw [h] at hvl; simp at hvl; omega) (appendKindOk_u8 _)
    (by simp [cSt, e5, e4, eS, List.lookup])
  let hF := hC ++ [v] ++ [.strct [(grownField, .arr vs)]]
  let r : GoValue := .hslice (hC ++ [v]).length [.fld grownField] 0 vs.length vs.length
  let e7 := ("%t1", r) :: e5
  have h8 : evalStmt (cSt st e7 hF) (.ret (.var "%t1")) calls fuel
      = .ok (cSt st e7 hF, .returned (some r)) :=
    ret_eq _ _ _ calls fuel (by simp [evalExpr, cSt, e7]) rfl
  -- the body, and the call
  have hb : evalStmts { st with env := e0, frames := st.frames ++ [st.env] } sumBody calls
      = .ok (cSt st e7 hF, some r) := by
    apply evalStmts_of_returned
    show evalStmtList (cSt st e0 st.heap) _ _ _ = _
    rw [show sumBody = [.call "fips140.RecordApproved" [], .define "d0" (.newObj digestT),
        .store (.deref (.var "d0")) (.load (.deref (.var "d"))),
        .callTo (some (.var "%t0")) "Digest.checkSum" [.var "d0"],
        .varDeclHeap "hash" (.array 64 .byte), .store (.deref (.var "hash")) (.var "%t0"),
        .appendSpread (.var "%t1") (.var "in")
          (.slice (.addr (.deref (.var "hash"))) (.lit 0) (.load (dFld "size"))),
        .ret (.var "%t1")] from rfl,
      evalStmtList_cons _ _ _ _ _ _ h1, evalStmtList_cons _ _ _ _ _ _ h2,
      evalStmtList_cons _ _ _ _ _ _ h3, evalStmtList_cons _ _ _ _ _ _ h4,
      evalStmtList_cons _ _ _ _ _ _ h5, evalStmtList_cons _ _ _ _ _ _ h6,
      evalStmtList_cons _ _ _ _ _ _ h7]
    exact evalStmtList_ret _ _ _ _ _ _ _ h8
  have hinv := invoke_eq sha512Prog calls "Digest.Sum"
    { params := [("d", .ptr digestT), ("in", .slice .byte)], body := sumBody }
    [.hptr cd [], .hslice cin [] 0 0 0] st (cSt st e7 hF) (some r) e0
    (by rw [lookup_sum, digestSumFn_eq]) sum_distinct rfl hb rfl
  -- what the caller sees
  have hkeep : ∀ i, i < N → nth? hF i = nth? st.heap i := fun i hi => by
    rw [nth?_snoc_lt _ _ _ (by simp; omega), nth?_snoc_lt _ _ _ (by omega), hoC' i hi]
  refine ⟨r, { st with heap := hF }, hinv, ?_, hkeep cd hcdN, hkeep 0 hN0, rfl, rfl, hkeep⟩
  rw [show r = .hslice (hC ++ [v]).length [.fld grownField] 0 (bytes.take a.size).length
      vs.length by simp [r, vs]]
  rw [sliceBytes_cell { st with heap := hF } _ _ (bytes.take a.size) _ _ (nth?_snoc_len _ _)
    (by simp [vs, readPath, List.lookup])]
  simp only [bytes, digestBytes_take]
  rfl

/-- **`Sum` returns the FIPS 180-4 hash** (`sum_eq_of`, with the indicator
    hypothesis discharged by `recordApproved_eq`). The statement is
    `sum_eq_of`'s without `hra`.

    This rests on the declared no-op `fips140.RecordApproved`, which `Sum`
    calls first: the theorem says something about Go only as far as that
    declaration matches Go's documented behaviour (it sets only the
    per-goroutine FIPS service indicator). -/
theorem sum_eq (m : Nat) (st : State) (g : List (String × Nat)) (cd cin : Nat)
    (a : Spec.SHA512.Alg) (msg : List UInt8) (H : Spec.SHA512.Vars) (xs : List UInt8)
    (nx : Nat) (hfr : st.frames.length = 0)
    (hK : st.globals = ("_K", 0) :: g) (hK0 : nth? st.heap 0 = some kCell)
    (hd : nth? st.heap cd = some (digestValue H xs nx msg.length a.size))
    (hs : Streaming a msg H xs nx msg.length) (hm : msg.length < 2 ^ 61)
    (hin : nth? st.heap cin = some (.arr [])) :
    ∃ r st',
      invoke sha512Prog (callWith sha512Prog (m + 5)) "Digest.Sum"
          [.hptr cd [], .hslice cin [] 0 0 0] st = .ok (some r, st') ∧
      sliceBytes? st' r = some (Spec.SHA512.hash a msg) ∧
      nth? st'.heap cd = nth? st.heap cd ∧ nth? st'.heap 0 = nth? st.heap 0 ∧
      st'.globals = st.globals ∧ st' = { st with heap := st'.heap } ∧
      ∀ i, i < st.heap.length → nth? st'.heap i = nth? st.heap i :=
  sum_eq_of (fun n S => recordApproved_eq n S) m st g cd cin a msg H xs nx hfr hK hK0 hd hs hm hin

/-! ## The constructors

  Each constructor, run from the canonical state, is a closed computation:
  the `#guard newOk v` before each `kernel_rfl` checks it by evaluation,
  field by field (the store at index 0 only, it being a function), and the
  kernel checks the same equation in full (`State` has no `DecidableEq`, so
  `kernel_rfl`). -/

#guard newOk .sha384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl shaNew_sha384 : shaNew .sha384 = some (.hptr 1 [], { canonSt with
    heap := [kCell, digestValue Spec.SHA512.iv384 (List.replicate 128 0) 0 0 48] })

#guard newOk .sha512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl shaNew_sha512 : shaNew .sha512 = some (.hptr 1 [], { canonSt with
    heap := [kCell, digestValue Spec.SHA512.iv512 (List.replicate 128 0) 0 0 64] })

#guard newOk .sha512_224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl shaNew_sha512_224 : shaNew .sha512_224 = some (.hptr 1 [], { canonSt with
    heap := [kCell, digestValue Spec.SHA512.iv512_224 (List.replicate 128 0) 0 0 28] })

#guard newOk .sha512_256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl shaNew_sha512_256 : shaNew .sha512_256 = some (.hptr 1 [], { canonSt with
    heap := [kCell, digestValue Spec.SHA512.iv512_256 (List.replicate 128 0) 0 0 32] })

/-- **The constructors.** `New384()` (or the variant's constructor) from the
    canonical state returns a pointer to cell 1, a fresh digest holding the
    variant's FIPS 180-4 initial hash value, an empty buffer and its size;
    nothing else changes. -/
theorem shaNew_eq (v : Variant) :
    shaNew v = some (.hptr 1 [], { canonSt with
      heap := [kCell, digestValue v.alg.iv (List.replicate 128 0) 0 0 v.alg.size] }) := by
  cases v
  · exact shaNew_sha384
  · exact shaNew_sha512
  · exact shaNew_sha512_224
  · exact shaNew_sha512_256

/-! ## The hash from the harness

  A fresh digest, any split of the message into `Write` calls, then `Sum`:
  the harness returns the FIPS 180-4 hash. The hypotheses are the explicit
  fuel bound (each `Write` runs its block loop under the default loop fuel
  `2^32`, so a piece has at most `2^39` bytes, `2^32` blocks of 128) and the
  length bound `checkSum`'s `len <<= 3` imposes. -/

/-- The bytes `s, s+1, …, s+n-1`, each mod 256. -/
def pattern (s n : Nat) : List UInt8 := (List.range' s n).map UInt8.ofNat

-- FIPS 180-4's "abc", one write, for each variant.
#guard shaRun .sha512 [.write abc, .sum] == some [Spec.SHA512.sha512 abc]
#guard shaRun .sha384 [.write abc, .sum] == some [Spec.SHA512.sha384 abc]
#guard shaRun .sha512_224 [.write abc, .sum] == some [Spec.SHA512.sha512_224 abc]
#guard shaRun .sha512_256 [.write abc, .sum] == some [Spec.SHA512.sha512_256 abc]
-- No write at all: the empty message.
#guard shaRun .sha512 [.sum] == some [Spec.SHA512.sha512 []]
-- 257 bytes in four writes, one of them empty, across block boundaries.
#guard shaRun .sha384 [.write (pattern 0 100), .write (pattern 100 100), .write [],
  .write (pattern 200 57), .sum] == some [Spec.SHA512.sha384 (pattern 0 257)]
#guard shaRun .sha512_256 [.write (pattern 0 128), .write (pattern 128 1), .write (pattern 129 111),
  .sum] == some [Spec.SHA512.sha512_256 (pattern 0 240)]

/-- `shaSum` by the result of its `Sum` call. -/
theorem shaSum_of (d : GoValue) (st : State) (r : GoValue) (st' : State)
    (h : invoke sha512Prog (callWith sha512Prog 6) "Digest.Sum" [d, .hslice st.heap.length [] 0 0 0]
      { st with heap := st.heap ++ [.arr []] } = .ok (some r, st')) :
    shaSum d st = (sliceBytes? st' r).map (·, st') := by
  unfold shaSum; dsimp only; rw [show shaFuel = 6 + 1 from rfl, runProg, h]

/-- `shaWrite` by the result of its `Write` call, when that returns
    `len(msg)` and a nil error. -/
theorem shaWrite_of (d : GoValue) (msg : List UInt8) (st st' : State)
    (h : invoke sha512Prog (callWith sha512Prog 6) "Digest.Write"
      [d, .hslice st.heap.length [] 0 msg.length msg.length]
      { st with heap := st.heap ++ [byteCell msg] }
      = .ok (some (.strct [("%r0", .i64 (Int64.ofNat msg.length)), ("%r1", .err none)]), st')) :
    shaWrite d msg st = some st' := by
  unfold shaWrite; dsimp only; rw [show shaFuel = 6 + 1 from rfl, runProg, h]
  simp only [beq_self_eq_true, ite_true]

/-- The harness's steps from any state with no frame below it, `_K` first
    in the globals and its cell first in the heap, and a digest at cell 1
    on the streaming model of `pre`: the writes of `pieces`, then `Sum`,
    return the hash of `pre` followed by the pieces. -/
theorem steps_hash (a : Spec.SHA512.Alg) (pieces : List (List UInt8)) (g : List (String × Nat))
    (pre : List UInt8) (st : State) (H : Spec.SHA512.Vars) (xs : List UInt8) (nx : Nat)
    (hfr : st.frames.length = 0) (hK : st.globals = ("_K", 0) :: g)
    (h0 : nth? st.heap 0 = some kCell)
    (h1 : nth? st.heap 1 = some (digestValue H xs nx pre.length a.size))
    (hs : Streaming a pre H xs nx pre.length) (hpc : ∀ p ∈ pieces, p.length ≤ 2 ^ 39)
    (hm : (pre ++ pieces.flatten).length < 2 ^ 61) :
    runSteps (.hptr 1 []) st (pieces.map Go.Phase2.SHA512.Step.write ++ [.sum])
      = some [Spec.SHA512.hash a (pre ++ pieces.flatten)] := by
  induction pieces generalizing pre st H xs nx with
  | nil =>
    have hN1 : 1 < st.heap.length := nth?_lt _ _ _ h1
    have hm' : pre.length < 2 ^ 61 := by simpa using hm
    obtain ⟨r, st', hinv, hb, -⟩ := sum_eq 1 { st with heap := st.heap ++ [.arr []] } g 1
      st.heap.length a pre H xs nx hfr hK
      (by show nth? (st.heap ++ [.arr []]) 0 = _; rw [nth?_snoc_lt _ _ _ (by omega)]; exact h0)
      (by show nth? (st.heap ++ [.arr []]) 1 = _; rw [nth?_snoc_lt _ _ _ hN1]; exact h1)
      hs hm' (nth?_snoc_len _ _)
    have hsum : shaSum (.hptr 1 []) st = some (Spec.SHA512.hash a pre, st') := by
      rw [shaSum_of (.hptr 1 []) st r st' hinv, hb]; rfl
    simp [runSteps, hsum]
  | cons p ps ih =>
    have hN1 : 1 < st.heap.length := nth?_lt _ _ _ h1
    have hpl : p.length ≤ 2 ^ 39 := hpc p (by simp)
    have hps : ∀ q ∈ ps, q.length ≤ 2 ^ 39 := fun q hq => hpc q (by simp [hq])
    let st1 : State := { st with heap := st.heap ++ [byteCell p] }
    have hrd : readRange st1 st.heap.length [] 0 p.length = some (p.map .u8) := by
      rw [readRange_eq _ st.heap.length [] 0 p.length (byteCell p) (p.map .u8) (nth?_snoc_len _ _)
        rfl (by simp)]
      rw [List.drop_zero, List.take_of_length_le (by simp)]
    obtain ⟨H', xs', nx', len', heap', hinv, hset, hs'⟩ := write_streaming 3 st1 g 1
      st.heap.length [] 0 p.length p a pre H xs nx pre.length (Or.inl hfr) hK
      (by show nth? (st.heap ++ [byteCell p]) 0 = _; rw [nth?_snoc_lt _ _ _ (by omega)]; exact h0)
      (by show nth? (st.heap ++ [byteCell p]) 1 = _; rw [nth?_snoc_lt _ _ _ hN1]; exact h1)
      hs hrd (Nat.le_refl _) (by omega) hpl
    have hlen : len' = (pre ++ p).length := hs'.2.2.2.2
    subst hlen
    have hw : shaWrite (.hptr 1 []) p st = some { st1 with heap := heap' } :=
      shaWrite_of (.hptr 1 []) p st { st1 with heap := heap' } hinv
    have h0' : nth? heap' 0 = some kCell := by
      rw [nth?_setNth? _ _ _ _ _ hset]
      show nth? (st.heap ++ [byteCell p]) 0 = _
      rw [nth?_snoc_lt _ _ _ (by omega)]; exact h0
    have h1' : nth? heap' 1 = some (digestValue H' xs' nx' (pre ++ p).length a.size) := by
      rw [nth?_setNth? _ _ _ _ _ hset]; simp
    have hm' : (pre ++ p ++ ps.flatten).length < 2 ^ 61 := by
      simpa [List.append_assoc] using hm
    have := ih (pre ++ p) { st1 with heap := heap' } H' xs' nx' hfr hK h0' h1' hs' hps hm'
    simp only [List.map_cons, List.cons_append, runSteps, hw, Option.bind_eq_bind,
      Option.bind_some]
    rw [this, List.flatten_cons, List.append_assoc]

/-- **The hash from the harness.** For each variant, a fresh digest from
    its constructor, the message written in any number of pieces of at most
    `2^39` bytes each, then `Sum(nil)`: the one sum returned is the FIPS
    180-4 hash of the whole message, provided it is shorter than `2^61`
    bytes.

    Only one trailing `Sum` is covered: neither several sums nor a `Write`
    after `Sum` (which Go allows, `Sum` working on a copy); see `sha_steps`,
    Gate/Sha512Steps.lean, for any sequence. Through
    `sum_eq`, the theorem rests on the declared no-op
    `fips140.RecordApproved` (`recordApproved_eq`). Neither bound comes
    from FIPS 180-4: `2^39` is from the evaluator's default loop fuel
    (`defaultLoopFuel`, 2^32 blocks of 128 bytes per `Write`), and `2^61`
    from Go's `len <<= 3`, the message length in bits as a `uint64`. -/
theorem sha_hash (v : Variant) (pieces : List (List UInt8)) (hp : ∀ p ∈ pieces, p.length ≤ 2 ^ 39)
    (hm : pieces.flatten.length < 2 ^ 61) :
    shaRun v (pieces.map Go.Phase2.SHA512.Step.write ++ [.sum])
      = some [Spec.SHA512.hash v.alg pieces.flatten] := by
  have hs : Streaming v.alg [] v.alg.iv (List.replicate 128 0) 0 0 := by
    refine ⟨rfl, by simp, by simp, rfl, rfl⟩
  have := steps_hash v.alg pieces [] []
    { canonSt with heap := [kCell, digestValue v.alg.iv (List.replicate 128 0) 0 0 v.alg.size] }
    v.alg.iv (List.replicate 128 0) 0 rfl rfl rfl rfl hs hp (by simpa using hm)
  rw [List.nil_append] at this
  simp only [shaRun, shaNew_eq, Option.bind_eq_bind, Option.bind_some]
  exact this

/-- SHA-384 from the harness. -/
theorem sha384_hash (pieces : List (List UInt8)) (hp : ∀ p ∈ pieces, p.length ≤ 2 ^ 39)
    (hm : pieces.flatten.length < 2 ^ 61) :
    shaRun .sha384 (pieces.map Go.Phase2.SHA512.Step.write ++ [.sum])
      = some [Spec.SHA512.sha384 pieces.flatten] :=
  sha_hash .sha384 pieces hp hm

/-- SHA-512 from the harness. -/
theorem sha512_hash (pieces : List (List UInt8)) (hp : ∀ p ∈ pieces, p.length ≤ 2 ^ 39)
    (hm : pieces.flatten.length < 2 ^ 61) :
    shaRun .sha512 (pieces.map Go.Phase2.SHA512.Step.write ++ [.sum])
      = some [Spec.SHA512.sha512 pieces.flatten] :=
  sha_hash .sha512 pieces hp hm

/-- SHA-512/224 from the harness. -/
theorem sha512_224_hash (pieces : List (List UInt8)) (hp : ∀ p ∈ pieces, p.length ≤ 2 ^ 39)
    (hm : pieces.flatten.length < 2 ^ 61) :
    shaRun .sha512_224 (pieces.map Go.Phase2.SHA512.Step.write ++ [.sum])
      = some [Spec.SHA512.sha512_224 pieces.flatten] :=
  sha_hash .sha512_224 pieces hp hm

/-- SHA-512/256 from the harness. -/
theorem sha512_256_hash (pieces : List (List UInt8)) (hp : ∀ p ∈ pieces, p.length ≤ 2 ^ 39)
    (hm : pieces.flatten.length < 2 ^ 61) :
    shaRun .sha512_256 (pieces.map Go.Phase2.SHA512.Step.write ++ [.sum])
      = some [Spec.SHA512.sha512_256 pieces.flatten] :=
  sha_hash .sha512_256 pieces hp hm

end Go.Gate.Sha512Hash
