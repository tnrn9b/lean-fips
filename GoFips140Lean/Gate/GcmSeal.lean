/-
  Gate/GcmSeal.lean — `seal` and `open` on a keyed `GCM` from any state
  (theorems 5 and 6), against SP 800-38D's Algorithms 4 and 5.

  * The six statements `sealGeneric` and `openGeneric` share (`preBody`,
    `pre_S`): the fresh cells `H`, `counter` and `tagMask`; `H = CIPH_K(0^128)`
    in place (`hOf`); `J0` into the counter (`jOf`); and counter mode over the
    sixteen zero bytes of `tagMask` in place, which leaves the mask
    `CIPH_K(J0)` (`gctr_zeros`) and the counter at `inc32(J0)`.
  * `sealGeneric_eq` (theorem 5): counter mode from `inc32(J0)` over the
    plaintext into `out` (in place or not: `XorOk` from the harness's
    `!inexactOverlap(out, plaintext)`, `xorOk_of_overlap`), the tag of
    `out[:len(plaintext)]` and the additional data into the fresh `tag`
    (the additional data read as before, `rr_keep`, by
    `!anyOverlap(out, additionalData)`), and the first `ts` bytes of the tag
    copied after the ciphertext. `S ⊕ CIPH_K(J0)` is `GCTR_K(J0, S)`
    (`tag_eq`), so `out` holds `GCM-AE_K(IV, P, A)`'s `C ‖ T`.
  * `openGeneric_ok` and `openGeneric_fail` (theorem 6): the tag is
    authenticated before anything is decrypted (`open_mid`: the split of
    the ciphertext, the expected tag, `ConstantTimeCompare`), then either
    the return of `errOpen`'s value with no cell below the caller's heap
    changed, or counter mode into `out`; `gcmAD_eq` is `GCM-AD_K` with a tag
    of the right length.
  * `gcmSeal_eq`, `gcmOpen_ok`, `gcmOpen_fail`: the same through the
    harness's entry points (`seal` and `open`, renamed).
  * The paths: slices of one array share its path (`hq`), as every slice
    the harness builds does; the overlap tests are then the harness's own.
  * The checks run `gcmSeal`, `sealGeneric`, `gcmOpen` and `openGeneric` on
    the GCM specification's test cases 1, 2, 4, 6 and 16 (and 10, 12, 13,
    14 and 18 for 192- and 256-bit keys), separate and in place, at two
    offsets, with 16- and 12-byte tags, and with the last tag byte flipped.
-/
import GoFips140Lean.Gate.GcmAuth

namespace Go.Gate.GcmSeal

open Go Go.Compose Go.Gate.GcmBody Go.Gate.GcmField Go.Gate.GcmGhash Go.Gate.GcmCtr
  Go.Gate.GcmAuth Go.Gate.AesTables Go.Gate.AesDeps Go.Gate.AesBody
open Go.Phase2.GCM (gcmProg)
open Go.Spec.GCM (Block toBlock ofBlock zpad be64 inc32)
open Go.Gate.Sha512Put (bind_eq_some_inv)

set_option autoImplicit false

/-! ## The reference: one block of `GCTR` -/

theorem gctr_len (ciph : List UInt8 → List UInt8) (hc : ∀ b, (ciph b).length = 16) (J : Block)
    (X : List UInt8) : (Spec.GCM.gctr ciph J X).length = X.length := by
  rw [gctr_gpre, gpre_len ciph X hc]
  omega

theorem gctr_one (ciph : List UInt8 → List UInt8) (J : Block) (X : List UInt8)
    (hX : X.length = 16) :
    Spec.GCM.gctr ciph J X = List.zipWith (· ^^^ ·) X (ciph (ofBlock J)) := by
  rw [gctr_gpre, hX]
  show (gpre ciph X J 1).2 = _
  rw [show (1 : Nat) = 0 + 1 from rfl, gpre_succ]
  simp only [gstep, gpre, List.range_zero, List.foldl_nil, List.nil_append, Nat.mul_zero,
    List.drop_zero]
  rw [List.take_of_length_le (by omega)]

theorem zip_zeros (K : List UInt8) (hK : K.length = 16) :
    List.zipWith (· ^^^ ·) (List.replicate 16 (0 : UInt8)) K = K := by
  apply List.ext_getElem (by simp [hK])
  intro i h1 h2
  simp only [List.getElem_zipWith, List.getElem_replicate, UInt8.zero_xor]

/-- The mask: `GCTR_K(J0, 0^128)` is `CIPH_K(J0)`. -/
theorem gctr_zeros (ciph : List UInt8 → List UInt8) (hc : ∀ b, (ciph b).length = 16) (J : Block) :
    Spec.GCM.gctr ciph J (List.replicate 16 0) = ciph (ofBlock J) := by
  rw [gctr_one ciph J _ (by simp), zip_zeros _ (hc _)]

/-- The tag before truncation: `S ⊕ CIPH_K(J0)` is `GCTR_K(J0, S)`. -/
theorem tag_eq (ciph : List UInt8 → List UInt8) (hc : ∀ b, (ciph b).length = 16) (J S : Block) :
    ofBlock (S ^^^ toBlock (ciph (ofBlock J))) = Spec.GCM.gctr ciph J (ofBlock S) := by
  rw [gctr_one ciph J _ (ofBlock_length S), zip_ofBlock_toBlock S _ (hc _)]

/-! ## Heaps -/

theorem modP_at (A B : List GoValue) (x y : GoValue) (k : Nat) (hk : A.length = k) :
    modP (.arr (A ++ x :: B)) [.idx k] (fun _ => some y) = some (.arr (A ++ y :: B)) := by
  subst hk
  have h := modP_cells_append (A ++ [x]) (A ++ [y]) B A.length [] _ (modP_last A x y)
  simpa using h

theorem nth_at (A B : List GoValue) (x : GoValue) (k : Nat) (hk : A.length = k) :
    nth? (A ++ x :: B) k = some x := by
  subst hk
  exact nth_mid A x B

theorem rp_at (A B : List GoValue) (x : GoValue) (k : Nat) (hk : A.length = k) :
    readPath (.arr (A ++ x :: B)) [.idx k] = some x := by
  rw [readPath_idx1, nth_at A B x k hk]

/-- A change at a cell from `a.length` on keeps the cells below. -/
theorem modP_keep (a r h : List GoValue) (c : Nat) (q : List Step) (f : GoValue → Option GoValue)
    (hc : a.length ≤ c) (hm : modP (.arr (a ++ r)) (.idx c :: q) f = some (.arr h)) :
    ∃ r', h = a ++ r' := by
  have ht := modP_heap_take (a ++ r) h c q f a.length hc hm
  rw [List.take_left' rfl] at ht
  refine ⟨h.drop a.length, ?_⟩
  conv => lhs; rw [← List.take_append_drop a.length h]
  rw [ht]

/-- `x[0:16]` over sixteen bytes replaced by `K` in place. -/
theorem inplace_val (b K : List UInt8) (hb : b.length = 16) :
    b.take 0 ++ K ++ b.drop (0 + 16) = K := by
  rw [List.take_zero, List.nil_append, Nat.zero_add, List.drop_eq_nil_of_le (by omega),
    List.append_nil]

/-! ## Expressions over the `GCM` -/

theorem ev_cipher (st : State) (gc : Nat) (gp : List Step) (v : GoValue)
    (hg : st.env.lookup "g" = some (.hptr gc gp))
    (hb : readPath (.arr st.heap) (.idx gc :: (gp ++ [.fld "cipher"])) = some v) :
    evalExpr st (.addr (.fld (.deref (.var "g")) "cipher")) = some (.hptr gc (gp ++ [.fld "cipher"])) := by
  have hl : readLoc st (.heap gc (gp ++ [.fld "cipher"])) = some v := hb
  simp [evalExpr, resolvePlace, hg, Loc.push, hl, Loc.toValue]

theorem ev_tagSize (st : State) (gc : Nat) (gp : List Step) (blk : GoValue) (ns ts : Nat)
    (hg : st.env.lookup "g" = some (.hptr gc gp))
    (hv : readPath (.arr st.heap) (.idx gc :: gp) = some (gcmVal blk ns ts)) :
    evalExpr st (.load (.fld (.deref (.var "g")) "tagSize")) = some (.i64 (Int64.ofNat ts)) := by
  rw [evalExpr_load_field_at st "g" "tagSize" gc gp _ hg hv]
  rfl

/-! ## The six statements `sealGeneric` and `openGeneric` share -/

/-- `H`, `counter`, `tagMask`; `H = E(0)`, `J0` into `counter`, and the mask
    `E(J0)`, the counter left at `inc32(J0)`. -/
def preBody : List GoStmt :=
  [.varDeclHeap "H" (.array 16 .byte),
   .varDeclHeap "counter" (.array 16 .byte),
   .varDeclHeap "tagMask" (.array 16 .byte),
   .call
     "EncryptBlockInternal"
     [.addr (.fld (.deref (.var "g")) "cipher"),
      .slice (.addr (.deref (.var "H"))) (.lit 0) (.lit 16),
      .slice (.addr (.deref (.var "H"))) (.lit 0) (.lit 16)],
   .call
     "deriveCounterGeneric"
     [.addr (.deref (.var "H")), .addr (.deref (.var "counter")), .var "nonce"],
   .call
     "gcmCounterCryptGeneric"
     [.addr (.fld (.deref (.var "g")) "cipher"),
      .slice (.addr (.deref (.var "tagMask"))) (.lit 0) (.lit 16),
      .slice (.addr (.deref (.var "tagMask"))) (.lit 0) (.lit 16),
      .addr (.deref (.var "counter"))]]

/-- The hash subkey `H = CIPH_K(0^128)`. -/
def hOf (Nr : Nat) (w : List Spec.AES.Word) : List UInt8 :=
  Spec.AES.cipher Nr w (List.replicate 16 0)

/-- `J0` for the nonce `iv`. -/
def jOf (Nr : Nat) (w : List Spec.AES.Word) (iv : List UInt8) : Block :=
  Spec.GCM.j0 (toBlock (hOf Nr w)) iv

/-- The three cells after the shared statements: `H`, the counter at
    `inc32(J0)`, and the mask `CIPH_K(J0)`. -/
def preCells (Nr : Nat) (w : List Spec.AES.Word) (iv : List UInt8) : List GoValue :=
  [.arr ((hOf Nr w).map .u8), .arr ((ofBlock (inc32 (jOf Nr w iv))).map .u8),
   .arr ((Spec.AES.cipher Nr w (ofBlock (jOf Nr w iv))).map .u8)]

/-- The environment after the shared statements. -/
def preEnv (L : Nat) (E : List (String × GoValue)) : List (String × GoValue) :=
  ("tagMask", .hptr (L + 2) []) :: ("counter", .hptr (L + 1) []) :: ("H", .hptr L []) :: E

theorem pre_S (hX : XorBytesSpec gcmProg) (n : Nat) (O N : GoValue) (rest : List (String × GoValue))
    (s : Store) (F : List (List (String × GoValue))) (H : List GoValue) (g : List (String × Nat))
    (hG : GcmOK H g) (gc : Nat) (gp : List Step) (Nr : Nat) (w : List Spec.AES.Word)
    (pad dec : List UInt32) (ns ts : Nat)
    (hg : readPath (.arr H) (.idx gc :: gp)
      = some (gcmVal (blockOf (bxValue Nr (w.map packW ++ pad) dec)) ns ts))
    (hNr : 2 ≤ Nr ∧ Nr ≤ 14) (hw : w.length = 4 * (Nr + 1))
    (hks : (w.map packW ++ pad).length = 60)
    (cn : Nat) (qn : List Step) (on ln capn : Nat) (iv : List UInt8)
    (hN : N = .hslice cn qn on ln capn)
    (hiv : readRange (mkSt [] s F H g) cn qn on ln = some (iv.map .u8)) (hcn : ln ≤ capn)
    (hln : ln < 2 ^ 36) :
    ∃ R, GcmOK (H ++ preCells Nr w iv ++ R) g ∧
      evalStmtList (mkSt (("out", O) :: ("g", .hptr gc gp) :: ("nonce", N) :: rest) s F H g)
          preBody (callWith gcmProg (n + 5)) defaultLoopFuel
        = .ok (mkSt (preEnv H.length (("out", O) :: ("g", .hptr gc gp) :: ("nonce", N) :: rest)) s F
            (H ++ preCells Nr w iv ++ R) g, .fallthrough) := by
  subst hN
  let L := H.length
  have hL : 13 ≤ L := nth?_lt _ _ _ hG.2.2.2.2
  let E0 : List (String × GoValue) := ("out", O) :: ("g", .hptr gc gp) :: ("nonce", .hslice cn qn on ln capn) :: rest
  let E1 : List (String × GoValue) := ("H", .hptr L []) :: E0
  let E2 : List (String × GoValue) := ("counter", .hptr (L + 1) []) :: E1
  let E3 : List (String × GoValue) := preEnv L E0
  let calls := callWith gcmProg (n + 5)
  let Z : List UInt8 := List.replicate 16 0
  have hZ : Z.length = 16 := by simp [Z]
  let Zc := GoValue.arr (Z.map .u8)
  let ciph := Spec.AES.cipher Nr w
  have hcl : ∀ b, (ciph b).length = 16 := cipher_len Nr w
  let Hb := hOf Nr w
  have hHb : Hb.length = 16 := hcl _
  let Hc := GoValue.arr (Hb.map .u8)
  let J := jOf Nr w iv
  let Jc := GoValue.arr ((ofBlock J).map .u8)
  let Ic := GoValue.arr ((ofBlock (inc32 J)).map .u8)
  let Mc := GoValue.arr ((ciph (ofBlock J)).map .u8)
  have hgc : gc < L := cell_lt hg
  have hbk := readPath_cipher hg
  -- the three declarations
  have s1 : evalStmt (mkSt E0 s F H g) (.varDeclHeap "H" (.array 16 .byte)) calls defaultLoopFuel
      = .ok (mkSt E1 s F (H ++ [Zc]) g, .fallthrough) := by
    rw [varDeclHeap_eq _ _ _ Zc _ _ rfl]
    rfl
  have s2 : evalStmt (mkSt E1 s F (H ++ [Zc]) g) (.varDeclHeap "counter" (.array 16 .byte)) calls
      defaultLoopFuel = .ok (mkSt E2 s F (H ++ [Zc, Zc]) g, .fallthrough) := by
    rw [varDeclHeap_eq _ _ _ Zc _ _ rfl]
    simp [mkSt]
    rfl
  have s3 : evalStmt (mkSt E2 s F (H ++ [Zc, Zc]) g) (.varDeclHeap "tagMask" (.array 16 .byte)) calls
      defaultLoopFuel = .ok (mkSt E3 s F (H ++ [Zc, Zc, Zc]) g, .fallthrough) := by
    rw [varDeclHeap_eq _ _ _ Zc _ _ rfl]
    simp [mkSt]
    rfl
  -- `EncryptBlockInternal(&g.cipher, H[:], H[:])`
  let S3 := mkSt E3 s F (H ++ [Zc, Zc, Zc]) g
  have hG3 : GcmOK (H ++ [Zc, Zc, Zc]) g := hG.append _
  have hg3 : readPath (.arr (H ++ [Zc, Zc, Zc])) (.idx gc :: gp)
      = some (gcmVal (blockOf (bxValue Nr (w.map packW ++ pad) dec)) ns ts) := rd_app2 _ _ _ _ _ hg
  have hH3 : readPath (.arr (H ++ [Zc, Zc, Zc])) [.idx L] = some Zc := rp_at H [Zc, Zc] Zc L rfl
  obtain ⟨hp4, hm4, hinv4⟩ := encryptBlockInternal_inPlace (n + 1) S3 gc gp ns ts Nr w pad dec L []
    0 16 16 Z hG3.tables hNr.1 hNr.2 hw hks hg3 hH3 (Nat.le_refl _) (Nat.le_refl _) (by simp [hZ])
  rw [show (Z.drop 0).take 16 = Z by simp [Z], inplace_val Z _ hZ] at hm4
  have e4 : modP (.arr (H ++ [Zc, Zc, Zc])) [.idx L] (fun _ => some Hc)
      = some (.arr (H ++ [Hc, Zc, Zc])) := modP_at H [Zc, Zc] Zc Hc L rfl
  have hm4' : modP (.arr (H ++ [Zc, Zc, Zc])) [.idx L] (fun _ => some Hc) = some (.arr hp4) := hm4
  rw [e4] at hm4'
  cases hm4'
  have a4 : evalStmt S3 (.call "EncryptBlockInternal"
      [.addr (.fld (.deref (.var "g")) "cipher"),
       .slice (.addr (.deref (.var "H"))) (.lit 0) (.lit 16),
       .slice (.addr (.deref (.var "H"))) (.lit 0) (.lit 16)]) calls defaultLoopFuel
      = .ok (mkSt E3 s F (H ++ [Hc, Zc, Zc]) g, .fallthrough) := by
    refine call_S "EncryptBlockInternal" _ [.hptr gc (gp ++ [.fld "cipher"]), .hslice L [] 0 16 16,
      .hslice L [] 0 16 16] none _ calls defaultLoopFuel ?_ ?_
    · have e1 := ev_cipher S3 gc gp _ rfl (rd_app2 _ _ _ _ _ hbk)
      have hn : nth? S3.heap L = some Zc := nth_at H [Zc, Zc] Zc L rfl
      have e2 : evalExpr S3 (.slice (.addr (.deref (.var "H"))) (.lit 0) (.lit 16))
          = some (.hslice L [] 0 16 16) := by
        rw [evalExpr_slice_deref S3 "H" L (Z.map .u8) _ _ 0 16 rfl hn
          (natOperand_lit _ 0 (by omega)) (natOperand_lit _ 16 (by omega)) (by omega) (by simp [hZ])]
        simp [hZ]
      show evalArgs S3 _ = _
      simp only [evalArgs, e1, e2, Option.bind_eq_bind, Option.bind_some]
    · show callWith gcmProg (n + 5) _ _ _ = _
      rw [callWith_succ]
      exact hinv4
  -- `deriveCounterGeneric(&H, &counter, nonce)`
  let S4 := mkSt E3 s F (H ++ [Hc, Zc, Zc]) g
  have hG4 : GcmOK (H ++ [Hc, Zc, Zc]) g := hG.append _
  obtain ⟨hp5, hp5', hm5, hgr5, hG5, hinv5⟩ := deriveCounter_call n S4 hG4 L (L + 1) Hb cn qn on ln capn
    iv (rp_at H [Zc, Zc] Hc L rfl) hHb
    (by
      show readPath (.arr (H ++ [Hc, Zc, Zc])) [.idx (L + 1)] = some Zc
      rw [show H ++ [Hc, Zc, Zc] = (H ++ [Hc]) ++ Zc :: [Zc] by simp]
      exact rp_at _ _ _ _ (by simp [L]))
    (rr_app (mkSt [] s F H g) S4 [Hc, Zc, Zc] rfl cn qn on ln _ hiv) hcn hln (by omega)
  have e5 : modP (.arr (H ++ [Hc, Zc, Zc])) [.idx (L + 1)] (fun _ => some Jc)
      = some (.arr (H ++ [Hc, Jc, Zc])) := by
    have := modP_at (H ++ [Hc]) [Zc] Zc Jc (L + 1) (by simp [L])
    simpa using this
  have hm5' : modP (.arr (H ++ [Hc, Zc, Zc])) [.idx (L + 1)] (fun _ => some Jc) = some (.arr hp5) := hm5
  rw [e5] at hm5'
  cases hm5'
  obtain ⟨R1, rfl⟩ : ∃ R1, hp5' = H ++ [Hc, Jc, Zc] ++ R1 := ⟨_, grows_split _ _ hgr5⟩
  have a5 : evalStmt S4 (.call "deriveCounterGeneric"
      [.addr (.deref (.var "H")), .addr (.deref (.var "counter")), .var "nonce"]) calls defaultLoopFuel
      = .ok (mkSt E3 s F (H ++ [Hc, Jc, Zc] ++ R1) g, .fallthrough) := by
    refine call_S "deriveCounterGeneric" _ [.hptr L [], .hptr (L + 1) [], .hslice cn qn on ln capn]
      none _ calls defaultLoopFuel ?_ ?_
    · have e1 : evalExpr S4 (.addr (.deref (.var "H"))) = some (.hptr L []) :=
        ev_addr_deref S4 "H" L Hc rfl (nth_at H [Zc, Zc] Hc L rfl)
      have e2 : evalExpr S4 (.addr (.deref (.var "counter"))) = some (.hptr (L + 1) []) :=
        ev_addr_deref S4 "counter" (L + 1) Zc rfl
          (by show nth? (H ++ [Hc, Zc, Zc]) (L + 1) = _
              have := nth_at (H ++ [Hc]) [Zc] Zc (L + 1) (by simp [L])
              simpa using this)
      have e3 : evalExpr S4 (.var "nonce") = some (.hslice cn qn on ln capn) := rfl
      show evalArgs S4 _ = _
      simp only [evalArgs, e1, e2, e3, Option.bind_eq_bind, Option.bind_some]
    · show callWith gcmProg (n + 5) _ _ _ = _
      rw [callWith_succ]
      exact hinv5
  -- `gcmCounterCryptGeneric(&g.cipher, tagMask[:], tagMask[:], &counter)`
  let H5 := H ++ [Hc, Jc, Zc] ++ R1
  let S5 := mkSt E3 s F H5 g
  have hJl : (ofBlock J).length = 16 := ofBlock_length J
  have hb5 : readPath (.arr H5) (.idx gc :: (gp ++ [.fld "cipher"]))
      = some (blockOf (bxValue Nr (w.map packW ++ pad) dec)) := by
    exact rd_app2 _ _ _ _ _ (rd_app2 _ _ _ _ _ hbk)
  have eH5a : H5 = (H ++ [Hc, Jc]) ++ Zc :: R1 := by simp [H5]
  have eH5b : H5 = (H ++ [Hc]) ++ Jc :: (Zc :: R1) := by simp [H5]
  have hM5 : readPath (.arr H5) [.idx (L + 2)] = some Zc := by
    rw [eH5a]; exact rp_at _ _ _ _ (by simp [L])
  have hC5 : readPath (.arr H5) [.idx (L + 1)] = some Jc := by
    rw [eH5b]; exact rp_at _ _ _ _ (by simp [L])
  have hsrc5 : readRange S5 (L + 2) [] 0 16 = some (Z.map .u8) := by
    rw [readRange_of_path S5 (L + 2) [] (Z.map .u8) 0 16 hM5 (by simp [hZ])]
    simp [List.take_of_length_le, hZ]
  obtain ⟨hp6, hp6b, hp6', hm6, hm6b, hgr6, hG6, hinv6⟩ := gcmCounterCrypt_call hX n S5 gc gp Nr w pad dec
    (L + 2) [] 0 16 16 Z (L + 2) [] 0 16 16 Z (L + 1) [] (ofBlock J) hG5 hNr hw hks hb5 hsrc5
    (Nat.le_refl _) hM5 ⟨Nat.le_refl _, Nat.le_refl _, by simp [hZ], by omega⟩ hC5 hJl
    ((xorOk_iff _ _ _ _ _ _ _ _ _ _ _).mpr (Or.inr ⟨rfl, rfl, Or.inl rfl⟩)) (by omega)
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  rw [inplace_val Z _ hZ, toBlock_ofBlock, gctr_zeros ciph hcl] at hm6
  have e6 : modP (.arr H5) [.idx (L + 2)] (fun _ => some Mc) = some (.arr (H ++ [Hc, Jc] ++ Mc :: R1)) := by
    rw [eH5a]; exact modP_at _ _ _ _ _ (by simp [L])
  have hm6' : modP (.arr H5) [.idx (L + 2)] (fun _ => some Mc) = some (.arr hp6) := hm6
  rw [e6] at hm6'
  cases hm6'
  have hrep : Nat.repeat inc32 ((16 + 15) / 16) (toBlock (ofBlock J)) = inc32 J := by
    rw [toBlock_ofBlock]; rfl
  rw [hrep] at hm6b
  have e6b : modP (.arr (H ++ [Hc, Jc] ++ Mc :: R1)) [.idx (L + 1)] (fun _ => some Ic)
      = some (.arr (H ++ [Hc, Ic, Mc] ++ R1)) := by
    rw [show H ++ [Hc, Jc] ++ Mc :: R1 = (H ++ [Hc]) ++ Jc :: (Mc :: R1) by simp,
      modP_at _ _ _ _ _ (by simp [L])]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hm6b' : modP (.arr (H ++ [Hc, Jc] ++ Mc :: R1)) [.idx (L + 1)] (fun _ => some Ic)
      = some (.arr hp6b) := hm6b
  rw [e6b] at hm6b'
  cases hm6b'
  obtain ⟨R2, rfl⟩ : ∃ R2, hp6' = H ++ [Hc, Ic, Mc] ++ R1 ++ R2 := ⟨_, grows_split _ _ hgr6⟩
  have a6 : evalStmt S5 (.call "gcmCounterCryptGeneric"
      [.addr (.fld (.deref (.var "g")) "cipher"),
       .slice (.addr (.deref (.var "tagMask"))) (.lit 0) (.lit 16),
       .slice (.addr (.deref (.var "tagMask"))) (.lit 0) (.lit 16),
       .addr (.deref (.var "counter"))]) calls defaultLoopFuel
      = .ok (mkSt E3 s F (H ++ [Hc, Ic, Mc] ++ R1 ++ R2) g, .fallthrough) := by
    refine call_S "gcmCounterCryptGeneric" _ [.hptr gc (gp ++ [.fld "cipher"]),
      .hslice (L + 2) [] 0 16 16, .hslice (L + 2) [] 0 16 16, .hptr (L + 1) []] none _ calls
      defaultLoopFuel ?_ ?_
    · have e1 := ev_cipher S5 gc gp _ rfl hb5
      have hn : nth? S5.heap (L + 2) = some Zc := by
        rw [readPath_idx1] at hM5; exact hM5
      have e2 : evalExpr S5 (.slice (.addr (.deref (.var "tagMask"))) (.lit 0) (.lit 16))
          = some (.hslice (L + 2) [] 0 16 16) := by
        rw [evalExpr_slice_deref S5 "tagMask" (L + 2) (Z.map .u8) _ _ 0 16 rfl hn
          (natOperand_lit _ 0 (by omega)) (natOperand_lit _ 16 (by omega)) (by omega) (by simp [hZ])]
        simp [hZ]
      have e3 : evalExpr S5 (.addr (.deref (.var "counter"))) = some (.hptr (L + 1) []) :=
        ev_addr_deref S5 "counter" (L + 1) Jc rfl (by rw [readPath_idx1] at hC5; exact hC5)
      show evalArgs S5 _ = _
      simp only [evalArgs, e1, e2, e3, Option.bind_eq_bind, Option.bind_some]
    · show callWith gcmProg (n + 5) _ _ _ = _
      rw [callWith_succ]
      exact hinv6
  refine ⟨R1 ++ R2, by rw [← List.append_assoc]; exact hG6, ?_⟩
  rw [preBody, evalStmtList_cons _ _ _ _ _ _ s1, evalStmtList_cons _ _ _ _ _ _ s2,
    evalStmtList_cons _ _ _ _ _ _ s3, evalStmtList_cons _ _ _ _ _ _ a4,
    evalStmtList_cons _ _ _ _ _ _ a5, evalStmtList_cons _ _ _ _ _ _ a6, evalStmtList_nil]
  simp only [List.append_assoc]
  rfl

/-! ## Overlaps and reads after a write -/

open Go.Phase2.GCM (inexactOverlap anyOverlap)

/-- The harness's test `!inexactOverlap(out, x)`, for slices of one array
    sharing its path: `XORBytes` may read `x[:k]` while it writes `out[:k]`. -/
theorem xorOk_of_overlap (co : Nat) (qo : List Step) (oo lo capo : Nat) (cx : Nat) (qx : List Step)
    (ox lx capx capx' k : Nat) (hk : k ≤ lo) (hkx : k ≤ lx) (hq : cx = co → qx = qo)
    (h : inexactOverlap (.hslice co qo oo lo capo) (.hslice cx qx ox lx capx) = false) :
    XorOk (.hslice co qo oo lo capo) (.hslice cx qx ox k capx') k := by
  rw [xorOk_iff]
  by_cases hc : cx = co
  · have hqq := hq hc
    subst hc hqq
    right
    refine ⟨rfl, rfl, ?_⟩
    simp [inexactOverlap, anyOverlap] at h
    omega
  · exact Or.inl (disj_cells _ _ _ _ hc)

/-- A range read before a write to another place, or to a window that misses
    it, reads the same after, with cells appended. -/
theorem rr_keep (st st' : State) (H hpA W : List GoValue) (co : Nat) (qo : List Step)
    (os V : List UInt8) (hst : st.heap = H)
    (hout : readPath (.arr H) (.idx co :: qo) = some (.arr (os.map .u8)))
    (hm : modP (.arr H) (.idx co :: qo) (fun _ => some (.arr (V.map .u8))) = some (.arr hpA))
    (heq : st'.heap = hpA ++ W) (ca : Nat) (qa : List Step) (oa la : Nat) (A : List UInt8)
    (haad : readRange st ca qa oa la = some (A.map .u8))
    (hok : disj (.idx ca :: qa) (.idx co :: qo) = true ∨
      (ca = co ∧ qa = qo ∧ (V.drop oa).take la = (os.drop oa).take la ∧ oa + la ≤ V.length)) :
    readRange st' ca qa oa la = some (A.map .u8) := by
  obtain ⟨es, hes, hl, hvs⟩ := readPath_of_range haad
  rw [hst] at hes
  rcases hok with hd | ⟨rfl, rfl, hw, hlv⟩
  · have hr : readPath (.arr st'.heap) (.idx ca :: qa) = some (.arr es) := by
      rw [heq, rd_app2 _ _ _ _ _ (by
        rw [readPath_modP_disj _ _ _ _ _ (by rw [disj_symm]; exact hd) hm]; exact hes)]
    rw [readRange_of_path st' ca qa es oa la hr hl, hvs]
  · rw [hout] at hes
    cases hes
    obtain ⟨a, b, -, hb, hr⟩ := readPath_modP _ _ _ _ hm
    simp only [Option.some.injEq] at hb
    have hr' : readPath (.arr st'.heap) (.idx ca :: qa) = some (.arr (V.map .u8)) := by
      rw [heq, rd_app2 _ _ _ _ _ hr, ← hb]
    rw [readRange_of_path st' ca qa _ oa la hr' (by simpa using hlv), hvs, ← List.map_drop,
      ← List.map_take, ← List.map_drop, ← List.map_take, hw]

theorem window_C (os C : List UInt8) (oo lp : Nat) (hC : C.length = lp) (ho : oo ≤ os.length) :
    ((os.take oo ++ C ++ os.drop (oo + lp)).drop oo).take lp = C := by
  have h1 : (os.take oo).length = oo := by simp; omega
  rw [List.append_assoc, List.drop_left' h1, List.take_left' hC]

theorem copy_val (os C T : List UInt8) (oo lp ts : Nat) (hC : C.length = lp) (hT : T.length = ts)
    (hA : oo + lp + ts ≤ os.length) :
    ((os.take oo ++ C ++ os.drop (oo + lp)).map GoValue.u8).take (oo + lp) ++ T.map .u8 ++
        ((os.take oo ++ C ++ os.drop (oo + lp)).map GoValue.u8).drop (oo + lp + ts)
      = (os.take oo ++ C ++ T ++ os.drop (oo + (lp + ts))).map .u8 := by
  have h := splice_next os C T oo (by omega)
  rw [hC, hT] at h
  rw [← List.map_take, ← List.map_drop, ← List.map_append, ← List.map_append, h]
  simp only [List.length_append, hC, hT, List.append_assoc]

/-! ## `sealGeneric` -/

/-- The statements of `sealGeneric` after the shared ones. -/
def sealRest : List GoStmt :=
  [.call
     "gcmCounterCryptGeneric"
     [.addr (.fld (.deref (.var "g")) "cipher"),
      .var "out",
      .var "plaintext",
      .addr (.deref (.var "counter"))],
   .varDeclHeap "tag" (.array 16 .byte),
   .call
     "gcmAuthGeneric"
     [.slice (.addr (.deref (.var "tag"))) (.lit 0) (.lit 16),
      .addr (.deref (.var "H")),
      .addr (.deref (.var "tagMask")),
      .slice (.var "out") (.lit 0) (.len (.var "plaintext")),
      .var "additionalData"],
   .copyTo
     none
     (.slice (.var "out") (.len (.var "plaintext")) (.len (.var "out")))
     (.slice (.addr (.deref (.var "tag"))) (.lit 0) (.lit 16))]

theorem sealGenericBody_eq : sealGenericBody = preBody ++ sealRest := rfl

theorem gcmAE_snd (ciph : List UInt8 → List UInt8) (IV P A : List UInt8) (t : Nat) :
    (Spec.GCM.gcmAE ciph IV P A t).2
      = List.take (t / 8) (Spec.GCM.gctr ciph (Spec.GCM.j0 (toBlock (ciph (List.replicate 16 0))) IV)
          (ofBlock (Spec.GCM.authBlock (toBlock (ciph (List.replicate 16 0))) A
            (Spec.GCM.gctr ciph (inc32 (Spec.GCM.j0 (toBlock (ciph (List.replicate 16 0))) IV)) P))))
      := rfl

theorem sup_ts (IV P A : List UInt8) (ts : Nat) (h : Spec.GCM.Supported IV P A (8 * ts)) :
    12 ≤ ts ∧ ts ≤ 16 := by
  obtain ⟨-, ht, -⟩ := h
  omega

/-- **Theorem 5.** `sealGeneric(out, g, nonce, plaintext, additionalData)`
    on a keyed `GCM` writes SP 800-38D's `GCM-AE_K(IV, P, A)`, the ciphertext
    followed by the tag of `ts` bytes, over `out`; every other cell below the
    caller's heap is as it was, the rest are fresh. In place too: `plaintext`
    may be the head of `out`. -/
theorem sealGeneric_eq (hX : XorBytesSpec gcmProg) (n : Nat) (st : State)
    (hG : GcmOK st.heap st.globals) (gc : Nat) (gp : List Step) (Nr : Nat) (w : List Spec.AES.Word)
    (pad dec : List UInt32) (ns ts : Nat)
    (hg : readPath (.arr st.heap) (.idx gc :: gp)
      = some (gcmVal (blockOf (bxValue Nr (w.map packW ++ pad) dec)) ns ts))
    (hNr : 2 ≤ Nr ∧ Nr ≤ 14) (hw : w.length = 4 * (Nr + 1))
    (hks : (w.map packW ++ pad).length = 60)
    (co : Nat) (qo : List Step) (oo lo capo : Nat) (os : List UInt8)
    (cp : Nat) (qp : List Step) (op lp capp : Nat) (P : List UInt8)
    (cn : Nat) (qn : List Step) (on ln capn : Nat) (IV : List UInt8)
    (ca : Nat) (qa : List Step) (oa la capa : Nat) (A : List UInt8)
    (hout : readPath (.arr st.heap) (.idx co :: qo) = some (.arr (os.map .u8)))
    (hlo : lo = lp + ts ∧ lo ≤ capo ∧ oo + lo ≤ os.length)
    (hpt : readRange st cp qp op lp = some (P.map .u8)) (hcp : lp ≤ capp)
    (hiv : readRange st cn qn on ln = some (IV.map .u8)) (hcn : ln ≤ capn)
    (haad : readRange st ca qa oa la = some (A.map .u8)) (hca : la ≤ capa)
    (hsup : Spec.GCM.Supported IV P A (8 * ts)) (hco : 13 ≤ co ∧ gc ≠ co)
    (hov : inexactOverlap (.hslice co qo oo lo capo) (.hslice cp qp op lp capp) = false ∧
      anyOverlap (.hslice co qo oo lo capo) (.hslice ca qa oa la capa) = false)
    (hq : (cp = co → qp = qo) ∧ (ca = co → qa = qo)) :
    ∃ hp0 hp', modP (.arr st.heap) (.idx co :: qo) (fun _ => some (.arr ((os.take oo ++
          (Spec.GCM.gcmAE (Spec.AES.cipher Nr w) IV P A (8 * ts)).1 ++
          (Spec.GCM.gcmAE (Spec.AES.cipher Nr w) IV P A (8 * ts)).2 ++ os.drop (oo + lo)).map .u8)))
        = some (.arr hp0) ∧
      Grows hp0 hp' ∧ GcmOK hp' st.globals ∧
      invoke gcmProg (callWith gcmProg (n + 5)) "sealGeneric"
          [.hslice co qo oo lo capo, .hptr gc gp, .hslice cn qn on ln capn,
           .hslice cp qp op lp capp, .hslice ca qa oa la capa] st
        = .ok (none, { st with heap := hp' }) := by
  obtain ⟨hlo1, hlo2, hlo3⟩ := hlo
  subst hlo1
  have hts := sup_ts IV P A ts hsup
  obtain ⟨-, -, hPl, hAl, hIVl⟩ := hsup
  have hpl : P.length = lp := by simpa using readRange_len hpt
  have hal : A.length = la := by simpa using readRange_len haad
  have hivl : IV.length = ln := by simpa using readRange_len hiv
  let H := st.heap
  let s := st.store
  let F := st.frames ++ [st.env]
  let g := st.globals
  let L := H.length
  have hL : 13 ≤ L := nth?_lt _ _ _ hG.2.2.2.2
  have hcoL : co < L := cell_lt hout
  have hgcL : gc < L := cell_lt hg
  have hcpL : cp < L := readRange_cell_lt st cp qp op lp _ hpt
  let O := GoValue.hslice co qo oo (lp + ts) capo
  let N := GoValue.hslice cn qn on ln capn
  let Pv := GoValue.hslice cp qp op lp capp
  let Av := GoValue.hslice ca qa oa la capa
  let rest : List (String × GoValue) := [("plaintext", Pv), ("additionalData", Av)]
  let E0 : List (String × GoValue) := ("out", O) :: ("g", .hptr gc gp) :: ("nonce", N) :: rest
  let E3 := preEnv L E0
  let calls := callWith gcmProg (n + 5)
  let ciph := Spec.AES.cipher Nr w
  have hcl : ∀ b, (ciph b).length = 16 := cipher_len Nr w
  let J := jOf Nr w IV
  let Hb := hOf Nr w
  let mask := ciph (ofBlock J)
  have hmask : mask.length = 16 := hcl _
  have hHb : Hb.length = 16 := hcl _
  obtain ⟨R, hGR, hpre⟩ := pre_S hX n O N rest s F H g hG gc gp Nr w pad dec ns ts hg hNr hw hks cn qn
    on ln capn IV rfl ((readRange_of_heap_eq _ st rfl _ _ _ _).trans hiv) hcn (by omega)
  -- the plaintext encrypted into `out`
  let T0 := preCells Nr w IV ++ R
  have hH0 : H ++ preCells Nr w IV ++ R = H ++ T0 := by simp [T0]
  rw [hH0] at hGR hpre
  let S0 := mkSt E3 s F (H ++ T0) g
  let C := Spec.GCM.gctr ciph (inc32 J) P
  have hCl : C.length = lp := by rw [gctr_len ciph hcl, hpl]
  have hb0 : readPath (.arr (H ++ T0)) (.idx gc :: (gp ++ [.fld "cipher"]))
      = some (blockOf (bxValue Nr (w.map packW ++ pad) dec)) := rd_app2 _ _ _ _ _ (readPath_cipher hg)
  have hT0 : ∀ X : List GoValue, X.length = L → ∀ k x, nth? (preCells Nr w IV) k = some x →
      readPath (.arr (X ++ T0)) [.idx (L + k)] = some x := by
    intro X hX k x hx
    rw [readPath_idx1, ← hX, nth?_append_right]
    simp only [T0]
    rw [nth?_append_left _ _ _ (nth?_lt _ _ _ hx), hx]
  have hctr0 := hT0 H rfl 1 _ rfl
  have hov1 := xorOk_of_overlap co qo oo (lp + ts) capo cp qp op lp capp capp lp (by omega)
    (Nat.le_refl _) hq.1 hov.1
  obtain ⟨hp1, hp1b, hp1', hm1, hm1b, hgr1, hG1, hinv1⟩ := gcmCounterCrypt_call hX n S0 gc gp Nr w pad
    dec co qo oo (lp + ts) capo os cp qp op lp capp P (L + 1) [] (ofBlock (inc32 J)) hGR hNr hw hks hb0
    (rr_app st S0 T0 rfl cp qp op lp _ hpt) hcp (rd_app2 _ _ _ _ _ hout)
    ⟨by omega, hlo2, hlo3, by omega⟩ hctr0 (ofBlock_length _) hov1 (by omega)
    ⟨hco.1, by omega, hco.2, by omega, by omega, by omega⟩
  rw [toBlock_ofBlock] at hm1
  obtain ⟨hpA, hA⟩ := Go.Gate.Sha512Put.modP_heap_of_read H co qo _
    (.arr ((os.take oo ++ C ++ os.drop (oo + lp)).map .u8)) hout
  have hAT := modP_cells_append H hpA T0 co qo _ hA
  have hm1' : modP (.arr (H ++ T0)) (.idx co :: qo)
      (fun _ => some (.arr ((os.take oo ++ C ++ os.drop (oo + lp)).map .u8))) = some (.arr hp1) := hm1
  rw [hAT] at hm1'
  cases hm1'
  have hpAl : hpA.length = L := modP_len hA
  obtain ⟨T1, rfl⟩ := modP_keep hpA T0 hp1b (L + 1) [] _ (by omega) hm1b
  obtain ⟨R1, rfl⟩ : ∃ R1, hp1' = hpA ++ T1 ++ R1 := ⟨_, grows_split _ _ hgr1⟩
  have hl1 : L + 3 ≤ (hpA ++ T1 ++ R1).length := by
    have e1 := modP_len hm1b
    have e2 := hgr1.1
    simp only [List.length_append] at e1 e2 ⊢
    simp [T0, preCells] at e1
    omega
  -- the cells `H` and `tagMask` are kept by the counter's change
  have hkeep : ∀ k, k < 3 → k ≠ 1 → readPath (.arr (hpA ++ T1 ++ R1)) [.idx (L + k)]
      = readPath (.arr (hpA ++ T0)) [.idx (L + k)] := by
    intro k hk3 hk
    have hlt : L + k < (hpA ++ T1).length := by
      have e1 := modP_len hm1b
      simp only [List.length_append] at e1 ⊢
      simp [T0, preCells] at e1
      omega
    rw [rd_app _ _ _ _ hlt, readPath_modP_disj _ _ _ _ _ (disj_cells _ _ _ _ (by omega)) hm1b]
  let H1 := hpA ++ T1 ++ R1
  let Hc := GoValue.arr (Hb.map .u8)
  let Mc := GoValue.arr (mask.map .u8)
  have hH1 : readPath (.arr H1) [.idx L] = some Hc := by
    rw [show L = L + 0 from rfl, hkeep 0 (by omega) (by omega)]
    exact hT0 hpA hpAl 0 _ rfl
  have hM1 : readPath (.arr H1) [.idx (L + 2)] = some Mc := by
    rw [hkeep 2 (by omega) (by omega)]
    exact hT0 hpA hpAl 2 _ rfl
  have a1 : evalStmt S0 (.call "gcmCounterCryptGeneric" [.addr (.fld (.deref (.var "g")) "cipher"),
      .var "out", .var "plaintext", .addr (.deref (.var "counter"))]) calls defaultLoopFuel
      = .ok (mkSt E3 s F H1 g, .fallthrough) := by
    refine call_S "gcmCounterCryptGeneric" _ [.hptr gc (gp ++ [.fld "cipher"]), O, Pv, .hptr (L + 1) []]
      none _ calls defaultLoopFuel ?_ ?_
    · have e1 := ev_cipher S0 gc gp _ rfl hb0
      have e4 : evalExpr S0 (.addr (.deref (.var "counter"))) = some (.hptr (L + 1) []) :=
        ev_addr_deref S0 "counter" (L + 1) _ rfl (by rw [readPath_idx1] at hctr0; exact hctr0)
      have e2 : evalExpr S0 (.var "out") = some O := rfl
      have e3 : evalExpr S0 (.var "plaintext") = some Pv := rfl
      show evalArgs S0 _ = _
      simp only [evalArgs, e1, e2, e3, e4, Option.bind_eq_bind, Option.bind_some]
    · show callWith gcmProg (n + 5) _ _ _ = _
      rw [callWith_succ]
      exact hinv1
  -- `var tag [16]byte`
  let K := H1.length
  let Z : List UInt8 := List.replicate 16 0
  have hZ : Z.length = 16 := by simp [Z]
  let Zc := GoValue.arr (Z.map .u8)
  let E4 : List (String × GoValue) := ("tag", .hptr K []) :: E3
  have a2 : evalStmt (mkSt E3 s F H1 g) (.varDeclHeap "tag" (.array 16 .byte)) calls defaultLoopFuel
      = .ok (mkSt E4 s F (H1 ++ [Zc]) g, .fallthrough) := by
    rw [varDeclHeap_eq _ _ _ Zc _ _ rfl]
    rfl
  -- `gcmAuthGeneric(tag[:], &H, &tagMask, out[:len(plaintext)], additionalData)`
  let S2 := mkSt E4 s F (H1 ++ [Zc]) g
  let V := os.take oo ++ C ++ os.drop (oo + lp)
  have hV : readPath (.arr hpA) (.idx co :: qo) = some (.arr (V.map .u8)) := by
    obtain ⟨a, b, -, hb, hr⟩ := readPath_modP _ _ _ _ hA
    simp only [Option.some.injEq] at hb
    rw [hr, ← hb]
  have hV2 : readPath (.arr (H1 ++ [Zc])) (.idx co :: qo) = some (.arr (V.map .u8)) := by
    show readPath (.arr (hpA ++ T1 ++ R1 ++ [Zc])) _ = _
    exact rd_app2 _ _ _ _ _ (rd_app2 _ _ _ _ _ (rd_app2 _ _ _ _ _ hV))
  have hVl : V.length = os.length := by
    have := splice_len os C oo (by omega)
    rw [hCl] at this
    exact this
  have hct2 : readRange S2 co qo oo lp = some (C.map .u8) := by
    rw [readRange_of_path S2 co qo _ oo lp hV2 (by simp; omega), ← List.map_drop, ← List.map_take,
      window_C os C oo lp hCl (by omega)]
  have haad2 : readRange S2 ca qa oa la = some (A.map .u8) := by
    refine rr_keep st S2 H hpA (T1 ++ R1 ++ [Zc]) co qo os V rfl hout hA
      (by show hpA ++ T1 ++ R1 ++ [Zc] = hpA ++ (T1 ++ R1 ++ [Zc]); simp) ca qa oa
      la A haad ?_
    by_cases hc : ca = co
    · have hqq := hq.2 hc
      subst hc hqq
      right
      obtain ⟨es, hes, hl, -⟩ := readPath_of_range haad
      rw [hout] at hes
      cases hes
      simp only [List.length_map] at hl
      refine ⟨rfl, rfl, ?_, by omega⟩
      by_cases h0 : la = 0
      · subst h0; simp
      · have h2 := hov.2
        simp [anyOverlap] at h2
        have hw := window_eq os C oo oa la (by omega) (by omega)
        rw [hCl] at hw
        exact hw
    · exact Or.inl (disj_cells _ _ _ _ hc)
  have hK : L + 3 ≤ K := hl1
  obtain ⟨hq0, hq', hmq, hgrq, hGq, hinvq⟩ := gcmAuth_call hX n S2 (hG1.append [Zc]) K [] 0 16 16 Z
    L (L + 2) Hb mask co qo oo lp capo C ca qa oa la capa A
    (by rw [readPath_idx1]; exact nth_last H1 Zc) ⟨Nat.le_refl _, by simp [hZ], by omega⟩
    (rd_app2 _ _ _ _ _ hH1) hHb (rd_app2 _ _ _ _ _ hM1) hmask hct2 (by omega) haad2 hca
    ⟨by omega, by omega⟩
    ((xorOk_iff _ _ _ _ _ _ _ _ _ _ _).mpr (Or.inl (disj_cells _ _ _ _ (by omega)))) (by omega)
  let TB := ofBlock (Spec.GCM.ghash (toBlock Hb) (zpad A ++ zpad C ++ be64 (8 * la) ++ be64 (8 * lp))
    ^^^ toBlock mask)
  have hTBl : TB.length = 16 := ofBlock_length _
  let TBc := GoValue.arr (TB.map .u8)
  rw [inplace_val Z _ hZ] at hmq
  have hmq' : modP (.arr (H1 ++ [Zc])) [.idx K] (fun _ => some TBc) = some (.arr hq0) := hmq
  rw [modP_last H1 Zc TBc] at hmq'
  cases hmq'
  obtain ⟨R2, rfl⟩ : ∃ R2, hq' = H1 ++ [TBc] ++ R2 := ⟨_, grows_split _ _ hgrq⟩
  have a3 : evalStmt S2 (.call "gcmAuthGeneric"
      [.slice (.addr (.deref (.var "tag"))) (.lit 0) (.lit 16), .addr (.deref (.var "H")),
       .addr (.deref (.var "tagMask")), .slice (.var "out") (.lit 0) (.len (.var "plaintext")),
       .var "additionalData"]) calls defaultLoopFuel
      = .ok (mkSt E4 s F (H1 ++ [TBc] ++ R2) g, .fallthrough) := by
    refine call_S "gcmAuthGeneric" _ [.hslice K [] 0 16 16, .hptr L [], .hptr (L + 2) [],
      .hslice co qo oo lp capo, Av] none _ calls defaultLoopFuel ?_ ?_
    · have hnK : nth? S2.heap K = some Zc := nth_last H1 Zc
      have e1 : evalExpr S2 (.slice (.addr (.deref (.var "tag"))) (.lit 0) (.lit 16))
          = some (.hslice K [] 0 16 16) := by
        rw [evalExpr_slice_deref S2 "tag" K (Z.map .u8) _ _ 0 16 rfl hnK
          (natOperand_lit _ 0 (by omega)) (natOperand_lit _ 16 (by omega)) (by omega) (by simp [hZ])]
        simp [hZ]
      have e2 : evalExpr S2 (.addr (.deref (.var "H"))) = some (.hptr L []) :=
        ev_addr_deref S2 "H" L Hc rfl (by
          have := rd_app2 _ [Zc] _ _ _ hH1
          rw [readPath_idx1] at this; exact this)
      have e3 : evalExpr S2 (.addr (.deref (.var "tagMask"))) = some (.hptr (L + 2) []) :=
        ev_addr_deref S2 "tagMask" (L + 2) Mc rfl (by
          have := rd_app2 _ [Zc] _ _ _ hM1
          rw [readPath_idx1] at this; exact this)
      have e4 : evalExpr S2 (.slice (.var "out") (.lit 0) (.len (.var "plaintext")))
          = some (.hslice co qo oo lp capo) := by
        rw [evalExpr_slice_hslice S2 "out" co qo oo (lp + ts) capo _ _ 0 lp rfl
          (natOperand_lit _ 0 (by omega))
          (natOperand_i64 _ _ lp (evalExpr_len_hslice S2 "plaintext" cp qp op lp capp rfl (by omega))
            (by omega)) (by omega) (by omega)]
        simp
      have e5 : evalExpr S2 (.var "additionalData") = some Av := rfl
      show evalArgs S2 _ = _
      simp only [evalArgs, e1, e2, e3, e4, e5, Option.bind_eq_bind, Option.bind_some]
    · show callWith gcmProg (n + 5) _ _ _ = _
      rw [callWith_succ]
      exact hinvq
  -- `copy(out[len(plaintext):], tag[:])`: the first `ts` bytes of the tag
  let W := T1 ++ R1 ++ [TBc] ++ R2
  have hW : H1 ++ [TBc] ++ R2 = hpA ++ W := by simp [H1, W]
  let S3 := mkSt E4 s F (hpA ++ W) g
  have hV3 : readPath (.arr (hpA ++ W)) (.idx co :: qo) = some (.arr (V.map .u8)) :=
    rd_app2 _ _ _ _ _ hV
  have hnK : nth? (hpA ++ W) K = some TBc := by
    rw [← hW]
    have := nth_last H1 TBc
    rw [nth?_append_left _ _ _ (by simp [K])]
    exact this
  have hd : evalExpr S3 (.slice (.var "out") (.len (.var "plaintext")) (.len (.var "out")))
      = some (.hslice co qo (oo + lp) ts (capo - lp)) := by
    rw [evalExpr_slice_hslice S3 "out" co qo oo (lp + ts) capo _ _ lp (lp + ts) rfl
      (natOperand_i64 _ _ lp (evalExpr_len_hslice S3 "plaintext" cp qp op lp capp rfl (by omega))
        (by omega))
      (natOperand_i64 _ _ (lp + ts) (evalExpr_len_hslice S3 "out" co qo oo (lp + ts) capo rfl
        (by omega)) (by omega)) (by omega) hlo2]
    simp
  have hs : evalExpr S3 (.slice (.addr (.deref (.var "tag"))) (.lit 0) (.lit 16))
      = some (.hslice K [] 0 16 16) := by
    rw [evalExpr_slice_deref S3 "tag" K (TB.map .u8) _ _ 0 16 rfl hnK
      (natOperand_lit _ 0 (by omega)) (natOperand_lit _ 16 (by omega)) (by omega) (by simp [hTBl])]
    simp [hTBl]
  have hr : readRange S3 K [] 0 (min ts 16) = some ((TB.take ts).map .u8) := by
    rw [Nat.min_eq_left (by omega), readRange_eq S3 K [] 0 ts TBc (TB.map .u8) hnK rfl
      (by simp [hTBl]; omega)]
    simp [List.map_take]
  have hTt : (TB.take ts).length = ts := by simp [hTBl]; omega
  obtain ⟨hpW, hmW, hwW⟩ := wr_prefix S3 co qo (oo + lp) (V.map .u8) (TB.take ts)
    ((V.drop (oo + lp)).take ts) hV3 (by simp [hTt]; omega)
    (by rw [hTt, List.map_take, List.map_drop]) (by simp [hTt]; omega)
  rw [hTt, copy_val os C (TB.take ts) oo lp ts hCl hTt (by omega)] at hmW
  have a4 : evalStmt S3 (.copyTo none (.slice (.var "out") (.len (.var "plaintext")) (.len (.var "out")))
      (.slice (.addr (.deref (.var "tag"))) (.lit 0) (.lit 16))) calls defaultLoopFuel
      = .ok (mkSt E4 s F hpW g, .fallthrough) :=
    copyTo_none_eq S3 _ _ _ co qo (oo + lp) ts (capo - lp) K [] 0 16 16 _ calls defaultLoopFuel hd hs
      hr hwW
  -- the heap: `out`'s cell changed in the caller's heap, the call's cells after it
  let Fin := os.take oo ++ C ++ TB.take ts ++ os.drop (oo + (lp + ts))
  obtain ⟨hpB, hB⟩ := Go.Gate.Sha512Put.modP_heap_of_read H co qo _ (.arr (Fin.map .u8)) hout
  have hAB : modP (.arr hpA) (.idx co :: qo) (fun _ => some (.arr (Fin.map .u8))) = some (.arr hpB) := by
    rw [modP_modP _ _ _ _ _ hA]
    simpa using hB
  have hBW := modP_cells_append hpA hpB W co qo _ hAB
  have hmW' : modP (.arr (hpA ++ W)) (.idx co :: qo) (fun _ => some (.arr (Fin.map .u8)))
      = some (.arr hpW) := hmW
  rw [hBW] at hmW'
  cases hmW'
  have hbody : evalStmts (mkSt E0 s F H g) sealGenericBody calls
      = .ok (mkSt E4 s F (hpB ++ W) g, none) := by
    refine evalStmts_of_fallthrough _ _ _ _ _ ?_
    rw [sealGenericBody_eq, evalStmtList_append_fuel _ _ _ _ _ _ hpre, sealRest,
      evalStmtList_cons _ _ _ _ _ _ a1, evalStmtList_cons _ _ _ _ _ _ a2,
      evalStmtList_cons _ _ _ _ _ _ a3, hW, evalStmtList_cons _ _ _ _ _ _ a4]
    exact evalStmtList_nil _ _ _
  -- the reference
  have hE1 : (Spec.GCM.gcmAE (Spec.AES.cipher Nr w) IV P A (8 * ts)).1 = C := rfl
  have hE2 : (Spec.GCM.gcmAE (Spec.AES.cipher Nr w) IV P A (8 * ts)).2 = TB.take ts := by
    rw [gcmAE_snd, Spec.GCM.authBlock, Nat.mul_div_cancel_left ts (by omega)]
    show List.take ts (Spec.GCM.gctr ciph J (ofBlock (Spec.GCM.ghash (toBlock Hb)
      (zpad A ++ zpad C ++ be64 (8 * A.length) ++ be64 (8 * C.length))))) = _
    rw [hal, hCl, ← tag_eq ciph hcl J]
  rw [hE1, hE2]
  have hGq' : GcmOK (hpA ++ W) g := by rw [← hW]; exact hGq
  exact ⟨hpB, hpB ++ W, hB, Grows.append _ _, hGq'.write co qo _ hco.1 hBW,
    invoke_S gcmProg calls "sealGeneric" _ _ st none E0 E4 _ lookup_sealGeneric sealGeneric_distinct
      rfl hbody⟩

/-- **Theorem 5**, through `gcmSeal` (the harness's entry, `seal` renamed). -/
theorem gcmSeal_eq (hX : XorBytesSpec gcmProg) (n : Nat) (st : State)
    (hG : GcmOK st.heap st.globals) (gc : Nat) (gp : List Step) (Nr : Nat) (w : List Spec.AES.Word)
    (pad dec : List UInt32) (ns ts : Nat)
    (hg : readPath (.arr st.heap) (.idx gc :: gp)
      = some (gcmVal (blockOf (bxValue Nr (w.map packW ++ pad) dec)) ns ts))
    (hNr : 2 ≤ Nr ∧ Nr ≤ 14) (hw : w.length = 4 * (Nr + 1))
    (hks : (w.map packW ++ pad).length = 60)
    (co : Nat) (qo : List Step) (oo lo capo : Nat) (os : List UInt8)
    (cp : Nat) (qp : List Step) (op lp capp : Nat) (P : List UInt8)
    (cn : Nat) (qn : List Step) (on ln capn : Nat) (IV : List UInt8)
    (ca : Nat) (qa : List Step) (oa la capa : Nat) (A : List UInt8)
    (hout : readPath (.arr st.heap) (.idx co :: qo) = some (.arr (os.map .u8)))
    (hlo : lo = lp + ts ∧ lo ≤ capo ∧ oo + lo ≤ os.length)
    (hpt : readRange st cp qp op lp = some (P.map .u8)) (hcp : lp ≤ capp)
    (hiv : readRange st cn qn on ln = some (IV.map .u8)) (hcn : ln ≤ capn)
    (haad : readRange st ca qa oa la = some (A.map .u8)) (hca : la ≤ capa)
    (hsup : Spec.GCM.Supported IV P A (8 * ts)) (hco : 13 ≤ co ∧ gc ≠ co)
    (hov : inexactOverlap (.hslice co qo oo lo capo) (.hslice cp qp op lp capp) = false ∧
      anyOverlap (.hslice co qo oo lo capo) (.hslice ca qa oa la capa) = false)
    (hq : (cp = co → qp = qo) ∧ (ca = co → qa = qo)) :
    ∃ hp0 hp', modP (.arr st.heap) (.idx co :: qo) (fun _ => some (.arr ((os.take oo ++
          (Spec.GCM.gcmAE (Spec.AES.cipher Nr w) IV P A (8 * ts)).1 ++
          (Spec.GCM.gcmAE (Spec.AES.cipher Nr w) IV P A (8 * ts)).2 ++ os.drop (oo + lo)).map .u8)))
        = some (.arr hp0) ∧
      Grows hp0 hp' ∧ GcmOK hp' st.globals ∧
      invoke gcmProg (callWith gcmProg (n + 6)) "gcmSeal"
          [.hslice co qo oo lo capo, .hptr gc gp, .hslice cn qn on ln capn,
           .hslice cp qp op lp capp, .hslice ca qa oa la capa] st
        = .ok (none, { st with heap := hp' }) := by
  let args : List GoValue := [.hslice co qo oo lo capo, .hptr gc gp, .hslice cn qn on ln capn,
    .hslice cp qp op lp capp, .hslice ca qa oa la capa]
  let E : List (String × GoValue) := [("out", .hslice co qo oo lo capo), ("g", .hptr gc gp),
    ("nonce", .hslice cn qn on ln capn), ("plaintext", .hslice cp qp op lp capp),
    ("data", .hslice ca qa oa la capa)]
  let S := mkSt E st.store (st.frames ++ [st.env]) st.heap st.globals
  obtain ⟨hp0, hp', hm, hgr, hG', hinv⟩ := sealGeneric_eq hX n S hG gc gp Nr w pad dec ns ts hg hNr hw
    hks co qo oo lo capo os cp qp op lp capp P cn qn on ln capn IV ca qa oa la capa A hout hlo hpt hcp
    hiv hcn haad hca hsup hco hov hq
  refine ⟨hp0, hp', hm, hgr, hG', ?_⟩
  have hbody : evalStmts S gcmSealBody (callWith gcmProg (n + 6))
      = .ok (mkSt E st.store (st.frames ++ [st.env]) hp' st.globals, none) := by
    refine evalStmts_of_fallthrough _ _ _ _ _ ?_
    rw [gcmSealBody, evalStmtList_cons _ _ _ _ _ _ (call_S "sealGeneric" _ args none hp' _
      defaultLoopFuel rfl (by rw [callWith_succ]; exact hinv))]
    exact evalStmtList_nil _ _ _
  exact invoke_S gcmProg _ "gcmSeal" _ args st none E E hp' lookup_gcmSeal gcmSeal_distinct rfl hbody

/-! ## `openGeneric` -/

/-- The statements of `openGeneric` after the shared ones, up to the
    comparison of the tags. -/
def openMid : List GoStmt :=
  [.define
     "tag"
     (.slice
        (.var "ciphertext")
        (.bin .sub (.len (.var "ciphertext")) (.load (.fld (.deref (.var "g")) "tagSize")))
        (.len (.var "ciphertext"))),
   .assign
     "ciphertext"
     (.slice
        (.var "ciphertext")
        (.lit 0)
        (.bin .sub (.len (.var "ciphertext")) (.load (.fld (.deref (.var "g")) "tagSize")))),
   .varDeclHeap "expectedTag" (.array 16 .byte),
   .call
     "gcmAuthGeneric"
     [.slice (.addr (.deref (.var "expectedTag"))) (.lit 0) (.lit 16),
      .addr (.deref (.var "H")),
      .addr (.deref (.var "tagMask")),
      .var "ciphertext",
      .var "additionalData"],
   .callTo
     (some (.var "%t0"))
     "subtle.ConstantTimeCompare"
     [.slice
        (.addr (.deref (.var "expectedTag")))
        (.lit 0)
        (.load (.fld (.deref (.var "g")) "tagSize")),
      .var "tag"]]

/-- The branch on the comparison: the error, or the decryption. -/
def openFail : List GoStmt :=
  [.define "%t1" (.global "errOpen"),
   .define "%t2" (.load (.deref (.var "%t1"))),
   .ret (.var "%t2")]

def openTail : List GoStmt :=
  [.ifElse (.bin .ne (.var "%t0") (.lit 1)) openFail [],
   .call
     "gcmCounterCryptGeneric"
     [.addr (.fld (.deref (.var "g")) "cipher"),
      .var "out",
      .var "ciphertext",
      .addr (.deref (.var "counter"))],
   .ret .errNil]

theorem openGenericBody_eq : openGenericBody = (preBody ++ openMid) ++ openTail := rfl

theorem i64_ofNat_sub (a b : Nat) (h : b ≤ a) : Int64.ofNat a - Int64.ofNat b = Int64.ofNat (a - b) := by
  have e : Int64.ofNat a = Int64.ofNat (a - b) + Int64.ofNat b := by
    rw [← Int64.ofNat_add, Nat.sub_add_cancel h]
  rw [e, Int64.add_sub_cancel]

/-- `len(x) - g.tagSize`. -/
theorem ev_len_sub (st : State) (x : String) (c : Nat) (q : List Step) (o l cap : Nat) (gc : Nat)
    (gp : List Step) (blk : GoValue) (ns ts : Nat)
    (hx : st.env.lookup x = some (.hslice c q o l cap)) (hl : l < 2 ^ 63) (ht : ts ≤ l)
    (hg : st.env.lookup "g" = some (.hptr gc gp))
    (hv : readPath (.arr st.heap) (.idx gc :: gp) = some (gcmVal blk ns ts)) :
    evalExpr st (.bin .sub (.len (.var x)) (.load (.fld (.deref (.var "g")) "tagSize")))
      = some (.i64 (Int64.ofNat (l - ts))) := by
  rw [evalExpr_bin_plain st .sub _ _ rfl rfl nofun nofun, evalExpr_len_hslice st x c q o l cap hx hl,
    ev_tagSize st gc gp blk ns ts hg hv]
  simp only [Option.bind_some, binVal_i64, applyIntOp, i64Ops]
  rw [i64_ofNat_sub l ts ht]

/-- `%t0 != 1` for the comparison's result. -/
theorem ev_ne1 (st : State) (c : Prop) [Decidable c]
    (hx : st.env.lookup "%t0" = some (.i64 (if c then 1 else 0))) :
    evalExpr st (.bin .ne (.var "%t0") (.lit 1)) = some (.bool (!decide c)) := by
  rw [evalExpr_bin_litr st .ne _ 1 rfl nofun nofun]
  simp only [evalExpr, hx, Option.bind_some, coerceLit]
  by_cases h : c <;> simp [h, binVal_i64, applyIntOp, i64Ops] <;> decide

/-- `GCM-AD` with a tag of the right length: the plaintext when the tag is
    `MSB_t(GCTR_K(J0, S))`, FAIL otherwise. -/
theorem gcmAD_eq (ciph : List UInt8 → List UInt8) (IV C A T : List UInt8) (ts : Nat)
    (hT : T.length = ts) :
    Spec.GCM.gcmAD ciph IV C A T (8 * ts)
      = if (Spec.GCM.gctr ciph (Spec.GCM.j0 (toBlock (ciph (List.replicate 16 0))) IV)
            (ofBlock (Spec.GCM.authBlock (toBlock (ciph (List.replicate 16 0))) A C))).take ts = T
        then some (Spec.GCM.gctr ciph (inc32 (Spec.GCM.j0 (toBlock (ciph (List.replicate 16 0))) IV)) C)
        else none := by
  have h8 : (8 * ts) / 8 = ts := by omega
  simp only [Spec.GCM.gcmAD, hT, ne_eq, not_true_eq_false, ite_false, h8]

theorem open_mid (hX : XorBytesSpec gcmProg) (n : Nat) (st : State)
    (hG : GcmOK st.heap st.globals) (gc : Nat) (gp : List Step) (Nr : Nat) (w : List Spec.AES.Word)
    (pad dec : List UInt32) (ns ts : Nat)
    (hg : readPath (.arr st.heap) (.idx gc :: gp)
      = some (gcmVal (blockOf (bxValue Nr (w.map packW ++ pad) dec)) ns ts))
    (hNr : 2 ≤ Nr ∧ Nr ≤ 14) (hw : w.length = 4 * (Nr + 1))
    (hks : (w.map packW ++ pad).length = 60) (O : GoValue)
    (cct : Nat) (qct : List Step) (oct lct capct : Nat) (C Tg : List UInt8)
    (cn : Nat) (qn : List Step) (on ln capn : Nat) (IV : List UInt8)
    (ca : Nat) (qa : List Step) (oa la capa : Nat) (A : List UInt8)
    (hct : readRange st cct qct oct lct = some ((C ++ Tg).map .u8)) (hcct : lct ≤ capct)
    (hiv : readRange st cn qn on ln = some (IV.map .u8)) (hcn : ln ≤ capn)
    (haad : readRange st ca qa oa la = some (A.map .u8)) (hca : la ≤ capa)
    (hsup : Spec.GCM.Supported IV C A (8 * ts)) (hTg : Tg.length = ts) :
    ∃ (E7 : List (String × GoValue)) (T : List GoValue), GcmOK (st.heap ++ T) st.globals ∧
      nth? T 1 = some (.arr ((ofBlock (inc32 (jOf Nr w IV))).map .u8)) ∧
      E7.lookup "%t0" = some (.i64 (if (Spec.GCM.gctr (Spec.AES.cipher Nr w) (jOf Nr w IV)
        (ofBlock (Spec.GCM.authBlock (toBlock (hOf Nr w)) A C))).take ts = Tg then 1 else 0)) ∧
      E7.lookup "g" = some (.hptr gc gp) ∧ E7.lookup "out" = some O ∧
      E7.lookup "ciphertext" = some (.hslice cct qct oct C.length capct) ∧
      E7.lookup "counter" = some (.hptr (st.heap.length + 1) []) ∧
      evalStmtList (mkSt [("out", O), ("g", .hptr gc gp), ("nonce", .hslice cn qn on ln capn),
          ("ciphertext", .hslice cct qct oct lct capct), ("additionalData", .hslice ca qa oa la capa)]
          st.store (st.frames ++ [st.env]) st.heap st.globals) (preBody ++ openMid)
          (callWith gcmProg (n + 5)) defaultLoopFuel
        = .ok (mkSt E7 st.store (st.frames ++ [st.env]) (st.heap ++ T) st.globals, .fallthrough) := by
  have hts := sup_ts IV C A ts hsup
  obtain ⟨-, -, hCl, hAl, hIVl⟩ := hsup
  have hctl : (C ++ Tg).length = lct := by simpa using readRange_len hct
  have hal : A.length = la := by simpa using readRange_len haad
  have hivl : IV.length = ln := by simpa using readRange_len hiv
  let lC := C.length
  have hlct : lct = lC + ts := by simp at hctl; omega
  let H := st.heap
  let s := st.store
  let F := st.frames ++ [st.env]
  let g := st.globals
  let L := H.length
  have hL : 13 ≤ L := nth?_lt _ _ _ hG.2.2.2.2
  have hcL : cct < L := readRange_cell_lt st cct qct oct lct _ hct
  let N := GoValue.hslice cn qn on ln capn
  let Cv := GoValue.hslice cct qct oct lct capct
  let Av := GoValue.hslice ca qa oa la capa
  let rest : List (String × GoValue) := [("ciphertext", Cv), ("additionalData", Av)]
  let E0 : List (String × GoValue) := ("out", O) :: ("g", .hptr gc gp) :: ("nonce", N) :: rest
  let calls := callWith gcmProg (n + 5)
  let ciph := Spec.AES.cipher Nr w
  have hcl : ∀ b, (ciph b).length = 16 := cipher_len Nr w
  let J := jOf Nr w IV
  let Hb := hOf Nr w
  let mask := ciph (ofBlock J)
  have hmask : mask.length = 16 := hcl _
  have hHb : Hb.length = 16 := hcl _
  obtain ⟨R, hGR, hpre⟩ := pre_S hX n O N rest s F H g hG gc gp Nr w pad dec ns ts hg hNr hw hks cn qn
    on ln capn IV rfl ((readRange_of_heap_eq _ st rfl _ _ _ _).trans hiv) hcn (by omega)
  let T0 := preCells Nr w IV ++ R
  have hH0 : H ++ preCells Nr w IV ++ R = H ++ T0 := by simp [T0]
  rw [hH0] at hGR hpre
  have hT0 : ∀ k x, nth? (preCells Nr w IV) k = some x →
      readPath (.arr (H ++ T0 ++ [GoValue.arr ((List.replicate 16 (0 : UInt8)).map .u8)]))
        [.idx (L + k)] = some x := by
    intro k x hx
    rw [readPath_idx1, List.append_assoc, nth?_append_right]
    simp only [T0, List.append_assoc]
    rw [nth?_append_left _ _ _ (nth?_lt _ _ _ hx), hx]
  have hg0 : readPath (.arr (H ++ T0)) (.idx gc :: gp)
      = some (gcmVal (blockOf (bxValue Nr (w.map packW ++ pad) dec)) ns ts) := rd_app2 _ _ _ _ _ hg
  -- `tag := ciphertext[len(ciphertext)-tagSize:]`
  let E3 := preEnv L E0
  let S0 := mkSt E3 s F (H ++ T0) g
  let TgV := GoValue.hslice cct qct (oct + lC) ts (capct - lC)
  let E5 : List (String × GoValue) := ("tag", TgV) :: E3
  have m1 : evalStmt S0 (.define "tag" (.slice (.var "ciphertext")
      (.bin .sub (.len (.var "ciphertext")) (.load (.fld (.deref (.var "g")) "tagSize")))
      (.len (.var "ciphertext")))) calls defaultLoopFuel = .ok (mkSt E5 s F (H ++ T0) g, .fallthrough) := by
    refine define_val_S "tag" _ TgV calls defaultLoopFuel ?_ rfl
    rw [evalExpr_slice_hslice S0 "ciphertext" cct qct oct lct capct _ _ lC lct rfl
      (natOperand_i64 _ _ lC (by
        rw [ev_len_sub S0 "ciphertext" cct qct oct lct capct gc gp _ ns ts rfl (by omega) (by omega) rfl hg0]
        congr 3; omega) (by omega))
      (natOperand_i64 _ _ lct (evalExpr_len_hslice S0 "ciphertext" cct qct oct lct capct rfl (by omega))
        (by omega)) (by omega) hcct]
    simp only [TgV]
    congr 3
    omega
  -- `ciphertext = ciphertext[:len(ciphertext)-tagSize]`
  let Cv' := GoValue.hslice cct qct oct lC capct
  let E0' : List (String × GoValue) := ("out", O) :: ("g", .hptr gc gp) :: ("nonce", N) ::
    ("ciphertext", Cv') :: ("additionalData", Av) :: []
  let E5' : List (String × GoValue) := ("tag", TgV) :: preEnv L E0'
  let S1 := mkSt E5 s F (H ++ T0) g
  have m2 : evalStmt S1 (.assign "ciphertext" (.slice (.var "ciphertext") (.lit 0)
      (.bin .sub (.len (.var "ciphertext")) (.load (.fld (.deref (.var "g")) "tagSize"))))) calls
      defaultLoopFuel = .ok (mkSt E5' s F (H ++ T0) g, .fallthrough) := by
    refine assign_S "ciphertext" _ Cv' E5' calls defaultLoopFuel ?_ rfl rfl
    rw [evalExpr_slice_hslice S1 "ciphertext" cct qct oct lct capct _ _ 0 lC rfl
      (natOperand_lit _ 0 (by omega))
      (natOperand_i64 _ _ lC (by
        rw [ev_len_sub S1 "ciphertext" cct qct oct lct capct gc gp _ ns ts rfl (by omega) (by omega) rfl hg0]
        congr 3; omega) (by omega)) (by omega) (by omega)]
    simp [Cv']
  -- `var expectedTag [16]byte`
  let K := (H ++ T0).length
  let Z : List UInt8 := List.replicate 16 0
  have hZ : Z.length = 16 := by simp [Z]
  let Zc := GoValue.arr (Z.map .u8)
  let E6 : List (String × GoValue) := ("expectedTag", .hptr K []) :: E5'
  have m3 : evalStmt (mkSt E5' s F (H ++ T0) g) (.varDeclHeap "expectedTag" (.array 16 .byte)) calls
      defaultLoopFuel = .ok (mkSt E6 s F (H ++ T0 ++ [Zc]) g, .fallthrough) := by
    rw [varDeclHeap_eq _ _ _ Zc _ _ rfl]
    rfl
  -- `gcmAuthGeneric(expectedTag[:], &H, &tagMask, ciphertext, additionalData)`
  let S2 := mkSt E6 s F (H ++ T0 ++ [Zc]) g
  have hK : L + 3 ≤ K := by simp [K, L, T0, preCells]
  have hctC : readRange S2 cct qct oct lC = some (C.map .u8) := by
    have h1 := readRange_sub st cct qct oct lct _ 0 lC hct (by omega)
    rw [Nat.add_zero, List.drop_zero, ← List.map_take, List.take_left' rfl] at h1
    exact rr_app st S2 (T0 ++ [Zc]) (by simp [S2, H, mkSt]) _ _ _ _ _ h1
  obtain ⟨hq0, hq', hmq, hgrq, hGq, hinvq⟩ := gcmAuth_call hX n S2 (hGR.append [Zc]) K [] 0 16 16 Z
    L (L + 2) Hb mask cct qct oct lC capct C ca qa oa la capa A
    (by rw [readPath_idx1]; exact nth_last (H ++ T0) Zc) ⟨Nat.le_refl _, by simp [hZ], by omega⟩
    (by have := hT0 0 _ rfl; exact this) hHb (hT0 2 _ rfl) hmask hctC (by omega)
    (rr_app st S2 (T0 ++ [Zc]) (by simp [S2, H, mkSt]) _ _ _ _ _ haad) hca ⟨by omega, by omega⟩
    ((xorOk_iff _ _ _ _ _ _ _ _ _ _ _).mpr (Or.inl (disj_cells _ _ _ _ (by omega)))) (by omega)
  let EX := Spec.GCM.gctr ciph J (ofBlock (Spec.GCM.authBlock (toBlock Hb) A C))
  have hEX : ofBlock (Spec.GCM.ghash (toBlock Hb) (zpad A ++ zpad C ++ be64 (8 * la) ++ be64 (8 * lC))
      ^^^ toBlock mask) = EX := by
    rw [tag_eq ciph hcl J, ← hal]
    rfl
  have hEXl : EX.length = 16 := by rw [← hEX]; exact ofBlock_length _
  let EXc := GoValue.arr (EX.map .u8)
  rw [inplace_val Z _ hZ, hEX] at hmq
  have hmq' : modP (.arr (H ++ T0 ++ [Zc])) [.idx K] (fun _ => some EXc) = some (.arr hq0) := hmq
  rw [modP_last (H ++ T0) Zc EXc] at hmq'
  cases hmq'
  obtain ⟨R2, rfl⟩ : ∃ R2, hq' = H ++ T0 ++ [EXc] ++ R2 := ⟨_, grows_split _ _ hgrq⟩
  have hnZ : nth? S2.heap K = some Zc := nth_last (H ++ T0) Zc
  have m4 : evalStmt S2 (.call "gcmAuthGeneric"
      [.slice (.addr (.deref (.var "expectedTag"))) (.lit 0) (.lit 16), .addr (.deref (.var "H")),
       .addr (.deref (.var "tagMask")), .var "ciphertext", .var "additionalData"]) calls defaultLoopFuel
      = .ok (mkSt E6 s F (H ++ T0 ++ [EXc] ++ R2) g, .fallthrough) := by
    refine call_S "gcmAuthGeneric" _ [.hslice K [] 0 16 16, .hptr L [], .hptr (L + 2) [], Cv', Av] none
      _ calls defaultLoopFuel ?_ ?_
    · have e1 : evalExpr S2 (.slice (.addr (.deref (.var "expectedTag"))) (.lit 0) (.lit 16))
          = some (.hslice K [] 0 16 16) := by
        rw [evalExpr_slice_deref S2 "expectedTag" K (Z.map .u8) _ _ 0 16 rfl hnZ
          (natOperand_lit _ 0 (by omega)) (natOperand_lit _ 16 (by omega)) (by omega) (by simp [hZ])]
        simp [hZ]
      have e2 : evalExpr S2 (.addr (.deref (.var "H"))) = some (.hptr L []) :=
        ev_addr_deref S2 "H" L _ rfl (by have := hT0 0 _ rfl; rw [readPath_idx1] at this; exact this)
      have e3 : evalExpr S2 (.addr (.deref (.var "tagMask"))) = some (.hptr (L + 2) []) :=
        ev_addr_deref S2 "tagMask" (L + 2) _ rfl
          (by have := hT0 2 _ rfl; rw [readPath_idx1] at this; exact this)
      have e4 : evalExpr S2 (.var "ciphertext") = some Cv' := rfl
      have e5 : evalExpr S2 (.var "additionalData") = some Av := rfl
      show evalArgs S2 _ = _
      simp only [evalArgs, e1, e2, e3, e4, e5, Option.bind_eq_bind, Option.bind_some]
    · show callWith gcmProg (n + 5) _ _ _ = _
      rw [callWith_succ]
      exact hinvq
  -- `%t0 := subtle.ConstantTimeCompare(expectedTag[:tagSize], tag)`
  let T := T0 ++ [EXc] ++ R2
  have hHT : H ++ T0 ++ [EXc] ++ R2 = H ++ T := by simp [T]
  let S3 := mkSt E6 s F (H ++ T) g
  let r := GoValue.i64 (if EX.take ts = Tg then 1 else 0)
  have hnK : nth? (H ++ T) K = some EXc := by
    rw [← hHT, List.append_assoc]
    exact nth_mid (H ++ T0) EXc R2
  have hx : readRange S3 K [] 0 ts = some ((EX.take ts).map .u8) := by
    rw [readRange_eq S3 K [] 0 ts EXc (EX.map .u8) hnK rfl (by simp [hEXl]; omega)]
    simp [List.map_take]
  have hy : readRange S3 cct qct (oct + lC) ts = some (Tg.map .u8) := by
    have h1 := readRange_sub st cct qct oct lct _ lC ts hct (by omega)
    rw [← List.map_drop, ← List.map_take, List.drop_left' rfl, List.take_of_length_le (by omega)] at h1
    exact rr_app st S3 T (by simp [S3, H, mkSt]) _ _ _ _ _ h1
  have m5 : evalStmt S3 (.callTo (some (.var "%t0")) "subtle.ConstantTimeCompare"
      [.slice (.addr (.deref (.var "expectedTag"))) (.lit 0) (.load (.fld (.deref (.var "g")) "tagSize")),
       .var "tag"]) calls defaultLoopFuel
      = .ok (mkSt (("%t0", r) :: E6) s F (H ++ T) g, .fallthrough) := by
    refine callTo_fresh_S "%t0" "subtle.ConstantTimeCompare" _ [.hslice K [] 0 ts 16, TgV] r _ calls
      defaultLoopFuel ?_ ?_ rfl (by simp only [r]; split <;> rfl)
    · have hg3 : readPath (.arr (H ++ T)) (.idx gc :: gp)
          = some (gcmVal (blockOf (bxValue Nr (w.map packW ++ pad) dec)) ns ts) := rd_app2 _ _ _ _ _ hg
      have e1 : evalExpr S3 (.slice (.addr (.deref (.var "expectedTag"))) (.lit 0)
          (.load (.fld (.deref (.var "g")) "tagSize"))) = some (.hslice K [] 0 ts 16) := by
        rw [evalExpr_slice_deref S3 "expectedTag" K (EX.map .u8) _ _ 0 ts rfl hnK
          (natOperand_lit _ 0 (by omega))
          (natOperand_i64 _ _ ts (ev_tagSize S3 gc gp _ ns ts rfl hg3) (by omega)) (by omega)
          (by simp [hEXl]; omega)]
        simp [hEXl]
      have e2 : evalExpr S3 (.var "tag") = some TgV := rfl
      show evalArgs S3 _ = _
      simp only [evalArgs, e1, e2, Option.bind_eq_bind, Option.bind_some]
    · show callWith gcmProg (n + 5) _ _ _ = _
      rw [callWith_succ]
      exact constantTimeCompare_call (n + 3) S3 K [] 0 ts 16 cct qct (oct + lC) ts (capct - lC)
        (EX.take ts) Tg hx hy (by omega) (by omega)
  refine ⟨("%t0", r) :: E6, T, by rw [← hHT]; exact hGq, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rw [evalStmtList_append_fuel _ _ _ _ _ _ hpre, openMid, evalStmtList_cons _ _ _ _ _ _ m1,
    evalStmtList_cons _ _ _ _ _ _ m2, evalStmtList_cons _ _ _ _ _ _ m3,
    evalStmtList_cons _ _ _ _ _ _ m4, hHT, evalStmtList_cons _ _ _ _ _ _ m5]
  exact evalStmtList_nil _ _ _

/-- **Theorem 6, the tags agree.** `openGeneric(out, g, nonce, C ‖ T,
    additionalData)` on a keyed `GCM`, with `GCM-AD_K(IV, C, A, T)` giving
    `P`, returns `nil` and writes `P` over `out`; every other cell below the
    caller's heap is as it was, the rest are fresh. In place too: `out` may
    be the head of the ciphertext. -/
theorem openGeneric_ok (hX : XorBytesSpec gcmProg) (n : Nat) (st : State)
    (hG : GcmOK st.heap st.globals) (gc : Nat) (gp : List Step) (Nr : Nat) (w : List Spec.AES.Word)
    (pad dec : List UInt32) (ns ts : Nat)
    (hg : readPath (.arr st.heap) (.idx gc :: gp)
      = some (gcmVal (blockOf (bxValue Nr (w.map packW ++ pad) dec)) ns ts))
    (hNr : 2 ≤ Nr ∧ Nr ≤ 14) (hw : w.length = 4 * (Nr + 1))
    (hks : (w.map packW ++ pad).length = 60)
    (co : Nat) (qo : List Step) (oo lo capo : Nat) (os : List UInt8)
    (cct : Nat) (qct : List Step) (oct lct capct : Nat) (C Tg : List UInt8)
    (cn : Nat) (qn : List Step) (on ln capn : Nat) (IV : List UInt8)
    (ca : Nat) (qa : List Step) (oa la capa : Nat) (A P : List UInt8)
    (hout : readPath (.arr st.heap) (.idx co :: qo) = some (.arr (os.map .u8)))
    (hlo : lo = C.length ∧ lo ≤ capo ∧ oo + lo ≤ os.length)
    (hct : readRange st cct qct oct lct = some ((C ++ Tg).map .u8)) (hcct : lct ≤ capct)
    (hiv : readRange st cn qn on ln = some (IV.map .u8)) (hcn : ln ≤ capn)
    (haad : readRange st ca qa oa la = some (A.map .u8)) (hca : la ≤ capa)
    (hsup : Spec.GCM.Supported IV C A (8 * ts)) (hTg : Tg.length = ts) (hco : 13 ≤ co ∧ gc ≠ co)
    (hov : inexactOverlap (.hslice co qo oo lo capo) (.hslice cct qct oct lct capct) = false)
    (hq : cct = co → qct = qo)
    (hP : Spec.GCM.gcmAD (Spec.AES.cipher Nr w) IV C A Tg (8 * ts) = some P) :
    ∃ hp0 hp', modP (.arr st.heap) (.idx co :: qo)
        (fun _ => some (.arr ((os.take oo ++ P ++ os.drop (oo + lo)).map .u8))) = some (.arr hp0) ∧
      Grows hp0 hp' ∧ GcmOK hp' st.globals ∧
      invoke gcmProg (callWith gcmProg (n + 5)) "openGeneric"
          [.hslice co qo oo lo capo, .hptr gc gp, .hslice cn qn on ln capn,
           .hslice cct qct oct lct capct, .hslice ca qa oa la capa] st
        = .ok (some (.err none), { st with heap := hp' }) := by
  obtain ⟨hlo1, hlo2, hlo3⟩ := hlo
  subst hlo1
  have hts := sup_ts IV C A ts hsup
  have hCl : C.length < 2 ^ 36 := hsup.2.2.1
  have hctl : (C ++ Tg).length = lct := by simpa using readRange_len hct
  let lC := C.length
  have hlct : lct = lC + ts := by simp at hctl; omega
  let H := st.heap
  let s := st.store
  let F := st.frames ++ [st.env]
  let g := st.globals
  let L := H.length
  have hcL : cct < L := readRange_cell_lt st cct qct oct lct _ hct
  have hgcL : gc < L := cell_lt hg
  have hcoL : co < L := cell_lt hout
  let O := GoValue.hslice co qo oo lC capo
  let calls := callWith gcmProg (n + 5)
  let ciph := Spec.AES.cipher Nr w
  have hcl : ∀ b, (ciph b).length = 16 := cipher_len Nr w
  let J := jOf Nr w IV
  obtain ⟨E7, T, hGT, hT1, hr, hgE, hoE, hcE, hcntE, hmid⟩ := open_mid hX n st hG gc gp Nr w pad dec
    ns ts hg hNr hw hks O cct qct oct lct capct C Tg cn qn on ln capn IV ca qa oa la capa A hct hcct
    hiv hcn haad hca hsup hTg
  rw [gcmAD_eq _ _ _ _ _ _ hTg] at hP
  split at hP
  case isFalse => cases hP
  case isTrue hc =>
  cases hP
  have hc' : (Spec.GCM.gctr (Spec.AES.cipher Nr w) (jOf Nr w IV)
      (ofBlock (Spec.GCM.authBlock (toBlock (hOf Nr w)) A C))).take ts = Tg := hc
  let Sm := mkSt E7 s F (H ++ T) g
  have t1 : evalStmt Sm (.ifElse (.bin .ne (.var "%t0") (.lit 1)) openFail []) calls defaultLoopFuel
      = .ok (Sm, .fallthrough) := by
    have := ifElse_false_S (e := E7) (s := s) (fs := F) (hp := H ++ T) (g := g) _ openFail [] E7
      (H ++ T) .fallthrough calls defaultLoopFuel
      (by rw [ev_ne1 Sm _ hr, decide_eq_true hc']; rfl) (evalStmtList_nil _ _ _)
    rw [scopeOut_self] at this
    exact this
  -- `gcmCounterCryptGeneric(&g.cipher, out, ciphertext, &counter)`
  have hb : readPath (.arr (H ++ T)) (.idx gc :: (gp ++ [.fld "cipher"]))
      = some (blockOf (bxValue Nr (w.map packW ++ pad) dec)) := rd_app2 _ _ _ _ _ (readPath_cipher hg)
  have hsrc : readRange Sm cct qct oct lC = some (C.map .u8) := by
    have h1 := readRange_sub st cct qct oct lct _ 0 lC hct (by omega)
    rw [Nat.add_zero, List.drop_zero, ← List.map_take, List.take_left' rfl] at h1
    exact rr_app st Sm T (by simp [Sm, H, mkSt]) _ _ _ _ _ h1
  have hctr : readPath (.arr (H ++ T)) [.idx (L + 1)]
      = some (.arr ((ofBlock (inc32 J)).map .u8)) := by
    rw [readPath_idx1]
    show nth? (H ++ T) (H.length + 1) = _
    rw [nth?_append_right, hT1]
  have hov1 := xorOk_of_overlap co qo oo lC capo cct qct oct lct capct capct lC (Nat.le_refl _)
    (by omega) hq hov
  obtain ⟨hp1, hp1b, hp1', hm1, hm1b, hgr1, hG1, hinv1⟩ := gcmCounterCrypt_call hX n Sm gc gp Nr w pad
    dec co qo oo lC capo os cct qct oct lC capct C (L + 1) [] (ofBlock (inc32 J)) hGT hNr hw hks hb
    hsrc (by omega) (rd_app2 _ _ _ _ _ hout) ⟨Nat.le_refl _, hlo2, hlo3, by omega⟩ hctr
    (ofBlock_length _) hov1 hCl ⟨hco.1, by omega, hco.2, by omega, by omega, by omega⟩
  rw [toBlock_ofBlock] at hm1
  let Pt := Spec.GCM.gctr ciph (inc32 J) C
  obtain ⟨hpA, hA⟩ := Go.Gate.Sha512Put.modP_heap_of_read H co qo _
    (.arr ((os.take oo ++ Pt ++ os.drop (oo + lC)).map .u8)) hout
  have hAT := modP_cells_append H hpA T co qo _ hA
  have hm1' : modP (.arr (H ++ T)) (.idx co :: qo)
      (fun _ => some (.arr ((os.take oo ++ Pt ++ os.drop (oo + lC)).map .u8))) = some (.arr hp1) := hm1
  rw [hAT] at hm1'
  cases hm1'
  have hpAl : hpA.length = L := modP_len hA
  obtain ⟨T1, rfl⟩ := modP_keep hpA T hp1b (L + 1) [] _ (by omega) hm1b
  obtain ⟨R1, rfl⟩ : ∃ R1, hp1' = hpA ++ T1 ++ R1 := ⟨_, grows_split _ _ hgr1⟩
  have t2 : evalStmt Sm (.call "gcmCounterCryptGeneric" [.addr (.fld (.deref (.var "g")) "cipher"),
      .var "out", .var "ciphertext", .addr (.deref (.var "counter"))]) calls defaultLoopFuel
      = .ok (mkSt E7 s F (hpA ++ (T1 ++ R1)) g, .fallthrough) := by
    refine call_S "gcmCounterCryptGeneric" _ [.hptr gc (gp ++ [.fld "cipher"]), O,
      .hslice cct qct oct lC capct, .hptr (L + 1) []] none _ calls defaultLoopFuel ?_ ?_
    · have e1 := ev_cipher Sm gc gp _ hgE hb
      have e4 : evalExpr Sm (.addr (.deref (.var "counter"))) = some (.hptr (L + 1) []) :=
        ev_addr_deref Sm "counter" (L + 1) _ hcntE (by rw [readPath_idx1] at hctr; exact hctr)
      have e2 : evalExpr Sm (.var "out") = some O := hoE
      have e3 : evalExpr Sm (.var "ciphertext") = some (.hslice cct qct oct lC capct) := hcE
      show evalArgs Sm _ = _
      simp only [evalArgs, e1, e2, e3, e4, Option.bind_eq_bind, Option.bind_some]
    · show callWith gcmProg (n + 5) _ _ _ = _
      rw [callWith_succ, ← List.append_assoc]
      exact hinv1
  have t3 : evalStmt (mkSt E7 s F (hpA ++ (T1 ++ R1)) g) (.ret .errNil) calls defaultLoopFuel
      = .ok (mkSt E7 s F (hpA ++ (T1 ++ R1)) g, .returned (some (.err none))) :=
    ret_S _ (.err none) calls defaultLoopFuel rfl rfl
  have hbody : evalStmts (mkSt [("out", O), ("g", .hptr gc gp), ("nonce", .hslice cn qn on ln capn),
      ("ciphertext", .hslice cct qct oct lct capct), ("additionalData", .hslice ca qa oa la capa)]
      s F H g) openGenericBody calls
      = .ok (mkSt E7 s F (hpA ++ (T1 ++ R1)) g, some (.err none)) := by
    refine evalStmts_of_returned _ _ _ _ _ _ ?_
    rw [openGenericBody_eq, evalStmtList_append_fuel _ _ _ _ _ _ hmid, openTail,
      evalStmtList_cons _ _ _ _ _ _ t1, evalStmtList_cons _ _ _ _ _ _ t2]
    exact evalStmtList_cons_ret _ _ _ _ _ _ _ t3
  have hG1' : GcmOK (hpA ++ (T1 ++ R1)) g := by rw [← List.append_assoc]; exact hG1
  exact ⟨hpA, hpA ++ (T1 ++ R1), hA, Grows.append _ _, hG1',
    invoke_S gcmProg calls "openGeneric" _ _ st _ _ E7 _ lookup_openGeneric openGeneric_distinct
      rfl hbody⟩

/-- **Theorem 6, the tags differ.** When `GCM-AD_K(IV, C, A, T)` fails,
    `openGeneric` returns `errOpen`'s value, the authentication error, and
    every cell below the caller's heap reads as before: `out` is untouched,
    in place or not. -/
theorem openGeneric_fail (hX : XorBytesSpec gcmProg) (n : Nat) (st : State)
    (hG : GcmOK st.heap st.globals) (gc : Nat) (gp : List Step) (Nr : Nat) (w : List Spec.AES.Word)
    (pad dec : List UInt32) (ns ts : Nat)
    (hg : readPath (.arr st.heap) (.idx gc :: gp)
      = some (gcmVal (blockOf (bxValue Nr (w.map packW ++ pad) dec)) ns ts))
    (hNr : 2 ≤ Nr ∧ Nr ≤ 14) (hw : w.length = 4 * (Nr + 1))
    (hks : (w.map packW ++ pad).length = 60) (out : GoValue)
    (cct : Nat) (qct : List Step) (oct lct capct : Nat) (C Tg : List UInt8)
    (cn : Nat) (qn : List Step) (on ln capn : Nat) (IV : List UInt8)
    (ca : Nat) (qa : List Step) (oa la capa : Nat) (A : List UInt8)
    (hct : readRange st cct qct oct lct = some ((C ++ Tg).map .u8)) (hcct : lct ≤ capct)
    (hiv : readRange st cn qn on ln = some (IV.map .u8)) (hcn : ln ≤ capn)
    (haad : readRange st ca qa oa la = some (A.map .u8)) (hca : la ≤ capa)
    (hsup : Spec.GCM.Supported IV C A (8 * ts)) (hTg : Tg.length = ts)
    (hF : Spec.GCM.gcmAD (Spec.AES.cipher Nr w) IV C A Tg (8 * ts) = none) :
    ∃ hp', Grows st.heap hp' ∧ GcmOK hp' st.globals ∧
      invoke gcmProg (callWith gcmProg (n + 5)) "openGeneric"
          [out, .hptr gc gp, .hslice cn qn on ln capn, .hslice cct qct oct lct capct,
           .hslice ca qa oa la capa] st
        = .ok (some (.err (some "cipher: message authentication failed")), { st with heap := hp' }) := by
  let H := st.heap
  let s := st.store
  let F := st.frames ++ [st.env]
  let g := st.globals
  let calls := callWith gcmProg (n + 5)
  obtain ⟨E7, T, hGT, -, hr, -, -, -, -, hmid⟩ := open_mid hX n st hG gc gp Nr w pad dec
    ns ts hg hNr hw hks out cct qct oct lct capct C Tg cn qn on ln capn IV ca qa oa la capa A hct hcct
    hiv hcn haad hca hsup hTg
  rw [gcmAD_eq _ _ _ _ _ _ hTg] at hF
  split at hF
  case isTrue => cases hF
  case isFalse hc =>
  have hc' : ¬ (Spec.GCM.gctr (Spec.AES.cipher Nr w) (jOf Nr w IV)
      (ofBlock (Spec.GCM.authBlock (toBlock (hOf Nr w)) A C))).take ts = Tg := hc
  let Sm := mkSt E7 s F (H ++ T) g
  let E8 : List (String × GoValue) := ("%t2", errCell) :: ("%t1", .hptr 11 []) :: E7
  have f1 : evalStmt Sm (.define "%t1" (.global "errOpen")) calls defaultLoopFuel
      = .ok (mkSt (("%t1", .hptr 11 []) :: E7) s F (H ++ T) g, .fallthrough) :=
    define_global_S "%t1" "errOpen" 11 calls defaultLoopFuel hGT.2.1
  have f2 : evalStmt (mkSt (("%t1", .hptr 11 []) :: E7) s F (H ++ T) g)
      (.define "%t2" (.load (.deref (.var "%t1")))) calls defaultLoopFuel
      = .ok (mkSt E8 s F (H ++ T) g, .fallthrough) :=
    define_val_S "%t2" _ errCell calls defaultLoopFuel
      (by rw [evalExpr_load_deref _ "%t1" 11 rfl]; exact hGT.2.2.2.1) rfl
  have f3 : evalStmt (mkSt E8 s F (H ++ T) g) (.ret (.var "%t2")) calls defaultLoopFuel
      = .ok (mkSt E8 s F (H ++ T) g, .returned (some errCell)) :=
    ret_S _ errCell calls defaultLoopFuel rfl rfl
  have hbr : evalStmtList Sm openFail calls defaultLoopFuel
      = .ok (mkSt E8 s F (H ++ T) g, .returned (some errCell)) := by
    rw [openFail, evalStmtList_cons _ _ _ _ _ _ f1, evalStmtList_cons _ _ _ _ _ _ f2]
    exact evalStmtList_cons_ret _ _ _ _ _ _ _ f3
  have t1 := ifElse_true_S (e := E7) (s := s) (fs := F) (hp := H ++ T) (g := g) _ openFail [] E8
    (H ++ T) (.returned (some errCell)) calls defaultLoopFuel
    (by rw [ev_ne1 Sm _ hr, decide_eq_false hc']; rfl) hbr
  have hbody : evalStmts (mkSt [("out", out), ("g", .hptr gc gp), ("nonce", .hslice cn qn on ln capn),
      ("ciphertext", .hslice cct qct oct lct capct), ("additionalData", .hslice ca qa oa la capa)]
      s F H g) openGenericBody calls
      = .ok (mkSt (scopeOut E7.length E8) s F (H ++ T) g, some errCell) := by
    refine evalStmts_of_returned _ _ _ _ _ _ ?_
    rw [openGenericBody_eq, evalStmtList_append_fuel _ _ _ _ _ _ hmid, openTail]
    exact evalStmtList_cons_ret _ _ _ _ _ _ _ t1
  exact ⟨H ++ T, Grows.append _ _, hGT,
    invoke_S gcmProg calls "openGeneric" _ _ st _ _ _ _ lookup_openGeneric openGeneric_distinct
      rfl hbody⟩

/-- `gcmOpen`'s body around a call of `openGeneric` returning an error value. -/
theorem gcmOpen_of (n : Nat) (st : State) (out g nonce ct data : GoValue) (m : Option String)
    (hp' : List GoValue)
    (hinv : invoke gcmProg (callWith gcmProg (n + 5)) "openGeneric" [out, g, nonce, ct, data]
      (mkSt [("out", out), ("g", g), ("nonce", nonce), ("ciphertext", ct), ("data", data)] st.store
        (st.frames ++ [st.env]) st.heap st.globals)
      = .ok (some (.err m), mkSt [("out", out), ("g", g), ("nonce", nonce), ("ciphertext", ct),
          ("data", data)] st.store (st.frames ++ [st.env]) hp' st.globals)) :
    invoke gcmProg (callWith gcmProg (n + 6)) "gcmOpen" [out, g, nonce, ct, data] st
      = .ok (some (.err m), { st with heap := hp' }) := by
  let E : List (String × GoValue) :=
    [("out", out), ("g", g), ("nonce", nonce), ("ciphertext", ct), ("data", data)]
  have c1 := callTo_fresh_S (e := E) (s := st.store) (fs := st.frames ++ [st.env]) (hp := st.heap)
    (g := st.globals) "%t0" "openGeneric"
    [.var "out", .var "g", .var "nonce", .var "ciphertext", .var "data"] [out, g, nonce, ct, data]
    (.err m) hp' (callWith gcmProg (n + 6)) defaultLoopFuel rfl (by rw [callWith_succ]; exact hinv)
    rfl rfl
  have c2 := ret_S (e := ("%t0", .err m) :: E) (s := st.store) (fs := st.frames ++ [st.env])
    (hp := hp') (g := st.globals) (.var "%t0") (.err m) (callWith gcmProg (n + 6)) defaultLoopFuel
    rfl rfl
  have hbody : evalStmts (mkSt E st.store (st.frames ++ [st.env]) st.heap st.globals) gcmOpenBody
      (callWith gcmProg (n + 6))
      = .ok (mkSt (("%t0", .err m) :: E) st.store (st.frames ++ [st.env]) hp' st.globals,
          some (.err m)) := by
    refine evalStmts_of_returned _ _ _ _ _ _ ?_
    rw [gcmOpenBody, evalStmtList_cons _ _ _ _ _ _ c1]
    exact evalStmtList_cons_ret _ _ _ _ _ _ _ c2
  exact invoke_S gcmProg _ "gcmOpen" _ _ st _ E _ hp' lookup_gcmOpen gcmOpen_distinct rfl hbody

/-- **Theorem 6, the tags agree**, through `gcmOpen` (`open`, renamed). -/
theorem gcmOpen_ok (hX : XorBytesSpec gcmProg) (n : Nat) (st : State)
    (hG : GcmOK st.heap st.globals) (gc : Nat) (gp : List Step) (Nr : Nat) (w : List Spec.AES.Word)
    (pad dec : List UInt32) (ns ts : Nat)
    (hg : readPath (.arr st.heap) (.idx gc :: gp)
      = some (gcmVal (blockOf (bxValue Nr (w.map packW ++ pad) dec)) ns ts))
    (hNr : 2 ≤ Nr ∧ Nr ≤ 14) (hw : w.length = 4 * (Nr + 1))
    (hks : (w.map packW ++ pad).length = 60)
    (co : Nat) (qo : List Step) (oo lo capo : Nat) (os : List UInt8)
    (cct : Nat) (qct : List Step) (oct lct capct : Nat) (C Tg : List UInt8)
    (cn : Nat) (qn : List Step) (on ln capn : Nat) (IV : List UInt8)
    (ca : Nat) (qa : List Step) (oa la capa : Nat) (A P : List UInt8)
    (hout : readPath (.arr st.heap) (.idx co :: qo) = some (.arr (os.map .u8)))
    (hlo : lo = C.length ∧ lo ≤ capo ∧ oo + lo ≤ os.length)
    (hct : readRange st cct qct oct lct = some ((C ++ Tg).map .u8)) (hcct : lct ≤ capct)
    (hiv : readRange st cn qn on ln = some (IV.map .u8)) (hcn : ln ≤ capn)
    (haad : readRange st ca qa oa la = some (A.map .u8)) (hca : la ≤ capa)
    (hsup : Spec.GCM.Supported IV C A (8 * ts)) (hTg : Tg.length = ts) (hco : 13 ≤ co ∧ gc ≠ co)
    (hov : inexactOverlap (.hslice co qo oo lo capo) (.hslice cct qct oct lct capct) = false)
    (hq : cct = co → qct = qo)
    (hP : Spec.GCM.gcmAD (Spec.AES.cipher Nr w) IV C A Tg (8 * ts) = some P) :
    ∃ hp0 hp', modP (.arr st.heap) (.idx co :: qo)
        (fun _ => some (.arr ((os.take oo ++ P ++ os.drop (oo + lo)).map .u8))) = some (.arr hp0) ∧
      Grows hp0 hp' ∧ GcmOK hp' st.globals ∧
      invoke gcmProg (callWith gcmProg (n + 6)) "gcmOpen"
          [.hslice co qo oo lo capo, .hptr gc gp, .hslice cn qn on ln capn,
           .hslice cct qct oct lct capct, .hslice ca qa oa la capa] st
        = .ok (some (.err none), { st with heap := hp' }) := by
  let S := mkSt [("out", .hslice co qo oo lo capo), ("g", .hptr gc gp),
    ("nonce", .hslice cn qn on ln capn), ("ciphertext", .hslice cct qct oct lct capct),
    ("data", .hslice ca qa oa la capa)] st.store (st.frames ++ [st.env]) st.heap st.globals
  obtain ⟨hp0, hp', hm, hgr, hG', hinv⟩ := openGeneric_ok hX n S hG gc gp Nr w pad dec ns ts hg hNr hw
    hks co qo oo lo capo os cct qct oct lct capct C Tg cn qn on ln capn IV ca qa oa la capa A P hout hlo
    hct hcct hiv hcn haad hca hsup hTg hco hov hq hP
  exact ⟨hp0, hp', hm, hgr, hG', gcmOpen_of n st _ _ _ _ _ none hp' hinv⟩

/-- **Theorem 6, the tags differ**, through `gcmOpen`: the authentication
    error, and every cell below the caller's heap as before. -/
theorem gcmOpen_fail (hX : XorBytesSpec gcmProg) (n : Nat) (st : State)
    (hG : GcmOK st.heap st.globals) (gc : Nat) (gp : List Step) (Nr : Nat) (w : List Spec.AES.Word)
    (pad dec : List UInt32) (ns ts : Nat)
    (hg : readPath (.arr st.heap) (.idx gc :: gp)
      = some (gcmVal (blockOf (bxValue Nr (w.map packW ++ pad) dec)) ns ts))
    (hNr : 2 ≤ Nr ∧ Nr ≤ 14) (hw : w.length = 4 * (Nr + 1))
    (hks : (w.map packW ++ pad).length = 60) (out : GoValue)
    (cct : Nat) (qct : List Step) (oct lct capct : Nat) (C Tg : List UInt8)
    (cn : Nat) (qn : List Step) (on ln capn : Nat) (IV : List UInt8)
    (ca : Nat) (qa : List Step) (oa la capa : Nat) (A : List UInt8)
    (hct : readRange st cct qct oct lct = some ((C ++ Tg).map .u8)) (hcct : lct ≤ capct)
    (hiv : readRange st cn qn on ln = some (IV.map .u8)) (hcn : ln ≤ capn)
    (haad : readRange st ca qa oa la = some (A.map .u8)) (hca : la ≤ capa)
    (hsup : Spec.GCM.Supported IV C A (8 * ts)) (hTg : Tg.length = ts)
    (hF : Spec.GCM.gcmAD (Spec.AES.cipher Nr w) IV C A Tg (8 * ts) = none) :
    ∃ hp', Grows st.heap hp' ∧ GcmOK hp' st.globals ∧
      invoke gcmProg (callWith gcmProg (n + 6)) "gcmOpen"
          [out, .hptr gc gp, .hslice cn qn on ln capn, .hslice cct qct oct lct capct,
           .hslice ca qa oa la capa] st
        = .ok (some (.err (some "cipher: message authentication failed")), { st with heap := hp' }) := by
  let S := mkSt [("out", out), ("g", .hptr gc gp), ("nonce", .hslice cn qn on ln capn),
    ("ciphertext", .hslice cct qct oct lct capct), ("data", .hslice ca qa oa la capa)] st.store
    (st.frames ++ [st.env]) st.heap st.globals
  obtain ⟨hp', hgr, hG', hinv⟩ := openGeneric_fail hX n S hG gc gp Nr w pad dec ns ts hg hNr hw hks out
    cct qct oct lct capct C Tg cn qn on ln capn IV ca qa oa la capa A hct hcct hiv hcn haad hca hsup
    hTg hF
  exact ⟨hp', hgr, hG', gcmOpen_of n st _ _ _ _ _ _ hp' hinv⟩

/-! ## Checks -/

open Go.Phase2.AES (byteCell unhex)

/-- A test case of the GCM specification by its number. -/
def sc (i : Nat) : Spec.GCM.SpecCase :=
  match Spec.GCM.specCases.find? (·.id == i) with
  | some c => c
  | none => ⟨0, "", "", "", "", "", "", "", "", ""⟩

/-- The claim of the seal theorem on a concrete call: the `GCM` of `key`
    with tag size `ts` from `gcmNew`; `out` in a fresh cell of `pre` bytes
    0x5a, the window, and three bytes 0xa5 (`lay` 0), or in place over the
    plaintext at offset `pre` (`lay` 1). After `gcmSeal` the heap below the
    caller's length is the caller's with `out`'s cell holding `C ‖ T`. -/
def sealClaim (f : String) (key iv pt aad : List UInt8) (ts pre lay : Nat) : Bool :=
  match Go.Phase2.GCM.gcmNew key (Int64.ofNat iv.length) (Int64.ofNat ts) with
  | some (.gcm g, st0) =>
      let c := st0.heap.length
      let n := pt.length
      let (C, T) := Spec.GCM.gcmAE (Spec.GCM.ciphOf key) iv pt aad (8 * ts)
      let lead := List.replicate pre (0x5a : UInt8)
      let tail : List UInt8 := [0xa5, 0xa5, 0xa5]
      let (cells, os, outS, ptS, nS, aS) :
          List GoValue × List UInt8 × GoValue × GoValue × GoValue × GoValue :=
        if lay == 0 then
          let os := lead ++ List.replicate (n + ts) 0xa5 ++ tail
          ([byteCell os, byteCell iv, byteCell pt, byteCell aad], os,
            .hslice c [] pre (n + ts) (n + ts + 3), .hslice (c + 2) [] 0 n n,
            .hslice (c + 1) [] 0 iv.length iv.length, .hslice (c + 3) [] 0 aad.length aad.length)
        else
          let os := lead ++ pt ++ List.replicate ts 0 ++ tail
          ([byteCell os, byteCell iv, byteCell aad], os,
            .hslice c [] pre (n + ts) (n + ts + 3), .hslice c [] pre n (n + ts + 3),
            .hslice (c + 1) [] 0 iv.length iv.length, .hslice (c + 2) [] 0 aad.length aad.length)
      let st := { st0 with heap := st0.heap ++ cells }
      let outB := os.take pre ++ C ++ T ++ os.drop (pre + n + ts)
      let fuel := if f == "gcmSeal" then 6 else 5
      match invoke gcmProg (callWith gcmProg fuel) f [outS, g, nS, ptS, aS] st with
      | .ok (none, st') =>
          st'.heap.take st.heap.length == st.heap.set c (byteCell outB) &&
            st'.env == st.env && st'.frames == st.frames && st'.globals == st.globals
      | _ => false
  | _ => false

/-- The claim of the open theorems on a concrete call: `ct ‖ tg` in a fresh
    cell (`lay` 0, `out` a fresh cell of 0xa5 bytes with `pre` bytes before
    the window) or in place (`lay` 1, `out` the head of the cell holding
    `ct ‖ tg`, from `pre`). When `gcmAD` gives `P`: `nil` returned and
    `out` holds `P`; when it fails: `errOpen`'s value returned and every
    cell below the caller's length as before. -/
def openClaim (f : String) (key iv ct tg aad : List UInt8) (ts pre lay : Nat) : Bool :=
  match Go.Phase2.GCM.gcmNew key (Int64.ofNat iv.length) (Int64.ofNat ts) with
  | some (.gcm g, st0) =>
      let c := st0.heap.length
      let n := ct.length
      let lead := List.replicate pre (0x5a : UInt8)
      let tail : List UInt8 := [0xa5, 0xa5, 0xa5]
      let (cells, os, outS, ctS, nS, aS) :
          List GoValue × List UInt8 × GoValue × GoValue × GoValue × GoValue :=
        if lay == 0 then
          let os := lead ++ List.replicate n 0xa5 ++ tail
          ([byteCell os, byteCell iv, byteCell (ct ++ tg), byteCell aad], os,
            .hslice c [] pre n (n + 3), .hslice (c + 2) [] 0 (n + ts) (n + ts),
            .hslice (c + 1) [] 0 iv.length iv.length, .hslice (c + 3) [] 0 aad.length aad.length)
        else
          let os := lead ++ ct ++ tg ++ tail
          ([byteCell os, byteCell iv, byteCell aad], os,
            .hslice c [] pre n (n + ts + 3), .hslice c [] pre (n + ts) (n + ts + 3),
            .hslice (c + 1) [] 0 iv.length iv.length, .hslice (c + 2) [] 0 aad.length aad.length)
      let st := { st0 with heap := st0.heap ++ cells }
      let fuel := if f == "gcmOpen" then 6 else 5
      match Spec.GCM.gcmAD (Spec.GCM.ciphOf key) iv ct aad tg (8 * ts),
          invoke gcmProg (callWith gcmProg fuel) f [outS, g, nS, ctS, aS] st with
      | some P, .ok (some (.err none), st') =>
          st'.heap.take st.heap.length == st.heap.set c (byteCell (os.take pre ++ P ++ os.drop (pre + n))) &&
            st'.env == st.env && st'.frames == st.frames && st'.globals == st.globals
      | none, .ok (some v, st') =>
          v == errCell && st'.heap.take st.heap.length == st.heap &&
            st'.env == st.env && st'.frames == st.frames && st'.globals == st.globals
      | _, _ => false
  | _ => false

def hx := Spec.GCM.hexBytes

/-- Seal of a test case, both layouts, at offsets 0 and 5, through `gcmSeal`
    and `sealGeneric`. -/
def sealCase (i ts : Nat) : Bool :=
  let c := sc i
  ([0, 1].all fun lay => [0, 5].all fun pre =>
    sealClaim "gcmSeal" (hx c.key) (hx c.iv) (hx c.pt) (hx c.aad) ts pre lay) &&
    sealClaim "sealGeneric" (hx c.key) (hx c.iv) (hx c.pt) (hx c.aad) ts 5 1

/-- Open of a test case: the right tag (full or its first `ts` bytes), and
    the tag with its last byte flipped. -/
def openCase (i ts : Nat) : Bool :=
  let c := sc i
  let tg := (hx c.tag).take ts
  let bad := tg.set (ts - 1) (tg.getD (ts - 1) 0 ^^^ 1)
  ([0, 1].all fun lay => [0, 5].all fun pre =>
    openClaim "gcmOpen" (hx c.key) (hx c.iv) (hx c.ct) tg (hx c.aad) ts pre lay &&
      openClaim "gcmOpen" (hx c.key) (hx c.iv) (hx c.ct) bad (hx c.aad) ts pre lay) &&
    openClaim "openGeneric" (hx c.key) (hx c.iv) (hx c.ct) tg (hx c.aad) ts 5 1 &&
    openClaim "openGeneric" (hx c.key) (hx c.iv) (hx c.ct) bad (hx c.aad) ts 5 1

#guard [1, 2, 4, 6, 10, 12, 13, 14, 16, 18].all fun i => (sc i).id == i
#guard [1, 2, 4, 6, 16].all fun i => sealCase i 16
#guard [1, 2, 4, 6, 16].all fun i => openCase i 16
#guard [4, 16].all fun i => sealCase i 12 && openCase i 12
-- 192- and 256-bit keys: test cases 10, 12, 13, 14, 18
#guard [10, 12, 13, 14, 18].all fun i => sealCase i 16 && openCase i 16
-- the GCM specification's values, through the harness's shape
#guard [1, 2, 4, 6, 10, 12, 13, 14, 16, 18].all fun i =>
  let c := sc i
  Spec.GCM.gcmAE (Spec.GCM.ciphOf (hx c.key)) (hx c.iv) (hx c.pt) (hx c.aad) 128 == (hx c.ct, hx c.tag)

-- test case 4 with a flipped ciphertext byte fails too, and leaves every
-- cell as it was
#guard
  let c := sc 4
  let ct := hx c.ct
  [0, 1].all fun lay =>
    openClaim "gcmOpen" (hx c.key) (hx c.iv) (ct.set 7 (ct.getD 7 0 ^^^ 0x80)) (hx c.tag) (hx c.aad)
      16 0 lay

-- Test case 4 opened in place with the last tag byte flipped returns the authentication error and leaves its cell holding the
-- ciphertext and the tag it was given; the harness's `Open` reports the
-- ciphertext in `out`.
#guard
  let c := sc 4
  let ct := hx c.ct
  let tg := hx c.tag
  let bad := tg.set 15 (tg.getD 15 0 ^^^ 1)
  match Go.Phase2.GCM.gcmNew (hx c.key) 12 16 with
  | some (.gcm g, st0) =>
      let k := st0.heap.length
      let n := ct.length
      let cell := byteCell (ct ++ bad)
      let st := { st0 with heap := st0.heap ++ [cell, byteCell (hx c.iv), byteCell (hx c.aad)] }
      (match invoke gcmProg (callWith gcmProg 6) "gcmOpen"
          [.hslice k [] 0 n (n + 16), g, .hslice (k + 1) [] 0 12 12, .hslice k [] 0 (n + 16) (n + 16),
           .hslice (k + 2) [] 0 20 20] st with
        | .ok (some v, st') => v == errCell && nth? st'.heap k == some cell
        | _ => false) &&
      Go.Phase2.GCM.gcmOpen g (hx c.iv) (ct ++ bad) (hx c.aad) .inPlace st0 ==
        some (.failed "cipher: message authentication failed" ct)
  | _ => false

end Go.Gate.GcmSeal
