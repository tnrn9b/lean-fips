import GoFips140Lean.Go.KernelRfl
import GoFips140Lean.Compose.Calls
import GoFips140Lean.Compose.Reloc
import GoFips140Lean.Gate.P256
import GoFips140Lean.Phase1.NistecProg

/-! # The P-256 Element methods from any state

The P-256 gate (GoFips140Lean/Gate/P256.lean) runs each Element method from
the state its harness builds. Here each method is run from ANY state, with
its receiver and operands anywhere in the heap, and is shown to compute the
generic arithmetic there. That is what lets a point function's calls to the
field be answered by Lean functions (`p256ElemStubs`, sound by
`p256ElemStubs_sound`), so that a run of the point function can be checked
with each field operation as one step (Compose/Calls.lean, `stubbed_eq`).

## The stub

`elemStub p m' op` answers a call of the Element method `op` whose pointer
arguments are heap pointers `hptr c q` to Elements (an `.i64` condition
follows them for `Select`), when there is fuel for the real call (the
method, the fiat function, and `CmovznzU64`: two levels below the call) and
when any two of the pointers name either the same location or disjoint ones.
It reads the operands, computes `montMul`, `montSquare`, `modAdd`, `modSub` or
`modSelect`, writes the receiver, and returns the receiver pointer. It
declines everything else, a frame pointer among the arguments included, and
`Select` with a condition other than 0 or 1; a declined call runs the body.

## Why it is sound

Compose/Reloc.lean proves that a run of fiat code from any state is the run
from a small canonical state holding just the operands, moved into place
(`invoke_top`). The canonical run is checked by `kernel_rfl` over limb
literals, once for each way the pointers can coincide: all distinct, the
receiver equal to one operand, the two operands equal, or all three equal.
The check that `p256LinkProg`'s Element methods and the fiat functions they
reach are made only of the statements and expressions Compose/Reloc.lean
covers is `p256_fragProg`, by `kernel_rfl` as well. -/

namespace Go.Gate.P256Any

open Go Go.Compose Go.Arith Go.Phase1.NistecFiat Go.Phase1.P256Ref Go.Gate.P256Rows

/-! ## The stub -/

/-- The five Element methods. -/
inductive ElemOp
  | mul | square | add | sub | select

/-- The limbs of the Element at heap location `(c, q)`, if one is there. -/
def readElem (n : Nat) (st : State) (c : Nat) (q : List Step) : Option (Vector UInt64 n) :=
  (readPath (.arr st.heap) (.idx c :: q)).bind (limbsOf? n)

/-- `st` with the Element at heap location `(c, q)` replaced by `v`.

    It writes with `modP … (fun _ => some …)`, a put with no same-kind check,
    not with `writePath`. The two agree here: every stub reads the receiver as
    an Element (`readElem`) before it writes, so the old value has the new
    one's kind, and `writePath` is `modP` with that check
    (`writePath_eq_modP`). The soundness proof does not rely on this
    informally: `sound_of_canon` shows that the heap `writeElem` gives is
    the one the body's limb-by-limb `writePath` writes leave. -/
def writeElem {n : Nat} (st : State) (c : Nat) (q : List Step) (v : Vector UInt64 n) : Option State :=
  match modP (.arr st.heap) (.idx c :: q) (fun _ => some (elementValue v)) with
  | some (.arr h) => some { st with heap := h }
  | _ => none

/-- Any two heap locations of the list are the same or disjoint. -/
def rootsOk : List (Nat × List Step) → Bool
  | [] => true
  | (c, q) :: rs =>
      rs.all (fun (c', q') => ((c, q) == (c', q')) || disj (.idx c :: q) (.idx c' :: q')) &&
        rootsOk rs

/-- The stub for a method of two Element operands that writes `F a b` into
    its receiver (`Mul`, `Add`, `Sub`). -/
def stub3 (n : Nat) (F : Vector UInt64 n → Vector UInt64 n → Vector UInt64 n) : Stub :=
  fun fuel args st =>
    if fuel < 2 then none
    else
      match args with
      | [.hptr ce qe, .hptr ca qa, .hptr cb qb] =>
        if rootsOk [(ce, qe), (ca, qa), (cb, qb)] then do
          let _ ← readElem n st ce qe
          let a ← readElem n st ca qa
          let b ← readElem n st cb qb
          let st' ← writeElem st ce qe (F a b)
          some (.ok (some (.hptr ce qe), st'))
        else none
      | _ => none

/-- The stub for a method of one Element operand that writes `F a` into its
    receiver (`Square`). -/
def stub2 (n : Nat) (F : Vector UInt64 n → Vector UInt64 n) : Stub :=
  fun fuel args st =>
    if fuel < 2 then none
    else
      match args with
      | [.hptr ce qe, .hptr ca qa] =>
        if rootsOk [(ce, qe), (ca, qa)] then do
          let _ ← readElem n st ce qe
          let a ← readElem n st ca qa
          let st' ← writeElem st ce qe (F a)
          some (.ok (some (.hptr ce qe), st'))
        else none
      | _ => none

/-- The stub for `v.Select(a, b, cond)`, for `cond` 0 or 1: the receiver
    becomes `modSelect cond b a`, so `a` when `cond = 1` and `b` when
    `cond = 0`. -/
def stubSelect (n : Nat) : Stub :=
  fun fuel args st =>
    if fuel < 2 then none
    else
      match args with
      | [.hptr cv qv, .hptr ca qa, .hptr cb qb, .i64 c] =>
        if rootsOk [(cv, qv), (ca, qa), (cb, qb)] && c.toUInt64.toNat ≤ 1 then do
          let _ ← readElem n st cv qv
          let a ← readElem n st ca qa
          let b ← readElem n st cb qb
          let st' ← writeElem st cv qv (modSelect c.toUInt64 b a)
          some (.ok (some (.hptr cv qv), st'))
        else none
      | _ => none

/-- The stub for the Element method `op` of a curve with modulus `p` and
    Montgomery constant `m'`. See the header. The receiver is written with
    `writeElem`, a `modP` put rather than `writePath`; see `writeElem` for
    why that is the body's write. -/
def elemStub {n : Nat} (p : Vector UInt64 n) (m' : UInt64) : ElemOp → Stub
  | .mul => stub3 n (montMul p m')
  | .square => stub2 n (montSquare p m')
  | .add => stub3 n (modAdd p)
  | .sub => stub3 n (modSub p)
  | .select => stubSelect n

/-- The P-256 stubs: the five Element methods, at `p = Curves.p256.p`, `m' = 1`. -/
def p256ElemStubs : List (String × Stub) :=
  [ ("P256Element.Mul", elemStub Curves.p256.p 1 .mul)
  , ("P256Element.Square", elemStub Curves.p256.p 1 .square)
  , ("P256Element.Add", elemStub Curves.p256.p 1 .add)
  , ("P256Element.Sub", elemStub Curves.p256.p 1 .sub)
  , ("P256Element.Select", elemStub Curves.p256.p 1 .select) ]

/-! ## The fiat code is in the covered fragment -/

/-- The functions an Element method reaches. -/
def p256FragNames : List String :=
  [ "P256Element.Mul", "P256Element.Square", "P256Element.Add", "P256Element.Sub",
    "P256Element.Select", "p256Mul", "p256Square", "p256Add", "p256Sub", "p256Selectznz",
    "p256CmovznzU64" ]

#guard fragProg p256LinkProg p256FragNames

set_option maxRecDepth 100000 in
kernel_rfl p256_fragProg_eq : fragProg p256LinkProg p256FragNames = true

theorem p256_fragProg : FragProg p256LinkProg p256FragNames := FragProg.of_check p256_fragProg_eq

/-! ## The canonical state -/

/-- The canonical state: no frames, an empty environment, the operands in
    heap cells 0, 1, …, and the real state's store and package variables. -/
def canon (s : Store) (g : List (String × Nat)) (cells : List GoValue) : State :=
  { env := [], store := s, frames := [], heap := cells, globals := g }

/-- Whether a run returned `ret` and left exactly the heap `cells`, an empty
    environment and no frames: the shape every canonical run below has. -/
def canonIs (r : Except GoPanic (Option GoValue × State)) (ret : GoValue) (cells : List GoValue) : Bool :=
  match r with
  | .ok (some v, st) => v == ret && st.heap == cells && st.env == [] && st.frames == []
  | _ => false

/-! ## Elements are left alone by relocation -/

theorem mapVs_u64 (ρ : Reloc) : ∀ (l : List UInt64), mapVs ρ (l.map .u64) = l.map .u64
  | [] => rfl
  | _ :: l => by simp [mapVs, mapV, mapVs_u64 ρ l]

theorem mapV_elementValue (ρ : Reloc) {n : Nat} (v : Vector UInt64 n) :
    mapV ρ (elementValue v) = elementValue v := by
  simp [elementValue, mapV, mapFs, mapVs_u64]

theorem mapVs_elementValues (ρ : Reloc) {n : Nat} : ∀ (vs : List (Vector UInt64 n)),
    mapVs ρ (vs.map elementValue) = vs.map elementValue
  | [] => rfl
  | v :: vs => by simp [mapVs, mapV_elementValue, mapVs_elementValues ρ vs]

theorem mapM_u64 : ∀ (es : List GoValue) (ws : List UInt64),
    es.mapM (fun | .u64 w => some w | _ => none) = some ws → es = ws.map .u64
  | [], ws, h => by simp at h; subst h; rfl
  | e :: es, ws, h => by
      rw [List.mapM_cons] at h
      cases e with
      | u64 w =>
        cases hm : es.mapM (fun | .u64 w => some w | _ => none) with
        | none => simp [hm] at h
        | some ws' => simp [hm] at h; subst h; simp [mapM_u64 es ws' hm]
      | _ => simp at h

theorem bind_some_inv {α β : Type} {o : Option α} {F : α → Option β} {v : β}
    (h : o.bind F = some v) : ∃ a, o = some a ∧ F a = some v := by
  cases o <;> simp_all

theorem limbsOf?_eq {n : Nat} {w : GoValue} {v : Vector UInt64 n} (h : limbsOf? n w = some v) :
    w = elementValue v := by
  unfold limbsOf? at h
  split at h
  · rename_i es
    simp only [Option.bind_eq_bind] at h
    obtain ⟨ws, hws, h2⟩ := bind_some_inv h
    have hes : es = ws.map .u64 := mapM_u64 es ws hws
    split at h2
    · simp only [Option.some.injEq] at h2; subst h2; subst hes
      simp [elementValue]
    · simp at h2
  · simp at h

theorem readElem_eq {n : Nat} {st : State} {c : Nat} {q : List Step} {v : Vector UInt64 n}
    (h : readElem n st c q = some v) :
    readPath (.arr st.heap) (.idx c :: q) = some (elementValue v) := by
  unfold readElem at h
  cases hr : readPath (.arr st.heap) (.idx c :: q) with
  | none => simp [hr] at h
  | some w => simp only [hr, Option.bind_some] at h; rw [limbsOf?_eq h]

/-! ## From a canonical run to the real one -/

/-- A canonical run of `f` that writes `newv` into cell 0 and returns
    `hptr 0 []` gives the real run from `st`, with the canonical cells at the
    roots `R`: it writes `newv` at `R[0]` (as `writeElem` does) and returns
    the pointer there. -/
theorem sound_of_canon (n : Nat) (st : State) (f : String) (hf : p256FragNames.contains f = true)
    (R : List (Nat × List Step)) (vs : List (Vector UInt64 4)) (cargs : List GoValue)
    (newv : Vector UInt64 4) (c0 : Nat) (q0 : List Step) (hR0 : nth? R 0 = some (c0, q0))
    (hd : pwDisj (R.map fun r => .idx r.1 :: r.2) = true) (hlen : vs.length = R.length)
    (hread : ∀ i rc v, nth? R i = some rc → nth? vs i = some v →
      readPath (.arr st.heap) (.idx rc.1 :: rc.2) = some (elementValue v))
    (cells' : List GoValue) (hset : setNth? (vs.map elementValue) 0 (elementValue newv) = some cells')
    (hk : invoke p256LinkProg (callWith p256LinkProg n) f cargs
      (canon st.store st.globals (vs.map elementValue)) =
        .ok (some (.hptr 0 []), canon st.store st.globals cells')) :
    ∃ h, writeElem st c0 q0 newv = some { st with heap := h } ∧
      invoke p256LinkProg (callWith p256LinkProg n) f (cargs.map (mapV ⟨st.frames.length, R⟩)) st =
        .ok (some (.hptr c0 q0), { st with heap := h }) := by
  let ρ : Reloc := ⟨st.frames.length, R⟩
  obtain ⟨fn, hfn, hb⟩ := p256_fragProg f hf
  have hpaths : ρ.paths = R.map fun r => .idx r.1 :: r.2 := rfl
  have hlen' : (vs.map elementValue).length = R.length := by simp [hlen]
  have hput : putAll (.arr st.heap) ρ.paths (vs.map elementValue) = some (.arr st.heap) := by
    refine putAll_self _ _ _ (by simp [hpaths, hlen]) ?_
    intro i Q c hQ hc
    rw [hpaths, nth?_map] at hQ
    rw [nth?_map] at hc
    cases hri : nth? R i with
    | none => simp [hri] at hQ
    | some rc =>
      cases hvi : nth? vs i with
      | none => simp [hvi] at hc
      | some v =>
        simp only [hri, hvi, Option.map_some, Option.some.injEq] at hQ hc
        subst hQ; subst hc
        exact hread i rc v hri hvi
  obtain ⟨H', hinv, hput'⟩ := invoke_top p256_fragProg n f fn hfn hb st R (vs.map elementValue) cargs
    (by rw [← hpaths] at hd; exact hd) hlen' (by rw [mapVs_elementValues]; exact hput) hk
  have hcells' : mapVs ρ cells' = cells' := by
    have h1 := setNth?_mapVs ρ (vs.map elementValue) 0 (elementValue newv)
    rw [mapVs_elementValues, mapV_elementValue, hset] at h1
    simp only [Option.map_some, Option.some.injEq] at h1
    exact h1.symm
  have hput'' : putAll (.arr st.heap) ρ.paths cells' = some (.arr H') := by
    have := hput'; simp only [canon] at this; rwa [hcells'] at this
  obtain ⟨c, hc0⟩ : ∃ c, nth? (vs.map elementValue) 0 = some c := by
    cases vs with
    | nil => simp [setNth?] at hset
    | cons v _ => exact ⟨_, rfl⟩
  obtain ⟨v'', cs', hm, hcs, hpa⟩ :=
    putAll_mod ρ.paths (vs.map elementValue) (.arr st.heap) (.arr st.heap) 0 (.idx c0 :: q0) c
      (elementValue newv) (fun _ => some (elementValue newv)) (by rw [hpaths]; exact hd) hput
      (by rw [hpaths, nth?_map, hR0]; rfl) hc0 rfl
  rw [hset] at hcs; cases hcs
  rw [hput''] at hpa; cases hpa
  refine ⟨H', by simp [writeElem, hm], ?_⟩
  rw [hinv]
  simp only [canon, Option.map_some]
  have : mapV ρ (.hptr 0 []) = .hptr c0 q0 := by
    simp only [mapV, Reloc.cell]; rw [show ρ.roots = R from rfl, hR0]; simp
  rw [this]

private def tv (k : UInt64) : Vector UInt64 4 := #v[k, k + 1, k + 2, k + 3]

-- With too little fuel the canonical run does not return.
#guard !canonIs (invoke p256LinkProg (callWith p256LinkProg 1) "P256Element.Mul"
    [.hptr 0 [], .hptr 1 [], .hptr 2 []]
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 1), elementValue (tv 5), elementValue (tv 9)]))
  (.hptr 0 []) [elementValue (montMul Curves.p256.p 1 (tv 5) (tv 9)), elementValue (tv 5),
    elementValue (tv 9)]

/-! ## The canonical runs

  Each is first run on concrete limbs (`#guard`), then checked by the
  kernel over limb literals. -/

/-! ### `P256Element.Mul` -/
#guard canonIs (invoke p256LinkProg (callWith p256LinkProg 2) "P256Element.Mul"
    ([GoValue.hptr 0 [], .hptr 1 [], .hptr 2 []] ++ [])
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 1), elementValue (tv 5), elementValue (tv 9)]))
  (.hptr 0 []) [elementValue (montMul Curves.p256.p 1 (tv 5) (tv 9)), elementValue (tv 5), elementValue (tv 9)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl canon_mul_distinct_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (e0 e1 e2 e3 a0 a1 a2 a3 b0 b1 b2 b3 : UInt64),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Mul"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 2 []] ++ [])
      (canon s g [elementValue #v[e0, e1, e2, e3], elementValue #v[a0, a1, a2, a3], elementValue #v[b0, b1, b2, b3]])
    = .ok (some (.hptr 0 []), canon s g [elementValue (p256MulRefWith p256CmovznzU64Ref #v[a0, a1, a2, a3] #v[b0, b1, b2, b3]), elementValue #v[a0, a1, a2, a3], elementValue #v[b0, b1, b2, b3]])

theorem canon_mul_distinct (m : Nat) (s : Store) (g : List (String × Nat)) (e a b : Vector UInt64 4) :
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Mul"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 2 []] ++ [])
      (canon s g [elementValue e, elementValue a, elementValue b])
    = .ok (some (.hptr 0 []), canon s g [elementValue (montMul Curves.p256.p 1 a b), elementValue a, elementValue b]) := by
  have h := canon_mul_distinct_lit m s g e[0] e[1] e[2] e[3] a[0] a[1] a[2] a[3] b[0] b[1] b[2] b[3]
  rwa [← vec4_eta e, ← vec4_eta a, ← vec4_eta b, p256MulRefWith_cmov, mul_eq] at h

#guard canonIs (invoke p256LinkProg (callWith p256LinkProg 2) "P256Element.Mul"
    ([GoValue.hptr 0 [], .hptr 0 [], .hptr 1 []] ++ [])
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 5), elementValue (tv 9)]))
  (.hptr 0 []) [elementValue (montMul Curves.p256.p 1 (tv 5) (tv 9)), elementValue (tv 9)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl canon_mul_ea_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (a0 a1 a2 a3 b0 b1 b2 b3 : UInt64),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Mul"
      ([GoValue.hptr 0 [], .hptr 0 [], .hptr 1 []] ++ [])
      (canon s g [elementValue #v[a0, a1, a2, a3], elementValue #v[b0, b1, b2, b3]])
    = .ok (some (.hptr 0 []), canon s g [elementValue (p256MulRefWith p256CmovznzU64Ref #v[a0, a1, a2, a3] #v[b0, b1, b2, b3]), elementValue #v[b0, b1, b2, b3]])

theorem canon_mul_ea (m : Nat) (s : Store) (g : List (String × Nat)) (a b : Vector UInt64 4) :
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Mul"
      ([GoValue.hptr 0 [], .hptr 0 [], .hptr 1 []] ++ [])
      (canon s g [elementValue a, elementValue b])
    = .ok (some (.hptr 0 []), canon s g [elementValue (montMul Curves.p256.p 1 a b), elementValue b]) := by
  have h := canon_mul_ea_lit m s g a[0] a[1] a[2] a[3] b[0] b[1] b[2] b[3]
  rwa [← vec4_eta a, ← vec4_eta b, p256MulRefWith_cmov, mul_eq] at h

#guard canonIs (invoke p256LinkProg (callWith p256LinkProg 2) "P256Element.Mul"
    ([GoValue.hptr 0 [], .hptr 1 [], .hptr 0 []] ++ [])
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 9), elementValue (tv 5)]))
  (.hptr 0 []) [elementValue (montMul Curves.p256.p 1 (tv 5) (tv 9)), elementValue (tv 5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl canon_mul_eb_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (b0 b1 b2 b3 a0 a1 a2 a3 : UInt64),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Mul"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 0 []] ++ [])
      (canon s g [elementValue #v[b0, b1, b2, b3], elementValue #v[a0, a1, a2, a3]])
    = .ok (some (.hptr 0 []), canon s g [elementValue (p256MulRefWith p256CmovznzU64Ref #v[a0, a1, a2, a3] #v[b0, b1, b2, b3]), elementValue #v[a0, a1, a2, a3]])

theorem canon_mul_eb (m : Nat) (s : Store) (g : List (String × Nat)) (b a : Vector UInt64 4) :
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Mul"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 0 []] ++ [])
      (canon s g [elementValue b, elementValue a])
    = .ok (some (.hptr 0 []), canon s g [elementValue (montMul Curves.p256.p 1 a b), elementValue a]) := by
  have h := canon_mul_eb_lit m s g b[0] b[1] b[2] b[3] a[0] a[1] a[2] a[3]
  rwa [← vec4_eta b, ← vec4_eta a, p256MulRefWith_cmov, mul_eq] at h

#guard canonIs (invoke p256LinkProg (callWith p256LinkProg 2) "P256Element.Mul"
    ([GoValue.hptr 0 [], .hptr 1 [], .hptr 1 []] ++ [])
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 1), elementValue (tv 5)]))
  (.hptr 0 []) [elementValue (montMul Curves.p256.p 1 (tv 5) (tv 5)), elementValue (tv 5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl canon_mul_ab_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (e0 e1 e2 e3 a0 a1 a2 a3 : UInt64),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Mul"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 1 []] ++ [])
      (canon s g [elementValue #v[e0, e1, e2, e3], elementValue #v[a0, a1, a2, a3]])
    = .ok (some (.hptr 0 []), canon s g [elementValue (p256MulRefWith p256CmovznzU64Ref #v[a0, a1, a2, a3] #v[a0, a1, a2, a3]), elementValue #v[a0, a1, a2, a3]])

theorem canon_mul_ab (m : Nat) (s : Store) (g : List (String × Nat)) (e a : Vector UInt64 4) :
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Mul"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 1 []] ++ [])
      (canon s g [elementValue e, elementValue a])
    = .ok (some (.hptr 0 []), canon s g [elementValue (montMul Curves.p256.p 1 a a), elementValue a]) := by
  have h := canon_mul_ab_lit m s g e[0] e[1] e[2] e[3] a[0] a[1] a[2] a[3]
  rwa [← vec4_eta e, ← vec4_eta a, p256MulRefWith_cmov, mul_eq] at h

#guard canonIs (invoke p256LinkProg (callWith p256LinkProg 2) "P256Element.Mul"
    ([GoValue.hptr 0 [], .hptr 0 [], .hptr 0 []] ++ [])
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 5)]))
  (.hptr 0 []) [elementValue (montMul Curves.p256.p 1 (tv 5) (tv 5))]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl canon_mul_all_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (a0 a1 a2 a3 : UInt64),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Mul"
      ([GoValue.hptr 0 [], .hptr 0 [], .hptr 0 []] ++ [])
      (canon s g [elementValue #v[a0, a1, a2, a3]])
    = .ok (some (.hptr 0 []), canon s g [elementValue (p256MulRefWith p256CmovznzU64Ref #v[a0, a1, a2, a3] #v[a0, a1, a2, a3])])

theorem canon_mul_all (m : Nat) (s : Store) (g : List (String × Nat)) (a : Vector UInt64 4) :
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Mul"
      ([GoValue.hptr 0 [], .hptr 0 [], .hptr 0 []] ++ [])
      (canon s g [elementValue a])
    = .ok (some (.hptr 0 []), canon s g [elementValue (montMul Curves.p256.p 1 a a)]) := by
  have h := canon_mul_all_lit m s g a[0] a[1] a[2] a[3]
  rwa [← vec4_eta a, p256MulRefWith_cmov, mul_eq] at h

/-! ### `P256Element.Add` -/
#guard canonIs (invoke p256LinkProg (callWith p256LinkProg 2) "P256Element.Add"
    ([GoValue.hptr 0 [], .hptr 1 [], .hptr 2 []] ++ [])
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 1), elementValue (tv 5), elementValue (tv 9)]))
  (.hptr 0 []) [elementValue (modAdd Curves.p256.p (tv 5) (tv 9)), elementValue (tv 5), elementValue (tv 9)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl canon_add_distinct_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (e0 e1 e2 e3 a0 a1 a2 a3 b0 b1 b2 b3 : UInt64),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Add"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 2 []] ++ [])
      (canon s g [elementValue #v[e0, e1, e2, e3], elementValue #v[a0, a1, a2, a3], elementValue #v[b0, b1, b2, b3]])
    = .ok (some (.hptr 0 []), canon s g [elementValue (p256AddRefWith p256CmovznzU64Ref #v[a0, a1, a2, a3] #v[b0, b1, b2, b3]), elementValue #v[a0, a1, a2, a3], elementValue #v[b0, b1, b2, b3]])

theorem canon_add_distinct (m : Nat) (s : Store) (g : List (String × Nat)) (e a b : Vector UInt64 4) :
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Add"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 2 []] ++ [])
      (canon s g [elementValue e, elementValue a, elementValue b])
    = .ok (some (.hptr 0 []), canon s g [elementValue (modAdd Curves.p256.p a b), elementValue a, elementValue b]) := by
  have h := canon_add_distinct_lit m s g e[0] e[1] e[2] e[3] a[0] a[1] a[2] a[3] b[0] b[1] b[2] b[3]
  rwa [← vec4_eta e, ← vec4_eta a, ← vec4_eta b, add_refWith_cmov, add_eq] at h

#guard canonIs (invoke p256LinkProg (callWith p256LinkProg 2) "P256Element.Add"
    ([GoValue.hptr 0 [], .hptr 0 [], .hptr 1 []] ++ [])
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 5), elementValue (tv 9)]))
  (.hptr 0 []) [elementValue (modAdd Curves.p256.p (tv 5) (tv 9)), elementValue (tv 9)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl canon_add_ea_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (a0 a1 a2 a3 b0 b1 b2 b3 : UInt64),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Add"
      ([GoValue.hptr 0 [], .hptr 0 [], .hptr 1 []] ++ [])
      (canon s g [elementValue #v[a0, a1, a2, a3], elementValue #v[b0, b1, b2, b3]])
    = .ok (some (.hptr 0 []), canon s g [elementValue (p256AddRefWith p256CmovznzU64Ref #v[a0, a1, a2, a3] #v[b0, b1, b2, b3]), elementValue #v[b0, b1, b2, b3]])

theorem canon_add_ea (m : Nat) (s : Store) (g : List (String × Nat)) (a b : Vector UInt64 4) :
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Add"
      ([GoValue.hptr 0 [], .hptr 0 [], .hptr 1 []] ++ [])
      (canon s g [elementValue a, elementValue b])
    = .ok (some (.hptr 0 []), canon s g [elementValue (modAdd Curves.p256.p a b), elementValue b]) := by
  have h := canon_add_ea_lit m s g a[0] a[1] a[2] a[3] b[0] b[1] b[2] b[3]
  rwa [← vec4_eta a, ← vec4_eta b, add_refWith_cmov, add_eq] at h

#guard canonIs (invoke p256LinkProg (callWith p256LinkProg 2) "P256Element.Add"
    ([GoValue.hptr 0 [], .hptr 1 [], .hptr 0 []] ++ [])
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 9), elementValue (tv 5)]))
  (.hptr 0 []) [elementValue (modAdd Curves.p256.p (tv 5) (tv 9)), elementValue (tv 5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl canon_add_eb_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (b0 b1 b2 b3 a0 a1 a2 a3 : UInt64),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Add"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 0 []] ++ [])
      (canon s g [elementValue #v[b0, b1, b2, b3], elementValue #v[a0, a1, a2, a3]])
    = .ok (some (.hptr 0 []), canon s g [elementValue (p256AddRefWith p256CmovznzU64Ref #v[a0, a1, a2, a3] #v[b0, b1, b2, b3]), elementValue #v[a0, a1, a2, a3]])

theorem canon_add_eb (m : Nat) (s : Store) (g : List (String × Nat)) (b a : Vector UInt64 4) :
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Add"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 0 []] ++ [])
      (canon s g [elementValue b, elementValue a])
    = .ok (some (.hptr 0 []), canon s g [elementValue (modAdd Curves.p256.p a b), elementValue a]) := by
  have h := canon_add_eb_lit m s g b[0] b[1] b[2] b[3] a[0] a[1] a[2] a[3]
  rwa [← vec4_eta b, ← vec4_eta a, add_refWith_cmov, add_eq] at h

#guard canonIs (invoke p256LinkProg (callWith p256LinkProg 2) "P256Element.Add"
    ([GoValue.hptr 0 [], .hptr 1 [], .hptr 1 []] ++ [])
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 1), elementValue (tv 5)]))
  (.hptr 0 []) [elementValue (modAdd Curves.p256.p (tv 5) (tv 5)), elementValue (tv 5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl canon_add_ab_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (e0 e1 e2 e3 a0 a1 a2 a3 : UInt64),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Add"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 1 []] ++ [])
      (canon s g [elementValue #v[e0, e1, e2, e3], elementValue #v[a0, a1, a2, a3]])
    = .ok (some (.hptr 0 []), canon s g [elementValue (p256AddRefWith p256CmovznzU64Ref #v[a0, a1, a2, a3] #v[a0, a1, a2, a3]), elementValue #v[a0, a1, a2, a3]])

theorem canon_add_ab (m : Nat) (s : Store) (g : List (String × Nat)) (e a : Vector UInt64 4) :
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Add"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 1 []] ++ [])
      (canon s g [elementValue e, elementValue a])
    = .ok (some (.hptr 0 []), canon s g [elementValue (modAdd Curves.p256.p a a), elementValue a]) := by
  have h := canon_add_ab_lit m s g e[0] e[1] e[2] e[3] a[0] a[1] a[2] a[3]
  rwa [← vec4_eta e, ← vec4_eta a, add_refWith_cmov, add_eq] at h

#guard canonIs (invoke p256LinkProg (callWith p256LinkProg 2) "P256Element.Add"
    ([GoValue.hptr 0 [], .hptr 0 [], .hptr 0 []] ++ [])
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 5)]))
  (.hptr 0 []) [elementValue (modAdd Curves.p256.p (tv 5) (tv 5))]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl canon_add_all_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (a0 a1 a2 a3 : UInt64),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Add"
      ([GoValue.hptr 0 [], .hptr 0 [], .hptr 0 []] ++ [])
      (canon s g [elementValue #v[a0, a1, a2, a3]])
    = .ok (some (.hptr 0 []), canon s g [elementValue (p256AddRefWith p256CmovznzU64Ref #v[a0, a1, a2, a3] #v[a0, a1, a2, a3])])

theorem canon_add_all (m : Nat) (s : Store) (g : List (String × Nat)) (a : Vector UInt64 4) :
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Add"
      ([GoValue.hptr 0 [], .hptr 0 [], .hptr 0 []] ++ [])
      (canon s g [elementValue a])
    = .ok (some (.hptr 0 []), canon s g [elementValue (modAdd Curves.p256.p a a)]) := by
  have h := canon_add_all_lit m s g a[0] a[1] a[2] a[3]
  rwa [← vec4_eta a, add_refWith_cmov, add_eq] at h

/-! ### `P256Element.Sub` -/
#guard canonIs (invoke p256LinkProg (callWith p256LinkProg 2) "P256Element.Sub"
    ([GoValue.hptr 0 [], .hptr 1 [], .hptr 2 []] ++ [])
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 1), elementValue (tv 5), elementValue (tv 9)]))
  (.hptr 0 []) [elementValue (modSub Curves.p256.p (tv 5) (tv 9)), elementValue (tv 5), elementValue (tv 9)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl canon_sub_distinct_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (e0 e1 e2 e3 a0 a1 a2 a3 b0 b1 b2 b3 : UInt64),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Sub"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 2 []] ++ [])
      (canon s g [elementValue #v[e0, e1, e2, e3], elementValue #v[a0, a1, a2, a3], elementValue #v[b0, b1, b2, b3]])
    = .ok (some (.hptr 0 []), canon s g [elementValue (p256SubRefWith p256CmovznzU64Ref #v[a0, a1, a2, a3] #v[b0, b1, b2, b3]), elementValue #v[a0, a1, a2, a3], elementValue #v[b0, b1, b2, b3]])

theorem canon_sub_distinct (m : Nat) (s : Store) (g : List (String × Nat)) (e a b : Vector UInt64 4) :
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Sub"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 2 []] ++ [])
      (canon s g [elementValue e, elementValue a, elementValue b])
    = .ok (some (.hptr 0 []), canon s g [elementValue (modSub Curves.p256.p a b), elementValue a, elementValue b]) := by
  have h := canon_sub_distinct_lit m s g e[0] e[1] e[2] e[3] a[0] a[1] a[2] a[3] b[0] b[1] b[2] b[3]
  rwa [← vec4_eta e, ← vec4_eta a, ← vec4_eta b, sub_refWith_cmov, sub_eq] at h

#guard canonIs (invoke p256LinkProg (callWith p256LinkProg 2) "P256Element.Sub"
    ([GoValue.hptr 0 [], .hptr 0 [], .hptr 1 []] ++ [])
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 5), elementValue (tv 9)]))
  (.hptr 0 []) [elementValue (modSub Curves.p256.p (tv 5) (tv 9)), elementValue (tv 9)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl canon_sub_ea_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (a0 a1 a2 a3 b0 b1 b2 b3 : UInt64),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Sub"
      ([GoValue.hptr 0 [], .hptr 0 [], .hptr 1 []] ++ [])
      (canon s g [elementValue #v[a0, a1, a2, a3], elementValue #v[b0, b1, b2, b3]])
    = .ok (some (.hptr 0 []), canon s g [elementValue (p256SubRefWith p256CmovznzU64Ref #v[a0, a1, a2, a3] #v[b0, b1, b2, b3]), elementValue #v[b0, b1, b2, b3]])

theorem canon_sub_ea (m : Nat) (s : Store) (g : List (String × Nat)) (a b : Vector UInt64 4) :
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Sub"
      ([GoValue.hptr 0 [], .hptr 0 [], .hptr 1 []] ++ [])
      (canon s g [elementValue a, elementValue b])
    = .ok (some (.hptr 0 []), canon s g [elementValue (modSub Curves.p256.p a b), elementValue b]) := by
  have h := canon_sub_ea_lit m s g a[0] a[1] a[2] a[3] b[0] b[1] b[2] b[3]
  rwa [← vec4_eta a, ← vec4_eta b, sub_refWith_cmov, sub_eq] at h

#guard canonIs (invoke p256LinkProg (callWith p256LinkProg 2) "P256Element.Sub"
    ([GoValue.hptr 0 [], .hptr 1 [], .hptr 0 []] ++ [])
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 9), elementValue (tv 5)]))
  (.hptr 0 []) [elementValue (modSub Curves.p256.p (tv 5) (tv 9)), elementValue (tv 5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl canon_sub_eb_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (b0 b1 b2 b3 a0 a1 a2 a3 : UInt64),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Sub"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 0 []] ++ [])
      (canon s g [elementValue #v[b0, b1, b2, b3], elementValue #v[a0, a1, a2, a3]])
    = .ok (some (.hptr 0 []), canon s g [elementValue (p256SubRefWith p256CmovznzU64Ref #v[a0, a1, a2, a3] #v[b0, b1, b2, b3]), elementValue #v[a0, a1, a2, a3]])

theorem canon_sub_eb (m : Nat) (s : Store) (g : List (String × Nat)) (b a : Vector UInt64 4) :
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Sub"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 0 []] ++ [])
      (canon s g [elementValue b, elementValue a])
    = .ok (some (.hptr 0 []), canon s g [elementValue (modSub Curves.p256.p a b), elementValue a]) := by
  have h := canon_sub_eb_lit m s g b[0] b[1] b[2] b[3] a[0] a[1] a[2] a[3]
  rwa [← vec4_eta b, ← vec4_eta a, sub_refWith_cmov, sub_eq] at h

#guard canonIs (invoke p256LinkProg (callWith p256LinkProg 2) "P256Element.Sub"
    ([GoValue.hptr 0 [], .hptr 1 [], .hptr 1 []] ++ [])
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 1), elementValue (tv 5)]))
  (.hptr 0 []) [elementValue (modSub Curves.p256.p (tv 5) (tv 5)), elementValue (tv 5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl canon_sub_ab_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (e0 e1 e2 e3 a0 a1 a2 a3 : UInt64),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Sub"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 1 []] ++ [])
      (canon s g [elementValue #v[e0, e1, e2, e3], elementValue #v[a0, a1, a2, a3]])
    = .ok (some (.hptr 0 []), canon s g [elementValue (p256SubRefWith p256CmovznzU64Ref #v[a0, a1, a2, a3] #v[a0, a1, a2, a3]), elementValue #v[a0, a1, a2, a3]])

theorem canon_sub_ab (m : Nat) (s : Store) (g : List (String × Nat)) (e a : Vector UInt64 4) :
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Sub"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 1 []] ++ [])
      (canon s g [elementValue e, elementValue a])
    = .ok (some (.hptr 0 []), canon s g [elementValue (modSub Curves.p256.p a a), elementValue a]) := by
  have h := canon_sub_ab_lit m s g e[0] e[1] e[2] e[3] a[0] a[1] a[2] a[3]
  rwa [← vec4_eta e, ← vec4_eta a, sub_refWith_cmov, sub_eq] at h

#guard canonIs (invoke p256LinkProg (callWith p256LinkProg 2) "P256Element.Sub"
    ([GoValue.hptr 0 [], .hptr 0 [], .hptr 0 []] ++ [])
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 5)]))
  (.hptr 0 []) [elementValue (modSub Curves.p256.p (tv 5) (tv 5))]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl canon_sub_all_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (a0 a1 a2 a3 : UInt64),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Sub"
      ([GoValue.hptr 0 [], .hptr 0 [], .hptr 0 []] ++ [])
      (canon s g [elementValue #v[a0, a1, a2, a3]])
    = .ok (some (.hptr 0 []), canon s g [elementValue (p256SubRefWith p256CmovznzU64Ref #v[a0, a1, a2, a3] #v[a0, a1, a2, a3])])

theorem canon_sub_all (m : Nat) (s : Store) (g : List (String × Nat)) (a : Vector UInt64 4) :
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Sub"
      ([GoValue.hptr 0 [], .hptr 0 [], .hptr 0 []] ++ [])
      (canon s g [elementValue a])
    = .ok (some (.hptr 0 []), canon s g [elementValue (modSub Curves.p256.p a a)]) := by
  have h := canon_sub_all_lit m s g a[0] a[1] a[2] a[3]
  rwa [← vec4_eta a, sub_refWith_cmov, sub_eq] at h

/-! ### `P256Element.Select` -/
#guard canonIs (invoke p256LinkProg (callWith p256LinkProg 2) "P256Element.Select"
    ([GoValue.hptr 0 [], .hptr 1 [], .hptr 2 []] ++ [.i64 1])
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 1), elementValue (tv 5), elementValue (tv 9)]))
  (.hptr 0 []) [elementValue (modSelect (1 : Int64).toUInt64 (tv 9) (tv 5)), elementValue (tv 5), elementValue (tv 9)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl canon_select_distinct_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (c : Int64) (e0 e1 e2 e3 a0 a1 a2 a3 b0 b1 b2 b3 : UInt64),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Select"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 2 []] ++ [.i64 c])
      (canon s g [elementValue #v[e0, e1, e2, e3], elementValue #v[a0, a1, a2, a3], elementValue #v[b0, b1, b2, b3]])
    = .ok (some (.hptr 0 []), canon s g [elementValue (p256SelectznzRefWith p256CmovznzU64Ref c.toUInt64 #v[b0, b1, b2, b3] #v[a0, a1, a2, a3]), elementValue #v[a0, a1, a2, a3], elementValue #v[b0, b1, b2, b3]])

theorem canon_select_distinct (m : Nat) (s : Store) (g : List (String × Nat)) (c : Int64) (hc : c.toUInt64.toNat ≤ 1) (e a b : Vector UInt64 4) :
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Select"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 2 []] ++ [.i64 c])
      (canon s g [elementValue e, elementValue a, elementValue b])
    = .ok (some (.hptr 0 []), canon s g [elementValue (modSelect c.toUInt64 b a), elementValue a, elementValue b]) := by
  have h := canon_select_distinct_lit m s g c e[0] e[1] e[2] e[3] a[0] a[1] a[2] a[3] b[0] b[1] b[2] b[3]
  rwa [← vec4_eta e, ← vec4_eta a, ← vec4_eta b, selectznz_refWith_cmov hc, selectznz_eq] at h

#guard canonIs (invoke p256LinkProg (callWith p256LinkProg 2) "P256Element.Select"
    ([GoValue.hptr 0 [], .hptr 0 [], .hptr 1 []] ++ [.i64 1])
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 5), elementValue (tv 9)]))
  (.hptr 0 []) [elementValue (modSelect (1 : Int64).toUInt64 (tv 9) (tv 5)), elementValue (tv 9)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl canon_select_ea_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (c : Int64) (a0 a1 a2 a3 b0 b1 b2 b3 : UInt64),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Select"
      ([GoValue.hptr 0 [], .hptr 0 [], .hptr 1 []] ++ [.i64 c])
      (canon s g [elementValue #v[a0, a1, a2, a3], elementValue #v[b0, b1, b2, b3]])
    = .ok (some (.hptr 0 []), canon s g [elementValue (p256SelectznzRefWith p256CmovznzU64Ref c.toUInt64 #v[b0, b1, b2, b3] #v[a0, a1, a2, a3]), elementValue #v[b0, b1, b2, b3]])

theorem canon_select_ea (m : Nat) (s : Store) (g : List (String × Nat)) (c : Int64) (hc : c.toUInt64.toNat ≤ 1) (a b : Vector UInt64 4) :
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Select"
      ([GoValue.hptr 0 [], .hptr 0 [], .hptr 1 []] ++ [.i64 c])
      (canon s g [elementValue a, elementValue b])
    = .ok (some (.hptr 0 []), canon s g [elementValue (modSelect c.toUInt64 b a), elementValue b]) := by
  have h := canon_select_ea_lit m s g c a[0] a[1] a[2] a[3] b[0] b[1] b[2] b[3]
  rwa [← vec4_eta a, ← vec4_eta b, selectznz_refWith_cmov hc, selectznz_eq] at h

#guard canonIs (invoke p256LinkProg (callWith p256LinkProg 2) "P256Element.Select"
    ([GoValue.hptr 0 [], .hptr 1 [], .hptr 0 []] ++ [.i64 1])
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 9), elementValue (tv 5)]))
  (.hptr 0 []) [elementValue (modSelect (1 : Int64).toUInt64 (tv 9) (tv 5)), elementValue (tv 5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl canon_select_eb_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (c : Int64) (b0 b1 b2 b3 a0 a1 a2 a3 : UInt64),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Select"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 0 []] ++ [.i64 c])
      (canon s g [elementValue #v[b0, b1, b2, b3], elementValue #v[a0, a1, a2, a3]])
    = .ok (some (.hptr 0 []), canon s g [elementValue (p256SelectznzRefWith p256CmovznzU64Ref c.toUInt64 #v[b0, b1, b2, b3] #v[a0, a1, a2, a3]), elementValue #v[a0, a1, a2, a3]])

theorem canon_select_eb (m : Nat) (s : Store) (g : List (String × Nat)) (c : Int64) (hc : c.toUInt64.toNat ≤ 1) (b a : Vector UInt64 4) :
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Select"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 0 []] ++ [.i64 c])
      (canon s g [elementValue b, elementValue a])
    = .ok (some (.hptr 0 []), canon s g [elementValue (modSelect c.toUInt64 b a), elementValue a]) := by
  have h := canon_select_eb_lit m s g c b[0] b[1] b[2] b[3] a[0] a[1] a[2] a[3]
  rwa [← vec4_eta b, ← vec4_eta a, selectznz_refWith_cmov hc, selectznz_eq] at h

#guard canonIs (invoke p256LinkProg (callWith p256LinkProg 2) "P256Element.Select"
    ([GoValue.hptr 0 [], .hptr 1 [], .hptr 1 []] ++ [.i64 1])
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 1), elementValue (tv 5)]))
  (.hptr 0 []) [elementValue (modSelect (1 : Int64).toUInt64 (tv 5) (tv 5)), elementValue (tv 5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl canon_select_ab_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (c : Int64) (e0 e1 e2 e3 a0 a1 a2 a3 : UInt64),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Select"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 1 []] ++ [.i64 c])
      (canon s g [elementValue #v[e0, e1, e2, e3], elementValue #v[a0, a1, a2, a3]])
    = .ok (some (.hptr 0 []), canon s g [elementValue (p256SelectznzRefWith p256CmovznzU64Ref c.toUInt64 #v[a0, a1, a2, a3] #v[a0, a1, a2, a3]), elementValue #v[a0, a1, a2, a3]])

theorem canon_select_ab (m : Nat) (s : Store) (g : List (String × Nat)) (c : Int64) (hc : c.toUInt64.toNat ≤ 1) (e a : Vector UInt64 4) :
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Select"
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 1 []] ++ [.i64 c])
      (canon s g [elementValue e, elementValue a])
    = .ok (some (.hptr 0 []), canon s g [elementValue (modSelect c.toUInt64 a a), elementValue a]) := by
  have h := canon_select_ab_lit m s g c e[0] e[1] e[2] e[3] a[0] a[1] a[2] a[3]
  rwa [← vec4_eta e, ← vec4_eta a, selectznz_refWith_cmov hc, selectznz_eq] at h

#guard canonIs (invoke p256LinkProg (callWith p256LinkProg 2) "P256Element.Select"
    ([GoValue.hptr 0 [], .hptr 0 [], .hptr 0 []] ++ [.i64 1])
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 5)]))
  (.hptr 0 []) [elementValue (modSelect (1 : Int64).toUInt64 (tv 5) (tv 5))]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl canon_select_all_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (c : Int64) (a0 a1 a2 a3 : UInt64),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Select"
      ([GoValue.hptr 0 [], .hptr 0 [], .hptr 0 []] ++ [.i64 c])
      (canon s g [elementValue #v[a0, a1, a2, a3]])
    = .ok (some (.hptr 0 []), canon s g [elementValue (p256SelectznzRefWith p256CmovznzU64Ref c.toUInt64 #v[a0, a1, a2, a3] #v[a0, a1, a2, a3])])

theorem canon_select_all (m : Nat) (s : Store) (g : List (String × Nat)) (c : Int64) (hc : c.toUInt64.toNat ≤ 1) (a : Vector UInt64 4) :
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Select"
      ([GoValue.hptr 0 [], .hptr 0 [], .hptr 0 []] ++ [.i64 c])
      (canon s g [elementValue a])
    = .ok (some (.hptr 0 []), canon s g [elementValue (modSelect c.toUInt64 a a)]) := by
  have h := canon_select_all_lit m s g c a[0] a[1] a[2] a[3]
  rwa [← vec4_eta a, selectznz_refWith_cmov hc, selectznz_eq] at h

/-! ### `P256Element.Square` -/
#guard canonIs (invoke p256LinkProg (callWith p256LinkProg 2) "P256Element.Square"
    ([GoValue.hptr 0 [], .hptr 1 []] ++ [])
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 1), elementValue (tv 5)]))
  (.hptr 0 []) [elementValue (montSquare Curves.p256.p 1 (tv 5)), elementValue (tv 5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl canon_square_distinct_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (e0 e1 e2 e3 a0 a1 a2 a3 : UInt64),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Square"
      ([GoValue.hptr 0 [], .hptr 1 []] ++ [])
      (canon s g [elementValue #v[e0, e1, e2, e3], elementValue #v[a0, a1, a2, a3]])
    = .ok (some (.hptr 0 []), canon s g [elementValue (p256SquareRefWith p256CmovznzU64Ref #v[a0, a1, a2, a3]), elementValue #v[a0, a1, a2, a3]])

theorem canon_square_distinct (m : Nat) (s : Store) (g : List (String × Nat)) (e a : Vector UInt64 4) :
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Square"
      ([GoValue.hptr 0 [], .hptr 1 []] ++ [])
      (canon s g [elementValue e, elementValue a])
    = .ok (some (.hptr 0 []), canon s g [elementValue (montSquare Curves.p256.p 1 a), elementValue a]) := by
  have h := canon_square_distinct_lit m s g e[0] e[1] e[2] e[3] a[0] a[1] a[2] a[3]
  rwa [← vec4_eta e, ← vec4_eta a, square_refWith_cmov, square_eq] at h

#guard canonIs (invoke p256LinkProg (callWith p256LinkProg 2) "P256Element.Square"
    ([GoValue.hptr 0 [], .hptr 0 []] ++ [])
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 5)]))
  (.hptr 0 []) [elementValue (montSquare Curves.p256.p 1 (tv 5))]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl canon_square_ea_lit : ∀ (m : Nat) (s : Store) (g : List (String × Nat)) (a0 a1 a2 a3 : UInt64),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Square"
      ([GoValue.hptr 0 [], .hptr 0 []] ++ [])
      (canon s g [elementValue #v[a0, a1, a2, a3]])
    = .ok (some (.hptr 0 []), canon s g [elementValue (p256SquareRefWith p256CmovznzU64Ref #v[a0, a1, a2, a3])])

theorem canon_square_ea (m : Nat) (s : Store) (g : List (String × Nat)) (a : Vector UInt64 4) :
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) "P256Element.Square"
      ([GoValue.hptr 0 [], .hptr 0 []] ++ [])
      (canon s g [elementValue a])
    = .ok (some (.hptr 0 []), canon s g [elementValue (montSquare Curves.p256.p 1 a)]) := by
  have h := canon_square_ea_lit m s g a[0] a[1] a[2] a[3]
  rwa [← vec4_eta a, square_refWith_cmov, square_eq] at h


/-! ## Soundness of the stubs -/

/-- Every listed root holds the matching Element of `vs`. -/
def readsAll (st : State) : List (Nat × List Step) → List (Vector UInt64 4) → Prop
  | [], [] => True
  | rc :: R, v :: vs => readElem 4 st rc.1 rc.2 = some v ∧ readsAll st R vs
  | _, _ => False

theorem readsAll_read (st : State) : ∀ (R : List (Nat × List Step)) (vs : List (Vector UInt64 4)),
    readsAll st R vs → ∀ i rc v, nth? R i = some rc → nth? vs i = some v →
      readPath (.arr st.heap) (.idx rc.1 :: rc.2) = some (elementValue v)
  | [], [], _, _, _, _, hi, _ => by simp [nth?] at hi
  | [], _ :: _, h, _, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _, _ => h.elim
  | rc :: R, w :: vs, h, 0, rc', v, hi, hv => by
      simp only [nth?, Option.some.injEq] at hi hv; subst hi; subst hv
      exact readElem_eq h.1
  | _ :: R, _ :: vs, h, i + 1, rc', v, hi, hv => readsAll_read st R vs h.2 i rc' v hi hv

/-- The five canonical runs of a method of two operands, one for each way its
    three pointers can coincide. -/
structure BinCanon (f : String) (F : Vector UInt64 4 → Vector UInt64 4 → Vector UInt64 4)
    (extra : List GoValue) : Prop where
  distinct : ∀ m s g (e a b : Vector UInt64 4),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) f
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 2 []] ++ extra)
      (canon s g [elementValue e, elementValue a, elementValue b])
    = .ok (some (.hptr 0 []), canon s g [elementValue (F a b), elementValue a, elementValue b])
  ea : ∀ m s g (a b : Vector UInt64 4),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) f
      ([GoValue.hptr 0 [], .hptr 0 [], .hptr 1 []] ++ extra)
      (canon s g [elementValue a, elementValue b])
    = .ok (some (.hptr 0 []), canon s g [elementValue (F a b), elementValue b])
  eb : ∀ m s g (a b : Vector UInt64 4),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) f
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 0 []] ++ extra)
      (canon s g [elementValue b, elementValue a])
    = .ok (some (.hptr 0 []), canon s g [elementValue (F a b), elementValue a])
  ab : ∀ m s g (e a : Vector UInt64 4),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) f
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 1 []] ++ extra)
      (canon s g [elementValue e, elementValue a])
    = .ok (some (.hptr 0 []), canon s g [elementValue (F a a), elementValue a])
  all : ∀ m s g (a : Vector UInt64 4),
    invoke p256LinkProg (callWith p256LinkProg (m + 2)) f
      ([GoValue.hptr 0 [], .hptr 0 [], .hptr 0 []] ++ extra)
      (canon s g [elementValue a])
    = .ok (some (.hptr 0 []), canon s g [elementValue (F a a)])

theorem rootsOk3 {P0 P1 P2 : Nat × List Step} (h : rootsOk [P0, P1, P2] = true) :
    (P0 = P1 ∨ disj (.idx P0.1 :: P0.2) (.idx P1.1 :: P1.2) = true) ∧
    (P0 = P2 ∨ disj (.idx P0.1 :: P0.2) (.idx P2.1 :: P2.2) = true) ∧
    (P1 = P2 ∨ disj (.idx P1.1 :: P1.2) (.idx P2.1 :: P2.2) = true) := by
  obtain ⟨c0, q0⟩ := P0; obtain ⟨c1, q1⟩ := P1; obtain ⟨c2, q2⟩ := P2
  simp only [rootsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem rootsOk2 {P0 P1 : Nat × List Step} (h : rootsOk [P0, P1] = true) :
    P0 = P1 ∨ disj (.idx P0.1 :: P0.2) (.idx P1.1 :: P1.2) = true := by
  obtain ⟨c0, q0⟩ := P0; obtain ⟨c1, q1⟩ := P1
  simp only [rootsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true,
    beq_iff_eq] at h
  exact h

/-- A method of two operands, answered by its stub, is its run. -/
theorem bin_sound {f : String} {F : Vector UInt64 4 → Vector UInt64 4 → Vector UInt64 4}
    {extra : List GoValue} (hf : p256FragNames.contains f = true) (K : BinCanon f F extra)
    (hx : ∀ ρ : Reloc, extra.map (mapV ρ) = extra) (m : Nat) (st : State) (ce ca cb : Nat)
    (qe qa qb : List Step) (e a b : Vector UInt64 4) (st' : State)
    (hok : rootsOk [(ce, qe), (ca, qa), (cb, qb)] = true)
    (he : readElem 4 st ce qe = some e) (ha : readElem 4 st ca qa = some a)
    (hb : readElem 4 st cb qb = some b) (hw : writeElem st ce qe (F a b) = some st') :
    Except.ok (some (.hptr ce qe), st') =
      invoke p256LinkProg (callWith p256LinkProg (m + 2)) f
        ([.hptr ce qe, .hptr ca qa, .hptr cb qb] ++ extra) st := by
  have fin : ∀ (R : List (Nat × List Step)) (vs : List (Vector UInt64 4)) (cargs : List GoValue)
      (cells' : List GoValue), nth? R 0 = some (ce, qe) →
      pwDisj (R.map fun r => .idx r.1 :: r.2) = true → vs.length = R.length → readsAll st R vs →
      setNth? (vs.map elementValue) 0 (elementValue (F a b)) = some cells' →
      invoke p256LinkProg (callWith p256LinkProg (m + 2)) f cargs
        (canon st.store st.globals (vs.map elementValue)) =
          .ok (some (.hptr 0 []), canon st.store st.globals cells') →
      cargs.map (mapV ⟨st.frames.length, R⟩) = [.hptr ce qe, .hptr ca qa, .hptr cb qb] ++ extra →
      Except.ok (some (.hptr ce qe), st') =
        invoke p256LinkProg (callWith p256LinkProg (m + 2)) f
          ([.hptr ce qe, .hptr ca qa, .hptr cb qb] ++ extra) st := by
    intro R vs cargs cells' hR0 hd hlen hr hset hk hargs
    obtain ⟨h, hw', hinv⟩ := sound_of_canon (m + 2) st f hf R vs cargs (F a b) ce qe hR0 hd hlen
      (readsAll_read st R vs hr) cells' hset hk
    rw [hw] at hw'; cases hw'
    rw [← hargs, hinv]
  obtain ⟨h01, h02, h12⟩ := rootsOk3 hok
  by_cases e01 : (ce, qe) = (ca, qa) <;> by_cases e02 : (ce, qe) = (cb, qb) <;>
    by_cases e12 : (ca, qa) = (cb, qb)
  · -- all three the same
    simp only [Prod.mk.injEq] at e01 e02; obtain ⟨rfl, rfl⟩ := e01; obtain ⟨rfl, rfl⟩ := e02
    rw [he] at ha hb; cases ha; cases hb
    exact fin [(ce, qe)] [e] ([.hptr 0 [], .hptr 0 [], .hptr 0 []] ++ extra) _ rfl
      (by simp [pwDisj]) rfl ⟨he, trivial⟩ rfl (K.all (m) st.store st.globals e)
      (by simp [hx, mapV, Reloc.cell, nth?])
  · exact absurd (e01.symm.trans e02) e12
  · exact absurd (e01.trans e12) e02
  · -- the receiver is the first operand
    have d02 := h02.resolve_left e02
    simp only [Prod.mk.injEq] at e01; obtain ⟨rfl, rfl⟩ := e01
    rw [he] at ha; cases ha
    exact fin [(ce, qe), (cb, qb)] [e, b] ([.hptr 0 [], .hptr 0 [], .hptr 1 []] ++ extra) _ rfl
      (by simp [pwDisj, d02]) rfl ⟨he, hb, trivial⟩ rfl (K.ea m st.store st.globals e b)
      (by simp [hx, mapV, Reloc.cell, nth?])
  · exact absurd (e02.trans e12.symm) e01
  · -- the receiver is the second operand
    have d01 := h01.resolve_left e01
    simp only [Prod.mk.injEq] at e02; obtain ⟨rfl, rfl⟩ := e02
    rw [he] at hb; cases hb
    exact fin [(ce, qe), (ca, qa)] [e, a] ([.hptr 0 [], .hptr 1 [], .hptr 0 []] ++ extra) _ rfl
      (by simp [pwDisj, d01]) rfl ⟨he, ha, trivial⟩ rfl (K.eb m st.store st.globals a e)
      (by simp [hx, mapV, Reloc.cell, nth?])
  · -- the two operands are the same
    have d01 := h01.resolve_left e01
    simp only [Prod.mk.injEq] at e12; obtain ⟨rfl, rfl⟩ := e12
    rw [ha] at hb; cases hb
    exact fin [(ce, qe), (ca, qa)] [e, a] ([.hptr 0 [], .hptr 1 [], .hptr 1 []] ++ extra) _ rfl
      (by simp [pwDisj, d01]) rfl ⟨he, ha, trivial⟩ rfl (K.ab m st.store st.globals e a)
      (by simp [hx, mapV, Reloc.cell, nth?])
  · -- all distinct
    have d01 := h01.resolve_left e01
    have d02 := h02.resolve_left e02
    have d12 := h12.resolve_left e12
    exact fin [(ce, qe), (ca, qa), (cb, qb)] [e, a, b]
      ([.hptr 0 [], .hptr 1 [], .hptr 2 []] ++ extra) _ rfl
      (by simp [pwDisj, d01, d02, d12]) rfl ⟨he, ha, hb, trivial⟩ rfl
      (K.distinct m st.store st.globals e a b) (by simp [hx, mapV, Reloc.cell, nth?])

/-- A method of one operand (`Square`), answered by its stub, is its run. -/
theorem un_sound {f : String} {F : Vector UInt64 4 → Vector UInt64 4}
    (hf : p256FragNames.contains f = true)
    (Kd : ∀ m s g (e a : Vector UInt64 4),
      invoke p256LinkProg (callWith p256LinkProg (m + 2)) f ([GoValue.hptr 0 [], .hptr 1 []] ++ [])
        (canon s g [elementValue e, elementValue a])
      = .ok (some (.hptr 0 []), canon s g [elementValue (F a), elementValue a]))
    (Ka : ∀ m s g (a : Vector UInt64 4),
      invoke p256LinkProg (callWith p256LinkProg (m + 2)) f ([GoValue.hptr 0 [], .hptr 0 []] ++ [])
        (canon s g [elementValue a])
      = .ok (some (.hptr 0 []), canon s g [elementValue (F a)]))
    (m : Nat) (st : State) (ce ca : Nat) (qe qa : List Step) (e a : Vector UInt64 4) (st' : State)
    (hok : rootsOk [(ce, qe), (ca, qa)] = true)
    (he : readElem 4 st ce qe = some e) (ha : readElem 4 st ca qa = some a)
    (hw : writeElem st ce qe (F a) = some st') :
    Except.ok (some (.hptr ce qe), st') =
      invoke p256LinkProg (callWith p256LinkProg (m + 2)) f [.hptr ce qe, .hptr ca qa] st := by
  have fin : ∀ (R : List (Nat × List Step)) (vs : List (Vector UInt64 4)) (cargs : List GoValue)
      (cells' : List GoValue), nth? R 0 = some (ce, qe) →
      pwDisj (R.map fun r => .idx r.1 :: r.2) = true → vs.length = R.length → readsAll st R vs →
      setNth? (vs.map elementValue) 0 (elementValue (F a)) = some cells' →
      invoke p256LinkProg (callWith p256LinkProg (m + 2)) f cargs
        (canon st.store st.globals (vs.map elementValue)) =
          .ok (some (.hptr 0 []), canon st.store st.globals cells') →
      cargs.map (mapV ⟨st.frames.length, R⟩) = [.hptr ce qe, .hptr ca qa] →
      Except.ok (some (.hptr ce qe), st') =
        invoke p256LinkProg (callWith p256LinkProg (m + 2)) f [.hptr ce qe, .hptr ca qa] st := by
    intro R vs cargs cells' hR0 hd hlen hr hset hk hargs
    obtain ⟨h, hw', hinv⟩ := sound_of_canon (m + 2) st f hf R vs cargs (F a) ce qe hR0 hd hlen
      (readsAll_read st R vs hr) cells' hset hk
    rw [hw] at hw'; cases hw'
    rw [← hargs, hinv]
  by_cases e01 : (ce, qe) = (ca, qa)
  · simp only [Prod.mk.injEq] at e01; obtain ⟨rfl, rfl⟩ := e01
    rw [he] at ha; cases ha
    exact fin [(ce, qe)] [e] ([.hptr 0 [], .hptr 0 []] ++ []) _ rfl (by simp [pwDisj]) rfl
      ⟨he, trivial⟩ rfl (Ka m st.store st.globals e) (by simp [mapV, Reloc.cell, nth?])
  · have d01 := (rootsOk2 hok).resolve_left e01
    exact fin [(ce, qe), (ca, qa)] [e, a] ([.hptr 0 [], .hptr 1 []] ++ []) _ rfl
      (by simp [pwDisj, d01]) rfl ⟨he, ha, trivial⟩ rfl (Kd m st.store st.globals e a)
      (by simp [mapV, Reloc.cell, nth?])

theorem mulK : BinCanon "P256Element.Mul" (montMul Curves.p256.p 1) [] :=
  ⟨canon_mul_distinct, canon_mul_ea, fun m s g a b => canon_mul_eb m s g b a, canon_mul_ab,
    canon_mul_all⟩

theorem addK : BinCanon "P256Element.Add" (modAdd Curves.p256.p) [] :=
  ⟨canon_add_distinct, canon_add_ea, fun m s g a b => canon_add_eb m s g b a, canon_add_ab,
    canon_add_all⟩

theorem subK : BinCanon "P256Element.Sub" (modSub Curves.p256.p) [] :=
  ⟨canon_sub_distinct, canon_sub_ea, fun m s g a b => canon_sub_eb m s g b a, canon_sub_ab,
    canon_sub_all⟩

theorem selectK (c : Int64) (hc : c.toUInt64.toNat ≤ 1) :
    BinCanon "P256Element.Select" (fun a b => modSelect c.toUInt64 b a) [.i64 c] :=
  ⟨fun m s g e a b => canon_select_distinct m s g c hc e a b,
    fun m s g a b => canon_select_ea m s g c hc a b,
    fun m s g a b => canon_select_eb m s g c hc b a,
    fun m s g e a => canon_select_ab m s g c hc e a,
    fun m s g a => canon_select_all m s g c hc a⟩

/-- The stub's answer, taken apart: fuel `m + 2`, pointer arguments to
    Elements read as `e`, `a`, `b`, and the state written. -/
theorem stub3_parts {r : Except GoPanic (Option GoValue × State)}
    {ce : Nat} {qe : List Step} {st : State} {ga gb : Option (Vector UInt64 4)} {F : Vector UInt64 4 → Vector UInt64 4 → Vector UInt64 4}
    (h : (do
        let _ ← readElem 4 st ce qe
        let a ← ga
        let b ← gb
        let st' ← writeElem st ce qe (F a b)
        some (Except.ok (some (GoValue.hptr ce qe), st'))) = some r) :
    ∃ e a b st', readElem 4 st ce qe = some e ∧ ga = some a ∧ gb = some b ∧
      writeElem st ce qe (F a b) = some st' ∧ r = .ok (some (.hptr ce qe), st') := by
  simp only [Option.bind_eq_bind] at h
  obtain ⟨e, he, h⟩ := bind_some_inv h
  obtain ⟨a, ha, h⟩ := bind_some_inv h
  obtain ⟨b, hb, h⟩ := bind_some_inv h
  obtain ⟨st', hw, h⟩ := bind_some_inv h
  simp only [Option.some.injEq] at h
  exact ⟨e, a, b, st', he, ha, hb, hw, h.symm⟩

theorem stub2_parts {r : Except GoPanic (Option GoValue × State)}
    {ce : Nat} {qe : List Step} {st : State} {ga : Option (Vector UInt64 4)}
    {F : Vector UInt64 4 → Vector UInt64 4}
    (h : (do
        let _ ← readElem 4 st ce qe
        let a ← ga
        let st' ← writeElem st ce qe (F a)
        some (Except.ok (some (GoValue.hptr ce qe), st'))) = some r) :
    ∃ e a st', readElem 4 st ce qe = some e ∧ ga = some a ∧
      writeElem st ce qe (F a) = some st' ∧ r = .ok (some (.hptr ce qe), st') := by
  simp only [Option.bind_eq_bind] at h
  obtain ⟨e, he, h⟩ := bind_some_inv h
  obtain ⟨a, ha, h⟩ := bind_some_inv h
  obtain ⟨st', hw, h⟩ := bind_some_inv h
  simp only [Option.some.injEq] at h
  exact ⟨e, a, st', he, ha, hw, h.symm⟩

theorem fuel_two {n : Nat} (h : ¬ n < 2) : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩

theorem stub3_sound {f : String} {F : Vector UInt64 4 → Vector UInt64 4 → Vector UInt64 4}
    (hf : p256FragNames.contains f = true) (K : BinCanon f F []) (n : Nat) (args : List GoValue)
    (st : State) r (h : stub3 4 F n args st = some r) :
    r = invoke p256LinkProg (callWith p256LinkProg n) f args st := by
  unfold stub3 at h
  split at h
  · cases h
  · obtain ⟨m, rfl⟩ := fuel_two (by assumption)
    split at h
    next ce qe ca qa cb qb =>
      split at h
      next hok =>
        obtain ⟨e, a, b, st', he, ha, hb, hw, rfl⟩ := stub3_parts h
        simpa using bin_sound hf K (fun _ => rfl) m st ce ca cb qe qa qb e a b st' hok he ha hb hw
      next => cases h
    next => cases h

theorem stub2_sound {f : String} {F : Vector UInt64 4 → Vector UInt64 4}
    (hf : p256FragNames.contains f = true)
    (Kd : ∀ m s g (e a : Vector UInt64 4),
      invoke p256LinkProg (callWith p256LinkProg (m + 2)) f ([GoValue.hptr 0 [], .hptr 1 []] ++ [])
        (canon s g [elementValue e, elementValue a])
      = .ok (some (.hptr 0 []), canon s g [elementValue (F a), elementValue a]))
    (Ka : ∀ m s g (a : Vector UInt64 4),
      invoke p256LinkProg (callWith p256LinkProg (m + 2)) f ([GoValue.hptr 0 [], .hptr 0 []] ++ [])
        (canon s g [elementValue a])
      = .ok (some (.hptr 0 []), canon s g [elementValue (F a)]))
    (n : Nat) (args : List GoValue) (st : State) r (h : stub2 4 F n args st = some r) :
    r = invoke p256LinkProg (callWith p256LinkProg n) f args st := by
  unfold stub2 at h
  split at h
  · cases h
  · obtain ⟨m, rfl⟩ := fuel_two (by assumption)
    split at h
    next ce qe ca qa =>
      split at h
      next hok =>
        obtain ⟨e, a, st', he, ha, hw, rfl⟩ := stub2_parts h
        exact un_sound hf Kd Ka m st ce ca qe qa e a st' hok he ha hw
      next => cases h
    next => cases h

theorem stubSelect_sound (n : Nat) (args : List GoValue) (st : State) r
    (h : stubSelect 4 n args st = some r) :
    r = invoke p256LinkProg (callWith p256LinkProg n) "P256Element.Select" args st := by
  unfold stubSelect at h
  split at h
  · cases h
  · obtain ⟨m, rfl⟩ := fuel_two (by assumption)
    split at h
    next cv qv ca qa cb qb c =>
      split at h
      next hcond =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨e, a, b, st', he, ha, hb, hw, rfl⟩ :=
          stub3_parts (F := fun a b => modSelect c.toUInt64 b a) h
        exact bin_sound (by decide) (selectK c hcond.2) (fun _ => rfl) m st cv ca cb qv qa qb
          e a b st' hcond.1 he ha hb hw
      next => cases h
    next => cases h

theorem mul_stub_sound (n : Nat) (args : List GoValue) (st : State) r
    (h : elemStub Curves.p256.p 1 .mul n args st = some r) :
    r = invoke p256LinkProg (callWith p256LinkProg n) "P256Element.Mul" args st :=
  stub3_sound (by decide) mulK n args st r h

theorem add_stub_sound (n : Nat) (args : List GoValue) (st : State) r
    (h : elemStub Curves.p256.p 1 .add n args st = some r) :
    r = invoke p256LinkProg (callWith p256LinkProg n) "P256Element.Add" args st :=
  stub3_sound (by decide) addK n args st r h

theorem sub_stub_sound (n : Nat) (args : List GoValue) (st : State) r
    (h : elemStub Curves.p256.p 1 .sub n args st = some r) :
    r = invoke p256LinkProg (callWith p256LinkProg n) "P256Element.Sub" args st :=
  stub3_sound (by decide) subK n args st r h

theorem square_stub_sound (n : Nat) (args : List GoValue) (st : State) r
    (h : elemStub Curves.p256.p 1 .square n args st = some r) :
    r = invoke p256LinkProg (callWith p256LinkProg n) "P256Element.Square" args st :=
  stub2_sound (by decide) canon_square_distinct canon_square_ea n args st r h

theorem select_stub_sound (n : Nat) (args : List GoValue) (st : State) r
    (h : elemStub Curves.p256.p 1 .select n args st = some r) :
    r = invoke p256LinkProg (callWith p256LinkProg n) "P256Element.Select" args st :=
  stubSelect_sound n args st r h

/-- Which stub a key has. -/
theorem stubs_lookup {f : String} {s : Stub} (hs : p256ElemStubs.lookup f = some s) :
    (f = "P256Element.Mul" ∧ s = elemStub Curves.p256.p 1 .mul) ∨
    (f = "P256Element.Square" ∧ s = elemStub Curves.p256.p 1 .square) ∨
    (f = "P256Element.Add" ∧ s = elemStub Curves.p256.p 1 .add) ∨
    (f = "P256Element.Sub" ∧ s = elemStub Curves.p256.p 1 .sub) ∨
    (f = "P256Element.Select" ∧ s = elemStub Curves.p256.p 1 .select) := by
  by_cases h1 : f = "P256Element.Mul"
  · subst h1; simp [p256ElemStubs, List.lookup] at hs; exact Or.inl ⟨rfl, hs.symm⟩
  by_cases h2 : f = "P256Element.Square"
  · subst h2; simp [p256ElemStubs, List.lookup] at hs; exact Or.inr (Or.inl ⟨rfl, hs.symm⟩)
  by_cases h3 : f = "P256Element.Add"
  · subst h3; simp [p256ElemStubs, List.lookup] at hs; exact Or.inr (Or.inr (Or.inl ⟨rfl, hs.symm⟩))
  by_cases h4 : f = "P256Element.Sub"
  · subst h4; simp [p256ElemStubs, List.lookup] at hs
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hs.symm⟩)))
  by_cases h5 : f = "P256Element.Select"
  · subst h5; simp [p256ElemStubs, List.lookup] at hs
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hs.symm⟩)))
  exfalso
  have b1 : (f == "P256Element.Mul") = false := by simp [h1]
  have b2 : (f == "P256Element.Square") = false := by simp [h2]
  have b3 : (f == "P256Element.Add") = false := by simp [h3]
  have b4 : (f == "P256Element.Sub") = false := by simp [h4]
  have b5 : (f == "P256Element.Select") = false := by simp [h5]
  simp [p256ElemStubs, List.lookup, b1, b2, b3, b4, b5] at hs

/-- The P-256 stubs are sound for the linked field program. -/
theorem p256ElemStubs_sound_link : StubSound p256LinkProg p256ElemStubs := by
  intro f s hs n args st r h
  rcases stubs_lookup hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact mul_stub_sound n args st r h
  · exact square_stub_sound n args st r h
  · exact add_stub_sound n args st r h
  · exact sub_stub_sound n args st r h
  · exact select_stub_sound n args st r h

#guard p256FragNames.all (fun f => (Go.Phase1.Nistec.p256PointFns.lookup f).isNone)

/-- No point function has the name of a function an Element method reaches. -/
theorem p256PointFns_lookup_none_eq :
    p256FragNames.all (fun f => (Go.Phase1.Nistec.p256PointFns.lookup f).isNone) = true := by
  decide

/-- The point program gives every function an Element method reaches the
    function the field program gives it. -/
theorem p256Prog_lookup (f : String) (hf : p256FragNames.contains f = true) :
    p256LinkProg.lookup f = Go.Phase1.Nistec.p256Prog.lookup f := by
  have h := p256PointFns_lookup_none_eq
  simp only [List.all_eq_true] at h
  have h1 := h f (by simpa using hf)
  rw [Go.Phase1.Nistec.p256Prog, lookup_append_none (by simpa using h1)]

/-- The P-256 stubs are sound for the point program, which Element methods
    are called from. -/
theorem p256ElemStubs_sound : StubSound Go.Phase1.Nistec.p256Prog p256ElemStubs := by
  intro f s hs n args st r h
  have hf : p256FragNames.contains f = true := by
    rcases stubs_lookup hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  rw [p256ElemStubs_sound_link f s hs n args st r h]
  have := callWith_congr p256_fragProg p256Prog_lookup (n + 1) f hf
  exact congrFun (congrFun this args) st

end Go.Gate.P256Any
