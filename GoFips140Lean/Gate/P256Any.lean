import GoFips140Lean.Go.KernelRfl
import GoFips140Lean.Compose.Calls
import GoFips140Lean.Compose.Reloc
import GoFips140Lean.Gate.ElemAny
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

/-! ## The stub

The stubs and the canonical state are the curve-independent ones of
GoFips140Lean/Gate/ElemAny.lean, under their names here as well. -/

export Go.Gate.ElemAny (ElemOp readElem writeElem rootsOk stub3 stub2 stubSelect elemStub
  canon canonIs)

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

/-! ## Elements are left alone by relocation -/

theorem mapVs_u64 (ρ : Reloc) : ∀ (l : List UInt64), mapVs ρ (l.map .u64) = l.map .u64 :=
  ElemAny.mapVs_u64 ρ

theorem mapV_elementValue (ρ : Reloc) {n : Nat} (v : Vector UInt64 n) :
    mapV ρ (elementValue v) = elementValue v :=
  ElemAny.mapV_elementValue ρ v

theorem mapVs_elementValues (ρ : Reloc) {n : Nat} : ∀ (vs : List (Vector UInt64 n)),
    mapVs ρ (vs.map elementValue) = vs.map elementValue :=
  ElemAny.mapVs_elementValues ρ

theorem mapM_u64 : ∀ (es : List GoValue) (ws : List UInt64),
    es.mapM (fun | .u64 w => some w | _ => none) = some ws → es = ws.map .u64 :=
  ElemAny.mapM_u64

theorem bind_some_inv {α β : Type} {o : Option α} {F : α → Option β} {v : β}
    (h : o.bind F = some v) : ∃ a, o = some a ∧ F a = some v :=
  ElemAny.bind_some_inv h

theorem limbsOf?_eq {n : Nat} {w : GoValue} {v : Vector UInt64 n} (h : limbsOf? n w = some v) :
    w = elementValue v :=
  ElemAny.limbsOf?_eq h

theorem readElem_eq {n : Nat} {st : State} {c : Nat} {q : List Step} {v : Vector UInt64 n}
    (h : readElem n st c q = some v) :
    readPath (.arr st.heap) (.idx c :: q) = some (elementValue v) :=
  ElemAny.readElem_eq h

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
        .ok (some (.hptr c0 q0), { st with heap := h }) :=
  ElemAny.sound_of_canon p256_fragProg n st f hf R vs cargs newv c0 q0 hR0 hd hlen hread
    cells' hset hk

private def tv (k : UInt64) : Vector UInt64 4 := #v[k, k + 1, k + 2, k + 3]

-- With too little fuel the canonical run does not return.
#guard !canonIs (invoke p256LinkProg (callWith p256LinkProg 1) "P256Element.Mul"
    [.hptr 0 [], .hptr 1 [], .hptr 2 []]
    (canon ⟨fun _ => #[]⟩ [] [elementValue (tv 1), elementValue (tv 5), elementValue (tv 9)]))
  (.hptr 0 []) [elementValue (montMul Curves.p256.p 1 (tv 5) (tv 9)), elementValue (tv 5),
    elementValue (tv 9)]

-- BEGIN GENERATED by tools/gen-elem-any.py (canonical runs); do not edit by hand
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
-- END GENERATED

/-! ## Soundness of the stubs -/

/-- Every listed root holds the matching Element of `vs`. -/
abbrev readsAll (st : State) : List (Nat × List Step) → List (Vector UInt64 4) → Prop :=
  ElemAny.readsAll 4 st

theorem readsAll_read (st : State) : ∀ (R : List (Nat × List Step)) (vs : List (Vector UInt64 4)),
    readsAll st R vs → ∀ i rc v, nth? R i = some rc → nth? vs i = some v →
      readPath (.arr st.heap) (.idx rc.1 :: rc.2) = some (elementValue v) :=
  ElemAny.readsAll_read st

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
    (P1 = P2 ∨ disj (.idx P1.1 :: P1.2) (.idx P2.1 :: P2.2) = true) :=
  ElemAny.rootsOk3 h

theorem rootsOk2 {P0 P1 : Nat × List Step} (h : rootsOk [P0, P1] = true) :
    P0 = P1 ∨ disj (.idx P0.1 :: P0.2) (.idx P1.1 :: P1.2) = true :=
  ElemAny.rootsOk2 h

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
        ([.hptr ce qe, .hptr ca qa, .hptr cb qb] ++ extra) st :=
  ElemAny.bin_sound p256_fragProg hf ⟨K.1, K.2, K.3, K.4, K.5⟩ hx m st ce ca cb qe qa qb e a b
    st' hok he ha hb hw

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
      invoke p256LinkProg (callWith p256LinkProg (m + 2)) f [.hptr ce qe, .hptr ca qa] st :=
  ElemAny.un_sound p256_fragProg hf ⟨Kd, Ka⟩ m st ce ca qe qa e a st' hok he ha hw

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
      writeElem st ce qe (F a b) = some st' ∧ r = .ok (some (.hptr ce qe), st') :=
  ElemAny.stub3_parts h

theorem stub2_parts {r : Except GoPanic (Option GoValue × State)}
    {ce : Nat} {qe : List Step} {st : State} {ga : Option (Vector UInt64 4)}
    {F : Vector UInt64 4 → Vector UInt64 4}
    (h : (do
        let _ ← readElem 4 st ce qe
        let a ← ga
        let st' ← writeElem st ce qe (F a)
        some (Except.ok (some (GoValue.hptr ce qe), st'))) = some r) :
    ∃ e a st', readElem 4 st ce qe = some e ∧ ga = some a ∧
      writeElem st ce qe (F a) = some st' ∧ r = .ok (some (.hptr ce qe), st') :=
  ElemAny.stub2_parts h

theorem fuel_two {n : Nat} (h : ¬ n < 2) : ∃ m, n = m + 2 := ElemAny.fuel_two h

theorem stub3_sound {f : String} {F : Vector UInt64 4 → Vector UInt64 4 → Vector UInt64 4}
    (hf : p256FragNames.contains f = true) (K : BinCanon f F []) (n : Nat) (args : List GoValue)
    (st : State) r (h : stub3 4 F n args st = some r) :
    r = invoke p256LinkProg (callWith p256LinkProg n) f args st :=
  ElemAny.stub3_sound p256_fragProg hf ⟨K.1, K.2, K.3, K.4, K.5⟩ n args st r h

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
    r = invoke p256LinkProg (callWith p256LinkProg n) f args st :=
  ElemAny.stub2_sound p256_fragProg hf ⟨Kd, Ka⟩ n args st r h

#guard p256FragNames.contains "P256Element.Select"

theorem stubSelect_sound (n : Nat) (args : List GoValue) (st : State) r
    (h : stubSelect 4 n args st = some r) :
    r = invoke p256LinkProg (callWith p256LinkProg n) "P256Element.Select" args st :=
  ElemAny.stubSelect_sound p256_fragProg (by decide)
    (fun c hc => let K := selectK c hc; ⟨K.1, K.2, K.3, K.4, K.5⟩) n args st r h

#guard p256FragNames.contains "P256Element.Mul"

theorem mul_stub_sound (n : Nat) (args : List GoValue) (st : State) r
    (h : elemStub Curves.p256.p 1 .mul n args st = some r) :
    r = invoke p256LinkProg (callWith p256LinkProg n) "P256Element.Mul" args st :=
  stub3_sound (by decide) mulK n args st r h

#guard p256FragNames.contains "P256Element.Add"

theorem add_stub_sound (n : Nat) (args : List GoValue) (st : State) r
    (h : elemStub Curves.p256.p 1 .add n args st = some r) :
    r = invoke p256LinkProg (callWith p256LinkProg n) "P256Element.Add" args st :=
  stub3_sound (by decide) addK n args st r h

#guard p256FragNames.contains "P256Element.Sub"

theorem sub_stub_sound (n : Nat) (args : List GoValue) (st : State) r
    (h : elemStub Curves.p256.p 1 .sub n args st = some r) :
    r = invoke p256LinkProg (callWith p256LinkProg n) "P256Element.Sub" args st :=
  stub3_sound (by decide) subK n args st r h

#guard p256FragNames.contains "P256Element.Square"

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

#guard ["P256Element.Mul", "P256Element.Square", "P256Element.Add", "P256Element.Sub",
  "P256Element.Select"].all p256FragNames.contains

/-- The P-256 stubs are sound for the linked field program: the generic
    assembly `ElemAny.elemStubs_sound` applied to the canonical runs. -/
theorem p256ElemStubs_sound_link : StubSound p256LinkProg p256ElemStubs :=
  ElemAny.elemStubs_sound p256_fragProg (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨mulK.1, mulK.2, mulK.3, mulK.4, mulK.5⟩
    ⟨canon_square_distinct, canon_square_ea⟩ ⟨addK.1, addK.2, addK.3, addK.4, addK.5⟩
    ⟨subK.1, subK.2, subK.3, subK.4, subK.5⟩
    (fun c hc => let K := selectK c hc; ⟨K.1, K.2, K.3, K.4, K.5⟩)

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

#guard ["P256Element.Mul", "P256Element.Square", "P256Element.Add", "P256Element.Sub",
  "P256Element.Select"].all p256FragNames.contains

/-- The P-256 stubs are sound for the point program, which Element methods
    are called from: `ElemAny.stubSound_transfer` from the field program. -/
theorem p256ElemStubs_sound : StubSound Go.Phase1.Nistec.p256Prog p256ElemStubs :=
  ElemAny.stubSound_transfer p256_fragProg p256ElemStubs_sound_link
    (ElemAny.elemStubs_keys (by decide) (by decide) (by decide) (by decide) (by decide))
    p256Prog_lookup

end Go.Gate.P256Any
