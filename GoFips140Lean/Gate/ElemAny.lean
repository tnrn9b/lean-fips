import GoFips140Lean.Compose.Calls
import GoFips140Lean.Compose.Reloc
import GoFips140Lean.Phase1.NistecFiatProg
import GoFips140Lean.Arith.Montgomery

/-! # Element methods from any state, for every curve

The part of the any-state argument that does not depend on the curve. A
curve's file (GoFips140Lean/Gate/P256Any.lean, GoFips140Lean/Gate/P384Any.lean)
supplies three things: its field program and the names its Element methods
reach, checked to be fragment code (`FragProg`); its canonical runs, checked
by `kernel_rfl` over limb literals (`BinCanon`, `UnCanon`); and its stub list.
Everything else is here, once, generic in the program and in the limb count
`L`:

* the stubs (`stub3`, `stub2`, `stubSelect`, `elemStub`) and the canonical
  state (`canon`, `canonIs`), described in GoFips140Lean/Gate/P256Any.lean;
* `sound_of_canon`: a canonical run, moved into place by `invoke_top`, is the
  real run from any state, and writes what `writeElem` writes;
* `canon_sound`: the same, stated for a stub's answer (this was the local
  `fin` of each soundness proof);
* `bin_sound` and `un_sound`: a stub's answer is the real run, by cases on
  how the pointers coincide;
* `stub3_sound`, `stub2_sound`, `stubSelect_sound`, and `elemStubs_sound`,
  which gives `StubSound` for a curve's five stubs from its canonical runs;
* `stubSound_transfer`, which carries `StubSound` from the field program to
  a larger program that gives the fragment's names the same functions. -/

namespace Go.Gate.ElemAny

open Go Go.Compose Go.Arith Go.Phase1.NistecFiat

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
    Montgomery constant `m'`. The receiver is written with `writeElem`, a
    `modP` put rather than `writePath`; see `writeElem` for why that is the
    body's write. -/
def elemStub {n : Nat} (p : Vector UInt64 n) (m' : UInt64) : ElemOp → Stub
  | .mul => stub3 n (montMul p m')
  | .square => stub2 n (montSquare p m')
  | .add => stub3 n (modAdd p)
  | .sub => stub3 n (modSub p)
  | .select => stubSelect n

/-! ## The canonical state -/

/-- The canonical state: no frames, an empty environment, the operands in
    heap cells 0, 1, …, and the real state's store and package variables. -/
def canon (s : Store) (g : List (String × Nat)) (cells : List GoValue) : State :=
  { env := [], store := s, frames := [], heap := cells, globals := g }

/-- Whether a run returned `ret` and left exactly the heap `cells`, an empty
    environment and no frames: the shape every canonical run has. -/
def canonIs (r : Except GoPanic (Option GoValue × State)) (ret : GoValue) (cells : List GoValue) : Bool :=
  match r with
  | .ok (some v, st) => v == ret && st.heap == cells && st.env == [] && st.frames == []
  | _ => false

/-! ## The fragment check, one name at a time -/

/-- `fragProg`'s check for the one name `f`. A curve whose fiat bodies are
    large checks its heaviest names one at a time with this, so that no
    single kernel check holds all of them. -/
def fragOne (prog : Program) (names : List String) (f : String) : Bool :=
  match prog.lookup f with
  | some fn => fn.body.all (fragS names)
  | none => false

theorem fragProg_eq_all (prog : Program) (names : List String) :
    fragProg prog names = names.all (fragOne prog names) := by
  unfold fragProg fragOne
  rfl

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

section frag

variable {prog : Program} {names : List String} (hp : FragProg prog names)
include hp

/-- A canonical run of `f` that writes `newv` into cell 0 and returns
    `hptr 0 []` gives the real run from `st`, with the canonical cells at the
    roots `R`: it writes `newv` at `R[0]` (as `writeElem` does) and returns
    the pointer there. -/
theorem sound_of_canon {L : Nat} (n : Nat) (st : State) (f : String)
    (hf : names.contains f = true)
    (R : List (Nat × List Step)) (vs : List (Vector UInt64 L)) (cargs : List GoValue)
    (newv : Vector UInt64 L) (c0 : Nat) (q0 : List Step) (hR0 : nth? R 0 = some (c0, q0))
    (hd : pwDisj (R.map fun r => .idx r.1 :: r.2) = true) (hlen : vs.length = R.length)
    (hread : ∀ i rc v, nth? R i = some rc → nth? vs i = some v →
      readPath (.arr st.heap) (.idx rc.1 :: rc.2) = some (elementValue v))
    (cells' : List GoValue) (hset : setNth? (vs.map elementValue) 0 (elementValue newv) = some cells')
    (hk : invoke prog (callWith prog n) f cargs
      (canon st.store st.globals (vs.map elementValue)) =
        .ok (some (.hptr 0 []), canon st.store st.globals cells')) :
    ∃ h, writeElem st c0 q0 newv = some { st with heap := h } ∧
      invoke prog (callWith prog n) f (cargs.map (mapV ⟨st.frames.length, R⟩)) st =
        .ok (some (.hptr c0 q0), { st with heap := h }) := by
  let ρ : Reloc := ⟨st.frames.length, R⟩
  obtain ⟨fn, hfn, hb⟩ := hp f hf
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
  obtain ⟨H', hinv, hput'⟩ := invoke_top hp n f fn hfn hb st R (vs.map elementValue) cargs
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

end frag

/-! ## Soundness of the stubs -/

/-- Every listed root holds the matching Element of `vs`. -/
def readsAll (L : Nat) (st : State) : List (Nat × List Step) → List (Vector UInt64 L) → Prop
  | [], [] => True
  | rc :: R, v :: vs => readElem L st rc.1 rc.2 = some v ∧ readsAll L st R vs
  | _, _ => False

theorem readsAll_read {L : Nat} (st : State) : ∀ (R : List (Nat × List Step))
    (vs : List (Vector UInt64 L)),
    readsAll L st R vs → ∀ i rc v, nth? R i = some rc → nth? vs i = some v →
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
structure BinCanon (prog : Program) (L : Nat) (f : String)
    (F : Vector UInt64 L → Vector UInt64 L → Vector UInt64 L) (extra : List GoValue) : Prop where
  distinct : ∀ m s g (e a b : Vector UInt64 L),
    invoke prog (callWith prog (m + 2)) f
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 2 []] ++ extra)
      (canon s g [elementValue e, elementValue a, elementValue b])
    = .ok (some (.hptr 0 []), canon s g [elementValue (F a b), elementValue a, elementValue b])
  ea : ∀ m s g (a b : Vector UInt64 L),
    invoke prog (callWith prog (m + 2)) f
      ([GoValue.hptr 0 [], .hptr 0 [], .hptr 1 []] ++ extra)
      (canon s g [elementValue a, elementValue b])
    = .ok (some (.hptr 0 []), canon s g [elementValue (F a b), elementValue b])
  eb : ∀ m s g (a b : Vector UInt64 L),
    invoke prog (callWith prog (m + 2)) f
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 0 []] ++ extra)
      (canon s g [elementValue b, elementValue a])
    = .ok (some (.hptr 0 []), canon s g [elementValue (F a b), elementValue a])
  ab : ∀ m s g (e a : Vector UInt64 L),
    invoke prog (callWith prog (m + 2)) f
      ([GoValue.hptr 0 [], .hptr 1 [], .hptr 1 []] ++ extra)
      (canon s g [elementValue e, elementValue a])
    = .ok (some (.hptr 0 []), canon s g [elementValue (F a a), elementValue a])
  all : ∀ m s g (a : Vector UInt64 L),
    invoke prog (callWith prog (m + 2)) f
      ([GoValue.hptr 0 [], .hptr 0 [], .hptr 0 []] ++ extra)
      (canon s g [elementValue a])
    = .ok (some (.hptr 0 []), canon s g [elementValue (F a a)])

/-- The two canonical runs of a method of one operand (`Square`). -/
structure UnCanon (prog : Program) (L : Nat) (f : String)
    (F : Vector UInt64 L → Vector UInt64 L) : Prop where
  distinct : ∀ m s g (e a : Vector UInt64 L),
    invoke prog (callWith prog (m + 2)) f ([GoValue.hptr 0 [], .hptr 1 []] ++ [])
      (canon s g [elementValue e, elementValue a])
    = .ok (some (.hptr 0 []), canon s g [elementValue (F a), elementValue a])
  ea : ∀ m s g (a : Vector UInt64 L),
    invoke prog (callWith prog (m + 2)) f ([GoValue.hptr 0 [], .hptr 0 []] ++ [])
      (canon s g [elementValue a])
    = .ok (some (.hptr 0 []), canon s g [elementValue (F a)])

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

theorem fuel_two {n : Nat} (h : ¬ n < 2) : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩

section frag

variable {prog : Program} {names : List String} (hp : FragProg prog names)
include hp

/-- A stub's answer from a canonical run: if the canonical run on the cells
    `vs` read at the roots `R` writes `newv` into cell 0, and the canonical
    arguments move to the real ones, then the stub's answer (the receiver
    written by `writeElem`, its pointer returned) is the real run. -/
theorem canon_sound {L : Nat} {f : String} (hf : names.contains f = true) (k : Nat) (st : State)
    (ce : Nat) (qe : List Step) (args : List GoValue) (newv : Vector UInt64 L) (st' : State)
    (hw : writeElem st ce qe newv = some st')
    (R : List (Nat × List Step)) (vs : List (Vector UInt64 L)) (cargs : List GoValue)
    (cells' : List GoValue) (hR0 : nth? R 0 = some (ce, qe))
    (hd : pwDisj (R.map fun r => .idx r.1 :: r.2) = true) (hlen : vs.length = R.length)
    (hr : readsAll L st R vs)
    (hset : setNth? (vs.map elementValue) 0 (elementValue newv) = some cells')
    (hk : invoke prog (callWith prog k) f cargs
      (canon st.store st.globals (vs.map elementValue)) =
        .ok (some (.hptr 0 []), canon st.store st.globals cells'))
    (hargs : cargs.map (mapV ⟨st.frames.length, R⟩) = args) :
    Except.ok (some (.hptr ce qe), st') = invoke prog (callWith prog k) f args st := by
  obtain ⟨h, hw', hinv⟩ := sound_of_canon hp k st f hf R vs cargs newv ce qe hR0 hd hlen
    (readsAll_read st R vs hr) cells' hset hk
  rw [hw] at hw'; cases hw'
  rw [← hargs, hinv]

/-- A method of two operands, answered by its stub, is its run. -/
theorem bin_sound {L : Nat} {f : String} {F : Vector UInt64 L → Vector UInt64 L → Vector UInt64 L}
    {extra : List GoValue} (hf : names.contains f = true) (K : BinCanon prog L f F extra)
    (hx : ∀ ρ : Reloc, extra.map (mapV ρ) = extra) (m : Nat) (st : State) (ce ca cb : Nat)
    (qe qa qb : List Step) (e a b : Vector UInt64 L) (st' : State)
    (hok : rootsOk [(ce, qe), (ca, qa), (cb, qb)] = true)
    (he : readElem L st ce qe = some e) (ha : readElem L st ca qa = some a)
    (hb : readElem L st cb qb = some b) (hw : writeElem st ce qe (F a b) = some st') :
    Except.ok (some (.hptr ce qe), st') =
      invoke prog (callWith prog (m + 2)) f
        ([.hptr ce qe, .hptr ca qa, .hptr cb qb] ++ extra) st := by
  have fin := canon_sound hp hf (m + 2) st ce qe
    ([.hptr ce qe, .hptr ca qa, .hptr cb qb] ++ extra) (F a b) st' hw
  obtain ⟨h01, h02, h12⟩ := rootsOk3 hok
  by_cases e01 : (ce, qe) = (ca, qa) <;> by_cases e02 : (ce, qe) = (cb, qb) <;>
    by_cases e12 : (ca, qa) = (cb, qb)
  · -- all three the same
    simp only [Prod.mk.injEq] at e01 e02; obtain ⟨rfl, rfl⟩ := e01; obtain ⟨rfl, rfl⟩ := e02
    rw [he] at ha hb; cases ha; cases hb
    exact fin [(ce, qe)] [e] ([.hptr 0 [], .hptr 0 [], .hptr 0 []] ++ extra) _ rfl
      (by simp [pwDisj]) rfl ⟨he, trivial⟩ rfl (K.all m st.store st.globals e)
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
theorem un_sound {L : Nat} {f : String} {F : Vector UInt64 L → Vector UInt64 L}
    (hf : names.contains f = true) (K : UnCanon prog L f F)
    (m : Nat) (st : State) (ce ca : Nat) (qe qa : List Step) (e a : Vector UInt64 L) (st' : State)
    (hok : rootsOk [(ce, qe), (ca, qa)] = true)
    (he : readElem L st ce qe = some e) (ha : readElem L st ca qa = some a)
    (hw : writeElem st ce qe (F a) = some st') :
    Except.ok (some (.hptr ce qe), st') =
      invoke prog (callWith prog (m + 2)) f [.hptr ce qe, .hptr ca qa] st := by
  have fin := canon_sound hp hf (m + 2) st ce qe [.hptr ce qe, .hptr ca qa] (F a) st' hw
  by_cases e01 : (ce, qe) = (ca, qa)
  · simp only [Prod.mk.injEq] at e01; obtain ⟨rfl, rfl⟩ := e01
    rw [he] at ha; cases ha
    exact fin [(ce, qe)] [e] ([.hptr 0 [], .hptr 0 []] ++ []) _ rfl (by simp [pwDisj]) rfl
      ⟨he, trivial⟩ rfl (K.ea m st.store st.globals e) (by simp [mapV, Reloc.cell, nth?])
  · have d01 := (rootsOk2 hok).resolve_left e01
    exact fin [(ce, qe), (ca, qa)] [e, a] ([.hptr 0 [], .hptr 1 []] ++ []) _ rfl
      (by simp [pwDisj, d01]) rfl ⟨he, ha, trivial⟩ rfl (K.distinct m st.store st.globals e a)
      (by simp [mapV, Reloc.cell, nth?])

end frag

/-- The stub's answer, taken apart: fuel `m + 2`, pointer arguments to
    Elements read as `e`, `a`, `b`, and the state written. -/
theorem stub3_parts {L : Nat} {r : Except GoPanic (Option GoValue × State)}
    {ce : Nat} {qe : List Step} {st : State} {ga gb : Option (Vector UInt64 L)}
    {F : Vector UInt64 L → Vector UInt64 L → Vector UInt64 L}
    (h : (do
        let _ ← readElem L st ce qe
        let a ← ga
        let b ← gb
        let st' ← writeElem st ce qe (F a b)
        some (Except.ok (some (GoValue.hptr ce qe), st'))) = some r) :
    ∃ e a b st', readElem L st ce qe = some e ∧ ga = some a ∧ gb = some b ∧
      writeElem st ce qe (F a b) = some st' ∧ r = .ok (some (.hptr ce qe), st') := by
  simp only [Option.bind_eq_bind] at h
  obtain ⟨e, he, h⟩ := bind_some_inv h
  obtain ⟨a, ha, h⟩ := bind_some_inv h
  obtain ⟨b, hb, h⟩ := bind_some_inv h
  obtain ⟨st', hw, h⟩ := bind_some_inv h
  simp only [Option.some.injEq] at h
  exact ⟨e, a, b, st', he, ha, hb, hw, h.symm⟩

theorem stub2_parts {L : Nat} {r : Except GoPanic (Option GoValue × State)}
    {ce : Nat} {qe : List Step} {st : State} {ga : Option (Vector UInt64 L)}
    {F : Vector UInt64 L → Vector UInt64 L}
    (h : (do
        let _ ← readElem L st ce qe
        let a ← ga
        let st' ← writeElem st ce qe (F a)
        some (Except.ok (some (GoValue.hptr ce qe), st'))) = some r) :
    ∃ e a st', readElem L st ce qe = some e ∧ ga = some a ∧
      writeElem st ce qe (F a) = some st' ∧ r = .ok (some (.hptr ce qe), st') := by
  simp only [Option.bind_eq_bind] at h
  obtain ⟨e, he, h⟩ := bind_some_inv h
  obtain ⟨a, ha, h⟩ := bind_some_inv h
  obtain ⟨st', hw, h⟩ := bind_some_inv h
  simp only [Option.some.injEq] at h
  exact ⟨e, a, st', he, ha, hw, h.symm⟩

section frag

variable {prog : Program} {names : List String} (hp : FragProg prog names)
include hp

theorem stub3_sound {L : Nat} {f : String} {F : Vector UInt64 L → Vector UInt64 L → Vector UInt64 L}
    (hf : names.contains f = true) (K : BinCanon prog L f F []) (n : Nat) (args : List GoValue)
    (st : State) r (h : stub3 L F n args st = some r) :
    r = invoke prog (callWith prog n) f args st := by
  unfold stub3 at h
  split at h
  · cases h
  · obtain ⟨m, rfl⟩ := fuel_two (by assumption)
    split at h
    next ce qe ca qa cb qb =>
      split at h
      next hok =>
        obtain ⟨e, a, b, st', he, ha, hb, hw, rfl⟩ := stub3_parts h
        simpa using bin_sound hp hf K (fun _ => rfl) m st ce ca cb qe qa qb e a b st' hok he ha hb hw
      next => cases h
    next => cases h

theorem stub2_sound {L : Nat} {f : String} {F : Vector UInt64 L → Vector UInt64 L}
    (hf : names.contains f = true) (K : UnCanon prog L f F)
    (n : Nat) (args : List GoValue) (st : State) r (h : stub2 L F n args st = some r) :
    r = invoke prog (callWith prog n) f args st := by
  unfold stub2 at h
  split at h
  · cases h
  · obtain ⟨m, rfl⟩ := fuel_two (by assumption)
    split at h
    next ce qe ca qa =>
      split at h
      next hok =>
        obtain ⟨e, a, st', he, ha, hw, rfl⟩ := stub2_parts h
        exact un_sound hp hf K m st ce ca qe qa e a st' hok he ha hw
      next => cases h
    next => cases h

theorem stubSelect_sound {L : Nat} {f : String} (hf : names.contains f = true)
    (K : ∀ c : Int64, c.toUInt64.toNat ≤ 1 →
      BinCanon prog L f (fun a b => modSelect c.toUInt64 b a) [.i64 c])
    (n : Nat) (args : List GoValue) (st : State) r
    (h : stubSelect L n args st = some r) :
    r = invoke prog (callWith prog n) f args st := by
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
        exact bin_sound hp hf (K c hcond.2) (fun _ => rfl) m st cv ca cb qv qa qb
          e a b st' hcond.1 he ha hb hw
      next => cases h
    next => cases h

/-- **The five stubs of a curve are sound**, given its canonical runs: the
    stub list keyed by the five method names `fM`, `fQ`, `fA`, `fS`, `fSel`
    (each a fragment name) answers only with the body's outcome. -/
theorem elemStubs_sound {L : Nat} {p : Vector UInt64 L} {m' : UInt64}
    {fM fQ fA fS fSel : String}
    (hM : names.contains fM = true) (hQ : names.contains fQ = true)
    (hA : names.contains fA = true) (hS : names.contains fS = true)
    (hSel : names.contains fSel = true)
    (KM : BinCanon prog L fM (montMul p m') []) (KQ : UnCanon prog L fQ (montSquare p m'))
    (KA : BinCanon prog L fA (modAdd p) []) (KS : BinCanon prog L fS (modSub p) [])
    (KSel : ∀ c : Int64, c.toUInt64.toNat ≤ 1 →
      BinCanon prog L fSel (fun a b => modSelect c.toUInt64 b a) [.i64 c]) :
    StubSound prog
      [ (fM, elemStub p m' .mul), (fQ, elemStub p m' .square), (fA, elemStub p m' .add)
      , (fS, elemStub p m' .sub), (fSel, elemStub p m' .select) ] := by
  intro f s hs n args st r h
  simp only [List.lookup] at hs
  split at hs
  · next hf => cases hs; cases (beq_iff_eq.mp hf); exact stub3_sound hp hM KM n args st r h
  split at hs
  · next hf => cases hs; cases (beq_iff_eq.mp hf); exact stub2_sound hp hQ KQ n args st r h
  split at hs
  · next hf => cases hs; cases (beq_iff_eq.mp hf); exact stub3_sound hp hA KA n args st r h
  split at hs
  · next hf => cases hs; cases (beq_iff_eq.mp hf); exact stub3_sound hp hS KS n args st r h
  split at hs
  · next hf => cases hs; cases (beq_iff_eq.mp hf); exact stubSelect_sound hp hSel KSel n args st r h
  cases hs

/-- `StubSound` carries from the field program to any program that gives each
    fragment name the same function, for stubs keyed by fragment names. -/
theorem stubSound_transfer {prog' : Program} {stubs : List (String × Stub)}
    (hs : StubSound prog stubs)
    (hkeys : ∀ f s, stubs.lookup f = some s → names.contains f = true)
    (hl : ∀ f, names.contains f = true → prog.lookup f = prog'.lookup f) :
    StubSound prog' stubs := by
  intro f s hfs n args st r h
  rw [hs f s hfs n args st r h]
  have := callWith_congr hp hl (n + 1) f (hkeys f s hfs)
  exact congrFun (congrFun this args) st

end frag

/-- The keys of a curve's five stubs are fragment names. -/
theorem elemStubs_keys {names : List String} {L : Nat} {p : Vector UInt64 L} {m' : UInt64}
    {fM fQ fA fS fSel : String}
    (hM : names.contains fM = true) (hQ : names.contains fQ = true)
    (hA : names.contains fA = true) (hS : names.contains fS = true)
    (hSel : names.contains fSel = true) :
    ∀ f s, List.lookup f
      [ (fM, elemStub p m' .mul), (fQ, elemStub p m' .square), (fA, elemStub p m' .add)
      , (fS, elemStub p m' .sub), (fSel, elemStub p m' .select) ] = some s →
      names.contains f = true := by
  intro f s hs
  simp only [List.lookup] at hs
  split at hs
  · next hf => cases (beq_iff_eq.mp hf); exact hM
  split at hs
  · next hf => cases (beq_iff_eq.mp hf); exact hQ
  split at hs
  · next hf => cases (beq_iff_eq.mp hf); exact hA
  split at hs
  · next hf => cases (beq_iff_eq.mp hf); exact hS
  split at hs
  · next hf => cases (beq_iff_eq.mp hf); exact hSel
  cases hs

end Go.Gate.ElemAny
