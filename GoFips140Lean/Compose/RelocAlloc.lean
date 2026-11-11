/-
  Compose/RelocAlloc.lean — relocation of runs that allocate heap cells and
  read a package variable.

  Compose/Reloc.lean carries a run of the fiat field code from a small
  canonical state to any real state. The nistec point code does two more
  things: it makes new heap cells (`new(E)`), and it reads one package
  variable, the pointer to the curve constant b (`_pNNNB`). This file extends
  the relocation to such runs.

  * Fresh cells. The canonical state starts with `n` cells; a cell made
    during the run, canonical cell `n + k`, lands at real cell `base + k`,
    where `base` is the real heap's length at the call. A `RelocA` is a
    `Reloc` whose roots list holds, after the `n` real roots, the roots
    `(base + k, [])` of the fresh cells, as many as the run makes
    (`RelocA.ofRoots`).
  * The heap. `RelA` relates the real heap to the canonical one: it is the
    starting heap `H0` with the first `n` canonical cells, moved, put at
    their roots, followed by the fresh canonical cells, moved.
  * Package variables. The canonical package variables are the real ones
    `G` with one binding in front, `bname` to the canonical b cell, whose
    root is a whole real cell; the real variables bind `bname` to that
    cell. Programs in the fragment read no other package variable
    (`fragPtA` admits `global x` only for `x = bname`).
  * Forms. `fragPt` is `fragS` (Compose/Reloc.lean) plus `x := new(T)`,
    `x := bname`, and `callTo` whose result goes to a local or is
    discarded, with arguments that may also be `new(T)` or `bname`. Every
    call is to a function named in a list, and `fragPtProg` checks every
    named function is in the program with a body in the fragment.

  The field forms are carried over by the relation-generic lemmas of
  Compose/Reloc.lean (`evalExpr_simG`, `evalStmt_simG`), through `RelA.ops`.
  The new proofs cover reads and writes of fresh cells, allocation, the
  package variable, and `callTo`. A run's heap only grows (`evalStmt_mono`),
  which keeps every intermediate canonical state within the roots list when
  the final one is.
-/
import GoFips140Lean.Compose.Reloc

set_option autoImplicit false

namespace Go.Compose

open Go

/-! ## Lists -/

theorem nth?_take {α : Type} : ∀ (l : List α) (n i : Nat), i < n → nth? (l.take n) i = nth? l i
  | [], _, _, _ => by simp [nth?]
  | _ :: _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: l, n + 1, i + 1, h => by
      simp only [List.take_succ_cons, nth?]; exact nth?_take l n i (by omega)

theorem nth?_drop {α : Type} : ∀ (l : List α) (n j : Nat), nth? (l.drop n) j = nth? l (n + j)
  | l, 0, j => by simp
  | [], _ + 1, j => by simp [nth?]
  | _ :: l, n + 1, j => by
      rw [List.drop_succ_cons, nth?_drop l n j, show n + 1 + j = (n + j) + 1 by omega]; rfl

theorem nth?_append_left {α : Type} : ∀ (A C : List α) (i : Nat), i < A.length →
    nth? (A ++ C) i = nth? A i
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => rfl
  | _ :: A, C, i + 1, h => by
      simp only [List.cons_append, nth?]; exact nth?_append_left A C i (by simp at h; omega)

theorem setNth?_append_left {α : Type} (C : List α) : ∀ (A : List α) (i : Nat) (b : α) (A' : List α),
    setNth? A i b = some A' → setNth? (A ++ C) i b = some (A' ++ C)
  | [], i, _, _, h => by cases i <;> simp [setNth?] at h
  | _ :: _, 0, _, _, h => by simp only [setNth?, Option.some.injEq] at h; subst h; rfl
  | a :: A, i + 1, b, A', h => by
      cases h2 : setNth? A i b with
      | none => simp [setNth?, h2] at h
      | some t =>
        simp only [setNth?, h2, Option.map_some, Option.some.injEq] at h; subst h
        simp [setNth?, setNth?_append_left C A i b t h2]

theorem setNth?_take {α : Type} : ∀ (l : List α) (i n : Nat) (b : α) (l' : List α),
    setNth? l i b = some l' → i < n → setNth? (l.take n) i b = some (l'.take n)
  | [], i, _, _, _, h, _ => by cases i <;> simp [setNth?] at h
  | _ :: _, _, 0, _, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | _ :: _, 0, _ + 1, _, _, h, _ => by
      simp only [setNth?, Option.some.injEq] at h; subst h; simp [setNth?]
  | a :: l, i + 1, n + 1, b, l', h, hn => by
      cases h2 : setNth? l i b with
      | none => simp [setNth?, h2] at h
      | some t =>
        simp only [setNth?, h2, Option.map_some, Option.some.injEq] at h; subst h
        simp [setNth?, setNth?_take l i n b t h2 (by omega)]

theorem setNth?_drop_lt {α : Type} : ∀ (l : List α) (i n : Nat) (b : α) (l' : List α),
    setNth? l i b = some l' → i < n → l'.drop n = l.drop n
  | [], i, _, _, _, h, _ => by cases i <;> simp [setNth?] at h
  | _ :: _, _, 0, _, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | _ :: _, 0, _ + 1, _, _, h, _ => by
      simp only [setNth?, Option.some.injEq] at h; subst h; simp
  | a :: l, i + 1, n + 1, b, l', h, hn => by
      cases h2 : setNth? l i b with
      | none => simp [setNth?, h2] at h
      | some t =>
        simp only [setNth?, h2, Option.map_some, Option.some.injEq] at h; subst h
        simp [setNth?_drop_lt l i n b t h2 (by omega)]

theorem setNth?_take_ge {α : Type} : ∀ (l : List α) (i n : Nat) (b : α) (l' : List α),
    setNth? l i b = some l' → n ≤ i → l'.take n = l.take n
  | _, _, 0, _, _, _, _ => by simp
  | [], i, _ + 1, _, _, h, _ => by cases i <;> simp [setNth?] at h
  | _ :: _, 0, _ + 1, _, _, _, hn => by omega
  | a :: l, i + 1, n + 1, b, l', h, hn => by
      cases h2 : setNth? l i b with
      | none => simp [setNth?, h2] at h
      | some t =>
        simp only [setNth?, h2, Option.map_some, Option.some.injEq] at h; subst h
        simp [setNth?_take_ge l i n b t h2 (by omega)]

theorem setNth?_drop {α : Type} : ∀ (l : List α) (n j : Nat) (b : α) (l' : List α),
    setNth? l (n + j) b = some l' → setNth? (l.drop n) j b = some (l'.drop n)
  | _, 0, _, _, _, h => by simpa using h
  | [], n + 1, j, _, _, h => by
      rw [show n + 1 + j = (n + j) + 1 by omega] at h; simp [setNth?] at h
  | a :: l, n + 1, j, b, l', h => by
      rw [show n + 1 + j = (n + j) + 1 by omega] at h
      cases h2 : setNth? l (n + j) b with
      | none => simp [setNth?, h2] at h
      | some t =>
        simp only [setNth?, h2, Option.map_some, Option.some.injEq] at h; subst h
        simpa using setNth?_drop l n j b t h2

theorem mapVs_eq_map (ρ : Reloc) : ∀ (es : List GoValue), mapVs ρ es = es.map (mapV ρ)
  | [] => rfl
  | v :: vs => by simp [mapVs, mapVs_eq_map ρ vs]

/-! ## Changes inside an array -/

theorem modP_arr_idx {es : List GoValue} {i : Nat} {q : List Step} {f : GoValue → Option GoValue}
    {v' : GoValue} (h : modP (.arr es) (.idx i :: q) f = some v') :
    ∃ es', v' = .arr es' ∧ es'.length = es.length := by
  rcases modP_cons h with ⟨_, _, _, _, es', h0, _, _, _, hs, rfl⟩ | ⟨_, _, _, _, _, h0, _⟩
  · cases h0; exact ⟨es', rfl, setNth?_length _ _ _ _ hs⟩
  · cases h0

/-- A change in the first part of an array is the change made there, with
    the rest kept. -/
theorem modP_arr_append {A A' : List GoValue} (C : List GoValue) {i : Nat} {q : List Step}
    {f : GoValue → Option GoValue} (h : modP (.arr A) (.idx i :: q) f = some (.arr A')) :
    modP (.arr (A ++ C)) (.idx i :: q) f = some (.arr (A' ++ C)) := by
  rcases modP_cons h with ⟨_, _, x, _, _, h0, h1, hx, he, hs, h2⟩ | ⟨_, _, _, _, _, h0, _⟩
  · cases h0; cases h1; cases h2
    exact modP_arr_of (by rw [nth?_append_left _ _ _ (nth?_lt _ _ _ hx), hx]) he
      (setNth?_append_left C _ _ _ _ hs)
  · cases h0

/-- A change in the second part of an array is the change made there, with
    the first part kept. -/
theorem modP_arr_append_right (A : List GoValue) {C C' : List GoValue} {j : Nat} {q : List Step}
    {f : GoValue → Option GoValue} (h : modP (.arr C) (.idx j :: q) f = some (.arr C')) :
    modP (.arr (A ++ C)) (.idx (A.length + j) :: q) f = some (.arr (A ++ C')) := by
  rcases modP_cons h with ⟨_, _, x, e, C2, h0, h1, hx, he, hs, h2⟩ | ⟨_, _, _, _, _, h0, _⟩
  · cases h0; cases h1; cases h2
    refine modP_arr_of (by rw [nth?_append_right, hx]) he ?_
    rw [setNth?_append_right, hs]; rfl
  · cases h0

/-- Putting values at paths that each start with an index keeps an array an
    array of the same length. -/
theorem putAll_arr_length : ∀ (qs : List (List Step)) (cs es : List GoValue) (v' : GoValue),
    (∀ q ∈ qs, ∃ i r, q = .idx i :: r) → putAll (.arr es) qs cs = some v' →
    ∃ es', v' = .arr es' ∧ es'.length = es.length
  | [], [], es, v', _, h => by
      simp only [putAll, Option.some.injEq] at h; exact ⟨es, h.symm, rfl⟩
  | [], _ :: _, _, _, _, h => by simp [putAll] at h
  | _ :: _, [], _, _, _, h => by simp [putAll] at h
  | q :: qs, c :: cs, es, v', hq, h => by
      obtain ⟨v1, h1, h2⟩ := putAll_cons h
      obtain ⟨i, r, rfl⟩ := hq q List.mem_cons_self
      obtain ⟨es1, rfl, hl1⟩ := modP_arr_idx h1
      obtain ⟨es', rfl, hl'⟩ :=
        putAll_arr_length qs cs es1 v' (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) h2
      exact ⟨es', rfl, by rw [hl', hl1]⟩

theorem Reloc.paths_take_idx (ρ : Reloc) (n : Nat) :
    ∀ q ∈ ρ.paths.take n, ∃ i r, q = .idx i :: r := by
  intro q hq
  have hq' := List.mem_of_mem_take hq
  simp only [Reloc.paths, List.mem_map] at hq'
  obtain ⟨⟨c, p⟩, _, rfl⟩ := hq'
  exact ⟨c, p, rfl⟩

/-! ## Zero values -/

mutual
/-- A zero value holds no pointer, so moving it changes nothing. -/
theorem mapV_zeroVal (ρ : Reloc) : ∀ (t : GoType) (v : GoValue), zeroVal t = some v → mapV ρ v = v
  | .byte, v, h | .uint8, v, h | .uint32, v, h | .uint64, v, h | .int8, v, h | .int32, v, h
  | .int64, v, h | .int, v, h | .error, v, h | .bool, v, h | .uint16, v, h => by
      simp only [zeroVal, Option.some.injEq] at h; subst h; rfl
  | .slice _, v, h | .ptr _, v, h => by simp [zeroVal] at h
  | .array n t, v, h => by
      simp only [zeroVal] at h
      cases hz : zeroVal t with
      | none => simp [hz] at h
      | some z =>
        simp only [hz, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h; subst h
        simp only [mapV, mapVs_eq_map, List.map_replicate, mapV_zeroVal ρ t z hz]
  | .strct fs, v, h => by
      simp only [zeroVal] at h
      cases hz : zeroFields fs with
      | none => simp [hz] at h
      | some zs =>
        simp only [hz, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h; subst h
        simp only [mapV, mapFs_zeroFields ρ fs zs hz]
theorem mapFs_zeroFields (ρ : Reloc) : ∀ (fs : List (String × GoType)) (vs : List (String × GoValue)),
    zeroFields fs = some vs → mapFs ρ vs = vs
  | [], vs, h => by simp only [zeroFields, Option.some.injEq] at h; subst h; rfl
  | (_, t) :: rest, vs, h => by
      simp only [zeroFields] at h
      cases hz : zeroVal t with
      | none => simp [hz] at h
      | some z =>
        cases hr : zeroFields rest with
        | none => simp [hz, hr] at h
        | some zs =>
          simp only [hz, hr, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h; subst h
          simp only [mapFs, mapV_zeroVal ρ t z hz, mapFs_zeroFields ρ rest zs hr]
end

/-! ## Relocation with fresh cells -/

/-- A relocation for runs that make heap cells: canonical cells `0 … n-1` are
    the real roots, and canonical cell `n + k`, made during the run, is real
    cell `base + k`. The roots list holds the fresh cells' roots after the
    first `n`, as many as the run makes. -/
structure RelocA extends Reloc where
  n : Nat
  base : Nat

/-- The roots of `K` fresh cells, at real cells `base`, `base + 1`, … -/
def freshRoots (base : Nat) : Nat → List (Nat × List Step)
  | 0 => []
  | K + 1 => (base, []) :: freshRoots (base + 1) K

theorem freshRoots_length (base : Nat) : ∀ K, (freshRoots base K).length = K
  | 0 => rfl
  | K + 1 => by simp [freshRoots, freshRoots_length (base + 1) K]

theorem nth?_freshRoots : ∀ (base K k : Nat), k < K → nth? (freshRoots base K) k = some (base + k, [])
  | _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | _, _ + 1, 0, _ => rfl
  | base, K + 1, k + 1, h => by
      simp only [freshRoots, nth?]
      rw [nth?_freshRoots (base + 1) K k (by omega), show base + 1 + k = base + (k + 1) by omega]

/-- The relocation with real roots `roots`, frame shift `shift`, and `K`
    fresh cells from real cell `base` on. -/
def RelocA.ofRoots (shift : Nat) (roots : List (Nat × List Step)) (base K : Nat) : RelocA where
  shift := shift
  roots := roots ++ freshRoots base K
  n := roots.length
  base := base

theorem RelocA.ofRoots_fresh (shift : Nat) (roots : List (Nat × List Step)) (base K : Nat) (k : Nat)
    (h : (RelocA.ofRoots shift roots base K).n + k < (RelocA.ofRoots shift roots base K).roots.length) :
    nth? (RelocA.ofRoots shift roots base K).roots ((RelocA.ofRoots shift roots base K).n + k) =
      some ((RelocA.ofRoots shift roots base K).base + k, []) := by
  simp only [RelocA.ofRoots, List.length_append, freshRoots_length] at h ⊢
  rw [nth?_append_right, nth?_freshRoots base K k (by omega)]

/-! ## The relation -/

/-- `sr` is `sc` moved by `ρ`, over the frames `B` below the call, the
    starting heap `H0` and the real package variables `G`: the environment
    and frames as in `Rel`; the canonical heap has at least the `n` root
    cells and fits the roots list, whose entries from `n` on are the fresh
    cells' roots from `base = H0.length` on; the real heap is `H0` with the
    first `n` canonical cells, moved, put at their (pairwise disjoint)
    roots, followed by the other canonical cells, moved; the store is the
    same; the real package variables are `G`, and the canonical ones are `G`
    with `bname` bound in front to a canonical cell whose root is the whole
    real cell `G` binds `bname` to. -/
structure RelA (ρ : RelocA) (bname : String) (B : List (List (String × GoValue)))
    (H0 : List GoValue) (G : List (String × Nat)) (sc sr : State) : Prop where
  env : sr.env = mapFs ρ.toReloc sc.env
  frames : ∃ rest, sc.frames = [] :: rest ∧ sr.frames = B ++ rest.map (mapFs ρ.toReloc)
  blen : B.length = ρ.shift + 1
  nle : ρ.n ≤ sc.heap.length
  cap : sc.heap.length ≤ ρ.roots.length
  fresh : ∀ k, ρ.n + k < ρ.roots.length → nth? ρ.roots (ρ.n + k) = some (ρ.base + k, [])
  base : ρ.base = H0.length
  heap : ∃ Hp, putAll (.arr H0) (ρ.toReloc.paths.take ρ.n) (mapVs ρ.toReloc (sc.heap.take ρ.n)) =
      some (.arr Hp) ∧ sr.heap = Hp ++ mapVs ρ.toReloc (sc.heap.drop ρ.n)
  disj : pwDisj (ρ.toReloc.paths.take ρ.n) = true
  store : sr.store = sc.store
  globals : sr.globals = G
  bglob : ∃ cb cr, sc.globals = (bname, cb) :: G ∧ nth? ρ.roots cb = some (cr, []) ∧
    G.lookup bname = some cr

variable {ρ : RelocA} {bname : String} {B : List (List (String × GoValue))} {H0 : List GoValue}
  {G : List (String × Nat)}

theorem RelA.heap' {sc sr : State} (hR : RelA ρ bname B H0 G sc sr) :
    ∃ Hp, putAll (.arr H0) (ρ.toReloc.paths.take ρ.n) (mapVs ρ.toReloc (sc.heap.take ρ.n)) =
      some (.arr Hp) ∧ sr.heap = Hp ++ mapVs ρ.toReloc (sc.heap.drop ρ.n) ∧ Hp.length = ρ.base := by
  obtain ⟨Hp, hput, hsr⟩ := hR.heap
  obtain ⟨es', he, hl⟩ := putAll_arr_length _ _ _ _ (Reloc.paths_take_idx ρ.toReloc ρ.n) hput
  cases he
  exact ⟨Hp, hput, hsr, by rw [hl, hR.base]⟩

theorem RelA.flen {sc sr : State} (hR : RelA ρ bname B H0 G sc sr) :
    sr.frames.length = sc.frames.length + ρ.shift := by
  obtain ⟨rest, hc, hr⟩ := hR.frames
  rw [hc, hr, List.length_append, hR.blen, List.length_map, List.length_cons]; omega

theorem RelA.frameEnv {sc sr : State} (hR : RelA ρ bname B H0 G sc sr) {k : Nat}
    {env : List (String × GoValue)} {x : String} {w : GoValue}
    (h : frameEnv sc k = some env) (hx : env.lookup x = some w) :
    frameEnv sr (k + ρ.shift) = some (mapFs ρ.toReloc env) := by
  obtain ⟨rest, hc, hr⟩ := hR.frames
  have hl := hR.flen
  unfold Go.frameEnv at h ⊢
  by_cases hk : k = sc.frames.length
  · rw [if_pos hk] at h; cases h
    rw [if_pos (by omega), hR.env]
  · rw [if_neg hk] at h
    rw [if_neg (by omega)]
    rw [hc] at h
    cases k with
    | zero => simp only [nth?, Option.some.injEq] at h; subst h; simp [List.lookup] at hx
    | succ j =>
      simp only [nth?] at h
      rw [hr, show j + 1 + ρ.shift = B.length + j by rw [hR.blen]; omega, nth?_append_right,
        nth?_map, h]
      rfl

/-- Where a canonical heap cell lands: a root cell at its root, a fresh cell
    at the whole real cell after the starting heap. -/
theorem RelA.cell {sc sr : State} (hR : RelA ρ bname B H0 G sc sr) {i : Nat} {c : GoValue}
    (hc : nth? sc.heap i = some c) :
    ∃ Hp, sr.heap = Hp ++ mapVs ρ.toReloc (sc.heap.drop ρ.n) ∧ Hp.length = ρ.base ∧
      putAll (.arr H0) (ρ.toReloc.paths.take ρ.n) (mapVs ρ.toReloc (sc.heap.take ρ.n)) = some (.arr Hp) ∧
      ((i < ρ.n ∧ ∃ c' q, nth? ρ.roots i = some (c', q) ∧
          readPath (.arr Hp) (.idx c' :: q) = some (mapV ρ.toReloc c)) ∨
       (ρ.n ≤ i ∧ nth? ρ.roots i = some (ρ.base + (i - ρ.n), []))) := by
  obtain ⟨Hp, hput, hsr, hlen⟩ := hR.heap'
  have hi := nth?_lt _ _ _ hc
  have hcap := hR.cap
  refine ⟨Hp, hsr, hlen, hput, ?_⟩
  by_cases hin : i < ρ.n
  · obtain ⟨⟨c', q⟩, hr⟩ := nth?_of_lt ρ.roots i (by omega)
    refine Or.inl ⟨hin, c', q, hr, ?_⟩
    exact putAll_read _ _ _ _ i _ _ hR.disj hput
      (by rw [nth?_take _ _ _ hin]; simp [Reloc.paths, nth?_map, hr])
      (by rw [nth?_mapVs, nth?_take _ _ _ hin, hc]; rfl)
  · refine Or.inr ⟨by omega, ?_⟩
    have := hR.fresh (i - ρ.n) (by omega)
    rwa [show ρ.n + (i - ρ.n) = i by omega] at this

theorem readLoc_simA {sc sr : State} (hR : RelA ρ bname B H0 G sc sr) :
    ∀ (l : Loc) (v : GoValue), readLoc sc l = some v →
      readLoc sr (ρ.toReloc.loc l) = some (mapV ρ.toReloc v)
  | .frame ⟨k, x, p⟩, v, h => by
      simp only [readLoc, readPtr] at h ⊢
      cases he : Go.frameEnv sc k with
      | none => simp [he] at h
      | some env =>
        cases hw : env.lookup x with
        | none => simp [he, hw] at h
        | some w =>
          simp [he, hw] at h
          simp [Reloc.loc, hR.frameEnv he hw, lookup_mapFs, hw, readPath_mapV, h]
  | .heap i p, v, h => by
      simp only [readLoc] at h
      cases hc : nth? sc.heap i with
      | none => simp [hc] at h
      | some c =>
        simp [hc] at h
        obtain ⟨Hp, hsr, hlen, _, hroot | ⟨hin, hfr⟩⟩ := hR.cell hc
        · obtain ⟨_, c', q, hr, hread⟩ := hroot
          rw [readPath_arr] at hread
          cases hy : nth? Hp c' with
          | none => simp [hy] at hread
          | some y =>
            simp only [hy, Option.bind_some] at hread
            have hloc : ρ.toReloc.loc (.heap i p) = .heap c' (q ++ p) := by
              simp [Reloc.loc, Reloc.cell, hr]
            rw [hloc]
            simp only [readLoc, hsr, nth?_append_left Hp _ c' (nth?_lt _ _ _ hy), hy,
              Option.bind_eq_bind, Option.bind_some]
            rw [readPath_append, hread]; simp [readPath_mapV, h]
        · have hloc : ρ.toReloc.loc (.heap i p) = .heap (ρ.base + (i - ρ.n)) p := by
            simp [Reloc.loc, Reloc.cell, hfr]
          rw [hloc]
          have hD : nth? (sc.heap.drop ρ.n) (i - ρ.n) = some c := by
            rw [nth?_drop, show ρ.n + (i - ρ.n) = i by omega, hc]
          simp only [readLoc, hsr, ← hlen, nth?_append_right, nth?_mapVs, hD, Option.map_some,
            Option.bind_eq_bind, Option.bind_some]
          simp [readPath_mapV, h]

theorem writeLoc_simA {sc sr : State} (hR : RelA ρ bname B H0 G sc sr) :
    ∀ (l : Loc) (v : GoValue) (sc' : State), writeLoc sc l v = some sc' →
      ∃ sr', writeLoc sr (ρ.toReloc.loc l) (mapV ρ.toReloc v) = some sr' ∧
        RelA ρ bname B H0 G sc' sr'
  | .frame ⟨k, x, p⟩, v, sc', h => by
      obtain ⟨rest, hc, hr⟩ := hR.frames
      have hl := hR.flen
      simp only [writeLoc, writePtr] at h
      simp only [Reloc.loc, writeLoc, writePtr]
      by_cases hk : k = sc.frames.length
      · rw [if_pos hk] at h
        rw [if_pos (by omega), hR.env, updVar_mapFs]
        cases he : updVar sc.env x (fun w => writePath w p v) with
        | none => simp [he] at h
        | some env' =>
          simp [he] at h; subst h
          exact ⟨_, rfl, { hR with env := rfl }⟩
      · rw [if_neg hk] at h
        rw [if_neg (by omega)]
        rw [hc] at h
        cases k with
        | zero =>
          simp only [nth?, Option.bind_some] at h
          simp [updVar] at h
        | succ j =>
          simp only [nth?] at h
          cases hf : nth? rest j with
          | none => simp [hf] at h
          | some fr =>
            cases hu : updVar fr x (fun w => writePath w p v) with
            | none => simp [hf, hu] at h
            | some fr' =>
              cases hs : setNth? rest j fr' with
              | none => simp [hf, hu, hs, setNth?] at h
              | some rest' =>
                simp [hf, hu, hs, setNth?] at h; subst h
                have hb : j + 1 + ρ.shift = B.length + j := by rw [hR.blen]; omega
                refine ⟨{ sr with frames := B ++ rest'.map (mapFs ρ.toReloc) }, ?_, ?_⟩
                · rw [hr, hb, nth?_append_right, nth?_map, hf]
                  simp [updVar_mapFs, hu, setNth?_append_right, setNth?_map, hs]
                · exact { hR with frames := ⟨rest', rfl, rfl⟩ }
  | .heap i p, v, sc', h => by
      rw [writeLoc_heap] at h
      cases hc : nth? sc.heap i with
      | none => simp [writePath, hc] at h
      | some c =>
        cases hw : writePath c p v with
        | none => simp [writePath, hc, hw] at h
        | some w =>
          cases hs : setNth? sc.heap i w with
          | none => simp [writePath, hc, hw, hs] at h
          | some heap' =>
            simp [writePath, hc, hw, hs] at h; subst h
            have hl' : heap'.length = sc.heap.length := setNth?_length _ _ _ _ hs
            obtain ⟨Hp, hsr, hlen, hput, hroot | ⟨hin, hfr⟩⟩ := hR.cell hc
            · obtain ⟨hin, c', q, hr, _⟩ := hroot
              have hloc : ρ.toReloc.loc (.heap i p) = .heap c' (q ++ p) := by
                simp [Reloc.loc, Reloc.cell, hr]
              rw [hloc, writeLoc_heap]
              have hg : writePath (mapV ρ.toReloc c) p (mapV ρ.toReloc v) = some (mapV ρ.toReloc w) := by
                rw [writePath_mapV, hw]; rfl
              obtain ⟨v'', cs', hm, hcs, hput'⟩ :=
                putAll_mod (ρ.toReloc.paths.take ρ.n) (mapVs ρ.toReloc (sc.heap.take ρ.n)) (.arr H0)
                  (.arr Hp) i (.idx c' :: q) (mapV ρ.toReloc c) (mapV ρ.toReloc w)
                  (fun a => writePath a p (mapV ρ.toReloc v)) hR.disj hput
                  (by rw [nth?_take _ _ _ hin]; simp [Reloc.paths, nth?_map, hr])
                  (by rw [nth?_mapVs, nth?_take _ _ _ hin, hc]; rfl) hg
              rw [setNth?_mapVs, setNth?_take sc.heap i ρ.n w heap' hs hin] at hcs
              simp only [Option.map_some, Option.some.injEq] at hcs; subst hcs
              obtain ⟨Hp', rfl, _⟩ := modP_arr_idx hm
              have hwp : writePath (.arr Hp) (.idx c' :: (q ++ p)) (mapV ρ.toReloc v) = some (.arr Hp') := by
                rw [writePath_eq_modP, ← List.cons_append, modP_append, ← hm]
                congr 1; funext a; rw [writePath_eq_modP]
              have hwp' : writePath (.arr (Hp ++ mapVs ρ.toReloc (sc.heap.drop ρ.n)))
                  (.idx c' :: (q ++ p)) (mapV ρ.toReloc v) =
                  some (.arr (Hp' ++ mapVs ρ.toReloc (sc.heap.drop ρ.n))) := by
                rw [writePath_eq_modP] at hwp ⊢; exact modP_arr_append _ hwp
              refine ⟨{ sr with heap := Hp' ++ mapVs ρ.toReloc (heap'.drop ρ.n) }, ?_, ?_⟩
              · rw [hsr, hwp', setNth?_drop_lt sc.heap i ρ.n w heap' hs hin]; rfl
              · exact { hR with
                  nle := by show ρ.n ≤ heap'.length; rw [hl']; exact hR.nle
                  cap := by show heap'.length ≤ ρ.roots.length; rw [hl']; exact hR.cap
                  heap := ⟨Hp', hput', rfl⟩ }
            · have hloc : ρ.toReloc.loc (.heap i p) = .heap (ρ.base + (i - ρ.n)) p := by
                simp [Reloc.loc, Reloc.cell, hfr]
              rw [hloc, writeLoc_heap]
              have hj : ρ.n + (i - ρ.n) = i := by omega
              have hD : nth? (sc.heap.drop ρ.n) (i - ρ.n) = some c := by rw [nth?_drop, hj, hc]
              have hsD : setNth? (sc.heap.drop ρ.n) (i - ρ.n) w = some (heap'.drop ρ.n) :=
                setNth?_drop _ _ _ _ _ (by rw [hj]; exact hs)
              have hwD : writePath (.arr (sc.heap.drop ρ.n)) (.idx (i - ρ.n) :: p) v =
                  some (.arr (heap'.drop ρ.n)) := by
                simp [writePath, hD, hw, hsD]
              have hwT := writePath_mapV ρ.toReloc (.idx (i - ρ.n) :: p) (.arr (sc.heap.drop ρ.n)) v
              rw [hwD] at hwT
              simp only [mapV, Option.map_some] at hwT
              rw [writePath_eq_modP] at hwT
              have hwR := modP_arr_append_right Hp hwT
              rw [← writePath_eq_modP] at hwR
              refine ⟨{ sr with heap := Hp ++ mapVs ρ.toReloc (heap'.drop ρ.n) }, ?_, ?_⟩
              · rw [hsr, ← hlen, hwR]; rfl
              · have ht : heap'.take ρ.n = sc.heap.take ρ.n := setNth?_take_ge _ _ _ _ _ hs hin
                exact { hR with
                  nle := by show ρ.n ≤ heap'.length; rw [hl']; exact hR.nle
                  cap := by show heap'.length ≤ ρ.roots.length; rw [hl']; exact hR.cap
                  heap := ⟨Hp, by rw [ht]; exact hput, rfl⟩ }

/-- `RelA` has what the relation-generic simulation lemmas of
    Compose/Reloc.lean use. -/
theorem RelA.ops : RelOps ρ.toReloc (RelA ρ bname B H0 G) :=
  ⟨fun hR => hR.env, fun hR => hR.flen, fun hR => readLoc_simA hR, fun hR => writeLoc_simA hR,
    fun hR _ => { hR with env := rfl }⟩

/-! ## The fragment -/

/-- A whole right-hand side of the point code: `new(T)`, the package
    variable `bname`, or an expression of the field code (`fragE`, which is
    recursive and admits no `new` and no package variable inside). -/
def fragPtA (bname : String) (e : GoExpr) : Bool :=
  match e with
  | .newObj _ => true
  | .global x => x == bname
  | _ => fragE e

/-- The statements of the point code, calling only functions named in
    `names`: those of the field code (`fragS`), a definition from a whole
    right-hand side (`fragPtA`), and a call whose result goes to a local or
    is discarded, its arguments whole right-hand sides. -/
def fragPt (bname : String) (names : List String) (s : GoStmt) : Bool :=
  match s with
  | .define _ e => fragPtA bname e
  | .callTo none f args => names.contains f && args.all (fragPtA bname)
  | .callTo (some (.var _)) f args => names.contains f && args.all (fragPtA bname)
  | _ => fragS names s

theorem fragPtA_cases {e : GoExpr} (h : fragPtA bname e = true) :
    (∃ t, e = .newObj t) ∨ e = .global bname ∨ fragE e = true := by
  cases e <;> simp_all [fragPtA]

theorem fragPt_cases {names : List String} {s : GoStmt} (h : fragPt bname names s = true) :
    (∃ x e, s = .define x e ∧ fragPtA bname e = true) ∨
    (∃ lhs f args, s = .callTo lhs f args ∧ (lhs = none ∨ ∃ x, lhs = some (.var x)) ∧
      names.contains f = true ∧ args.all (fragPtA bname) = true) ∨
    fragS names s = true := by
  cases s
  case define x e => exact Or.inl ⟨x, e, rfl, h⟩
  case callTo lhs f args =>
    rcases lhs with _ | p
    · simp only [fragPt, Bool.and_eq_true] at h
      exact Or.inr (Or.inl ⟨none, f, args, rfl, Or.inl rfl, h⟩)
    · cases p
      case var x =>
        simp only [fragPt, Bool.and_eq_true] at h
        exact Or.inr (Or.inl ⟨_, f, args, rfl, Or.inr ⟨x, rfl⟩, h⟩)
      all_goals simp [fragPt, fragS] at h
  all_goals exact Or.inr (Or.inr h)

/-- The functions named in `names` are in `prog`, and each body is point
    code calling only functions named in `names`. Every function a call
    reaches is so named, so this covers every function reached. -/
def FragPtProg (prog : Program) (bname : String) (names : List String) : Prop :=
  ∀ f, names.contains f = true → ∃ fn, prog.lookup f = some fn ∧ fn.body.all (fragPt bname names) = true

/-- The decidable form of `FragPtProg`: false if a named function is missing
    from the program or its body is outside the fragment. -/
def fragPtProg (prog : Program) (bname : String) (names : List String) : Bool :=
  names.all fun f =>
    match prog.lookup f with
    | some fn => fn.body.all (fragPt bname names)
    | none => false

theorem FragPtProg.of_check {prog : Program} {names : List String}
    (h : fragPtProg prog bname names = true) : FragPtProg prog bname names := by
  intro f hf
  simp only [fragPtProg, List.all_eq_true] at h
  have := h f (by simpa using hf)
  cases hl : prog.lookup f with
  | none => simp [hl] at this
  | some fn => exact ⟨fn, rfl, by simpa [hl] using this⟩

/-! ## The heap only grows -/

/-- Each call of a function named in `names` leaves the heap at least as
    long as it was. -/
def CallsMono (names : List String) (cc : Calls) : Prop :=
  ∀ f, names.contains f = true → ∀ args st r st', cc f args st = .ok (r, st') →
    st.heap.length ≤ st'.heap.length

theorem writeLoc_hlen {st st' : State} {l : Loc} {v : GoValue} (h : writeLoc st l v = some st') :
    st'.heap.length = st.heap.length := by
  cases l with
  | frame p =>
    simp only [writeLoc, writePtr] at h
    split at h
    · cases hu : updVar st.env p.var (fun w => writePath w p.path v) <;> simp [hu] at h; subst h; rfl
    · cases hf : nth? st.frames p.frame with
      | none => simp [hf] at h
      | some fr =>
        cases hu : updVar fr p.var (fun w => writePath w p.path v) with
        | none => simp [hf, hu] at h
        | some fr' =>
          cases hs : setNth? st.frames p.frame fr' with
          | none => simp [hf, hu, hs] at h
          | some fs => simp [hf, hu, hs] at h; subst h; rfl
  | heap c path =>
    rw [writeLoc_heap] at h
    simp only [writePath] at h
    cases hx : nth? st.heap c with
    | none => simp [hx] at h
    | some x =>
      cases hw : writePath x path v with
      | none => simp [hx, hw] at h
      | some w =>
        cases hs : setNth? st.heap c w with
        | none => simp [hx, hw, hs] at h
        | some hp => simp [hx, hw, hs] at h; subst h; exact setNth?_length _ _ _ _ hs

/-- A right-hand side of the fragment leaves the state as it was, or adds
    one cell at the end of the heap. -/
theorem evalRhs_fragPtA (st : State) {e : GoExpr} (hf : fragPtA bname e = true) {v : GoValue}
    {st' : State} (h : evalRhs st e = some (v, st')) :
    st' = st ∨ ∃ z, st' = { st with heap := st.heap ++ [z] } := by
  rcases fragPtA_cases hf with ⟨t, rfl⟩ | rfl | he
  · simp only [evalRhs] at h
    cases hz : zeroVal t with
    | none => simp [hz] at h
    | some z => simp [hz] at h; exact Or.inr ⟨z, h.2.symm⟩
  · simp only [evalRhs] at h
    cases hc : st.globals.lookup bname with
    | none => simp [hc] at h
    | some c => simp [hc] at h; exact Or.inl h.2.symm
  · rw [evalRhs_frag st e he] at h
    cases hx : evalExpr st e with
    | none => simp [hx] at h
    | some w => simp [hx] at h; exact Or.inl h.2.symm

theorem evalRhs_mono (st : State) {e : GoExpr} (hf : fragPtA bname e = true) {v : GoValue}
    {st' : State} (h : evalRhs st e = some (v, st')) :
    st.heap.length ≤ st'.heap.length ∧ st'.frames = st.frames := by
  rcases evalRhs_fragPtA st hf h with rfl | ⟨z, rfl⟩
  · exact ⟨Nat.le_refl _, rfl⟩
  · exact ⟨by simp, rfl⟩

theorem evalRhsArgs_mono : ∀ (args : List GoExpr) (st : State), args.all (fragPtA bname) = true →
    ∀ vs st', evalRhsArgs st args = some (vs, st') →
      st.heap.length ≤ st'.heap.length ∧ st'.frames = st.frames
  | [], st, _, vs, st', h => by
      simp only [evalRhsArgs, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
      exact ⟨Nat.le_refl _, rfl⟩
  | e :: es, st, hf, vs, st', h => by
      simp only [List.all_cons, Bool.and_eq_true] at hf
      simp only [evalRhsArgs] at h
      cases h1 : evalRhs st e with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨v, st1⟩ := p
        cases h2 : evalRhsArgs st1 es with
        | none => simp [h1, h2] at h
        | some q =>
          obtain ⟨ws, st2⟩ := q
          simp [h1, h2] at h; obtain ⟨_, rfl⟩ := h
          obtain ⟨a1, b1⟩ := evalRhs_mono st hf.1 h1
          obtain ⟨a2, b2⟩ := evalRhsArgs_mono es st1 hf.2 ws st2 h2
          exact ⟨Nat.le_trans a1 a2, by rw [b2, b1]⟩

theorem writeResult_hlen {st st' : State} {lhs : Option GoPlace} {q : Option Loc}
    {r : Option GoValue} (h : writeResult st lhs q r = .ok st') : st'.heap.length = st.heap.length := by
  unfold writeResult at h
  split at h
  · simp at h; subst h; rfl
  · split at h
    · cases r with
      | none => simp [reqVal, bind, Except.bind] at h
      | some v =>
        cases hv : reqRet st v with
        | error _ => simp [hv, reqVal, bind, Except.bind] at h
        | ok w => simp [hv, reqVal, bind, Except.bind] at h; subst h; rfl
    · cases r with
      | none => simp [reqVal, bind, Except.bind] at h
      | some v =>
        cases hv : reqNoPtr v with
        | error _ => simp [hv, reqVal, bind, Except.bind] at h
        | ok w =>
          simp only [hv, reqVal, bind, Except.bind] at h
          split at h
          next st2 hw => simp at h; subst h; exact writeLoc_hlen hw
          next => simp at h
  · cases r with
    | none => simp [reqVal, bind, Except.bind] at h
    | some v =>
      cases hv : reqNoPtr v with
      | error _ => simp [hv, reqVal, bind, Except.bind] at h
      | ok w =>
        simp only [hv, reqVal, bind, Except.bind] at h
        split at h
        next st2 hw => simp at h; subst h; exact writeLoc_hlen hw
        next => simp at h
  · simp at h

theorem writeTarget_hlen {st st' : State} {q : Option Loc} {v : GoValue}
    (h : writeTarget st q v = some st') : st'.heap.length = st.heap.length := by
  cases q with
  | none => simp only [writeTarget, Option.some.injEq] at h; subst h; rfl
  | some l => exact writeLoc_hlen h

/-- What a successful `callTo` is made of. -/
theorem evalStmt_callTo_inv {st st' : State} {lhs : Option GoPlace} {f : String}
    {args : List GoExpr} {cc : Calls} {fl : Flow}
    (h : evalStmt st (.callTo lhs f args) cc = .ok (st', fl)) :
    ∃ vs st1 q r st2, evalRhsArgs st args = some (vs, st1) ∧
      (lhs = none ∧ q = none ∨ ∃ p l, lhs = some p ∧ resolvePlace st1 p = some l ∧ q = some l) ∧
      cc f vs st1 = .ok (r, st2) ∧ writeResult st2 lhs q r = .ok st' ∧ fl = .fallthrough := by
  simp only [evalStmt] at h
  cases ha : evalRhsArgs st args with
  | none => simp [ha, reqVal, bind, Except.bind] at h
  | some p =>
    obtain ⟨vs, st1⟩ := p
    rcases lhs with _ | p
    · cases hk : cc f vs st1 with
      | error _ => simp [ha, hk, reqVal, bind, Except.bind] at h
      | ok res =>
        obtain ⟨r, st2⟩ := res
        cases hw : writeResult st2 none none r with
        | error _ => simp [ha, hk, hw, reqVal, bind, Except.bind] at h
        | ok st3 =>
          simp [ha, hk, hw, reqVal, bind, Except.bind] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨vs, st1, none, r, st2, rfl, Or.inl ⟨rfl, rfl⟩, hk, hw, rfl⟩
    · cases hp : resolvePlace st1 p with
      | none => simp [ha, hp, reqVal, bind, Except.bind] at h
      | some l =>
        cases hk : cc f vs st1 with
        | error _ => simp [ha, hp, hk, reqVal, bind, Except.bind] at h
        | ok res =>
          obtain ⟨r, st2⟩ := res
          cases hw : writeResult st2 (some p) (some l) r with
          | error _ => simp [ha, hp, hk, hw, reqVal, bind, Except.bind] at h
          | ok st3 =>
            simp [ha, hp, hk, hw, reqVal, bind, Except.bind] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨vs, st1, some l, r, st2, rfl, Or.inr ⟨p, l, rfl, hp, rfl⟩, hk, hw, rfl⟩

/-- A `callTo` from its parts. -/
theorem evalStmt_callTo_of {st : State} {lhs : Option GoPlace} {f : String} {args : List GoExpr}
    {cc : Calls} {vs : List GoValue} {st1 st2 st3 : State} {q : Option Loc} {r : Option GoValue}
    (ha : evalRhsArgs st args = some (vs, st1))
    (hq : lhs = none ∧ q = none ∨ ∃ p l, lhs = some p ∧ resolvePlace st1 p = some l ∧ q = some l)
    (hk : cc f vs st1 = .ok (r, st2)) (hw : writeResult st2 lhs q r = .ok st3) :
    evalStmt st (.callTo lhs f args) cc = .ok (st3, .fallthrough) := by
  rcases hq with ⟨rfl, rfl⟩ | ⟨p, l, rfl, hp, rfl⟩
  · simp [evalStmt, ha, hk, hw, reqVal, bind, Except.bind]
  · simp [evalStmt, ha, hp, hk, hw, reqVal, bind, Except.bind]

theorem define_mono {st st' : State} {x : String} {e : GoExpr} {cc : Calls} {fl : Flow}
    (he : fragPtA bname e = true) (h : evalStmt st (.define x e) cc = .ok (st', fl)) :
    st.heap.length ≤ st'.heap.length := by
  simp only [evalStmt] at h
  cases hr : evalRhs st e with
  | none => simp [hr, reqVal, bind, Except.bind] at h
  | some p =>
    obtain ⟨v, st1⟩ := p
    cases hp : reqNoPtr v with
    | error _ => simp [hr, hp, reqVal, bind, Except.bind] at h
    | ok w =>
      simp [hr, hp, reqVal, bind, Except.bind] at h
      obtain ⟨rfl, rfl⟩ := h
      exact (evalRhs_mono st he hr).1

theorem evalStmt_mono {names : List String} {cc : Calls} (hm : CallsMono names cc) :
    ∀ (s : GoStmt), fragPt bname names s = true → ∀ st st' fl, evalStmt st s cc = .ok (st', fl) →
      st.heap.length ≤ st'.heap.length := by
  intro s hf st st' fl h
  rcases fragPt_cases hf with ⟨x, e, rfl, he⟩ | ⟨lhs, f, args, rfl, _, hfn, ha⟩ | hs
  · exact define_mono he h
  · obtain ⟨vs, st1, q, r, st2, ha', _, hk, hw, _⟩ := evalStmt_callTo_inv h
    rw [writeResult_hlen hw]
    exact Nat.le_trans (evalRhsArgs_mono args st ha vs st1 ha').1 (hm f hfn vs st1 r st2 hk)
  · cases s
    case define x e =>
      simp only [fragS] at hs
      exact define_mono (bname := bname) (by simp [fragPtA, hs]; cases e <;> simp_all [fragE]) h
    case varDecl x t =>
      simp only [evalStmt] at h
      cases hz : zeroVal t <;> simp [hz, reqVal, bind, Except.bind] at h
      obtain ⟨rfl, rfl⟩ := h; exact Nat.le_refl _
    case tuple lhs b args =>
      simp only [evalStmt] at h
      cases hu : u64Args st args with
      | none => simp [hu, reqVal, bind, Except.bind] at h
      | some ws =>
        cases ha : applyBuiltin b ws with
        | none => simp [hu, ha, reqVal, bind, Except.bind] at h
        | some r =>
          cases hq : resolveTargets st lhs with
          | none => simp [hu, ha, hq, reqVal, bind, Except.bind] at h
          | some qs =>
            match qs with
            | [q1, q2] =>
              cases h1 : writeTarget st q1 (.u64 r.1) with
              | none => simp [hu, ha, hq, h1, reqVal, bind, Except.bind] at h
              | some st1 =>
                cases h2 : writeTarget st1 q2 (.u64 r.2) with
                | none => simp [hu, ha, hq, h1, h2, reqVal, bind, Except.bind] at h
                | some st2 =>
                  simp [hu, ha, hq, h1, h2, reqVal, bind, Except.bind] at h
                  obtain ⟨rfl, rfl⟩ := h
                  rw [writeTarget_hlen h2, writeTarget_hlen h1]; exact Nat.le_refl _
            | [] => simp [hu, ha, hq, reqVal, bind, Except.bind] at h
            | [_] => simp [hu, ha, hq, reqVal, bind, Except.bind] at h
            | _ :: _ :: _ :: _ => simp [hu, ha, hq, reqVal, bind, Except.bind] at h
    case call f args =>
      simp only [fragS, Bool.and_eq_true] at hs
      simp only [evalStmt] at h
      cases hv : evalArgs st args with
      | none => simp [hv, reqVal, bind, Except.bind] at h
      | some vs =>
        cases hk : cc f vs st with
        | error _ => simp [hv, hk, reqVal, bind, Except.bind] at h
        | ok res =>
          obtain ⟨r, st2⟩ := res
          simp [hv, hk, reqVal, bind, Except.bind] at h
          obtain ⟨rfl, rfl⟩ := h
          exact hm f hs.1 vs st r _ hk
    case store p e =>
      simp only [fragS, Bool.and_eq_true] at hs
      simp only [evalStmt, evalRhs_frag st e hs.2] at h
      cases he : evalExpr st e with
      | none => simp [he, reqVal, bind, Except.bind] at h
      | some v =>
        cases hp : reqNoPtr v with
        | error _ => simp [he, hp, reqVal, bind, Except.bind] at h
        | ok w =>
          cases hl : resolvePlace st p with
          | none => simp [he, hp, hl, reqVal, bind, Except.bind] at h
          | some l =>
            cases hw : writeLoc st l w with
            | none => simp [he, hp, hl, hw, reqVal, bind, Except.bind] at h
            | some st2 =>
              simp [he, hp, hl, hw, reqVal, bind, Except.bind] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [writeLoc_hlen hw]; exact Nat.le_refl _
    case ret e =>
      simp only [evalStmt] at h
      cases he : evalExpr st e with
      | none => simp [he, reqVal, bind, Except.bind] at h
      | some v =>
        cases hp : reqRet st v with
        | error _ => simp [he, hp, reqVal, bind, Except.bind] at h
        | ok w =>
          simp [he, hp, reqVal, bind, Except.bind] at h
          obtain ⟨rfl, rfl⟩ := h; exact Nat.le_refl _
    all_goals simp [fragS] at hs

theorem evalStmtList_mono {names : List String} {cc : Calls} (hm : CallsMono names cc) :
    ∀ (ss : List GoStmt), ss.all (fragPt bname names) = true → ∀ st st' fl,
      evalStmtList st ss cc = .ok (st', fl) → st.heap.length ≤ st'.heap.length
  | [], _, st, st', fl, h => by
      simp only [evalStmtList] at h; cases h; exact Nat.le_refl _
  | s :: ss, hf, st, st', fl, h => by
      simp only [List.all_cons, Bool.and_eq_true] at hf
      simp only [evalStmtList] at h
      cases hs : evalStmt st s cc with
      | error _ => simp [hs, bind, Except.bind] at h
      | ok res =>
        obtain ⟨st1, fl1⟩ := res
        have h1 := evalStmt_mono hm s hf.1 st st1 fl1 hs
        cases fl1 with
        | returned v => simp [hs, bind, Except.bind] at h; obtain ⟨rfl, rfl⟩ := h; exact h1
        | fallthrough =>
          simp [hs, bind, Except.bind] at h
          exact Nat.le_trans h1 (evalStmtList_mono hm ss hf.2 st1 st' fl h)
        | broke =>
          by_cases hl : s.isLoop
          · simp [hs, hl, bind, Except.bind] at h
            exact Nat.le_trans h1 (evalStmtList_mono hm ss hf.2 st1 st' fl h)
          · simp [hs, hl, bind, Except.bind] at h; obtain ⟨rfl, rfl⟩ := h; exact h1

theorem evalStmts_mono {names : List String} {cc : Calls} (hm : CallsMono names cc)
    (ss : List GoStmt) (hf : ss.all (fragPt bname names) = true) {st st' : State}
    {v : Option GoValue} (h : evalStmts st ss cc = .ok (st', v)) : st.heap.length ≤ st'.heap.length := by
  simp only [evalStmts] at h
  cases hs : evalStmtList st ss cc with
  | error _ => simp [hs, bind, Except.bind] at h
  | ok res =>
    obtain ⟨st1, fl⟩ := res
    have h1 := evalStmtList_mono hm ss hf st st1 fl hs
    cases fl <;> simp [hs, bind, Except.bind] at h
    all_goals (obtain ⟨rfl, rfl⟩ := h; exact h1)

theorem invoke_mono {names : List String} {cc : Calls} (hm : CallsMono names cc) (prog : Program)
    (f : String) (fn : GoFunc) (hfn : prog.lookup f = some fn)
    (hb : fn.body.all (fragPt bname names) = true) {st st' : State} {args : List GoValue}
    {r : Option GoValue} (h : invoke prog cc f args st = .ok (r, st')) :
    st.heap.length ≤ st'.heap.length := by
  unfold invoke at h
  simp only [hfn, reqVal, bind, Except.bind] at h
  by_cases hd : (!allDistinct (fn.params.map Prod.fst) ||
      !addrShadowFree (fn.params.map Prod.fst) fn.body) = true
  · simp [hd] at h
  · simp only [hd, Bool.false_eq_true, ite_false] at h
    cases hp : bindParams (fn.params.map Prod.fst) args with
    | none => simp [hp] at h
    | some env =>
      simp only [hp] at h
      cases he : evalStmts { st with env := env, frames := st.frames ++ [st.env] } fn.body cc with
      | error _ => simp [he] at h
      | ok res =>
        obtain ⟨st2, v⟩ := res
        have h2 := evalStmts_mono hm fn.body hb he
        cases hu : unsnoc? st2.frames with
        | none => simp [he, hu] at h
        | some fe =>
          obtain ⟨frs, ce⟩ := fe
          simp [he, hu] at h
          obtain ⟨rfl, rfl⟩ := h
          exact h2

theorem callWith_mono {prog : Program} {names : List String} (hp : FragPtProg prog bname names) :
    ∀ n, CallsMono names (callWith prog n)
  | 0 => fun _ _ _ _ _ _ h => by simp [callWith] at h
  | n + 1 => fun f hf _ _ _ _ h => by
      obtain ⟨fn, hfn, hb⟩ := hp f hf
      exact invoke_mono (callWith_mono hp n) prog f fn hfn hb h

/-! ## Statements -/

/-- Two `Calls` agree, through `ρ`, on the functions named in `names`, for
    every call whose canonical state after still fits the roots list. -/
abbrev CallsSimA (ρ : RelocA) (bname : String) (B : List (List (String × GoValue)))
    (H0 : List GoValue) (G : List (String × Nat)) (names : List String) (cc cr : Calls) : Prop :=
  CallsSimG ρ.toReloc (RelA ρ bname B H0 G) (fun st => st.heap.length ≤ ρ.roots.length) names cc cr

theorem evalRhs_simA {sc sr : State} (hR : RelA ρ bname B H0 G sc sr) {e : GoExpr}
    (hf : fragPtA bname e = true) {v : GoValue} {sc1 : State} (h : evalRhs sc e = some (v, sc1))
    (hcap : sc1.heap.length ≤ ρ.roots.length) :
    ∃ sr1, evalRhs sr e = some (mapV ρ.toReloc v, sr1) ∧ RelA ρ bname B H0 G sc1 sr1 ∧
      sc1.frames = sc.frames := by
  rcases fragPtA_cases hf with ⟨t, rfl⟩ | rfl | he
  · simp only [evalRhs] at h ⊢
    cases hz : zeroVal t with
    | none => simp [hz] at h
    | some z =>
      simp only [hz, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨Hp, hput, hsr, hlen⟩ := hR.heap'
      have hnle := hR.nle
      have hL : sc.heap.length < ρ.roots.length := by simp at hcap; omega
      have hfr := hR.fresh (sc.heap.length - ρ.n) (by omega)
      rw [show ρ.n + (sc.heap.length - ρ.n) = sc.heap.length by omega] at hfr
      have hmv : mapV ρ.toReloc (.hptr sc.heap.length []) = .hptr sr.heap.length [] := by
        simp only [mapV, Reloc.cell, hfr, List.append_nil]
        rw [hsr, List.length_append, mapVs_length, List.length_drop, hlen]
      have hz' := mapV_zeroVal ρ.toReloc t z hz
      refine ⟨{ sr with heap := sr.heap ++ [z] }, by simp [hmv], ?_, rfl⟩
      exact { hR with
        nle := by show ρ.n ≤ (sc.heap ++ [z]).length; simp; omega
        cap := hcap
        heap := ⟨Hp, by rw [List.take_append_of_le_length hnle]; exact hput, by
          show sr.heap ++ [z] = Hp ++ mapVs ρ.toReloc ((sc.heap ++ [z]).drop ρ.n)
          simp [hsr, List.drop_append_of_le_length hnle, mapVs_eq_map, hz']⟩ }
  · obtain ⟨cb, cr, hsg, hcb, hg⟩ := hR.bglob
    simp [evalRhs, hsg] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨sr, ?_, hR, rfl⟩
    simp [evalRhs, hR.globals, hg, mapV, Reloc.cell, hcb]
  · rw [evalRhs_frag sc e he] at h
    cases hx : evalExpr sc e with
    | none => simp [hx] at h
    | some w =>
      simp [hx] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨sr, ?_, hR, rfl⟩
      rw [evalRhs_frag sr e he, evalExpr_simG RelA.ops hR e he w hx]; rfl

theorem evalRhsArgs_simA : ∀ (args : List GoExpr) {sc sr : State}, RelA ρ bname B H0 G sc sr →
    args.all (fragPtA bname) = true → ∀ vs sc1, evalRhsArgs sc args = some (vs, sc1) →
    sc1.heap.length ≤ ρ.roots.length →
    ∃ sr1, evalRhsArgs sr args = some (vs.map (mapV ρ.toReloc), sr1) ∧
      RelA ρ bname B H0 G sc1 sr1 ∧ sc1.frames = sc.frames
  | [], sc, sr, hR, _, vs, sc1, h, _ => by
      simp only [evalRhsArgs, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨sr, rfl, hR, rfl⟩
  | e :: es, sc, sr, hR, hf, vs, sc1, h, hcap => by
      simp only [List.all_cons, Bool.and_eq_true] at hf
      simp only [evalRhsArgs] at h
      cases h1 : evalRhs sc e with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨v, st1⟩ := p
        cases h2 : evalRhsArgs st1 es with
        | none => simp [h1, h2] at h
        | some q =>
          obtain ⟨ws, st2⟩ := q
          simp [h1, h2] at h; obtain ⟨rfl, rfl⟩ := h
          have hc1 := Nat.le_trans (evalRhsArgs_mono es st1 hf.2 ws st2 h2).1 hcap
          obtain ⟨sr1, k1, R1, f1⟩ := evalRhs_simA hR hf.1 h1 hc1
          obtain ⟨sr2, k2, R2, f2⟩ := evalRhsArgs_simA es R1 hf.2 ws st2 h2 hcap
          refine ⟨sr2, ?_, R2, by rw [f2, f1]⟩
          simp [evalRhsArgs, k1, k2]

/-- Writing a call's result to a local or discarding it, carried over by any
    relation with `RelOps`. -/
theorem writeResult_simG {ρ0 : Reloc} {RR : State → State → Prop} (hS : RelOps ρ0 RR)
    {sc sr : State} (hR : RR sc sr) (lhs : Option GoPlace)
    (hl : lhs = none ∨ ∃ x, lhs = some (.var x)) (q : Option Loc) (r : Option GoValue)
    {sc' : State} (h : writeResult sc lhs q r = .ok sc') :
    ∃ sr', writeResult sr lhs (q.map ρ0.loc) (r.map (mapV ρ0)) = .ok sr' ∧ RR sc' sr' ∧
      sc'.frames.length = sc.frames.length := by
  rcases hl with rfl | ⟨x, rfl⟩
  · simp only [writeResult, Except.ok.injEq] at h; subst h
    exact ⟨sr, rfl, hR, rfl⟩
  · cases q with
    | none => simp [writeResult] at h
    | some l =>
      cases r with
      | none =>
        simp only [writeResult] at h
        split at h <;> simp [reqVal, bind, Except.bind] at h
      | some v =>
        cases hx : sc.env.lookup x with
        | none =>
          simp only [writeResult, hx] at h
          cases hp : reqRet sc v with
          | error _ => simp [hp, reqVal, bind, Except.bind] at h
          | ok w =>
            simp [hp, reqVal, bind, Except.bind] at h; subst h
            refine ⟨{ sr with env := mapFs ρ0 ((x, w) :: sc.env) }, ?_, hS.withEnv hR _, rfl⟩
            simp [writeResult, hS.env hR, lookup_mapFs, hx, reqVal, bind, Except.bind,
              reqRet_mapVG hS hR hp, mapFs]
        | some u =>
          simp only [writeResult, hx] at h
          cases hp : reqNoPtr v with
          | error _ => simp [hp, reqVal, bind, Except.bind] at h
          | ok w =>
            simp only [hp, reqVal, bind, Except.bind] at h
            split at h
            next st2 hw =>
              simp at h; subst h
              obtain ⟨sr', k, R⟩ := hS.write hR l w st2 hw
              refine ⟨sr', ?_, R, writeLoc_flen hw⟩
              simp [writeResult, hS.env hR, lookup_mapFs, hx, reqVal, bind, Except.bind,
                reqNoPtr_mapV ρ0 hp, k]
            next => simp at h

theorem evalStmt_simA {names : List String} {cc cr : Calls}
    (hc : CallsSimA ρ bname B H0 G names cc cr) (hm : CallsMono names cc) {sc sr : State}
    (hR : RelA ρ bname B H0 G sc sr) :
    ∀ (s : GoStmt), fragPt bname names s = true → ∀ sc' fl, evalStmt sc s cc = .ok (sc', fl) →
      sc'.heap.length ≤ ρ.roots.length →
      ∃ sr', evalStmt sr s cr = .ok (sr', mapFlow ρ.toReloc fl) ∧ RelA ρ bname B H0 G sc' sr' ∧
        sc'.frames.length = sc.frames.length := by
  intro s hf sc' fl h hP
  rcases fragPt_cases hf with ⟨x, e, rfl, he⟩ | ⟨lhs, f, args, rfl, hl, hfn, ha⟩ | hs
  · simp only [evalStmt] at h ⊢
    cases hr : evalRhs sc e with
    | none => simp [hr, reqVal, bind, Except.bind] at h
    | some p =>
      obtain ⟨v, st1⟩ := p
      cases hp : reqNoPtr v with
      | error _ => simp [hr, hp, reqVal, bind, Except.bind] at h
      | ok w =>
        simp [hr, hp, reqVal, bind, Except.bind] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨sr1, k1, R1, f1⟩ := evalRhs_simA hR he hr hP
        refine ⟨{ sr1 with env := mapFs ρ.toReloc ((x, w) :: st1.env) }, ?_, RelA.ops.withEnv R1 _,
          by show st1.frames.length = sc.frames.length; rw [f1]⟩
        simp [k1, reqVal, bind, Except.bind, reqNoPtr_mapV _ hp, mapFs, R1.env, mapFlow]
  · obtain ⟨vs, st1, q, r, st2, ha', hq, hk, hw, rfl⟩ := evalStmt_callTo_inv h
    have hP2 : st2.heap.length ≤ ρ.roots.length := by rw [← writeResult_hlen hw]; exact hP
    have hP1 : st1.heap.length ≤ ρ.roots.length := Nat.le_trans (hm f hfn vs st1 r st2 hk) hP2
    obtain ⟨sr1, k1, R1, f1⟩ := evalRhsArgs_simA args hR ha vs st1 ha' hP1
    obtain ⟨sr2, k2, R2, l2⟩ := hc f hfn vs st1 sr1 r st2 R1 hk hP2
    obtain ⟨sr3, k3, R3, l3⟩ := writeResult_simG RelA.ops R2 lhs hl q r hw
    refine ⟨sr3, ?_, R3, by rw [l3, l2, f1]⟩
    refine evalStmt_callTo_of k1 ?_ k2 k3
    rcases hq with ⟨rfl, rfl⟩ | ⟨p, l, rfl, hp, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr ⟨p, ρ.toReloc.loc l, rfl, ?_, rfl⟩
      rcases hl with h0 | ⟨x, h0⟩
      · cases h0
      · cases h0; exact resolvePlace_simG RelA.ops R1 (.var x) rfl l hp
  · exact evalStmt_simG RelA.ops hc hR s hs sc' fl h hP

theorem evalStmtList_simA {names : List String} {cc cr : Calls}
    (hc : CallsSimA ρ bname B H0 G names cc cr) (hm : CallsMono names cc) :
    ∀ (ss : List GoStmt) {sc sr : State}, RelA ρ bname B H0 G sc sr →
      ss.all (fragPt bname names) = true →
      ∀ sc' fl, evalStmtList sc ss cc = .ok (sc', fl) → sc'.heap.length ≤ ρ.roots.length →
      ∃ sr', evalStmtList sr ss cr = .ok (sr', mapFlow ρ.toReloc fl) ∧
        RelA ρ bname B H0 G sc' sr' ∧ sc'.frames.length = sc.frames.length
  | [], sc, sr, hR, _, sc', fl, h, _ => by
      simp only [evalStmtList] at h; cases h
      exact ⟨sr, by simp [evalStmtList, mapFlow], hR, rfl⟩
  | s :: ss, sc, sr, hR, hf, sc', fl, h, hP => by
      simp only [List.all_cons, Bool.and_eq_true] at hf
      simp only [evalStmtList] at h ⊢
      cases hs : evalStmt sc s cc with
      | error _ => simp [hs, bind, Except.bind] at h
      | ok res =>
        obtain ⟨st1, fl1⟩ := res
        have hP1 : st1.heap.length ≤ ρ.roots.length := by
          cases fl1 with
          | returned v => simp [hs, bind, Except.bind] at h; obtain ⟨rfl, rfl⟩ := h; exact hP
          | fallthrough =>
            simp [hs, bind, Except.bind] at h
            exact Nat.le_trans (evalStmtList_mono hm ss hf.2 st1 sc' fl h) hP
          | broke =>
            by_cases hl : s.isLoop
            · simp [hs, hl, bind, Except.bind] at h
              exact Nat.le_trans (evalStmtList_mono hm ss hf.2 st1 sc' fl h) hP
            · simp [hs, hl, bind, Except.bind] at h; obtain ⟨rfl, rfl⟩ := h; exact hP
        obtain ⟨sr1, k1, R1, l1⟩ := evalStmt_simA hc hm hR s hf.1 st1 fl1 hs hP1
        rw [k1]
        cases fl1 with
        | returned v =>
          simp [hs, bind, Except.bind] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨sr1, by simp [bind, Except.bind, mapFlow], R1, l1⟩
        | fallthrough =>
          simp [hs, bind, Except.bind] at h
          obtain ⟨sr2, k2, R2, l2⟩ := evalStmtList_simA hc hm ss R1 hf.2 sc' fl h hP
          exact ⟨sr2, by simp [bind, Except.bind, mapFlow, k2], R2, by rw [l2, l1]⟩
        | broke =>
          by_cases hl : s.isLoop
          · simp [hs, hl, bind, Except.bind] at h
            obtain ⟨sr2, k2, R2, l2⟩ := evalStmtList_simA hc hm ss R1 hf.2 sc' fl h hP
            exact ⟨sr2, by simp [bind, Except.bind, mapFlow, hl, k2], R2, by rw [l2, l1]⟩
          · simp [hs, hl, bind, Except.bind] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨sr1, by simp [bind, Except.bind, mapFlow, hl], R1, l1⟩

/-- A run of point code from a canonical state `sc` related to a real state
    `sr` gives, from `sr`, the moved result and a related state, when the
    canonical state after it fits the roots list. -/
theorem evalStmts_simA {names : List String} {cc cr : Calls}
    (hc : CallsSimA ρ bname B H0 G names cc cr) (hm : CallsMono names cc) (ss : List GoStmt)
    {sc sr : State} (hR : RelA ρ bname B H0 G sc sr) (hf : ss.all (fragPt bname names) = true)
    {sc' : State} {v : Option GoValue} (h : evalStmts sc ss cc = .ok (sc', v))
    (hP : sc'.heap.length ≤ ρ.roots.length) :
    ∃ sr', evalStmts sr ss cr = .ok (sr', v.map (mapV ρ.toReloc)) ∧ RelA ρ bname B H0 G sc' sr' ∧
      sc'.frames.length = sc.frames.length := by
  simp only [evalStmts] at h ⊢
  cases hs : evalStmtList sc ss cc with
  | error _ => simp [hs, bind, Except.bind] at h
  | ok res =>
    obtain ⟨st1, fl⟩ := res
    have hP1 : st1.heap.length ≤ ρ.roots.length := by
      cases fl <;> simp [hs, bind, Except.bind] at h
      all_goals (obtain ⟨rfl, rfl⟩ := h; exact hP)
    obtain ⟨sr1, k1, R1, l1⟩ := evalStmtList_simA hc hm ss hR hf st1 fl hs hP1
    rw [k1]
    cases fl with
    | fallthrough =>
      simp [hs, bind, Except.bind] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨sr1, by simp [bind, Except.bind, mapFlow], R1, l1⟩
    | returned w =>
      simp [hs, bind, Except.bind] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨sr1, by simp [bind, Except.bind, mapFlow], R1, l1⟩
    | broke => simp [hs, bind, Except.bind] at h

/-! ## Calls -/

theorem invoke_simA {names : List String} {cc cr : Calls}
    (hc : CallsSimA ρ bname B H0 G names cc cr) (hm : CallsMono names cc)
    (prog : Program) (f : String) (fn : GoFunc) (hfn : prog.lookup f = some fn)
    (hb : fn.body.all (fragPt bname names) = true) {sc sr : State} (hR : RelA ρ bname B H0 G sc sr)
    {args : List GoValue} {r : Option GoValue} {sc' : State}
    (h : invoke prog cc f args sc = .ok (r, sc')) (hP : sc'.heap.length ≤ ρ.roots.length) :
    ∃ sr', invoke prog cr f (args.map (mapV ρ.toReloc)) sr = .ok (r.map (mapV ρ.toReloc), sr') ∧
      RelA ρ bname B H0 G sc' sr' ∧ sc'.frames.length = sc.frames.length := by
  obtain ⟨rest, hcf, hrf⟩ := hR.frames
  unfold invoke at h ⊢
  simp only [hfn, reqVal, bind, Except.bind] at h ⊢
  by_cases hd : (!allDistinct (fn.params.map Prod.fst) ||
      !addrShadowFree (fn.params.map Prod.fst) fn.body) = true
  · simp [hd] at h
  · simp only [hd, Bool.false_eq_true, ite_false] at h ⊢
    rw [bindParams_map]
    cases hp : bindParams (fn.params.map Prod.fst) args with
    | none => simp [hp] at h
    | some env =>
      simp only [hp, Option.map_some] at h ⊢
      have R0 : RelA ρ bname B H0 G { sc with env := env, frames := sc.frames ++ [sc.env] }
          { sr with env := mapFs ρ.toReloc env, frames := sr.frames ++ [sr.env] } :=
        { hR with env := rfl, frames := ⟨rest ++ [sc.env], by simp [hcf], by simp [hrf, hR.env]⟩ }
      cases he : evalStmts { sc with env := env, frames := sc.frames ++ [sc.env] } fn.body cc with
      | error _ => simp [he] at h
      | ok res =>
        obtain ⟨st2, v⟩ := res
        have hP2 : st2.heap.length ≤ ρ.roots.length := by
          cases hu : unsnoc? st2.frames with
          | none => simp [he, hu] at h
          | some fe => simp [he, hu] at h; obtain ⟨_, rfl⟩ := h; exact hP
        obtain ⟨sr2, k, R2, l2⟩ := evalStmts_simA hc hm fn.body R0 hb he hP2
        rw [k]
        obtain ⟨rest2, hc2, hr2⟩ := R2.frames
        have hlen2 : rest2.length = rest.length + 1 := by
          have := l2; rw [hc2] at this; simp [hcf] at this; omega
        obtain ⟨init, last, hil⟩ : ∃ init last, rest2 = init ++ [last] := by
          have hne : rest2 ≠ [] := by intro h0; simp [h0] at hlen2
          exact exists_concat rest2 hne
        have hu1 : unsnoc? st2.frames = some ([] :: init, last) := by
          rw [hc2, hil, ← List.cons_append, unsnoc?_concat]
        have hu2 : unsnoc? sr2.frames =
            some (B ++ init.map (mapFs ρ.toReloc), mapFs ρ.toReloc last) := by
          rw [hr2, hil, List.map_append, ← List.append_assoc]; exact unsnoc?_concat _ _
        simp only [he, hu1] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨{ sr2 with env := mapFs ρ.toReloc last, frames := B ++ init.map (mapFs ρ.toReloc) },
          ?_, ?_, ?_⟩
        · simp [hu2]
        · exact { R2 with env := rfl, frames := ⟨init, rfl, rfl⟩ }
        · simp only [List.length_cons]; rw [hcf]; simp only [List.length_cons]
          have : init.length + 1 = rest2.length := by rw [hil]; simp
          omega

theorem callWith_simA {prog : Program} {names : List String} (hp : FragPtProg prog bname names) :
    ∀ n, CallsSimA ρ bname B H0 G names (callWith prog n) (callWith prog n)
  | 0 => fun _ _ _ _ _ _ _ _ h _ => by simp [callWith] at h
  | n + 1 => fun f hf _ _ _ _ _ hR h hP => by
      obtain ⟨fn, hfn, hb⟩ := hp f hf
      exact invoke_simA (callWith_simA hp n) (callWith_mono hp n) prog f fn hfn hb hR h hP

/-- A call of a point function made from any real state `st` is the call
    made from the canonical state holding just `cells`, with every location
    moved. Canonical cell `i < roots.length` is real cell `roots[i]`;
    canonical frames sit on top of `st`'s; the canonical package variables
    are `st`'s with `bname` bound in front to canonical cell `cb`, whose root
    is the whole real cell `cr` that `st` binds `bname` to; and the `K` cells
    the canonical run may make land after `st`'s heap. The real state after
    the call is `st` with a new heap — `st`'s heap with the first
    `roots.length` final canonical cells put at their roots, followed by the
    cells the run made, moved — and the canonical run's store. -/
theorem invoke_topA {prog : Program} {names : List String} (hp : FragPtProg prog bname names)
    (m : Nat) (f : String) (fn : GoFunc) (hfn : prog.lookup f = some fn)
    (hb : fn.body.all (fragPt bname names) = true) (st : State) (roots : List (Nat × List Step))
    (cells args : List GoValue) (K cb cr : Nat) (ρ : RelocA)
    (hρ : ρ = RelocA.ofRoots st.frames.length roots st.heap.length K)
    (hdisj : pwDisj (Reloc.paths ⟨st.frames.length, roots⟩) = true)
    (hlen : cells.length = roots.length)
    (hput : putAll (.arr st.heap) (Reloc.paths ⟨st.frames.length, roots⟩)
      (mapVs ρ.toReloc cells) = some (.arr st.heap))
    (hcb : nth? roots cb = some (cr, [])) (hg : st.globals.lookup bname = some cr)
    {r : Option GoValue} {sc' : State}
    (h : invoke prog (callWith prog m) f args
      { env := [], store := st.store, frames := [], heap := cells,
        globals := (bname, cb) :: st.globals } = .ok (r, sc'))
    (hK : sc'.heap.length ≤ roots.length + K) :
    ∃ H', invoke prog (callWith prog m) f (args.map (mapV ρ.toReloc)) st =
        .ok (r.map (mapV ρ.toReloc),
          { st with heap := H' ++ mapVs ρ.toReloc (sc'.heap.drop roots.length), store := sc'.store }) ∧
      putAll (.arr st.heap) (Reloc.paths ⟨st.frames.length, roots⟩)
        (mapVs ρ.toReloc (sc'.heap.take roots.length)) = some (.arr H') := by
  have hn : ρ.n = roots.length := by rw [hρ]; rfl
  have hroots : ρ.roots = roots ++ freshRoots st.heap.length K := by rw [hρ]; rfl
  have hrl : ρ.roots.length = roots.length + K := by rw [hroots]; simp [freshRoots_length]
  have hpaths : ρ.toReloc.paths.take ρ.n = Reloc.paths ⟨st.frames.length, roots⟩ := by
    rw [hn]; simp [Reloc.paths, hroots]
  have hc : CallsSimA ρ bname (st.frames ++ [st.env]) st.heap st.globals names
      (callWith prog m) (callWith prog m) := callWith_simA hp m
  unfold invoke at h ⊢
  simp only [hfn, reqVal, bind, Except.bind] at h ⊢
  simp only [List.nil_append] at h
  by_cases hd : (!allDistinct (fn.params.map Prod.fst) ||
      !addrShadowFree (fn.params.map Prod.fst) fn.body) = true
  · simp [hd] at h
  · simp only [hd, Bool.false_eq_true, ite_false] at h ⊢
    rw [bindParams_map]
    cases hpar : bindParams (fn.params.map Prod.fst) args with
    | none => simp [hpar] at h
    | some env =>
      simp only [hpar, Option.map_some] at h ⊢
      have R0 : RelA ρ bname (st.frames ++ [st.env]) st.heap st.globals
          { env := env, store := st.store, frames := [[]], heap := cells,
            globals := (bname, cb) :: st.globals }
          { st with env := mapFs ρ.toReloc env, frames := st.frames ++ [st.env] } :=
        { env := rfl
          frames := ⟨[], rfl, by simp⟩
          blen := by rw [hρ]; simp [RelocA.ofRoots]
          nle := by show ρ.n ≤ cells.length; omega
          cap := by show cells.length ≤ ρ.roots.length; omega
          fresh := fun k hk => by subst hρ; exact RelocA.ofRoots_fresh _ _ _ _ k hk
          base := by rw [hρ]; rfl
          heap := ⟨st.heap, by
              rw [hpaths, List.take_of_length_le (by show cells.length ≤ ρ.n; omega)]; exact hput, by
              show st.heap = st.heap ++ mapVs ρ.toReloc (cells.drop ρ.n)
              rw [List.drop_eq_nil_of_le (by omega)]; simp [mapVs]⟩
          disj := by rw [hpaths]; exact hdisj
          store := rfl
          globals := rfl
          bglob := ⟨cb, cr, rfl, by
              rw [hroots, nth?_append_left _ _ _ (nth?_lt _ _ _ hcb)]; exact hcb, hg⟩ }
      cases he : evalStmts
          { env := env, store := st.store, frames := [[]], heap := cells,
            globals := (bname, cb) :: st.globals } fn.body (callWith prog m) with
      | error _ => simp [he] at h
      | ok res =>
        obtain ⟨st2, v⟩ := res
        have hP2 : st2.heap.length ≤ ρ.roots.length := by
          rw [hrl]
          cases hu : unsnoc? st2.frames with
          | none => simp [he, hu] at h
          | some fe => simp [he, hu] at h; obtain ⟨_, rfl⟩ := h; exact hK
        obtain ⟨sr2, k, R2, l2⟩ := evalStmts_simA hc (callWith_mono hp m) fn.body R0 hb he hP2
        rw [k]
        obtain ⟨rest2, hc2, hr2⟩ := R2.frames
        have hnil : rest2 = [] := by
          have := l2; rw [hc2] at this; simp at this; exact this
        subst hnil
        have hu1 : unsnoc? st2.frames = some ([], []) := by rw [hc2]; rfl
        have hu2 : unsnoc? sr2.frames = some (st.frames, st.env) := by
          rw [hr2]; simp only [List.map_nil, List.append_nil]; exact unsnoc?_concat _ _
        simp only [he, hu1, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨Hp, hput2, hsr2⟩ := R2.heap
        rw [hpaths, hn] at hput2
        rw [hn] at hsr2
        refine ⟨Hp, ?_, hput2⟩
        simp only [hu2]
        have hs := R2.store
        have hg2 := R2.globals
        cases st; cases sr2; simp_all <;> rfl

end Go.Compose
