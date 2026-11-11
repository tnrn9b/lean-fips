/-
  Compose/Reloc.lean — a run from a small state, carried to a large one.

  A function such as fiat's `p256Mul` reaches outside its own frames only
  through the pointers it is given. So its run from any state is its run
  from a small state that holds just what those pointers reach, with every
  location moved to where it really is. This file states and proves that,
  for the statements and expressions the fiat field code is made of
  (`fragE`, `fragS`).

  The small ("canonical") state has the operands in heap cells 0, 1, … and
  the caller's frame empty. A `Reloc` says where each canonical location
  lands in the real state: canonical cell `i` at real cell `c` and path `q`
  (`roots`), and canonical frame `k` at real frame `k + shift`. `mapV`
  moves the pointers inside a value accordingly. `Rel ρ B H0 sc sr` relates
  a canonical state `sc` to a real state `sr`: the real frames are the
  frames `B` below the call followed by the moved canonical frames, and the
  real heap is the starting heap `H0` with each canonical cell put at its
  root (`putAll`, Compose/Paths.lean). The roots must be pairwise disjoint.

  The results are forward: if the canonical run succeeds, the real run
  succeeds with the moved result and related states (`evalStmts_sim`,
  `callWith_sim`, `invoke_top`).
-/
import GoFips140Lean.Compose.Paths
import GoFips140Lean.Go.Program

namespace Go.Compose

open Go

/-! ## Moving values -/

/-- Where canonical locations land: canonical frame `k` is real frame
    `k + shift`, and canonical heap cell `i` is real cell `c` at path `q`
    when `roots[i] = (c, q)`. -/
structure Reloc where
  shift : Nat
  roots : List (Nat × List Step)

/-- The real heap pointer for canonical `hptr i p`. -/
def Reloc.cell (ρ : Reloc) (i : Nat) (p : List Step) : GoValue :=
  match nth? ρ.roots i with
  | some (c, q) => .hptr c (q ++ p)
  | none => .hptr i p

theorem Reloc.cell_hptr (ρ : Reloc) (i : Nat) (p : List Step) :
    ∃ c q, ρ.cell i p = .hptr c q := by
  unfold Reloc.cell; split <;> exact ⟨_, _, rfl⟩

/-- The real location for a canonical one. -/
def Reloc.loc (ρ : Reloc) : Loc → Loc
  | .frame p => .frame { p with frame := p.frame + ρ.shift }
  | .heap i p =>
      match ρ.cell i p with
      | .hptr c q => .heap c q
      | _ => .heap i p

/-- The roots as paths into the heap read as one array value. -/
def Reloc.paths (ρ : Reloc) : List (List Step) := ρ.roots.map fun r => .idx r.1 :: r.2

mutual
/-- A canonical value with every pointer moved to its real location. -/
def mapV (ρ : Reloc) : GoValue → GoValue
  | .u8 x => .u8 x
  | .u32 x => .u32 x
  | .u64 x => .u64 x
  | .i8 x => .i8 x
  | .i32 x => .i32 x
  | .i64 x => .i64 x
  | .sl s => .sl s
  | .bool b => .bool b
  | .arr es => .arr (mapVs ρ es)
  | .strct fs => .strct (mapFs ρ fs)
  | .ptr p => .ptr { p with frame := p.frame + ρ.shift }
  | .hptr i p => ρ.cell i p
  | .hslice c p o l k => .hslice c p o l k
  | .err m => .err m
  -- The nil pointer names no location; an error of a declared integer type
  -- has its payload moved, whatever it holds.
  | .nilPtr => .nilPtr
  | .errVal t v => .errVal t (mapV ρ v)
  | .u16 x => .u16 x
/-- `mapV` on each element. -/
def mapVs (ρ : Reloc) : List GoValue → List GoValue
  | [] => []
  | v :: vs => mapV ρ v :: mapVs ρ vs
/-- `mapV` on each field, and on each binding of an environment. -/
def mapFs (ρ : Reloc) : List (String × GoValue) → List (String × GoValue)
  | [] => []
  | (f, v) :: fs => (f, mapV ρ v) :: mapFs ρ fs
end

theorem loc_toValue (ρ : Reloc) (l : Loc) : (ρ.loc l).toValue = mapV ρ l.toValue := by
  cases l with
  | frame p => rfl
  | heap i p =>
    obtain ⟨c, q, h⟩ := ρ.cell_hptr i p
    simp [Reloc.loc, Loc.toValue, mapV, h]

theorem loc_push (ρ : Reloc) (l : Loc) (s : Step) : ρ.loc (l.push s) = (ρ.loc l).push s := by
  cases l with
  | frame p => rfl
  | heap i p =>
    unfold Reloc.loc Reloc.cell Loc.push
    cases h : nth? ρ.roots i <;> simp [h, List.append_assoc]

theorem mapVs_length (ρ : Reloc) : ∀ (es : List GoValue), (mapVs ρ es).length = es.length
  | [] => rfl
  | _ :: es => by simp [mapVs, mapVs_length ρ es]

theorem nth?_mapVs (ρ : Reloc) : ∀ (es : List GoValue) (i : Nat),
    nth? (mapVs ρ es) i = (nth? es i).map (mapV ρ)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: es, i + 1 => nth?_mapVs ρ es i

theorem setNth?_mapVs (ρ : Reloc) : ∀ (es : List GoValue) (i : Nat) (b : GoValue),
    setNth? (mapVs ρ es) i (mapV ρ b) = (setNth? es i b).map (mapVs ρ)
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | x :: es, i + 1, b => by
      simp only [mapVs, setNth?, setNth?_mapVs ρ es i b]
      cases setNth? es i b <;> rfl

theorem lookup_mapFs (ρ : Reloc) : ∀ (fs : List (String × GoValue)) (g : String),
    (mapFs ρ fs).lookup g = (fs.lookup g).map (mapV ρ)
  | [], _ => rfl
  | (k, v) :: fs, g => by
      simp only [mapFs, List.lookup]
      cases g == k <;> simp [lookup_mapFs ρ fs g]

theorem setField?_mapFs (ρ : Reloc) : ∀ (fs : List (String × GoValue)) (g : String) (v : GoValue),
    setField? (mapFs ρ fs) g (mapV ρ v) = (setField? fs g v).map (mapFs ρ)
  | [], _, _ => rfl
  | (k, w) :: fs, g, v => by
      simp only [mapFs, setField?]
      cases k == g with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false, setField?_mapFs ρ fs g v]
        cases setField? fs g v <;> rfl

mutual
theorem sameKind_mapV (ρ : Reloc) : ∀ (a b : GoValue), sameKind (mapV ρ a) (mapV ρ b) = sameKind a b
  | .arr xs, b => by
      cases b with
      | arr ys => simp only [mapV, sameKind]; exact sameKindList_mapV ρ xs ys
      | hptr i p => obtain ⟨c, q, h⟩ := ρ.cell_hptr i p; simp [mapV, h, sameKind]
      | _ => simp [mapV, sameKind]
  | .strct fs, b => by
      cases b with
      | strct gs => simp only [mapV, sameKind]; exact sameKindFields_mapV ρ fs gs
      | hptr i p => obtain ⟨c, q, h⟩ := ρ.cell_hptr i p; simp [mapV, h, sameKind]
      | _ => simp [mapV, sameKind]
  | .hptr i p, b => by
      obtain ⟨c, q, h⟩ := ρ.cell_hptr i p
      cases b with
      | hptr j r => obtain ⟨c', q', h'⟩ := ρ.cell_hptr j r; simp [mapV, h, h', sameKind]
      | _ => simp [mapV, h, sameKind]
  | .u8 _, b | .u32 _, b | .u64 _, b | .i8 _, b | .i32 _, b | .i64 _, b | .sl _, b
  | .bool _, b | .ptr _, b | .hslice _ _ _ _ _, b | .err _, b | .nilPtr, b
  | .errVal _ _, b | .u16 _, b => by
      cases b with
      | hptr j r => obtain ⟨c', q', h'⟩ := ρ.cell_hptr j r; simp [mapV, h', sameKind]
      | _ => simp [mapV, sameKind]
theorem sameKindList_mapV (ρ : Reloc) : ∀ (xs ys : List GoValue),
    sameKindList (mapVs ρ xs) (mapVs ρ ys) = sameKindList xs ys
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
      simp only [mapVs, sameKindList]; rw [sameKind_mapV ρ x y, sameKindList_mapV ρ xs ys]
theorem sameKindFields_mapV (ρ : Reloc) : ∀ (fs gs : List (String × GoValue)),
    sameKindFields (mapFs ρ fs) (mapFs ρ gs) = sameKindFields fs gs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | (f, x) :: fs, (g, y) :: gs => by
      simp only [mapFs, sameKindFields]; rw [sameKind_mapV ρ x y, sameKindFields_mapV ρ fs gs]
end

mutual
theorem ptrsBelow_mapV (ρ : Reloc) (k k' : Nat) (hk : ∀ j, j < k ↔ j + ρ.shift < k') :
    ∀ (v : GoValue), (mapV ρ v).ptrsBelow k' = v.ptrsBelow k
  | .ptr p => by simp [mapV, GoValue.ptrsBelow, hk]
  | .hptr i p => by
      obtain ⟨c, q, h⟩ := ρ.cell_hptr i p; simp [mapV, h, GoValue.ptrsBelow]
  | .arr es => by simp only [mapV, GoValue.ptrsBelow]; exact ptrsBelowList_mapV ρ k k' hk es
  | .strct fs => by simp only [mapV, GoValue.ptrsBelow]; exact ptrsBelowFields_mapV ρ k k' hk fs
  | .u8 _ | .u32 _ | .u64 _ | .i8 _ | .i32 _ | .i64 _ | .sl _ | .bool _
  | .hslice _ _ _ _ _ | .err _ | .nilPtr | .u16 _ => rfl
  | .errVal _ v => by simp only [mapV, GoValue.ptrsBelow]; exact ptrsBelow_mapV ρ k k' hk v
theorem ptrsBelowList_mapV (ρ : Reloc) (k k' : Nat) (hk : ∀ j, j < k ↔ j + ρ.shift < k') :
    ∀ (es : List GoValue), GoValue.ptrsBelowList k' (mapVs ρ es) = GoValue.ptrsBelowList k es
  | [] => rfl
  | v :: vs => by
      simp only [mapVs, GoValue.ptrsBelowList]
      rw [ptrsBelow_mapV ρ k k' hk v, ptrsBelowList_mapV ρ k k' hk vs]
theorem ptrsBelowFields_mapV (ρ : Reloc) (k k' : Nat) (hk : ∀ j, j < k ↔ j + ρ.shift < k') :
    ∀ (fs : List (String × GoValue)),
      GoValue.ptrsBelowFields k' (mapFs ρ fs) = GoValue.ptrsBelowFields k fs
  | [] => rfl
  | (_, v) :: fs => by
      simp only [mapFs, GoValue.ptrsBelowFields]
      rw [ptrsBelow_mapV ρ k k' hk v, ptrsBelowFields_mapV ρ k k' hk fs]
end

theorem hasPtr_mapV (ρ : Reloc) (v : GoValue) : (mapV ρ v).hasPtr = v.hasPtr := by
  simp only [GoValue.hasPtr]
  rw [ptrsBelow_mapV ρ 0 0 (by intro j; simp) v]

theorem readPath_mapV (ρ : Reloc) : ∀ (p : List Step) (v : GoValue),
    readPath (mapV ρ v) p = (readPath v p).map (mapV ρ)
  | [], _ => rfl
  | s :: p, v => by
      cases v with
      | arr es =>
        cases s with
        | idx i =>
          simp only [mapV, readPath_arr, nth?_mapVs]
          cases nth? es i <;> simp [readPath_mapV ρ p]
        | fld _ => rfl
      | strct fs =>
        cases s with
        | fld g =>
          simp only [mapV, readPath_strct, lookup_mapFs]
          cases fs.lookup g <;> simp [readPath_mapV ρ p]
        | idx _ => rfl
      | hptr i q =>
        obtain ⟨c, q', h⟩ := ρ.cell_hptr i q
        simp only [mapV, h]; cases s <;> rfl
      | _ => cases s <;> rfl

theorem writePath_mapV (ρ : Reloc) : ∀ (p : List Step) (v w : GoValue),
    writePath (mapV ρ v) p (mapV ρ w) = (writePath v p w).map (mapV ρ)
  | [], v, w => by
      simp only [writePath, sameKind_mapV]
      split <;> rfl
  | s :: p, v, w => by
      cases v with
      | arr es =>
        cases s with
        | idx i =>
          cases hx : nth? es i with
          | none => simp [mapV, writePath, nth?_mapVs, hx]
          | some x =>
            have ih := writePath_mapV ρ p x w
            cases h1 : writePath x p w with
            | none => simp [mapV, writePath, nth?_mapVs, hx, ih, h1]
            | some e =>
              have hs := setNth?_mapVs ρ es i e
              cases h2 : setNth? es i e <;> simp [mapV, writePath, nth?_mapVs, hx, ih, h1, h2, hs]
        | fld _ => rfl
      | strct fs =>
        cases s with
        | fld g =>
          cases hx : fs.lookup g with
          | none => simp [mapV, writePath, lookup_mapFs, hx]
          | some x =>
            have ih := writePath_mapV ρ p x w
            cases h1 : writePath x p w with
            | none => simp [mapV, writePath, lookup_mapFs, hx, ih, h1]
            | some e =>
              have hs := setField?_mapFs ρ fs g e
              cases h2 : setField? fs g e <;>
                simp [mapV, writePath, lookup_mapFs, hx, ih, h1, h2, hs]
        | idx _ => rfl
      | hptr i q =>
        obtain ⟨c, q', h⟩ := ρ.cell_hptr i q
        simp only [mapV, h]; cases s <;> rfl
      | _ => cases s <;> rfl

theorem updVar_mapFs (ρ : Reloc) (p : List Step) (v : GoValue) :
    ∀ (env : List (String × GoValue)) (x : String),
      updVar (mapFs ρ env) x (fun w => writePath w p (mapV ρ v)) =
        (updVar env x (fun w => writePath w p v)).map (mapFs ρ)
  | [], _ => rfl
  | (y, w) :: env, x => by
      simp only [mapFs, updVar]
      cases y == x with
      | true =>
        simp only [ite_true, writePath_mapV]
        cases writePath w p v <;> rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false, updVar_mapFs ρ p v env x]
        cases updVar env x (fun w => writePath w p v) <;> rfl

/-! ## Lists -/

theorem nth?_map {α β : Type} (f : α → β) : ∀ (l : List α) (i : Nat),
    nth? (l.map f) i = (nth? l i).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => nth?_map f l i

theorem nth?_append_right {α : Type} : ∀ (A C : List α) (j : Nat),
    nth? (A ++ C) (A.length + j) = nth? C j
  | [], C, j => by simp
  | _ :: A, C, j => by
      rw [List.cons_append, List.length_cons, Nat.add_right_comm]
      exact nth?_append_right A C j

theorem setNth?_append_right {α : Type} : ∀ (A C : List α) (j : Nat) (b : α),
    setNth? (A ++ C) (A.length + j) b = (setNth? C j b).map (A ++ ·)
  | [], C, j, b => by simp
  | a :: A, C, j, b => by
      rw [List.cons_append, List.length_cons, Nat.add_right_comm]
      simp only [setNth?, setNth?_append_right A C j b]
      cases setNth? C j b <;> rfl

theorem setNth?_map {α β : Type} (f : α → β) : ∀ (l : List α) (i : Nat) (b : α),
    setNth? (l.map f) i (f b) = (setNth? l i b).map (List.map f)
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | x :: l, i + 1, b => by
      simp only [List.map_cons, setNth?, setNth?_map f l i b]
      cases setNth? l i b <;> rfl

theorem setNth?_length {α : Type} : ∀ (l : List α) (i : Nat) (b : α) (l' : List α),
    setNth? l i b = some l' → l'.length = l.length
  | [], i, _, _, h => by cases i <;> simp [setNth?] at h
  | _ :: _, 0, _, _, h => by simp only [setNth?, Option.some.injEq] at h; subst h; rfl
  | x :: l, i + 1, b, l', h => by
      cases h2 : setNth? l i b with
      | none => simp [setNth?, h2] at h
      | some t =>
        simp only [setNth?, h2, Option.map_some, Option.some.injEq] at h; subst h
        simp [setNth?_length l i b t h2]

theorem nth?_lt {α : Type} : ∀ (l : List α) (i : Nat) (a : α), nth? l i = some a → i < l.length
  | [], _, _, h => by simp [nth?] at h
  | _ :: _, 0, _, _ => by simp
  | _ :: l, i + 1, a, h => by have := nth?_lt l i a h; simp; omega

theorem nth?_of_lt {α : Type} : ∀ (l : List α) (i : Nat), i < l.length → ∃ a, nth? l i = some a
  | [], _, h => by simp at h
  | a :: _, 0, _ => ⟨a, rfl⟩
  | _ :: l, i + 1, h => nth?_of_lt l i (by simp at h; omega)

/-! ## The relation between a canonical and a real state -/

/-- `sr` is `sc` moved by `ρ`, over the frames `B` below the call and the
    starting heap `H0`: the environment is moved; the canonical frames are
    the empty caller frame and `rest`, and the real frames are `B` and
    `rest` moved; the real heap is `H0` with each canonical cell, moved, put
    at its root; the roots are pairwise disjoint; the store and the package
    variables are the same. -/
structure Rel (ρ : Reloc) (B : List (List (String × GoValue))) (H0 : List GoValue)
    (sc sr : State) : Prop where
  env : sr.env = mapFs ρ sc.env
  frames : ∃ rest, sc.frames = [] :: rest ∧ sr.frames = B ++ rest.map (mapFs ρ)
  blen : B.length = ρ.shift + 1
  heap : putAll (.arr H0) ρ.paths (mapVs ρ sc.heap) = some (.arr sr.heap)
  hlen : sc.heap.length = ρ.roots.length
  disj : pwDisj ρ.paths = true
  store : sr.store = sc.store
  globals : sr.globals = sc.globals

variable {ρ : Reloc} {B : List (List (String × GoValue))} {H0 : List GoValue}

theorem Rel.flen {sc sr : State} (hR : Rel ρ B H0 sc sr) :
    sr.frames.length = sc.frames.length + ρ.shift := by
  obtain ⟨rest, hc, hr⟩ := hR.frames
  rw [hc, hr, List.length_append, hR.blen, List.length_map, List.length_cons]; omega

theorem Rel.frameEnv {sc sr : State} (hR : Rel ρ B H0 sc sr) {k : Nat}
    {env : List (String × GoValue)} {x : String} {w : GoValue}
    (h : frameEnv sc k = some env) (hx : env.lookup x = some w) :
    frameEnv sr (k + ρ.shift) = some (mapFs ρ env) := by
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

theorem Rel.root {sc sr : State} (hR : Rel ρ B H0 sc sr) {i : Nat} {c : GoValue}
    (h : nth? sc.heap i = some c) :
    ∃ c' q, nth? ρ.roots i = some (c', q) ∧ readPath (.arr sr.heap) (.idx c' :: q) = some (mapV ρ c) := by
  have hi := nth?_lt _ _ _ h
  rw [hR.hlen] at hi
  obtain ⟨⟨c', q⟩, hr⟩ := nth?_of_lt ρ.roots i hi
  refine ⟨c', q, hr, ?_⟩
  exact putAll_read ρ.paths _ _ _ i _ _ hR.disj hR.heap
    (by simp [Reloc.paths, nth?_map, hr]) (by simp [nth?_mapVs, h])

theorem readLoc_sim {sc sr : State} (hR : Rel ρ B H0 sc sr) :
    ∀ (l : Loc) (v : GoValue), readLoc sc l = some v → readLoc sr (ρ.loc l) = some (mapV ρ v)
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
        obtain ⟨c', q, hr, hread⟩ := hR.root hc
        have hloc : ρ.loc (.heap i p) = .heap c' (q ++ p) := by
          simp [Reloc.loc, Reloc.cell, hr]
        rw [hloc]
        show readPath (.arr sr.heap) ((.idx c' :: q) ++ p) = _
        rw [readPath_append, hread]
        simp [readPath_mapV, h]

theorem writeLoc_heap (st : State) (c : Nat) (path : List Step) (v : GoValue) :
    writeLoc st (.heap c path) v =
      (writePath (.arr st.heap) (.idx c :: path) v).bind fun
        | .arr h => some { st with heap := h }
        | _ => none := by
  simp only [writeLoc, writePath]
  cases hx : nth? st.heap c with
  | none => simp
  | some x =>
    cases hw : writePath x path v with
    | none => simp [hw]
    | some w => cases hs : setNth? st.heap c w <;> simp [hw, hs]

theorem writeLoc_sim {sc sr : State} (hR : Rel ρ B H0 sc sr) :
    ∀ (l : Loc) (v : GoValue) (sc' : State), writeLoc sc l v = some sc' →
      ∃ sr', writeLoc sr (ρ.loc l) (mapV ρ v) = some sr' ∧ Rel ρ B H0 sc' sr'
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
          refine ⟨_, rfl, ⟨rfl, ⟨rest, hc, hr⟩, hR.blen, hR.heap, hR.hlen, hR.disj, hR.store,
            hR.globals⟩⟩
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
                refine ⟨{ sr with frames := B ++ rest'.map (mapFs ρ) }, ?_, ?_⟩
                · rw [hr, hb, nth?_append_right, nth?_map, hf]
                  simp [updVar_mapFs, hu, setNth?_append_right, setNth?_map, hs]
                · exact ⟨hR.env, ⟨rest', rfl, rfl⟩, hR.blen, hR.heap, hR.hlen, hR.disj, hR.store,
                    hR.globals⟩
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
            obtain ⟨c', q, hr, _⟩ := hR.root hc
            have hloc : ρ.loc (.heap i p) = .heap c' (q ++ p) := by
              simp [Reloc.loc, Reloc.cell, hr]
            rw [hloc, writeLoc_heap]
            have hg : writePath (mapV ρ c) p (mapV ρ v) = some (mapV ρ w) := by
              rw [writePath_mapV, hw]; rfl
            obtain ⟨v'', cs', hm, hcs, hput⟩ :=
              putAll_mod ρ.paths (mapVs ρ sc.heap) (.arr H0) (.arr sr.heap) i (.idx c' :: q)
                (mapV ρ c) (mapV ρ w) (fun a => writePath a p (mapV ρ v)) hR.disj hR.heap
                (by simp [Reloc.paths, nth?_map, hr]) (by simp [nth?_mapVs, hc]) hg
            have hwp : writePath (.arr sr.heap) (.idx c' :: (q ++ p)) (mapV ρ v) = some v'' := by
              rw [writePath_eq_modP, ← List.cons_append, modP_append, ← hm]
              congr 1; funext a; rw [writePath_eq_modP]
            rw [setNth?_mapVs, hs] at hcs
            simp only [Option.map_some, Option.some.injEq] at hcs; subst hcs
            rcases modP_cons hm with ⟨_, _, _, _, H'', _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, h0, _⟩
            · refine ⟨{ sr with heap := H'' }, by rw [hwp]; rfl, ?_⟩
              exact ⟨hR.env, hR.frames, hR.blen, hput, by
                rw [setNth?_length _ _ _ _ hs]; exact hR.hlen, hR.disj, hR.store, hR.globals⟩
            · cases h0

/-! ## What the simulation of expressions and statements uses

  The proofs for expressions and statements below use five facts about the
  relation: the environment is moved, the frame count is shifted, reads and
  writes are carried over, and replacing the environment keeps the relation.
  They are stated for any relation with these facts (`RelOps`), and `Rel` is
  one (`Rel.ops`); Compose/RelocAlloc.lean has another. -/

/-- The facts about a relation `RR` between canonical and real states that the
    simulation of expressions and statements uses. -/
structure RelOps (ρ : Reloc) (RR : State → State → Prop) : Prop where
  env : ∀ {sc sr : State}, RR sc sr → sr.env = mapFs ρ sc.env
  flen : ∀ {sc sr : State}, RR sc sr → sr.frames.length = sc.frames.length + ρ.shift
  read : ∀ {sc sr : State}, RR sc sr → ∀ (l : Loc) (v : GoValue), readLoc sc l = some v →
    readLoc sr (ρ.loc l) = some (mapV ρ v)
  write : ∀ {sc sr : State}, RR sc sr → ∀ (l : Loc) (v : GoValue) (sc' : State),
    writeLoc sc l v = some sc' → ∃ sr', writeLoc sr (ρ.loc l) (mapV ρ v) = some sr' ∧ RR sc' sr'
  withEnv : ∀ {sc sr : State}, RR sc sr → ∀ (env : List (String × GoValue)),
    RR { sc with env := env } { sr with env := mapFs ρ env }

theorem Rel.ops : RelOps ρ (Rel ρ B H0) :=
  ⟨fun hR => hR.env, fun hR => hR.flen, fun hR => readLoc_sim hR, fun hR => writeLoc_sim hR,
    fun hR _ => ⟨rfl, hR.frames, hR.blen, hR.heap, hR.hlen, hR.disj, hR.store, hR.globals⟩⟩

/-! ## Scalar operations -/

/-- A pointer, an array, a struct or an error of a declared integer type
    (through its payload): the values `mapV` may change. -/
def isRef : GoValue → Bool
  | .ptr _ | .hptr _ _ | .arr _ | .strct _ | .errVal _ _ => true
  | _ => false

theorem mapV_of_not_isRef (ρ : Reloc) (v : GoValue) (h : isRef v = false) : mapV ρ v = v := by
  cases v <;> simp_all [isRef, mapV]

theorem isRef_mapV (ρ : Reloc) (v : GoValue) : isRef (mapV ρ v) = isRef v := by
  cases v with
  | hptr i p => obtain ⟨c, q, h⟩ := ρ.cell_hptr i p; simp [mapV, h, isRef]
  | _ => simp [mapV, isRef]

/-- The operators the fiat code applies to words. -/
def arithOp : GoBinOp → Bool
  | .xor | .and | .or | .andNot | .add | .sub | .mul => true
  | _ => false

theorem eqOp_arith {op : GoBinOp} (hop : arithOp op = true) (x : Option Bool) : eqOp op x = none := by
  cases x <;> cases op <;> simp_all [arithOp, eqOp]

theorem binVal_isRef {op : GoBinOp} (hop : arithOp op = true) (a b : GoValue)
    (h : isRef a = true ∨ isRef b = true) : binVal op a b = none := by
  cases a <;> cases b <;> simp_all [isRef, binVal, eqOp_arith hop]
  all_goals (cases op <;> simp_all [arithOp])

theorem applyIntOp_notRef {α : Type} {ops : IntOps α} {wrap : α → GoValue} {op : GoBinOp}
    {x y : α} {r : GoValue} (hw : ∀ z, isRef (wrap z) = false)
    (h : applyIntOp ops wrap op x y = some r) : isRef r = false := by
  cases op <;> simp only [applyIntOp, Option.some.injEq, reduceCtorEq] at h
  all_goals first
    | (subst h; first | exact hw _ | rfl)
    | (cases hd : ops.div x y <;> simp [hd] at h; subst h; exact hw _)
    | (cases hm : ops.mod x y <;> simp [hm] at h; subst h; exact hw _)

theorem binVal_notRef {op : GoBinOp} (hop : arithOp op = true) {a b r : GoValue}
    (h : binVal op a b = some r) : isRef r = false := by
  cases a <;> cases b <;> simp only [binVal, reduceCtorEq] at h
  all_goals first
    | exact applyIntOp_notRef (fun _ => rfl) h
    | (simp [eqOp_arith hop] at h)
    | (cases op <;> simp [arithOp] at hop <;> simp at h <;> (subst h; rfl))
    | (cases op <;> simp [arithOp] at hop <;> simp at h)

theorem binVal_mapV {op : GoBinOp} (hop : arithOp op = true) (ρ : Reloc) (a b : GoValue) :
    binVal op (mapV ρ a) (mapV ρ b) = binVal op a b := by
  by_cases h : isRef a = true ∨ isRef b = true
  · rw [binVal_isRef hop a b h, binVal_isRef hop _ _ (by rwa [isRef_mapV, isRef_mapV])]
  · simp only [not_or, Bool.not_eq_true] at h
    rw [mapV_of_not_isRef ρ a h.1, mapV_of_not_isRef ρ b h.2]

theorem coerceLit_mapV (ρ : Reloc) (n : Nat) (v : GoValue) :
    coerceLit n (mapV ρ v) = coerceLit n v := by
  cases v with
  | hptr i p => obtain ⟨c, q, h⟩ := ρ.cell_hptr i p; simp [mapV, h, coerceLit]
  | _ => simp [mapV, coerceLit]

theorem coerceLit_notRef {n : Nat} {v r : GoValue} (h : coerceLit n v = some r) : isRef r = false := by
  cases v <;> simp only [coerceLit] at h <;> (try split at h) <;> simp at h <;> subst h <;> rfl

theorem coerceLitToType_notRef {t : GoType} {n : Nat} {r : GoValue}
    (h : coerceLitToType t n = some r) : isRef r = false := by
  cases t <;> simp only [coerceLitToType, reduceCtorEq] at h <;> exact coerceLit_notRef h

theorem convVal_mapV (ρ : Reloc) (t : GoType) (v : GoValue) : convVal t (mapV ρ v) = convVal t v := by
  by_cases h : isRef v = true
  · cases v with
    | hptr i p => obtain ⟨c, q, hc⟩ := ρ.cell_hptr i p; simp only [mapV, hc]; cases t <;> rfl
    | ptr _ => cases t <;> rfl
    | arr _ => cases t <;> rfl
    | strct _ => cases t <;> rfl
    | errVal _ _ => cases t <;> rfl
    | _ => simp [isRef] at h
  · rw [mapV_of_not_isRef ρ v (by simpa using h)]

theorem convVal_notRef {t : GoType} {v r : GoValue} (h : convVal t v = some r) : isRef r = false := by
  cases t <;> cases v <;> simp [convVal] at h <;> subst h <;> rfl

theorem bnotVal_mapV (ρ : Reloc) (v : GoValue) : bnotVal (mapV ρ v) = bnotVal v := by
  cases v with
  | hptr i p => obtain ⟨c, q, h⟩ := ρ.cell_hptr i p; simp [mapV, h, bnotVal]
  | _ => simp [mapV, bnotVal]

theorem bnotVal_notRef {v r : GoValue} (h : bnotVal v = some r) : isRef r = false := by
  cases v <;> simp [bnotVal] at h <;> subst h <;> rfl

theorem mapV_replicate_u64 (ρ : Reloc) (n : Nat) :
    mapV ρ (.arr (List.replicate n (.u64 0))) = .arr (List.replicate n (.u64 0)) := by
  simp only [mapV]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, mapVs, ih, mapV]

/-! ## Expressions -/

mutual
/-- The expressions of the fiat field code: variables, untyped constants,
    conversions, `^x`, the word operators of `arithOp`, loads and addresses
    of `fragP` places, and pointer conversions to `*[n]uint64`. -/
def fragE : GoExpr → Bool
  | .var _ => true
  | .lit _ => true
  | .conv _ e => fragE e
  | .bnot e => fragE e
  | .bin op l r => arithOp op && fragE l && fragE r
  | .load p => fragP p
  | .addr p => fragP p
  | .convPtr (.ptr (.array _ .uint64)) e => fragE e
  | _ => false
/-- The places of the fiat field code: a variable, a constant index or a
    field of one, and the target of a variable holding a pointer. -/
def fragP : GoPlace → Bool
  | .var _ => true
  | .idx p (.lit _) => fragP p
  | .fld p _ => fragP p
  | .deref (.var _) => true
  | _ => false
end

theorem natOperand_lit (n : Nat) (ev ev' : Option GoValue) :
    natOperand (.lit n) ev = natOperand (.lit n) ev' := rfl

theorem bin_sim {sc sr : State} {op : GoBinOp} (hop : arithOp op = true) {l r : GoExpr}
    (ihl : ∀ v, evalExpr sc l = some v → evalExpr sr l = some (mapV ρ v))
    (ihr : ∀ v, evalExpr sc r = some v → evalExpr sr r = some (mapV ρ v)) {v : GoValue}
    (h : (match litLike l, litLike r with
          | some _, some _ => none
          | some n, none => do
              let rv ← evalExpr sc r
              binVal op (← coerceLit n rv) rv
          | none, some n => do
              let lv ← evalExpr sc l
              binVal op lv (← coerceLit n lv)
          | none, none => do binVal op (← evalExpr sc l) (← evalExpr sc r)) = some v) :
    (match litLike l, litLike r with
      | some _, some _ => none
      | some n, none => do
          let rv ← evalExpr sr r
          binVal op (← coerceLit n rv) rv
      | none, some n => do
          let lv ← evalExpr sr l
          binVal op lv (← coerceLit n lv)
      | none, none => do binVal op (← evalExpr sr l) (← evalExpr sr r)) = some (mapV ρ v) := by
  have hsc : ∀ (a b : GoValue), binVal op a b = some v →
      binVal op (mapV ρ a) (mapV ρ b) = some (mapV ρ v) := fun a b hab => by
    rw [binVal_mapV hop, hab, mapV_of_not_isRef ρ v (binVal_notRef hop hab)]
  cases hl : litLike l with
  | none =>
    cases hr : litLike r with
    | none =>
      simp only [hl, hr] at h ⊢
      cases hb : evalExpr sc l with
      | none => simp [hb] at h
      | some a =>
        cases hc : evalExpr sc r with
        | none => simp [hb, hc] at h
        | some b =>
          simp only [hb, hc, Option.bind_eq_bind, Option.bind_some] at h
          simp only [ihl a hb, ihr b hc, Option.bind_eq_bind, Option.bind_some]
          exact hsc a b h
    | some n =>
      simp only [hl, hr] at h ⊢
      cases hb : evalExpr sc l with
      | none => simp [hb] at h
      | some a =>
        simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
        cases hc : coerceLit n a with
        | none => simp [hc] at h
        | some b =>
          simp only [hc, Option.bind_eq_bind, Option.bind_some] at h
          simp only [ihl a hb, coerceLit_mapV, hc, Option.bind_eq_bind, Option.bind_some]
          rw [← mapV_of_not_isRef ρ b (coerceLit_notRef hc)]
          exact hsc a b h
  | some n =>
    cases hr : litLike r with
    | none =>
      simp only [hl, hr] at h ⊢
      cases hc : evalExpr sc r with
      | none => simp [hc] at h
      | some b =>
        simp only [hc, Option.bind_eq_bind, Option.bind_some] at h
        cases hb : coerceLit n b with
        | none => simp [hb] at h
        | some a =>
          simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
          simp only [ihr b hc, coerceLit_mapV, hb, Option.bind_eq_bind, Option.bind_some]
          rw [← mapV_of_not_isRef ρ a (coerceLit_notRef hb)]
          exact hsc a b h
    | some _ => simp [hl, hr] at h

mutual
theorem evalExpr_simG {RR : State → State → Prop} (hS : RelOps ρ RR) {sc sr : State}
    (hR : RR sc sr) :
    ∀ (e : GoExpr), fragE e = true → ∀ v, evalExpr sc e = some v → evalExpr sr e = some (mapV ρ v)
  | .var x, _, v, h => by
      simp only [evalExpr] at h ⊢; rw [hS.env hR, lookup_mapFs, h]; rfl
  | .lit _, _, v, h => by simp [evalExpr] at h
  | .conv t e, hf, v, h => by
      simp only [fragE] at hf
      have ih := evalExpr_simG hS hR e hf
      simp only [evalExpr] at h ⊢
      cases hl : litLike e with
      | some n =>
        simp only [hl] at h ⊢
        rw [h, mapV_of_not_isRef ρ v (coerceLitToType_notRef h)]
      | none =>
        simp only [hl] at h ⊢
        cases he : evalExpr sc e with
        | none => simp [he] at h
        | some w =>
          simp only [he, Option.bind_eq_bind, Option.bind_some] at h
          rw [ih w he]; simp only [Option.bind_eq_bind, Option.bind_some]
          rw [convVal_mapV, h, mapV_of_not_isRef ρ v (convVal_notRef h)]
  | .bnot e, hf, v, h => by
      simp only [fragE] at hf
      have ih := evalExpr_simG hS hR e hf
      simp only [evalExpr] at h ⊢
      cases he : evalExpr sc e with
      | none => simp [he] at h
      | some w =>
        simp only [he, Option.bind_eq_bind, Option.bind_some] at h
        rw [ih w he]; simp only [Option.bind_eq_bind, Option.bind_some]
        rw [bnotVal_mapV, h, mapV_of_not_isRef ρ v (bnotVal_notRef h)]
  | .bin op l r, hf, v, h => by
      simp only [fragE, Bool.and_eq_true] at hf
      obtain ⟨⟨hop, hl⟩, hr⟩ := hf
      have ihl := evalExpr_simG hS hR l hl
      have ihr := evalExpr_simG hS hR r hr
      cases op <;> simp [arithOp] at hop <;> simp only [evalExpr] at h ⊢ <;>
        exact bin_sim rfl ihl ihr h
  | .load p, hf, v, h => by
      simp only [fragE] at hf
      have ih := resolvePlace_simG hS hR p hf
      simp only [evalExpr] at h ⊢
      cases hp : resolvePlace sc p with
      | none => simp [hp] at h
      | some l =>
        simp only [hp, Option.bind_eq_bind, Option.bind_some] at h
        rw [ih l hp]; simp only [Option.bind_eq_bind, Option.bind_some]
        exact hS.read hR l v h
  | .addr p, hf, v, h => by
      simp only [fragE] at hf
      have ih := resolvePlace_simG hS hR p hf
      simp only [evalExpr] at h ⊢
      cases hp : resolvePlace sc p with
      | none => simp [hp] at h
      | some l =>
        simp only [hp, Option.bind_eq_bind, Option.bind_some] at h
        cases hr : readLoc sc l with
        | none => simp [hr] at h
        | some w =>
          simp only [hr, Option.bind_eq_bind, Option.bind_some] at h
          rw [ih l hp]; simp only [Option.bind_eq_bind, Option.bind_some]
          rw [hS.read hR l w hr]; simp only [Option.bind_eq_bind, Option.bind_some]
          simp only [Option.some.injEq] at h
          rw [← h, loc_toValue]
  | .convPtr t e, hf, v, h => by
      match t, hf with
      | .ptr (.array n .uint64), hf =>
        simp only [fragE] at hf
        have ih := evalExpr_simG hS hR e hf
        simp only [evalExpr] at h ⊢
        cases he : evalExpr sc e with
        | none => simp [he] at h
        | some w =>
          simp only [he, Option.bind_eq_bind, Option.bind_some] at h
          rw [ih w he]; simp only [Option.bind_eq_bind, Option.bind_some]
          simp only [convPtrVal, zeroVal] at h ⊢
          cases w with
          | ptr q =>
            simp only [mapV] at h ⊢
            cases hr : readLoc sc (.frame q) with
            | none => simp [hr] at h
            | some u =>
              have hr' := hS.read hR (.frame q) u hr
              simp only [Reloc.loc] at hr'
              simp [hr] at h; simp [hr']
              rw [← mapV_replicate_u64 ρ n, sameKind_mapV]; simp only [h.1, ite_true]; rw [← h.2]; exact ⟨trivial, rfl⟩
          | hptr c p =>
            obtain ⟨c', q', hc⟩ := ρ.cell_hptr c p
            have hl : ρ.loc (.heap c p) = .heap c' q' := by simp [Reloc.loc, hc]
            simp only [mapV, hc] at h ⊢
            cases hr : readLoc sc (.heap c p) with
            | none => simp [hr] at h
            | some u =>
              have hr' := hS.read hR (.heap c p) u hr
              rw [hl] at hr'
              simp [hr] at h; simp [hr']
              rw [← mapV_replicate_u64 ρ n, sameKind_mapV]; simp only [h.1, ite_true]; rw [← h.2]
              simp [mapV, hc]
          | _ => simp at h
  | .neg _, hf, _, _ | .index _ _, hf, _, _ | .len _, hf, _, _ | .min2 _ _, hf, _, _
  | .newObj _, hf, _, _ | .strctLit _, hf, _, _ | .global _, hf, _, _ | .slice _ _ _, hf, _, _
  | .cap _, hf, _, _ | .makeSlice _ _, hf, _, _ | .errNew _, hf, _, _ | .errNil, hf, _, _
  | .sliceLit _ _, hf, _, _ | .boolLit _, hf, _, _ => by simp [fragE] at hf
theorem resolvePlace_simG {RR : State → State → Prop} (hS : RelOps ρ RR) {sc sr : State}
    (hR : RR sc sr) :
    ∀ (p : GoPlace), fragP p = true → ∀ l, resolvePlace sc p = some l →
      resolvePlace sr p = some (ρ.loc l)
  | .var x, _, l, h => by
      simp only [resolvePlace, Option.some.injEq] at h ⊢; subst h
      simp [Reloc.loc, hS.flen hR]
  | .idx p (.lit n), hf, l, h => by
      simp only [fragP] at hf
      have ih := resolvePlace_simG hS hR p hf
      simp only [resolvePlace] at h ⊢
      cases hp : resolvePlace sc p with
      | none => simp [hp] at h
      | some l0 =>
        simp only [hp, Option.bind_eq_bind, Option.bind_some] at h
        rw [ih l0 hp]; simp only [Option.bind_eq_bind, Option.bind_some]
        rw [natOperand_lit n _ (evalExpr sc (.lit n))]
        cases hn : natOperand (.lit n) (evalExpr sc (.lit n)) with
        | none => simp [hn] at h
        | some k => simp [hn] at h ⊢; rw [← h, loc_push]
  | .fld p f, hf, l, h => by
      simp only [fragP] at hf
      have ih := resolvePlace_simG hS hR p hf
      simp only [resolvePlace] at h ⊢
      cases hp : resolvePlace sc p with
      | none => simp [hp] at h
      | some l0 =>
        simp only [hp, Option.bind_eq_bind, Option.bind_some] at h
        simp only [Option.some.injEq] at h; subst h
        rw [ih l0 hp, loc_push]; rfl
  | .deref (.var x), _, l, h => by
      simp only [resolvePlace, evalExpr] at h ⊢
      rw [hS.env hR, lookup_mapFs]
      cases hx : sc.env.lookup x with
      | none => simp [hx] at h
      | some w =>
        simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
        cases w with
        | ptr q => simp at h; subst h; simp [mapV, Reloc.loc]
        | hptr c p =>
          simp at h; subst h
          obtain ⟨c', q', hc⟩ := ρ.cell_hptr c p
          simp [mapV, hc, Reloc.loc]
        | _ => simp at h
  | .idx _ (.var _), hf, _, _ | .idx _ (.bnot _), hf, _, _ | .idx _ (.neg _), hf, _, _
  | .idx _ (.bin _ _ _), hf, _, _ | .idx _ (.conv _ _), hf, _, _ | .idx _ (.index _ _), hf, _, _
  | .idx _ (.len _), hf, _, _ | .idx _ (.min2 _ _), hf, _, _ | .idx _ (.addr _), hf, _, _
  | .idx _ (.load _), hf, _, _ | .idx _ (.newObj _), hf, _, _ | .idx _ (.strctLit _), hf, _, _
  | .idx _ (.global _), hf, _, _ | .idx _ (.slice _ _ _), hf, _, _ | .idx _ (.cap _), hf, _, _
  | .idx _ (.makeSlice _ _), hf, _, _ | .idx _ (.errNew _), hf, _, _ | .idx _ .errNil, hf, _, _
  | .idx _ (.convPtr _ _), hf, _, _ | .idx _ (.sliceLit _ _), hf, _, _
  | .idx _ (.boolLit _), hf, _, _ => by simp [fragP] at hf
  | .deref (.lit _), hf, _, _ | .deref (.bnot _), hf, _, _ | .deref (.neg _), hf, _, _
  | .deref (.bin _ _ _), hf, _, _ | .deref (.conv _ _), hf, _, _ | .deref (.index _ _), hf, _, _
  | .deref (.len _), hf, _, _ | .deref (.min2 _ _), hf, _, _ | .deref (.addr _), hf, _, _
  | .deref (.load _), hf, _, _ | .deref (.newObj _), hf, _, _ | .deref (.strctLit _), hf, _, _
  | .deref (.global _), hf, _, _ | .deref (.slice _ _ _), hf, _, _ | .deref (.cap _), hf, _, _
  | .deref (.makeSlice _ _), hf, _, _ | .deref (.errNew _), hf, _, _ | .deref .errNil, hf, _, _
  | .deref (.convPtr _ _), hf, _, _ | .deref (.sliceLit _ _), hf, _, _
  | .deref (.boolLit _), hf, _, _ | .sliceIdx _ _, hf, _, _ => by simp [fragP] at hf
end

theorem evalExpr_sim {sc sr : State} (hR : Rel ρ B H0 sc sr) :
    ∀ (e : GoExpr), fragE e = true → ∀ v, evalExpr sc e = some v → evalExpr sr e = some (mapV ρ v) :=
  evalExpr_simG Rel.ops hR

theorem resolvePlace_sim {sc sr : State} (hR : Rel ρ B H0 sc sr) :
    ∀ (p : GoPlace), fragP p = true → ∀ l, resolvePlace sc p = some l →
      resolvePlace sr p = some (ρ.loc l) :=
  resolvePlace_simG Rel.ops hR

/-! ## Statements -/

/-- A target of a `math/bits` tuple in the fiat code: `_` or a variable. -/
def fragT : Option GoPlace → Bool
  | none => true
  | some (.var _) => true
  | some _ => false

/-- The statements of the fiat field code, calling only functions named in
    `names`. -/
def fragS (names : List String) : GoStmt → Bool
  | .define _ e => fragE e
  | .varDecl _ .uint64 => true
  | .tuple lhs _ args => lhs.all fragT && args.all fragE
  | .call f args => names.contains f && args.all fragE
  | .store p e => fragP p && fragE e
  | .ret e => fragE e
  | _ => false

/-- A flow with its returned value moved. -/
def mapFlow (ρ : Reloc) : Flow → Flow
  | .fallthrough => .fallthrough
  | .returned v => .returned (v.map (mapV ρ))
  | .broke => .broke

/-- Two `Calls` agree, through `ρ`, on the functions named in `names`: a
    canonical call that returns gives the moved result in the real state,
    with the states still related and the frame count unchanged. -/
def CallsSim (ρ : Reloc) (B : List (List (String × GoValue))) (H0 : List GoValue)
    (names : List String) (cc cr : Calls) : Prop :=
  ∀ f, names.contains f = true → ∀ args sc sr r sc', Rel ρ B H0 sc sr →
    cc f args sc = .ok (r, sc') →
    ∃ sr', cr f (args.map (mapV ρ)) sr = .ok (r.map (mapV ρ), sr') ∧ Rel ρ B H0 sc' sr' ∧
      sc'.frames.length = sc.frames.length

/-- `CallsSim` for any relation `RR`, for the calls whose canonical state
    after satisfies `P`. -/
def CallsSimG (ρ : Reloc) (RR : State → State → Prop) (P : State → Prop) (names : List String)
    (cc cr : Calls) : Prop :=
  ∀ f, names.contains f = true → ∀ args sc sr r sc', RR sc sr →
    cc f args sc = .ok (r, sc') → P sc' →
    ∃ sr', cr f (args.map (mapV ρ)) sr = .ok (r.map (mapV ρ), sr') ∧ RR sc' sr' ∧
      sc'.frames.length = sc.frames.length

theorem writeLoc_flen {st st' : State} {l : Loc} {v : GoValue} (h : writeLoc st l v = some st') :
    st'.frames.length = st.frames.length := by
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
          | some fs => simp [hf, hu, hs] at h; subst h; exact setNth?_length _ _ _ _ hs
  | heap c path =>
    rw [writeLoc_heap] at h
    cases hw : writePath (.arr st.heap) (.idx c :: path) v with
    | none => simp [hw] at h
    | some w => cases w <;> simp [hw] at h; subst h; rfl

theorem evalRhs_frag (st : State) : ∀ (e : GoExpr), fragE e = true →
    evalRhs st e = (evalExpr st e).map (fun v => (v, st))
  | .var _, _ | .lit _, _ | .conv _ _, _ | .bnot _, _ | .bin _ _ _, _ | .load _, _ | .addr _, _
  | .convPtr _ _, _ => rfl
  | .neg _, hf | .index _ _, hf | .len _, hf | .min2 _ _, hf | .newObj _, hf | .strctLit _, hf
  | .global _, hf | .slice _ _ _, hf | .cap _, hf | .makeSlice _ _, hf | .errNew _, hf
  | .errNil, hf | .sliceLit _ _, hf | .boolLit _, hf => by simp [fragE] at hf

theorem reqNoPtr_mapV (ρ : Reloc) {v w : GoValue} (h : reqNoPtr v = .ok w) :
    reqNoPtr (mapV ρ v) = .ok (mapV ρ w) := by
  unfold reqNoPtr at h ⊢
  rw [hasPtr_mapV]
  split at h
  · simp at h
  · simp at h; subst h; rw [if_neg (by assumption)]

theorem reqRet_mapVG {RR : State → State → Prop} (hS : RelOps ρ RR) {sc sr : State}
    (hR : RR sc sr) {v w : GoValue}
    (h : reqRet sc v = .ok w) : reqRet sr (mapV ρ v) = .ok (mapV ρ w) := by
  unfold reqRet at h ⊢
  rw [ptrsBelow_mapV ρ sc.frames.length sr.frames.length (by intro j; rw [hS.flen hR]; omega)]
  split at h
  · simp at h; subst h; rw [if_pos (by assumption)]
  · simp at h

theorem evalArgs_simG {RR : State → State → Prop} (hS : RelOps ρ RR) {sc sr : State}
    (hR : RR sc sr) : ∀ (args : List GoExpr),
    args.all fragE = true → ∀ vs, evalArgs sc args = some vs →
      evalArgs sr args = some (vs.map (mapV ρ))
  | [], _, vs, h => by simp only [evalArgs, Option.some.injEq] at h; subst h; rfl
  | e :: es, hf, vs, h => by
      simp only [List.all_cons, Bool.and_eq_true] at hf
      simp only [evalArgs] at h ⊢
      cases he : evalExpr sc e with
      | none => simp [he] at h
      | some v =>
        cases hs : evalArgs sc es with
        | none => simp [he, hs] at h
        | some ws =>
          simp [he, hs] at h; subst h
          simp [evalExpr_simG hS hR e hf.1 v he, evalArgs_simG hS hR es hf.2 ws hs]

theorem u64Args_simG {RR : State → State → Prop} (hS : RelOps ρ RR) {sc sr : State}
    (hR : RR sc sr) : ∀ (args : List GoExpr),
    args.all fragE = true → ∀ ws, u64Args sc args = some ws → u64Args sr args = some ws
  | [], _, ws, h => h
  | e :: es, hf, ws, h => by
      simp only [List.all_cons, Bool.and_eq_true] at hf
      have hu : ∀ w, u64Arg sc e = some w → u64Arg sr e = some w := by
        intro w hw
        unfold u64Arg at hw ⊢
        cases hl : litLike e with
        | some n => simpa [hl] using hw
        | none =>
          simp only [hl] at hw ⊢
          cases he : evalExpr sc e with
          | none => simp [he] at hw
          | some v =>
            rw [evalExpr_simG hS hR e hf.1 v he]
            cases v <;> simp [he] at hw
            subst hw; rfl
      simp only [u64Args] at h ⊢
      cases h1 : u64Arg sc e with
      | none => simp [h1] at h
      | some w =>
        cases h2 : u64Args sc es with
        | none => simp [h1, h2] at h
        | some ws' => simp [h1, h2] at h; subst h; simp [hu w h1, u64Args_simG hS hR es hf.2 ws' h2]

theorem resolveTargets_simG {RR : State → State → Prop} (hS : RelOps ρ RR) {sc sr : State}
    (hR : RR sc sr) : ∀ (lhs : List (Option GoPlace)),
    lhs.all fragT = true → ∀ qs, resolveTargets sc lhs = some qs →
      resolveTargets sr lhs = some (qs.map (Option.map ρ.loc))
  | [], _, qs, h => by simp only [resolveTargets, Option.some.injEq] at h; subst h; rfl
  | none :: ts, hf, qs, h => by
      simp only [List.all_cons, Bool.and_eq_true] at hf
      simp only [resolveTargets] at h ⊢
      cases hs : resolveTargets sc ts with
      | none => simp [hs] at h
      | some qs' => simp [hs] at h; subst h; simp [resolveTargets_simG hS hR ts hf.2 qs' hs]
  | some p :: ts, hf, qs, h => by
      simp only [List.all_cons, Bool.and_eq_true] at hf
      have hp : fragP p = true := by
        cases p <;> simp_all [fragT, fragP]
      simp only [resolveTargets] at h ⊢
      cases h1 : resolvePlace sc p with
      | none => simp [h1] at h
      | some l =>
        cases hs : resolveTargets sc ts with
        | none => simp [h1, hs] at h
        | some qs' =>
          simp [h1, hs] at h; subst h
          simp [resolvePlace_simG hS hR p hp l h1, resolveTargets_simG hS hR ts hf.2 qs' hs]

theorem writeTarget_simG {RR : State → State → Prop} (hS : RelOps ρ RR) {sc sr : State}
    (hR : RR sc sr) (q : Option Loc) (v : GoValue)
    {sc' : State} (h : writeTarget sc q v = some sc') :
    ∃ sr', writeTarget sr (q.map ρ.loc) (mapV ρ v) = some sr' ∧ RR sc' sr' ∧
      sc'.frames.length = sc.frames.length := by
  cases q with
  | none => simp only [writeTarget, Option.some.injEq] at h; subst h; exact ⟨sr, rfl, hR, rfl⟩
  | some l =>
    simp only [writeTarget] at h
    obtain ⟨sr', h1, h2⟩ := hS.write hR l v sc' h
    exact ⟨sr', h1, h2, writeLoc_flen h⟩

theorem Rel.withEnv {sc sr : State} (hR : Rel ρ B H0 sc sr) (env : List (String × GoValue)) :
    Rel ρ B H0 { sc with env := env } { sr with env := mapFs ρ env } :=
  ⟨rfl, hR.frames, hR.blen, hR.heap, hR.hlen, hR.disj, hR.store, hR.globals⟩

theorem evalStmt_simG {RR : State → State → Prop} (hS : RelOps ρ RR) {P : State → Prop}
    {names : List String} {cc cr : Calls} (hc : CallsSimG ρ RR P names cc cr)
    {sc sr : State} (hR : RR sc sr) :
    ∀ (s : GoStmt), fragS names s = true → ∀ sc' fl, evalStmt sc s cc = .ok (sc', fl) → P sc' →
      ∃ sr', evalStmt sr s cr = .ok (sr', mapFlow ρ fl) ∧ RR sc' sr' ∧
        sc'.frames.length = sc.frames.length
  | .define x e, hf, sc', fl, h, _ => by
      simp only [fragS] at hf
      simp only [evalStmt, evalRhs_frag sc e hf] at h
      simp only [evalStmt, evalRhs_frag sr e hf]
      cases he : evalExpr sc e with
      | none => simp [he, reqVal, bind, Except.bind] at h
      | some v =>
        rw [evalExpr_simG hS hR e hf v he]
        cases hp : reqNoPtr v with
        | error _ => simp [he, hp, reqVal, bind, Except.bind] at h
        | ok w =>
          simp [he, hp, reqVal, bind, Except.bind] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨{ sr with env := mapFs ρ ((x, w) :: sc.env) }, ?_, hS.withEnv hR _, rfl⟩
          simp [reqVal, bind, Except.bind, reqNoPtr_mapV ρ hp, mapFs, hS.env hR, mapFlow]
  | .varDecl x t, hf, sc', fl, h, _ => by
      match t, hf with
      | .uint64, _ =>
        simp [evalStmt, zeroVal, reqVal, bind, Except.bind] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨{ sr with env := mapFs ρ ((x, .u64 0) :: sc.env) }, ?_, hS.withEnv hR _, rfl⟩
        simp [evalStmt, zeroVal, reqVal, bind, Except.bind, mapFs, hS.env hR, mapV, mapFlow]
  | .tuple lhs b args, hf, sc', fl, h, _ => by
      simp only [fragS, Bool.and_eq_true] at hf
      simp only [evalStmt] at h ⊢
      cases hu : u64Args sc args with
      | none => simp [hu, reqVal, bind, Except.bind] at h
      | some ws =>
        cases ha : applyBuiltin b ws with
        | none => simp [hu, ha, reqVal, bind, Except.bind] at h
        | some r =>
          cases hq : resolveTargets sc lhs with
          | none => simp [hu, ha, hq, reqVal, bind, Except.bind] at h
          | some qs =>
            rw [u64Args_simG hS hR args hf.2 ws hu, resolveTargets_simG hS hR lhs hf.1 qs hq]
            match qs with
            | [q1, q2] =>
              cases h1 : writeTarget sc q1 (.u64 r.1) with
              | none => simp [hu, ha, hq, h1, reqVal, bind, Except.bind] at h
              | some st1 =>
                cases h2 : writeTarget st1 q2 (.u64 r.2) with
                | none => simp [hu, ha, hq, h1, h2, reqVal, bind, Except.bind] at h
                | some st2 =>
                  simp [hu, ha, hq, h1, h2, reqVal, bind, Except.bind] at h
                  obtain ⟨rfl, rfl⟩ := h
                  obtain ⟨sr1, k1, R1, l1⟩ := writeTarget_simG hS hR q1 _ h1
                  obtain ⟨sr2, k2, R2, l2⟩ := writeTarget_simG hS R1 q2 _ h2
                  refine ⟨sr2, ?_, R2, by rw [l2, l1]⟩
                  simp only [mapV] at k1 k2
                  simp [ha, k1, k2, reqVal, bind, Except.bind, mapFlow]
            | [] => simp [hu, ha, hq, reqVal, bind, Except.bind] at h
            | [_] => simp [hu, ha, hq, reqVal, bind, Except.bind] at h
            | _ :: _ :: _ :: _ => simp [hu, ha, hq, reqVal, bind, Except.bind] at h
  | .call f args, hf, sc', fl, h, hP => by
      simp only [fragS, Bool.and_eq_true] at hf
      simp only [evalStmt] at h ⊢
      cases hv : evalArgs sc args with
      | none => simp [hv, reqVal, bind, Except.bind] at h
      | some vs =>
        cases hk : cc f vs sc with
        | error _ => simp [hv, hk, reqVal, bind, Except.bind] at h
        | ok res =>
          obtain ⟨r, st'⟩ := res
          simp [hv, hk, reqVal, bind, Except.bind] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨sr', k, R, l⟩ := hc f hf.1 vs sc sr r st' hR hk hP
          refine ⟨sr', ?_, R, l⟩
          simp [evalArgs_simG hS hR args hf.2 vs hv, k, reqVal, bind, Except.bind, mapFlow]
  | .store p e, hf, sc', fl, h, _ => by
      simp only [fragS, Bool.and_eq_true] at hf
      simp only [evalStmt, evalRhs_frag sc e hf.2] at h
      simp only [evalStmt, evalRhs_frag sr e hf.2]
      cases he : evalExpr sc e with
      | none => simp [he, reqVal, bind, Except.bind] at h
      | some v =>
        rw [evalExpr_simG hS hR e hf.2 v he]
        cases hp : reqNoPtr v with
        | error _ => simp [he, hp, reqVal, bind, Except.bind] at h
        | ok w =>
          cases hl : resolvePlace sc p with
          | none => simp [he, hp, hl, reqVal, bind, Except.bind] at h
          | some l =>
            cases hw : writeLoc sc l w with
            | none => simp [he, hp, hl, hw, reqVal, bind, Except.bind] at h
            | some st' =>
              simp [he, hp, hl, hw, reqVal, bind, Except.bind] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨sr', k, R⟩ := hS.write hR l w st' hw
              refine ⟨sr', ?_, R, writeLoc_flen hw⟩
              simp [reqVal, bind, Except.bind, reqNoPtr_mapV ρ hp,
                resolvePlace_simG hS hR p hf.1 l hl, k, mapFlow]
  | .ret e, hf, sc', fl, h, _ => by
      simp only [fragS] at hf
      simp only [evalStmt] at h ⊢
      cases he : evalExpr sc e with
      | none => simp [he, reqVal, bind, Except.bind] at h
      | some v =>
        cases hp : reqRet sc v with
        | error _ => simp [he, hp, reqVal, bind, Except.bind] at h
        | ok w =>
          simp [he, hp, reqVal, bind, Except.bind] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨sr, ?_, hR, rfl⟩
          simp [evalExpr_simG hS hR e hf v he, reqVal, bind, Except.bind, reqRet_mapVG hS hR hp, mapFlow]
  | .assign _ _, hf, _, _, _, _ | .assignIdx _ _ _, hf, _, _, _, _ | .compound _ _ _, hf, _, _, _, _
  | .ifReturn _ _, hf, _, _, _, _ | .ifPanic _ _, hf, _, _, _, _ | .forCount _ _ _, hf, _, _, _, _
  | .retVoid, hf, _, _, _, _ | .callTo _ _ _, hf, _, _, _, _ | .brk, hf, _, _, _, _ | .brkIf _, hf, _, _, _, _
  | .forRange _ _ _ _, hf, _, _, _, _ | .store2 _ _ _ _, hf, _, _, _, _ | .copyTo _ _ _, hf, _, _, _, _
  | .varDeclHeap _ _, hf, _, _, _, _ | .ifElse _ _ _, hf, _, _, _, _
  | .forCond _ _, hf, _, _, _, _ | .appendTo _ _ _, hf, _, _, _, _
  | .appendSpread _ _ _, hf, _, _, _, _ | .storeN _ _, hf, _, _, _, _
  | .defineN _ _, hf, _, _, _, _ => by simp [fragS] at hf

theorem reqRet_mapV {sc sr : State} (hR : Rel ρ B H0 sc sr) {v w : GoValue}
    (h : reqRet sc v = .ok w) : reqRet sr (mapV ρ v) = .ok (mapV ρ w) :=
  reqRet_mapVG Rel.ops hR h

theorem evalArgs_sim {sc sr : State} (hR : Rel ρ B H0 sc sr) : ∀ (args : List GoExpr),
    args.all fragE = true → ∀ vs, evalArgs sc args = some vs →
      evalArgs sr args = some (vs.map (mapV ρ)) :=
  evalArgs_simG Rel.ops hR

theorem u64Args_sim {sc sr : State} (hR : Rel ρ B H0 sc sr) : ∀ (args : List GoExpr),
    args.all fragE = true → ∀ ws, u64Args sc args = some ws → u64Args sr args = some ws :=
  u64Args_simG Rel.ops hR

theorem resolveTargets_sim {sc sr : State} (hR : Rel ρ B H0 sc sr) : ∀ (lhs : List (Option GoPlace)),
    lhs.all fragT = true → ∀ qs, resolveTargets sc lhs = some qs →
      resolveTargets sr lhs = some (qs.map (Option.map ρ.loc)) :=
  resolveTargets_simG Rel.ops hR

theorem writeTarget_sim {sc sr : State} (hR : Rel ρ B H0 sc sr) (q : Option Loc) (v : GoValue)
    {sc' : State} (h : writeTarget sc q v = some sc') :
    ∃ sr', writeTarget sr (q.map ρ.loc) (mapV ρ v) = some sr' ∧ Rel ρ B H0 sc' sr' ∧
      sc'.frames.length = sc.frames.length :=
  writeTarget_simG Rel.ops hR q v h

theorem evalStmt_sim {names : List String} {cc cr : Calls} (hc : CallsSim ρ B H0 names cc cr)
    {sc sr : State} (hR : Rel ρ B H0 sc sr) :
    ∀ (s : GoStmt), fragS names s = true → ∀ sc' fl, evalStmt sc s cc = .ok (sc', fl) →
      ∃ sr', evalStmt sr s cr = .ok (sr', mapFlow ρ fl) ∧ Rel ρ B H0 sc' sr' ∧
        sc'.frames.length = sc.frames.length :=
  fun s hf sc' fl h => evalStmt_simG (P := fun _ => True) Rel.ops
    (fun f hf' args sc sr r sc' hR h _ => hc f hf' args sc sr r sc' hR h) hR s hf sc' fl h trivial

theorem evalStmtList_sim {names : List String} {cc cr : Calls} (hc : CallsSim ρ B H0 names cc cr) :
    ∀ (ss : List GoStmt) {sc sr : State}, Rel ρ B H0 sc sr → ss.all (fragS names) = true →
      ∀ sc' fl, evalStmtList sc ss cc = .ok (sc', fl) →
      ∃ sr', evalStmtList sr ss cr = .ok (sr', mapFlow ρ fl) ∧ Rel ρ B H0 sc' sr' ∧
        sc'.frames.length = sc.frames.length
  | [], sc, sr, hR, _, sc', fl, h => by
      simp only [evalStmtList] at h; cases h
      exact ⟨sr, by simp [evalStmtList, mapFlow], hR, rfl⟩
  | s :: ss, sc, sr, hR, hf, sc', fl, h => by
      simp only [List.all_cons, Bool.and_eq_true] at hf
      simp only [evalStmtList] at h ⊢
      cases hs : evalStmt sc s cc with
      | error _ => simp [hs, bind, Except.bind] at h
      | ok res =>
        obtain ⟨st1, fl1⟩ := res
        obtain ⟨sr1, k1, R1, l1⟩ := evalStmt_sim hc hR s hf.1 st1 fl1 hs
        rw [k1]
        cases fl1 with
        | returned v =>
          simp [hs, bind, Except.bind] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨sr1, by simp [bind, Except.bind, mapFlow], R1, l1⟩
        | fallthrough =>
          simp [hs, bind, Except.bind] at h
          obtain ⟨sr2, k2, R2, l2⟩ := evalStmtList_sim hc ss R1 hf.2 sc' fl h
          exact ⟨sr2, by simp [bind, Except.bind, mapFlow, k2], R2, by rw [l2, l1]⟩
        | broke =>
          by_cases hl : s.isLoop
          · simp [hs, hl, bind, Except.bind] at h
            obtain ⟨sr2, k2, R2, l2⟩ := evalStmtList_sim hc ss R1 hf.2 sc' fl h
            exact ⟨sr2, by simp [bind, Except.bind, mapFlow, hl, k2], R2, by rw [l2, l1]⟩
          · simp [hs, hl, bind, Except.bind] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨sr1, by simp [bind, Except.bind, mapFlow, hl], R1, l1⟩

theorem evalStmts_sim {names : List String} {cc cr : Calls} (hc : CallsSim ρ B H0 names cc cr)
    (ss : List GoStmt) {sc sr : State} (hR : Rel ρ B H0 sc sr) (hf : ss.all (fragS names) = true)
    {sc' : State} {v : Option GoValue} (h : evalStmts sc ss cc = .ok (sc', v)) :
    ∃ sr', evalStmts sr ss cr = .ok (sr', v.map (mapV ρ)) ∧ Rel ρ B H0 sc' sr' ∧
      sc'.frames.length = sc.frames.length := by
  simp only [evalStmts] at h ⊢
  cases hs : evalStmtList sc ss cc with
  | error _ => simp [hs, bind, Except.bind] at h
  | ok res =>
    obtain ⟨st1, fl⟩ := res
    obtain ⟨sr1, k1, R1, l1⟩ := evalStmtList_sim hc ss hR hf st1 fl hs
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

theorem bindParams_map (ρ : Reloc) : ∀ (names : List String) (args : List GoValue),
    bindParams names (args.map (mapV ρ)) = (bindParams names args).map (mapFs ρ)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, a :: as => by
      simp only [List.map_cons, bindParams, bindParams_map ρ ps as]
      cases bindParams ps as <;> rfl

theorem exists_concat {α : Type} : ∀ (l : List α), l ≠ [] → ∃ init last, l = init ++ [last]
  | [], h => absurd rfl h
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: l, _ => by
      obtain ⟨i, x, h⟩ := exists_concat (b :: l) (by simp)
      exact ⟨a :: i, x, by rw [h]; rfl⟩

theorem unsnoc?_concat {α : Type} : ∀ (l : List α) (a : α), unsnoc? (l ++ [a]) = some (l, a)
  | [], _ => rfl
  | [x], a => rfl
  | x :: y :: l, a => by
      have ih := unsnoc?_concat (y :: l) a
      simp only [List.cons_append] at ih ⊢
      simp only [unsnoc?, ih]; rfl

theorem invoke_sim {names : List String} {cc cr : Calls} (hc : CallsSim ρ B H0 names cc cr)
    (prog : Program) (f : String) (fn : GoFunc) (hfn : prog.lookup f = some fn)
    (hb : fn.body.all (fragS names) = true) {sc sr : State} (hR : Rel ρ B H0 sc sr)
    {args : List GoValue} {r : Option GoValue} {sc' : State}
    (h : invoke prog cc f args sc = .ok (r, sc')) :
    ∃ sr', invoke prog cr f (args.map (mapV ρ)) sr = .ok (r.map (mapV ρ), sr') ∧
      Rel ρ B H0 sc' sr' ∧ sc'.frames.length = sc.frames.length := by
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
      have R0 : Rel ρ B H0 { sc with env := env, frames := sc.frames ++ [sc.env] }
          { sr with env := mapFs ρ env, frames := sr.frames ++ [sr.env] } :=
        ⟨rfl, ⟨rest ++ [sc.env], by simp [hcf], by simp [hrf, hR.env]⟩, hR.blen, hR.heap, hR.hlen,
          hR.disj, hR.store, hR.globals⟩
      cases he : evalStmts { sc with env := env, frames := sc.frames ++ [sc.env] } fn.body cc with
      | error _ => simp [he] at h
      | ok res =>
        obtain ⟨st2, v⟩ := res
        obtain ⟨sr2, k, R2, l2⟩ := evalStmts_sim hc fn.body R0 hb he
        rw [k]
        obtain ⟨rest2, hc2, hr2⟩ := R2.frames
        have hlen2 : rest2.length = rest.length + 1 := by
          have := l2; rw [hc2] at this; simp [hcf] at this; omega
        obtain ⟨init, last, hil⟩ : ∃ init last, rest2 = init ++ [last] := by
          have hne : rest2 ≠ [] := by intro h0; simp [h0] at hlen2
          exact exists_concat rest2 hne
        have hu1 : unsnoc? st2.frames = some ([] :: init, last) := by
          rw [hc2, hil, ← List.cons_append, unsnoc?_concat]
        have hu2 : unsnoc? sr2.frames = some (B ++ init.map (mapFs ρ), mapFs ρ last) := by
          rw [hr2, hil, List.map_append, ← List.append_assoc]; exact unsnoc?_concat _ _
        simp only [he, hu1] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨{ sr2 with env := mapFs ρ last, frames := B ++ init.map (mapFs ρ) }, ?_, ?_, ?_⟩
        · simp [hu2]
        · exact ⟨rfl, ⟨init, rfl, rfl⟩, R2.blen, R2.heap, R2.hlen, R2.disj, R2.store, R2.globals⟩
        · simp only [List.length_cons]; rw [hcf]; simp only [List.length_cons]
          have : init.length + 1 = rest2.length := by rw [hil]; simp
          omega

/-- The functions named in `names` are in `prog`, and each body is fiat code
    calling only functions named in `names`. -/
def FragProg (prog : Program) (names : List String) : Prop :=
  ∀ f, names.contains f = true → ∃ fn, prog.lookup f = some fn ∧ fn.body.all (fragS names) = true

/-- The decidable form of `FragProg`. -/
def fragProg (prog : Program) (names : List String) : Bool :=
  names.all fun f =>
    match prog.lookup f with
    | some fn => fn.body.all (fragS names)
    | none => false

theorem FragProg.of_check {prog : Program} {names : List String} (h : fragProg prog names = true) :
    FragProg prog names := by
  intro f hf
  simp only [fragProg, List.all_eq_true] at h
  have := h f (by simpa using hf)
  cases hl : prog.lookup f with
  | none => simp [hl] at this
  | some fn => exact ⟨fn, rfl, by simpa [hl] using this⟩

theorem callWith_sim {prog : Program} {names : List String} (hp : FragProg prog names) :
    ∀ n, CallsSim ρ B H0 names (callWith prog n) (callWith prog n)
  | 0 => fun _ _ _ _ _ _ _ _ h => by simp [callWith] at h
  | n + 1 => fun f hf _ _ _ _ _ hR h => by
      obtain ⟨fn, hfn, hb⟩ := hp f hf
      exact invoke_sim (callWith_sim hp n) prog f fn hfn hb hR h

/-- A call of a fiat function made from any real state `st` is the call made
    from the canonical state holding just `cells`, with every location moved:
    canonical cell `i` is real cell `roots[i]`, and canonical frames sit on
    top of `st`'s. The real state after it is `st` with a new heap, which is
    `st`'s heap with each final canonical cell put at its root, and the
    canonical run's store and package variables. -/
theorem invoke_top {prog : Program} {names : List String} (hp : FragProg prog names)
    (n : Nat) (f : String) (fn : GoFunc) (hfn : prog.lookup f = some fn)
    (hb : fn.body.all (fragS names) = true) (st : State) (roots : List (Nat × List Step))
    (cells : List GoValue) (args : List GoValue)
    (hdisj : pwDisj (Reloc.paths ⟨st.frames.length, roots⟩) = true)
    (hlen : cells.length = roots.length)
    (hput : putAll (.arr st.heap) (Reloc.paths ⟨st.frames.length, roots⟩)
      (mapVs ⟨st.frames.length, roots⟩ cells) = some (.arr st.heap))
    {r : Option GoValue} {sc' : State}
    (h : invoke prog (callWith prog n) f args
      { env := [], store := st.store, frames := [], heap := cells, globals := st.globals } =
        .ok (r, sc')) :
    ∃ H', invoke prog (callWith prog n) f (args.map (mapV ⟨st.frames.length, roots⟩)) st =
        .ok (r.map (mapV ⟨st.frames.length, roots⟩),
          { st with heap := H', store := sc'.store, globals := sc'.globals }) ∧
      putAll (.arr st.heap) (Reloc.paths ⟨st.frames.length, roots⟩)
        (mapVs ⟨st.frames.length, roots⟩ sc'.heap) = some (.arr H') := by
  let ρ : Reloc := ⟨st.frames.length, roots⟩
  have hc : CallsSim ρ (st.frames ++ [st.env]) st.heap names (callWith prog n) (callWith prog n) :=
    callWith_sim hp n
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
      have R0 : Rel ρ (st.frames ++ [st.env]) st.heap
          { env := env, store := st.store, frames := [[]], heap := cells, globals := st.globals }
          { st with env := mapFs ρ env, frames := st.frames ++ [st.env] } :=
        ⟨rfl, ⟨[], rfl, by simp⟩, by simp [ρ], hput, hlen, hdisj, rfl, rfl⟩
      cases he : evalStmts
          { env := env, store := st.store, frames := [[]], heap := cells, globals := st.globals }
          fn.body (callWith prog n) with
      | error _ => simp [he] at h
      | ok res =>
        obtain ⟨st2, v⟩ := res
        obtain ⟨sr2, k, R2, l2⟩ := evalStmts_sim hc fn.body R0 hb he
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
        refine ⟨sr2.heap, ?_, R2.heap⟩
        simp only [hu2]
        have hs := R2.store
        have hg := R2.globals
        cases st; cases sr2; simp_all <;> rfl

/-! ## The same functions in two programs

  Fiat code calls only the functions named in `names`, so two programs that
  give those names the same functions run it alike. This carries a result
  about the field program to a program that contains it, such as the point
  program. -/

theorem evalStmt_congr {names : List String} {c1 c2 : Calls}
    (hc : ∀ f, names.contains f = true → c1 f = c2 f) :
    ∀ (s : GoStmt), fragS names s = true → ∀ st, evalStmt st s c1 = evalStmt st s c2
  | .call f args, hf, st => by
      simp only [fragS, Bool.and_eq_true] at hf
      simp only [evalStmt, hc f hf.1]
  | .define _ _, _, _ | .varDecl _ _, _, _ | .tuple _ _ _, _, _ | .store _ _, _, _
  | .ret _, _, _ => rfl
  | .assign _ _, hf, _ | .assignIdx _ _ _, hf, _ | .compound _ _ _, hf, _
  | .ifReturn _ _, hf, _ | .ifPanic _ _, hf, _ | .forCount _ _ _, hf, _
  | .retVoid, hf, _ | .callTo _ _ _, hf, _ | .brk, hf, _ | .brkIf _, hf, _
  | .forRange _ _ _ _, hf, _ | .store2 _ _ _ _, hf, _ | .copyTo _ _ _, hf, _
  | .varDeclHeap _ _, hf, _ | .ifElse _ _ _, hf, _ | .forCond _ _, hf, _
  | .appendTo _ _ _, hf, _ | .appendSpread _ _ _, hf, _ | .storeN _ _, hf, _
  | .defineN _ _, hf, _ => by simp [fragS] at hf

theorem evalStmtList_congr {names : List String} {c1 c2 : Calls}
    (hc : ∀ f, names.contains f = true → c1 f = c2 f) :
    ∀ (ss : List GoStmt), ss.all (fragS names) = true → ∀ st,
      evalStmtList st ss c1 = evalStmtList st ss c2
  | [], _, _ => rfl
  | s :: ss, hf, st => by
      simp only [List.all_cons, Bool.and_eq_true] at hf
      simp only [evalStmtList, evalStmt_congr hc s hf.1 st]
      cases evalStmt st s c2 with
      | error _ => rfl
      | ok res =>
        obtain ⟨st', fl⟩ := res
        cases fl with
        | returned _ => rfl
        | fallthrough => simp only [bind, Except.bind]; exact evalStmtList_congr hc ss hf.2 st'
        | broke =>
          simp only [bind, Except.bind]
          split
          · exact evalStmtList_congr hc ss hf.2 st'
          · rfl

theorem callWith_congr {p1 p2 : Program} {names : List String} (hp : FragProg p1 names)
    (hl : ∀ f, names.contains f = true → p1.lookup f = p2.lookup f) :
    ∀ n f, names.contains f = true → callWith p1 n f = callWith p2 n f
  | 0, _, _ => rfl
  | n + 1, f, hf => by
      funext args st
      obtain ⟨fn, hfn, hb⟩ := hp f hf
      have ih : ∀ g, names.contains g = true → callWith p1 n g = callWith p2 n g :=
        fun g hg => callWith_congr hp hl n g hg
      show invoke p1 (callWith p1 n) f args st = invoke p2 (callWith p2 n) f args st
      unfold invoke
      rw [← hl f hf, hfn]
      simp only [reqVal, bind, Except.bind]
      split
      · rfl
      · cases bindParams (fn.params.map Prod.fst) args with
        | none => rfl
        | some env =>
          simp only
          rw [evalStmts, evalStmts, evalStmtList_congr ih fn.body hb]

theorem lookup_append_none {α : Type} {A B : List (String × α)} {f : String}
    (h : A.lookup f = none) : (A ++ B).lookup f = B.lookup f := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    obtain ⟨k, v⟩ := x
    simp only [List.cons_append, List.lookup] at h ⊢
    cases hk : f == k with
    | true => simp [hk] at h
    | false => simp only [hk] at h ⊢; exact ih h

theorem lookup_append_some {α : Type} {A B : List (String × α)} {f : String} {v : α}
    (h : A.lookup f = some v) : (A ++ B).lookup f = some v := by
  induction A with
  | nil => simp at h
  | cons x A ih =>
    obtain ⟨k, w⟩ := x
    simp only [List.cons_append, List.lookup] at h ⊢
    split at h
    · simp_all
    · simp_all

end Go.Compose
