/-
  Compose/Paths.lean — reading and changing a value along a path.

  The evaluator reads a location with `readPath` and writes one with
  `writePath` (Go/Semantics.lean). A heap location `(c, path)` is the path
  `idx c :: path` into the heap read as one array value, so heap and value
  locations are handled alike here.

  `modP v q f` applies `f` to the value at path `q` inside `v` and puts the
  result back; `writePath` is `modP` with a same-kind check at the end
  (`writePath_eq_modP`). The lemmas say how reads and changes at two paths
  interact: at the same path a change is read back, at disjoint paths
  (`disj`, neither a prefix of the other) they do not see each other and
  commute. `putAll v qs cs` puts each value of `cs` at the matching path of
  `qs`, in order.
-/
import GoFips140Lean.Go.Semantics

namespace Go.Compose

open Go

/-! ## Lists by position -/

theorem nth?_setNth? {α : Type} : ∀ (l : List α) (i j : Nat) (b : α) (l' : List α),
    setNth? l i b = some l' → nth? l' j = if i = j then some b else nth? l j
  | [], i, _, _, _, h => by cases i <;> simp [setNth?] at h
  | a :: as, 0, j, b, l', h => by
      simp only [setNth?, Option.some.injEq] at h; subst h
      cases j <;> simp [nth?]
  | a :: as, i + 1, j, b, l', h => by
      cases h2 : setNth? as i b with
      | none => simp [setNth?, h2] at h
      | some t =>
        simp only [setNth?, h2, Option.map_some, Option.some.injEq] at h; subst h
        cases j with
        | zero => simp [nth?]
        | succ j => simp [nth?, nth?_setNth? as i j b t h2]

theorem setNth?_of_nth? {α : Type} : ∀ (l : List α) (i : Nat) (a b : α),
    nth? l i = some a → ∃ l', setNth? l i b = some l'
  | [], _, _, _, h => by simp [nth?] at h
  | _ :: as, 0, _, b, _ => ⟨b :: as, rfl⟩
  | x :: as, i + 1, a, b, h => by
      obtain ⟨t, ht⟩ := setNth?_of_nth? as i a b h
      exact ⟨x :: t, by simp [setNth?, ht]⟩

theorem setNth?_self {α : Type} : ∀ (l : List α) (i : Nat) (a : α),
    nth? l i = some a → setNth? l i a = some l
  | [], _, _, h => by simp [nth?] at h
  | _ :: _, 0, _, h => by simp only [nth?, Option.some.injEq] at h; subst h; rfl
  | x :: as, i + 1, a, h => by simp [setNth?, setNth?_self as i a h]

theorem setNth?_setNth? {α : Type} : ∀ (l : List α) (i : Nat) (b c : α) (l' : List α),
    setNth? l i b = some l' → setNth? l' i c = setNth? l i c
  | [], i, _, _, _, h => by cases i <;> simp [setNth?] at h
  | _ :: _, 0, _, _, _, h => by simp only [setNth?, Option.some.injEq] at h; subst h; rfl
  | x :: as, i + 1, b, c, l', h => by
      cases h2 : setNth? as i b with
      | none => simp [setNth?, h2] at h
      | some t =>
        simp only [setNth?, h2, Option.map_some, Option.some.injEq] at h; subst h
        simp [setNth?, setNth?_setNth? as i b c t h2]

/-- Two writes at different positions, both succeeding, in either order. -/
theorem setNth?_diamond {α : Type} : ∀ (l : List α) (i j : Nat) (b c : α) (l1 l2 : List α),
    i ≠ j → setNth? l i b = some l1 → setNth? l j c = some l2 →
    ∃ w, setNth? l1 j c = some w ∧ setNth? l2 i b = some w
  | [], i, _, _, _, _, _, _, h, _ => by cases i <;> simp [setNth?] at h
  | x :: as, 0, 0, _, _, _, _, hij, _, _ => absurd rfl hij
  | x :: as, 0, j + 1, b, c, l1, l2, _, h1, h2 => by
      simp only [setNth?, Option.some.injEq] at h1; subst h1
      cases h3 : setNth? as j c with
      | none => simp [setNth?, h3] at h2
      | some t =>
        simp only [setNth?, h3, Option.map_some, Option.some.injEq] at h2; subst h2
        exact ⟨b :: t, by simp [setNth?, h3], rfl⟩
  | x :: as, i + 1, 0, b, c, l1, l2, _, h1, h2 => by
      simp only [setNth?, Option.some.injEq] at h2; subst h2
      cases h3 : setNth? as i b with
      | none => simp [setNth?, h3] at h1
      | some t =>
        simp only [setNth?, h3, Option.map_some, Option.some.injEq] at h1; subst h1
        exact ⟨c :: t, rfl, by simp [setNth?, h3]⟩
  | x :: as, i + 1, j + 1, b, c, l1, l2, hij, h1, h2 => by
      cases h3 : setNth? as i b with
      | none => simp [setNth?, h3] at h1
      | some t1 =>
      cases h4 : setNth? as j c with
      | none => simp [setNth?, h4] at h2
      | some t2 =>
        simp only [setNth?, h3, Option.map_some, Option.some.injEq] at h1; subst h1
        simp only [setNth?, h4, Option.map_some, Option.some.injEq] at h2; subst h2
        obtain ⟨w, hw1, hw2⟩ := setNth?_diamond as i j b c t1 t2 (by omega) h3 h4
        exact ⟨x :: w, by simp [setNth?, hw1], by simp [setNth?, hw2]⟩

/-! ## Fields by name -/

theorem lookup_setField? : ∀ (fs : List (String × GoValue)) (f g : String) (v : GoValue)
    (fs' : List (String × GoValue)),
    setField? fs f v = some fs' → fs'.lookup g = if f = g then some v else fs.lookup g
  | [], _, _, _, _, h => by simp [setField?] at h
  | (k, w) :: rest, f, g, v, fs', h => by
      by_cases hk : k = f
      · subst hk
        simp only [setField?, beq_self_eq_true, ite_true, Option.some.injEq] at h; subst h
        by_cases hg : k = g
        · subst hg; simp [List.lookup]
        · have : (g == k) = false := by simp; exact fun e => hg e.symm
          simp [List.lookup, this, hg]
      · have hkf : (k == f) = false := by simp [hk]
        cases h2 : setField? rest f v with
        | none => simp [setField?, hkf, h2] at h
        | some t =>
          simp only [setField?, hkf, h2, Bool.false_eq_true, ite_false, Option.map_some,
            Option.some.injEq] at h
          subst h
          have ih := lookup_setField? rest f g v t h2
          by_cases hg : g = k
          · subst hg
            have : f ≠ g := fun e => hk e.symm
            simp [List.lookup, this]
          · have : (g == k) = false := by simp [hg]
            simp [List.lookup, this, ih]

theorem setField?_of_lookup : ∀ (fs : List (String × GoValue)) (f : String) (a b : GoValue),
    fs.lookup f = some a → ∃ fs', setField? fs f b = some fs'
  | [], _, _, _, h => by simp [List.lookup] at h
  | (k, w) :: rest, f, a, b, h => by
      by_cases hk : k = f
      · subst hk; exact ⟨(k, b) :: rest, by simp [setField?]⟩
      · have hfk : (f == k) = false := by simp; exact fun e => hk e.symm
        have hkf : (k == f) = false := by simp [hk]
        simp only [List.lookup, hfk] at h
        obtain ⟨t, ht⟩ := setField?_of_lookup rest f a b h
        exact ⟨(k, w) :: t, by simp [setField?, hkf, ht]⟩

theorem setField?_self : ∀ (fs : List (String × GoValue)) (f : String) (a : GoValue),
    fs.lookup f = some a → setField? fs f a = some fs
  | [], _, _, h => by simp [List.lookup] at h
  | (k, w) :: rest, f, a, h => by
      by_cases hk : k = f
      · subst hk
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h; subst h
        simp [setField?]
      · have hfk : (f == k) = false := by simp; exact fun e => hk e.symm
        have hkf : (k == f) = false := by simp [hk]
        simp only [List.lookup, hfk] at h
        simp [setField?, hkf, setField?_self rest f a h]

theorem setField?_setField? : ∀ (fs : List (String × GoValue)) (f : String) (b c : GoValue)
    (fs' : List (String × GoValue)),
    setField? fs f b = some fs' → setField? fs' f c = setField? fs f c
  | [], _, _, _, _, h => by simp [setField?] at h
  | (k, w) :: rest, f, b, c, fs', h => by
      by_cases hk : k = f
      · subst hk
        simp only [setField?, beq_self_eq_true, ite_true, Option.some.injEq] at h; subst h
        simp [setField?]
      · have hkf : (k == f) = false := by simp [hk]
        cases h2 : setField? rest f b with
        | none => simp [setField?, hkf, h2] at h
        | some t =>
          simp only [setField?, hkf, h2, Bool.false_eq_true, ite_false, Option.map_some,
            Option.some.injEq] at h
          subst h
          simp [setField?, hkf, setField?_setField? rest f b c t h2]

theorem setField?_diamond : ∀ (fs : List (String × GoValue)) (f g : String) (b c : GoValue)
    (fs1 fs2 : List (String × GoValue)),
    f ≠ g → setField? fs f b = some fs1 → setField? fs g c = some fs2 →
    ∃ w, setField? fs1 g c = some w ∧ setField? fs2 f b = some w
  | [], _, _, _, _, _, _, _, h, _ => by simp [setField?] at h
  | (k, w) :: rest, f, g, b, c, fs1, fs2, hfg, h1, h2 => by
      by_cases hkf : k = f
      · subst hkf
        have hkg : (k == g) = false := by simp [hfg]
        simp only [setField?, beq_self_eq_true, ite_true, Option.some.injEq] at h1; subst h1
        cases h3 : setField? rest g c with
        | none => simp [setField?, hkg, h3] at h2
        | some t =>
          simp only [setField?, hkg, h3, Bool.false_eq_true, ite_false, Option.map_some,
            Option.some.injEq] at h2
          subst h2
          exact ⟨(k, b) :: t, by simp [setField?, hkg, h3], by simp [setField?]⟩
      · by_cases hkg : k = g
        · subst hkg
          have hkf' : (k == f) = false := by simp [hkf]
          simp only [setField?, beq_self_eq_true, ite_true, Option.some.injEq] at h2; subst h2
          cases h3 : setField? rest f b with
          | none => simp [setField?, hkf', h3] at h1
          | some t =>
            simp only [setField?, hkf', h3, Bool.false_eq_true, ite_false, Option.map_some,
              Option.some.injEq] at h1
            subst h1
            exact ⟨(k, c) :: t, by simp [setField?], by simp [setField?, hkf', h3]⟩
        · have hkf' : (k == f) = false := by simp [hkf]
          have hkg' : (k == g) = false := by simp [hkg]
          cases h3 : setField? rest f b with
          | none => simp [setField?, hkf', h3] at h1
          | some t1 =>
          cases h4 : setField? rest g c with
          | none => simp [setField?, hkg', h4] at h2
          | some t2 =>
            simp only [setField?, hkf', h3, Bool.false_eq_true, ite_false, Option.map_some,
              Option.some.injEq] at h1
            simp only [setField?, hkg', h4, Bool.false_eq_true, ite_false, Option.map_some,
              Option.some.injEq] at h2
            subst h1; subst h2
            obtain ⟨u, hu1, hu2⟩ := setField?_diamond rest f g b c t1 t2 hfg h3 h4
            exact ⟨(k, w) :: u, by simp [setField?, hkg', hu1], by simp [setField?, hkf', hu2]⟩

/-! ## Changing a value along a path -/

/-- Apply `f` to the value at path `q` inside `v`, and put the result back. -/
def modP : GoValue → List Step → (GoValue → Option GoValue) → Option GoValue
  | v, [], f => f v
  | .arr es, .idx i :: rest, f => do
      let e ← modP (← nth? es i) rest f
      return .arr (← setNth? es i e)
  | .strct fs, .fld g :: rest, f => do
      let e ← modP (← fs.lookup g) rest f
      return .strct (← setField? fs g e)
  | _, _ :: _, _ => none

/-- The last step of `writePath`: replace a value by one of the same kind. -/
def wleaf (w : GoValue) (old : GoValue) : Option GoValue :=
  if sameKind old w then some w else none

theorem writePath_eq_modP : ∀ (p : List Step) (v w : GoValue),
    writePath v p w = modP v p (wleaf w)
  | [], v, w => by simp [writePath, modP, wleaf]
  | s :: p, v, w => by
      cases v <;> cases s <;> simp [writePath, modP, writePath_eq_modP p]

theorem readPath_arr (es : List GoValue) (i : Nat) (q : List Step) :
    readPath (.arr es) (.idx i :: q) = (nth? es i).bind (fun x => readPath x q) := rfl

theorem readPath_strct (fs : List (String × GoValue)) (g : String) (q : List Step) :
    readPath (.strct fs) (.fld g :: q) = (fs.lookup g).bind (fun x => readPath x q) := rfl

theorem readPath_append : ∀ (q p : List Step) (v : GoValue),
    readPath v (q ++ p) = (readPath v q).bind (fun a => readPath a p)
  | [], p, v => by simp [readPath]
  | s :: q, p, v => by
      cases v <;> cases s <;> simp [readPath, readPath_append q p, Option.bind_assoc]

theorem modP_append : ∀ (q p : List Step) (v : GoValue) (f : GoValue → Option GoValue),
    modP v (q ++ p) f = modP v q (fun a => modP a p f)
  | [], p, v, f => by simp [modP]
  | s :: q, p, v, f => by
      cases v <;> cases s <;> simp [modP, modP_append q p]

/-- What a successful change at `s :: q` is made of. -/
theorem modP_cons {v : GoValue} {s : Step} {q : List Step} {f : GoValue → Option GoValue}
    {v' : GoValue} (h : modP v (s :: q) f = some v') :
    (∃ es i x e es', v = .arr es ∧ s = .idx i ∧ nth? es i = some x ∧ modP x q f = some e ∧
        setNth? es i e = some es' ∧ v' = .arr es') ∨
    (∃ fs g x e fs', v = .strct fs ∧ s = .fld g ∧ fs.lookup g = some x ∧ modP x q f = some e ∧
        setField? fs g e = some fs' ∧ v' = .strct fs') := by
  cases v <;> cases s <;> simp only [modP, reduceCtorEq] at h
  case arr.idx es i =>
    left
    cases hx : nth? es i with
    | none => simp [hx] at h
    | some x =>
      cases he : modP x q f with
      | none => simp [hx, he] at h
      | some e =>
        cases hs : setNth? es i e with
        | none => simp [hx, he, hs] at h
        | some es' =>
          simp [hx, he, hs] at h
          exact ⟨es, i, x, e, es', rfl, rfl, hx, he, hs, by cases h; rfl⟩
  case strct.fld fs g =>
    right
    cases hx : fs.lookup g with
    | none => simp [hx] at h
    | some x =>
      cases he : modP x q f with
      | none => simp [hx, he] at h
      | some e =>
        cases hs : setField? fs g e with
        | none => simp [hx, he, hs] at h
        | some fs' =>
          simp [hx, he, hs] at h
          exact ⟨fs, g, x, e, fs', rfl, rfl, hx, he, hs, by cases h; rfl⟩
  all_goals simp at h

theorem modP_arr_of {es : List GoValue} {i : Nat} {q : List Step} {f : GoValue → Option GoValue}
    {x e : GoValue} {es' : List GoValue} (hx : nth? es i = some x) (he : modP x q f = some e)
    (hs : setNth? es i e = some es') : modP (.arr es) (.idx i :: q) f = some (.arr es') := by
  simp [modP, hx, he, hs]

theorem modP_strct_of {fs : List (String × GoValue)} {g : String} {q : List Step}
    {f : GoValue → Option GoValue} {x e : GoValue} {fs' : List (String × GoValue)}
    (hx : fs.lookup g = some x) (he : modP x q f = some e) (hs : setField? fs g e = some fs') :
    modP (.strct fs) (.fld g :: q) f = some (.strct fs') := by
  simp [modP, hx, he, hs]

/-- What a successful read at `s :: q` is made of. -/
theorem readPath_cons {v : GoValue} {s : Step} {q : List Step} {a : GoValue}
    (h : readPath v (s :: q) = some a) :
    (∃ es i x, v = .arr es ∧ s = .idx i ∧ nth? es i = some x ∧ readPath x q = some a) ∨
    (∃ fs g x, v = .strct fs ∧ s = .fld g ∧ fs.lookup g = some x ∧ readPath x q = some a) := by
  cases v <;> cases s <;> simp only [readPath, reduceCtorEq] at h
  case arr.idx es i =>
    left
    cases hx : nth? es i with
    | none => simp [hx] at h
    | some x => simp only [hx, Option.bind_some] at h; exact ⟨es, i, x, rfl, rfl, hx, h⟩
  case strct.fld fs g =>
    right
    cases hx : fs.lookup g with
    | none => simp [hx] at h
    | some x => simp only [hx, Option.bind_some] at h; exact ⟨fs, g, x, rfl, rfl, hx, h⟩
  all_goals simp at h

/-- A change is read back where it was made. -/
theorem readPath_modP : ∀ (q : List Step) (v : GoValue) (f : GoValue → Option GoValue)
    (v' : GoValue), modP v q f = some v' →
    ∃ a b, readPath v q = some a ∧ f a = some b ∧ readPath v' q = some b
  | [], v, f, v', h => ⟨v, v', rfl, h, rfl⟩
  | s :: q, v, f, v', h => by
      rcases modP_cons h with
        ⟨es, i, x, e, es', rfl, rfl, hx, he, hs, rfl⟩ | ⟨fs, g, x, e, fs', rfl, rfl, hx, he, hs, rfl⟩
      · obtain ⟨a, b, ha, hb, hr⟩ := readPath_modP q x f e he
        refine ⟨a, b, by simp [readPath_arr, hx, ha], hb, ?_⟩
        rw [readPath_arr, nth?_setNth? es i i e es' hs]; simpa using hr
      · obtain ⟨a, b, ha, hb, hr⟩ := readPath_modP q x f e he
        refine ⟨a, b, by simp [readPath_strct, hx, ha], hb, ?_⟩
        rw [readPath_strct, lookup_setField? fs g g e fs' hs]; simpa using hr

/-- A change succeeds where a read does and `f` does. -/
theorem modP_of_read : ∀ (q : List Step) (v : GoValue) (f : GoValue → Option GoValue) (a b : GoValue),
    readPath v q = some a → f a = some b → ∃ v', modP v q f = some v'
  | [], v, f, a, b, h, hb => by
      simp only [readPath, Option.some.injEq] at h; subst h; exact ⟨b, hb⟩
  | s :: q, v, f, a, b, h, hb => by
      rcases readPath_cons h with ⟨es, i, x, rfl, rfl, hx, ha⟩ | ⟨fs, g, x, rfl, rfl, hx, ha⟩
      · obtain ⟨e, he⟩ := modP_of_read q x f a b ha hb
        obtain ⟨es', hs⟩ := setNth?_of_nth? es i x e hx
        exact ⟨_, modP_arr_of hx he hs⟩
      · obtain ⟨e, he⟩ := modP_of_read q x f a b ha hb
        obtain ⟨fs', hs⟩ := setField?_of_lookup fs g x e hx
        exact ⟨_, modP_strct_of hx he hs⟩

/-- Putting back the value that is there changes nothing. -/
theorem modP_self : ∀ (q : List Step) (v a : GoValue),
    readPath v q = some a → modP v q (fun _ => some a) = some v
  | [], v, a, h => by simp only [readPath, Option.some.injEq] at h; subst h; rfl
  | s :: q, v, a, h => by
      rcases readPath_cons h with ⟨es, i, x, rfl, rfl, hx, ha⟩ | ⟨fs, g, x, rfl, rfl, hx, ha⟩
      · exact modP_arr_of hx (modP_self q x a ha) (setNth?_self es i x hx)
      · exact modP_strct_of hx (modP_self q x a ha) (setField?_self fs g x hx)

/-- Two changes at one path are one change. -/
theorem modP_modP : ∀ (q : List Step) (v : GoValue) (f g : GoValue → Option GoValue) (v1 : GoValue),
    modP v q f = some v1 → modP v1 q g = modP v q (fun a => (f a).bind g)
  | [], v, f, g, v1, h => by simp [modP] at h ⊢; simp [h]
  | s :: q, v, f, g, v1, h => by
      rcases modP_cons h with
        ⟨es, i, x, e, es', rfl, rfl, hx, he, hs, rfl⟩ | ⟨fs, k, x, e, fs', rfl, rfl, hx, he, hs, rfl⟩
      · have h1 : nth? es' i = some e := by rw [nth?_setNth? es i i e es' hs]; simp
        have ih := modP_modP q x f g e he
        cases hw : modP x q (fun a => (f a).bind g) with
        | none => simp [modP, h1, hx, ih, hw]
        | some w => simp [modP, h1, hx, ih, hw, setNth?_setNth? es i e w es' hs]
      · have h1 : fs'.lookup k = some e := by rw [lookup_setField? fs k k e fs' hs]; simp
        have ih := modP_modP q x f g e he
        cases hw : modP x q (fun a => (f a).bind g) with
        | none => simp [modP, h1, hx, ih, hw]
        | some w => simp [modP, h1, hx, ih, hw, setField?_setField? fs k e w fs' hs]

/-! ## Disjoint paths -/

/-- Neither path is a prefix of the other: they part at some step. -/
def disj : List Step → List Step → Bool
  | s :: q, t :: r => if s = t then disj q r else true
  | _, _ => false

theorem disj_symm : ∀ (q r : List Step), disj q r = disj r q
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | s :: q, t :: r => by
      by_cases h : s = t
      · subst h; simp [disj, disj_symm q r]
      · have h' : ¬ t = s := fun e => h e.symm
        simp [disj, h, h']

theorem disj_append : ∀ (q r p : List Step), disj q r = true → disj q (r ++ p) = true
  | [], _, _, h => by simp [disj] at h
  | _ :: _, [], _, h => by simp [disj] at h
  | s :: q, t :: r, p, h => by
      by_cases hst : s = t
      · subst hst; simp only [disj, ite_true] at h; simp [disj, disj_append q r p h]
      · simp [disj, hst]

/-- A change at one path is not seen at a disjoint one. -/
theorem readPath_modP_disj : ∀ (q r : List Step) (v : GoValue) (f : GoValue → Option GoValue)
    (v' : GoValue), disj q r = true → modP v q f = some v' → readPath v' r = readPath v r
  | [], _, _, _, _, hd, _ => by simp [disj] at hd
  | _ :: _, [], _, _, _, hd, _ => by simp [disj] at hd
  | s :: q, t :: r, v, f, v', hd, h => by
      rcases modP_cons h with
        ⟨es, i, x, e, es', rfl, rfl, hx, he, hs, rfl⟩ | ⟨fs, g, x, e, fs', rfl, rfl, hx, he, hs, rfl⟩
      · cases t with
        | fld _ => rfl
        | idx j =>
          rw [readPath_arr, readPath_arr, nth?_setNth? es i j e es' hs]
          by_cases hij : i = j
          · subst hij
            simp only [disj, ite_true] at hd
            simp [hx, readPath_modP_disj q r x f e hd he]
          · simp [hij]
      · cases t with
        | idx _ => rfl
        | fld k =>
          rw [readPath_strct, readPath_strct, lookup_setField? fs g k e fs' hs]
          by_cases hgk : g = k
          · subst hgk
            simp only [disj, ite_true] at hd
            simp [hx, readPath_modP_disj q r x f e hd he]
          · simp [hgk]

/-- Changes at disjoint paths, both succeeding, commute. -/
theorem modP_diamond : ∀ (q r : List Step) (v : GoValue) (f g : GoValue → Option GoValue)
    (v1 v2 : GoValue), disj q r = true → modP v q f = some v1 → modP v r g = some v2 →
    ∃ w, modP v1 r g = some w ∧ modP v2 q f = some w
  | [], _, _, _, _, _, _, hd, _, _ => by simp [disj] at hd
  | _ :: _, [], _, _, _, _, _, hd, _, _ => by simp [disj] at hd
  | s :: q, t :: r, v, f, g, v1, v2, hd, h1, h2 => by
      rcases modP_cons h1 with
        ⟨es, i, x, e, es1, rfl, rfl, hx, he, hs, rfl⟩ | ⟨fs, k, x, e, fs1, rfl, rfl, hx, he, hs, rfl⟩
      · rcases modP_cons h2 with
          ⟨es0, j, y, d, es2, h0, rfl, hy, hd', hs', rfl⟩ | ⟨_, _, _, _, _, h0, _⟩
        · cases h0
          by_cases hij : i = j
          · subst hij
            simp only [disj, ite_true] at hd
            rw [hx] at hy; cases hy
            obtain ⟨w, hw1, hw2⟩ := modP_diamond q r x f g e d hd he hd'
            have he1 : nth? es1 i = some e := by rw [nth?_setNth? es i i e es1 hs]; simp
            have hd1 : nth? es2 i = some d := by rw [nth?_setNth? es i i d es2 hs']; simp
            obtain ⟨W, hW⟩ := setNth?_of_nth? es i x w hx
            refine ⟨.arr W, modP_arr_of he1 hw1 ?_, modP_arr_of hd1 hw2 ?_⟩
            · rw [setNth?_setNth? es i e w es1 hs, hW]
            · rw [setNth?_setNth? es i d w es2 hs', hW]
          · have hy1 : nth? es1 j = some y := by rw [nth?_setNth? es i j e es1 hs]; simp [hij, hy]
            have hx2 : nth? es2 i = some x := by
              rw [nth?_setNth? es j i d es2 hs']; simp [Ne.symm hij, hx]
            obtain ⟨W, hW1, hW2⟩ := setNth?_diamond es i j e d es1 es2 hij hs hs'
            exact ⟨.arr W, modP_arr_of hy1 hd' hW1, modP_arr_of hx2 he hW2⟩
        · cases h0
      · rcases modP_cons h2 with
          ⟨_, _, _, _, _, h0, _⟩ | ⟨fs0, l, y, d, fs2, h0, rfl, hy, hd', hs', rfl⟩
        · cases h0
        · cases h0
          by_cases hkl : k = l
          · subst hkl
            simp only [disj, ite_true] at hd
            rw [hx] at hy; cases hy
            obtain ⟨w, hw1, hw2⟩ := modP_diamond q r x f g e d hd he hd'
            have he1 : fs1.lookup k = some e := by rw [lookup_setField? fs k k e fs1 hs]; simp
            have hd1 : fs2.lookup k = some d := by rw [lookup_setField? fs k k d fs2 hs']; simp
            obtain ⟨W, hW⟩ := setField?_of_lookup fs k x w hx
            refine ⟨.strct W, modP_strct_of he1 hw1 ?_, modP_strct_of hd1 hw2 ?_⟩
            · rw [setField?_setField? fs k e w fs1 hs, hW]
            · rw [setField?_setField? fs k d w fs2 hs', hW]
          · have hy1 : fs1.lookup l = some y := by
              rw [lookup_setField? fs k l e fs1 hs]; simp [hkl, hy]
            have hx2 : fs2.lookup k = some x := by
              rw [lookup_setField? fs l k d fs2 hs']; simp [Ne.symm hkl, hx]
            obtain ⟨W, hW1, hW2⟩ := setField?_diamond fs k l e d fs1 fs2 hkl hs hs'
            exact ⟨.strct W, modP_strct_of hy1 hd' hW1, modP_strct_of hx2 he hW2⟩

/-! ## Several values put at disjoint paths -/

/-- Put each value of `cs` at the matching path of `qs`, in order. -/
def putAll : GoValue → List (List Step) → List GoValue → Option GoValue
  | v, q :: qs, c :: cs => (modP v q (fun _ => some c)).bind (putAll · qs cs)
  | v, [], [] => some v
  | _, _, _ => none

/-- Every two paths of the list are disjoint. -/
def pwDisj : List (List Step) → Bool
  | [] => true
  | q :: qs => qs.all (disj q) && pwDisj qs

theorem putAll_cons {v : GoValue} {q : List Step} {qs : List (List Step)} {c : GoValue}
    {cs : List GoValue} {v' : GoValue} (h : putAll v (q :: qs) (c :: cs) = some v') :
    ∃ v1, modP v q (fun _ => some c) = some v1 ∧ putAll v1 qs cs = some v' := by
  simp only [putAll] at h
  cases h1 : modP v q (fun _ => some c) with
  | none => simp [h1] at h
  | some v1 => simp only [h1, Option.bind_some] at h; exact ⟨v1, rfl, h⟩

/-- Puts at paths disjoint from `r` are not seen at `r`. -/
theorem putAll_read_other : ∀ (qs : List (List Step)) (cs : List GoValue) (v v' : GoValue)
    (r : List Step), (∀ q ∈ qs, disj q r = true) → putAll v qs cs = some v' →
    readPath v' r = readPath v r
  | [], [], v, v', _, _, h => by simp only [putAll, Option.some.injEq] at h; subst h; rfl
  | [], _ :: _, _, _, _, _, h => by simp [putAll] at h
  | _ :: _, [], _, _, _, _, h => by simp [putAll] at h
  | q :: qs, c :: cs, v, v', r, hd, h => by
      obtain ⟨v1, h1, h2⟩ := putAll_cons h
      rw [putAll_read_other qs cs v1 v' r (fun q' hq => hd q' (List.mem_cons_of_mem _ hq)) h2,
        readPath_modP_disj q r v _ v1 (hd q List.mem_cons_self) h1]

theorem pwDisj_cons {q : List Step} {qs : List (List Step)} (h : pwDisj (q :: qs) = true) :
    (∀ q' ∈ qs, disj q' q = true) ∧ (∀ q' ∈ qs, disj q q' = true) ∧ pwDisj qs = true := by
  simp only [pwDisj, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun q' hq => by rw [disj_symm]; exact h.1 q' hq, h.1, h.2⟩

/-- Each value put is read back at its path. -/
theorem putAll_read : ∀ (qs : List (List Step)) (cs : List GoValue) (v v' : GoValue) (i : Nat)
    (Q : List Step) (c : GoValue), pwDisj qs = true → putAll v qs cs = some v' →
    nth? qs i = some Q → nth? cs i = some c → readPath v' Q = some c
  | [], _, _, _, _, _, _, _, _, hQ, _ => by simp [nth?] at hQ
  | _ :: _, [], _, _, _, _, _, _, _, _, hc => by simp [nth?] at hc
  | q :: qs, d :: cs, v, v', 0, Q, c, hp, h, hQ, hc => by
      simp only [nth?, Option.some.injEq] at hQ hc; subst hQ; subst hc
      obtain ⟨v1, h1, h2⟩ := putAll_cons h
      rw [putAll_read_other qs cs v1 v' q (pwDisj_cons hp).1 h2]
      obtain ⟨a, b, _, hb, hr⟩ := readPath_modP q v _ v1 h1
      simp only [Option.some.injEq] at hb; subst hb; exact hr
  | q :: qs, d :: cs, v, v', i + 1, Q, c, hp, h, hQ, hc => by
      obtain ⟨v1, _, h2⟩ := putAll_cons h
      exact putAll_read qs cs v1 v' i Q c (pwDisj_cons hp).2.2 h2 hQ hc

/-- A change at a path disjoint from every put commutes with the puts. -/
theorem putAll_comm : ∀ (qs : List (List Step)) (cs : List GoValue) (X Y X' : GoValue)
    (Q : List Step) (g : GoValue → Option GoValue), (∀ q ∈ qs, disj Q q = true) →
    putAll X qs cs = some Y → modP X Q g = some X' →
    ∃ Y', modP Y Q g = some Y' ∧ putAll X' qs cs = some Y'
  | [], [], X, Y, X', _, _, _, h, hm => by
      simp only [putAll, Option.some.injEq] at h; subst h; exact ⟨X', hm, rfl⟩
  | [], _ :: _, _, _, _, _, _, _, h, _ => by simp [putAll] at h
  | _ :: _, [], _, _, _, _, _, _, h, _ => by simp [putAll] at h
  | q :: qs, c :: cs, X, Y, X', Q, g, hd, h, hm => by
      obtain ⟨X2, h1, h2⟩ := putAll_cons h
      obtain ⟨w, hw1, hw2⟩ := modP_diamond Q q X g _ X' X2 (hd q List.mem_cons_self) hm h1
      obtain ⟨Y', hY1, hY2⟩ :=
        putAll_comm qs cs X2 Y w Q g (fun q' hq => hd q' (List.mem_cons_of_mem _ hq)) h2 hw2
      exact ⟨Y', hY1, by simp [putAll, hw1, hY2]⟩

/-- A change made through one put path, after all the puts, is the puts with
    that value changed. -/
theorem putAll_mod : ∀ (qs : List (List Step)) (cs : List GoValue) (v v' : GoValue) (i : Nat)
    (Q : List Step) (c c' : GoValue) (g : GoValue → Option GoValue),
    pwDisj qs = true → putAll v qs cs = some v' → nth? qs i = some Q → nth? cs i = some c →
    g c = some c' →
    ∃ v'' cs', modP v' Q g = some v'' ∧ setNth? cs i c' = some cs' ∧ putAll v qs cs' = some v''
  | [], _, _, _, _, _, _, _, _, _, _, hQ, _, _ => by simp [nth?] at hQ
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, hc, _ => by simp [nth?] at hc
  | q :: qs, d :: cs, v, v', 0, Q, c, c', g, hp, h, hQ, hc, hg => by
      simp only [nth?, Option.some.injEq] at hQ hc; subst hQ; subst hc
      obtain ⟨v1, h1, h2⟩ := putAll_cons h
      obtain ⟨a, _, ha, _, _⟩ := readPath_modP q v _ v1 h1
      obtain ⟨X', hX'⟩ := modP_of_read q v (fun _ => some c') a c' ha rfl
      have hm : modP v1 q g = some X' := by
        rw [modP_modP q v _ g v1 h1, ← hX']; congr 1; funext x; simp [hg]
      obtain ⟨Y', hY1, hY2⟩ := putAll_comm qs cs v1 v' X' q g (pwDisj_cons hp).2.1 h2 hm
      exact ⟨Y', c' :: cs, hY1, rfl, by simp [putAll, hX', hY2]⟩
  | q :: qs, d :: cs, v, v', i + 1, Q, c, c', g, hp, h, hQ, hc, hg => by
      obtain ⟨v1, h1, h2⟩ := putAll_cons h
      obtain ⟨v'', cs', hm, hs, hp'⟩ :=
        putAll_mod qs cs v1 v' i Q c c' g (pwDisj_cons hp).2.2 h2 hQ hc hg
      exact ⟨v'', d :: cs', hm, by simp [setNth?, hs], by simp [putAll, h1, hp']⟩

/-- Putting back what is at each path changes nothing. -/
theorem putAll_self : ∀ (qs : List (List Step)) (cs : List GoValue) (v : GoValue),
    qs.length = cs.length →
    (∀ i Q c, nth? qs i = some Q → nth? cs i = some c → readPath v Q = some c) →
    putAll v qs cs = some v
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | q :: qs, c :: cs, v, hl, hr => by
      have h0 := modP_self q v c (hr 0 q c rfl rfl)
      simp only [putAll, h0, Option.bind_some]
      exact putAll_self qs cs v (by simpa using hl) (fun i Q c' hQ hc => hr (i + 1) Q c' hQ hc)

end Go.Compose
