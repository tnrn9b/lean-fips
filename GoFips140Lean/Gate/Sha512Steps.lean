/-
  Gate/Sha512Steps.lean — every sequence of `Write`, `Sum` and `Reset`.

  * `refSteps`: what Go's `hash.Hash` contract says a sequence of steps
    returns, every value from the FIPS 180-4 reference: each `Sum` the hash
    of the bytes written since the constructor or the last `Reset`.
    `StepsOK`: the bounds, at most `2^39` bytes per `Write` and fewer than
    `2^61` bytes in the message at each `Sum`, counted since the
    constructor or the last `Reset`.
  * `steps_ref`: the harness's steps from any state on the streaming model
    of a message `pre` return `refSteps` from `pre`; by induction on the
    steps, `Write` by `write_streaming`, `Sum` by `sum_eq_of` (the digest
    and every other cell kept, so the rest of the steps start from the same
    model), `Reset` by `reset_eq` and `reset_streaming`.
  * `sha_steps_of`, `sha_steps` (and `sha384_steps`, `sha512_steps`,
    `sha512_224_steps`, `sha512_256_steps`): from each constructor, any
    sequence within the bounds returns `refSteps` of the empty message.
    The `_of` forms take the indicator as the hypothesis `IndicatorNoop`;
    `sha_steps` discharges it.
  * `sha_sum_twice`, `sha_write_after_sum`, `sha_reset`: two sums in a row
    return the same hash, a `Write` after `Sum` continues the message, and
    a `Reset` starts a new one.
-/
import GoFips140Lean.Gate.Sha512Reset

namespace Go.Gate.Sha512Steps

open Go Go.Compose Go.Phase2.SHA512 Go.Gate.Sha512Body Go.Gate.Sha512Block Go.Gate.Sha512Write
  Go.Gate.Sha512Hash Go.Gate.Sha512Reset Go.Gate.Indicator

/-- **The reference.** What a sequence of steps returns under the contract
    of Go's `hash.Hash`: `Write` appends to the message; `Sum` returns the
    hash of the message and "does not change the underlying hash state";
    `Reset` "resets the Hash to its initial state", the empty message.
    Every value is the FIPS 180-4 reference's `Spec.SHA512.hash`. -/
def refSteps (a : Spec.SHA512.Alg) : List UInt8 → List Go.Phase2.SHA512.Step → List (List UInt8)
  | _, [] => []
  | msg, .write m :: ss => refSteps a (msg ++ m) ss
  | msg, .sum :: ss => Spec.SHA512.hash a msg :: refSteps a msg ss
  | _, .reset :: ss => refSteps a [] ss

/-- **The bounds.** From a message of `n` bytes: every `Write` at most
    `2^39` bytes (the evaluator's default loop fuel, `2^32` blocks of 128
    bytes), and at every `Sum` fewer than `2^61` bytes in the message
    (Go's `len <<= 3`), the count starting again at each `Reset`. -/
def StepsOK : Nat → List Go.Phase2.SHA512.Step → Prop
  | _, [] => True
  | n, .write m :: ss => m.length ≤ 2 ^ 39 ∧ StepsOK (n + m.length) ss
  | n, .sum :: ss => n < 2 ^ 61 ∧ StepsOK n ss
  | _, .reset :: ss => StepsOK 0 ss

/-- `StepsOK` is decidable (a conjunction of comparisons of numbers), so that
    concrete sequences can be checked by `#guard` and `decide`. -/
instance decStepsOK : (n : Nat) → (ss : List Go.Phase2.SHA512.Step) → Decidable (StepsOK n ss)
  | _, [] => isTrue trivial
  | n, .write m :: ss =>
    have := decStepsOK (n + m.length) ss
    inferInstanceAs (Decidable (m.length ≤ 2 ^ 39 ∧ StepsOK (n + m.length) ss))
  | n, .sum :: ss =>
    have := decStepsOK n ss
    inferInstanceAs (Decidable (n < 2 ^ 61 ∧ StepsOK n ss))
  | _, .reset :: ss =>
    have := decStepsOK 0 ss
    inferInstanceAs (Decidable (StepsOK 0 ss))

/-! ## Tests -/

/-- The four variants (for the guards below only). -/
def testVariants : List Variant := [.sha384, .sha512, .sha512_224, .sha512_256]

-- Two sums in a row, nothing written.
#guard testVariants.all fun v => shaRun v [.sum, .sum] == some (refSteps v.alg [] [.sum, .sum])
-- A write after a sum continues the message.
#guard testVariants.all fun v => shaRun v [.write abc, .sum, .write abc, .sum]
  == some (refSteps v.alg [] [.write abc, .sum, .write abc, .sum])
-- Reset after a whole block (130 bytes: one block compressed, two buffered).
#guard testVariants.all fun v => shaRun v [.write (pattern 0 130), .reset, .write abc, .sum]
  == some (refSteps v.alg [] [.write (pattern 0 130), .reset, .write abc, .sum])
-- Reset after a sum, a sum of the empty message, then a block and an empty write.
#guard testVariants.all fun v =>
  shaRun v [.write (pattern 0 100), .sum, .reset, .sum, .write (pattern 0 128), .write [], .sum]
  == some (refSteps v.alg []
    [.write (pattern 0 100), .sum, .reset, .sum, .write (pattern 0 128), .write [], .sum])
-- Reset on a fresh digest, twice.
#guard testVariants.all fun v => shaRun v [.reset, .reset, .sum]
  == some (refSteps v.alg [] [.reset, .reset, .sum])
-- Two sums after more than a block, a reset, then 240 bytes.
#guard testVariants.all fun v =>
  shaRun v [.write (pattern 0 129), .sum, .sum, .reset, .write (pattern 7 240), .sum]
  == some (refSteps v.alg [] [.write (pattern 0 129), .sum, .sum, .reset, .write (pattern 7 240), .sum])
-- The values are the reference's, not just the harness's: by hand on one sequence.
#guard refSteps .sha512 [] [.write abc, .sum, .reset, .sum, .write abc, .write abc, .sum]
  == [Spec.SHA512.sha512 abc, Spec.SHA512.sha512 [], Spec.SHA512.sha512 (abc ++ abc)]
-- `refSteps` on writes then a sum is the hash of the concatenation, two splits.
#guard [Spec.SHA512.Alg.sha384, .sha512, .sha512_224, .sha512_256].all fun a =>
  refSteps a [] ([pattern 0 100, pattern 100 57, []].map Go.Phase2.SHA512.Step.write ++ [.sum])
    == [Spec.SHA512.hash a ([pattern 0 100, pattern 100 57, []].flatten)]
#guard [Spec.SHA512.Alg.sha384, .sha512, .sha512_224, .sha512_256].all fun a =>
  refSteps a [] ([abc, pattern 3 200].map Go.Phase2.SHA512.Step.write ++ [.sum])
    == [Spec.SHA512.hash a ([abc, pattern 3 200].flatten)]

-- `StepsOK` is not vacuous: it holds for a sequence with a write, a sum, a
-- reset and another sum, so the theorems below apply to it.
#guard decide (StepsOK 0 [.write abc, .sum, .reset, .sum])

/-- A concrete sequence within the bounds: `StepsOK` holds for a write, a
    sum, a reset and a sum. -/
theorem stepsOK_witness : StepsOK 0 [.write abc, .sum, .reset, .sum] := by decide

-- ... and it fails where it should: a sum at `2^61` bytes, but not after a reset.
#guard !decide (StepsOK (2 ^ 61) [.sum])
#guard decide (StepsOK (2 ^ 61) [.reset, .sum])

/-! ## The steps -/

/-- `shaReset` by the result of its `Reset` call. -/
theorem shaReset_of (d : GoValue) (st st' : State)
    (h : invoke sha512Prog (callWith sha512Prog 6) "Digest.Reset" [d] st = .ok (none, st')) :
    shaReset d st = some st' := by
  unfold shaReset; rw [show shaFuel = 6 + 1 from rfl, runProg, h]

/-- One `Write`: the harness's state after it is again on the streaming
    model, of `pre ++ p`, with frames, globals and cell 0 as they were. -/
theorem step_write (a : Spec.SHA512.Alg) (g : List (String × Nat)) (p : List UInt8)
    (pre : List UInt8) (st : State) (H : Spec.SHA512.Vars) (xs : List UInt8) (nx : Nat)
    (hfr : st.frames.length = 0) (hK : st.globals = ("_K", 0) :: g)
    (h0 : nth? st.heap 0 = some kCell)
    (h1 : nth? st.heap 1 = some (digestValue H xs nx pre.length a.size))
    (hs : Streaming a pre H xs nx pre.length) (hpl : p.length ≤ 2 ^ 39) :
    ∃ st' H' xs' nx', shaWrite (.hptr 1 []) p st = some st' ∧ st'.frames.length = 0 ∧
      st'.globals = ("_K", 0) :: g ∧ nth? st'.heap 0 = some kCell ∧
      nth? st'.heap 1 = some (digestValue H' xs' nx' (pre ++ p).length a.size) ∧
      Streaming a (pre ++ p) H' xs' nx' (pre ++ p).length := by
  have hN1 : 1 < st.heap.length := nth?_lt _ _ _ h1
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
  refine ⟨{ st1 with heap := heap' }, H', xs', nx',
    shaWrite_of (.hptr 1 []) p st { st1 with heap := heap' } hinv, hfr, hK, ?_, ?_, hs'⟩
  · rw [nth?_setNth? _ _ _ _ _ hset]
    show nth? (st.heap ++ [byteCell p]) 0 = _
    rw [nth?_snoc_lt _ _ _ (by omega)]; exact h0
  · rw [nth?_setNth? _ _ _ _ _ hset]; simp

/-- One `Sum`: it returns the hash of `pre`, and the harness's state after
    it has the same frames, globals, cell 0 and digest (`Sum` works on a
    copy), so the same streaming model of `pre` carries over. -/
theorem step_sum (hra : IndicatorNoop sha512Prog) (a : Spec.SHA512.Alg)
    (g : List (String × Nat)) (pre : List UInt8) (st : State) (H : Spec.SHA512.Vars)
    (xs : List UInt8) (nx : Nat)
    (hfr : st.frames.length = 0) (hK : st.globals = ("_K", 0) :: g)
    (h0 : nth? st.heap 0 = some kCell)
    (h1 : nth? st.heap 1 = some (digestValue H xs nx pre.length a.size))
    (hs : Streaming a pre H xs nx pre.length) (hm : pre.length < 2 ^ 61) :
    ∃ st', shaSum (.hptr 1 []) st = some (Spec.SHA512.hash a pre, st') ∧
      st'.frames.length = 0 ∧ st'.globals = ("_K", 0) :: g ∧ nth? st'.heap 0 = some kCell ∧
      nth? st'.heap 1 = some (digestValue H xs nx pre.length a.size) := by
  have hN1 : 1 < st.heap.length := nth?_lt _ _ _ h1
  let st1 : State := { st with heap := st.heap ++ [.arr []] }
  have h01 : nth? st1.heap 0 = some kCell := by
    show nth? (st.heap ++ [.arr []]) 0 = _; rw [nth?_snoc_lt _ _ _ (by omega)]; exact h0
  have h11 : nth? st1.heap 1 = some (digestValue H xs nx pre.length a.size) := by
    show nth? (st.heap ++ [.arr []]) 1 = _; rw [nth?_snoc_lt _ _ _ hN1]; exact h1
  obtain ⟨r, st', hinv, hb, hcd, hc0, -, hst', -⟩ := sum_eq_of hra 1 st1 g 1
    st.heap.length a pre H xs nx hfr hK h01 h11 hs hm (nth?_snoc_len _ _)
  have hsum : shaSum (.hptr 1 []) st = some (Spec.SHA512.hash a pre, st') := by
    rw [shaSum_of (.hptr 1 []) st r st' hinv, hb]; rfl
  have hfr' : st'.frames = st.frames := by rw [hst']
  have hK' : st'.globals = st.globals := by rw [hst']
  refine ⟨st', hsum, by rw [hfr']; exact hfr, by rw [hK']; exact hK, ?_, ?_⟩
  · rw [hc0]; exact h01
  · rw [hcd]; exact h11

/-- One `Reset`: the harness's state after it is on the streaming model of
    the empty message, with frames, globals and cell 0 as they were. -/
theorem step_reset (a : Spec.SHA512.Alg) (g : List (String × Nat)) (pre : List UInt8)
    (st : State) (H : Spec.SHA512.Vars) (xs : List UInt8) (nx : Nat)
    (hfr : st.frames.length = 0) (hK : st.globals = ("_K", 0) :: g)
    (h0 : nth? st.heap 0 = some kCell)
    (h1 : nth? st.heap 1 = some (digestValue H xs nx pre.length a.size))
    (hs : Streaming a pre H xs nx pre.length) :
    ∃ st', shaReset (.hptr 1 []) st = some st' ∧ st'.frames.length = 0 ∧
      st'.globals = ("_K", 0) :: g ∧ nth? st'.heap 0 = some kCell ∧
      nth? st'.heap 1 = some (digestValue a.iv xs 0 ([] : List UInt8).length a.size) ∧
      Streaming a [] a.iv xs 0 ([] : List UInt8).length := by
  obtain ⟨-, hx, -, -, -⟩ := id hs
  obtain ⟨heap', hset, hinv⟩ := reset_eq 6 st 1 a H xs nx pre.length h1
  refine ⟨{ st with heap := heap' }, shaReset_of (.hptr 1 []) st _ hinv, hfr, hK, ?_, ?_,
    reset_streaming a xs hx⟩
  · rw [nth?_setNth? _ _ _ _ _ hset]; simpa using h0
  · rw [nth?_setNth? _ _ _ _ _ hset]; simp

/-- **Any steps, from any state on the streaming model.** From a harness
    state with no frame below it, `_K` first in the globals and its cell
    first in the heap, and a digest at cell 1 on the streaming model of
    `pre`, any steps within the bounds return what the reference
    `refSteps` says from `pre`. By induction on the steps: `Write` by
    `step_write`, `Sum` by `step_sum` (the same model carried on), `Reset`
    by `step_reset` (the model of the empty message).

    This form takes the indicator as the hypothesis `hra`, so it does not
    rest on the declared body of `fips140.RecordApproved`. -/
theorem steps_ref (hra : IndicatorNoop sha512Prog) (a : Spec.SHA512.Alg)
    (g : List (String × Nat)) :
    ∀ (ss : List Go.Phase2.SHA512.Step) (pre : List UInt8) (st : State) (H : Spec.SHA512.Vars)
      (xs : List UInt8) (nx : Nat),
      st.frames.length = 0 → st.globals = ("_K", 0) :: g → nth? st.heap 0 = some kCell →
      nth? st.heap 1 = some (digestValue H xs nx pre.length a.size) →
      Streaming a pre H xs nx pre.length → StepsOK pre.length ss →
      runSteps (.hptr 1 []) st ss = some (refSteps a pre ss) := by
  intro ss
  induction ss with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _; simp only [runSteps, refSteps]
  | cons s ss ih =>
    intro pre st H xs nx hfr hK h0 h1 hs hok
    cases s with
    | write p =>
      simp only [StepsOK] at hok
      obtain ⟨st', H', xs', nx', hw, hfr', hK', h0', h1', hs'⟩ :=
        step_write a g p pre st H xs nx hfr hK h0 h1 hs hok.1
      have hrest := ih (pre ++ p) st' H' xs' nx' hfr' hK' h0' h1' hs'
        (by rw [List.length_append]; exact hok.2)
      simp only [runSteps, hw, refSteps, Option.bind_eq_bind, Option.bind_some]
      exact hrest
    | sum =>
      simp only [StepsOK] at hok
      obtain ⟨st', hsum, hfr', hK', h0', h1'⟩ :=
        step_sum hra a g pre st H xs nx hfr hK h0 h1 hs hok.1
      have hrest := ih pre st' H xs nx hfr' hK' h0' h1' hs hok.2
      simp only [runSteps, hsum, refSteps, hrest, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]
    | reset =>
      simp only [StepsOK] at hok
      obtain ⟨st', hr, hfr', hK', h0', h1', hs'⟩ :=
        step_reset a g pre st H xs nx hfr hK h0 h1 hs
      have hrest := ih [] st' a.iv xs 0 hfr' hK' h0' h1' hs' hok
      simp only [runSteps, hr, refSteps, Option.bind_eq_bind, Option.bind_some]
      exact hrest

/-- **Every sequence of `Write`, `Sum` and `Reset`.** For each variant, a
    fresh digest from its constructor, then any steps with at most `2^39`
    bytes per `Write` and fewer than `2^61` bytes in the message at each
    `Sum` (counted since the constructor or the last `Reset`): the harness
    returns, at each `Sum`, the FIPS 180-4 hash of the bytes written since
    the constructor or the last `Reset`, as `refSteps` says.

    This form takes the indicator as the hypothesis `hra`; `sha_steps`
    discharges it. -/
theorem sha_steps_of (hra : IndicatorNoop sha512Prog) (v : Variant)
    (ss : List Go.Phase2.SHA512.Step) (hok : StepsOK 0 ss) :
    shaRun v ss = some (refSteps v.alg [] ss) := by
  have hs : Streaming v.alg [] v.alg.iv (List.replicate 128 0) 0 0 := by
    refine ⟨rfl, by simp, by simp, rfl, rfl⟩
  have := steps_ref hra v.alg [] ss []
    { canonSt with heap := [kCell, digestValue v.alg.iv (List.replicate 128 0) 0 0 v.alg.size] }
    v.alg.iv (List.replicate 128 0) 0 rfl rfl rfl rfl hs hok
  simp only [shaRun, shaNew_eq, Option.bind_eq_bind, Option.bind_some]
  exact this

/-- **Every sequence of `Write`, `Sum` and `Reset`** (`sha_steps_of`, with
    the indicator hypothesis discharged by `recordApproved_eq`). The
    statement is `sha_steps_of`'s without `hra`.

    This rests on the declared no-op `fips140.RecordApproved`, which `Sum`
    calls first: the theorem says something about Go only as far as that
    declaration matches Go's documented behaviour (it sets only the
    per-goroutine FIPS service indicator). -/
theorem sha_steps (v : Variant) (ss : List Go.Phase2.SHA512.Step) (hok : StepsOK 0 ss) :
    shaRun v ss = some (refSteps v.alg [] ss) :=
  sha_steps_of (fun n S => recordApproved_eq n S) v ss hok

/-- Every sequence of steps, SHA-384. -/
theorem sha384_steps (ss : List Go.Phase2.SHA512.Step) (hok : StepsOK 0 ss) :
    shaRun .sha384 ss = some (refSteps .sha384 [] ss) :=
  sha_steps .sha384 ss hok

/-- Every sequence of steps, SHA-512. -/
theorem sha512_steps (ss : List Go.Phase2.SHA512.Step) (hok : StepsOK 0 ss) :
    shaRun .sha512 ss = some (refSteps .sha512 [] ss) :=
  sha_steps .sha512 ss hok

/-- Every sequence of steps, SHA-512/224. -/
theorem sha512_224_steps (ss : List Go.Phase2.SHA512.Step) (hok : StepsOK 0 ss) :
    shaRun .sha512_224 ss = some (refSteps .sha512_224 [] ss) :=
  sha_steps .sha512_224 ss hok

/-- Every sequence of steps, SHA-512/256. -/
theorem sha512_256_steps (ss : List Go.Phase2.SHA512.Step) (hok : StepsOK 0 ss) :
    shaRun .sha512_256 ss = some (refSteps .sha512_256 [] ss) :=
  sha_steps .sha512_256 ss hok

/-! ## Shapes -/

/-- `refSteps` over writes: the pieces join the message. -/
theorem refSteps_writes (a : Spec.SHA512.Alg) :
    ∀ (pieces : List (List UInt8)) (pre : List UInt8) (ss : List Go.Phase2.SHA512.Step),
      refSteps a pre (pieces.map Go.Phase2.SHA512.Step.write ++ ss)
        = refSteps a (pre ++ pieces.flatten) ss := by
  intro pieces
  induction pieces with
  | nil => intro pre ss; simp only [List.map_nil, List.nil_append, List.flatten_nil, List.append_nil]
  | cons p ps ih =>
    intro pre ss
    simp only [List.map_cons, List.cons_append, refSteps, List.flatten_cons]
    rw [ih, List.append_assoc]

/-- `StepsOK` over writes of pieces of at most `2^39` bytes each. -/
theorem stepsOK_writes : ∀ (pieces : List (List UInt8)) (n : Nat) (ss : List Go.Phase2.SHA512.Step),
    (∀ p ∈ pieces, p.length ≤ 2 ^ 39) → StepsOK (n + pieces.flatten.length) ss →
    StepsOK n (pieces.map Go.Phase2.SHA512.Step.write ++ ss) := by
  intro pieces
  induction pieces with
  | nil => intro n ss _ h; simpa using h
  | cons p ps ih =>
    intro n ss hp h
    simp only [List.map_cons, List.cons_append, StepsOK]
    refine ⟨hp p (by simp), ih (n + p.length) ss (fun q hq => hp q (by simp [hq])) ?_⟩
    simpa [List.flatten_cons, List.length_append, Nat.add_assoc] using h

/-- **Two sums in a row** return the same hash: `Sum` does not change the
    digest. -/
theorem sha_sum_twice (v : Variant) (pieces : List (List UInt8))
    (hp : ∀ p ∈ pieces, p.length ≤ 2 ^ 39) (hm : pieces.flatten.length < 2 ^ 61) :
    shaRun v (pieces.map Go.Phase2.SHA512.Step.write ++ [.sum, .sum])
      = some [Spec.SHA512.hash v.alg pieces.flatten, Spec.SHA512.hash v.alg pieces.flatten] := by
  have hok : StepsOK 0 (pieces.map Go.Phase2.SHA512.Step.write ++ [.sum, .sum]) :=
    stepsOK_writes pieces 0 _ hp (by simp only [StepsOK, Nat.zero_add]; exact ⟨hm, hm, trivial⟩)
  rw [sha_steps v _ hok, refSteps_writes]
  simp only [refSteps, List.nil_append]

/-- **A `Write` after `Sum`** continues the message: the second sum is the
    hash of everything written. -/
theorem sha_write_after_sum (v : Variant) (ps qs : List (List UInt8))
    (hp : ∀ p ∈ ps ++ qs, p.length ≤ 2 ^ 39) (hm : (ps.flatten ++ qs.flatten).length < 2 ^ 61) :
    shaRun v (ps.map Go.Phase2.SHA512.Step.write ++ .sum :: (qs.map Go.Phase2.SHA512.Step.write ++ [.sum]))
      = some [Spec.SHA512.hash v.alg ps.flatten, Spec.SHA512.hash v.alg (ps.flatten ++ qs.flatten)] := by
  have hP : ∀ p ∈ ps, p.length ≤ 2 ^ 39 := fun p h => hp p (List.mem_append_left _ h)
  have hQ : ∀ q ∈ qs, q.length ≤ 2 ^ 39 := fun q h => hp q (List.mem_append_right _ h)
  have hl : ps.flatten.length + qs.flatten.length < 2 ^ 61 := by simpa using hm
  have hok : StepsOK 0 (ps.map Go.Phase2.SHA512.Step.write ++
      .sum :: (qs.map Go.Phase2.SHA512.Step.write ++ [.sum])) := by
    refine stepsOK_writes ps 0 _ hP ?_
    simp only [StepsOK]
    refine ⟨by omega, stepsOK_writes qs _ [.sum] hQ ?_⟩
    simp only [StepsOK]
    exact ⟨by omega, trivial⟩
  rw [sha_steps v _ hok, refSteps_writes]
  simp only [refSteps]
  rw [refSteps_writes]
  simp only [refSteps, List.nil_append]

/-- **A `Reset`** starts a new message: what was written before it does not
    count. -/
theorem sha_reset (v : Variant) (ps qs : List (List UInt8))
    (hp : ∀ p ∈ ps ++ qs, p.length ≤ 2 ^ 39) (hm : qs.flatten.length < 2 ^ 61) :
    shaRun v (ps.map Go.Phase2.SHA512.Step.write ++ .reset :: (qs.map Go.Phase2.SHA512.Step.write ++ [.sum]))
      = some [Spec.SHA512.hash v.alg qs.flatten] := by
  have hP : ∀ p ∈ ps, p.length ≤ 2 ^ 39 := fun p h => hp p (List.mem_append_left _ h)
  have hQ : ∀ q ∈ qs, q.length ≤ 2 ^ 39 := fun q h => hp q (List.mem_append_right _ h)
  have hok : StepsOK 0 (ps.map Go.Phase2.SHA512.Step.write ++
      .reset :: (qs.map Go.Phase2.SHA512.Step.write ++ [.sum])) := by
    refine stepsOK_writes ps 0 _ hP ?_
    simp only [StepsOK]
    refine stepsOK_writes qs 0 [.sum] hQ ?_
    simp only [StepsOK]
    exact ⟨by omega, trivial⟩
  rw [sha_steps v _ hok, refSteps_writes]
  simp only [refSteps]
  rw [refSteps_writes]
  simp only [refSteps, List.nil_append]

end Go.Gate.Sha512Steps
