import GoFips140Lean.Arith.Limbs

/-! # Generic modular add, subtract and select

Word-level modular addition and subtraction over `Vector UInt64 n`, in the
order of the generated field code for the NIST prime fields
(`reference/go1.24.7/nistec/fiat/`: `p224Add`, `p256Add`, `p384Add`, `p521Add`
and the four `Sub`s). All four curves share one structure; the generated code
only drops operations on limbs that are constant zero.

* `modAdd p a b` follows `Add`: add the limbs with a carry chain, subtract `p`
  limb by limb into a second vector, derive the select condition from the
  borrow of `carry - 0 - borrow`, then select the subtracted vector when that
  borrow is zero and the plain sum otherwise.
* `modSub p a b` follows `Sub`: subtract the limbs with a borrow chain, turn
  the borrow into an all-zeros or all-ones mask word, mask every limb of `p`
  with it and add the result back.

The correctness statements use no inverses. They assume `val a < val p` and
`val b < val p` and nothing about the sum fitting in `n` limbs: `modAdd` is
correct when `val a + val b` is `2^(64 n)` or more, because the carry out of
the top limb takes part in the select condition.

This file imports nothing from `GoFips140Lean/Go/`.
-/

namespace Go.Arith

/-- Modular addition, in the order of the generated `Add`:
`(s, c) := a + b`, `(t, br) := s - p`, the condition is the borrow of
`c - 0 - br`, and the result is `t` when that borrow is 0, else `s`. -/
def modAdd {n : Nat} (p a b : Vector UInt64 n) : Vector UInt64 n :=
  let s := addChain a b 0
  let t := subChain s.1 p 0
  selectV (sub64 s.2 0 t.2).2 t.1 s.1

/-- Modular subtraction, in the order of the generated `Sub`:
`(d, br) := a - b`, the mask word is all ones when `br` is 1 and zero
otherwise, and the result is `d + (p & mask)` with the final carry dropped. -/
def modSub {n : Nat} (p a b : Vector UInt64 n) : Vector UInt64 n :=
  let d := subChain a b 0
  let m := cmov d.2 0 0xffffffffffffffff
  (addChain d.1 (maskV m p) 0).1

/-- Modular select: `x` when `c = 0`, `y` when `c = 1`. -/
def modSelect {n : Nat} (c : UInt64) (x y : Vector UInt64 n) : Vector UInt64 n :=
  selectV c x y

theorem modSelect_correct {n : Nat} (x y : Vector UInt64 n) :
    modSelect 0 x y = x ∧ modSelect 1 x y = y :=
  ⟨selectV_zero x y, selectV_one x y⟩

theorem u64_eq_zero_of_toNat {c : UInt64} (h : c.toNat = 0) : c = 0 :=
  UInt64.toNat_inj.mp (by simpa using h)

theorem u64_eq_one_of_toNat {c : UInt64} (h : c.toNat = 1) : c = 1 :=
  UInt64.toNat_inj.mp (by simpa using h)

theorem sub64_zero_borrow (c b : UInt64) :
    (sub64 c 0 b).2 = if c.toNat < b.toNat then 1 else 0 := by
  simp [sub64]

theorem modAdd_correct {n : Nat} {p a b : Vector UInt64 n} (_hp : 0 < val p)
    (ha : val a < val p) (hb : val b < val p) :
    val (modAdd p a b) = (val a + val b) % val p := by
  have hs := addChain_spec (a := a) (b := b) (c := 0) (by simp)
  have hc := addChain_carry_le (a := a) (b := b) (c := 0) (by simp)
  have ht := subChain_spec (a := (addChain a b 0).1) (b := p) (c := 0) (by simp)
  have hbr := subChain_borrow_le (a := (addChain a b 0).1) (b := p) (c := 0) (by simp)
  have hlt := val_lt p
  have hlt2 := val_lt (subChain (addChain a b 0).1 p 0).1
  unfold modAdd
  simp only [sub64_zero_borrow]
  generalize addChain a b 0 = S at *
  obtain ⟨s, c1⟩ := S
  generalize subChain s p 0 = T at *
  obtain ⟨t, b1⟩ := T
  simp only [UInt64.toNat_zero, Nat.add_zero] at hs ht
  generalize 2 ^ (64 * n) = R at *
  dsimp only at *
  by_cases hlt1 : c1.toNat < b1.toNat
  · simp only [hlt1, ↓reduceIte, selectV_one]
    have h1 : c1.toNat = 0 := by omega
    have h2 : b1.toNat = 1 := by omega
    rw [h1] at hs
    rw [h2] at ht
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [hlt1, ↓reduceIte, selectV_zero]
    have key : val a + val b = val t + val p := by
      rcases (by omega : c1.toNat = 0 ∨ c1.toNat = 1) with h1 | h1 <;>
      rcases (by omega : b1.toNat = 0 ∨ b1.toNat = 1) with h2 | h2 <;>
      rw [h1] at hs <;> rw [h2] at ht <;> omega
    have hlt3 : val t < val p := by omega
    rw [key, Nat.add_mod_right, Nat.mod_eq_of_lt hlt3]

theorem modSub_correct {n : Nat} {p a b : Vector UInt64 n}
    (ha : val a < val p) (hb : val b < val p) :
    val (modSub p a b) = (val a + val p - val b) % val p := by
  have hs := subChain_spec (a := a) (b := b) (c := 0) (by simp)
  have hbr := subChain_borrow_le (a := a) (b := b) (c := 0) (by simp)
  have hlt := val_lt p
  have hltd := val_lt (subChain a b 0).1
  unfold modSub
  generalize subChain a b 0 = D at *
  obtain ⟨d, b1⟩ := D
  dsimp only at *
  simp only [UInt64.toNat_zero, Nat.add_zero] at hs
  have hca := addChain_spec (a := d) (b := maskV (cmov b1 0 0xffffffffffffffff) p) (c := 0) (by simp)
  have hcc := addChain_carry_le (a := d) (b := maskV (cmov b1 0 0xffffffffffffffff) p) (c := 0) (by simp)
  have hlts := val_lt (addChain d (maskV (cmov b1 0 0xffffffffffffffff) p) 0).1
  generalize addChain d (maskV (cmov b1 0 0xffffffffffffffff) p) 0 = E at *
  obtain ⟨e, c2⟩ := E
  dsimp only at *
  simp only [UInt64.toNat_zero, Nat.add_zero] at hca
  generalize 2 ^ (64 * n) = R at *
  rcases (by omega : b1.toNat = 0 ∨ b1.toNat = 1) with h2 | h2
  · rw [u64_eq_zero_of_toNat h2] at hca
    simp only [cmov_zero, maskV_zero] at hca
    rw [h2] at hs
    have hc0 : c2.toNat = 0 := by
      rcases (by omega : c2.toNat = 0 ∨ c2.toNat = 1) with h3 | h3
      · exact h3
      · rw [h3] at hca; omega
    rw [hc0] at hca
    have e : val a + val p - val b = val e + val p := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [u64_eq_one_of_toNat h2] at hca
    simp only [cmov_one, maskV_ones] at hca
    rw [h2] at hs
    have hc1 : c2.toNat = 1 := by
      rcases (by omega : c2.toNat = 0 ∨ c2.toNat = 1) with h3 | h3
      · rw [h3] at hca; omega
      · exact h3
    rw [hc1] at hca
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

end Go.Arith
