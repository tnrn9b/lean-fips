import GoFips140Lean.Arith.Word

/-! # Limb vectors and carry chains

A multi-precision natural number is a little-endian vector of 64-bit limbs,
`Vector UInt64 n`: limb 0 is the least significant. This file defines the value
of such a vector and the limb-wise operations generic Montgomery arithmetic is
built from (ripple-carry add and subtract, conditional select, and, mask),
each with a specification stated through `val`. There are no inverses and no
`ZMod`.

## Representation choice

The vector type is `Vector UInt64 n`, so the limb count is part of the type and
a length mismatch cannot be written. Every definition and every proof recurses
on `n`, one limb at a time, through three small operations with a fixed
meaning:

* `vcons x v`   the vector with limb `x` in front of the limbs of `v`
                (so `x` becomes the new least significant limb);
* `vhead v`     the least significant limb of a nonempty vector;
* `vtail v`     the remaining, more significant, limbs.

`val`, `addChain`, `subChain`, `selectV` and `maskV` are each defined by
`match` on `n`: the `0` case is the empty vector, and the `n + 1` case works on
`vhead`, recurses on `vtail` and rebuilds with `vcons`. Their lemmas are then
by induction on `n`, with `val_vcons` (the value of a cons) and
`vcons_vhead_vtail` (the eta law) as the only vector facts the inductions need.
The modular add/sub and Montgomery files build on these, so the same
one-limb-at-a-time shape is kept throughout.

`val v` is `v[0].toNat + 2^64 * v[1].toNat + 2^128 * v[2].toNat + ...`, that is
`Σ i, v[i].toNat * 2^(64*i)`.

This file imports nothing from `GoFips140Lean/Go/`.
-/

namespace Go.Arith

/-! ## Vector plumbing -/

/-- The vector with limb `x` in front of the limbs of `v`. -/
def vcons {n : Nat} (x : UInt64) (v : Vector UInt64 n) : Vector UInt64 (n + 1) :=
  ⟨#[x] ++ v.toArray, by simp; omega⟩

/-- The least significant limb of a nonempty vector. -/
def vhead {n : Nat} (v : Vector UInt64 (n + 1)) : UInt64 :=
  v[0]

/-- All but the least significant limb. -/
def vtail {n : Nat} (v : Vector UInt64 (n + 1)) : Vector UInt64 n :=
  ⟨v.toArray.extract 1 (n + 1), by simp⟩

theorem vhead_vcons {n : Nat} (x : UInt64) (v : Vector UInt64 n) :
    vhead (vcons x v) = x := by
  simp [vhead, vcons]

theorem vtail_vcons {n : Nat} (x : UInt64) (v : Vector UInt64 n) :
    vtail (vcons x v) = v := by
  apply Vector.ext
  intro i hi
  simp [vtail, vcons, Array.getElem_extract]

theorem vcons_vhead_vtail {n : Nat} (v : Vector UInt64 (n + 1)) :
    vcons (vhead v) (vtail v) = v := by
  apply Vector.toArray_inj.mp
  obtain ⟨⟨l⟩, h⟩ := v
  cases l with
  | nil => simp at h
  | cons x l =>
    have hl : l.length = n := by simpa using h
    subst hl
    simp [vcons, vhead, vtail]

/-! ## Value -/

/-- The value of a little-endian limb vector:
`val v = Σ i, v[i].toNat * 2^(64*i)`. -/
def val : {n : Nat} → Vector UInt64 n → Nat
  | 0, _ => 0
  | _ + 1, v => (vhead v).toNat + 2 ^ 64 * val (vtail v)

theorem val_zero (v : Vector UInt64 0) : val v = 0 := rfl

theorem val_succ {n : Nat} (v : Vector UInt64 (n + 1)) :
    val v = (vhead v).toNat + 2 ^ 64 * val (vtail v) := rfl

theorem val_vcons {n : Nat} (x : UInt64) (v : Vector UInt64 n) :
    val (vcons x v) = x.toNat + 2 ^ 64 * val v := by
  simp only [val, vhead_vcons, vtail_vcons]

theorem val_lt {n : Nat} (v : Vector UInt64 n) : val v < 2 ^ (64 * n) := by
  induction n with
  | zero => simp [val]
  | succ n ih =>
    have h1 := (vhead v).toNat_lt
    have h2 := ih (vtail v)
    have e : 2 ^ (64 * (n + 1)) = 2 ^ 64 * 2 ^ (64 * n) := by
      rw [show 64 * (n + 1) = 64 + 64 * n by omega, Nat.pow_add]
    simp only [val]
    rw [e]
    omega

/-! ## Ripple-carry addition -/

/-- Ripple-carry add: limb-wise `add64` from the least significant limb up,
threading the carry. Returns the `n`-limb sum and the carry out. The carry in
must be at most 1 (see `add64`). -/
def addChain {n : Nat} (a b : Vector UInt64 n) (c : UInt64) :
    Vector UInt64 n × UInt64 :=
  match n, a, b with
  | 0, _, _ => (⟨#[], rfl⟩, c)
  | _ + 1, a, b =>
    let s := add64 (vhead a) (vhead b) c
    let r := addChain (vtail a) (vtail b) s.2
    (vcons s.1 r.1, r.2)

theorem addChain_carry_le {n : Nat} {a b : Vector UInt64 n} {c : UInt64}
    (h : c.toNat ≤ 1) : (addChain a b c).2.toNat ≤ 1 := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih =>
    exact ih (add64_carry_le (a := vhead a) (b := vhead b) h)

/-- `addChain` computes `a + b + c` over `n` limbs plus a carry out:
`val sum + carry * 2^(64 n) = val a + val b + c`. -/
theorem addChain_spec {n : Nat} {a b : Vector UInt64 n} {c : UInt64}
    (h : c.toNat ≤ 1) :
    val (addChain a b c).1 + (addChain a b c).2.toNat * 2 ^ (64 * n)
      = val a + val b + c.toNat := by
  induction n generalizing c with
  | zero => simp [addChain, val]
  | succ n ih =>
    have h1 := add64_spec (a := vhead a) (b := vhead b) h
    have h2 := ih (a := vtail a) (b := vtail b) (add64_carry_le (a := vhead a) (b := vhead b) h)
    have e : (addChain (vtail a) (vtail b) (add64 (vhead a) (vhead b) c).2).2.toNat
        * 2 ^ (64 * (n + 1))
        = 2 ^ 64 * ((addChain (vtail a) (vtail b) (add64 (vhead a) (vhead b) c).2).2.toNat
        * 2 ^ (64 * n)) := by
      rw [show 64 * (n + 1) = 64 + 64 * n by omega, Nat.pow_add,
        Nat.mul_left_comm]
    simp only [addChain, val_vcons]
    rw [val_succ a, val_succ b, e]
    omega

/-! ## Ripple-borrow subtraction -/

/-- Ripple-borrow subtract: limb-wise `sub64` from the least significant limb
up, threading the borrow. Returns the `n`-limb difference and the borrow out.
The borrow in must be at most 1 (see `sub64`). -/
def subChain {n : Nat} (a b : Vector UInt64 n) (c : UInt64) :
    Vector UInt64 n × UInt64 :=
  match n, a, b with
  | 0, _, _ => (⟨#[], rfl⟩, c)
  | _ + 1, a, b =>
    let s := sub64 (vhead a) (vhead b) c
    let r := subChain (vtail a) (vtail b) s.2
    (vcons s.1 r.1, r.2)

theorem subChain_borrow_le {n : Nat} {a b : Vector UInt64 n} {c : UInt64}
    (h : c.toNat ≤ 1) : (subChain a b c).2.toNat ≤ 1 := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih =>
    exact ih (sub64_borrow_le (a := vhead a) (b := vhead b) (c := c))

/-- `subChain` computes `a - b - c` over `n` limbs with a borrow out:
`val a + borrow * 2^(64 n) = val diff + val b + c`. -/
theorem subChain_spec {n : Nat} {a b : Vector UInt64 n} {c : UInt64}
    (h : c.toNat ≤ 1) :
    val a + (subChain a b c).2.toNat * 2 ^ (64 * n)
      = val (subChain a b c).1 + val b + c.toNat := by
  induction n generalizing c with
  | zero => simp [subChain, val]
  | succ n ih =>
    have h1 := sub64_spec (a := vhead a) (b := vhead b) h
    have h2 := ih (a := vtail a) (b := vtail b) (sub64_borrow_le (a := vhead a) (b := vhead b) (c := c))
    have e : (subChain (vtail a) (vtail b) (sub64 (vhead a) (vhead b) c).2).2.toNat
        * 2 ^ (64 * (n + 1))
        = 2 ^ 64 * ((subChain (vtail a) (vtail b) (sub64 (vhead a) (vhead b) c).2).2.toNat
        * 2 ^ (64 * n)) := by
      rw [show 64 * (n + 1) = 64 + 64 * n by omega, Nat.pow_add,
        Nat.mul_left_comm]
    simp only [subChain, val_vcons]
    rw [val_succ a, val_succ b, e]
    omega

/-! ## Select and mask -/

/-- Limb-wise `cmov`: `x` when `c = 0`, otherwise `y` (see `cmov`; faithful to
fiat only for `c` in `{0, 1}`). -/
def selectV {n : Nat} (c : UInt64) (x y : Vector UInt64 n) : Vector UInt64 n :=
  match n, x, y with
  | 0, x, _ => x
  | _ + 1, x, y => vcons (cmov c (vhead x) (vhead y)) (selectV c (vtail x) (vtail y))

theorem selectV_zero {n : Nat} (x y : Vector UInt64 n) : selectV 0 x y = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [selectV, cmov_zero, ih]
    exact vcons_vhead_vtail x

theorem selectV_one {n : Nat} (x y : Vector UInt64 n) : selectV 1 x y = y := by
  induction n with
  | zero => exact Vector.ext fun i hi => absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    simp only [selectV, cmov_one, ih]
    exact vcons_vhead_vtail y

/-- Limb-wise `&` with the word `m`: every limb of `v` is masked by `m`. fiat's
`Sub` uses this with `m` the all-ones or all-zeros word. -/
def maskV {n : Nat} (m : UInt64) (v : Vector UInt64 n) : Vector UInt64 n :=
  match n, v with
  | 0, v => v
  | _ + 1, v => vcons (vhead v &&& m) (maskV m (vtail v))

theorem maskV_zero {n : Nat} (v : Vector UInt64 n) : val (maskV 0 v) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [maskV, val_vcons, ih]
    simp

#guard decide ((18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64)
theorem maskV_ones {n : Nat} (v : Vector UInt64 n) :
    val (maskV 0xffffffffffffffff v) = val v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [maskV, val_vcons, ih]
    conv => rhs; rw [← vcons_vhead_vtail v, val_vcons]
    have : vhead v &&& 0xffffffffffffffff = vhead v := by
      apply UInt64.toBitVec_inj.mp
      have hm : (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 := by decide
      simp only [UInt64.toBitVec_and]
      show (vhead v).toBitVec &&& 18446744073709551615#64 = _
      rw [hm, BitVec.and_allOnes]
    rw [this]

/-! ## Appending a limb, and the zero vector -/

/-- The vector with limb `x` after the limbs of `v` (so `x` becomes the new
most significant limb). -/
def vsnoc : {n : Nat} → Vector UInt64 n → UInt64 → Vector UInt64 (n + 1)
  | 0, _, x => vcons x ⟨#[], rfl⟩
  | _ + 1, v, x => vcons (vhead v) (vsnoc (vtail v) x)

theorem vtail_vsnoc {n : Nat} (v : Vector UInt64 (n + 1)) (x : UInt64) :
    vtail (vsnoc v x) = vsnoc (vtail v) x := by
  simp only [vsnoc, vtail_vcons]

theorem vhead_vsnoc {n : Nat} (v : Vector UInt64 (n + 1)) (x : UInt64) :
    vhead (vsnoc v x) = vhead v := by
  simp only [vsnoc, vhead_vcons]

theorem val_vsnoc {n : Nat} (v : Vector UInt64 n) (x : UInt64) :
    val (vsnoc v x) = val v + x.toNat * 2 ^ (64 * n) := by
  induction n with
  | zero => simp only [vsnoc, val_vcons, val_zero]; simp
  | succ n ih =>
    simp only [vsnoc, val_vcons, ih, val_succ v]
    rw [show 64 * (n + 1) = 64 + 64 * n by omega, Nat.pow_add]
    simp only [Nat.mul_add, Nat.mul_left_comm (x.toNat)]
    omega

/-- The all-zero vector. -/
def zeroV : (n : Nat) → Vector UInt64 n
  | 0 => ⟨#[], rfl⟩
  | n + 1 => vcons 0 (zeroV n)

theorem val_zeroV (n : Nat) : val (zeroV n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeroV, val_vcons, ih]

theorem vhead_addChain {n : Nat} (a b : Vector UInt64 (n + 1)) (c : UInt64) :
    vhead (addChain a b c).1 = (add64 (vhead a) (vhead b) c).1 := by
  simp only [addChain, vhead_vcons]

end Go.Arith
