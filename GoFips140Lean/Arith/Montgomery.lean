import GoFips140Lean.Arith.ModArith

/-! # Word-by-word Montgomery multiplication

Montgomery multiplication over `Vector UInt64 n` in the row shape of the
generated field code (`reference/go1.24.7/nistec/fiat/p256_fiat64.go`,
`p256Mul`; `p224Mul`, `p384Mul` and `p521Mul` have the same shape). With
`R = 2^(64 n)` and `m'` the word with `m' * p[0] ≡ -1 (mod 2^64)`, `montMul p m'
a b` is `a * b * R⁻¹ mod p`, stated without inverses as
`val r * R % val p = val a * val b % val p`.

## The row order of `p256Mul`

`p256Mul` processes the limbs of `arg1` one at a time, starting from limb 0.
Row `i` does the following, in this order.

1. Multiply `arg2` by the word `arg1[i]`: one `bits.Mul64` per limb of `arg2`,
   giving a low and a high word each. The `n + 1` words of the row product are
   `lo₀`, then `Add64(hi_{j-1}, lo_j, carry)` for `j = 1 … n-1` with carry 0
   into the first, then the top word `carry + hi_{n-1}` with a plain `+`.
2. Add the row product into the accumulator. In row 0 the accumulator is zero
   and this step is absent: the row product *is* the accumulator. In later
   rows the low `n` limbs are added with an `Add64` chain
   `Add64(acc_j, prod_j, carry)` from carry 0, and the top word with
   `Add64(acc_hi, prod_top, carry)`, whose carry out is kept as an extra bit.
3. `m := acc₀ * m'`, the low word of `bits.Mul64(acc₀, m')`. For P-256
   `m' = 1`, so the multiplication is absent and `m` is `acc₀` itself.
4. Multiply `p` by `m` exactly as in step 1. Products with a zero limb of `p`
   are absent (P-256's limb 2 is zero), and the chain is shortened to match.
5. Add the `n + 1` words of `m * p` to the `n + 1` words of the accumulator
   with an `Add64` chain from carry 0. The lowest sum is zero by the choice of
   `m`, so only its carry is kept (`_, x30 = bits.Add64(...)`).
6. Drop the low limb. The new top word is the chain's carry out plus the extra
   bit of step 2, with a plain `+` (absent in row 0).

After the last row the accumulator is below `2 p`, and the tail reduces it:
subtract `p` from the low `n` limbs with a `Sub64` chain, take the borrow of
`top - 0 - borrow`, and select with `cmovznz`: the subtracted limbs when that
borrow is 0, the unsubtracted limbs when it is 1.

## The generic definitions

`montRow` is one row in that order, in its general form: every step present,
with `m'` a parameter and no limb of `p` assumed zero. `montMul` folds
`montRow` over the limbs of `a` from a zero accumulator, then performs the
tail. The elisions of the generated code (row 0's missing addition, `m' = 1`,
zero limbs of `p`) are not modelled here; a row of the generated code is
matched against `montRow` through `montRow_contract`, which states the row's
value and its bound.

This file imports nothing from `GoFips140Lean/Go/`.
-/

namespace Go.Arith

/-! ## Vector plumbing -/

/-- The vector with limb `x` after the limbs of `v` (so `x` becomes the new
most significant limb). -/
def vsnoc : {n : Nat} → Vector UInt64 n → UInt64 → Vector UInt64 (n + 1)
  | 0, _, x => vcons x ⟨#[], rfl⟩
  | _ + 1, v, x => vcons (vhead v) (vsnoc (vtail v) x)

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

/-! ## Arithmetic normalisation

Products are normalised for `omega` by distributing, reassociating to the
right and moving the constant `2^64` to the front, so that every nonlinear
product is `2^64 * (x * y)` or `x * y` with `x` and `y` atoms. -/

theorem mul_pow64_left (a c : Nat) : a * (2 ^ 64 * c) = 2 ^ 64 * (a * c) :=
  Nat.mul_left_comm a (2 ^ 64) c

theorem mul_pow64_right (a c : Nat) : a * (c * 2 ^ 64) = 2 ^ 64 * (a * c) := by
  rw [Nat.mul_comm c, Nat.mul_left_comm]

/-! ## The row product -/

/-- The multiply-accumulate chain of step 1 above the lowest limb: limb `j` of
the result is `Add64(h, lo(x * b_j), c)`, where `h` is the high word of the
previous product and `c` the previous carry; the top word is `c + h`. -/
def mulAcc {n : Nat} (x : UInt64) (b : Vector UInt64 n) (h c : UInt64) :
    Vector UInt64 n × UInt64 :=
  match n, b with
  | 0, _ => (⟨#[], rfl⟩, c + h)
  | _ + 1, b =>
    let pr := mul64 x (vhead b)
    let s := add64 h pr.2 c
    let r := mulAcc x (vtail b) pr.1 s.2
    (vcons s.1 r.1, r.2)

/-- The row product `x * b` as `n` limbs and a top word, in the order of
step 1: the lowest limb is `lo(x * b_0)` and the rest is `mulAcc` from the
high word of that product and carry 0. -/
def mulRow {n : Nat} (x : UInt64) (b : Vector UInt64 n) : Vector UInt64 n × UInt64 :=
  match n, b with
  | 0, _ => (⟨#[], rfl⟩, 0)
  | _ + 1, b =>
    let pr := mul64 x (vhead b)
    let r := mulAcc x (vtail b) pr.1 0
    (vcons pr.2 r.1, r.2)

theorem mulAcc_spec {n : Nat} {x : UInt64} {b : Vector UInt64 n} {h c : UInt64}
    (hh : h.toNat ≤ 2 ^ 64 - 2) (hc : c.toNat ≤ 1) :
    val (mulAcc x b h c).1 + (mulAcc x b h c).2.toNat * 2 ^ (64 * n)
      = h.toNat + c.toNat + x.toNat * val b := by
  induction n generalizing h c with
  | zero =>
    simp only [mulAcc, val_zero, UInt64.toNat_add, Nat.mul_zero, Nat.pow_zero,
      Nat.mul_one, Nat.zero_add, Nat.add_zero]
    omega
  | succ n ih =>
    have h1 := mul64_spec x (vhead b)
    have h2 := mul64_hi_le x (vhead b)
    have h3 := add64_spec (a := h) (b := (mul64 x (vhead b)).2) hc
    have h4 := add64_carry_le (a := h) (b := (mul64 x (vhead b)).2) hc
    have h5 := ih (b := vtail b) h2 h4
    simp only [mulAcc, val_vcons]
    rw [val_succ b, show 64 * (n + 1) = 64 + 64 * n by omega, Nat.pow_add]
    generalize 2 ^ (64 * n) = R at *
    simp only [Nat.mul_add, mul_pow64_left] at h1 h3 h5 ⊢
    omega

theorem mulRow_spec {n : Nat} (x : UInt64) (b : Vector UInt64 n) :
    val (mulRow x b).1 + (mulRow x b).2.toNat * 2 ^ (64 * n) = x.toNat * val b := by
  cases n with
  | zero => simp [mulRow, val]
  | succ n =>
    have h1 := mul64_spec x (vhead b)
    have h2 := mul64_hi_le x (vhead b)
    have h5 := mulAcc_spec (x := x) (b := vtail b) h2 (c := 0) (by simp)
    simp only [mulRow, val_vcons]
    rw [val_succ b, show 64 * (n + 1) = 64 + 64 * n by omega, Nat.pow_add]
    generalize 2 ^ (64 * n) = R at *
    simp only [UInt64.toNat_zero] at h5
    simp only [Nat.mul_add, mul_pow64_left] at h1 h5 ⊢
    omega

theorem vhead_mulRow {n : Nat} (x : UInt64) (b : Vector UInt64 (n + 1)) :
    vhead (mulRow x b).1 = (mul64 x (vhead b)).2 := by
  simp only [mulRow, vhead_vcons]

/-! ## The accumulator and one row -/

/-- The accumulator: `n` limbs and a top word. -/
structure Acc (n : Nat) where
  lo : Vector UInt64 n
  hi : UInt64

/-- The value of an accumulator: `val lo + hi * 2^(64 n)`. -/
def Acc.val {n : Nat} (a : Acc n) : Nat :=
  Go.Arith.val a.lo + a.hi.toNat * 2 ^ (64 * n)

/-- Steps 1 and 2 of a row: the row product `ai * b` added into `acc`. Returns
the `n + 1` words of the sum and the extra bit carried out of its top word. -/
def rowAdd {n : Nat} (acc : Acc n) (ai : UInt64) (b : Vector UInt64 n) :
    Vector UInt64 (n + 1) × UInt64 :=
  let pr := mulRow ai b
  let s := addChain acc.lo pr.1 0
  let t := add64 acc.hi pr.2 s.2
  (vsnoc s.1 t.1, t.2)

/-- Step 3 of a row: `m`, the low word of `acc₀ * m'`, where `acc₀` is the
lowest word of the accumulator after step 2. -/
def montRowM {n : Nat} (m' : UInt64) (acc : Acc n) (ai : UInt64)
    (b : Vector UInt64 n) : UInt64 :=
  (mul64 (vhead (rowAdd acc ai b).1) m').2

/-- One row of word-by-word Montgomery multiplication, in the order of
`p256Mul`: add `ai * b` into `acc` (steps 1 and 2), compute `m` from the
lowest word (step 3), add `m * p` (steps 4 and 5) and drop the lowest word
(step 6). -/
def montRow {n : Nat} (p : Vector UInt64 n) (m' : UInt64) (acc : Acc n)
    (ai : UInt64) (b : Vector UInt64 n) : Acc n :=
  let S := rowAdd acc ai b
  let m := (mul64 (vhead S.1) m').2
  let q := mulRow m p
  let u := addChain S.1 (vsnoc q.1 q.2) 0
  { lo := vtail u.1, hi := u.2 + S.2 }

theorem rowAdd_spec {n : Nat} (acc : Acc n) (ai : UInt64) (b : Vector UInt64 n) :
    val (rowAdd acc ai b).1 + (rowAdd acc ai b).2.toNat * 2 ^ (64 * (n + 1))
      = acc.val + ai.toNat * val b ∧ (rowAdd acc ai b).2.toNat ≤ 1 := by
  have hp := mulRow_spec ai b
  have hs := addChain_spec (a := acc.lo) (b := (mulRow ai b).1) (c := 0) (by simp)
  have hsc := addChain_carry_le (a := acc.lo) (b := (mulRow ai b).1) (c := 0) (by simp)
  have ht := add64_spec (a := acc.hi) (b := (mulRow ai b).2) hsc
  have htc := add64_carry_le (a := acc.hi) (b := (mulRow ai b).2) hsc
  simp only [rowAdd, val_vsnoc, Acc.val]
  refine ⟨?_, htc⟩
  rw [show 64 * (n + 1) = 64 * n + 64 by omega, Nat.pow_add]
  have ht' := congrArg (· * 2 ^ (64 * n)) ht
  simp only [UInt64.toNat_zero, Nat.add_zero] at hs ht'
  generalize 2 ^ (64 * n) = R at *
  simp only [Nat.add_mul, Nat.mul_assoc, mul_pow64_left, mul_pow64_right] at hp hs ht' ⊢
  omega

/-- The value of the row's `m` in terms of the row's inputs:
`m = ((acc.lo₀ + ai * b₀) mod 2^64) * m' mod 2^64`, the lowest word of the
accumulator after step 2 times `m'`. -/
theorem montRowM_toNat {n : Nat} {m' : UInt64} {acc : Acc n} {ai : UInt64}
    {b : Vector UInt64 n} (hn : 0 < n) :
    (montRowM m' acc ai b).toNat
      = (acc.lo[0].toNat + ai.toNat * b[0].toNat) % 2 ^ 64 * m'.toNat % 2 ^ 64 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  show (mul64 (vhead (rowAdd acc ai b).1) m').2.toNat
    = ((vhead acc.lo).toNat + ai.toNat * (vhead b).toNat) % 2 ^ 64 * m'.toNat % 2 ^ 64
  simp only [rowAdd, vhead_vsnoc, vhead_addChain, vhead_mulRow, mul64, add64,
    UInt64.toNat_ofNat', UInt64.toNat_zero, Nat.add_zero, Nat.add_mod_mod]

/-- The lowest word of `S + m * p` is zero when `m = S * m' mod 2^64` and
`m' * p₀ ≡ -1 (mod 2^64)`. -/
theorem mont_low_zero (s m' p0 : Nat) (hm : (m' * p0 + 1) % 2 ^ 64 = 0) :
    (s + s * m' % 2 ^ 64 * p0 % 2 ^ 64) % 2 ^ 64 = 0 := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hm
  have hd := Nat.div_add_mod (s * m') (2 ^ 64)
  generalize s * m' / 2 ^ 64 = q at hd
  generalize s * m' % 2 ^ 64 = m at hd ⊢
  rw [Nat.add_mod_mod]
  have e : s + m * p0 + 2 ^ 64 * (q * p0) = 2 ^ 64 * (s * k) := by
    calc s + m * p0 + 2 ^ 64 * (q * p0) = (2 ^ 64 * q + m) * p0 + s := by
          rw [Nat.add_mul, Nat.mul_assoc]; omega
      _ = s * m' * p0 + s := by rw [hd]
      _ = s * (m' * p0 + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      _ = 2 ^ 64 * (s * k) := by rw [hk, Nat.mul_left_comm]
  have h2 : (s + m * p0) % 2 ^ 64 = 2 ^ 64 * (s * k) % 2 ^ 64 := by
    rw [← e, Nat.add_mul_mod_self_left]
  rw [h2, Nat.mul_mod_right]

/-- The value equation of a row, for a nonempty vector. -/
theorem montRow_val {n : Nat} {p : Vector UInt64 (n + 1)} {m' : UInt64}
    {acc : Acc (n + 1)} {ai : UInt64} {b : Vector UInt64 (n + 1)}
    (hm : (m'.toNat * (vhead p).toNat + 1) % 2 ^ 64 = 0) :
    (montRow p m' acc ai b).val * 2 ^ 64
      = acc.val + ai.toNat * val b + (montRowM m' acc ai b).toNat * val p := by
  show Acc.val (montRow p m' acc ai b) * 2 ^ 64
    = acc.val + ai.toNat * val b + (mul64 (vhead (rowAdd acc ai b).1) m').2.toNat * val p
  obtain ⟨hS, hS2⟩ := rowAdd_spec acc ai b
  unfold montRow
  dsimp only
  generalize rowAdd acc ai b = S at *
  obtain ⟨S1, S2⟩ := S
  dsimp only at *
  generalize acc.val = A at *
  have hlow : (vhead (addChain S1 (vsnoc (mulRow (mul64 (vhead S1) m').2 p).1
      (mulRow (mul64 (vhead S1) m').2 p).2) 0).1).toNat = 0 := by
    rw [vhead_addChain, vhead_vsnoc, vhead_mulRow]
    simp only [add64, mul64, UInt64.toNat_ofNat', UInt64.toNat_zero, Nat.add_zero]
    exact mont_low_zero _ _ _ hm
  generalize (mul64 (vhead S1) m').2 = m at *
  have hq := mulRow_spec m p
  generalize mulRow m p = Q at *
  obtain ⟨q1, q2⟩ := Q
  dsimp only at *
  have hu := addChain_spec (a := S1) (b := vsnoc q1 q2) (c := 0) (by simp)
  have huc := addChain_carry_le (a := S1) (b := vsnoc q1 q2) (c := 0) (by simp)
  have hsplit := val_succ (addChain S1 (vsnoc q1 q2) 0).1
  rw [val_vsnoc] at hu
  generalize addChain S1 (vsnoc q1 q2) 0 = U at *
  obtain ⟨u1, u2⟩ := U
  dsimp only at *
  simp only [Acc.val]
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [show 64 * (n + 1 + 1) = 64 + 64 * (n + 1) by omega, Nat.pow_add] at hS hu
  rw [hlow] at hsplit
  simp only [UInt64.toNat_zero, Nat.add_zero, Nat.zero_add] at hu hsplit
  generalize 2 ^ (64 * (n + 1)) = R at *
  simp only [Nat.add_mul, Nat.mul_assoc, mul_pow64_left, mul_pow64_right]
    at hS hq hu hsplit ⊢
  omega

/-- The row contract. For `0 < n` and `m'` with `m' * p[0] ≡ -1 (mod 2^64)`:

* the value equation: the row's result times `2^64` is
  `acc + ai * b + m * p`, where `m = montRowM m' acc ai b` is the word the row
  computes in step 3. The dropped lowest word is zero, so nothing is lost.
* the bound: if `acc < 2 p` and `b < p` (and `p < 2^(64 n)`), the result is
  again below `2 p`.

The value equation holds with no bound on `acc`, `ai` or `b`. The premise
`val p < 2^(64 n)` of the bound is unused (it holds for every vector, by
`val_lt`); it is kept to match the stated contract. `hn` is needed for `p[0]`
in `hm` to typecheck. `montRowM_toNat` gives `m` in terms of the inputs. -/
theorem montRow_contract {n : Nat} {p : Vector UInt64 n} {m' : UInt64}
    {acc : Acc n} {ai : UInt64} {b : Vector UInt64 n} (hn : 0 < n)
    (hm : (m'.toNat * p[0].toNat + 1) % 2 ^ 64 = 0) :
    (montRow p m' acc ai b).val * 2 ^ 64
        = acc.val + ai.toNat * val b + (montRowM m' acc ai b).toNat * val p ∧
      (acc.val < 2 * val p → val b < val p → val p < 2 ^ (64 * n) →
        (montRow p m' acc ai b).val < 2 * val p) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hv := montRow_val (p := p) (acc := acc) (ai := ai) (b := b) hm
  refine ⟨hv, fun hacc hb _ => ?_⟩
  have hai := ai.toNat_lt
  have hmm := (montRowM m' acc ai b).toNat_lt
  have h1 : ai.toNat * val b ≤ 18446744073709551615 * val b :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (montRowM m' acc ai b).toNat * val p ≤ 18446744073709551615 * val p :=
    Nat.mul_le_mul_right _ (by omega)
  refine Nat.lt_of_not_le fun hge => ?_
  have h3 : 2 * val p * 2 ^ 64 ≤ (montRow p m' acc ai b).val * 2 ^ 64 :=
    Nat.mul_le_mul_right _ hge
  omega

/-! ## Multiplication -/

/-- The rows of `montMul`: `montRow` with each limb of `a` in turn, from limb
0 up, threading the accumulator. -/
def montLoop {n : Nat} (p : Vector UInt64 n) (m' : UInt64) (b : Vector UInt64 n) :
    {k : Nat} → Vector UInt64 k → Acc n → Acc n
  | 0, _, acc => acc
  | _ + 1, a, acc => montLoop p m' b (vtail a) (montRow p m' acc (vhead a) b)

/-- Word-by-word Montgomery multiplication, in the order of `p256Mul`: the
rows over the limbs of `a` from a zero accumulator, then the tail: subtract
`p` from the low limbs (`(t, br) := lo - p`), take the borrow `c` of
`hi - 0 - br`, and select `t` when `c = 0` and the unsubtracted limbs when
`c = 1`. -/
def montMul {n : Nat} (p : Vector UInt64 n) (m' : UInt64) (a b : Vector UInt64 n) :
    Vector UInt64 n :=
  let r := montLoop p m' b a ⟨zeroV n, 0⟩
  let t := subChain r.lo p 0
  selectV (sub64 r.hi 0 t.2).2 t.1 r.lo

/-- Montgomery squaring: `montMul` with both operands `a`. -/
def montSquare {n : Nat} (p : Vector UInt64 n) (m' : UInt64) (a : Vector UInt64 n) :
    Vector UInt64 n :=
  montMul p m' a a

/-- The rows of `montMul` over `k` limbs of `a` add `a * b` and some multiple
of `p` into the accumulator and divide by `2^(64 k)`, and keep it below
`2 p`. This is the row invariant, by induction on `k`.

`hn` is needed for `p[0]` in `hm` to typecheck. `hlt` is passed to the bound
part of `montRow_contract`, which does not use it (it holds for every vector,
by `val_lt`). -/
theorem montLoop_spec {n : Nat} {p : Vector UInt64 n} {m' : UInt64}
    {b : Vector UInt64 n} (hn : 0 < n)
    (hm : (m'.toNat * p[0].toNat + 1) % 2 ^ 64 = 0)
    (hlt : val p < 2 ^ (64 * n)) (hb : val b < val p) :
    ∀ {k : Nat} (a : Vector UInt64 k) (acc : Acc n), acc.val < 2 * val p →
      ∃ M, (montLoop p m' b a acc).val * 2 ^ (64 * k)
          = acc.val + val a * val b + M * val p ∧
        (montLoop p m' b a acc).val < 2 * val p := by
  intro k
  induction k with
  | zero =>
    intro a acc hacc
    exact ⟨0, by simp [montLoop, val], hacc⟩
  | succ k ih =>
    intro a acc hacc
    obtain ⟨hv, hbd⟩ := montRow_contract (acc := acc) (ai := vhead a) (b := b) hn hm
    obtain ⟨M, hM, hlt'⟩ := ih (vtail a) _ (hbd hacc hb hlt)
    refine ⟨(montRowM m' acc (vhead a) b).toNat + 2 ^ 64 * M, ?_, hlt'⟩
    simp only [montLoop]
    rw [val_succ a, show 64 * (k + 1) = 64 * k + 64 by omega, Nat.pow_add]
    have hM' := congrArg (· * 2 ^ 64) hM
    generalize 2 ^ (64 * k) = R at *
    simp only [Nat.add_mul, Nat.mul_assoc, mul_pow64_right] at hv hM' ⊢
    omega

/-- `montMul p m' a b` is below `p` and is `a * b * R⁻¹ mod p`, stated without
inverses, for `R = 2^(64 n)`.

`hn` is needed for `p[0]` in `hm` to typecheck. `_hodd` and `_ha` are kept to
match the stated signature but are not used: `hm` already makes `p[0]`, and so
`p`, odd, and the rows need only each limb of `a` to be a word, not
`val a < val p`. `hlt` holds for every vector (`val_lt`); it is used for the
final reduction, and it is unused in the bound part of `montRow_contract`. -/
theorem montMul_correct {n : Nat} {p : Vector UInt64 n} {m' : UInt64}
    {a b : Vector UInt64 n} (_hodd : val p % 2 = 1) (hlt : val p < 2 ^ (64 * n))
    (hn : 0 < n) (hm : (m'.toNat * p[0].toNat + 1) % 2 ^ 64 = 0)
    (_ha : val a < val p) (hb : val b < val p) :
    val (montMul p m' a b) < val p ∧
      val (montMul p m' a b) * 2 ^ (64 * n) % val p = val a * val b % val p := by
  have h0 : (⟨zeroV n, 0⟩ : Acc n).val = 0 := by simp [Acc.val, val_zeroV]
  obtain ⟨M, hM, hr⟩ := montLoop_spec hn hm hlt hb a ⟨zeroV n, 0⟩ (by omega)
  rw [h0, Nat.zero_add] at hM
  unfold montMul
  simp only [sub64_zero_borrow]
  generalize montLoop p m' b a ⟨zeroV n, 0⟩ = r at *
  obtain ⟨lo, hi⟩ := r
  simp only [Acc.val] at hM hr
  dsimp only
  have ht := subChain_spec (a := lo) (b := p) (c := 0) (by simp)
  have hbr := subChain_borrow_le (a := lo) (b := p) (c := 0) (by simp)
  have hltt := val_lt (subChain lo p 0).1
  generalize subChain lo p 0 = T at *
  obtain ⟨t, b1⟩ := T
  dsimp only at *
  simp only [UInt64.toNat_zero, Nat.add_zero] at ht
  generalize hV : val lo + hi.toNat * 2 ^ (64 * n) = V at hM hr
  generalize 2 ^ (64 * n) = R at *
  have hhi : hi.toNat ≤ 1 := by
    refine Nat.le_of_not_lt fun h2 => ?_
    have : 2 * R ≤ hi.toNat * R := Nat.mul_le_mul_right _ h2
    omega
  -- `x * R % p = a * b % p` from `V = x + p` and `V * R = a * b + M * p`.
  have red : ∀ x, V = x + val p → x * R % val p = val a * val b % val p := by
    intro x hx
    rw [← Nat.add_mul_mod_self_left (x * R) (val p) R, ← Nat.add_mul, ← hx, hM,
      Nat.add_mul_mod_self_right]
  by_cases hc : hi.toNat < b1.toNat
  · simp only [hc, ↓reduceIte, selectV_one]
    have h1 : hi.toNat = 0 := by omega
    have h2 : b1.toNat = 1 := by omega
    rw [h1, Nat.zero_mul, Nat.add_zero] at hV
    rw [h2, Nat.one_mul] at ht
    subst hV
    refine ⟨by omega, ?_⟩
    rw [hM, Nat.add_mul_mod_self_right]
  · simp only [hc, ↓reduceIte, selectV_zero]
    have key : V = val t + val p := by
      rcases (by omega : hi.toNat = 0 ∨ hi.toNat = 1) with h1 | h1 <;>
      rcases (by omega : b1.toNat = 0 ∨ b1.toNat = 1) with h2 | h2 <;>
      rw [h1] at hV <;> rw [h2] at ht <;> simp only [Nat.zero_mul, Nat.one_mul,
        Nat.add_zero] at hV ht <;> omega
    exact ⟨by omega, red _ key⟩

theorem montSquare_correct {n : Nat} {p : Vector UInt64 n} {m' : UInt64}
    {a : Vector UInt64 n} (hodd : val p % 2 = 1) (hlt : val p < 2 ^ (64 * n))
    (hn : 0 < n) (hm : (m'.toNat * p[0].toNat + 1) % 2 ^ 64 = 0)
    (ha : val a < val p) :
    val (montSquare p m' a) < val p ∧
      val (montSquare p m' a) * 2 ^ (64 * n) % val p = val a * val a % val p :=
  montMul_correct hodd hlt hn hm ha ha

end Go.Arith
