import GoFips140Lean.Go.KernelRfl
import GoFips140Lean.Go.Bits
import GoFips140Lean.Phase1.BitsSrc

/-! # `math/bits` from source equals the evaluator's built-ins

`bits.Add64`, `bits.Sub64` and `bits.Mul64` (go1.24.7, `math/bits/bits.go`)
are lowered from the pinned source into `bitsAdd64Fn`, `bitsSub64Fn` and
`bitsMul64Fn` (GoFips140Lean/Phase1/BitsSrc.lean). The theorems here run each
lowered body with the evaluator on any 64-bit inputs and show that its named
results end equal to the pair the evaluator's built-in tuple statement
computes: `Go.Arith.add64`, `Go.Arith.sub64` and `Go.Arith.mul64`, which
`Go.bitsAdd64`, `Go.bitsSub64` and `Go.bitsMul64` (Go/Bits.lean) are bound to.

* `add64_source` and `sub64_source` hold for every carry-in and borrow-in,
  including those above 1, because `add64` and `sub64` are Go's exact
  formulas. Both are definitional equalities checked by `kernel_rfl`.
* `mul64_source` is in two steps. `mul64_run` (by `kernel_rfl`) reads the
  run's results as `mul64Hi x y` and `x * y`, where `mul64Hi` is Go's
  computation of the high word from 32-bit halves, written over `UInt64`.
  `mul64Hi_toNat` then shows by arithmetic that no step of that computation
  wraps, so the high word is `(x * y) / 2^64` over `Nat`.

The main statements name `Go.Arith.*`; `bitsAdd64_source`, `bitsSub64_source`
and `bitsMul64_source` state the same thing with the evaluator's built-in
names `Go.bitsAdd64`, `Go.bitsSub64` and `Go.bitsMul64`, which unfold to
`Go.Arith.add64`, `sub64` and `mul64`.

The claims are about Go's source semantics. Compiled Go on amd64 and arm64
replaces `Add64` and `Sub64` with a hardware add-with-carry that treats any
nonzero carry-in or borrow-in as 1, so for a carry-in or borrow-in of 2 or 3,
which Go documents as undefined, a compiled program can differ from the
source. The model agrees with compiled Go whenever the carry is 0 or 1, which
covers everything fiat passes. -/

namespace Go.Gate.Bits

open Go Go.Phase1.Bits

/-- Run a lowered function on named arguments: the arguments must name the
    parameters in order. The body runs from an empty store, and the result is
    the value of each of `results` in the environment when the body ends
    without returning a value (a bare `return`, or the end of the body).
    `none` if the arguments do not match the parameters, the body panics or
    returns a value, or a result is unbound. -/
def runBits (f : GoFunc) (results : List String) (args : List (String × GoValue)) :
    Option (List GoValue) :=
  if args.map Prod.fst == f.params.map Prod.fst then
    match bindParams (f.params.map Prod.fst) (args.map Prod.snd) with
    | none => none
    | some env =>
        match evalStmts { env := env, store := { arrays := fun _ => #[] } } f.body with
        | .ok (st', none) => results.mapM fun r => st'.env.lookup r
        | _ => none
  else none

/-! ## The result names

The theorems name the results as the source does; these check that the
names are the ones `Go.resultNames` reads from the parsed signatures. -/

#guard decide (resultNames bitsAdd64Sig = ["sum", "carryOut"])
theorem add64_resultNames : resultNames bitsAdd64Sig = ["sum", "carryOut"] := by decide
#guard decide (resultNames bitsSub64Sig = ["diff", "borrowOut"])
theorem sub64_resultNames : resultNames bitsSub64Sig = ["diff", "borrowOut"] := by decide
#guard decide (resultNames bitsMul64Sig = ["hi", "lo"])
theorem mul64_resultNames : resultNames bitsMul64Sig = ["hi", "lo"] := by decide

-- Each lowered body declares its two named results, then runs the source
-- body's statements: 3, 3 and 13 of them, less `Mul64`'s `const mask32`,
-- which is folded into its uses.
#guard bitsAdd64Fn.body.length == 5
#guard bitsSub64Fn.body.length == 5
#guard bitsMul64Fn.body.length == 14

/-! ## `Add64` -/

#guard runBits bitsAdd64Fn ["sum", "carryOut"]
    [("x", .u64 0xffffffffffffffff), ("y", .u64 0xffffffffffffffff), ("carry", .u64 3)]
  == some [.u64 (Go.Arith.add64 0xffffffffffffffff 0xffffffffffffffff 3).1,
           .u64 (Go.Arith.add64 0xffffffffffffffff 0xffffffffffffffff 3).2]
#guard runBits bitsAdd64Fn ["sum", "carryOut"]
    [("x", .u64 0x8000000000000000), ("y", .u64 0x7fffffffffffffff), ("carry", .u64 1)]
  == some [.u64 0, .u64 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl add64_source : ∀ x y c : UInt64,
    runBits bitsAdd64Fn ["sum", "carryOut"] [("x", .u64 x), ("y", .u64 y), ("carry", .u64 c)]
      = some [.u64 (Go.Arith.add64 x y c).1, .u64 (Go.Arith.add64 x y c).2]

/-! ## `Sub64` -/

#guard runBits bitsSub64Fn ["diff", "borrowOut"]
    [("x", .u64 0x8000000000000000), ("y", .u64 0x7fffffffffffffff), ("borrow", .u64 3)]
  == some [.u64 (Go.Arith.sub64 0x8000000000000000 0x7fffffffffffffff 3).1,
           .u64 (Go.Arith.sub64 0x8000000000000000 0x7fffffffffffffff 3).2]
#guard runBits bitsSub64Fn ["diff", "borrowOut"]
    [("x", .u64 0), ("y", .u64 0), ("borrow", .u64 1)]
  == some [.u64 0xffffffffffffffff, .u64 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl sub64_source : ∀ x y c : UInt64,
    runBits bitsSub64Fn ["diff", "borrowOut"] [("x", .u64 x), ("y", .u64 y), ("borrow", .u64 c)]
      = some [.u64 (Go.Arith.sub64 x y c).1, .u64 (Go.Arith.sub64 x y c).2]

/-! ## `Mul64`

Go computes the high word from the 32-bit halves of `x` and `y`:

    const mask32 = 1<<32 - 1
    x0 := x & mask32; x1 := x >> 32; y0 := y & mask32; y1 := y >> 32
    w0 := x0 * y0
    t := x1*y0 + w0>>32
    w1 := t & mask32; w2 := t >> 32
    w1 += x0 * y1
    hi = x1*y1 + w2 + w1>>32

and the low word as the wrapping product `lo = x * y`. -/

/-- Go's `Mul64` high word, step for step, over `UInt64`. -/
def mul64Hi (x y : UInt64) : UInt64 :=
  let x0 := x &&& 4294967295
  let x1 := x >>> 32
  let y0 := y &&& 4294967295
  let y1 := y >>> 32
  let w0 := x0 * y0
  let t := x1 * y0 + (w0 >>> 32)
  let w1 := t &&& 4294967295
  let w2 := t >>> 32
  let w1 := w1 + x0 * y1
  x1 * y1 + w2 + (w1 >>> 32)

#guard runBits bitsMul64Fn ["hi", "lo"]
    [("x", .u64 0x123456789abcdef0), ("y", .u64 0xfedcba9876543210)]
  == some [.u64 (mul64Hi 0x123456789abcdef0 0xfedcba9876543210),
           .u64 (0x123456789abcdef0 * 0xfedcba9876543210)]
#guard runBits bitsMul64Fn ["hi", "lo"]
    [("x", .u64 0xffffffffffffffff), ("y", .u64 0xffffffffffffffff)]
  == some [.u64 (mul64Hi 0xffffffffffffffff 0xffffffffffffffff), .u64 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl mul64_run : ∀ x y : UInt64,
    runBits bitsMul64Fn ["hi", "lo"] [("x", .u64 x), ("y", .u64 y)]
      = some [.u64 (mul64Hi x y), .u64 (x * y)]

/-! ### The high word over `Nat`

Each step of `mul64Hi` stays below `2^64`, so it computes the same number
over `Nat`. With `x = x1*2^32 + x0` and `y = y1*2^32 + y0`, the halves below
`2^32`:

* `w0 = x0*y0 ≤ (2^32-1)^2`;
* `t = x1*y0 + w0/2^32 ≤ (2^32-1)^2 + (2^32-1) < 2^64`;
* `w1 + x0*y1 ≤ (2^32-1) + (2^32-1)^2 < 2^64`;

and `x*y = (x1*y1 + w2 + (w1 + x0*y1)/2^32)*2^64 + ((w1 + x0*y1)%2^32)*2^32 + w0%2^32`,
where the last two terms are below `2^64`. -/

/-- The low 32 bits of a word, as a number. -/
theorem toNat_and_mask32 (v : UInt64) : (v &&& 4294967295).toNat = v.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]
  show v.toNat &&& 2 ^ 32 - 1 = _
  exact Nat.and_two_pow_sub_one_eq_mod _ _

/-- The high 32 bits of a word, as a number. -/
theorem toNat_shiftRight_32 (v : UInt64) : (v >>> 32).toNat = v.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem toNat_mul_of_lt {p q : UInt64} (h : p.toNat * q.toNat < 2 ^ 64) :
    (p * q).toNat = p.toNat * q.toNat := by
  rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt h

theorem toNat_add_of_lt {p q : UInt64} (h : p.toNat + q.toNat < 2 ^ 64) :
    (p + q).toNat = p.toNat + q.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

/-- The product of two numbers split at `2^32`. -/
theorem mul_split_32 (a1 a0 b1 b0 : Nat) :
    (a1 * 2 ^ 32 + a0) * (b1 * 2 ^ 32 + b0)
      = a1 * b1 * 2 ^ 64 + a1 * b0 * 2 ^ 32 + a0 * b1 * 2 ^ 32 + a0 * b0 := by
  grind

/-- Two halves below `2^32` multiply to at most `(2^32-1)^2`. -/
theorem mul_halves_le {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    a * b ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
  Nat.mul_le_mul (by omega) (by omega)

/-- Go's high word is the high word of the 128-bit product. -/
theorem mul64Hi_toNat (x y : UInt64) :
    (mul64Hi x y).toNat = x.toNat * y.toNat / 2 ^ 64 := by
  have ha := x.toNat_lt
  have hb := y.toNat_lt
  simp only [mul64Hi]
  generalize hx0 : x &&& 4294967295 = x0
  generalize hx1 : x >>> 32 = x1
  generalize hy0 : y &&& 4294967295 = y0
  generalize hy1 : y >>> 32 = y1
  have nx0 : x0.toNat = x.toNat % 2 ^ 32 := hx0 ▸ toNat_and_mask32 x
  have nx1 : x1.toNat = x.toNat / 2 ^ 32 := hx1 ▸ toNat_shiftRight_32 x
  have ny0 : y0.toNat = y.toNat % 2 ^ 32 := hy0 ▸ toNat_and_mask32 y
  have ny1 : y1.toNat = y.toNat / 2 ^ 32 := hy1 ▸ toNat_shiftRight_32 y
  have bx0 : x0.toNat < 2 ^ 32 := by omega
  have bx1 : x1.toNat < 2 ^ 32 := by omega
  have by0 : y0.toNat < 2 ^ 32 := by omega
  have by1 : y1.toNat < 2 ^ 32 := by omega
  -- w0 = x0 * y0
  have bS := mul_halves_le bx0 by0
  generalize hw0 : x0 * y0 = w0
  have nw0 : w0.toNat = x0.toNat * y0.toNat := hw0 ▸ toNat_mul_of_lt (by omega)
  generalize hw0h : w0 >>> 32 = w0h
  have nw0h : w0h.toNat = w0.toNat / 2 ^ 32 := hw0h ▸ toNat_shiftRight_32 w0
  -- t = x1*y0 + w0>>32
  have bQ := mul_halves_le bx1 by0
  generalize hq : x1 * y0 = q
  have nq : q.toNat = x1.toNat * y0.toNat := hq ▸ toNat_mul_of_lt (by omega)
  generalize ht : q + w0h = t
  have nt : t.toNat = q.toNat + w0h.toNat := ht ▸ toNat_add_of_lt (by omega)
  generalize hw1 : t &&& 4294967295 = w1
  have nw1 : w1.toNat = t.toNat % 2 ^ 32 := hw1 ▸ toNat_and_mask32 t
  generalize hw2 : t >>> 32 = w2
  have nw2 : w2.toNat = t.toNat / 2 ^ 32 := hw2 ▸ toNat_shiftRight_32 t
  -- w1 += x0*y1
  have bR := mul_halves_le bx0 by1
  generalize hr : x0 * y1 = r
  have nr : r.toNat = x0.toNat * y1.toNat := hr ▸ toNat_mul_of_lt (by omega)
  generalize hw1' : w1 + r = w1'
  have nw1' : w1'.toNat = w1.toNat + r.toNat := hw1' ▸ toNat_add_of_lt (by omega)
  generalize hw1h : w1' >>> 32 = w1h
  have nw1h : w1h.toNat = w1'.toNat / 2 ^ 32 := hw1h ▸ toNat_shiftRight_32 w1'
  -- hi = x1*y1 + w2 + w1>>32
  have bP := mul_halves_le bx1 by1
  generalize hp : x1 * y1 = p
  have np : p.toNat = x1.toNat * y1.toNat := hp ▸ toNat_mul_of_lt (by omega)
  -- the product, split at 2^32
  have hab : x.toNat * y.toNat
      = x1.toNat * y1.toNat * 2 ^ 64 + x1.toNat * y0.toNat * 2 ^ 32
        + x0.toNat * y1.toNat * 2 ^ 32 + x0.toNat * y0.toNat := by
    have ex : x.toNat = x1.toNat * 2 ^ 32 + x0.toNat := by omega
    have ey : y.toNat = y1.toNat * 2 ^ 32 + y0.toNat := by omega
    rw [ex, ey]
    exact mul_split_32 _ _ _ _
  have hlt : x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
  rw [UInt64.toNat_add, UInt64.toNat_add]
  omega

/-- Go's low word, the wrapping product, is the low word of the product. -/
theorem mul_eq_mul64_lo (x y : UInt64) : x * y = (Go.Arith.mul64 x y).2 := by
  apply UInt64.toNat_inj.mp
  simp only [Go.Arith.mul64, UInt64.toNat_mul, UInt64.toNat_ofNat']

/-- Go's high word is `mul64`'s. -/
theorem mul64Hi_eq_mul64_hi (x y : UInt64) : mul64Hi x y = (Go.Arith.mul64 x y).1 := by
  apply UInt64.toNat_inj.mp
  have hd : x.toNat * y.toNat / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' x.toNat_lt y.toNat_lt)
  simp only [Go.Arith.mul64, UInt64.toNat_ofNat', mul64Hi_toNat]
  exact (Nat.mod_eq_of_lt hd).symm

theorem mul64_source (x y : UInt64) :
    runBits bitsMul64Fn ["hi", "lo"] [("x", .u64 x), ("y", .u64 y)]
      = some [.u64 (Go.Arith.mul64 x y).1, .u64 (Go.Arith.mul64 x y).2] := by
  rw [mul64_run, mul64Hi_eq_mul64_hi, mul_eq_mul64_lo]

/-! ## The same, in the built-ins' names -/

theorem bitsAdd64_source (x y c : UInt64) :
    runBits bitsAdd64Fn ["sum", "carryOut"] [("x", .u64 x), ("y", .u64 y), ("carry", .u64 c)]
      = some [.u64 (Go.bitsAdd64 x y c).1, .u64 (Go.bitsAdd64 x y c).2] := by
  unfold Go.bitsAdd64
  exact add64_source x y c

theorem bitsSub64_source (x y c : UInt64) :
    runBits bitsSub64Fn ["diff", "borrowOut"] [("x", .u64 x), ("y", .u64 y), ("borrow", .u64 c)]
      = some [.u64 (Go.bitsSub64 x y c).1, .u64 (Go.bitsSub64 x y c).2] := by
  unfold Go.bitsSub64
  exact sub64_source x y c

theorem bitsMul64_source (x y : UInt64) :
    runBits bitsMul64Fn ["hi", "lo"] [("x", .u64 x), ("y", .u64 y)]
      = some [.u64 (Go.bitsMul64 x y).1, .u64 (Go.bitsMul64 x y).2] := by
  unfold Go.bitsMul64
  exact mul64_source x y

end Go.Gate.Bits
