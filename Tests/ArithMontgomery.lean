import GoFips140Lean.Arith.Montgomery

/-! Known-answer checks for word-by-word Montgomery multiplication.

Each check compares `montMul` with `a * b * R⁻¹ mod p`, where `R⁻¹` is an
explicit literal whose inverse property is checked alongside it. -/

open Go.Arith

/-! ## One limb: `p = 2^64 - 2^32 + 1`, `R = 2^64` -/

def p1 : Vector UInt64 1 := #v[0xffffffff00000001]
/-- `m' = -p⁻¹ mod 2^64`. -/
def m1 : UInt64 := 0xfffffffeffffffff
/-- `R⁻¹ mod p` for `R = 2^64`. -/
def rinv1 : Nat := 0xfffffffe00000001

#guard (m1.toNat * p1[0].toNat + 1) % 2 ^ 64 = 0
#guard rinv1 * 2 ^ 64 % val p1 = 1

def a1 : Vector UInt64 1 := #v[0x123456789abcdef0]
def b1 : Vector UInt64 1 := #v[0xfedcba9876543210]

#guard val (montMul p1 m1 a1 b1) = val a1 * val b1 * rinv1 % val p1
#guard montMul p1 m1 a1 b1 = #v[0x9899480bfaeafd21]
-- Both operands at `p - 1`.
#guard val (montMul p1 m1 #v[0xffffffff00000000] #v[0xffffffff00000000])
  = (val p1 - 1) * (val p1 - 1) * rinv1 % val p1
#guard montMul p1 m1 #v[0xffffffff00000000] #v[0xffffffff00000000] = #v[0xfffffffe00000001]
-- A zero operand gives zero.
#guard montMul p1 m1 #v[0] b1 = #v[0]
#guard montMul p1 m1 a1 #v[0] = #v[0]

/-! ## Two limbs, a small odd modulus: `p = 13`, `R = 2^128` -/

def p2 : Vector UInt64 2 := #v[13, 0]
def m2 : UInt64 := 0xb13b13b13b13b13b
/-- `R⁻¹ mod 13` for `R = 2^128`. -/
def rinv2 : Nat := 3

#guard (m2.toNat * p2[0].toNat + 1) % 2 ^ 64 = 0
#guard rinv2 * 2 ^ 128 % val p2 = 1

#guard val (montMul p2 m2 #v[7, 0] #v[11, 0]) = 7 * 11 * rinv2 % 13
#guard montMul p2 m2 #v[7, 0] #v[11, 0] = #v[10, 0]
#guard montMul p2 m2 #v[12, 0] #v[12, 0] = #v[3, 0]
#guard montMul p2 m2 #v[0, 0] #v[12, 0] = #v[0, 0]

/-! ## Two limbs, `p = 2^128 - 159`, so `2p > R` -/

def p3 : Vector UInt64 2 := #v[0xffffffffffffff61, 0xffffffffffffffff]
def m3 : UInt64 := 0xb5efe63d2eb11b5f
def rinv3 : Nat := 0xb11b5efe63d2eb11b5efe63d2eb11af1

#guard (m3.toNat * p3[0].toNat + 1) % 2 ^ 64 = 0
#guard rinv3 * 2 ^ 128 % val p3 = 1

def x3 : Vector UInt64 2 := #v[0xfedcba9876543210, 0x0123456789abcdef]
def y3 : Vector UInt64 2 := #v[0xffffffffffffff60, 0xffffffffffffffff]

#guard val (montMul p3 m3 x3 y3) = val x3 * val y3 * rinv3 % val p3
#guard val (montMul p3 m3 x3 y3) = 0xecac0e0dd6e1f036d7c16debb869bb7d
#guard val (montMul p3 m3 y3 y3) = val y3 * val y3 * rinv3 % val p3
#guard val (montMul p3 m3 y3 y3) = 0xb11b5efe63d2eb11b5efe63d2eb11af1

/-! ## Squaring -/

#guard montSquare p3 m3 x3 = montMul p3 m3 x3 x3
#guard val (montSquare p3 m3 x3) = 0xa7de20a53276faa113d66468a94b723e
#guard montSquare p1 m1 a1 = montMul p1 m1 a1 a1

/-! ## Three limbs with `m' = 1`: `p = 2^192 - 2^64 - 1`

Limb 0 of `p` is `2^64 - 1`, so `m' = 1`, the shape of the P-256, P-384 and
P-521 moduli. -/

def p4 : Vector UInt64 3 := #v[0xffffffffffffffff, 0xfffffffffffffffe, 0xffffffffffffffff]
def rinv4 : Nat := 0xffffffffffffffff0000000000000000

#guard ((1 : UInt64).toNat * p4[0].toNat + 1) % 2 ^ 64 = 0
#guard rinv4 * 2 ^ 192 % val p4 = 1

def x4 : Vector UInt64 3 := #v[0x0f1e2d3c4b5a6978, 0xfedcba9876543210, 0x0123456789abcdef]
def y4 : Vector UInt64 3 := #v[0xfffffffffffffffe, 0xfffffffffffffffe, 0xffffffffffffffff]

#guard val (montMul p4 1 x4 y4) = val x4 * val y4 * rinv4 % val p4
#guard montMul p4 1 x4 y4 = #v[0x02468acf13579bdf, 0x104172a3d5063767, 0xee9b47f4a14dfaa8]
#guard val (montMul p4 1 y4 y4) = val y4 * val y4 * rinv4 % val p4

/-! ## One row directly -/

/-- A nonzero accumulator below `2 p` for the two-limb modulus `p3`. -/
def acc3 : Acc 2 := ⟨#v[0x0123456789abcdef, 0xfedcba9876543210], 1⟩

#guard acc3.val < 2 * val p3
-- The value equation of `montRow_contract`.
#guard (montRow p3 m3 acc3 0xfedcba9876543210 y3).val * 2 ^ 64
  = acc3.val + (0xfedcba9876543210 : UInt64).toNat * val y3
    + (montRowM m3 acc3 0xfedcba9876543210 y3).toNat * val p3
-- The bound.
#guard (montRow p3 m3 acc3 0xfedcba9876543210 y3).val < 2 * val p3
-- `m` from the inputs, as in `montRowM_toNat`.
#guard (montRowM m3 acc3 0xfedcba9876543210 y3).toNat
  = (acc3.lo[0].toNat + (0xfedcba9876543210 : UInt64).toNat * y3[0].toNat) % 2 ^ 64
    * m3.toNat % 2 ^ 64
