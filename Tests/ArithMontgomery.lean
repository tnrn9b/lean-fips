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
