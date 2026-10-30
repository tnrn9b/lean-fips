import GoFips140Lean.Arith.ModArith

/-! Known-answer checks for generic modular add, subtract and select. -/

open Go.Arith

/-- A small odd modulus over two limbs. -/
def pSmall : Vector UInt64 2 := #v[13, 0]

-- modAdd, sum above p: 10 + 9 = 19 = 6 (mod 13).
#guard modAdd pSmall #v[10, 0] #v[9, 0] = #v[6, 0]
-- modAdd, sum below p: 3 + 4 = 7.
#guard modAdd pSmall #v[3, 0] #v[4, 0] = #v[7, 0]
-- modAdd, sum exactly p: 6 + 7 = 0.
#guard modAdd pSmall #v[6, 0] #v[7, 0] = #v[0, 0]
-- modAdd, zero operand.
#guard modAdd pSmall #v[0, 0] #v[0, 0] = #v[0, 0]
#guard modAdd pSmall #v[12, 0] #v[0, 0] = #v[12, 0]

/-- A modulus just below `2^128`: `p = 2^128 - 159`. -/
def pBig : Vector UInt64 2 := #v[0xffffffffffffff61, 0xffffffffffffffff]

-- modAdd, sum overflows 2^128 (a carry out of the top limb):
-- (p - 1) + (p - 1) = 2p - 2 = p - 2 (mod p).
#guard modAdd pBig #v[0xffffffffffffff60, 0xffffffffffffffff]
    #v[0xffffffffffffff60, 0xffffffffffffffff]
  = #v[0xffffffffffffff5f, 0xffffffffffffffff]
#guard val (modAdd pBig #v[0xffffffffffffff60, 0xffffffffffffffff]
    #v[0xffffffffffffff60, 0xffffffffffffffff]) = val pBig - 2
-- modAdd near 2^128 but the sum stays below 2^128: 1 + (p - 1) = 0.
#guard modAdd pBig #v[1, 0] #v[0xffffffffffffff60, 0xffffffffffffffff] = #v[0, 0]

-- modSub, a < b: 3 - 10 = -7 = 6 (mod 13).
#guard modSub pSmall #v[3, 0] #v[10, 0] = #v[6, 0]
-- modSub, a >= b: 10 - 3 = 7.
#guard modSub pSmall #v[10, 0] #v[3, 0] = #v[7, 0]
-- modSub, a = b, and a = 0.
#guard modSub pSmall #v[5, 0] #v[5, 0] = #v[0, 0]
#guard modSub pSmall #v[0, 0] #v[0, 0] = #v[0, 0]
#guard modSub pSmall #v[0, 0] #v[12, 0] = #v[1, 0]
-- modSub across a limb boundary, a < b near 2^128: 0 - (p - 1) = 1.
#guard modSub pBig #v[0, 0] #v[0xffffffffffffff60, 0xffffffffffffffff] = #v[1, 0]
#guard modSub pBig #v[0xffffffffffffff60, 0xffffffffffffffff] #v[0, 0]
  = #v[0xffffffffffffff60, 0xffffffffffffffff]

-- One limb.
#guard modAdd (#v[13] : Vector UInt64 1) #v[10] #v[9] = #v[6]
#guard modSub (#v[13] : Vector UInt64 1) #v[3] #v[10] = #v[6]

-- modSelect.
#guard modSelect 0 (#v[1, 2] : Vector UInt64 2) #v[3, 4] = #v[1, 2]
#guard modSelect 1 (#v[1, 2] : Vector UInt64 2) #v[3, 4] = #v[3, 4]
