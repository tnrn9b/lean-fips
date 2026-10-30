import GoFips140Lean.Arith.Limbs

/-! Known-answer checks for limb vectors and carry chains. -/

open Go.Arith

#guard val (#v[1, 2] : Vector UInt64 2) = 1 + 2 * 2 ^ 64
#guard val (#v[] : Vector UInt64 0) = 0
#guard val (#v[0xffffffffffffffff, 0xffffffffffffffff] : Vector UInt64 2)
  = 2 ^ 128 - 1

-- Carry at the limit: all-ones plus all-ones plus carry 1.
#guard addChain (#v[0xffffffffffffffff, 0xffffffffffffffff] : Vector UInt64 2)
    #v[0xffffffffffffffff, 0xffffffffffffffff] 1
  = (#v[0xffffffffffffffff, 0xffffffffffffffff], 1)
-- The carry ripples across a limb boundary.
#guard addChain (#v[0xffffffffffffffff, 0] : Vector UInt64 2) #v[1, 0] 0
  = (#v[0, 1], 0)
#guard addChain (#v[5] : Vector UInt64 1) #v[7] 0 = (#v[12], 0)
#guard addChain (#v[] : Vector UInt64 0) #v[] 1 = (#v[], 1)

-- Borrow at the limit: 0 - 1 over two limbs.
#guard subChain (#v[0, 0] : Vector UInt64 2) #v[1, 0] 0
  = (#v[0xffffffffffffffff, 0xffffffffffffffff], 1)
#guard subChain (#v[0, 1] : Vector UInt64 2) #v[1, 0] 0
  = (#v[0xffffffffffffffff, 0], 0)
#guard subChain (#v[0, 0] : Vector UInt64 2) #v[0xffffffffffffffff, 0xffffffffffffffff] 1
  = (#v[0, 0], 1)
#guard subChain (#v[9] : Vector UInt64 1) #v[4] 0 = (#v[5], 0)

#guard selectV 0 (#v[1, 2] : Vector UInt64 2) #v[3, 4] = #v[1, 2]
#guard selectV 1 (#v[1, 2] : Vector UInt64 2) #v[3, 4] = #v[3, 4]

#guard maskV 0 (#v[1, 2] : Vector UInt64 2) = #v[0, 0]
#guard maskV 0xffffffffffffffff (#v[1, 2] : Vector UInt64 2) = #v[1, 2]
#guard maskV 0xff (#v[0x1ff, 2] : Vector UInt64 2) = #v[0xff, 2]

-- selectV where only some limbs differ.
#guard selectV 0 (#v[1, 2, 3] : Vector UInt64 3) #v[1, 9, 3] = #v[1, 2, 3]
#guard selectV 1 (#v[1, 2, 3] : Vector UInt64 3) #v[1, 9, 3] = #v[1, 9, 3]
#guard selectV 1 (#v[1, 2, 3] : Vector UInt64 3) #v[7, 2, 3] = #v[7, 2, 3]

-- One limb with a carry or borrow out.
#guard addChain (#v[0xffffffffffffffff] : Vector UInt64 1) #v[1] 0 = (#v[0], 1)
#guard addChain (#v[0xffffffffffffffff] : Vector UInt64 1) #v[0xffffffffffffffff] 1
  = (#v[0xffffffffffffffff], 1)
#guard subChain (#v[0] : Vector UInt64 1) #v[1] 0 = (#v[0xffffffffffffffff], 1)
#guard subChain (#v[0] : Vector UInt64 1) #v[0xffffffffffffffff] 1 = (#v[0], 1)
