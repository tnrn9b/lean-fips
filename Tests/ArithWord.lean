import GoFips140Lean.Arith.Word

/-! Known-answer checks for the 64-bit word operations. -/

open Go.Arith

#guard mul64 0xffffffffffffffff 0xffffffffffffffff = (0xfffffffffffffffe, 1)
#guard add64 0xffffffffffffffff 0xffffffffffffffff 1 = (0xffffffffffffffff, 1)
#guard add64 0 0 0 = (0, 0)
#guard sub64 0 0xffffffffffffffff 1 = (0, 1)
#guard sub64 5 3 0 = (2, 0)
#guard cmov 0 7 9 = 7
#guard cmov 1 7 9 = 9

-- The operations fiat elides: multiplying by 1 or 0, adding zero.
#guard mul64 0x123456789abcdef0 1 = (0, 0x123456789abcdef0)
#guard mul64 0x123456789abcdef0 0 = (0, 0)
#guard add64 0 0x123456789abcdef0 0 = (0x123456789abcdef0, 0)
#guard add64 0xfffffffffffffffe 0 1 = (0xffffffffffffffff, 0)
#guard add64 5 0 0 = (5, 0)

-- A carry or borrow in of 2 or 3. Go documents these as undefined, but its
-- formulas still give a result, and `add64` and `sub64` are those formulas.
-- These four agree with the earlier definitions too (the carry out
-- `(x + y + carry) / 2^64` and the borrow out `x < y + borrow`), so they pin
-- the values but do not tell the two apart.
#guard add64 0 0 2 = (2, 0)
#guard add64 0xffffffffffffffff 0 2 = (1, 1)
#guard sub64 0 0 2 = (0xfffffffffffffffe, 1)
#guard sub64 5 0 3 = (2, 0)
-- The two guards that do tell them apart. `add64 (2^64-1) (2^64-1) 3`
-- gives a carry out of 1 where `(x + y + carry) / 2^64` is 2: Go's carry
-- out is a single bit. `sub64 2^63 (2^63-1) 3` gives a borrow out of 0
-- where `x < y + borrow` gives 1.
#guard add64 0xffffffffffffffff 0xffffffffffffffff 3 = (1, 1)
#guard sub64 0x8000000000000000 0x7fffffffffffffff 3 = (0xfffffffffffffffe, 0)

example (x : UInt64) : (mul64 x 1).2 = x := by rw [mul64_one]
example (x : UInt64) : (mul64 x 1).1 = 0 := by rw [mul64_one]
example (x : UInt64) : mul64 x 0 = (0, 0) := mul64_zero x
example (x : UInt64) : add64 0 x 0 = (x, 0) := add64_zero_left_noCarry x
example (h c : UInt64) (hlt : h.toNat + c.toNat < 2 ^ 64) :
    add64 h 0 c = (h + c, 0) := add64_zero_right_of_lt hlt
