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
