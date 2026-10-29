import GoFips140Lean.Go.Prelude

/-! # Prelude: the integer aliases and assumption (A5)

Each `#guard` is a value printed by `tools/goprobe-shift` on go1.24.7
linux/amd64 (see the "Last run" line in that file), not a value read off Lean.
Division and remainder with a nonzero divisor: truncation toward zero, the
remainder taking the dividend's sign, and `MinInt / -1 = MinInt`,
`MinInt % -1 = 0`. A zero divisor panics in Go and is not covered here. -/

-- Go `int` (64 bits, A1).
#guard (-7 : Go.int) / 2 = -3
#guard (-7 : Go.int) % 2 = -1
#guard (7 : Go.int) / -2 = -3
#guard (7 : Go.int) % -2 = 1
#guard (-9223372036854775808 : Go.int) / -1 = -9223372036854775808
#guard (-9223372036854775808 : Go.int) % -1 = 0

-- Go `int32`.
#guard (-7 : Go.int32) / 2 = -3
#guard (-7 : Go.int32) % 2 = -1
#guard (7 : Go.int32) / -2 = -3
#guard (7 : Go.int32) % -2 = 1
#guard (-2147483648 : Go.int32) / -1 = -2147483648
#guard (-2147483648 : Go.int32) % -1 = 0

-- Unsigned types, including the new `uint16` and `uint` aliases.
#guard (7 : Go.uint32) / 2 = 3
#guard (7 : Go.uint16) % 4 = 3
#guard (7 : Go.uint) / 2 = 3

-- uint8 / byte.
#guard (7 : Go.uint8) / 2 = 3
#guard (7 : Go.uint8) % 4 = 3
#guard (255 : Go.byte) / 16 = 15
#guard (255 : Go.byte) % 16 = 15

-- uint64. `Go.int` above is `Int64`, which the probe also ran as `int64`.
#guard (7 : Go.uint64) / 2 = 3
#guard (7 : Go.uint64) % 4 = 3
#guard (18446744073709551615 : Go.uint64) / 10 = 1844674407370955161
#guard (18446744073709551615 : Go.uint64) % 10 = 5

-- Boundaries.
#guard (65535 : Go.uint16) / 10 = 6553
#guard (65535 : Go.uint16) % 10 = 5
#guard (4294967295 : Go.uint32) / 10 = 429496729
#guard (4294967295 : Go.uint32) % 10 = 5
#guard (18446744073709551615 : Go.uint) % 10 = 5

-- A1: `int` and `uint` are 64 bits wide, as `unsafe.Sizeof` printed (8 bytes).
-- Wrapping at the 64-bit boundary shows the width.
#guard (0 : Go.uint) - 1 = 18446744073709551615
#guard (9223372036854775807 : Go.int) + 1 = -9223372036854775808

-- The `bool` alias is Lean's `Bool`.
#guard (true : Go.bool) && !(false : Go.bool)
