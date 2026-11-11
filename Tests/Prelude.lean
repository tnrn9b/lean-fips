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

/-! ## (A4): the three conversions added for the nistec fiat code

Each value is what `tools/goprobe-shift`'s check4 printed on go1.24.7
linux/amd64, and on go1.24.13 darwin/arm64 (see its "Last run" line). -/

-- Go `uint64(x)` for `x : int`: two's-complement reinterpretation.
#guard Go.int_to_u64 (-1) = 18446744073709551615
#guard Go.int_to_u64 0 = 0
#guard Go.int_to_u64 1 = 1
#guard Go.int_to_u64 (-9223372036854775808) = 9223372036854775808
#guard Go.int_to_u64 9223372036854775807 = 9223372036854775807

-- Go `uint8(x)` for `x : uint64`: truncation to the low 8 bits.
#guard Go.u64_to_u8 0x1ff = 0xff
#guard Go.u64_to_u8 0x100 = 0
#guard Go.u64_to_u8 18446744073709551615 = 255
#guard Go.u64_to_u8 0 = 0

-- Go `uint64(x)` for `x : uint8`: zero extension.
#guard Go.u8_to_u64 255 = 255
#guard Go.u8_to_u64 0 = 0
#guard Go.u8_to_u64 128 = 128

-- Go `int(x)` for `x : uint8`: zero extension (tools/goprobe-shift check5).
#guard Go.u8_to_int 0 = 0
#guard Go.u8_to_int 1 = 1
#guard Go.u8_to_int 127 = 127
#guard Go.u8_to_int 128 = 128
#guard Go.u8_to_int 255 = 255

/-! ## (A4): the conversion added for the AES block cipher

Go `uint8(x)` (and `byte(x)`) for `x : uint32`: truncation to the low byte.
Each value is what `tools/goprobe-shift`'s check7 printed on go1.24.7
darwin/arm64 (see its "Last run" line), the shifted forms as the shift of
the word first, then the conversion. -/

#guard Go.u32_to_u8 0 = 0
#guard Go.u32_to_u8 0x100 = 0
#guard Go.u32_to_u8 0x00102030 = 0x30
#guard Go.u32_to_u8 0xa1b2c3d4 = 0xd4
#guard Go.u32_to_u8 0xffffffff = 0xff
-- `uint8(x >> 8)`, `uint8(x >> 16)` and `byte(x >> 24)`.
#guard Go.u32_to_u8 ((0x100 : Go.uint32) >>> 8) = 0x1
#guard Go.u32_to_u8 ((0x00102030 : Go.uint32) >>> 8) = 0x20
#guard Go.u32_to_u8 ((0x00102030 : Go.uint32) >>> 16) = 0x10
#guard Go.u32_to_u8 ((0x00102030 : Go.uint32) >>> 24) = 0
#guard Go.u32_to_u8 ((0xa1b2c3d4 : Go.uint32) >>> 8) = 0xc3
#guard Go.u32_to_u8 ((0xa1b2c3d4 : Go.uint32) >>> 16) = 0xb2
#guard Go.u32_to_u8 ((0xa1b2c3d4 : Go.uint32) >>> 24) = 0xa1
#guard Go.u32_to_u8 ((0xffffffff : Go.uint32) >>> 24) = 0xff

/-! ## (A4): the conversion added for AES-GCM's GHASH

Go `uint64(x)` for `x : uint16`: zero extension. Each value is what
`tools/goprobe-shift`'s check8 printed on go1.24.7 darwin/arm64 (see its
"Last run" line), alone and shifted left by 48 after the conversion, as
`ghashMul` reads its reduction table. -/

#guard Go.u16_to_u64 0 = 0
#guard Go.u16_to_u64 0x1c20 = 0x1c20
#guard Go.u16_to_u64 0xe100 = 0xe100
#guard Go.u16_to_u64 0xffff = 0xffff
-- `uint64(x) << 48`.
#guard Go.u16_to_u64 0 <<< 48 = 0
#guard Go.u16_to_u64 0x1c20 <<< 48 = 0x1c20000000000000
#guard Go.u16_to_u64 0xe100 <<< 48 = 0xe100000000000000
#guard Go.u16_to_u64 0xffff <<< 48 = 0xffff000000000000
