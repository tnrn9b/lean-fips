/-
  Go/Prelude.lean — the Go fragment this development embeds.

  This file is TRUSTED. It is the whole of the correspondence between Go's
  semantics and Lean's, so everything below is stated as a named rule that can
  be checked against the Go spec one line at a time, rather than relying on
  Lean's notation happening to agree with Go's.

  The rules are checked empirically by tools/goprobe-shift. Platforms
  actually probed, probe by probe: the cases in `main`, check2, check3
  (every case behind (A5)) and check4 (`int_to_u64`, `u64_to_u8`,
  `u8_to_u64`) were run on go1.24.7 linux/amd64; check4 was also run on
  go1.24.13 darwin/arm64, with the same values. check5 (`u8_to_int`) was
  first run on go1.24.13 darwin/arm64, and check6 (`int8`) likewise;
  neither has been run on linux/amd64. On 2026-11-05 the whole program was
  run on go1.24.7 darwin/arm64, for check7 (`u32_to_u8`, added then), which
  has been run on that platform only. On 2026-11-11 it was run again on
  go1.24.7 darwin/arm64, for check8 (`u16_to_u64`, added then), which has
  been run on that platform only. Earlier darwin/arm64 runs were on
  other Go releases (see the probe's "Last run" line). The probe does not
  cover every case of A1-A4; its header says which it does.

  TRUSTED ASSUMPTIONS
  (A1) Target is a 64-bit platform, so Go `int` and `uint` are 64 bits.
       Verified: unsafe.Sizeof(int(0)) = 8 and unsafe.Sizeof(uint(0)) = 8
       (tools/goprobe-shift, go1.24.7 linux/amd64). `Go.int` is `Int64` and
       `Go.uint` is `UInt64` because of this.
  (A2) Go signed integer overflow wraps two's-complement. This is guaranteed
       by the Go spec ("for signed integers, the operations +, -, *, / and <<
       may legally overflow ... the result exists and is deterministic"), and
       matches Lean's Int8/16/32/64.
  (A3) Go `>>` is arithmetic on signed operands and logical on unsigned
       operands; Lean's `>>>` on IntN/UIntN agrees.
  (A4) Conversions between integer types truncate or extend according to the
       SOURCE type's signedness, then reinterpret into the target.
       Twenty-four conversions are named below. Three (`int_to_u64`, `u64_to_u8`,
       `u8_to_u64`) were added on 2026-10-30 for the nistec fiat code
       (`Select`, `ToBytes`, `FromBytes`); tools/goprobe-shift tests each at
       its boundary values, and was run on go1.24.7 linux/amd64 and on
       go1.24.13 darwin/arm64 with the same values. The twelfth,
       `u8_to_int`, was added on 2026-10-31 for the edwards25519 field
       (`IsNegative`'s `int(b)` of a byte); its probe (check5: 0, 1, 127,
       128, 255) was run on go1.24.13 darwin/arm64.
       Ten more were added on 2026-11-01 for the edwards25519 lookup
       tables, which take an `int8`: `int8` to each of `uint8`, `uint32`,
       `uint64`, `int32` and `int` (sign-extend to the target's width,
       then reinterpret), and each of those to `int8` (truncate to
       the low 8 bits, then reinterpret), twenty-two in all. Their probe
       (check6: from `int8` at -128, -1, 0, 1, 127; into `int8` at each
       type's boundary values, `int8(int(200)) = -56` among them) was run
       on go1.24.13 darwin/arm64. check6 also probes `int8` under (A2),
       (A3) and (A5): every operator at each pair of -128, -1, 0, 1, 127,
       `-128 / -1 = -128` and `-128 % -1 = 0` included, and shifts by 0,
       1, 7 and 8.
       The twenty-third, `u32_to_u8` (Go `uint8(x)` and `byte(x)` of a
       `uint32`, the low byte), was added on 2026-11-05 for the AES block
       cipher (`uint8(s0>>24)`, `uint8(s3)` in the rounds, `byte(v >> 24)`
       in byteorder.BEPutUint32). Its probe (check7: 0, 0x100, 0x00102030,
       0xa1b2c3d4 and 0xffffffff, each alone and shifted right by 8, 16
       and 24 first) was run on go1.24.7 darwin/arm64; Tests/Prelude.lean
       and Tests/SemanticsExpr.lean pin its values.
       The twenty-fourth, `u16_to_u64` (Go `uint64(x)` of a `uint16`,
       zero extension), was added on 2026-11-11 for AES-GCM's GHASH
       (`uint64(ghashReductionTable[msw]) << 48`). It is the only
       conversion from `uint16`, and none converts to it. Its probe
       (check8: 0, 0x1c20, 0xe100 and 0xffff, each alone and shifted left
       by 48) was run on go1.24.7 darwin/arm64; Tests/Prelude.lean and
       Tests/SemanticsExpr.lean pin its values.
  (A5) For a nonzero divisor, Go's `/` and `%` on each fragment integer type
       (uint8/byte, uint16, uint32, uint64, uint, int8, int32, and int,
       which is the 64-bit `Int64`) agree with Lean's `/`
       and `%` on the corresponding IntN/UIntN: division truncates toward
       zero, the remainder takes the sign of the dividend, and for the most
       negative value MinInt, `MinInt / -1 = MinInt` and `MinInt % -1 = 0`
       (no panic, per the Go spec). A zero divisor panics in Go; that case is
       not stated here and is the concern of Go/Semantics.lean.
       Probed (go1.24.7 linux/amd64):
         int and int32: all four sign combinations and the MinInt pair;
           int64 separately: the same cases (`Go.int` is `Int64`);
         uint8: 7/2, 7%4, 255/16, 255%16;
         uint16: 7%4, 65535/10, 65535%10;
         uint32: 7/2, max/10, max%10;
         uint64: 7/2, 7%4, max/10, max%10;
         uint: 7/2, max%10.
       Probed (go1.24.13 darwin/arm64, check6):
         int8: every dividend -128, -1, 0, 1, 127 with every nonzero
           divisor among them, the MinInt pair included.
       Cases not in this list were not probed.

  NOT MODELLED HERE: goroutines, channels, interfaces, defer/panic/recover,
  and the heap. Aliasing and the heap are modelled outside this file, by the
  slice store in Go/Value.lean (slice headers over a store), which is where
  aliased slices are given a meaning. The integer rules below remain pure,
  total and first-order, over fixed-width integers. Functions that fall
  outside the fragment must not be embedded with this prelude.
-/

namespace Go

/-! ## Types -/

/-- Go `uint8` / `byte`. -/
abbrev byte   := UInt8
abbrev uint8  := UInt8
abbrev uint16 := UInt16
abbrev uint32 := UInt32
abbrev uint64 := UInt64
abbrev int8   := Int8
abbrev int32  := Int32

/-- Go `bool`. -/
abbrev bool   := Bool

/-- Go `int` on a 64-bit platform. See (A1). -/
abbrev int    := Int64

/-- Go `uint` on a 64-bit platform. See (A1). -/
abbrev uint   := UInt64

/-- Go `[]byte` as an immutable array. This is the model used by the
    hand-written specs, where each slice is a separate value. It says nothing
    about slices that share a backing array: aliased behaviour is modelled by
    the store in Go/Value.lean (slice headers over a store), for example in
    `Derived.copy_alias_self` and `Derived.copy_alias_distinguishable`. -/
abbrev slice (α : Type) := Array α

/-! ## Conversions

  Named after the Go conversion they model, so a reader can check each
  against (A4) in isolation. -/

/-- Go `uint32(x)` for `x : uint8`. Zero-extend. -/
@[inline] def u8_to_u32  (x : uint8)  : uint32 := x.toUInt32
/-- Go `uint32(x)` for `x : int32`. Reinterpret two's-complement, no change of width. -/
@[inline] def i32_to_u32 (x : int32)  : uint32 := x.toUInt32
/-- Go `uint64(x)` for `x : uint32`. Zero-extend. -/
@[inline] def u32_to_u64 (x : uint32) : uint64 := x.toUInt64
/-- Go `int(x)` for `x : uint32`. Zero-extend into 64 bits, then reinterpret. -/
@[inline] def u32_to_int (x : uint32) : int    := x.toUInt64.toInt64
/-- Go `int(x)` for `x : uint64`. Reinterpret, same width. -/
@[inline] def u64_to_int (x : uint64) : int    := x.toInt64
/-- Go `int32(x)` for `x : int`. Truncate to the low 32 bits. -/
@[inline] def int_to_i32 (x : int)    : int32  := x.toInt32
/-- Go `int(x)` for `x : int32`. Sign-extend. -/
@[inline] def i32_to_int (x : int32)  : int    := x.toInt64
/-- Go `byte(x)` for `x : int`. Truncate to the low 8 bits.
    Lean core has no `Int64.toUInt8`, so this goes via the same-width
    reinterpretation, which is what Go's truncation means. -/
@[inline] def int_to_byte (x : int)   : byte   := x.toUInt64.toUInt8
/-- Go `uint64(x)` for `x : int`. Reinterpret two's-complement, same width. -/
@[inline] def int_to_u64 (x : int)    : uint64 := x.toUInt64
/-- Go `uint8(x)` for `x : uint64`. Truncate to the low 8 bits. -/
@[inline] def u64_to_u8  (x : uint64) : uint8  := x.toUInt8
/-- Go `uint64(x)` for `x : uint8`. Zero-extend. -/
@[inline] def u8_to_u64  (x : uint8)  : uint64 := x.toUInt64
/-- Go `int(x)` for `x : uint8`. Zero-extend into 64 bits, then reinterpret. -/
@[inline] def u8_to_int  (x : uint8)  : int    := x.toUInt64.toInt64
/-- Go `uint8(x)` (and `byte(x)`) for `x : uint32`. Truncate to the low 8
    bits. -/
@[inline] def u32_to_u8  (x : uint32) : uint8  := x.toUInt8
/-- Go `uint64(x)` for `x : uint16`. Zero-extend. -/
@[inline] def u16_to_u64 (x : uint16) : uint64 := x.toUInt64

/-! ### `int8`

  Ten conversions, added for the edwards25519 lookup tables. Out of `int8`,
  Go sign-extends (the source is signed) to the target's width and then
  reinterprets; into `int8`, it keeps the low 8 bits and reinterprets them
  as signed. -/

/-- Go `uint8(x)` for `x : int8`. Reinterpret, same width. -/
@[inline] def i8_to_u8   (x : int8)   : uint8  := x.toUInt8
/-- Go `uint32(x)` for `x : int8`. Sign-extend to 32 bits, then reinterpret. -/
@[inline] def i8_to_u32  (x : int8)   : uint32 := x.toInt32.toUInt32
/-- Go `uint64(x)` for `x : int8`. Sign-extend to 64 bits, then reinterpret. -/
@[inline] def i8_to_u64  (x : int8)   : uint64 := x.toInt64.toUInt64
/-- Go `int32(x)` for `x : int8`. Sign-extend. -/
@[inline] def i8_to_i32  (x : int8)   : int32  := x.toInt32
/-- Go `int(x)` for `x : int8`. Sign-extend. -/
@[inline] def i8_to_int  (x : int8)   : int    := x.toInt64
/-- Go `int8(x)` for `x : uint8`. Reinterpret, same width. -/
@[inline] def u8_to_i8   (x : uint8)  : int8   := x.toInt8
/-- Go `int8(x)` for `x : uint32`. Truncate to the low 8 bits, then
    reinterpret. Lean core has no `UInt32.toInt8`, so this goes through
    `uint8`. -/
@[inline] def u32_to_i8  (x : uint32) : int8   := x.toUInt8.toInt8
/-- Go `int8(x)` for `x : uint64`. Truncate to the low 8 bits, then
    reinterpret, through `uint8` as for `u32_to_i8`. -/
@[inline] def u64_to_i8  (x : uint64) : int8   := x.toUInt8.toInt8
/-- Go `int8(x)` for `x : int32`. Truncate to the low 8 bits. -/
@[inline] def i32_to_i8  (x : int32)  : int8   := x.toInt8
/-- Go `int8(x)` for `x : int`. Truncate to the low 8 bits. -/
@[inline] def int_to_i8  (x : int)    : int8   := x.toInt8

end Go
