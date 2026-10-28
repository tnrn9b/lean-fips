/-
  Go/Prelude.lean — the Go fragment this development embeds.

  This file is TRUSTED. It is the whole of the correspondence between Go's
  semantics and Lean's, so everything below is stated as a named rule that can
  be reviewed against the Go spec one line at a time, rather than relying on
  Lean's notation happening to agree with Go's.

  Each rule was checked empirically against go1.24.7/darwin-arm64 and
  linux-amd64 before being written down; see tools/goprobe.

  TRUSTED ASSUMPTIONS
  (A1) Target is a 64-bit platform, so Go `int` and `uint` are 64 bits.
       Verified: unsafe.Sizeof(int(0)) = 8.
  (A2) Go signed integer overflow wraps two's-complement. This is guaranteed
       by the Go spec ("for signed integers, the operations +, -, *, / and <<
       may legally overflow ... the result exists and is deterministic"), and
       matches Lean's Int8/16/32/64.
  (A3) Go `>>` is arithmetic on signed operands and logical on unsigned
       operands; Lean's `>>>` on IntN/UIntN agrees.
  (A4) Conversions between integer types truncate or extend according to the
       SOURCE type's signedness, then reinterpret into the target.

  NOT MODELLED HERE: goroutines, channels, interfaces, defer/panic/recover,
  aliasing, the heap. The fragment is pure, total, first-order functions over
  fixed-width integers and immutable arrays. Functions that fall outside it
  must not be embedded with this prelude.
-/

namespace Go

/-! ## Types -/

/-- Go `uint8` / `byte`. -/
abbrev byte   := UInt8
abbrev uint8  := UInt8
abbrev uint32 := UInt32
abbrev uint64 := UInt64
abbrev int32  := Int32

/-- Go `int` on a 64-bit platform. See (A1). -/
abbrev int    := Int64

/-- Go `[]byte`. The fragment has no aliasing, so an immutable array is a
    faithful model; see the note on `constantTimeCopy`. -/
abbrev slice (α : Type) := Array α

/-! ## Conversions

  Named after the Go conversion they model, so a reviewer can check each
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

end Go
