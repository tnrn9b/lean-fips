import GoFips140Lean.Go.Semantics

/-! # Expression semantics

`evalExpr` is partial by design: `none` means "outside the fragment or
ill-typed". The checks below pin the three semantic decisions that carry the
evaluator — untyped-constant typing, shift behaviour at and beyond the operand
width, and binary operand typing — as well as the happy path. -/

open Go

/-! ## States used by the checks -/

/-- Backing array 0 holds `#[10, 20, 30, 40]`; every other array is empty. -/
def tStore : Store := { arrays := fun i => if i = 0 then #[10, 20, 30, 40] else #[] }

/-- No variables bound. -/
def st0 : State := { env := [], store := tStore }

/-- `x = y = 7 : uint8`, the state the `ConstantTimeByteEq` body is read in. -/
def stEq : State := { env := [("x", .u8 7), ("y", .u8 7)], store := tStore }

/-- Typed numerics of several widths, plus a bool and a slice. -/
def stV : State :=
  { env :=
      [ ("a", .u32 5), ("b", .u8 1), ("c", .u64 5)
      , ("px", .i32 5), ("nx", .i32 (-1)), ("ni", .i64 (-8))
      , ("s", .sl ⟨0, 1, 2⟩), ("t", .sl ⟨0, 1, 2⟩)
      , ("flag", .bool true), ("i1", .i64 1), ("im", .i64 (-1)) ]
  , store := tStore }

/-! ## The three basic checks -/

/-- `int((uint32(x^y) - 1) >> 31)`, the body of `ConstantTimeByteEq`. -/
def byteEqBody : GoExpr :=
  .conv .int
    (.bin .shr
      (.bin .sub (.conv .uint32 (.bin .xor (.var "x") (.var "y"))) (.lit 1))
      (.lit 31))

-- the ConstantTimeByteEq body with x = y = 7 evaluates to 1
#guard evalExpr stEq byteEqBody = some (GoValue.i64 1)

-- a shift at or beyond the operand width is not silently wrong
#guard evalExpr st0 (.bin .shr (.conv .uint64 (.lit 1)) (.lit 64)) = some (GoValue.u64 0)

-- an untyped constant with no determining context fails
#guard evalExpr st0 (.bin .add (.lit 1) (.lit 1)) = none

/-! ## The literal-coercion rule

  The rule: a `.lit` acquires a type from a conversion target, or from its
  sibling operand in a `bin`/`min2` node, or is used as a bare `Nat` in a
  shift count or index. Nowhere else. The checks below pin each clause, and
  pin the cases the rule deliberately refuses. -/

-- A bare literal has no type, so no value. No defaulting to `int`.
#guard evalExpr st0 (.lit 1) = none
#guard evalExpr st0 (.lit 0) = none

-- Clause 1: a conversion target types the literal.
#guard evalExpr st0 (.conv .uint8 (.lit 7)) = some (GoValue.u8 7)
#guard evalExpr st0 (.conv .byte (.lit 7)) = some (GoValue.u8 7)
#guard evalExpr st0 (.conv .uint32 (.lit 7)) = some (GoValue.u32 7)
#guard evalExpr st0 (.conv .uint64 (.lit 7)) = some (GoValue.u64 7)
#guard evalExpr st0 (.conv .int32 (.lit 7)) = some (GoValue.i32 7)
#guard evalExpr st0 (.conv .int64 (.lit 7)) = some (GoValue.i64 7)
-- `int` is `int64` on a 64-bit target (Prelude A1).
#guard evalExpr st0 (.conv .int (.lit 7)) = some (GoValue.i64 7)
-- There is no conversion from an integer constant to a slice.
#guard evalExpr st0 (.conv (.slice .byte) (.lit 7)) = none

-- A literal not representable in the type it is given is refused, as
-- `var x uint8 = 300` is refused by the Go compiler.
#guard evalExpr st0 (.conv .uint8 (.lit 255)) = some (GoValue.u8 255)
#guard evalExpr st0 (.conv .uint8 (.lit 256)) = none
#guard evalExpr st0 (.conv .uint8 (.lit 300)) = none
#guard evalExpr st0 (.conv .int32 (.lit 2147483647)) = some (GoValue.i32 2147483647)
#guard evalExpr st0 (.conv .int32 (.lit 2147483648)) = none
#guard evalExpr st0 (.conv .uint32 (.lit 4294967295)) = some (GoValue.u32 4294967295)
#guard evalExpr st0 (.conv .uint32 (.lit 4294967296)) = none
#guard evalExpr st0 (.conv .int64 (.lit 9223372036854775807))
  = some (GoValue.i64 9223372036854775807)
#guard evalExpr st0 (.conv .int64 (.lit 9223372036854775808)) = none
#guard evalExpr st0 (.conv .uint64 (.lit 18446744073709551615))
  = some (GoValue.u64 18446744073709551615)
#guard evalExpr st0 (.conv .uint64 (.lit 18446744073709551616)) = none

-- The three conversions Prelude added for the nistec fiat code, through
-- `convVal`, at the boundary values tools/goprobe-shift's check4 printed
-- (go1.24.7 linux/amd64 and go1.24.13 darwin/arm64): `uint64(int)`, `uint8(uint64)` and
-- `byte(uint64)`, and `uint64(uint8)`.
#guard evalExpr { st0 with env := [("v", .i64 (-1))] } (.conv .uint64 (.var "v"))
  = some (GoValue.u64 18446744073709551615)
#guard evalExpr { st0 with env := [("v", .u64 0x1ff)] } (.conv .uint8 (.var "v"))
  = some (GoValue.u8 0xff)
#guard evalExpr { st0 with env := [("v", .u64 0x1ff)] } (.conv .byte (.var "v"))
  = some (GoValue.u8 0xff)
#guard evalExpr { st0 with env := [("v", .u8 255)] } (.conv .uint64 (.var "v"))
  = some (GoValue.u64 255)
-- Their neighbours stay outside the fragment: `uint32(int)` and `uint8(int32)`.
#guard evalExpr { st0 with env := [("v", .i64 (-1))] } (.conv .uint32 (.var "v")) = none
#guard evalExpr { st0 with env := [("v", .i32 5)] } (.conv .uint8 (.var "v")) = none
-- RE-PINNED on 2026-11-05, when Prelude gained `u32_to_u8` (for the AES
-- block cipher): `uint8(uint32)` was the second neighbour above, `none`,
-- until then; `uint8(int32)` took its place there.
--
-- Go `uint8(x)` and `byte(x)` for `x : uint32`, the low byte, alone and
-- after a right shift, at the values tools/goprobe-shift's check7 printed
-- on go1.24.7 darwin/arm64: `uint8(s3)` and `uint8(s0>>24)` in the rounds,
-- `byte(v >> 24)` in byteorder.BEPutUint32.
#guard evalExpr { st0 with env := [("v", .u32 0x00102030)] } (.conv .uint8 (.var "v"))
  = some (GoValue.u8 0x30)
#guard evalExpr { st0 with env := [("v", .u32 0xffffffff)] } (.conv .byte (.var "v"))
  = some (GoValue.u8 0xff)
#guard evalExpr { st0 with env := [("v", .u32 0x100)] } (.conv .uint8 (.var "v"))
  = some (GoValue.u8 0)
#guard evalExpr st0 (.conv .uint8 (.bin .shr (.conv .uint32 (.lit 0xa1b2c3d4)) (.lit 24)))
  = some (GoValue.u8 0xa1)
#guard evalExpr st0 (.conv .byte (.bin .shr (.conv .uint32 (.lit 0xa1b2c3d4)) (.lit 24)))
  = some (GoValue.u8 0xa1)
#guard evalExpr st0 (.conv .uint8 (.bin .shr (.conv .uint32 (.lit 0xa1b2c3d4)) (.lit 16)))
  = some (GoValue.u8 0xb2)
#guard evalExpr st0 (.conv .uint8 (.bin .shr (.conv .uint32 (.lit 0xa1b2c3d4)) (.lit 8)))
  = some (GoValue.u8 0xc3)
#guard evalExpr st0 (.conv .uint8 (.conv .uint32 (.lit 0xa1b2c3d4)))
  = some (GoValue.u8 0xd4)
#guard evalExpr { st0 with env := [("v", .u32 0x00102030)] }
    (.conv .byte (.bin .shr (.var "v") (.lit 24))) = some (GoValue.u8 0)
#guard Go.convVal .uint8 (.u32 0xffffffff) = some (.u8 0xff)
#guard Go.convVal .byte (.u32 0x00102030) = some (.u8 0x30)

-- Clause 2: the sibling operand types the literal, on either side, at each
-- width. `a : uint32 = 5`, `b : uint8 = 1`, `px : int32 = 5`, `i1 : int64 = 1`.
#guard evalExpr stV (.bin .add (.var "a") (.lit 1)) = some (GoValue.u32 6)
#guard evalExpr stV (.bin .add (.lit 1) (.var "a")) = some (GoValue.u32 6)
#guard evalExpr stV (.bin .add (.var "b") (.lit 1)) = some (GoValue.u8 2)
#guard evalExpr stV (.bin .sub (.var "px") (.lit 1)) = some (GoValue.i32 4)
#guard evalExpr stV (.bin .add (.var "i1") (.lit 41)) = some (GoValue.i64 42)
#guard evalExpr stV (.bin .mul (.var "c") (.lit 3)) = some (GoValue.u64 15)
-- min2 takes its type from the sibling the same way.
#guard evalExpr stV (.min2 (.var "a") (.lit 3)) = some (GoValue.u32 3)
#guard evalExpr stV (.min2 (.lit 9) (.var "a")) = some (GoValue.u32 5)

-- A literal out of range for the type its sibling supplies is refused.
#guard evalExpr stV (.bin .add (.var "b") (.lit 300)) = none
#guard evalExpr stV (.bin .add (.var "px") (.lit 2147483648)) = none

-- leaf-determined typing, the full shape: neither operand can type the other.
#guard evalExpr st0 (.bin .add (.lit 1) (.lit 1)) = none
#guard evalExpr st0 (.bin .mul (.lit 2) (.lit 3)) = none
#guard evalExpr st0 (.bin .eq (.lit 1) (.lit 1)) = none
#guard evalExpr st0 (.min2 (.lit 1) (.lit 2)) = none

-- A unary operator has no sibling, so an untyped constant stays untyped.
#guard evalExpr st0 (.bnot (.lit 1)) = none
#guard evalExpr st0 (.neg (.lit 1)) = none

-- The rule is syntactic and does not nest: a type does not flow into a
-- compound subexpression built only of literals.
#guard evalExpr stV (.bin .add (.var "a") (.bin .mul (.lit 2) (.lit 3))) = none
-- Written with the conversion the fragment requires, it evaluates.
#guard evalExpr stV (.bin .add (.var "a") (.conv .uint32 (.lit 6)))
  = some (GoValue.u32 11)

/-! ## Shifts

  Every expected value below was read off go1.27.3/darwin-arm64 via
  `tools/goprobe-shift`, not from Lean and not from memory. The cases at and
  beyond the operand width are exactly where Lean's `>>>` disagrees with Go,
  so they are the ones worth pinning. -/

-- In range: Lean's operators agree with Go (Prelude A3).
#guard evalExpr st0 (.bin .shr (.conv .int64 (.neg (.conv .int64 (.lit 8)))) (.lit 2))
  = some (GoValue.i64 (-2))                    -- Go: int64(-8) >> 2 = -2
#guard evalExpr st0 (.bin .shl (.conv .int32 (.lit 5)) (.lit 31))
  = some (GoValue.i32 (-2147483648))           -- Go: int32(5) << 31 = -2147483648
#guard evalExpr st0 (.bin .shr (.conv .uint64 (.lit 1)) (.lit 0))
  = some (GoValue.u64 1)

-- shift width, unsigned, at and beyond the width. Lean's `>>>` gives 1
-- for the first of these; Go gives 0.
#guard evalExpr st0 (.bin .shr (.conv .uint64 (.lit 1)) (.lit 64)) = some (GoValue.u64 0)
#guard evalExpr st0 (.bin .shr (.conv .uint64 (.lit 18446744073709551615)) (.lit 64))
  = some (GoValue.u64 0)                       -- Go: uint64(max) >> 64 = 0
#guard evalExpr st0 (.bin .shr (.conv .uint64 (.lit 18446744073709551615)) (.lit 100))
  = some (GoValue.u64 0)                       -- Go: uint64(max) >> 100 = 0
#guard evalExpr st0 (.bin .shr (.conv .uint8 (.lit 255)) (.lit 8)) = some (GoValue.u8 0)
#guard evalExpr st0 (.bin .shr (.conv .uint32 (.lit 4294967295)) (.lit 32))
  = some (GoValue.u32 0)

-- Unsigned left shift at and beyond the width: zero.
#guard evalExpr st0 (.bin .shl (.conv .uint64 (.lit 1)) (.lit 64)) = some (GoValue.u64 0)
#guard evalExpr st0 (.bin .shl (.conv .uint8 (.lit 255)) (.lit 8)) = some (GoValue.u8 0)

/-! ### The signed case, which the basic test does not reach

  Go's `>>` on a signed operand is an arithmetic shift, so a count at or
  beyond the width saturates to the sign bit: `0` for a non-negative value,
  `-1` for a negative one. Lean's `>>>` reduces the count modulo the width
  instead, which happens to give `-1` for `int64(-1)` and gives the WRONG
  answer `1` for `int64(1) >> 64`, where Go gives `0`. -/

-- `im : int64 = -1`, `i1 : int64 = 1`, `ni : int64 = -8`.
#guard evalExpr stV (.bin .shr (.var "im") (.lit 64)) = some (GoValue.i64 (-1))
#guard evalExpr stV (.bin .shr (.var "i1") (.lit 64)) = some (GoValue.i64 0)
#guard evalExpr stV (.bin .shr (.var "ni") (.lit 64)) = some (GoValue.i64 (-1))
#guard evalExpr stV (.bin .shr (.var "im") (.lit 100)) = some (GoValue.i64 (-1))
-- `nx : int32 = -1`, `px : int32 = 5`.
#guard evalExpr stV (.bin .shr (.var "nx") (.lit 32)) = some (GoValue.i32 (-1))
#guard evalExpr stV (.bin .shr (.var "px") (.lit 32)) = some (GoValue.i32 0)
#guard evalExpr stV (.bin .shr (.var "nx") (.lit 31)) = some (GoValue.i32 (-1))
-- int32 minimum: sign bit set, so saturates to -1. Go: int32(min) >> 32 = -1.
#guard evalExpr { env := [("m", .i32 (-2147483648))], store := tStore }
    (.bin .shr (.var "m") (.lit 32)) = some (GoValue.i32 (-1))
-- A signed left shift at the width is zero whatever the sign.
#guard evalExpr stV (.bin .shl (.var "im") (.lit 64)) = some (GoValue.i64 0)
#guard evalExpr stV (.bin .shl (.var "nx") (.lit 32)) = some (GoValue.i32 0)

-- `2147483648` is not representable as `int32`, so the literal is refused
-- before any shift happens — the coercion guard, not the shift rule.
#guard evalExpr st0 (.bin .shr (.conv .int32 (.lit 2147483648)) (.lit 32)) = none

/-! ### Shift typing and counts

  The count carries no Go type of its own: `x << n` does not require `n` to
  have `x`'s type. A negative count is `none` — Go panics at run time, and
  `evalExpr` has no panic channel, so refusing the expression keeps any
  theorem over it silent rather than wrong. -/

-- The count may be a differently-typed value; Go requires only that it be
-- unsigned (or a representable untyped constant).
#guard evalExpr stV (.bin .shl (.var "c") (.var "b")) = some (GoValue.u64 10)
#guard evalExpr stV (.bin .shr (.var "a") (.var "b")) = some (GoValue.u32 2)
-- A non-negative signed count is accepted.
#guard evalExpr stV (.bin .shr (.var "a") (.var "px")) = some (GoValue.u32 0)
#guard evalExpr stV (.bin .shr (.var "c") (.var "i1")) = some (GoValue.u64 2)
-- A negative count is refused, not fabricated.
#guard evalExpr stV (.bin .shr (.var "a") (.var "nx")) = none
#guard evalExpr stV (.bin .shr (.var "c") (.var "ni")) = none
#guard evalExpr stV (.bin .shl (.var "a") (.var "im")) = none
#guard evalExpr stV (.bin .shr (.var "a") (.neg (.conv .int32 (.lit 1)))) = none
-- A bool or slice count is refused.
#guard evalExpr stV (.bin .shr (.var "a") (.var "flag")) = none
#guard evalExpr stV (.bin .shr (.var "a") (.var "s")) = none
-- The LEFT operand of a shift is still typed by its own leaves: a bare
-- literal there is untyped, so `none`.
#guard evalExpr st0 (.bin .shr (.lit 1) (.lit 64)) = none
#guard evalExpr st0 (.bin .shl (.lit 1) (.lit 2)) = none
-- Shifting a bool or a slice is not a Go operation.
#guard evalExpr stV (.bin .shl (.var "flag") (.lit 1)) = none
#guard evalExpr stV (.bin .shl (.var "s") (.lit 1)) = none

/-! ## Binary operand typing

  Both operands must carry the same `GoValue` constructor after literal
  coercion. Go has no implicit widening, so a width mismatch is a type error
  and not a promotion. -/

#guard evalExpr stV (.bin .add (.var "a") (.var "c")) = none   -- uint32 + uint64
#guard evalExpr stV (.bin .add (.var "a") (.var "b")) = none   -- uint32 + uint8
#guard evalExpr stV (.bin .add (.var "a") (.var "px")) = none  -- uint32 + int32
#guard evalExpr stV (.bin .add (.var "px") (.var "i1")) = none -- int32 + int64
#guard evalExpr stV (.bin .add (.var "a") (.var "flag")) = none
#guard evalExpr stV (.bin .add (.var "a") (.var "s")) = none
#guard evalExpr stV (.bin .add (.var "flag") (.var "flag")) = none
-- Same type: the operators go through.
#guard evalExpr stV (.bin .add (.var "a") (.var "a")) = some (GoValue.u32 10)
#guard evalExpr stV (.bin .xor (.var "a") (.var "a")) = some (GoValue.u32 0)
#guard evalExpr stV (.bin .or (.var "a") (.var "a")) = some (GoValue.u32 5)
#guard evalExpr stV (.bin .and (.var "a") (.var "a")) = some (GoValue.u32 5)
#guard evalExpr stV (.bin .sub (.var "a") (.var "a")) = some (GoValue.u32 0)
#guard evalExpr stV (.bin .mul (.var "a") (.var "a")) = some (GoValue.u32 25)
-- Go's `&^`: 12 &^ 10 = 4. Confirmed against the toolchain.
#guard evalExpr st0 (.bin .andNot (.conv .int64 (.lit 12)) (.conv .int64 (.lit 10)))
  = some (GoValue.i64 4)

-- An unbound variable is `none`: nothing in the environment fixes its type.
#guard evalExpr st0 (.var "nope") = none
#guard evalExpr stV (.bin .add (.var "a") (.var "nope")) = none

/-! ## Comparisons produce `GoValue.bool`, not a numeric

  Go's comparisons yield a boolean. Returning a numeric would let `(x < y) + 1`
  evaluate, which Go rejects. -/

#guard evalExpr stV (.bin .eq (.var "a") (.var "a")) = some (GoValue.bool true)
#guard evalExpr stV (.bin .ne (.var "a") (.var "a")) = some (GoValue.bool false)
#guard evalExpr stV (.bin .lt (.var "a") (.lit 6)) = some (GoValue.bool true)
#guard evalExpr stV (.bin .lt (.var "a") (.lit 5)) = some (GoValue.bool false)
#guard evalExpr stV (.bin .le (.var "a") (.lit 5)) = some (GoValue.bool true)
#guard evalExpr stV (.bin .gt (.var "a") (.lit 4)) = some (GoValue.bool true)
#guard evalExpr stV (.bin .ge (.var "a") (.lit 5)) = some (GoValue.bool true)
#guard evalExpr stV (.bin .ge (.var "a") (.lit 6)) = some (GoValue.bool false)
-- A comparison result is not a numeric, so it cannot feed an arithmetic op.
#guard evalExpr stV (.bin .add (.bin .lt (.var "a") (.lit 6)) (.lit 1)) = none

-- Signed order is signed, unsigned order is unsigned: `nx : int32 = -1` is
-- less than zero, while `uint32(0xFFFFFFFF)` is not.
#guard evalExpr stV (.bin .lt (.var "nx") (.conv .int32 (.lit 0)))
  = some (GoValue.bool true)
#guard evalExpr st0 (.bin .lt (.conv .uint32 (.lit 4294967295)) (.conv .uint32 (.lit 0)))
  = some (GoValue.bool false)
#guard evalExpr stV (.bin .lt (.var "ni") (.conv .int64 (.lit 0)))
  = some (GoValue.bool true)

-- Equality is defined on bools and on slice headers; ordering is not, as in Go.
#guard evalExpr stV (.bin .eq (.var "flag") (.var "flag")) = some (GoValue.bool true)
#guard evalExpr stV (.bin .ne (.var "flag") (.var "flag")) = some (GoValue.bool false)
#guard evalExpr stV (.bin .lt (.var "flag") (.var "flag")) = none
#guard evalExpr stV (.bin .eq (.var "s") (.var "t")) = some (GoValue.bool true)
#guard evalExpr stV (.bin .lt (.var "s") (.var "t")) = none

/-! ## Unary operators -/

-- `^x` is Go's unary bitwise NOT, not xor.
#guard evalExpr stV (.bnot (.var "a")) = some (GoValue.u32 4294967290)
#guard evalExpr st0 (.bnot (.conv .uint8 (.lit 0))) = some (GoValue.u8 255)
#guard evalExpr st0 (.bnot (.conv .int64 (.lit 0))) = some (GoValue.i64 (-1))
-- `-x` is `0 - x`, wrapping two's-complement (Prelude A2).
-- Go: -uint8(5) = 251.
#guard evalExpr stV (.neg (.var "b")) = some (GoValue.u8 255)
#guard evalExpr st0 (.neg (.conv .uint8 (.lit 5))) = some (GoValue.u8 251)
#guard evalExpr stV (.neg (.var "px")) = some (GoValue.i32 (-5))
#guard evalExpr stV (.neg (.var "nx")) = some (GoValue.i32 1)
-- Go: -int32(-2147483648) = -2147483648 (negation wraps at the minimum).
#guard evalExpr { env := [("m", .i32 (-2147483648))], store := tStore }
    (.neg (.var "m")) = some (GoValue.i32 (-2147483648))
#guard evalExpr st0 (.neg (.neg (.conv .int32 (.lit 2147483647))))
  = some (GoValue.i32 2147483647)
-- Neither unary operator applies to a bool or a slice.
#guard evalExpr stV (.bnot (.var "flag")) = none
#guard evalExpr stV (.neg (.var "flag")) = none
#guard evalExpr stV (.bnot (.var "s")) = none
#guard evalExpr stV (.neg (.var "s")) = none

/-! ## `index` and `len` over the store

  Array 0 holds `#[10, 20, 30, 40]`. `s = t = ⟨base 0, off 1, len 2⟩`, so the
  slice is the window `[20, 30]` and `s[0]` is the array's element 1. -/

#guard evalExpr stV (.len (.var "s")) = some (GoValue.i64 2)
#guard evalExpr stV (.index (.var "s") (.lit 0)) = some (GoValue.u8 20)
#guard evalExpr stV (.index (.var "s") (.lit 1)) = some (GoValue.u8 30)
-- Past the slice's own length, even though the backing array has the element:
-- a Go run-time panic, so `none`.
#guard evalExpr stV (.index (.var "s") (.lit 2)) = none
#guard evalExpr stV (.index (.var "s") (.lit 99)) = none

-- `off` is respected: a slice over the whole array sees element 0.
#guard evalExpr { env := [("w", .sl ⟨0, 0, 4⟩)], store := tStore }
    (.index (.var "w") (.lit 0)) = some (GoValue.u8 10)
#guard evalExpr { env := [("w", .sl ⟨0, 0, 4⟩)], store := tStore }
    (.index (.var "w") (.lit 3)) = some (GoValue.u8 40)
#guard evalExpr { env := [("w", .sl ⟨0, 0, 4⟩)], store := tStore }
    (.len (.var "w")) = some (GoValue.i64 4)

-- An empty slice: `len` is 0 and every index is out of bounds. (The loop
-- semantics own the empty-slice case, but the expression layer must support it.)
#guard evalExpr { env := [("e", .sl ⟨0, 0, 0⟩)], store := tStore }
    (.len (.var "e")) = some (GoValue.i64 0)
#guard evalExpr { env := [("e", .sl ⟨0, 0, 0⟩)], store := tStore }
    (.index (.var "e") (.lit 0)) = none

-- A slice header whose `len` overruns its backing array: the element lookup
-- itself fails, so the result is `none` rather than a fabricated byte.
#guard evalExpr { env := [("bad", .sl ⟨0, 0, 99⟩)], store := tStore }
    (.index (.var "bad") (.lit 50)) = none
-- A slice over an array that does not exist is empty, so `index` is `none`.
#guard evalExpr { env := [("g", .sl ⟨7, 0, 3⟩)], store := tStore }
    (.index (.var "g") (.lit 0)) = none
#guard evalExpr { env := [("g", .sl ⟨7, 0, 3⟩)], store := tStore }
    (.len (.var "g")) = some (GoValue.i64 3)

-- A computed index: the count/index position reads a value as a Nat, so a
-- differently-typed index is fine, and a negative one is refused.
#guard evalExpr stV (.index (.var "s") (.var "b")) = some (GoValue.u8 30)
#guard evalExpr stV (.index (.var "s") (.var "nx")) = none
#guard evalExpr stV (.index (.var "s") (.var "flag")) = none

-- `index` and `len` apply only to slices.
#guard evalExpr stV (.index (.var "a") (.lit 0)) = none
#guard evalExpr stV (.len (.var "a")) = none
#guard evalExpr stV (.len (.var "flag")) = none
#guard evalExpr st0 (.len (.lit 3)) = none

-- `len` is `int`, i.e. `int64`, so it combines with `int64` and not `int32`.
#guard evalExpr stV (.bin .lt (.var "i1") (.len (.var "s"))) = some (GoValue.bool true)
#guard evalExpr stV (.bin .add (.var "px") (.len (.var "s"))) = none

/-! ## `min2`

  Go 1.21's `min`, two arguments. Same-type, and ordered by the operand type's
  own order: signed for `intN`, unsigned for `uintN`. -/

-- Go: min(int32(-1), int32(5)) = -1.
#guard evalExpr stV (.min2 (.var "nx") (.var "px")) = some (GoValue.i32 (-1))
-- Go: min(uint8(250), uint8(10)) = 10.
#guard evalExpr st0 (.min2 (.conv .uint8 (.lit 250)) (.conv .uint8 (.lit 10)))
  = some (GoValue.u8 10)
#guard evalExpr stV (.min2 (.var "a") (.var "a")) = some (GoValue.u32 5)
#guard evalExpr stV (.min2 (.var "ni") (.var "i1")) = some (GoValue.i64 (-8))
-- Mismatched types and unordered types are refused.
#guard evalExpr stV (.min2 (.var "a") (.var "c")) = none
#guard evalExpr stV (.min2 (.var "flag") (.var "flag")) = none
#guard evalExpr stV (.min2 (.var "s") (.var "t")) = none

/-! ## Conversions

  Only the pairs `Go.Prelude` defines, plus the identities. Expected values
  confirmed against the toolchain. -/

-- Go: uint32(int32(-1)) = 4294967295.
#guard evalExpr stV (.conv .uint32 (.var "nx")) = some (GoValue.u32 4294967295)
-- Go: int(uint32(0xFFFFFFFF)) = 4294967295 (zero-extend, not sign-extend).
#guard evalExpr st0 (.conv .int (.conv .uint32 (.lit 4294967295)))
  = some (GoValue.i64 4294967295)
-- Go: byte(int64(-5)) = 251; int32(int64(-5)) = -5.
#guard evalExpr stV (.conv .byte (.var "ni")) = some (GoValue.u8 248)
#guard evalExpr st0 (.conv .byte (.neg (.conv .int64 (.lit 5)))) = some (GoValue.u8 251)
#guard evalExpr st0 (.conv .int32 (.neg (.conv .int64 (.lit 5)))) = some (GoValue.i32 (-5))
-- Widening through Prelude's named rules.
#guard evalExpr stV (.conv .uint32 (.var "b")) = some (GoValue.u32 1)
#guard evalExpr stV (.conv .uint64 (.var "a")) = some (GoValue.u64 5)
#guard evalExpr stV (.conv .int (.var "nx")) = some (GoValue.i64 (-1))
#guard evalExpr stV (.conv .int32 (.var "ni")) = some (GoValue.i32 (-8))
-- Identities, including byte/uint8 and int/int64 being one type each.
#guard evalExpr stV (.conv .uint8 (.var "b")) = some (GoValue.u8 1)
#guard evalExpr stV (.conv .byte (.var "b")) = some (GoValue.u8 1)
#guard evalExpr stV (.conv .int64 (.var "i1")) = some (GoValue.i64 1)
#guard evalExpr stV (.conv .int (.var "i1")) = some (GoValue.i64 1)

-- Pairs Prelude does NOT define are `none`, so the trusted surface cannot be
-- extended by accident here.
#guard evalExpr stV (.conv .uint32 (.var "c")) = none   -- uint32(uint64)
#guard evalExpr stV (.conv .int32 (.var "a")) = none    -- int32(uint32)
-- RE-PINNED on 2026-10-30, when Prelude gained `u64_to_u8`, `int_to_u64` and
-- `u8_to_u64` (for the nistec fiat code): these three pairs were `none`
-- here until then, and are now Prelude's rules.
#guard evalExpr stV (.conv .uint8 (.var "c")) = some (GoValue.u8 5)     -- uint8(uint64)
#guard evalExpr stV (.conv .uint64 (.var "ni"))                          -- uint64(int64)
  = some (GoValue.u64 18446744073709551608)
#guard evalExpr stV (.conv .uint64 (.var "b")) = some (GoValue.u64 1)   -- uint64(uint8)
-- RE-PINNED on 2026-11-05, when Prelude gained `u32_to_u8` (for the AES
-- block cipher): `uint8(uint32)` was `none` here until then.
#guard evalExpr stV (.conv .uint8 (.var "a")) = some (GoValue.u8 5)     -- uint8(uint32)
#guard evalExpr stV (.conv .int (.var "flag")) = none
#guard evalExpr stV (.conv .int (.var "s")) = none
#guard evalExpr stV (.conv (.slice .byte) (.var "a")) = none

/-! ## The happy path again, from the other embedded bodies

  `int((uint64(uint32(x^y)) - 1) >> 63)`, the body of `ConstantTimeEq`, over
  `int32` arguments. Checked against `Fips140.Subtle.constantTimeEq`'s spec:
  1 when the arguments agree, 0 when they do not. -/

def ctEqBody : GoExpr :=
  .conv .int
    (.bin .shr
      (.bin .sub (.conv .uint64 (.conv .uint32 (.bin .xor (.var "x") (.var "y")))) (.lit 1))
      (.lit 63))

#guard evalExpr { env := [("x", .i32 5), ("y", .i32 5)], store := tStore } ctEqBody
  = some (GoValue.i64 1)
#guard evalExpr { env := [("x", .i32 5), ("y", .i32 6)], store := tStore } ctEqBody
  = some (GoValue.i64 0)
#guard evalExpr { env := [("x", .i32 (-1)), ("y", .i32 (-1))], store := tStore } ctEqBody
  = some (GoValue.i64 1)

-- The byteEq body at unequal arguments, for completeness.
#guard evalExpr { env := [("x", .u8 7), ("y", .u8 9)], store := tStore } byteEqBody
  = some (GoValue.i64 0)
#guard evalExpr { env := [("x", .u8 0), ("y", .u8 0)], store := tStore } byteEqBody
  = some (GoValue.i64 1)
-- Same body with int32 arguments: `uint32(int32)` is a Prelude rule too, so it
-- evaluates, but the shift is then on a uint32 and the conversion to int
-- zero-extends. Pinned so a later change to Prelude cannot shift it silently.
#guard evalExpr { env := [("x", .i32 7), ("y", .i32 7)], store := tStore } byteEqBody
  = some (GoValue.i64 1)

/-- `^(v-1)&x | (v-1)&y`, the body of `ConstantTimeSelect`, over `int`.
    Operator precedence is covered by the grammar tests; this pins the AST's
    meaning so they have a fixed target. -/
def ctSelectBody : GoExpr :=
  .bin .or
    (.bin .and (.bnot (.bin .sub (.var "v") (.lit 1))) (.var "x"))
    (.bin .and (.bin .sub (.var "v") (.lit 1)) (.var "y"))

#guard evalExpr { env := [("v", .i64 1), ("x", .i64 42), ("y", .i64 99)], store := tStore }
    ctSelectBody = some (GoValue.i64 42)
#guard evalExpr { env := [("v", .i64 0), ("x", .i64 42), ("y", .i64 99)], store := tStore }
    ctSelectBody = some (GoValue.i64 99)

-- Go requires a constant shift count to be representable as `uint`, so an
-- astronomically large one is a compile error rather than zero.
#guard evalExpr st0 (.bin .shr (.conv .uint64 (.lit 1)) (.lit 18446744073709551615))
  = some (GoValue.u64 0)
#guard evalExpr st0 (.bin .shr (.conv .uint64 (.lit 1)) (.lit 18446744073709551616))
  = none

-- Go `int(b)` for a byte `b` (Prelude `u8_to_int`): zero extension.
#guard Go.convVal .int (.u8 0) = some (.i64 0)
#guard Go.convVal .int (.u8 1) = some (.i64 1)
#guard Go.convVal .int (.u8 127) = some (.i64 127)
#guard Go.convVal .int (.u8 128) = some (.i64 128)
#guard Go.convVal .int (.u8 255) = some (.i64 255)
#guard Go.convVal .int64 (.u8 255) = some (.i64 255)

/-! ## `uint16`: read and widened to `uint64`, and nothing else

AES-GCM's `ghashMul` reads `uint64(ghashReductionTable[msw]) << 48`. The
values are what `tools/goprobe-shift`'s check8 printed on go1.24.7
darwin/arm64 (see its "Last run" line). Every other use of a `uint16` is
refused: arithmetic, bitwise operators, comparisons, shifts, unary
operators, `min`, any conversion to `uint16` and any conversion from it
other than to `uint64`. -/

/-- `x = 0xe100`, `y = 0x1c20` and `w = 0xffff : uint16`, `z = 7 : uint64`. -/
def st16 : State :=
  { env := [("x", .u16 0xe100), ("y", .u16 0x1c20), ("w", .u16 0xffff), ("o", .u16 0),
            ("z", .u64 7)]
  , store := tStore }

-- `uint64(x) << 48`, at each probed value.
#guard evalExpr st16 (.bin .shl (.conv .uint64 (.var "x")) (.lit 48))
  = some (GoValue.u64 0xe100000000000000)
#guard evalExpr st16 (.bin .shl (.conv .uint64 (.var "y")) (.lit 48))
  = some (GoValue.u64 0x1c20000000000000)
#guard evalExpr st16 (.bin .shl (.conv .uint64 (.var "w")) (.lit 48))
  = some (GoValue.u64 0xffff000000000000)
#guard evalExpr st16 (.bin .shl (.conv .uint64 (.var "o")) (.lit 48)) = some (GoValue.u64 0)
-- `uint64(x)` alone: zero extension.
#guard evalExpr st16 (.conv .uint64 (.var "x")) = some (GoValue.u64 0xe100)
#guard evalExpr st16 (.conv .uint64 (.var "y")) = some (GoValue.u64 0x1c20)
#guard evalExpr st16 (.conv .uint64 (.var "w")) = some (GoValue.u64 0xffff)
#guard evalExpr st16 (.conv .uint64 (.var "o")) = some (GoValue.u64 0)
#guard Go.convVal .uint64 (.u16 0xe100) = some (.u64 (Go.u16_to_u64 0xe100))

-- The zero value, and a constant given the type `uint16`: one that fits is
-- a `uint16`, a larger one is refused.
#guard zeroVal .uint16 = some (GoValue.u16 0)
#guard evalExpr st0 (.conv .uint16 (.lit 0xe100)) = some (GoValue.u16 0xe100)
#guard evalExpr st0 (.conv .uint16 (.lit 65535)) = some (GoValue.u16 0xffff)
#guard evalExpr st0 (.conv .uint16 (.lit 65536)) = none
#guard coerceLit 65536 (.u16 0) = none
#guard sameKind (.u16 1) (.u16 2) = true
#guard sameKind (.u16 1) (.u64 1) = false

-- Arithmetic and bitwise operators on two `uint16`s, or a `uint16` and a
-- constant, are refused.
#guard evalExpr st16 (.bin .add (.var "x") (.var "y")) = none
#guard evalExpr st16 (.bin .sub (.var "x") (.var "y")) = none
#guard evalExpr st16 (.bin .mul (.var "x") (.var "y")) = none
#guard evalExpr st16 (.bin .div (.var "x") (.var "y")) = none
#guard evalExpr st16 (.bin .mod (.var "x") (.var "y")) = none
#guard evalExpr st16 (.bin .xor (.var "x") (.var "y")) = none
#guard evalExpr st16 (.bin .and (.var "x") (.var "y")) = none
#guard evalExpr st16 (.bin .or (.var "x") (.var "y")) = none
#guard evalExpr st16 (.bin .andNot (.var "x") (.var "y")) = none
#guard evalExpr st16 (.bin .add (.var "x") (.lit 1)) = none
-- Comparisons.
#guard evalExpr st16 (.bin .eq (.var "x") (.var "x")) = none
#guard evalExpr st16 (.bin .ne (.var "x") (.var "y")) = none
#guard evalExpr st16 (.bin .lt (.var "x") (.var "y")) = none
#guard evalExpr st16 (.bin .ge (.var "x") (.lit 1)) = none
-- Shifts, of a `uint16` and by one.
#guard evalExpr st16 (.bin .shl (.var "x") (.lit 1)) = none
#guard evalExpr st16 (.bin .shr (.var "x") (.lit 1)) = none
#guard evalExpr st16 (.bin .shl (.var "z") (.var "y")) = none
-- Unary operators and `min`.
#guard evalExpr st16 (.bnot (.var "x")) = none
#guard evalExpr st16 (.neg (.var "x")) = none
#guard evalExpr st16 (.min2 (.var "x") (.var "y")) = none
-- Conversions to `uint16`, the identity included.
#guard evalExpr st16 (.conv .uint16 (.var "z")) = none
#guard evalExpr st16 (.conv .uint16 (.var "x")) = none
#guard evalExpr { env := [("b", .u8 1)], store := tStore } (.conv .uint16 (.var "b")) = none
-- Conversions from `uint16` to anything but `uint64`.
#guard evalExpr st16 (.conv .uint32 (.var "x")) = none
#guard evalExpr st16 (.conv .uint8 (.var "x")) = none
#guard evalExpr st16 (.conv .byte (.var "x")) = none
#guard evalExpr st16 (.conv .int (.var "x")) = none
#guard evalExpr st16 (.conv .int64 (.var "x")) = none
#guard evalExpr st16 (.conv .int32 (.var "x")) = none
#guard evalExpr st16 (.conv .int8 (.var "x")) = none

/-! ## `||` on two bools

`.or` on two bools is `||`, both operands evaluated. The truth table is what
`tools/goprobe-control`'s orTable printed on go1.24.7 darwin/arm64 (see its
"Last run" line); there, `true || panics()` did not call `panics`. The model
evaluates the right operand too, so where it does not evaluate the
expression is refused: an over-refusal, never a different value. -/

#guard binVal .or (.bool false) (.bool false) = some (GoValue.bool false)
#guard binVal .or (.bool false) (.bool true) = some (GoValue.bool true)
#guard binVal .or (.bool true) (.bool false) = some (GoValue.bool true)
#guard binVal .or (.bool true) (.bool true) = some (GoValue.bool true)
-- `||` on a bool and an integer is refused, as Go's type checker refuses it.
#guard binVal .or (.bool true) (.u64 1) = none
#guard evalExpr stV (.bin .or (.var "flag") (.var "c")) = none
-- Both operands are evaluated: `true || <unbound>` is refused, where Go
-- would give `true` without reading the right operand.
#guard evalExpr st0 (.bin .or (.boolLit true) (.var "unbound")) = none
#guard evalExpr st0 (.bin .or (.boolLit false) (.bin .eq (.conv .uint64 (.lit 2)) (.conv .uint64 (.lit 2))))
  = some (GoValue.bool true)
#guard evalExpr stV (.bin .or (.var "flag") (.boolLit false)) = some (GoValue.bool true)
