// goprobe-shift is the SURVIVING empirical probe for the Go-side claims the
// Lean development trusts. It pins the Go-side values that
// GoFips140Lean/Go/Semantics.lean models: every expected value in
// Tests/SemanticsExpr.lean is read off a real toolchain here rather than taken
// from Lean or from memory.
//
// IT IS ALSO THE PROBE FOR GoFips140Lean/Go/Prelude.lean's A1-A5. Prelude's
// header cites this program. (It once cited `tools/goprobe`, which does not
// exist; that citation was corrected when Prelude was edited for A5.) A5, the
// `/` and `%` cases, is check3 below. What it does and does not cover of A1-A4:
//   * A1 (64-bit int and uint): directly, check3 prints unsafe.Sizeof(int(0))
//     and unsafe.Sizeof(uint(0)); also indirectly, e.g. int(uint32(0xFFFFFFFF))
//     is 4294967295, not -1.
//   * A2 (signed wrap): negation (-int32(min)), left shift (int32(5) << 31) and
//     unsigned subtraction wrap. It has NO case for signed + - * overflow.
//   * A3 (>>): arithmetic on signed, logical on unsigned, in range and at or
//     beyond the width.
//   * A4 (conversions): all twenty-four appear. Of the first eleven,
//     `int(uint64)` (u64_to_int) is in check2's `ce`, as
//     int((uint64(...) - 1) >> 63). But that case is only ever fed 0 or 1,
//     so the SIGN REINTERPRETATION a large uint64 would exercise is not
//     covered. Ten are probed over their interesting range; that one is
//     present but not stressed. The last three of those eleven, int_to_u64,
//     u64_to_u8 and u8_to_u64, are check4, at their boundary values, and
//     the twelfth, u8_to_int, is check5. The ten int8 conversions are
//     check6, with int8's operators and shifts. u32_to_u8 (uint8(x) and
//     byte(x) of a uint32) is check7, alone and after shifts by 8, 16, 24.
//     u16_to_u64 (uint64(x) of a uint16) is check8, alone and shifted left
//     by 48, at 0, 0x1c20, 0xe100 and 0xffff.
//
// The cases that matter most are the ones where Lean DISAGREES with Go: a shift
// at or beyond the operand width. Lean's `>>>` reduces the count modulo the
// width; Go treats the shift as repeated single-bit shifts, so an unsigned
// right shift goes to zero and a signed one saturates to the sign bit.
//
// THE TWO `go vet` WARNINGS ("u64max (64 bits) too small for shift of 100",
// "i64neg (64 bits) too small for shift of 100") ARE DELIBERATE, and so is
// the file not being gofmt-clean (two reasons: an extra blank line before
// check2, and this header's `//   *` bullet indentation). The
// oversized shifts are the point of the probe: vet is flagging exactly the
// behaviour being measured. No Go CI exists to explain this, so: do not
// "fix" the probe into a program that no longer tests anything.
//
// Run: cd tools/goprobe-shift && go run .
// Last run: go1.24.7 darwin/arm64, 2026-11-11 (GOTOOLCHAIN=local), the
// whole program, for check8 (uint16 to uint64, alone and shifted left by
// 48), whose values are pinned by Tests/Prelude.lean and
// Tests/SemanticsExpr.lean; check8 has been run on that platform only.
// Before that: go1.24.7 darwin/arm64, 2026-11-05 (GOTOOLCHAIN=local), the
// whole program, for check7 (uint32 to uint8, alone and shifted), whose
// values are pinned by Tests/Prelude.lean and Tests/SemanticsExpr.lean;
// check7 has been run on that platform only. Before that:
// go1.24.7 linux/amd64, 2026-10-30, the whole program, including
// check3 (A1 sizes and A5) and check4 (int_to_u64, u64_to_u8, u8_to_u64),
// whose values are pinned by Tests/Prelude.lean. check4 was also run on
// go1.24.13 darwin/arm64 (2026-10-30, GOTOOLCHAIN=local), with the same
// values. check5 (u8_to_int) was run on go1.24.13 darwin/arm64 on
// 2026-10-31 (GOTOOLCHAIN=local). check6 (int8: operators, shifts and the
// ten conversions to and from int8) was run on go1.24.13 darwin/arm64 on
// 2026-11-01 (GOTOOLCHAIN=local); Tests/Int8.lean pins each of its lines.
// Before check4 was added, the whole program was run on go1.24.7
// linux/amd64 (x86_64) on 2026-10-29 with GOTOOLCHAIN=local. The earlier run,
// quoted in the comments of Tests/SemanticsExpr.lean, was go1.27.3
// darwin/arm64 on 2026-10-28.
package main

import (
	"fmt"
	"unsafe"
)

func main() {
	var k uint = 64
	var k32 uint = 32
	var k8 uint = 8

	var u64one uint64 = 1
	fmt.Println("uint64(1) >> 64 =", u64one>>k)
	fmt.Println("uint64(1) << 64 =", u64one<<k)

	var u64max uint64 = 0xFFFFFFFFFFFFFFFF
	fmt.Println("uint64(max) >> 64 =", u64max>>k)
	fmt.Println("uint64(max) >> 100 =", u64max>>uint(100))

	var i64neg int64 = -1
	var i64pos int64 = 1
	var i64neg8 int64 = -8
	fmt.Println("int64(-1) >> 64 =", i64neg>>k)
	fmt.Println("int64(1) >> 64 =", i64pos>>k)
	fmt.Println("int64(-8) >> 64 =", i64neg8>>k)
	fmt.Println("int64(-1) >> 100 =", i64neg>>uint(100))
	fmt.Println("int64(-1) << 64 =", i64neg<<k)
	fmt.Println("int64(-8) >> 2 =", i64neg8>>uint(2))

	var i32neg int32 = -1
	var i32pos int32 = 5
	var i32min int32 = -2147483648
	fmt.Println("int32(-1) >> 32 =", i32neg>>k32)
	fmt.Println("int32(5) >> 32 =", i32pos>>k32)
	fmt.Println("int32(min) >> 32 =", i32min>>k32)
	fmt.Println("int32(-1) >> 31 =", i32neg>>uint(31))
	fmt.Println("int32(5) << 31 =", i32pos<<uint(31))

	var u8v uint8 = 0xFF
	fmt.Println("uint8(255) >> 8 =", u8v>>k8)
	fmt.Println("uint8(255) << 8 =", u8v<<k8)

	var u8w uint8 = 5
	fmt.Println("-uint8(5) =", -u8w)
	var i32w int32 = -2147483648
	fmt.Println("-int32(min) =", -i32w)

	var a, b int64 = 12, 10
	fmt.Println("12 &^ 10 =", a&^b)

	fmt.Println("min(int32 -1, 5) =", min(i32neg, i32pos))
	var ua, ub uint8 = 250, 10
	fmt.Println("min(uint8 250, 10) =", min(ua, ub))

	var big int64 = -5
	fmt.Println("byte(int64(-5)) =", byte(big))
	fmt.Println("int32(int64(-5)) =", int32(big))
	fmt.Println("uint32(int32(-1)) =", uint32(i32neg))
	fmt.Println("int(uint32(0xFFFFFFFF)) =", int(uint32(0xFFFFFFFF)))
	check2()
	check3()
	check4()
	check5()
	check6()
	check7()
	check8()
}

// check8 probes the conversion Prelude added for AES-GCM's GHASH: uint16 to
// uint64 (zero extension, `u16_to_u64`), alone and shifted left by 48, as
// ghashMul reads its reduction table: `uint64(ghashReductionTable[msw]) << 48`.
// Variables, not constants, so nothing is folded at compile time.
func check8() {
	fmt.Println("-- round 8: uint16->uint64 --")
	for _, x := range []uint16{0, 0x1c20, 0xe100, 0xffff} {
		fmt.Printf("uint64(uint16(%#x)) = %#x\n", x, uint64(x))
		fmt.Printf("uint64(uint16(%#x)) << 48 = %#x\n", x, uint64(x)<<48)
	}
}

// check7 probes the conversion Prelude added for the AES block cipher:
// uint32 to uint8 (truncation to the low byte), alone (`uint8(s3)`) and
// after a right shift (`uint8(s0>>24)`, `byte(v >> 24)`), as the rounds and
// byteorder.BEPutUint32 use it. Variables, not constants, so nothing is
// folded at compile time.
func check7() {
	fmt.Println("-- round 7: uint32->uint8 --")
	for _, x := range []uint32{0, 0x100, 0x00102030, 0xa1b2c3d4, 0xffffffff} {
		fmt.Printf("uint8(uint32(%#x)) = %#x\n", x, uint8(x))
		fmt.Printf("byte(uint32(%#x)) = %#x\n", x, byte(x))
		fmt.Printf("uint8(uint32(%#x) >> 8) = %#x\n", x, uint8(x>>8))
		fmt.Printf("uint8(uint32(%#x) >> 16) = %#x\n", x, uint8(x>>16))
		fmt.Printf("byte(uint32(%#x) >> 24) = %#x\n", x, byte(x>>24))
	}
}

// check6 probes int8: every operator at -128, -1, 0, 1 and 127 (each pair;
// `/` and `%` with every nonzero divisor, so `-128 / -1` and `-128 % -1`
// are in it), shifts by 0, 1, 7 and 8, unary minus and `^`, and the
// conversions between int8 and uint8, uint32, uint64, int32, int64 and int,
// both ways; then shifts by 9, 63, 64, 255 and 1<<63, and by an int8 count
// of 3. Variables, not constants, so nothing is folded at compile time.
// One line per case, `i8 <op> <operands> = <result>`; Tests/Int8.lean has
// one guard per line.
func check6() {
	fmt.Println("-- round 6: int8 --")
	vs := []int8{-128, -1, 0, 1, 127}
	for _, a := range vs {
		for _, b := range vs {
			fmt.Println("i8 add", a, b, "=", a+b)
			fmt.Println("i8 sub", a, b, "=", a-b)
			fmt.Println("i8 mul", a, b, "=", a*b)
			fmt.Println("i8 and", a, b, "=", a&b)
			fmt.Println("i8 or", a, b, "=", a|b)
			fmt.Println("i8 xor", a, b, "=", a^b)
			fmt.Println("i8 andnot", a, b, "=", a&^b)
			if b != 0 {
				fmt.Println("i8 div", a, b, "=", a/b)
				fmt.Println("i8 mod", a, b, "=", a%b)
			}
			fmt.Println("i8 eq", a, b, "=", a == b)
			fmt.Println("i8 ne", a, b, "=", a != b)
			fmt.Println("i8 lt", a, b, "=", a < b)
			fmt.Println("i8 le", a, b, "=", a <= b)
			fmt.Println("i8 gt", a, b, "=", a > b)
			fmt.Println("i8 ge", a, b, "=", a >= b)
		}
	}
	for _, a := range vs {
		for _, k := range []uint{0, 1, 7, 8} {
			fmt.Println("i8 shl", a, k, "=", a<<k)
			fmt.Println("i8 shr", a, k, "=", a>>k)
		}
		fmt.Println("i8 neg", a, "=", -a)
		fmt.Println("i8 not", a, "=", ^a)
	}
	var m5 int8 = -5
	fmt.Println("i8 shr", m5, 7, "=", m5>>uint(7))
	for _, a := range vs {
		fmt.Println("i8 to uint8", a, "=", uint8(a))
		fmt.Println("i8 to uint32", a, "=", uint32(a))
		fmt.Println("i8 to uint64", a, "=", uint64(a))
		fmt.Println("i8 to int32", a, "=", int32(a))
		fmt.Println("i8 to int64", a, "=", int64(a))
		fmt.Println("i8 to int", a, "=", int(a))
		fmt.Println("i8 to int8", a, "=", int8(a))
	}
	for _, x := range []uint8{0, 1, 127, 128, 200, 255} {
		fmt.Println("i8 from uint8", x, "=", int8(x))
	}
	for _, x := range []uint32{0, 1, 127, 128, 255, 256, 0xFFFFFF80, 0xFFFFFFFF} {
		fmt.Println("i8 from uint32", x, "=", int8(x))
	}
	for _, x := range []uint64{0, 1, 127, 128, 255, 256, 0xFFFFFFFFFFFFFF80, 0xFFFFFFFFFFFFFFFF} {
		fmt.Println("i8 from uint64", x, "=", int8(x))
	}
	for _, x := range []int32{-2147483648, -129, -128, -1, 0, 1, 127, 128, 200, 2147483647} {
		fmt.Println("i8 from int32", x, "=", int8(x))
	}
	for _, x := range []int64{-9223372036854775808, -129, -128, -1, 0, 1, 127, 128, 200, 9223372036854775807} {
		fmt.Println("i8 from int64", x, "=", int8(x))
	}
	for _, x := range []int{-9223372036854775808, -129, -128, -1, 0, 1, 127, 128, 200, 9223372036854775807} {
		fmt.Println("i8 from int", x, "=", int8(x))
	}
	for _, a := range []int8{-128, -5, -1, 0, 1, 127} {
		for _, k := range []uint{9, 63, 64, 255, 1 << 63} {
			fmt.Println("i8 shl", a, k, "=", a<<k)
			fmt.Println("i8 shr", a, k, "=", a>>k)
		}
	}
	var k3 int8 = 3
	for _, a := range vs {
		fmt.Println("i8 shl by int8", a, k3, "=", a<<k3)
		fmt.Println("i8 shr by int8", a, k3, "=", a>>k3)
	}
}

// check5 probes the conversion Prelude added for the edwards25519 field:
// uint8 to int (zero extension, `int(v.Bytes()[0] & 1)` in IsNegative).
func check5() {
	fmt.Println("-- round 5: uint8->int --")
	var c0, c1, c127, c128, c255 uint8 = 0, 1, 127, 128, 255
	fmt.Println("int(uint8(0)) =", int(c0))
	fmt.Println("int(uint8(1)) =", int(c1))
	fmt.Println("int(uint8(127)) =", int(c127))
	fmt.Println("int(uint8(128)) =", int(c128))
	fmt.Println("int(uint8(255)) =", int(c255))
}

// check4 probes the three conversions Prelude added for the nistec fiat code:
// int to uint64 (two's-complement reinterpretation, Select's p256Uint1(cond)),
// uint64 to uint8 (truncation, ToBytes) and uint8 to uint64 (zero extension,
// FromBytes). Variables, not constants, so nothing is folded at compile time.
func check4() {
	fmt.Println("-- round 4: int->uint64, uint64->uint8, uint8->uint64 --")
	var im1, i0, i1, imin, imax int = -1, 0, 1, -9223372036854775808, 9223372036854775807
	fmt.Println("uint64(int(-1)) =", uint64(im1))
	fmt.Println("uint64(int(0)) =", uint64(i0))
	fmt.Println("uint64(int(1)) =", uint64(i1))
	fmt.Println("uint64(int(MinInt)) =", uint64(imin))
	fmt.Println("uint64(int(MaxInt)) =", uint64(imax))
	var q1ff, q100, qmax, q0 uint64 = 0x1ff, 0x100, 0xFFFFFFFFFFFFFFFF, 0
	fmt.Println("uint8(uint64(0x1ff)) =", uint8(q1ff))
	fmt.Println("uint8(uint64(0x100)) =", uint8(q100))
	fmt.Println("uint8(uint64(max)) =", uint8(qmax))
	fmt.Println("uint8(uint64(0)) =", uint8(q0))
	var b255, b0, b128 uint8 = 255, 0, 128
	fmt.Println("uint64(uint8(255)) =", uint64(b255))
	fmt.Println("uint64(uint8(0)) =", uint64(b0))
	fmt.Println("uint64(uint8(128)) =", uint64(b128))
}


func check2() {
	fmt.Println("-- round 2 --")
	var vn8 int64 = -8
	var vu1 uint8 = 1
	fmt.Println("byte(int64(-8)) =", byte(vn8))
	fmt.Println("-uint8(1) =", -vu1)
	fmt.Println("^uint32(5) =", ^uint32(5))
	fmt.Println("^uint8(0) =", ^uint8(0))
	fmt.Println("^int64(0) =", ^int64(0))
	fmt.Println("int32(int64(-8)) =", int32(int64(-8)))
	fmt.Println("int(int32(-1)) =", int(int32(-1)))
	fmt.Println("min(int64(-8), int64(1)) =", min(int64(-8), int64(1)))

	// ConstantTimeByteEq body at uint8 7,7 and 7,9
	be := func(x, y uint8) int { return int((uint32(x^y) - 1) >> 31) }
	fmt.Println("byteEq(7,7) =", be(7, 7))
	fmt.Println("byteEq(7,9) =", be(7, 9))
	fmt.Println("byteEq(0,0) =", be(0, 0))

	// same body shape but with int32 args: uint32(x^y) is a Go conversion too
	be32 := func(x, y int32) int { return int((uint32(x^y) - 1) >> 31) }
	fmt.Println("byteEq32(7,7) =", be32(7, 7))

	// ConstantTimeEq body
	ce := func(x, y int32) int { return int((uint64(uint32(x^y)) - 1) >> 63) }
	fmt.Println("ctEq(5,5) =", ce(5, 5))
	fmt.Println("ctEq(5,6) =", ce(5, 6))
	fmt.Println("ctEq(-1,-1) =", ce(-1, -1))

	// ConstantTimeSelect body
	cs := func(v, x, y int) int { return ^(v-1)&x | (v-1)&y }
	fmt.Println("ctSelect(1,42,99) =", cs(1, 42, 99))
	fmt.Println("ctSelect(0,42,99) =", cs(0, 42, 99))

	// unsigned vs signed order
	fmt.Println("uint32(0xFFFFFFFF) < uint32(0) =", uint32(0xFFFFFFFF) < uint32(0))
	fmt.Println("int32(-1) < int32(0) =", int32(-1) < int32(0))

	// uint32 shifts used in tests
	fmt.Println("uint32(5) >> 1 =", uint32(5)>>uint(1))
	fmt.Println("uint64(5) << 1 =", uint64(5)<<uint(1))
	fmt.Println("uint32(5) >> 5 =", uint32(5)>>uint(5))
	fmt.Println("uint64(5) >> 1 =", uint64(5)>>uint(1))
}

// check3 probes Prelude's (A5): `/` and `%` with a nonzero divisor. The
// operands are variables, not constants, so the compiler cannot fold or reject
// them (a constant `MinInt / -1` is a compile-time overflow error in Go).
func check3() {
	fmt.Println("-- round 3: / and % --")
	var in7, ip7, imin, im1, i2, in2 int = -7, 7, -9223372036854775808, -1, 2, -2
	fmt.Println("int(-7) / 2 =", in7/i2)
	fmt.Println("int(-7) % 2 =", in7%i2)
	fmt.Println("int(7) / -2 =", ip7/in2)
	fmt.Println("int(7) % -2 =", ip7%in2)
	fmt.Println("int(MinInt) / -1 =", imin/im1)
	fmt.Println("int(MinInt) % -1 =", imin%im1)

	var jn7, jp7, jmin, jm1, j2, jn2 int32 = -7, 7, -2147483648, -1, 2, -2
	fmt.Println("int32(-7) / 2 =", jn7/j2)
	fmt.Println("int32(-7) % 2 =", jn7%j2)
	fmt.Println("int32(7) / -2 =", jp7/jn2)
	fmt.Println("int32(7) % -2 =", jp7%jn2)
	fmt.Println("int32(MinInt) / -1 =", jmin/jm1)
	fmt.Println("int32(MinInt) % -1 =", jmin%jm1)

	var u32seven, u32two uint32 = 7, 2
	fmt.Println("uint32(7) / 2 =", u32seven/u32two)
	var u16seven, u16four uint16 = 7, 4
	fmt.Println("uint16(7) % 4 =", u16seven%u16four)
	var useven, utwo uint = 7, 2
	fmt.Println("uint(7) / 2 =", useven/utwo)
	var u8a, u8b, u8c, u8d, u8e uint8 = 7, 2, 4, 255, 16
	fmt.Println("uint8(7) / 2 =", u8a/u8b)
	fmt.Println("uint8(7) % 4 =", u8a%u8c)
	fmt.Println("uint8(255) / 16 =", u8d/u8e)
	fmt.Println("uint8(255) % 16 =", u8d%u8e)

	var u64a, u64b, u64c, u64max, u64ten uint64 = 7, 2, 4, 0xFFFFFFFFFFFFFFFF, 10
	fmt.Println("uint64(7) / 2 =", u64a/u64b)
	fmt.Println("uint64(7) % 4 =", u64a%u64c)
	fmt.Println("uint64(max) / 10 =", u64max/u64ten)
	fmt.Println("uint64(max) % 10 =", u64max%u64ten)

	var u16max, u16ten uint16 = 65535, 10
	fmt.Println("uint16(65535) / 10 =", u16max/u16ten)
	fmt.Println("uint16(65535) % 10 =", u16max%u16ten)
	var u32max, u32ten uint32 = 0xFFFFFFFF, 10
	fmt.Println("uint32(max) / 10 =", u32max/u32ten)
	fmt.Println("uint32(max) % 10 =", u32max%u32ten)
	var umax, uten uint = 0xFFFFFFFFFFFFFFFF, 10
	fmt.Println("uint(max) % 10 =", umax%uten)

	var l64n7, l64p7, l64min, l64m1, l642, l64n2 int64 = -7, 7, -9223372036854775808, -1, 2, -2
	fmt.Println("int64(-7) / 2 =", l64n7/l642)
	fmt.Println("int64(-7) % 2 =", l64n7%l642)
	fmt.Println("int64(7) / -2 =", l64p7/l64n2)
	fmt.Println("int64(7) % -2 =", l64p7%l64n2)
	fmt.Println("int64(MinInt) / -1 =", l64min/l64m1)
	fmt.Println("int64(MinInt) % -1 =", l64min%l64m1)

	// A1: the width of int and uint.
	fmt.Println("unsafe.Sizeof(int(0)) =", unsafe.Sizeof(int(0)))
	fmt.Println("unsafe.Sizeof(uint(0)) =", unsafe.Sizeof(uint(0)))

	var tr, fl bool = true, false
	fmt.Println("bool(true) && !false =", tr && !fl)
}
