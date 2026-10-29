// goprobe-shift is the SURVIVING empirical probe for the Go-side claims the
// Lean development trusts. It pins the Go-side values that
// GoFips140Lean/Go/Semantics.lean models: every expected value in
// Tests/SemanticsExpr.lean is read off a real toolchain here rather than taken
// from Lean or from memory.
//
// IT IS ALSO THE PROBE FOR GoFips140Lean/Go/Prelude.lean's A1-A4. Prelude's
// header cites a probe at `tools/goprobe`; no such directory exists in this
// tree. Prelude is frozen (its sha256 is checked by tools/check-axioms.sh), so
// that stale pointer is recorded in NOTES.md rather than edited. This program
// is what actually exists. What it does and does not cover of A1-A4:
//   * A1 (64-bit int): indirectly only, e.g. int(uint32(0xFFFFFFFF)) is
//     4294967295, not -1. It does not print unsafe.Sizeof(int(0)).
//   * A2 (signed wrap): negation (-int32(min)), left shift (int32(5) << 31) and
//     unsigned subtraction wrap. It has NO case for signed + - * overflow.
//   * A3 (>>): arithmetic on signed, logical on unsigned, in range and at or
//     beyond the width.
//   * A4 (conversions): all eight appear -- `int(uint64)` (u64_to_int) is in
//     check2's `ce`, as int((uint64(...) - 1) >> 63). But that case is only
//     ever fed 0 or 1, so the SIGN REINTERPRETATION a large uint64 would
//     exercise is not covered. Seven are probed over their interesting range;
//     the eighth is present but not stressed.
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
// Last run: go1.27.3 darwin/arm64, 2026-10-28. Output is quoted in the
// comments of Tests/SemanticsExpr.lean. That is NOT go1.24.7, the version of
// record, and not linux-amd64, the other platform Prelude claims; re-run it on
// go1.24.7 before treating it as evidence about the version of record.
package main

import "fmt"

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
