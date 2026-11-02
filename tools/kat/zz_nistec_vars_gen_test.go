// Copied into crypto/internal/fips140/nistec by tools/gen-nistec-vars.sh for
// the duration of one run, and removed afterwards. It prints, as Lean
// definitions, the limbs of the package variables `_p224B`, `_p256B`,
// `_p384B` and `_p521B` as the package's own `p224B()`, `p256B()`, `p384B()`
// and `p521B()` leave them (their `sync.Once` calls the field's `SetBytes` on
// the bytes written in p224.go, p256.go, p384.go and p521.go), so the values
// come from the stdlib code itself. It also prints known answers for nistec's
// helper p256Square(e, x, n) at the edge of its loop (n = -1, 0, 1, 2).
//
// The limbs of a fiat Element are unexported in package fiat, so they are
// read through unsafe.Pointer as the [n]uint64 the struct is laid out as (one
// array field `x`, in the Montgomery domain). The test first checks that
// reading: each Element type's size is n words, a zero Element reads as n
// zero limbs, and limbs read from an Element and written into a fresh one give
// the same encoding (`Bytes`).
package nistec

import (
	"bytes"
	"fmt"
	"os"
	"strings"
	"testing"
	"unsafe"

	"crypto/internal/fips140/nistec/fiat"
)

// zzElement is the part of a fiat Element type the generator uses.
type zzElement interface {
	Bytes() []byte
}

// zzLimbs is the n limbs of the Element at p, x[0] first.
func zzLimbs(p unsafe.Pointer, n int) []uint64 {
	return append([]uint64(nil), unsafe.Slice((*uint64)(p), n)...)
}

// zzVec renders limbs as a Lean `Vector UInt64 n` literal.
func zzVec(l []uint64) string {
	parts := make([]string, len(l))
	for i, w := range l {
		parts[i] = fmt.Sprintf("%d", w)
	}
	return "#v[" + strings.Join(parts, ", ") + "]"
}

// zzCheck checks the layout on e, whose limbs are at p, and on a fresh
// Element fresh (at q) of the same type, then returns e's limbs.
func zzCheck(t *testing.T, name string, size uintptr, n int, e zzElement, p unsafe.Pointer,
	fresh zzElement, q unsafe.Pointer) []uint64 {
	if size != uintptr(8*n) {
		t.Fatalf("%s: the Element is %d bytes, not %d limbs", name, size, n)
	}
	for _, w := range zzLimbs(q, n) {
		if w != 0 {
			t.Fatalf("%s: a zero Element does not read as zero limbs", name)
		}
	}
	l := zzLimbs(p, n)
	copy(unsafe.Slice((*uint64)(q), n), l)
	if !bytes.Equal(fresh.Bytes(), e.Bytes()) {
		t.Fatalf("%s: limbs written into a fresh Element do not give its encoding", name)
	}
	return l
}

func TestGenNistecVars(t *testing.T) {
	out := os.Getenv("KAT_OUT")
	if out == "" {
		t.Skip("KAT_OUT not set")
	}
	var b strings.Builder
	emit := func(curve string, l []uint64) {
		fmt.Fprintf(&b, "/-- The limbs of `_p%sB`, in the Montgomery domain, as Go's `p%sB()` left\n",
			curve, curve)
		fmt.Fprintf(&b, "    them. -/\n")
		fmt.Fprintf(&b, "def p%sBLimbs : Vector UInt64 %d :=\n  %s\n\n", curve, len(l), zzVec(l))
	}
	{
		e, f := p224B(), new(fiat.P224Element)
		emit("224", zzCheck(t, "P224Element", unsafe.Sizeof(*e), 4, e, unsafe.Pointer(e), f,
			unsafe.Pointer(f)))
	}
	{
		e, f := p256B(), new(fiat.P256Element)
		emit("256", zzCheck(t, "P256Element", unsafe.Sizeof(*e), 4, e, unsafe.Pointer(e), f,
			unsafe.Pointer(f)))
	}
	{
		e, f := p384B(), new(fiat.P384Element)
		emit("384", zzCheck(t, "P384Element", unsafe.Sizeof(*e), 6, e, unsafe.Pointer(e), f,
			unsafe.Pointer(f)))
	}
	{
		e, f := p521B(), new(fiat.P521Element)
		emit("521", zzCheck(t, "P521Element", unsafe.Sizeof(*e), 9, e, unsafe.Pointer(e), f,
			unsafe.Pointer(f)))
	}
	// Known answers for nistec's helper p256Square(e, x, n), which squares x
	// into e and then squares e n-1 more times: x is _p256B, e starts at 1
	// (so a result that left e alone would show), and n runs over -1, 0, 1
	// and 2, the loop's edge; then once with e and x the same Element.
	{
		x := p256B()
		one := new(fiat.P256Element).One()
		l4 := func(e *fiat.P256Element) []uint64 { return zzLimbs(unsafe.Pointer(e), 4) }
		fmt.Fprintf(&b, "/-- The limbs of the P-256 Element 1, `new(fiat.P256Element).One()`, the\n")
		fmt.Fprintf(&b, "    receiver `p256Square` starts from below. -/\n")
		fmt.Fprintf(&b, "def p256OneLimbs : Vector UInt64 4 :=\n  %s\n\n", zzVec(l4(one)))
		fmt.Fprintf(&b, "/-- nistec's `p256Square(e, x, n)` run by Go with `x` = `_p256B` and `e`\n")
		fmt.Fprintf(&b, "    starting at 1: each `n` with the limbs `e` holds after the call. -/\n")
		fmt.Fprintf(&b, "def p256SquareKAT : List (Int × Vector UInt64 4) :=\n")
		sep := "[ "
		for _, n := range []int{-1, 0, 1, 2} {
			e := new(fiat.P256Element).One()
			p256Square(e, x, n)
			fmt.Fprintf(&b, "  %s(%d, %s)\n", sep, n, zzVec(l4(e)))
			sep = ", "
		}
		fmt.Fprintf(&b, "  ]\n\n")
		a := new(fiat.P256Element).Set(x)
		p256Square(a, a, 2)
		fmt.Fprintf(&b, "/-- `p256Square(a, a, 2)` run by Go, `a` starting at `_p256B`: the limbs\n")
		fmt.Fprintf(&b, "    `a` holds after the call. -/\n")
		fmt.Fprintf(&b, "def p256SquareAlias2 : Vector UInt64 4 :=\n  %s\n\n", zzVec(l4(a)))
	}
	text := strings.TrimSuffix(b.String(), "\n")
	if err := os.WriteFile(out, []byte(text), 0o644); err != nil {
		t.Fatal(err)
	}
}
