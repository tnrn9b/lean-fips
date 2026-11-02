// Copied into crypto/internal/fips140/nistec by tools/gen-nistec-vars.sh for
// the duration of one run, and removed afterwards. It prints, as Lean
// definitions, the limbs of the package variables `_p224B`, `_p256B`,
// `_p384B` and `_p521B` as the package's own `p224B()`, `p256B()`, `p384B()`
// and `p521B()` leave them (their `sync.Once` calls the field's `SetBytes` on
// the bytes written in p224.go, p256.go, p384.go and p521.go), so the values
// come from the stdlib code itself.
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
	text := strings.TrimSuffix(b.String(), "\n")
	if err := os.WriteFile(out, []byte(text), 0o644); err != nil {
		t.Fatal(err)
	}
}
