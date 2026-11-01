// Copied into crypto/internal/fips140/edwards25519 by tools/gen-points-vars.sh
// for the duration of one run, and removed afterwards. It prints, as Lean
// definitions, the limbs of the package variables `d`, `identity` and
// `generator` as the package's own initialisers left them (`SetBytes` on the
// bytes in edwards25519.go), so the values come from the stdlib code itself.
//
// The limbs of a field.Element are unexported in package field, so they are
// read through unsafe.Pointer as the [5]uint64 the struct is laid out as (five
// uint64 fields, in order). The test first checks that reading on elements
// whose limbs the field package sets itself (One, and Zero).
package edwards25519

import (
	"fmt"
	"os"
	"strings"
	"testing"
	"unsafe"

	"crypto/internal/fips140/edwards25519/field"
)

// zzLimbs is the five limbs of e, l0 first.
func zzLimbs(e *field.Element) [5]uint64 {
	return *(*[5]uint64)(unsafe.Pointer(e))
}

// zzVec renders limbs as a Lean `Vector UInt64 5` literal.
func zzVec(l [5]uint64) string {
	return fmt.Sprintf("#v[%d, %d, %d, %d, %d]", l[0], l[1], l[2], l[3], l[4])
}

func TestGenPointVars(t *testing.T) {
	out := os.Getenv("KAT_OUT")
	if out == "" {
		t.Skip("KAT_OUT not set")
	}
	var one, zero field.Element
	one.One()
	zero.Zero()
	if zzLimbs(&one) != [5]uint64{1, 0, 0, 0, 0} || zzLimbs(&zero) != [5]uint64{} {
		t.Fatalf("field.Element is not laid out as [5]uint64: One %v, Zero %v",
			zzLimbs(&one), zzLimbs(&zero))
	}
	var b strings.Builder
	point := func(name string, p *Point) {
		fmt.Fprintf(&b, "/-- The limbs of `%s`'s coordinates x, y, z, t, as Go's initialiser\n", name)
		fmt.Fprintf(&b, "    left them. -/\n")
		fmt.Fprintf(&b, "def %sLimbs : List (Vector UInt64 5) :=\n", name)
		fmt.Fprintf(&b, "  [ %s\n  , %s\n  , %s\n  , %s ]\n\n",
			zzVec(zzLimbs(&p.x)), zzVec(zzLimbs(&p.y)), zzVec(zzLimbs(&p.z)), zzVec(zzLimbs(&p.t)))
	}
	point("identity", identity)
	point("generator", generator)
	fmt.Fprintf(&b, "/-- The limbs of `d`, as Go's initialiser left them. -/\n")
	fmt.Fprintf(&b, "def dLimbs : Vector UInt64 5 :=\n  %s\n", zzVec(zzLimbs(d)))
	if err := os.WriteFile(out, []byte(b.String()), 0o644); err != nil {
		t.Fatal(err)
	}
}
