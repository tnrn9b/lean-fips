package field

// Generator for the edwards25519 field and byteorder vectors in
// Tests/SlicesKAT.lean. It lives inside the real
// crypto/internal/fips140/edwards25519/field package, so every expected value
// comes from calling the package's own code: the methods Equal, IsNegative,
// Absolute, SqrtRatio and Bytes, and byteorder.LEPutUint64 through the
// package fe.go imports (crypto/internal/fips140deps/byteorder, which
// forwards to internal/byteorder). tools/gen-slices-kat.sh drops it into
// GOROOT for one run, builds with the `purego` tag, and removes it
// afterwards.
//
// An operand is an Element given by its five limbs, set directly (the
// generator is inside the package).

import (
	"crypto/internal/fips140deps/byteorder"
	"fmt"
	"math/rand"
	"os"
	"strings"
	"testing"
)

func slLimbs(e *Element) string {
	return fmt.Sprintf("#v[0x%x, 0x%x, 0x%x, 0x%x, 0x%x]", e.l0, e.l1, e.l2, e.l3, e.l4)
}

func slBytes(v []byte) string {
	p := make([]string, len(v))
	for i, w := range v {
		p[i] = fmt.Sprint(w)
	}
	return "[" + strings.Join(p, ", ") + "]"
}

type slFieldGen struct {
	b     *strings.Builder
	count map[string]int
	order []string
}

func (g *slFieldGen) emit(fn, comment, prop string) {
	if _, ok := g.count[fn]; !ok {
		g.order = append(g.order, fn)
	}
	g.count[fn]++
	fmt.Fprintf(g.b, "-- %s\n#guard %s\n", comment, prop)
}

func slOp(i int) string { return fmt.Sprintf("fOp%d", i) }

func TestGenSlicesFieldKAT(t *testing.T) {
	out := os.Getenv("KAT_OUT")
	if out == "" {
		t.Skip("KAT_OUT not set")
	}
	var b strings.Builder
	g := &slFieldGen{b: &b, count: map[string]int{}}

	// Operands 0-7 are those of the field vectors in Tests/Ed25519KAT.lean:
	// the same four fixed values and the same four draws (math/rand, seed 1).
	// 8-12 are further edge inputs.
	rng := rand.New(rand.NewSource(1))
	m := maskLow51Bits
	ops := []*Element{
		{0, 0, 0, 0, 0},
		{1, 0, 0, 0, 0},
		{m - 19, m, m, m, m}, // p - 1
		{m, m, m, m, m},      // 2^255 - 1, top limb set
	}
	for i := 0; i < 4; i++ {
		ops = append(ops, &Element{rng.Uint64() & m, rng.Uint64() & m, rng.Uint64() & m,
			rng.Uint64() & m, rng.Uint64() & m})
	}
	ops = append(ops,
		&Element{m - 18, m, m, m, m}, // the limbs of p: a non-canonical 0
		&Element{18, 0, 0, 0, 0},     // 18, which 2^255 - 1 is congruent to
		&Element{^uint64(0), ^uint64(0), ^uint64(0), ^uint64(0), ^uint64(0)}, // limbs wider than 51 bits
		&Element{2, 0, 0, 0, 0}, // 2, a non-square
		&Element{4, 0, 0, 0, 0}, // 4, a square
	)
	descr := func(i int) string {
		if i == 0 {
			return "the field element 0"
		}
		if i == 1 {
			return "the field element 1"
		}
		if i == 2 {
			return "p - 1, p = 2^255 - 19"
		}
		if i == 3 {
			return "every limb 2^51 - 1 (the unreduced 2^255 - 1, which is 18), top limb set"
		}
		if i == 8 {
			return "the limbs of p: a non-canonical encoding of 0"
		}
		if i == 9 {
			return "18"
		}
		if i == 10 {
			return "every limb 2^64 - 1, wider than 51 bits"
		}
		if i == 11 {
			return "2, a non-square"
		}
		if i == 12 {
			return "4, a square"
		}
		return fmt.Sprintf("pseudo-random 51-bit limbs, math/rand seed 1, draw %d", i-3)
	}
	clone := func(e *Element) *Element { c := *e; return &c }

	b.WriteString("/-! ## The edwards25519 field -/\n\n")
	for i, e := range ops {
		fmt.Fprintf(&b, "/-- Element operand %d: %s. -/\ndef %s : Vector UInt64 5 := %s\n", i, descr(i), slOp(i), slLimbs(e))
	}
	b.WriteString("\n")

	b.WriteString("/-! ### `Element.Bytes` -/\n\n")
	for i, e := range ops {
		v := clone(e)
		bs := v.Bytes()
		if *v != *e {
			t.Fatalf("Bytes changed its receiver")
		}
		g.emit("Element.Bytes", fmt.Sprintf("operand %d .Bytes()", i), fmt.Sprintf("fieldBytes edFieldLinkProg %s = some %s", slOp(i), slBytes(bs)))
	}
	b.WriteString("\n")

	b.WriteString("/-! ### `Element.Equal` -/\n\n")
	eq := func(i, j int) {
		r := clone(ops[i]).Equal(clone(ops[j]))
		g.emit("Element.Equal", fmt.Sprintf("operand %d .Equal(operand %d)", i, j),
			fmt.Sprintf("fieldEqual edFieldLinkProg %s %s = some (.i64 %d)", slOp(i), slOp(j), r))
	}
	for i := range ops {
		eq(i, i)
	}
	perm := []int{1, 0, 3, 2, 5, 4, 7, 6, 0, 3, 8, 12, 11}
	for i := range ops {
		eq(i, perm[i])
	}
	eq(8, 0) // p and 0
	eq(3, 9) // 2^255 - 1 and 18
	eq(2, 8)
	for _, i := range []int{0, 2, 8, 10} {
		v := clone(ops[i])
		r := v.Equal(v)
		g.emit("Element.Equal", fmt.Sprintf("v = operand %d; v.Equal(v)", i),
			fmt.Sprintf("fieldEqualSelf edFieldLinkProg %s = some (.i64 %d)", slOp(i), r))
	}
	b.WriteString("\n")

	b.WriteString("/-! ### `Element.IsNegative` -/\n\n")
	for i, e := range ops {
		r := clone(e).IsNegative()
		g.emit("Element.IsNegative", fmt.Sprintf("operand %d .IsNegative()", i),
			fmt.Sprintf("fieldIsNegative edFieldLinkProg %s = some (.i64 %d)", slOp(i), r))
	}
	b.WriteString("\n")

	b.WriteString("/-! ### `Element.Absolute` -/\n\n")
	for i := range ops {
		r := (i + 3) % len(ops)
		v := clone(ops[r])
		if got := v.Absolute(clone(ops[i])); got != v {
			t.Fatalf("Absolute did not return its receiver")
		}
		g.emit("Element.Absolute", fmt.Sprintf("v = operand %d; v.Absolute(operand %d)", r, i),
			fmt.Sprintf("fieldAbsolute edFieldLinkProg %s %s = some %s", slOp(r), slOp(i), slLimbs(v)))
	}
	for _, i := range []int{1, 2, 4} {
		v := clone(ops[i])
		v.Absolute(v)
		g.emit("Element.Absolute", fmt.Sprintf("v = operand %d; v.Absolute(v)", i),
			fmt.Sprintf("fieldAbsoluteSelf edFieldLinkProg %s = some %s", slOp(i), slLimbs(v)))
	}
	b.WriteString("\n")

	b.WriteString("/-! ### `Element.SqrtRatio`, both results -/\n\n")
	sq := func(r, u, v int, what string) {
		rr := clone(ops[r])
		R, was := rr.SqrtRatio(clone(ops[u]), clone(ops[v]))
		if R != rr {
			t.Fatalf("SqrtRatio did not return its receiver")
		}
		g.emit("Element.SqrtRatio", fmt.Sprintf("r = operand %d; r.SqrtRatio(operand %d, operand %d): %s", r, u, v, what),
			fmt.Sprintf("fieldSqrtRatio edFieldLinkProg %s %s %s = some (%s, .i64 %d)", slOp(r), slOp(u), slOp(v), slLimbs(rr), was))
	}
	sq(3, 12, 1, "4/1, a square")
	sq(3, 11, 1, "2/1, not a square")
	sq(5, 2, 1, "-1/1, a square (the root is a multiple of sqrt(-1))")
	sq(6, 0, 1, "0/1")
	sq(7, 1, 0, "1/0")
	sq(4, 0, 0, "0/0")
	sq(2, 4, 5, "pseudo-random")
	sq(1, 6, 7, "pseudo-random")
	b.WriteString("\n")

	// byteorder.LEPutUint64 through crypto/internal/fips140deps/byteorder,
	// on a window of a byte array; a slice shorter than 8 panics.
	b.WriteString("/-! ### `byteorder.LEPutUint64` -/\n\n")
	le := func(arr []byte, off, n int, v uint64) {
		after := append([]byte{}, arr...)
		panicked := func() (p bool) {
			defer func() {
				if recover() != nil {
					p = true
				}
			}()
			byteorder.LEPutUint64(after[off:off+n], v)
			return false
		}()
		desc := fmt.Sprintf("LEPutUint64(a[%d:%d], 0x%x), a = %s", off, off+n, v, slBytes(arr))
		if panicked {
			g.emit("byteorder.LEPutUint64", desc+": panics",
				fmt.Sprintf("lePutUint64Panics byteorderProg %s %d %d 0x%x", slBytes(arr), off, n, v))
		} else {
			g.emit("byteorder.LEPutUint64", desc,
				fmt.Sprintf("lePutUint64 byteorderProg %s %d %d 0x%x = some %s", slBytes(arr), off, n, v, slBytes(after)))
		}
	}
	zero8 := make([]byte, 8)
	marked := []byte{0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa}
	le(zero8, 0, 8, 0x0102030405060708)
	le(zero8, 0, 8, 0)
	le(zero8, 0, 8, ^uint64(0))
	le(marked, 1, 8, 0x0102030405060708)
	le(marked, 2, 8, 1)
	le(make([]byte, 16), 0, 16, 0x8000000000000001)
	le(marked, 1, 7, 0x0102030405060708)
	le(make([]byte, 7), 0, 7, 1)
	le(marked, 10, 0, 1)
	b.WriteString("\n")

	if err := os.WriteFile(out, []byte(b.String()), 0644); err != nil {
		t.Fatal(err)
	}
	var cs strings.Builder
	for _, fn := range g.order {
		fmt.Fprintf(&cs, "%s %d\n", fn, g.count[fn])
	}
	if err := os.WriteFile(os.Getenv("KAT_COUNTS"), []byte(cs.String()), 0644); err != nil {
		t.Fatal(err)
	}
}
