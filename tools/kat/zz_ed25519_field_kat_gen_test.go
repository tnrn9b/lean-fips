package field

// Generator for the field half of the edwards25519 known-answer vectors in
// Tests/Ed25519KAT.lean. It lives inside the real
// crypto/internal/fips140/edwards25519/field package, so every expected value
// comes from calling the package's own code, not a copy of it.
// tools/gen-ed25519-kat.sh drops it into GOROOT for one run, builds with the
// `purego` tag (so that the generic files pinned in reference/go1.24.7/ are
// the ones compiled, not the assembly), and removes it afterwards.
//
// An operand is an Element given by its five limbs, set directly (the
// generator is inside the package).

import (
	"fmt"
	"math/rand"
	"os"
	"strings"
	"testing"
)

func edLimbs(e *Element) string {
	return fmt.Sprintf("#v[0x%x, 0x%x, 0x%x, 0x%x, 0x%x]", e.l0, e.l1, e.l2, e.l3, e.l4)
}

func edU64(w uint64) string { return fmt.Sprintf("0x%x", w) }

type fieldGen struct {
	t     *testing.T
	b     *strings.Builder
	ops   []*Element
	wide  []*Element
	count map[string]int
	order []string
}

func (g *fieldGen) emit(fn, comment, prop string) {
	if _, ok := g.count[fn]; !ok {
		g.order = append(g.order, fn)
	}
	g.count[fn]++
	fmt.Fprintf(g.b, "-- %s\n#guard %s\n", comment, prop)
}

// moved refuses a vector whose receiver starts equal to its expected value.
func (g *fieldGen) moved(desc string, got, init *Element) {
	if *got == *init {
		g.t.Fatalf("field: %s: the result equals the receiver's starting value", desc)
	}
}

func edOpName(i int) string   { return fmt.Sprintf("feOp%d", i) }
func edWideName(i int) string { return fmt.Sprintf("feWide%d", i) }

func edClone(e *Element) *Element { c := *e; return &c }

func TestGenEd25519FieldKAT(t *testing.T) {
	out := os.Getenv("KAT_OUT")
	if out == "" {
		t.Skip("KAT_OUT not set")
	}
	rng := rand.New(rand.NewSource(1))
	var b strings.Builder
	g := &fieldGen{t: t, b: &b, count: map[string]int{}}

	m := maskLow51Bits
	g.ops = append(g.ops,
		&Element{0, 0, 0, 0, 0},
		&Element{1, 0, 0, 0, 0},
		&Element{m - 19, m, m, m, m}, // p - 1
		&Element{m, m, m, m, m},      // 2^255 - 1, top limb set
	)
	for i := 0; i < 4; i++ {
		g.ops = append(g.ops, &Element{rng.Uint64() & m, rng.Uint64() & m, rng.Uint64() & m,
			rng.Uint64() & m, rng.Uint64() & m})
	}
	// Limbs wider than 51 bits, as carryPropagate and reduce see them.
	g.wide = append(g.wide,
		&Element{^uint64(0), ^uint64(0), ^uint64(0), ^uint64(0), ^uint64(0)},
		&Element{m - 18, m, m, m, m}, // p itself
	)
	for i := 0; i < 2; i++ {
		g.wide = append(g.wide, &Element{rng.Uint64(), rng.Uint64(), rng.Uint64(), rng.Uint64(), rng.Uint64()})
	}

	descr := func(i int) string {
		switch i {
		case 0:
			return "the field element 0"
		case 1:
			return "the field element 1"
		case 2:
			return "p - 1, p = 2^255 - 19"
		case 3:
			return "every limb 2^51 - 1 (the unreduced 2^255 - 1), top limb set"
		}
		return fmt.Sprintf("pseudo-random 51-bit limbs, math/rand seed 1, draw %d", i-3)
	}
	wideDescr := func(i int) string {
		switch i {
		case 0:
			return "every limb 2^64 - 1"
		case 1:
			return "the limbs of p, unreduced"
		}
		return fmt.Sprintf("pseudo-random 64-bit limbs, math/rand seed 1, draw %d", i+3)
	}

	b.WriteString("/-! ## The field: `Element` -/\n\n")
	for i, e := range g.ops {
		fmt.Fprintf(&b, "/-- Element operand %d: %s. -/\ndef %s : Vector UInt64 5 := %s\n", i, descr(i), edOpName(i), edLimbs(e))
	}
	for i, e := range g.wide {
		fmt.Fprintf(&b, "/-- Wide Element operand %d: %s. -/\ndef %s : Vector UInt64 5 := %s\n", i, wideDescr(i), edWideName(i), edLimbs(e))
	}
	b.WriteString("\n")

	const recvOff = 3
	call := func(method string, recv int, args []int, extra string, want *Element) string {
		as := make([]string, len(args))
		for i, a := range args {
			as[i] = edOpName(a)
		}
		s := fmt.Sprintf("runField \"Element.%s\" %s [%s]", method, edOpName(recv), strings.Join(as, ", "))
		if extra != "" {
			s += " " + extra
		}
		return s + " = some " + edLimbs(want)
	}

	// Two-operand methods: the pairs (i, perm[i]).
	perm := []int{1, 0, 2, 4, 3, 6, 7, 5}
	for k := 0; k < 3; k++ {
		name := "Add"
		if k == 1 {
			name = "Subtract"
		} else if k == 2 {
			name = "Multiply"
		}
		fmt.Fprintf(&b, "/-! ### `Element.%s` -/\n\n", name)
		for i := 0; i < 8; i++ {
			r := (i + recvOff) % 8
			e := edClone(g.ops[r])
			var got *Element
			switch k {
			case 0:
				got = e.Add(g.ops[i], g.ops[perm[i]])
			case 1:
				got = e.Subtract(g.ops[i], g.ops[perm[i]])
			default:
				got = e.Multiply(g.ops[i], g.ops[perm[i]])
			}
			if got != e {
				t.Fatalf("Element.%s did not return its receiver", name)
			}
			desc := fmt.Sprintf("v = operand %d; v.%s(operand %d, operand %d)", r, name, i, perm[i])
			g.moved(desc, e, g.ops[r])
			g.emit(name, desc, call(name, r, []int{i, perm[i]}, "", e))
		}
		b.WriteString("\n")
	}

	// One-operand methods.
	for k := 0; k < 5; k++ {
		name := "Negate"
		switch k {
		case 1:
			name = "Square"
		case 2:
			name = "Invert"
		case 3:
			name = "Pow22523"
		case 4:
			name = "Set"
		}
		fmt.Fprintf(&b, "/-! ### `Element.%s` -/\n\n", name)
		for i := 0; i < 8; i++ {
			r := (i + recvOff) % 8
			e := edClone(g.ops[r])
			var got *Element
			switch k {
			case 0:
				got = e.Negate(g.ops[i])
			case 1:
				got = e.Square(g.ops[i])
			case 2:
				got = e.Invert(g.ops[i])
			case 3:
				got = e.Pow22523(g.ops[i])
			default:
				got = e.Set(g.ops[i])
			}
			if got != e {
				t.Fatalf("Element.%s did not return its receiver", name)
			}
			desc := fmt.Sprintf("v = operand %d; v.%s(operand %d)", r, name, i)
			g.moved(desc, e, g.ops[r])
			g.emit(name, desc, call(name, r, []int{i}, "", e))
		}
		b.WriteString("\n")
	}

	// Zero and One.
	b.WriteString("/-! ### `Element.Zero` and `Element.One` -/\n\n")
	for _, r := range []int{1, 2, 5} {
		e := edClone(g.ops[r])
		e.Zero()
		desc := fmt.Sprintf("v = operand %d; v.Zero()", r)
		g.moved(desc, e, g.ops[r])
		g.emit("Zero", desc, call("Zero", r, nil, "", e))
	}
	for _, r := range []int{0, 2, 5} {
		e := edClone(g.ops[r])
		e.One()
		desc := fmt.Sprintf("v = operand %d; v.One()", r)
		g.moved(desc, e, g.ops[r])
		g.emit("One", desc, call("One", r, nil, "", e))
	}
	b.WriteString("\n")

	// Mult32: y is a Go uint32, so its argument is a `.u32`.
	b.WriteString("/-! ### `Element.Mult32` -/\n\n")
	ys := []uint32{0, 1, 121666, 0xffffffff, rng.Uint32(), rng.Uint32(), rng.Uint32(), rng.Uint32()}
	for i := 0; i < 8; i++ {
		r := (i + recvOff) % 8
		x := (i + 5) % 8
		e := edClone(g.ops[r])
		e.Mult32(g.ops[x], ys[i])
		desc := fmt.Sprintf("v = operand %d; v.Mult32(operand %d, %d)", r, x, ys[i])
		g.moved(desc, e, g.ops[r])
		g.emit("Mult32", desc, call("Mult32", r, []int{x}, fmt.Sprintf("[.u32 %d]", ys[i]), e))
	}
	b.WriteString("\n")

	// Select: four vectors with cond = 1 and four with cond = 0. `cond` is a
	// Go `int`, so its argument is an `.i64`.
	b.WriteString("/-! ### `Element.Select`, both values of `cond` -/\n\n")
	for i := 0; i < 8; i++ {
		r := (i + recvOff) % 8
		a, bb, cond := i, (i+1)%8, i%2
		e := edClone(g.ops[r])
		e.Select(g.ops[a], g.ops[bb], cond)
		desc := fmt.Sprintf("v = operand %d; v.Select(operand %d, operand %d, %d)", r, a, bb, cond)
		g.moved(desc, e, g.ops[r])
		g.emit("Select", desc, call("Select", r, []int{a, bb}, fmt.Sprintf("[.i64 %d]", cond), e))
	}
	b.WriteString("\n")

	// Swap returns nothing and writes both operands: both are read back.
	b.WriteString("/-! ### `Element.Swap`, both values of `cond`\n\n" +
		"  Swap returns nothing; both operands are read back. With `cond = 0`\n" +
		"  Swap leaves both unchanged, by its specification, so those vectors are\n" +
		"  the one exception to the rule that a receiver starts away from its\n" +
		"  expected value. -/\n\n")
	for i := 0; i < 6; i++ {
		x, y, cond := i+2, (i+5)%8, (i+1)%2
		v, u := edClone(g.ops[x]), edClone(g.ops[y])
		v.Swap(u, cond)
		desc := fmt.Sprintf("v = operand %d, u = operand %d; v.Swap(u, %d)", x, y, cond)
		if cond == 1 {
			g.moved(desc, v, g.ops[x])
			g.moved(desc, u, g.ops[y])
		}
		g.emit("Swap", desc, fmt.Sprintf("runFieldVoid \"Element.Swap\" [%s, %s] [.i64 %d] = some [%s, %s]",
			edOpName(x), edOpName(y), cond, edLimbs(v), edLimbs(u)))
	}
	b.WriteString("\n")

	// carryPropagate and reduce act on the receiver alone: it starts as a
	// wide operand, which they change.
	b.WriteString("/-! ### `Element.carryPropagate`, `Element.carryPropagateGeneric` and `Element.reduce`\n\n" +
		"  These act on the receiver alone, which starts as a wide operand (or,\n" +
		"  for `reduce`, as operand 3, the unreduced 2^255 - 1). -/\n\n")
	for k := 0; k < 3; k++ {
		name := "carryPropagate"
		if k == 1 {
			name = "carryPropagateGeneric"
		} else if k == 2 {
			name = "reduce"
		}
		recvs := []*Element{g.wide[0], g.wide[2], g.wide[3]}
		names := []string{edWideName(0), edWideName(2), edWideName(3)}
		if k == 2 {
			recvs = []*Element{g.wide[0], g.wide[1], g.wide[2], g.ops[3]}
			names = []string{edWideName(0), edWideName(1), edWideName(2), edOpName(3)}
		}
		for j, w := range recvs {
			e := edClone(w)
			var got *Element
			switch k {
			case 0:
				got = e.carryPropagate()
			case 1:
				got = e.carryPropagateGeneric()
			default:
				got = e.reduce()
			}
			if got != e {
				t.Fatalf("Element.%s did not return its receiver", name)
			}
			desc := fmt.Sprintf("v = %s; v.%s()", names[j], name)
			g.moved(desc, e, w)
			g.emit(name, desc, fmt.Sprintf("runField \"Element.%s\" %s [] = some %s", name, names[j], edLimbs(e)))
		}
	}
	b.WriteString("\n")

	// Aliased calls: the receiver is also an operand.
	b.WriteString("/-! ### Aliased calls: the receiver is also an operand -/\n\n")
	aliased := func(fn, desc, refs string, vals []int, want *Element, init *Element) {
		g.moved(desc, want, init)
		ns := make([]string, len(vals))
		for i, v := range vals {
			ns[i] = edOpName(v)
		}
		g.emit(fn, desc, fmt.Sprintf("runFieldAt \"Element.%s\" [%s] %s = some %s", fn, strings.Join(ns, ", "), refs, edLimbs(want)))
	}
	for _, i := range []int{3, 5} {
		e := edClone(g.ops[i])
		e.Multiply(e, e)
		aliased("Multiply", fmt.Sprintf("v = operand %d; v.Multiply(v, v)", i), "[0, 0, 0]", []int{i}, e, g.ops[i])
	}
	for _, i := range []int{3, 6} {
		e := edClone(g.ops[i])
		e.Square(e)
		aliased("Square", fmt.Sprintf("v = operand %d; v.Square(v)", i), "[0, 0]", []int{i}, e, g.ops[i])
	}
	for _, pr := range [][2]int{{2, 4}, {6, 3}} {
		e := edClone(g.ops[pr[0]])
		e.Add(e, g.ops[pr[1]])
		aliased("Add", fmt.Sprintf("v = operand %d; v.Add(v, operand %d)", pr[0], pr[1]), "[0, 0, 1]", []int{pr[0], pr[1]}, e, g.ops[pr[0]])
	}
	for _, pr := range [][2]int{{4, 7}, {7, 1}} {
		e := edClone(g.ops[pr[0]])
		e.Subtract(e, g.ops[pr[1]])
		aliased("Subtract", fmt.Sprintf("v = operand %d; v.Subtract(v, operand %d)", pr[0], pr[1]), "[0, 0, 1]", []int{pr[0], pr[1]}, e, g.ops[pr[0]])
		e = edClone(g.ops[pr[0]])
		e.Subtract(g.ops[pr[1]], e)
		aliased("Subtract", fmt.Sprintf("v = operand %d; v.Subtract(operand %d, v)", pr[0], pr[1]), "[0, 1, 0]", []int{pr[0], pr[1]}, e, g.ops[pr[0]])
	}
	for _, i := range []int{1, 5} {
		e := edClone(g.ops[i])
		e.Negate(e)
		aliased("Negate", fmt.Sprintf("v = operand %d; v.Negate(v)", i), "[0, 0]", []int{i}, e, g.ops[i])
	}
	{
		e := edClone(g.ops[6])
		e.Invert(e)
		aliased("Invert", "v = operand 6; v.Invert(v)", "[0, 0]", []int{6}, e, g.ops[6])
	}
	b.WriteString("\n")

	// Global sharing: Negate reads feZero. Two Negates in one run, into two
	// receivers, from the same operand.
	b.WriteString("/-! ### Package variables are shared and left unchanged\n\n" +
		"  `Negate` reads `feZero` (it is `v.Subtract(feZero, a)`). Two calls in\n" +
		"  one run, through `negateTwice`, give Go's answer both times, and\n" +
		"  `feZero` and `feOne` hold 0 and 1 after them. -/\n\n")
	for _, tr := range [][3]int{{2, 3, 4}, {0, 5, 7}} {
		r1, r2 := edClone(g.ops[tr[0]]), edClone(g.ops[tr[1]])
		r1.Negate(g.ops[tr[2]])
		r2.Negate(g.ops[tr[2]])
		desc := fmt.Sprintf("r1 = operand %d, r2 = operand %d; r1.Negate(operand %d); r2.Negate(operand %d)", tr[0], tr[1], tr[2], tr[2])
		g.moved(desc, r1, g.ops[tr[0]])
		g.moved(desc, r2, g.ops[tr[1]])
		if *r1 != *r2 || *feZero != (Element{}) || *feOne != (Element{1, 0, 0, 0, 0}) {
			t.Fatalf("field: %s: Negate is not repeatable", desc)
		}
		g.emit("Negate (twice in one run)", desc, fmt.Sprintf("runNegateTwice %s %s %s = some (%s, %s, %s, %s)",
			edOpName(tr[0]), edOpName(tr[1]), edOpName(tr[2]), edLimbs(r1), edLimbs(r2), edLimbs(feZero), edLimbs(feOne)))
	}
	b.WriteString("\n")

	// Plain functions.
	b.WriteString("/-! ### Plain functions: `feMul`, `feSquare`, `feMulGeneric`, `feSquareGeneric`\n\n" +
		"  Each takes pointers to its output and inputs and returns nothing. -/\n\n")
	for _, tr := range [][3]int{{0, 4, 5}, {2, 3, 3}, {1, 6, 7}} {
		for k := 0; k < 2; k++ {
			name := "feMul"
			if k == 1 {
				name = "feMulGeneric"
			}
			v := edClone(g.ops[tr[0]])
			if k == 0 {
				feMul(v, g.ops[tr[1]], g.ops[tr[2]])
			} else {
				feMulGeneric(v, g.ops[tr[1]], g.ops[tr[2]])
			}
			desc := fmt.Sprintf("%s(v, x, y) with v = operand %d, x = operand %d, y = operand %d", name, tr[0], tr[1], tr[2])
			g.moved(desc, v, g.ops[tr[0]])
			g.emit(name, desc, fmt.Sprintf("runFieldVoid \"%s\" [%s, %s, %s] = some [%s, %s, %s]", name,
				edOpName(tr[0]), edOpName(tr[1]), edOpName(tr[2]), edLimbs(v), edLimbs(g.ops[tr[1]]), edLimbs(g.ops[tr[2]])))
		}
	}
	for _, pr := range [][2]int{{0, 4}, {2, 3}, {1, 7}} {
		for k := 0; k < 2; k++ {
			name := "feSquare"
			if k == 1 {
				name = "feSquareGeneric"
			}
			v := edClone(g.ops[pr[0]])
			if k == 0 {
				feSquare(v, g.ops[pr[1]])
			} else {
				feSquareGeneric(v, g.ops[pr[1]])
			}
			desc := fmt.Sprintf("%s(v, x) with v = operand %d, x = operand %d", name, pr[0], pr[1])
			g.moved(desc, v, g.ops[pr[0]])
			g.emit(name, desc, fmt.Sprintf("runFieldVoid \"%s\" [%s, %s] = some [%s, %s]", name,
				edOpName(pr[0]), edOpName(pr[1]), edLimbs(v), edLimbs(g.ops[pr[1]])))
		}
	}
	b.WriteString("\n")

	b.WriteString("/-! ### Value functions: `mask64Bits`, `mul51`, `mul64`, `addMul64`, `shiftRightBy51`\n\n" +
		"  `mul51` has two named results, which the translation returns as one\n" +
		"  struct with a field per result, `%r0` and `%r1`. -/\n\n")
	for _, c := range []int{0, 1} {
		g.emit("mask64Bits", fmt.Sprintf("mask64Bits(%d)", c),
			fmt.Sprintf("runFieldFn \"mask64Bits\" [.i64 %d] = some (.u64 %s)", c, edU64(mask64Bits(c))))
	}
	for i := 0; i < 4; i++ {
		a, bb := rng.Uint64(), rng.Uint32()
		if i == 0 {
			a, bb = ^uint64(0), ^uint32(0)
		}
		lo, hi := mul51(a, bb)
		g.emit("mul51", fmt.Sprintf("mul51(%s, %d)", edU64(a), bb),
			fmt.Sprintf("runFieldFn \"mul51\" [.u64 %s, .u32 %d] = some (.strct [(\"%%r0\", .u64 %s), (\"%%r1\", .u64 %s)])",
				edU64(a), bb, edU64(lo), edU64(hi)))
	}
	for i := 0; i < 4; i++ {
		a, bb := rng.Uint64(), rng.Uint64()
		if i == 0 {
			a, bb = ^uint64(0), ^uint64(0)
		}
		r := mul64(a, bb)
		g.emit("mul64", fmt.Sprintf("mul64(%s, %s)", edU64(a), edU64(bb)),
			fmt.Sprintf("runFieldFn \"mul64\" [.u64 %s, .u64 %s] = some (u128 %s %s)", edU64(a), edU64(bb), edU64(r.lo), edU64(r.hi)))
	}
	for i := 0; i < 4; i++ {
		v := uint128{rng.Uint64(), rng.Uint64()}
		a, bb := rng.Uint64(), rng.Uint64()
		if i == 0 {
			v, a, bb = uint128{^uint64(0), ^uint64(0) >> 1}, ^uint64(0), ^uint64(0)>>1
		}
		r := addMul64(v, a, bb)
		g.emit("addMul64", fmt.Sprintf("addMul64({%s, %s}, %s, %s)", edU64(v.lo), edU64(v.hi), edU64(a), edU64(bb)),
			fmt.Sprintf("runFieldFn \"addMul64\" [u128 %s %s, .u64 %s, .u64 %s] = some (u128 %s %s)",
				edU64(v.lo), edU64(v.hi), edU64(a), edU64(bb), edU64(r.lo), edU64(r.hi)))
	}
	for i := 0; i < 4; i++ {
		v := uint128{rng.Uint64(), rng.Uint64() >> 13}
		if i == 0 {
			v = uint128{^uint64(0), ^uint64(0) >> 13}
		}
		g.emit("shiftRightBy51", fmt.Sprintf("shiftRightBy51({%s, %s})", edU64(v.lo), edU64(v.hi)),
			fmt.Sprintf("runFieldFn \"shiftRightBy51\" [u128 %s %s] = some (.u64 %s)", edU64(v.lo), edU64(v.hi), edU64(shiftRightBy51(v))))
	}
	b.WriteString("\n")

	var counts strings.Builder
	total := 0
	for _, fn := range g.order {
		fmt.Fprintf(&counts, "%s %d\n", fn, g.count[fn])
		total += g.count[fn]
	}
	if err := os.WriteFile(out, []byte(b.String()), 0644); err != nil {
		t.Fatal(err)
	}
	if c := os.Getenv("KAT_COUNTS"); c != "" {
		if err := os.WriteFile(c, []byte(counts.String()), 0644); err != nil {
			t.Fatal(err)
		}
	}
	t.Logf("wrote %s: %d field vectors", out, total)
}
