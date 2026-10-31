package edwards25519

// Generator for the scalar half of the edwards25519 known-answer vectors in
// Tests/Ed25519KAT.lean. It lives inside the real
// crypto/internal/fips140/edwards25519 package, so every expected value comes
// from calling the package's own code, not a copy of it.
// tools/gen-ed25519-kat.sh drops it into GOROOT for one run and removes it
// afterwards.
//
// An operand is a Scalar, given as the Montgomery limbs Go holds in its `s`
// field after it is set up through SetCanonicalBytes (or, for the operand
// with the top limb set, with its limbs set directly).

import (
	"fmt"
	"math/big"
	"math/rand"
	"os"
	"strings"
	"testing"
)

func edSLimbs(v []uint64) string {
	p := make([]string, len(v))
	for i, w := range v {
		p[i] = fmt.Sprintf("0x%x", w)
	}
	return "#v[" + strings.Join(p, ", ") + "]"
}

func edSList(v []uint64) string {
	p := make([]string, len(v))
	for i, w := range v {
		p[i] = fmt.Sprintf("0x%x", w)
	}
	return "[" + strings.Join(p, ", ") + "]"
}

func edSBytes(v []byte) string {
	p := make([]string, len(v))
	for i, w := range v {
		p[i] = fmt.Sprint(w)
	}
	return "[" + strings.Join(p, ", ") + "]"
}

func edSOp(i int) string { return fmt.Sprintf("scOp%d", i) }

func edSLit(s *Scalar) string { return edSLimbs(s.s[:]) }

func edSClone(s *Scalar) *Scalar { c := *s; return &c }

type scalarGen struct {
	t     *testing.T
	b     *strings.Builder
	count map[string]int
	order []string
}

func (g *scalarGen) emit(fn, comment, prop string) {
	if _, ok := g.count[fn]; !ok {
		g.order = append(g.order, fn)
	}
	g.count[fn]++
	fmt.Fprintf(g.b, "-- %s\n#guard %s\n", comment, prop)
}

func (g *scalarGen) moved(desc string, got, init *Scalar) {
	if *got == *init {
		g.t.Fatalf("scalar: %s: the result equals the receiver's starting value", desc)
	}
}

func (g *scalarGen) differs(desc, init, want string) {
	if init == want {
		g.t.Fatalf("scalar: %s: the output starts equal to its expected value", desc)
	}
}

func TestGenEd25519ScalarKAT(t *testing.T) {
	out := os.Getenv("KAT_OUT")
	if out == "" {
		t.Skip("KAT_OUT not set")
	}
	rng := rand.New(rand.NewSource(1))
	var b strings.Builder
	g := &scalarGen{t: t, b: &b, count: map[string]int{}}

	l, _ := new(big.Int).SetString("1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed", 16)
	fromValue := func(v *big.Int) *Scalar {
		be := v.FillBytes(make([]byte, 32))
		le := make([]byte, 32)
		for i := range be {
			le[i] = be[31-i]
		}
		s, err := new(Scalar).SetCanonicalBytes(le)
		if err != nil {
			t.Fatalf("SetCanonicalBytes(%x): %v", v, err)
		}
		return s
	}
	limbsOf := func(v *big.Int) [4]uint64 {
		var w [4]uint64
		x := new(big.Int).Set(v)
		mask := new(big.Int).SetUint64(^uint64(0))
		for i := 0; i < 4; i++ {
			w[i] = new(big.Int).And(x, mask).Uint64()
			x.Rsh(x, 64)
		}
		return w
	}
	ops := []*Scalar{
		fromValue(big.NewInt(0)),
		fromValue(big.NewInt(1)),
		fromValue(new(big.Int).Sub(l, big.NewInt(1))),
	}
	top := new(Scalar)
	top.s = fiatScalarMontgomeryDomainFieldElement(limbsOf(new(big.Int).Sub(l, big.NewInt(0x1234))))
	ops = append(ops, top)
	for i := 0; i < 4; i++ {
		buf := make([]byte, 32)
		rng.Read(buf)
		v := new(big.Int).SetBytes(buf)
		ops = append(ops, fromValue(v.Mod(v, l)))
	}
	descr := func(i int) string {
		switch i {
		case 0:
			return "the scalar 0"
		case 1:
			return "the scalar 1 (limbs R mod l)"
		case 2:
			return "l - 1"
		case 3:
			return "the limbs l - 0x1234, top limb set"
		}
		return fmt.Sprintf("pseudo-random, math/rand seed 1, draw %d", i-3)
	}

	b.WriteString("/-! ## The scalar: `Scalar` -/\n\n")
	for i, s := range ops {
		fmt.Fprintf(&b, "/-- Scalar operand %d: %s. -/\ndef %s : Vector UInt64 4 := %s\n", i, descr(i), edSOp(i), edSLit(s))
	}
	b.WriteString("\n")

	const recvOff = 3
	call := func(method string, recv int, args []int, want *Scalar) string {
		as := make([]string, len(args))
		for i, a := range args {
			as[i] = edSOp(a)
		}
		return fmt.Sprintf("runScalar \"Scalar.%s\" %s [%s] = some %s", method, edSOp(recv), strings.Join(as, ", "), edSLit(want))
	}

	perm := []int{1, 0, 2, 4, 3, 6, 7, 5}
	for k := 0; k < 3; k++ {
		name := "Add"
		if k == 1 {
			name = "Subtract"
		} else if k == 2 {
			name = "Multiply"
		}
		fmt.Fprintf(&b, "/-! ### `Scalar.%s` -/\n\n", name)
		for i := 0; i < 8; i++ {
			r := (i + recvOff) % 8
			s := edSClone(ops[r])
			var got *Scalar
			switch k {
			case 0:
				got = s.Add(ops[i], ops[perm[i]])
			case 1:
				got = s.Subtract(ops[i], ops[perm[i]])
			default:
				got = s.Multiply(ops[i], ops[perm[i]])
			}
			if got != s {
				t.Fatalf("Scalar.%s did not return its receiver", name)
			}
			desc := fmt.Sprintf("s = operand %d; s.%s(operand %d, operand %d)", r, name, i, perm[i])
			g.moved(desc, s, ops[r])
			g.emit(name, desc, call(name, r, []int{i, perm[i]}, s))
		}
		b.WriteString("\n")
	}

	for k := 0; k < 2; k++ {
		name := "Negate"
		if k == 1 {
			name = "Set"
		}
		fmt.Fprintf(&b, "/-! ### `Scalar.%s` -/\n\n", name)
		for i := 0; i < 8; i++ {
			r := (i + recvOff) % 8
			s := edSClone(ops[r])
			var got *Scalar
			if k == 0 {
				got = s.Negate(ops[i])
			} else {
				got = s.Set(ops[i])
			}
			if got != s {
				t.Fatalf("Scalar.%s did not return its receiver", name)
			}
			desc := fmt.Sprintf("s = operand %d; s.%s(operand %d)", r, name, i)
			g.moved(desc, s, ops[r])
			g.emit(name, desc, call(name, r, []int{i}, s))
		}
		b.WriteString("\n")
	}

	b.WriteString("/-! ### `Scalar.MultiplyAdd` -/\n\n")
	for i := 0; i < 8; i++ {
		r := (i + recvOff) % 8
		x, y, z := i, perm[i], (i+5)%8
		s := edSClone(ops[r])
		if got := s.MultiplyAdd(ops[x], ops[y], ops[z]); got != s {
			t.Fatalf("Scalar.MultiplyAdd did not return its receiver")
		}
		desc := fmt.Sprintf("s = operand %d; s.MultiplyAdd(operand %d, operand %d, operand %d)", r, x, y, z)
		g.moved(desc, s, ops[r])
		g.emit("MultiplyAdd", desc, call("MultiplyAdd", r, []int{x, y, z}, s))
	}
	b.WriteString("\n")

	// Equal returns a Go `int`, an `.i64`.
	b.WriteString("/-! ### `Scalar.Equal`: four equal pairs (in separate variables) and four unequal -/\n\n")
	for i := 0; i < 8; i++ {
		x, y := i, i
		if i%2 == 1 {
			y = perm[i]
			if y == x {
				y = (x + 1) % 8
			}
		}
		want := ops[x].Equal(ops[y])
		g.emit("Equal", fmt.Sprintf("operand %d .Equal(operand %d)", x, y),
			fmt.Sprintf("runScalarEqual %s %s = some (.i64 %d)", edSOp(x), edSOp(y), want))
	}
	b.WriteString("\n")

	b.WriteString("/-! ### `NewScalar`: a pointer to a new zero Scalar -/\n\n")
	{
		s := NewScalar()
		g.emit("NewScalar", "NewScalar()", fmt.Sprintf("runNewScalar = some (scalarValue %s)", edSLit(s)))
	}
	b.WriteString("\n")

	b.WriteString("/-! ### Aliased calls: the receiver is also an operand -/\n\n")
	aliased := func(fn, desc, refs string, vals []int, want, init *Scalar) {
		g.moved(desc, want, init)
		ns := make([]string, len(vals))
		for i, v := range vals {
			ns[i] = edSOp(v)
		}
		g.emit(fn, desc, fmt.Sprintf("runScalarAt \"Scalar.%s\" [%s] %s = some %s", fn, strings.Join(ns, ", "), refs, edSLit(want)))
	}
	for _, pr := range [][2]int{{2, 4}, {6, 3}} {
		s := edSClone(ops[pr[0]])
		s.Add(s, ops[pr[1]])
		aliased("Add", fmt.Sprintf("s = operand %d; s.Add(s, operand %d)", pr[0], pr[1]), "[0, 0, 1]", []int{pr[0], pr[1]}, s, ops[pr[0]])
	}
	for _, i := range []int{3, 5} {
		s := edSClone(ops[i])
		s.Multiply(s, s)
		aliased("Multiply", fmt.Sprintf("s = operand %d; s.Multiply(s, s)", i), "[0, 0, 0]", []int{i}, s, ops[i])
	}
	for _, i := range []int{4, 7} {
		s := edSClone(ops[i])
		s.Negate(s)
		aliased("Negate", fmt.Sprintf("s = operand %d; s.Negate(s)", i), "[0, 0]", []int{i}, s, ops[i])
	}
	for _, i := range []int{3, 6} {
		s := edSClone(ops[i])
		s.MultiplyAdd(s, s, s)
		aliased("MultiplyAdd", fmt.Sprintf("s = operand %d; s.MultiplyAdd(s, s, s)", i), "[0, 0, 0, 0]", []int{i}, s, ops[i])
	}
	for _, tr := range [][3]int{{4, 5, 6}, {7, 2, 3}} {
		s := edSClone(ops[tr[0]])
		s.MultiplyAdd(ops[tr[1]], ops[tr[2]], s)
		aliased("MultiplyAdd", fmt.Sprintf("s = operand %d; s.MultiplyAdd(operand %d, operand %d, s)", tr[0], tr[1], tr[2]),
			"[0, 1, 2, 0]", []int{tr[0], tr[1], tr[2]}, s, ops[tr[0]])
	}
	b.WriteString("\n")

	// The fiat functions, called directly.
	mont := func(i int) []uint64 { return append([]uint64(nil), ops[i].s[:]...) }
	lim := func(i int) string { return edSList(mont(i)) }
	b.WriteString("/-! ### The fiat functions of scalar_fiat.go, called directly -/\n\n")
	for i, c := range []uint64{0, 1, 0, 1} {
		a, bb := rng.Uint64(), rng.Uint64()
		init := rng.Uint64()
		var o uint64 = init
		fiatScalarCmovznzU64(&o, fiatScalarUint1(c), a, bb)
		desc := fmt.Sprintf("fiatScalarCmovznzU64(&o, %d, a, b), vector %d", c, i)
		g.differs(desc, fmt.Sprint(init), fmt.Sprint(o))
		g.emit("fiatScalarCmovznzU64", desc, fmt.Sprintf("runFiat \"fiatScalarCmovznzU64\" (.u64 0x%x) [.inr (.u64 %d), .inr (.u64 0x%x), .inr (.u64 0x%x)] = some (.u64 0x%x)",
			init, c, a, bb, o))
	}
	for k := 0; k < 3; k++ {
		name := "fiatScalarMul"
		if k == 1 {
			name = "fiatScalarAdd"
		} else if k == 2 {
			name = "fiatScalarSub"
		}
		for _, i := range []int{2, 3, 5} {
			j, r := perm[i], (i+recvOff)%8
			var o, x, y fiatScalarMontgomeryDomainFieldElement
			copy(o[:], mont(r))
			copy(x[:], mont(i))
			copy(y[:], mont(j))
			switch k {
			case 0:
				fiatScalarMul(&o, &x, &y)
			case 1:
				fiatScalarAdd(&o, &x, &y)
			default:
				fiatScalarSub(&o, &x, &y)
			}
			desc := fmt.Sprintf("%s(&o, &x, &y) with o = operand %d, x = operand %d, y = operand %d", name, r, i, j)
			g.differs(desc, lim(r), edSList(o[:]))
			g.emit(name, desc, fmt.Sprintf("runFiatLimbs \"%s\" %s [.inl (u64Arr %s), .inl (u64Arr %s)] = some %s",
				name, lim(r), lim(i), lim(j), edSList(o[:])))
		}
	}
	for _, i := range []int{1, 3, 6} {
		r := (i + recvOff) % 8
		var o, x fiatScalarMontgomeryDomainFieldElement
		copy(o[:], mont(r))
		copy(x[:], mont(i))
		fiatScalarOpp(&o, &x)
		desc := fmt.Sprintf("fiatScalarOpp(&o, &x) with o = operand %d, x = operand %d", r, i)
		g.differs(desc, lim(r), edSList(o[:]))
		g.emit("fiatScalarOpp", desc, fmt.Sprintf("runFiatLimbs \"fiatScalarOpp\" %s [.inl (u64Arr %s)] = some %s",
			lim(r), lim(i), edSList(o[:])))
	}
	for _, i := range []int{0, 1, 3, 6} {
		init := uint64(0x5555) + uint64(i)
		var o uint64 = init
		var x [4]uint64
		copy(x[:], mont(i))
		fiatScalarNonzero(&o, &x)
		desc := fmt.Sprintf("fiatScalarNonzero(&o, &x) with x = operand %d", i)
		g.differs(desc, fmt.Sprint(init), fmt.Sprint(o))
		g.emit("fiatScalarNonzero", desc, fmt.Sprintf("runFiat \"fiatScalarNonzero\" (.u64 0x%x) [.inl (u64Arr %s)] = some (.u64 0x%x)",
			init, lim(i), o))
	}
	fromMont := func(init, x []uint64) []uint64 {
		var o fiatScalarNonMontgomeryDomainFieldElement
		var a fiatScalarMontgomeryDomainFieldElement
		copy(o[:], init)
		copy(a[:], x)
		fiatScalarFromMontgomery(&o, &a)
		return o[:]
	}
	toMont := func(init, x []uint64) []uint64 {
		var o fiatScalarMontgomeryDomainFieldElement
		var a fiatScalarNonMontgomeryDomainFieldElement
		copy(o[:], init)
		copy(a[:], x)
		fiatScalarToMontgomery(&o, &a)
		return o[:]
	}
	toBytes := func(init []byte, x []uint64) []byte {
		var o [32]uint8
		var a [4]uint64
		copy(o[:], init)
		copy(a[:], x)
		fiatScalarToBytes(&o, &a)
		return o[:]
	}
	fromBytes := func(init []uint64, x []byte) []uint64 {
		var o [4]uint64
		var a [32]uint8
		copy(o[:], init)
		copy(a[:], x)
		fiatScalarFromBytes(&o, &a)
		return o[:]
	}
	zeroL := make([]uint64, 4)
	zeroB := make([]byte, 32)
	canon := func(i int) []uint64 { return fromMont(zeroL, mont(i)) }
	enc := func(i int) []byte { return toBytes(zeroB, canon(i)) }
	for _, j := range []int{1, 2, 4, 5} {
		init, x := mont((j+2)%8), mont(j)
		want := fromMont(init, x)
		desc := fmt.Sprintf("fiatScalarFromMontgomery(&o, &x) with x = operand %d, o = operand %d", j, (j+2)%8)
		g.differs(desc, edSList(init), edSList(want))
		g.emit("fiatScalarFromMontgomery", desc, fmt.Sprintf("runFiatLimbs \"fiatScalarFromMontgomery\" %s [.inl (u64Arr %s)] = some %s",
			edSList(init), edSList(x), edSList(want)))
	}
	for _, j := range []int{1, 2, 4, 6} {
		init, x := mont((j+2)%8), canon(j)
		want := toMont(init, x)
		desc := fmt.Sprintf("fiatScalarToMontgomery(&o, &x) with x the value of operand %d, o = operand %d", j, (j+2)%8)
		g.differs(desc, edSList(init), edSList(want))
		g.emit("fiatScalarToMontgomery", desc, fmt.Sprintf("runFiatLimbs \"fiatScalarToMontgomery\" %s [.inl (u64Arr %s)] = some %s",
			edSList(init), edSList(x), edSList(want)))
	}
	for _, j := range []int{2, 4, 5, 7} {
		init, x := enc((j+1)%8), canon(j)
		want := toBytes(init, x)
		desc := fmt.Sprintf("fiatScalarToBytes(&o, &x) with x the value of operand %d, o the bytes of operand %d", j, (j+1)%8)
		g.differs(desc, edSBytes(init), edSBytes(want))
		g.emit("fiatScalarToBytes", desc, fmt.Sprintf("runFiatBytes \"fiatScalarToBytes\" %s [.inl (u64Arr %s)] = some %s",
			edSBytes(init), edSList(x), edSBytes(want)))
	}
	for _, j := range []int{1, 2, 4, 6} {
		init, x := canon((j+1)%8), enc(j)
		want := fromBytes(init, x)
		desc := fmt.Sprintf("fiatScalarFromBytes(&o, &x) with x the bytes of operand %d, o the value of operand %d", j, (j+1)%8)
		g.differs(desc, edSList(init), edSList(want))
		g.emit("fiatScalarFromBytes", desc, fmt.Sprintf("runFiatLimbs \"fiatScalarFromBytes\" %s [.inl (u8Arr %s)] = some %s",
			edSList(init), edSBytes(x), edSList(want)))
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
	t.Logf("wrote %s: %d scalar vectors", out, total)
}
