package fiat

// Generator for the fiat known-answer vectors in Tests/FiatKAT.lean. It lives
// inside the real crypto/internal/fips140/nistec/fiat package, so every
// expected value comes from calling the exported Element methods of the
// actual stdlib code, not from a copy of it. tools/gen-fiat-kat.sh drops it
// into GOROOT for one run and removes it afterwards.
//
// The operands are field elements in Montgomery form: what is emitted for an
// operand is the limbs Go holds in its `x` field after setting it up through
// the exported API (SetBytes, or One for R mod p).

import (
	"fmt"
	"math/big"
	"math/rand"
	"os"
	"runtime"
	"strings"
	"testing"
)

// fieldElement is the exported API of the four Element types that the
// generator uses.
type fieldElement[T any] interface {
	*T
	One() *T
	Set(*T) *T
	SetBytes([]byte) (*T, error)
	Bytes() []byte
	Add(*T, *T) *T
	Sub(*T, *T) *T
	Mul(*T, *T) *T
	Square(*T) *T
	Select(*T, *T, int) *T
}

// curveGen holds what the generator needs about one curve.
type curveGen[T any, P fieldElement[T]] struct {
	name    string // "p256"
	typ     string // "P256Element"
	limbs   int
	byteLen int
	p       *big.Int
	x       func(P) []uint64 // the receiver's Montgomery limbs
	raw     rawFns
}

// rawFns calls the curve's unexported fiat functions on plain slices: each
// copies `init` into the output array, so the output starts at a chosen
// value, makes the call, and returns the output.
type rawFns struct {
	setOne    func(init []uint64) []uint64
	fromMont  func(init, x []uint64) []uint64
	toMont    func(init, x []uint64) []uint64
	toBytes   func(init []byte, x []uint64) []byte
	fromBytes func(init []uint64, x []byte) []uint64
}

// Built by a constructor, not as a composite literal of funcs, which the
// linker refuses in a FIPS module package (a static table with relocations).
//
//go:noinline
func newRawFns(setOne func([]uint64) []uint64, fromMont, toMont func([]uint64, []uint64) []uint64,
	toBytes func([]byte, []uint64) []byte, fromBytes func([]uint64, []byte) []uint64) rawFns {
	return rawFns{setOne: setOne, fromMont: fromMont, toMont: toMont, toBytes: toBytes, fromBytes: fromBytes}
}

func p224Raw() rawFns {
	return newRawFns(
		func(init []uint64) []uint64 {
			var o p224MontgomeryDomainFieldElement
			copy(o[:], init)
			p224SetOne(&o)
			return o[:]
		},
		func(init, x []uint64) []uint64 {
			var o p224NonMontgomeryDomainFieldElement
			var a p224MontgomeryDomainFieldElement
			copy(o[:], init)
			copy(a[:], x)
			p224FromMontgomery(&o, &a)
			return o[:]
		},
		func(init, x []uint64) []uint64 {
			var o p224MontgomeryDomainFieldElement
			var a p224NonMontgomeryDomainFieldElement
			copy(o[:], init)
			copy(a[:], x)
			p224ToMontgomery(&o, &a)
			return o[:]
		},
		func(init []byte, x []uint64) []byte {
			var o [28]uint8
			var a [4]uint64
			copy(o[:], init)
			copy(a[:], x)
			p224ToBytes(&o, &a)
			return o[:]
		},
		func(init []uint64, x []byte) []uint64 {
			var o [4]uint64
			var a [28]uint8
			copy(o[:], init)
			copy(a[:], x)
			p224FromBytes(&o, &a)
			return o[:]
		})
}

func p256Raw() rawFns {
	return newRawFns(
		func(init []uint64) []uint64 {
			var o p256MontgomeryDomainFieldElement
			copy(o[:], init)
			p256SetOne(&o)
			return o[:]
		},
		func(init, x []uint64) []uint64 {
			var o p256NonMontgomeryDomainFieldElement
			var a p256MontgomeryDomainFieldElement
			copy(o[:], init)
			copy(a[:], x)
			p256FromMontgomery(&o, &a)
			return o[:]
		},
		func(init, x []uint64) []uint64 {
			var o p256MontgomeryDomainFieldElement
			var a p256NonMontgomeryDomainFieldElement
			copy(o[:], init)
			copy(a[:], x)
			p256ToMontgomery(&o, &a)
			return o[:]
		},
		func(init []byte, x []uint64) []byte {
			var o [32]uint8
			var a [4]uint64
			copy(o[:], init)
			copy(a[:], x)
			p256ToBytes(&o, &a)
			return o[:]
		},
		func(init []uint64, x []byte) []uint64 {
			var o [4]uint64
			var a [32]uint8
			copy(o[:], init)
			copy(a[:], x)
			p256FromBytes(&o, &a)
			return o[:]
		})
}

func p384Raw() rawFns {
	return newRawFns(
		func(init []uint64) []uint64 {
			var o p384MontgomeryDomainFieldElement
			copy(o[:], init)
			p384SetOne(&o)
			return o[:]
		},
		func(init, x []uint64) []uint64 {
			var o p384NonMontgomeryDomainFieldElement
			var a p384MontgomeryDomainFieldElement
			copy(o[:], init)
			copy(a[:], x)
			p384FromMontgomery(&o, &a)
			return o[:]
		},
		func(init, x []uint64) []uint64 {
			var o p384MontgomeryDomainFieldElement
			var a p384NonMontgomeryDomainFieldElement
			copy(o[:], init)
			copy(a[:], x)
			p384ToMontgomery(&o, &a)
			return o[:]
		},
		func(init []byte, x []uint64) []byte {
			var o [48]uint8
			var a [6]uint64
			copy(o[:], init)
			copy(a[:], x)
			p384ToBytes(&o, &a)
			return o[:]
		},
		func(init []uint64, x []byte) []uint64 {
			var o [6]uint64
			var a [48]uint8
			copy(o[:], init)
			copy(a[:], x)
			p384FromBytes(&o, &a)
			return o[:]
		})
}

func p521Raw() rawFns {
	return newRawFns(
		func(init []uint64) []uint64 {
			var o p521MontgomeryDomainFieldElement
			copy(o[:], init)
			p521SetOne(&o)
			return o[:]
		},
		func(init, x []uint64) []uint64 {
			var o p521NonMontgomeryDomainFieldElement
			var a p521MontgomeryDomainFieldElement
			copy(o[:], init)
			copy(a[:], x)
			p521FromMontgomery(&o, &a)
			return o[:]
		},
		func(init, x []uint64) []uint64 {
			var o p521MontgomeryDomainFieldElement
			var a p521NonMontgomeryDomainFieldElement
			copy(o[:], init)
			copy(a[:], x)
			p521ToMontgomery(&o, &a)
			return o[:]
		},
		func(init []byte, x []uint64) []byte {
			var o [66]uint8
			var a [9]uint64
			copy(o[:], init)
			copy(a[:], x)
			p521ToBytes(&o, &a)
			return o[:]
		},
		func(init []uint64, x []byte) []uint64 {
			var o [9]uint64
			var a [66]uint8
			copy(o[:], init)
			copy(a[:], x)
			p521FromBytes(&o, &a)
			return o[:]
		})
}

// listLimbs renders limbs as a Lean `List UInt64` literal.
func listLimbs(v []uint64) string {
	p := make([]string, len(v))
	for i, w := range v {
		p[i] = fmt.Sprintf("0x%x", w)
	}
	return "[" + strings.Join(p, ", ") + "]"
}

// listBytes renders bytes as a Lean `List UInt8` literal.
func listBytes(v []byte) string {
	p := make([]string, len(v))
	for i, w := range v {
		p[i] = fmt.Sprint(w)
	}
	return "[" + strings.Join(p, ", ") + "]"
}

//go:noinline
func newCurveGen[T any, P fieldElement[T]](name, typ string, limbs, byteLen int, p *big.Int, x func(P) []uint64) curveGen[T, P] {
	return curveGen[T, P]{name: name, typ: typ, limbs: limbs, byteLen: byteLen, p: p, x: x}
}

func hexLimbs(v []uint64) string {
	p := make([]string, len(v))
	for i, w := range v {
		p[i] = fmt.Sprintf("0x%x", w)
	}
	return "#v[" + strings.Join(p, ", ") + "]"
}

// fromValue sets up an element holding the field value v (0 <= v < p) through
// SetBytes, the exported big-endian decoder.
func (c curveGen[T, P]) fromValue(t *testing.T, v *big.Int) P {
	e := P(new(T))
	if _, err := e.SetBytes(v.FillBytes(make([]byte, c.byteLen))); err != nil {
		t.Fatalf("%s: SetBytes(%x): %v", c.name, v, err)
	}
	return e
}

// fromLimbs sets up an element whose Montgomery limbs are the integer m
// (0 <= m < p): its field value is m * R^-1 mod p, set through SetBytes. The
// limbs Go then holds are checked to be m.
func (c curveGen[T, P]) fromLimbs(t *testing.T, m *big.Int) P {
	r := new(big.Int).Lsh(big.NewInt(1), uint(64*c.limbs))
	rInv := new(big.Int).ModInverse(r, c.p)
	v := new(big.Int).Mul(m, rInv)
	v.Mod(v, c.p)
	e := c.fromValue(t, v)
	got := new(big.Int)
	xs := c.x(e)
	for i := len(xs) - 1; i >= 0; i-- {
		got.Lsh(got, 64)
		got.Or(got, new(big.Int).SetUint64(xs[i]))
	}
	if got.Cmp(m) != 0 {
		t.Fatalf("%s: limbs %x after setup, wanted %x", c.name, got, m)
	}
	return e
}

func (c curveGen[T, P]) clone(e P) P { return P(new(T)).Set(e) }

func (c curveGen[T, P]) lit(e P) string { return hexLimbs(c.x(e)) }

// gen writes the curve's section and returns the number of vectors in it. On
// `kernel`, the vectors are also stated as one conjunction checked by
// `decide +kernel`.
func (c curveGen[T, P]) gen(t *testing.T, b *strings.Builder, kernel bool) int {
	rng := rand.New(rand.NewSource(1))
	pm1 := new(big.Int).Sub(c.p, big.NewInt(1))
	ops := []P{
		c.fromValue(t, big.NewInt(0)), // 0
		c.fromLimbs(t, big.NewInt(1)), // limbs 1
		c.fromValue(t, pm1),           // p - 1
		P(new(T)).One(),               // R mod p
		c.fromLimbs(t, new(big.Int).Sub(c.p, big.NewInt(0x1234))), // top limb set
	}
	for i := 0; i < 3; i++ {
		buf := make([]byte, c.byteLen)
		rng.Read(buf)
		v := new(big.Int).SetBytes(buf)
		ops = append(ops, c.fromValue(t, v.Mod(v, c.p)))
	}
	// No composite literal of strings or funcs here: a FIPS module package
	// may not hold read-only data with relocations, and the linker refuses
	// a static table of them.
	descr := func(i int) string {
		switch i {
		case 0:
			return "the field element 0"
		case 1:
			return "the limbs 1 (the field element R^-1 mod p)"
		case 2:
			return "the field element p - 1"
		case 3:
			return "R mod p, the Montgomery form of 1 (`One`)"
		case 4:
			return "the limbs p - 0x1234, top limb set"
		}
		return fmt.Sprintf("pseudo-random, math/rand seed 1, draw %d", i-4)
	}
	opName := func(i int) string { return fmt.Sprintf("%sOp%d", c.name, i) }
	vec := fmt.Sprintf("Vector UInt64 %d", c.limbs)
	prog := c.name + "Prog"

	fmt.Fprintf(b, "/-! ## P-%s -/\n\n", c.name[1:])
	for i, e := range ops {
		fmt.Fprintf(b, "/-- %s operand %d: %s. -/\ndef %s : %s := %s\n", c.typ, i, descr(i), opName(i), vec, c.lit(e))
	}
	b.WriteString("\n")

	var props []string
	emit := func(comment, prop string) {
		fmt.Fprintf(b, "-- %s\n#guard %s\n", comment, prop)
		props = append(props, prop)
	}
	call := func(method string, recv int, args []int, extra string, want P) string {
		as := make([]string, len(args))
		for i, a := range args {
			as[i] = opName(a)
		}
		s := fmt.Sprintf("runElement %s \"%s.%s\" %s [%s]", prog, c.typ, method, opName(recv), strings.Join(as, ", "))
		if extra != "" {
			s += " " + extra
		}
		return s + " = some " + c.lit(want)
	}

	// Every receiver starts as an operand whose limbs differ from the
	// expected result, so a call that leaves its receiver alone fails every
	// vector. `moved` refuses to emit a vector where they coincide; the
	// receiver of the non-aliased vector i is operand (i + recvOff) mod 8,
	// with recvOff chosen so that no vector of any curve coincides.
	const recvOff = 2
	moved := func(desc string, e P, init []uint64) {
		if c.lit(e) == hexLimbs(init) {
			t.Fatalf("%s: %s: the result equals the receiver's starting value", c.typ, desc)
		}
	}

	// Two-operand methods: the pairs (i, perm[i]).
	perm := []int{1, 0, 2, 4, 3, 6, 7, 5}
	apply := func(k int, e, x, y P) P {
		switch k {
		case 0:
			return e.Add(x, y)
		case 1:
			return e.Sub(x, y)
		}
		return e.Mul(x, y)
	}
	for k := 0; k < 3; k++ {
		name := "Add"
		if k == 1 {
			name = "Sub"
		} else if k == 2 {
			name = "Mul"
		}
		fmt.Fprintf(b, "/-! ### `%s.%s` -/\n\n", c.typ, name)
		for i := 0; i < 8; i++ {
			r := (i + recvOff) % 8
			e := c.clone(ops[r])
			if got := apply(k, e, ops[i], ops[perm[i]]); got != e {
				t.Fatalf("%s.%s did not return its receiver", c.typ, name)
			}
			desc := fmt.Sprintf("e = operand %d; e.%s(operand %d, operand %d)", r, name, i, perm[i])
			moved(desc, e, c.x(ops[r]))
			emit(desc, call(name, r, []int{i, perm[i]}, "", e))
		}
		b.WriteString("\n")
	}

	fmt.Fprintf(b, "/-! ### `%s.Square` -/\n\n", c.typ)
	for i := 0; i < 8; i++ {
		r := (i + recvOff) % 8
		e := c.clone(ops[r])
		e.Square(ops[i])
		desc := fmt.Sprintf("e = operand %d; e.Square(operand %d)", r, i)
		moved(desc, e, c.x(ops[r]))
		emit(desc, call("Square", r, []int{i}, "", e))
	}
	b.WriteString("\n")

	// Select: four vectors with cond = 1 and four with cond = 0. `cond` is a
	// Go `int`, so its argument is an `.i64`.
	fmt.Fprintf(b, "/-! ### `%s.Select`, both values of `cond` -/\n\n", c.typ)
	for i := 0; i < 8; i++ {
		r := (i + recvOff) % 8
		a, bb, cond := i, (i+1)%8, i%2
		e := c.clone(ops[r])
		e.Select(ops[a], ops[bb], cond)
		desc := fmt.Sprintf("e = operand %d; e.Select(operand %d, operand %d, %d)", r, a, bb, cond)
		moved(desc, e, c.x(ops[r]))
		emit(desc, call("Select", r, []int{a, bb}, fmt.Sprintf("[.i64 %d]", cond), e))
	}
	b.WriteString("\n")

	// Aliased calls: the receiver is also an operand. `runElementAt` takes the
	// operands' values and, for the receiver and each argument in turn, the
	// index of the value it points to.
	fmt.Fprintf(b, "/-! ### Aliased calls: the receiver is also an operand -/\n\n")
	for _, i := range []int{2, 4} {
		e := c.clone(ops[i])
		e.Mul(e, e)
		moved(fmt.Sprintf("e = operand %d; e.Mul(e, e)", i), e, c.x(ops[i]))
		emit(fmt.Sprintf("e = operand %d; e.Mul(e, e)", i),
			fmt.Sprintf("runElementAt %s \"%s.Mul\" [%s] [0, 0, 0] [] = some %s", prog, c.typ, opName(i), c.lit(e)))
	}
	for _, pr := range [][2]int{{2, 4}, {6, 3}} {
		e := c.clone(ops[pr[0]])
		e.Add(e, ops[pr[1]])
		moved(fmt.Sprintf("e = operand %d; e.Add(e, operand %d)", pr[0], pr[1]), e, c.x(ops[pr[0]]))
		emit(fmt.Sprintf("e = operand %d; e.Add(e, operand %d)", pr[0], pr[1]),
			fmt.Sprintf("runElementAt %s \"%s.Add\" [%s, %s] [0, 0, 1] [] = some %s", prog, c.typ, opName(pr[0]), opName(pr[1]), c.lit(e)))
	}
	b.WriteString("\n")

	// Plain fiat functions, called directly (they are unexported; the
	// generator is inside the package). Each output starts at a value that
	// differs from the expected one; `differs` refuses to emit a vector
	// where they coincide.
	differs := func(desc, init, want string) {
		if init == want {
			t.Fatalf("%s: %s: the output starts equal to its expected value", c.name, desc)
		}
	}
	zeroL := make([]uint64, c.limbs)
	zeroB := make([]byte, c.byteLen)
	mont := func(i int) []uint64 { return append([]uint64(nil), c.x(ops[i])...) }
	canon := func(i int) []uint64 { return c.raw.fromMont(zeroL, mont(i)) }
	enc := func(i int) []byte { return c.raw.toBytes(zeroB, canon(i)) }
	fn := func(f string) string { return c.name + f }

	fmt.Fprintf(b, "/-! ### Plain fiat functions: `%s`, `%s`, `%s`, `%s`, `%s` -/\n\n",
		fn("SetOne"), fn("FromMontgomery"), fn("ToMontgomery"), fn("ToBytes"), fn("FromBytes"))
	for _, i := range []int{0, 2, 4, 5} {
		init := mont(i)
		want := c.raw.setOne(init)
		desc := fmt.Sprintf("%s(&o) with o = operand %d", fn("SetOne"), i)
		differs(desc, listLimbs(init), listLimbs(want))
		emit(desc, fmt.Sprintf("runFiatLimbs %s \"%s\" (limbsArg %s) [] = some %s",
			prog, fn("SetOne"), listLimbs(init), listLimbs(want)))
	}
	for _, j := range []int{1, 2, 4, 5} {
		init, x := mont((j+2)%8), mont(j)
		want := c.raw.fromMont(init, x)
		desc := fmt.Sprintf("%s(&o, &x) with x = operand %d, o = operand %d", fn("FromMontgomery"), j, (j+2)%8)
		differs(desc, listLimbs(init), listLimbs(want))
		emit(desc, fmt.Sprintf("runFiatLimbs %s \"%s\" (limbsArg %s) [limbsArg %s] = some %s",
			prog, fn("FromMontgomery"), listLimbs(init), listLimbs(x), listLimbs(want)))
	}
	for _, j := range []int{1, 2, 4, 6} {
		init, x := mont((j+2)%8), canon(j)
		want := c.raw.toMont(init, x)
		desc := fmt.Sprintf("%s(&o, &x) with x the value of operand %d, o = operand %d", fn("ToMontgomery"), j, (j+2)%8)
		differs(desc, listLimbs(init), listLimbs(want))
		emit(desc, fmt.Sprintf("runFiatLimbs %s \"%s\" (limbsArg %s) [limbsArg %s] = some %s",
			prog, fn("ToMontgomery"), listLimbs(init), listLimbs(x), listLimbs(want)))
	}
	for _, j := range []int{2, 4, 5, 7} {
		init, x := enc((j+1)%8), canon(j)
		want := c.raw.toBytes(init, x)
		desc := fmt.Sprintf("%s(&o, &x) with x the value of operand %d, o the bytes of operand %d", fn("ToBytes"), j, (j+1)%8)
		differs(desc, listBytes(init), listBytes(want))
		emit(desc, fmt.Sprintf("runFiatBytes %s \"%s\" (bytesArg %s) [limbsArg %s] = some %s",
			prog, fn("ToBytes"), listBytes(init), listLimbs(x), listBytes(want)))
	}
	for _, j := range []int{1, 2, 4, 6} {
		init, x := canon((j+1)%8), enc(j)
		want := c.raw.fromBytes(init, x)
		desc := fmt.Sprintf("%s(&o, &x) with x the bytes of operand %d, o the value of operand %d", fn("FromBytes"), j, (j+1)%8)
		differs(desc, listLimbs(init), listLimbs(want))
		emit(desc, fmt.Sprintf("runFiatLimbs %s \"%s\" (limbsArg %s) [bytesArg %s] = some %s",
			prog, fn("FromBytes"), listLimbs(init), listBytes(x), listLimbs(want)))
	}
	// Round trips: the intermediate output starts at another operand, and the
	// final output starts at operand 0's limbs or value, never at x.
	for _, j := range []int{2, 5} {
		x := mont(j)
		i1, i2 := mont((j+3)%8), mont(0)
		mid := c.raw.fromMont(i1, x)
		back := c.raw.toMont(i2, mid)
		if listLimbs(back) != listLimbs(x) {
			t.Fatalf("%s: ToMontgomery(FromMontgomery(x)) != x for operand %d", c.name, j)
		}
		desc := fmt.Sprintf("%s(%s(operand %d)) is operand %d", fn("ToMontgomery"), fn("FromMontgomery"), j, j)
		differs(desc, listLimbs(i1), listLimbs(mid))
		differs(desc, listLimbs(i2), listLimbs(back))
		emit(desc, fmt.Sprintf("((runFiatLimbs %s \"%s\" (limbsArg %s) [limbsArg %s]).bind fun y => runFiatLimbs %s \"%s\" (limbsArg %s) [limbsArg y]) = some %s",
			prog, fn("FromMontgomery"), listLimbs(i1), listLimbs(x), prog, fn("ToMontgomery"), listLimbs(i2), listLimbs(x)))
	}
	for _, j := range []int{4, 7} {
		x := canon(j)
		i1, i2 := enc((j+3)%8), canon(0)
		mid := c.raw.toBytes(i1, x)
		back := c.raw.fromBytes(i2, mid)
		if listLimbs(back) != listLimbs(x) {
			t.Fatalf("%s: FromBytes(ToBytes(x)) != x for operand %d", c.name, j)
		}
		desc := fmt.Sprintf("%s(%s(the value of operand %d)) is that value", fn("FromBytes"), fn("ToBytes"), j)
		differs(desc, listBytes(i1), listBytes(mid))
		differs(desc, listLimbs(i2), listLimbs(back))
		emit(desc, fmt.Sprintf("((runFiatBytes %s \"%s\" (bytesArg %s) [limbsArg %s]).bind fun y => runFiatLimbs %s \"%s\" (limbsArg %s) [bytesArg y]) = some %s",
			prog, fn("ToBytes"), listBytes(i1), listLimbs(x), prog, fn("FromBytes"), listLimbs(i2), listLimbs(x)))
	}
	b.WriteString("\n")

	if kernel {
		// A list of `decide`s rather than one conjunction: instance search
		// for the `Decidable` of a 44-fold `∧` exceeds its size limit.
		ps := make([]string, len(props))
		for i, p := range props {
			ps[i] = "decide (" + p + ")"
		}
		// The same list, run by the compiler first: a vector that fails fails
		// here, at once, and not as a long kernel evaluation.
		b.WriteString("#guard [ " + strings.Join(ps, "\n    , ") + " ].all id\n\n")
		// The kernel reduction of the P-256 vectors sits close to the default
		// 200000 heartbeats; the limit is doubled so that it has headroom.
		fmt.Fprintf(b, "set_option maxHeartbeats 400000 in\n")
		fmt.Fprintf(b, "set_option maxRecDepth 100000 in\n")
		fmt.Fprintf(b, "/-- Every P-%s vector above, checked again by the kernel: `decide +kernel`\n    reduces each run of the evaluator in the kernel itself. -/\n", c.name[1:])
		fmt.Fprintf(b, "theorem %s_kat_kernel :\n    [ ", c.name)
		b.WriteString(strings.Join(ps, "\n    , "))
		b.WriteString(" ].all id = true := by\n  decide +kernel\n\n")
	}
	return len(props)
}

func TestGenFiatKAT(t *testing.T) {
	out := os.Getenv("KAT_OUT")
	if out == "" {
		t.Skip("KAT_OUT not set")
	}
	shas := os.Getenv("KAT_SRC_SHAS")
	if shas == "" {
		t.Fatal("KAT_SRC_SHAS not set")
	}
	hex := func(s string) *big.Int {
		v, ok := new(big.Int).SetString(s, 16)
		if !ok {
			t.Fatalf("bad constant %s", s)
		}
		return v
	}
	// Built by a constructor, not as composite literals: a literal with
	// constant strings and funcs would be a static table with relocations,
	// which the linker refuses in a FIPS module package.
	p224 := newCurveGen[P224Element]("p224", "P224Element", 4, 28,
		hex("ffffffffffffffffffffffffffffffff000000000000000000000001"),
		func(e *P224Element) []uint64 { return e.x[:] })
	p224.raw = p224Raw()
	p256 := newCurveGen[P256Element]("p256", "P256Element", 4, 32,
		hex("ffffffff00000001000000000000000000000000ffffffffffffffffffffffff"),
		func(e *P256Element) []uint64 { return e.x[:] })
	p256.raw = p256Raw()
	p384 := newCurveGen[P384Element]("p384", "P384Element", 6, 48,
		hex("fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff"),
		func(e *P384Element) []uint64 { return e.x[:] })
	p384.raw = p384Raw()
	p521 := newCurveGen[P521Element]("p521", "P521Element", 9, 66,
		new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 521), big.NewInt(1)),
		func(e *P521Element) []uint64 { return e.x[:] })
	p521.raw = p521Raw()

	var b strings.Builder
	fmt.Fprintf(&b, `/-
  AUTO-GENERATED by tools/gen-fiat-kat.sh — do not edit by hand.

  Known-answer vectors for crypto/internal/fips140/nistec/fiat, run through
  the evaluator from the translated Go functions in
  GoFips140Lean/Phase1/NistecFiatProg.lean: the Element methods (Add, Sub,
  Mul, Square, Select, with `+"`runElement`"+`) and the plain fiat functions
  SetOne, FromMontgomery, ToMontgomery, ToBytes and FromBytes (with
  `+"`runFiatLimbs`"+` and `+"`runFiatBytes`"+`), including the round trips
  ToMontgomery(FromMontgomery(x)) and FromBytes(ToBytes(x)).

  Every expected value below was produced by CALLING the real package's code
  from a generator compiled inside it (tools/kat/zz_fiat_kat_gen_test.go):
  the exported Element methods, and the unexported fiat functions directly.
  An operand is given as the Montgomery limbs Go holds in the Element's `+"`x`"+`
  field after it is set up through SetBytes (or One, for R mod p); the
  inputs of the plain functions are derived from the same operands.

  Provenance
    go version   %s
    GOARCH       %s
    sources      crypto/internal/fips140/nistec/fiat, sha256 of each:
%s
    seed         1 (math/rand, deterministic)

  Regenerate with tools/gen-fiat-kat.sh. It refuses to run against a GOROOT
  whose eight fiat files differ by sha256 from the pins in
  GoFips140Lean/Phase1/NistecFiatSrc.lean.

  How each vector is checked
    Every vector is a `+"`#guard`"+`, evaluated by the compiled interpreter. The
    P-256 vectors are checked a second time by the kernel, in
    `+"`p256_kat_kernel`"+` (`+"`decide +kernel`"+`). The P-224, P-384 and P-521
    vectors are not: they are `+"`#guard`"+` only. The large P-521 bodies are
    roughly quadratic to reduce in the kernel, and P-224 and P-384 are left to
    the same check as P-521 to keep the build short.

  In every vector the output starts at a value that differs from the
  expected one (the generator refuses to emit a vector where they coincide).
  For the methods: in every vector, aliased ones included, the receiver starts with limbs
  that differ from the expected result (the generator refuses to emit a
  vector where they coincide), so a call that does not write its receiver
  fails every vector. The receiver of non-aliased vector i is operand
  (i + 2) mod 8.
-/
import GoFips140Lean.Phase1.NistecFiatProg

open Go Go.Phase1.NistecFiat

namespace Tests.FiatKAT

`, runtime.Version(), runtime.GOARCH, shas)

	counts := []int{
		p224.gen(t, &b, false),
		p256.gen(t, &b, true),
		p384.gen(t, &b, false),
		p521.gen(t, &b, false),
	}
	b.WriteString("end Tests.FiatKAT\n")
	if err := os.WriteFile(out, []byte(b.String()), 0644); err != nil {
		t.Fatal(err)
	}
	t.Logf("wrote %s: %v vectors (p224, p256, p384, p521)", out, counts)
}
