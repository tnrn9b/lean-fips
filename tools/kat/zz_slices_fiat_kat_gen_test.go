package fiat

// Generator for the fiat vectors in Tests/SlicesKAT.lean. It lives inside the
// real crypto/internal/fips140/nistec/fiat package, so every expected value
// comes from calling the package's own code: the Element methods Equal, One,
// Set and Bytes, and the unexported <curve>InvertEndianness, of each of the
// four curves. tools/gen-slices-kat.sh drops it into GOROOT for one run,
// builds with the `purego` tag, and removes it afterwards.
//
// An operand is given as the Montgomery limbs Go holds in the Element's `x`
// field. Operands 0-7 are those of Tests/FiatKAT.lean (the same fixed values
// and the same draws, math/rand seed 1); 8 and 9 are set directly to limbs
// that are not reduced below p.

import (
	"fmt"
	"math/big"
	"math/rand"
	"os"
	"strings"
	"testing"
)

type slElement[T any] interface {
	*T
	One() *T
	Set(*T) *T
	SetBytes([]byte) (*T, error)
	Bytes() []byte
	Equal(*T) int
}

type slCurve[T any, P slElement[T]] struct {
	name    string // "p256"
	typ     string // "P256Element"
	limbs   int
	byteLen int
	p       *big.Int
	x       func(P) []uint64
	invert  func([]byte)
}

// Built by a constructor, not as a composite literal: a literal with constant
// strings and funcs would be a static table with relocations, which the
// linker refuses in a FIPS module package.
//
//go:noinline
func newSlCurve[T any, P slElement[T]](name, typ string, limbs, byteLen int, p *big.Int,
	x func(P) []uint64, invert func([]byte)) slCurve[T, P] {
	return slCurve[T, P]{name: name, typ: typ, limbs: limbs, byteLen: byteLen, p: p, x: x, invert: invert}
}

func slHexLimbs(v []uint64) string {
	p := make([]string, len(v))
	for i, w := range v {
		p[i] = fmt.Sprintf("0x%x", w)
	}
	return "#v[" + strings.Join(p, ", ") + "]"
}

func slListBytes(v []byte) string {
	p := make([]string, len(v))
	for i, w := range v {
		p[i] = fmt.Sprint(w)
	}
	return "[" + strings.Join(p, ", ") + "]"
}

// limbsOf splits m into the curve's little-endian 64-bit limbs.
func (c slCurve[T, P]) limbsOf(t *testing.T, m *big.Int) []uint64 {
	ls := make([]uint64, c.limbs)
	r := new(big.Int).Set(m)
	mask := new(big.Int).SetUint64(^uint64(0))
	for i := range ls {
		ls[i] = new(big.Int).And(r, mask).Uint64()
		r.Rsh(r, 64)
	}
	if r.Sign() != 0 {
		t.Fatalf("%s: %x does not fit in %d limbs", c.name, m, c.limbs)
	}
	return ls
}

func (c slCurve[T, P]) withLimbs(t *testing.T, m *big.Int) P {
	e := P(new(T))
	copy(c.x(e), c.limbsOf(t, m))
	return e
}

func (c slCurve[T, P]) fromValue(t *testing.T, v *big.Int) P {
	e := P(new(T))
	if _, err := e.SetBytes(v.FillBytes(make([]byte, c.byteLen))); err != nil {
		t.Fatalf("%s: SetBytes(%x): %v", c.name, v, err)
	}
	return e
}

func (c slCurve[T, P]) clone(e P) P { return P(new(T)).Set(e) }

func (c slCurve[T, P]) gen(t *testing.T, emit func(fn, comment, prop string), b *strings.Builder) {
	rng := rand.New(rand.NewSource(1))
	pm1 := new(big.Int).Sub(c.p, big.NewInt(1))
	ops := []P{
		c.fromValue(t, big.NewInt(0)),
		c.withLimbs(t, big.NewInt(1)),
		c.fromValue(t, pm1),
		P(new(T)).One(),
		c.withLimbs(t, new(big.Int).Sub(c.p, big.NewInt(0x1234))),
	}
	for i := 0; i < 3; i++ {
		buf := make([]byte, c.byteLen)
		rng.Read(buf)
		v := new(big.Int).SetBytes(buf)
		ops = append(ops, c.fromValue(t, v.Mod(v, c.p)))
	}
	ops = append(ops,
		c.withLimbs(t, c.p),
		c.withLimbs(t, new(big.Int).Add(c.p, big.NewInt(1))))
	descr := func(i int) string {
		if i == 0 {
			return "the field element 0"
		}
		if i == 1 {
			return "the limbs 1 (the field element R^-1 mod p)"
		}
		if i == 2 {
			return "the field element p - 1"
		}
		if i == 3 {
			return "R mod p, the Montgomery form of 1 (`One`)"
		}
		if i == 4 {
			return "the limbs p - 0x1234, top limb set"
		}
		if i == 8 {
			return "the limbs p, not reduced: the same field element as operand 0"
		}
		if i == 9 {
			return "the limbs p + 1, not reduced: the same field element as operand 1"
		}
		return fmt.Sprintf("pseudo-random, math/rand seed 1, draw %d", i-4)
	}
	op := func(i int) string { return fmt.Sprintf("%sOp%d", c.name, i) }
	prog := c.name + "LinkProg"
	lit := func(e P) string { return slHexLimbs(c.x(e)) }

	fmt.Fprintf(b, "/-! ## P-%s -/\n\n", c.name[1:])
	for i, e := range ops {
		fmt.Fprintf(b, "/-- %s operand %d: %s. -/\ndef %s : Vector UInt64 %d := %s\n", c.typ, i, descr(i), op(i), c.limbs, lit(e))
	}
	b.WriteString("\n")

	fmt.Fprintf(b, "/-! ### `%s.Bytes` -/\n\n", c.typ)
	for i, e := range ops {
		v := c.clone(e)
		bs := v.Bytes()
		if lit(v) != lit(e) {
			t.Fatalf("%s.Bytes changed its receiver", c.typ)
		}
		emit(c.typ+".Bytes", fmt.Sprintf("operand %d .Bytes()", i),
			fmt.Sprintf("fiatBytes %s \"%s.Bytes\" %s = some %s", prog, c.typ, op(i), slListBytes(bs)))
	}
	b.WriteString("\n")

	fmt.Fprintf(b, "/-! ### `%s.Equal` -/\n\n", c.typ)
	eq := func(i, j int) {
		r := c.clone(ops[i]).Equal(c.clone(ops[j]))
		emit(c.typ+".Equal", fmt.Sprintf("operand %d .Equal(operand %d)", i, j),
			fmt.Sprintf("fiatEqual %s \"%s.Equal\" %s %s = some (.i64 %d)", prog, c.typ, op(i), op(j), r))
	}
	for i := range ops {
		eq(i, i)
	}
	perm := []int{1, 0, 3, 2, 5, 4, 7, 6, 9, 8}
	for i := range ops {
		eq(i, perm[i])
	}
	eq(8, 0)
	eq(9, 1)
	for _, i := range []int{0, 2, 9} {
		v := c.clone(ops[i])
		r := v.Equal(v)
		emit(c.typ+".Equal", fmt.Sprintf("e = operand %d; e.Equal(e)", i),
			fmt.Sprintf("fiatEqualSelf %s \"%s.Equal\" %s = some (.i64 %d)", prog, c.typ, op(i), r))
	}
	b.WriteString("\n")

	fmt.Fprintf(b, "/-! ### `%s.One` and `%s.Set` -/\n\n", c.typ, c.typ)
	for _, i := range []int{0, 2, 4, 5, 9} {
		v := c.clone(ops[i])
		if got := v.One(); got != v {
			t.Fatalf("%s.One did not return its receiver", c.typ)
		}
		emit(c.typ+".One", fmt.Sprintf("e = operand %d; e.One()", i),
			fmt.Sprintf("runElement %s \"%s.One\" %s [] = some %s", prog, c.typ, op(i), lit(v)))
	}
	for i := range ops {
		r := (i + 2) % len(ops)
		v := c.clone(ops[r])
		if got := v.Set(c.clone(ops[i])); got != v {
			t.Fatalf("%s.Set did not return its receiver", c.typ)
		}
		emit(c.typ+".Set", fmt.Sprintf("e = operand %d; e.Set(operand %d)", r, i),
			fmt.Sprintf("runElement %s \"%s.Set\" %s [%s] = some %s", prog, c.typ, op(r), op(i), lit(v)))
	}
	for _, i := range []int{2, 8} {
		v := c.clone(ops[i])
		v.Set(v)
		emit(c.typ+".Set", fmt.Sprintf("e = operand %d; e.Set(e)", i),
			fmt.Sprintf("runElementAt %s \"%s.Set\" [%s] [0, 0] = some %s", prog, c.typ, op(i), lit(v)))
	}
	b.WriteString("\n")

	fmt.Fprintf(b, "/-! ### `%sInvertEndianness`, in place -/\n\n", c.name)
	inv := func(n, off, k int) {
		arr := make([]byte, n)
		for i := range arr {
			arr[i] = byte(i + 1)
		}
		after := append([]byte{}, arr...)
		c.invert(after[off : off+k])
		emit(c.name+"InvertEndianness", fmt.Sprintf("%sInvertEndianness(a[%d:%d]), len(a) = %d", c.name, off, off+k, n),
			fmt.Sprintf("fiatInvert %s \"%sInvertEndianness\" %s %d %d = some %s", prog, c.name, slListBytes(arr), off, k, slListBytes(after)))
	}
	for _, n := range []int{0, 1, 2, 31, 32} {
		inv(n, 0, n)
	}
	if c.byteLen != 32 {
		inv(c.byteLen, 0, c.byteLen)
	}
	inv(c.byteLen+2, 1, c.byteLen)
	inv(5, 1, 3)
	inv(4, 2, 0)
	b.WriteString("\n")
}

func TestGenSlicesFiatKAT(t *testing.T) {
	out := os.Getenv("KAT_OUT")
	if out == "" {
		t.Skip("KAT_OUT not set")
	}
	hex := func(s string) *big.Int {
		v, ok := new(big.Int).SetString(s, 16)
		if !ok {
			t.Fatalf("bad constant %s", s)
		}
		return v
	}
	var b strings.Builder
	count := map[string]int{}
	var order []string
	emit := func(fn, comment, prop string) {
		if _, ok := count[fn]; !ok {
			order = append(order, fn)
		}
		count[fn]++
		fmt.Fprintf(&b, "-- %s\n#guard %s\n", comment, prop)
	}
	newSlCurve[P224Element]("p224", "P224Element", 4, 28,
		hex("ffffffffffffffffffffffffffffffff000000000000000000000001"),
		func(e *P224Element) []uint64 { return e.x[:] }, p224InvertEndianness).gen(t, emit, &b)
	newSlCurve[P256Element]("p256", "P256Element", 4, 32,
		hex("ffffffff00000001000000000000000000000000ffffffffffffffffffffffff"),
		func(e *P256Element) []uint64 { return e.x[:] }, p256InvertEndianness).gen(t, emit, &b)
	newSlCurve[P384Element]("p384", "P384Element", 6, 48,
		hex("fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff"),
		func(e *P384Element) []uint64 { return e.x[:] }, p384InvertEndianness).gen(t, emit, &b)
	newSlCurve[P521Element]("p521", "P521Element", 9, 66,
		new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 521), big.NewInt(1)),
		func(e *P521Element) []uint64 { return e.x[:] }, p521InvertEndianness).gen(t, emit, &b)

	if err := os.WriteFile(out, []byte(b.String()), 0644); err != nil {
		t.Fatal(err)
	}
	var cs strings.Builder
	for _, fn := range order {
		fmt.Fprintf(&cs, "%s %d\n", fn, count[fn])
	}
	if err := os.WriteFile(os.Getenv("KAT_COUNTS"), []byte(cs.String()), 0644); err != nil {
		t.Fatal(err)
	}
}
