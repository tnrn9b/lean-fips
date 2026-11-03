// Copied into crypto/internal/fips140/nistec by tools/gen-nistec-kat.sh for
// the duration of one run, and removed afterwards. It prints the
// known-answer vectors of Tests/NistecKAT.lean: every nistec point function
// in scope for P-224, P-256, P-384 and P-521, run on operands built by the
// package's own code, with the package's own code computing every expected
// value. It is built with the `purego` tag, so the generic files pinned in
// reference/go1.24.7/ are the ones compiled.
//
// An operand is a point (x, y, z), a p256AffinePoint (x, y) or a field
// Element, written as the limbs of its Elements. The limbs are unexported in
// package fiat, so they are read and written through unsafe.Pointer as the
// [n]uint64 the Element is laid out as; the test first checks that on
// Elements the fiat package sets itself. A P-224, P-384 or P-521 point holds
// pointers to its coordinates: a fresh operand is made by NewPNNNPoint, so
// its coordinates are three distinct Elements, and its limbs are written
// through the pointers.
//
// Every vector names its operands, the operand each pointer argument points
// to (so q.Add(q, q) is one operand pointed to three times), any plain
// argument, and the value of every operand after the call, which Go computes
// here.
//
// A file placed in a fips140 package must not use a switch with many cases
// (the FIPS linker refuses the jump table), so dispatch is by if chains.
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

func nkL(p unsafe.Pointer, n int) []uint64 {
	return append([]uint64(nil), unsafe.Slice((*uint64)(p), n)...)
}

func nkSet(p unsafe.Pointer, l []uint64) { copy(unsafe.Slice((*uint64)(p), len(l)), l) }

// nkElem is what the generator uses of a fiat Element type.
type nkElem[E any] interface {
	*E
	Mul(*E, *E) *E
	Sub(*E, *E) *E
	Square(*E) *E
	One() *E
	Set(*E) *E
	Invert(*E) *E
	Bytes() []byte
}

// nkVal is an operand's value: its Lean constructor and its Elements' limbs.
type nkVal struct {
	ctor string // "nPoint", "nAffine" or "nElem"
	els  [][]uint64
}

func nkLimbs(l []uint64) string {
	p := make([]string, len(l))
	for i, w := range l {
		p[i] = fmt.Sprint(w)
	}
	return "[" + strings.Join(p, ", ") + "]"
}

func (v nkVal) lean() string {
	if v.ctor == "nElem" {
		return "nElem " + nkLimbs(v.els[0])
	}
	ps := make([]string, len(v.els))
	for i, l := range v.els {
		ps[i] = nkLimbs(l)
	}
	return v.ctor + " [" + strings.Join(ps, ", ") + "]"
}

// nkCurve is one curve: its Lean names, its Element size, how to read and
// make its objects, and how to call its functions.
type nkCurve struct {
	c, prog, cv string
	n           int
	ptrs        bool
	coords      func(p any) []unsafe.Pointer // a point's x, y, z
	newPoint    func() any                   // NewPNNNPoint()
	isPoint     func(x any) bool
	newElem     func() any
	elemPtr     func(x any) (unsafe.Pointer, bool)
	call        func(m string, a []any, extra []int) any
	// Element arithmetic on limbs, by the fiat code.
	mul, sub func(a, b []uint64) []uint64
	sq, inv  func(a []uint64) []uint64
	one      []uint64
}

// nkArith builds a curve's Element arithmetic on limbs and checks the
// layout: a zero Element reads as zero limbs, and limbs written into a
// fresh Element give the same encoding.
func nkArith[E any, PE nkElem[E]](t *testing.T, cv *nkCurve) {
	n := cv.n
	if unsafe.Sizeof(*new(E)) != uintptr(8*n) {
		t.Fatalf("P%sElement is not %d limbs", cv.c, n)
	}
	mk := func(l []uint64) PE {
		e := PE(new(E))
		nkSet(unsafe.Pointer(e), l)
		return e
	}
	get := func(e *E) []uint64 { return nkL(unsafe.Pointer(e), n) }
	for _, w := range get(new(E)) {
		if w != 0 {
			t.Fatalf("P%sElement: a zero Element does not read as zero limbs", cv.c)
		}
	}
	o := PE(PE(new(E)).One())
	if !bytes.Equal(mk(get(o)).Bytes(), o.Bytes()) {
		t.Fatalf("P%sElement: limbs written into a fresh Element do not give its encoding", cv.c)
	}
	cv.mul = func(a, b []uint64) []uint64 { return get(PE(new(E)).Mul(mk(a), mk(b))) }
	cv.sub = func(a, b []uint64) []uint64 { return get(PE(new(E)).Sub(mk(a), mk(b))) }
	cv.sq = func(a []uint64) []uint64 { return get(PE(new(E)).Square(mk(a))) }
	cv.inv = func(a []uint64) []uint64 { return get(PE(new(E)).Invert(mk(a))) }
	cv.one = get(o)
	cv.newElem = func() any { return PE(new(E)) }
	cv.elemPtr = func(x any) (unsafe.Pointer, bool) {
		if e, ok := x.(PE); ok {
			return unsafe.Pointer(e), true
		}
		return nil, false
	}
}

func (cv *nkCurve) of(x any) nkVal {
	if p, ok := cv.elemPtr(x); ok {
		return nkVal{"nElem", [][]uint64{nkL(p, cv.n)}}
	}
	if a, ok := x.(*p256AffinePoint); ok {
		return nkVal{"nAffine", [][]uint64{nkL(unsafe.Pointer(&a.x), 4), nkL(unsafe.Pointer(&a.y), 4)}}
	}
	if !cv.isPoint(x) {
		panic("nk: not an operand of this curve")
	}
	v := nkVal{ctor: "nPoint"}
	for _, p := range cv.coords(x) {
		v.els = append(v.els, nkL(p, cv.n))
	}
	return v
}

// fresh is a new object holding v; a point is made by NewPNNNPoint.
func (cv *nkCurve) fresh(v nkVal) any {
	if v.ctor == "nElem" {
		e := cv.newElem()
		p, _ := cv.elemPtr(e)
		nkSet(p, v.els[0])
		return e
	}
	if v.ctor == "nAffine" {
		a := new(p256AffinePoint)
		nkSet(unsafe.Pointer(&a.x), v.els[0])
		nkSet(unsafe.Pointer(&a.y), v.els[1])
		return a
	}
	x := cv.newPoint()
	for i, p := range cv.coords(x) {
		nkSet(p, v.els[i])
	}
	return x
}

func nkCurve224() *nkCurve {
	cv := &nkCurve{c: "224", prog: "p224Prog", cv: "c224", n: 4, ptrs: true}
	cv.coords = func(x any) []unsafe.Pointer {
		p := x.(*P224Point)
		return []unsafe.Pointer{unsafe.Pointer(p.x), unsafe.Pointer(p.y), unsafe.Pointer(p.z)}
	}
	cv.newPoint = func() any { return NewP224Point() }
	cv.isPoint = func(x any) bool { _, ok := x.(*P224Point); return ok }
	cv.call = func(m string, a []any, x []int) any {
		if m == "NewP224Point" {
			return NewP224Point()
		} else if m == "P224Point.SetGenerator" {
			return a[0].(*P224Point).SetGenerator()
		} else if m == "P224Point.Set" {
			return a[0].(*P224Point).Set(a[1].(*P224Point))
		} else if m == "p224Polynomial" {
			return p224Polynomial(a[0].(*fiat.P224Element), a[1].(*fiat.P224Element))
		} else if m == "P224Point.Add" {
			return a[0].(*P224Point).Add(a[1].(*P224Point), a[2].(*P224Point))
		} else if m == "P224Point.Double" {
			return a[0].(*P224Point).Double(a[1].(*P224Point))
		} else if m == "P224Point.Select" {
			return a[0].(*P224Point).Select(a[1].(*P224Point), a[2].(*P224Point), x[0])
		}
		panic("nk: unknown function " + m)
	}
	return cv
}

func nkCurve256() *nkCurve {
	cv := &nkCurve{c: "256", prog: "p256Prog", cv: "c256", n: 4, ptrs: false}
	cv.coords = func(x any) []unsafe.Pointer {
		p := x.(*P256Point)
		return []unsafe.Pointer{unsafe.Pointer(&p.x), unsafe.Pointer(&p.y), unsafe.Pointer(&p.z)}
	}
	cv.newPoint = func() any { return NewP256Point() }
	cv.isPoint = func(x any) bool { _, ok := x.(*P256Point); return ok }
	cv.call = func(m string, a []any, x []int) any {
		if m == "NewP256Point" {
			return NewP256Point()
		} else if m == "P256Point.SetGenerator" {
			return a[0].(*P256Point).SetGenerator()
		} else if m == "P256Point.Set" {
			return a[0].(*P256Point).Set(a[1].(*P256Point))
		} else if m == "p256Polynomial" {
			return p256Polynomial(a[0].(*fiat.P256Element), a[1].(*fiat.P256Element))
		} else if m == "P256Point.Add" {
			return a[0].(*P256Point).Add(a[1].(*P256Point), a[2].(*P256Point))
		} else if m == "P256Point.Double" {
			return a[0].(*P256Point).Double(a[1].(*P256Point))
		} else if m == "P256Point.Select" {
			return a[0].(*P256Point).Select(a[1].(*P256Point), a[2].(*P256Point), x[0])
		} else if m == "p256AffinePoint.Projective" {
			return a[0].(*p256AffinePoint).Projective()
		} else if m == "P256Point.AddAffine" {
			return a[0].(*P256Point).AddAffine(a[1].(*P256Point), a[2].(*p256AffinePoint), x[0])
		} else if m == "P256Point.Negate" {
			return a[0].(*P256Point).Negate(x[0])
		} else if m == "p256AffinePoint.Negate" {
			return a[0].(*p256AffinePoint).Negate(x[0])
		} else if m == "p256Sqrt" {
			return p256Sqrt(a[0].(*fiat.P256Element), a[1].(*fiat.P256Element))
		}
		panic("nk: unknown function " + m)
	}
	return cv
}

func nkCurve384() *nkCurve {
	cv := &nkCurve{c: "384", prog: "p384Prog", cv: "c384", n: 6, ptrs: true}
	cv.coords = func(x any) []unsafe.Pointer {
		p := x.(*P384Point)
		return []unsafe.Pointer{unsafe.Pointer(p.x), unsafe.Pointer(p.y), unsafe.Pointer(p.z)}
	}
	cv.newPoint = func() any { return NewP384Point() }
	cv.isPoint = func(x any) bool { _, ok := x.(*P384Point); return ok }
	cv.call = func(m string, a []any, x []int) any {
		if m == "NewP384Point" {
			return NewP384Point()
		} else if m == "P384Point.SetGenerator" {
			return a[0].(*P384Point).SetGenerator()
		} else if m == "P384Point.Set" {
			return a[0].(*P384Point).Set(a[1].(*P384Point))
		} else if m == "p384Polynomial" {
			return p384Polynomial(a[0].(*fiat.P384Element), a[1].(*fiat.P384Element))
		} else if m == "P384Point.Add" {
			return a[0].(*P384Point).Add(a[1].(*P384Point), a[2].(*P384Point))
		} else if m == "P384Point.Double" {
			return a[0].(*P384Point).Double(a[1].(*P384Point))
		} else if m == "P384Point.Select" {
			return a[0].(*P384Point).Select(a[1].(*P384Point), a[2].(*P384Point), x[0])
		} else if m == "p384Sqrt" {
			return p384Sqrt(a[0].(*fiat.P384Element), a[1].(*fiat.P384Element))
		}
		panic("nk: unknown function " + m)
	}
	return cv
}

func nkCurve521() *nkCurve {
	cv := &nkCurve{c: "521", prog: "p521Prog", cv: "c521", n: 9, ptrs: true}
	cv.coords = func(x any) []unsafe.Pointer {
		p := x.(*P521Point)
		return []unsafe.Pointer{unsafe.Pointer(p.x), unsafe.Pointer(p.y), unsafe.Pointer(p.z)}
	}
	cv.newPoint = func() any { return NewP521Point() }
	cv.isPoint = func(x any) bool { _, ok := x.(*P521Point); return ok }
	cv.call = func(m string, a []any, x []int) any {
		if m == "NewP521Point" {
			return NewP521Point()
		} else if m == "P521Point.SetGenerator" {
			return a[0].(*P521Point).SetGenerator()
		} else if m == "P521Point.Set" {
			return a[0].(*P521Point).Set(a[1].(*P521Point))
		} else if m == "p521Polynomial" {
			return p521Polynomial(a[0].(*fiat.P521Element), a[1].(*fiat.P521Element))
		} else if m == "P521Point.Add" {
			return a[0].(*P521Point).Add(a[1].(*P521Point), a[2].(*P521Point))
		} else if m == "P521Point.Double" {
			return a[0].(*P521Point).Double(a[1].(*P521Point))
		} else if m == "P521Point.Select" {
			return a[0].(*P521Point).Select(a[1].(*P521Point), a[2].(*P521Point), x[0])
		} else if m == "p521Sqrt" {
			return p521Sqrt(a[0].(*fiat.P521Element), a[1].(*fiat.P521Element))
		}
		panic("nk: unknown function " + m)
	}
	return cv
}

type nkGen struct {
	b     strings.Builder
	ids   strings.Builder
	vals  map[string]nkVal
	names map[string]string // per curve: value -> the operand holding it
	count map[string]int
	order []string
	t     *testing.T
}

// def records operand name, holding x's current value.
func (g *nkGen) def(cv *nkCurve, name, doc string, x any) {
	g.defVal(name, doc, cv.of(x))
}

func (g *nkGen) defVal(name, doc string, v nkVal) {
	if _, ok := g.vals[name]; ok {
		g.t.Fatalf("operand %s defined twice", name)
	}
	g.vals[name] = v
	if _, ok := g.names[v.lean()]; !ok {
		g.names[v.lean()] = name
	}
	fmt.Fprintf(&g.b, "/-- %s. -/\ndef %s : GoValue :=\n  %s\n\n", doc, name, v.lean())
}

// ref is the name of an operand of this curve holding v, or v written out.
func (g *nkGen) ref(v nkVal) string {
	if n, ok := g.names[v.lean()]; ok {
		return n
	}
	return "(" + v.lean() + ")"
}

func (g *nkGen) get(name string) nkVal {
	v, ok := g.vals[name]
	if !ok {
		g.t.Fatalf("no operand %s", name)
	}
	return v
}

func nkInts(xs []int) string {
	p := make([]string, len(xs))
	for i, x := range xs {
		p[i] = fmt.Sprint(x)
	}
	return "[" + strings.Join(p, ", ") + "]"
}

func nkExtra(xs []int) string {
	p := make([]string, len(xs))
	for i, x := range xs {
		p[i] = fmt.Sprintf(".i64 %d", x)
	}
	return "[" + strings.Join(p, ", ") + "]"
}

// vec emits one vector of m on curve cv: m is called on fresh copies of the
// operands ops, pointer argument k pointing to ops[refs[k]], with the int
// arguments extra.
func (g *nkGen) vec(cv *nkCurve, m, comment string, ops []string, refs []int, extra []int) {
	if _, ok := g.count[m]; !ok {
		g.order = append(g.order, m)
	}
	g.count[m]++
	id := fmt.Sprintf("%s/%d", m, g.count[m])
	objs := make([]any, len(ops))
	for i, n := range ops {
		objs[i] = cv.fresh(g.get(n))
	}
	a := make([]any, len(refs))
	for k, r := range refs {
		a[k] = objs[r]
	}
	ret := cv.call(m, a, extra)
	after := make([]string, len(objs))
	for i, o := range objs {
		after[i] = g.ref(cv.of(o))
	}
	opsL := "[" + strings.Join(ops, ", ") + "]"
	afterL := "[" + strings.Join(after, ", ") + "]"
	var prop string
	if strings.HasPrefix(m, "NewP") {
		prop = fmt.Sprintf("nNew %s %s %q = some %s", cv.prog, cv.cv, m, g.ref(cv.of(ret)))
	} else if m == "p256AffinePoint.Projective" {
		for _, o := range objs {
			if any(o) == ret {
				g.t.Fatalf("%s returned an operand", id)
			}
		}
		prop = fmt.Sprintf("nFresh %s %s %q %s %s %s = some (%s, %s)", cv.prog, cv.cv, m, opsL,
			nkInts(refs), nkExtra(extra), g.ref(cv.of(ret)), afterL)
	} else if strings.HasSuffix(m, "Sqrt") {
		prop = fmt.Sprintf("nCallRet %s %s %q %s %s %s = some (.bool %t, %s)", cv.prog, cv.cv, m, opsL,
			nkInts(refs), nkExtra(extra), ret.(bool), afterL)
	} else {
		if ret != a[0] {
			g.t.Fatalf("%s did not return its first argument", id)
		}
		prop = fmt.Sprintf("nCall %s %s %q %s %s %s = some %s", cv.prog, cv.cv, m, opsL,
			nkInts(refs), nkExtra(extra), afterL)
	}
	fmt.Fprintf(&g.b, "-- %s: %s\n#guard %s\n", id, comment, prop)
	fmt.Fprintf(&g.ids, "%s\t%s\n", id, prop)
}

func (g *nkGen) section(m string) {
	fmt.Fprintf(&g.b, "\n/-! ### `%s` -/\n\n", m)
}

// curve emits the operands and vectors of one curve.
func (g *nkGen) curve(cv *nkCurve) {
	t := g.t
	g.names = map[string]string{}
	c := cv.c
	P := "P" + c + "Point"
	f := "p" + c
	nm := func(s string) string { return f + s }
	fmt.Fprintf(&g.b, "\n/-! ## P-%s -/\n\n", c)

	zero := make([]uint64, cv.n)
	gen := cv.call(P+".SetGenerator", []any{cv.newPoint()}, nil)
	gv := cv.of(gen)
	if !nkEq(gv.els[2], cv.one) {
		t.Fatalf("P-%s: SetGenerator did not leave z one", c)
	}
	g2 := cv.call(P+".Double", []any{cv.newPoint(), gen}, nil)
	g3 := cv.call(P+".Add", []any{cv.newPoint(), g2, gen}, nil)
	s := cv.mul(gv.els[0], gv.els[1])
	scale := func(v nkVal) nkVal {
		return nkVal{"nPoint", [][]uint64{cv.mul(v.els[0], s), cv.mul(v.els[1], s), cv.mul(v.els[2], s)}}
	}

	g.def(cv, nm("Inf"), "the point at infinity (0, 1, 0), as `NewP"+c+"Point` leaves it", cv.newPoint())
	g.def(cv, nm("G"), "the generator, as `SetGenerator` leaves it (z one)", gen)
	g.def(cv, nm("G2"), "2·generator, as `Double(generator)` leaves it", g2)
	g.def(cv, nm("G3"), "3·generator, as `Add(2·generator, generator)` leaves it", g3)
	g.defVal(nm("NegG"), "-generator: the generator with y replaced by 0 - y (`Sub`)",
		nkVal{"nPoint", [][]uint64{gv.els[0], cv.sub(zero, gv.els[1]), gv.els[2]}})
	g.defVal(nm("Gs"), "the generator with every coordinate multiplied by x·y (`Mul`), another Z",
		scale(gv))
	g.defVal(nm("Zero"), "every coordinate zero: a receiver to overwrite",
		nkVal{"nPoint", [][]uint64{zero, zero, zero}})
	y2 := cv.sq(gv.els[1])
	g.defVal(nm("eGx"), "the generator's x, an Element", nkVal{"nElem", [][]uint64{gv.els[0]}})
	g.defVal(nm("eGy"), "the generator's y", nkVal{"nElem", [][]uint64{gv.els[1]}})
	g.defVal(nm("eY2"), "y² of the generator (`Square`)", nkVal{"nElem", [][]uint64{y2}})
	g.defVal(nm("eNonSq"), "0 - y² of the generator, not a square since p = 3 mod 4",
		nkVal{"nElem", [][]uint64{cv.sub(zero, y2)}})
	g.defVal(nm("eZero"), "the Element 0", nkVal{"nElem", [][]uint64{zero}})
	if c == "256" {
		g2v := cv.of(g2)
		zi := cv.inv(g2v.els[2])
		g.defVal("p256aG", "the generator as a `p256AffinePoint` (x, y)",
			nkVal{"nAffine", [][]uint64{gv.els[0], gv.els[1]}})
		g.defVal("p256aG2", "2·generator as a `p256AffinePoint`: x/z and y/z (`Invert`, `Mul`)",
			nkVal{"nAffine", [][]uint64{cv.mul(g2v.els[0], zi), cv.mul(g2v.els[1], zi)}})
	}

	S := func(xs ...string) []string {
		r := make([]string, len(xs))
		for i, x := range xs {
			r[i] = nm(x)
		}
		return r
	}
	I := func(xs ...int) []int { return xs }

	m := "NewP" + c + "Point"
	g.section(m)
	g.vec(cv, m, "the point at infinity (0, 1, 0), in three new Elements", nil, nil, nil)

	m = P + ".Set"
	g.section(m)
	g.vec(cv, m, "zero receiver, q = generator", S("Zero", "G"), I(0, 1), nil)
	g.vec(cv, m, "receiver 2·generator, q = 3·generator", S("G2", "G3"), I(0, 1), nil)
	g.vec(cv, m, "receiver generator, q = infinity", S("G", "Inf"), I(0, 1), nil)
	g.vec(cv, m, "p.Set(p), p = 3·generator", S("G3"), I(0, 0), nil)

	m = f + "Polynomial"
	g.section(m)
	g.vec(cv, m, "y2 zero, x the generator's x: y² of the generator", S("eZero", "eGx"), I(0, 1), nil)
	g.vec(cv, m, "y2 the generator's y, x zero: b", S("eGy", "eZero"), I(0, 1), nil)
	g.vec(cv, m, "y2 and x the same Element, the generator's x", S("eGx"), I(0, 0), nil)
	{
		y := cv.fresh(g.get(nm("eZero")))
		x := cv.fresh(g.get(nm("eGx")))
		cv.call(m, []any{y, x}, nil)
		if !nkEq(cv.of(y).els[0], y2) {
			t.Fatalf("P-%s: the polynomial at the generator's x is not y²", c)
		}
	}

	m = P + ".Add"
	g.section(m)
	g.vec(cv, m, "zero receiver, infinity + generator", S("Zero", "Inf", "G"), I(0, 1, 2), nil)
	g.vec(cv, m, "zero receiver, generator + infinity", S("Zero", "G", "Inf"), I(0, 1, 2), nil)
	g.vec(cv, m, "zero receiver, infinity + infinity", S("Zero", "Inf", "Inf"), I(0, 1, 2), nil)
	g.vec(cv, m, "zero receiver, a point added to itself (generator)", S("Zero", "G", "G"), I(0, 1, 2), nil)
	g.vec(cv, m, "zero receiver, a point added to its negation (generator)", S("Zero", "G", "NegG"), I(0, 1, 2), nil)
	g.vec(cv, m, "receiver 2·generator, 3·generator + generator", S("G2", "G3", "G"), I(0, 1, 2), nil)
	g.vec(cv, m, "zero receiver, 2·generator + generator scaled", S("Zero", "G2", "Gs"), I(0, 1, 2), nil)
	g.vec(cv, m, "q.Add(q, q), q = 3·generator", S("G3"), I(0, 0, 0), nil)
	g.vec(cv, m, "q.Add(q, p), q = 3·generator, p = generator", S("G3", "G"), I(0, 0, 1), nil)
	g.vec(cv, m, "q.Add(p, q), q = 3·generator, p = generator", S("G3", "G"), I(0, 1, 0), nil)
	g.vec(cv, m, "q.Add(p, p), q = 3·generator, p = generator", S("G3", "G"), I(0, 1, 1), nil)

	m = P + ".Double"
	g.section(m)
	g.vec(cv, m, "zero receiver, generator", S("Zero", "G"), I(0, 1), nil)
	g.vec(cv, m, "zero receiver, infinity", S("Zero", "Inf"), I(0, 1), nil)
	g.vec(cv, m, "receiver 2·generator, 3·generator", S("G2", "G3"), I(0, 1), nil)
	g.vec(cv, m, "zero receiver, generator scaled", S("Zero", "Gs"), I(0, 1), nil)
	g.vec(cv, m, "zero receiver, -generator", S("Zero", "NegG"), I(0, 1), nil)
	g.vec(cv, m, "q.Double(q), q = 3·generator", S("G3"), I(0, 0), nil)

	m = P + ".Select"
	g.section(m)
	for _, k := range []int{0, 1} {
		g.vec(cv, m, fmt.Sprintf("zero receiver, generator and 2·generator, cond %d", k), S("Zero", "G", "G2"), I(0, 1, 2), I(k))
	}
	for _, k := range []int{0, 1} {
		g.vec(cv, m, fmt.Sprintf("q.Select(q, b, %d), q = generator, b = 2·generator", k), S("G", "G2"), I(0, 0, 1), I(k))
	}
	for _, k := range []int{0, 1} {
		g.vec(cv, m, fmt.Sprintf("q.Select(a, q, %d), q = generator, a = 2·generator", k), S("G", "G2"), I(0, 1, 0), I(k))
	}
	g.vec(cv, m, "q.Select(q, q, 1), q = generator", S("G"), I(0, 0, 0), I(1))

	if c == "256" {
		A := func(xs ...string) []string { return xs }
		m = "p256AffinePoint.Projective"
		g.section(m)
		g.vec(cv, m, "the generator, affine: a new point with z one", A("p256aG"), I(0), nil)
		g.vec(cv, m, "2·generator, affine", A("p256aG2"), I(0), nil)

		m = "P256Point.AddAffine"
		g.section(m)
		g.vec(cv, m, "zero receiver, 2·generator + affine generator, infinity 0", A("p256Zero", "p256G2", "p256aG"), I(0, 1, 2), I(0))
		g.vec(cv, m, "zero receiver, 2·generator + affine generator, infinity 1: 2·generator", A("p256Zero", "p256G2", "p256aG"), I(0, 1, 2), I(1))
		g.vec(cv, m, "zero receiver, infinity + affine generator, infinity 0", A("p256Zero", "p256Inf", "p256aG"), I(0, 1, 2), I(0))
		g.vec(cv, m, "zero receiver, generator + affine generator: a point added to itself", A("p256Zero", "p256G", "p256aG"), I(0, 1, 2), I(0))
		g.vec(cv, m, "zero receiver, -generator + affine generator: a point added to its negation", A("p256Zero", "p256NegG", "p256aG"), I(0, 1, 2), I(0))
		g.vec(cv, m, "receiver 3·generator, generator scaled + affine 2·generator, infinity 0", A("p256G3", "p256Gs", "p256aG2"), I(0, 1, 2), I(0))
		g.vec(cv, m, "q.AddAffine(q, a, 0), q = 3·generator, a = affine generator", A("p256G3", "p256aG"), I(0, 0, 1), I(0))
		g.vec(cv, m, "q.AddAffine(q, a, 1), q = 3·generator, a = affine generator", A("p256G3", "p256aG"), I(0, 0, 1), I(1))

		m = "P256Point.Negate"
		g.section(m)
		g.vec(cv, m, "generator, cond 0", A("p256G"), I(0), I(0))
		g.vec(cv, m, "generator, cond 1", A("p256G"), I(0), I(1))
		g.vec(cv, m, "infinity, cond 1", A("p256Inf"), I(0), I(1))
		g.vec(cv, m, "3·generator, cond 1", A("p256G3"), I(0), I(1))

		m = "p256AffinePoint.Negate"
		g.section(m)
		g.vec(cv, m, "affine generator, cond 0", A("p256aG"), I(0), I(0))
		g.vec(cv, m, "affine generator, cond 1", A("p256aG"), I(0), I(1))
		g.vec(cv, m, "affine 2·generator, cond 1", A("p256aG2"), I(0), I(1))
	}

	if c != "224" {
		m = f + "Sqrt"
		g.section(m)
		g.vec(cv, m, "e the generator's x, x = y² of the generator: a square", S("eGx", "eY2"), I(0, 1), nil)
		g.vec(cv, m, "e the generator's x, x = 0 - y²: not a square, e unchanged", S("eGx", "eNonSq"), I(0, 1), nil)
		g.vec(cv, m, "e the generator's x, x = 0", S("eGx", "eZero"), I(0, 1), nil)
		g.vec(cv, m, "e and x the same Element, y² of the generator", S("eY2"), I(0, 0), nil)
		// The answers Go gave are the ones the spec names.
		e := cv.fresh(g.get(nm("eGx")))
		x := cv.fresh(g.get(nm("eY2")))
		if !cv.call(m, []any{e, x}, nil).(bool) || !nkEq(cv.sq(cv.of(e).els[0]), y2) {
			t.Fatalf("P-%s: Sqrt of y² did not give a root", c)
		}
		x = cv.fresh(g.get(nm("eNonSq")))
		if cv.call(m, []any{e, x}, nil).(bool) {
			t.Fatalf("P-%s: 0 - y² is a square", c)
		}
	}
}

func nkEq(a, b []uint64) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

func TestGenNistecKAT(t *testing.T) {
	out := os.Getenv("KAT_OUT")
	if out == "" {
		t.Skip("KAT_OUT not set")
	}
	g := &nkGen{vals: map[string]nkVal{}, count: map[string]int{}, t: t}
	c224, c256, c384, c521 := nkCurve224(), nkCurve256(), nkCurve384(), nkCurve521()
	nkArith[fiat.P224Element](t, c224)
	nkArith[fiat.P256Element](t, c256)
	nkArith[fiat.P384Element](t, c384)
	nkArith[fiat.P521Element](t, c521)
	for _, cv := range []*nkCurve{c224, c256, c384, c521} {
		g.curve(cv)
	}
	if err := os.WriteFile(out, []byte(g.b.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(os.Getenv("KAT_IDS"), []byte(g.ids.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	var cs strings.Builder
	for _, m := range g.order {
		fmt.Fprintf(&cs, "%s %d\n", m, g.count[m])
	}
	if err := os.WriteFile(os.Getenv("KAT_COUNTS"), []byte(cs.String()), 0o644); err != nil {
		t.Fatal(err)
	}
}
