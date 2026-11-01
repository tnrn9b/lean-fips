// Copied into crypto/internal/fips140/edwards25519 by tools/gen-points-kat.sh
// for the duration of one run, and removed afterwards. It prints the
// known-answer vectors of Tests/PointsKAT.lean: every point function of
// edwards25519.go in scope (the 25 and checkInitialized), run on operands
// built by the package's own code, with the package's own code computing
// every expected value. It is built with the `purego` tag, so the generic
// field files pinned in reference/go1.24.7/ are the ones compiled.
//
// An operand is a Point, projP1xP1, projP2, projCached or affineCached,
// written as the limbs of its field.Element coordinates in declaration
// order. The limbs are unexported in package field, so they are read and
// written through unsafe.Pointer as the [5]uint64 the struct is laid out as;
// the test first checks that on elements the field package sets itself.
//
// Every vector names its operands, the operand each pointer argument points
// to (so v.Add(v, v) is one operand pointed to three times), any plain
// argument, and the value of every operand after the call, which Go computes
// here. A call that panics is written with the panic's message and a control
// call, the same call on initialized operands, which must return.
//
// A file placed in a fips140 package must not use a switch with many cases
// (the FIPS linker refuses the jump table), so dispatch is by if chains.
package edwards25519

import (
	"fmt"
	"os"
	"strings"
	"testing"
	"unsafe"

	"crypto/internal/fips140/edwards25519/field"
)

func pkL(e *field.Element) [5]uint64 { return *(*[5]uint64)(unsafe.Pointer(e)) }

func pkSet(e *field.Element, l [5]uint64) { *(*[5]uint64)(unsafe.Pointer(e)) = l }

// pkElems is the Lean constructor of x's type and x's coordinates in
// declaration order.
func pkElems(x any) (string, []*field.Element) {
	if p, ok := x.(*Point); ok {
		return "pointV", []*field.Element{&p.x, &p.y, &p.z, &p.t}
	}
	if p, ok := x.(*projP1xP1); ok {
		return "p1xp1V", []*field.Element{&p.X, &p.Y, &p.Z, &p.T}
	}
	if p, ok := x.(*projP2); ok {
		return "p2V", []*field.Element{&p.X, &p.Y, &p.Z}
	}
	if p, ok := x.(*projCached); ok {
		return "cachedV", []*field.Element{&p.YplusX, &p.YminusX, &p.Z, &p.T2d}
	}
	if p, ok := x.(*affineCached); ok {
		return "affineV", []*field.Element{&p.YplusX, &p.YminusX, &p.T2d}
	}
	panic("pk: not an operand type")
}

// pkVal is an operand's value: its type's constructor and its limbs.
type pkVal struct {
	ctor string
	els  [][5]uint64
}

func pkOf(x any) pkVal {
	c, es := pkElems(x)
	v := pkVal{ctor: c}
	for _, e := range es {
		v.els = append(v.els, pkL(e))
	}
	return v
}

// pkNew is a fresh object holding v.
func pkNew(v pkVal) any {
	var x any
	if v.ctor == "pointV" {
		x = new(Point)
	} else if v.ctor == "p1xp1V" {
		x = new(projP1xP1)
	} else if v.ctor == "p2V" {
		x = new(projP2)
	} else if v.ctor == "cachedV" {
		x = new(projCached)
	} else if v.ctor == "affineV" {
		x = new(affineCached)
	} else {
		panic("pk: unknown constructor " + v.ctor)
	}
	_, es := pkElems(x)
	for i, e := range es {
		pkSet(e, v.els[i])
	}
	return x
}

func (v pkVal) lean() string {
	ps := make([]string, len(v.els))
	for i, l := range v.els {
		ps[i] = fmt.Sprintf("#v[%d, %d, %d, %d, %d]", l[0], l[1], l[2], l[3], l[4])
	}
	return v.ctor + " [" + strings.Join(ps, ", ") + "]"
}

// pkCall runs method m with a[k] the operand pointer argument k points to
// (a[0] the receiver) and extra the int arguments that follow.
func pkCall(m string, a []any, extra []int) any {
	if m == "NewIdentityPoint" {
		return NewIdentityPoint()
	} else if m == "NewGeneratorPoint" {
		return NewGeneratorPoint()
	} else if m == "projP2.Zero" {
		return a[0].(*projP2).Zero()
	} else if m == "projCached.Zero" {
		return a[0].(*projCached).Zero()
	} else if m == "affineCached.Zero" {
		return a[0].(*affineCached).Zero()
	} else if m == "Point.Set" {
		return a[0].(*Point).Set(a[1].(*Point))
	} else if m == "projP2.FromP1xP1" {
		return a[0].(*projP2).FromP1xP1(a[1].(*projP1xP1))
	} else if m == "projP2.FromP3" {
		return a[0].(*projP2).FromP3(a[1].(*Point))
	} else if m == "Point.fromP1xP1" {
		return a[0].(*Point).fromP1xP1(a[1].(*projP1xP1))
	} else if m == "Point.fromP2" {
		return a[0].(*Point).fromP2(a[1].(*projP2))
	} else if m == "projCached.FromP3" {
		return a[0].(*projCached).FromP3(a[1].(*Point))
	} else if m == "affineCached.FromP3" {
		return a[0].(*affineCached).FromP3(a[1].(*Point))
	} else if m == "Point.Add" {
		return a[0].(*Point).Add(a[1].(*Point), a[2].(*Point))
	} else if m == "Point.Subtract" {
		return a[0].(*Point).Subtract(a[1].(*Point), a[2].(*Point))
	} else if m == "projP1xP1.Add" {
		return a[0].(*projP1xP1).Add(a[1].(*Point), a[2].(*projCached))
	} else if m == "projP1xP1.Sub" {
		return a[0].(*projP1xP1).Sub(a[1].(*Point), a[2].(*projCached))
	} else if m == "projP1xP1.AddAffine" {
		return a[0].(*projP1xP1).AddAffine(a[1].(*Point), a[2].(*affineCached))
	} else if m == "projP1xP1.SubAffine" {
		return a[0].(*projP1xP1).SubAffine(a[1].(*Point), a[2].(*affineCached))
	} else if m == "projP1xP1.Double" {
		return a[0].(*projP1xP1).Double(a[1].(*projP2))
	} else if m == "Point.Negate" {
		return a[0].(*Point).Negate(a[1].(*Point))
	} else if m == "Point.Equal" {
		return a[0].(*Point).Equal(a[1].(*Point))
	} else if m == "projCached.Select" {
		return a[0].(*projCached).Select(a[1].(*projCached), a[2].(*projCached), extra[0])
	} else if m == "affineCached.Select" {
		return a[0].(*affineCached).Select(a[1].(*affineCached), a[2].(*affineCached), extra[0])
	} else if m == "projCached.CondNeg" {
		return a[0].(*projCached).CondNeg(extra[0])
	} else if m == "affineCached.CondNeg" {
		return a[0].(*affineCached).CondNeg(extra[0])
	} else if m == "checkInitialized" {
		ps := make([]*Point, len(a))
		for i := range a {
			ps[i] = a[i].(*Point)
		}
		checkInitialized(ps...)
		return nil
	}
	panic("pk: unknown method " + m)
}

type pkGen struct {
	defs  strings.Builder
	b     strings.Builder
	ids   strings.Builder
	vals  map[string]pkVal
	names map[string]string
	count map[string]int
	order []string
	t     *testing.T
}

// def records operand name, holding x's current value.
func (g *pkGen) def(name, doc string, x any) {
	if _, ok := g.vals[name]; ok {
		g.t.Fatalf("operand %s defined twice", name)
	}
	v := pkOf(x)
	g.vals[name] = v
	if _, ok := g.names[v.lean()]; !ok {
		g.names[v.lean()] = name
	}
	fmt.Fprintf(&g.defs, "/-- %s. -/\ndef %s : GoValue :=\n  %s\n\n", doc, name, v.lean())
}

// ref is the name of an operand holding v, or v written out.
func (g *pkGen) ref(v pkVal) string {
	if n, ok := g.names[v.lean()]; ok {
		return n
	}
	return "(" + v.lean() + ")"
}

func (g *pkGen) get(name string) pkVal {
	v, ok := g.vals[name]
	if !ok {
		g.t.Fatalf("no operand %s", name)
	}
	return v
}

func pkInts(xs []int) string {
	p := make([]string, len(xs))
	for i, x := range xs {
		p[i] = fmt.Sprint(x)
	}
	return "[" + strings.Join(p, ", ") + "]"
}

func pkExtra(xs []int) string {
	p := make([]string, len(xs))
	for i, x := range xs {
		p[i] = fmt.Sprintf(".i64 %d", x)
	}
	return "[" + strings.Join(p, ", ") + "]"
}

// run calls m on fresh copies of the operands ops, pointer argument k
// pointing to ops[refs[k]]. It returns the objects, what m returned, and the
// panic's message if it panicked.
func (g *pkGen) run(m string, ops []string, refs []int, extra []int) (objs []any, ret any, msg string, panicked bool) {
	objs = make([]any, len(ops))
	for i, n := range ops {
		objs[i] = pkNew(g.get(n))
	}
	a := make([]any, len(refs))
	for k, r := range refs {
		a[k] = objs[r]
	}
	func() {
		defer func() {
			if r := recover(); r != nil {
				panicked = true
				msg = fmt.Sprint(r)
			}
		}()
		ret = pkCall(m, a, extra)
	}()
	return
}

// vec emits one vector of m. ctl, for a call that panics, is the control
// call's operands (same refs and extra), which must return.
func (g *pkGen) vec(m, comment string, ops []string, refs []int, extra []int, ctl []string) {
	if _, ok := g.count[m]; !ok {
		g.order = append(g.order, m)
	}
	g.count[m]++
	id := fmt.Sprintf("%s/%d", m, g.count[m])
	objs, ret, msg, panicked := g.run(m, ops, refs, extra)
	opsL := "[" + strings.Join(ops, ", ") + "]"
	var prop string
	if panicked {
		if ctl == nil {
			g.t.Fatalf("%s panicked (%s) with no control", id, msg)
		}
		if _, _, cm, cp := g.run(m, ctl, refs, extra); cp {
			g.t.Fatalf("%s: the control call panicked too (%s)", id, cm)
		}
		ctlL := "[" + strings.Join(ctl, ", ") + "]"
		if m == "checkInitialized" {
			prop = fmt.Sprintf("checkInitPanic edPointProg %s %s %s = some %q", opsL, pkInts(refs), ctlL, msg)
		} else {
			prop = fmt.Sprintf("pointPanic edPointProg %q %s %s %s %s = some %q", m, opsL, pkInts(refs), pkExtra(extra), ctlL, msg)
		}
	} else {
		if ctl != nil {
			g.t.Fatalf("%s returned but has a control", id)
		}
		after := make([]string, len(objs))
		for i, o := range objs {
			after[i] = g.ref(pkOf(o))
		}
		afterL := "[" + strings.Join(after, ", ") + "]"
		if m == "NewIdentityPoint" || m == "NewGeneratorPoint" {
			prop = fmt.Sprintf("pointNew edPointProg %q = some %s", m, g.ref(pkOf(ret)))
		} else if m == "checkInitialized" {
			prop = fmt.Sprintf("checkInit edPointProg %s %s = some %s", opsL, pkInts(refs), afterL)
		} else if m == "Point.Equal" {
			prop = fmt.Sprintf("pointCallRet edPointProg %q %s %s %s = some (.i64 %d, %s)", m, opsL, pkInts(refs), pkExtra(extra), ret.(int), afterL)
		} else {
			if ret != objs[refs[0]] {
				g.t.Fatalf("%s did not return its receiver", id)
			}
			prop = fmt.Sprintf("pointCall edPointProg %q %s %s %s = some %s", m, opsL, pkInts(refs), pkExtra(extra), afterL)
		}
	}
	fmt.Fprintf(&g.b, "-- %s: %s\n#guard %s\n", id, comment, prop)
	fmt.Fprintf(&g.ids, "%s\t%s\n", id, prop)
}

func (g *pkGen) section(m string) {
	fmt.Fprintf(&g.b, "\n/-! ### `%s` -/\n\n", m)
}

func TestGenPointsKAT(t *testing.T) {
	out := os.Getenv("KAT_OUT")
	if out == "" {
		t.Skip("KAT_OUT not set")
	}
	var one, zero field.Element
	one.One()
	zero.Zero()
	if pkL(&one) != [5]uint64{1, 0, 0, 0, 0} || pkL(&zero) != [5]uint64{} {
		t.Fatalf("field.Element is not laid out as [5]uint64: One %v, Zero %v", pkL(&one), pkL(&zero))
	}
	g := &pkGen{vals: map[string]pkVal{}, names: map[string]string{}, count: map[string]int{}, t: t}

	// Points.
	g.def("pId", "`identity`, the package variable, as `SetBytes` left it (x and t the limbs of p)", identity)
	g.def("pG1", "`generator`, the package variable", generator)
	gk := []*Point{nil, generator}
	for k := 2; k <= 8; k++ {
		gk = append(gk, new(Point).Add(gk[k-1], generator))
		g.def(fmt.Sprintf("pG%d", k), fmt.Sprintf("%d·generator, as `new(Point).Add(%d·generator, generator)` leaves it", k, k-1), gk[k])
	}
	negG := new(Point).Negate(generator)
	g.def("pNegG1", "-generator, `new(Point).Negate(generator)`", negG)
	g.def("pNegG3", "-3·generator, `new(Point).Negate(3·generator)`", new(Point).Negate(gk[3]))
	g.def("pG3b", "3·generator as `new(Point).Subtract(5·generator, 2·generator)` leaves it", new(Point).Subtract(gk[5], gk[2]))
	scale := func(p *Point, l [5]uint64) *Point {
		var s field.Element
		pkSet(&s, l)
		r := new(Point)
		r.x.Multiply(&p.x, &s)
		r.y.Multiply(&p.y, &s)
		r.z.Multiply(&p.z, &s)
		r.t.Multiply(&p.t, &s)
		return r
	}
	g.def("pG1s", "generator with every coordinate multiplied by the field element 12345 (another Z)", scale(generator, [5]uint64{12345, 0, 0, 0, 0}))
	g.def("pG5s", "5·generator with every coordinate multiplied by a field element with five nonzero limbs", scale(gk[5], [5]uint64{0x1234567, 0x7654321, 0x55555, 0xaaaaa, 0x3}))
	idR := new(Point)
	idR.x.Zero()
	idR.y.One()
	idR.z.One()
	idR.t.Zero()
	g.def("pIdR", "the identity with every limb of x and t zero: (0, 1, 1, 0)", idR)
	g.def("pU", "the zero value of `Point`, not initialized", new(Point))
	ux := new(Point)
	ux.z.One()
	ux.t.One()
	g.def("pUx", "x and y zero, z and t one: still uninitialized to `checkInitialized`", ux)
	y0 := new(Point)
	y0.x.One()
	y0.z.One()
	g.def("pY0", "x one, y zero, z one, t zero: not on the curve, but initialized to `checkInitialized`", y0)

	// projCached, affineCached, projP2, projP1xP1.
	g.def("cU", "the zero value of `projCached`", new(projCached))
	g.def("cG1", "`new(projCached).FromP3(generator)`", new(projCached).FromP3(generator))
	g.def("cG2", "`new(projCached).FromP3(2·generator)`", new(projCached).FromP3(gk[2]))
	g.def("cG5", "`new(projCached).FromP3(5·generator)`", new(projCached).FromP3(gk[5]))
	g.def("cId", "`new(projCached).FromP3(identity)`", new(projCached).FromP3(identity))
	g.def("aU", "the zero value of `affineCached`", new(affineCached))
	g.def("aG1", "`new(affineCached).FromP3(generator)`", new(affineCached).FromP3(generator))
	g.def("aG2", "`new(affineCached).FromP3(2·generator)`", new(affineCached).FromP3(gk[2]))
	g.def("aG5", "`new(affineCached).FromP3(5·generator)`", new(affineCached).FromP3(gk[5]))
	g.def("aId", "`new(affineCached).FromP3(identity)`", new(affineCached).FromP3(identity))
	g.def("p2U", "the zero value of `projP2`", new(projP2))
	g.def("p2G1", "`new(projP2).FromP3(generator)`", new(projP2).FromP3(generator))
	g.def("p2G3", "`new(projP2).FromP3(3·generator)`", new(projP2).FromP3(gk[3]))
	g.def("p2Id", "`new(projP2).FromP3(identity)`", new(projP2).FromP3(identity))
	g.def("xU", "the zero value of `projP1xP1`", new(projP1xP1))
	g.def("xG12", "`new(projP1xP1).Add(generator, new(projCached).FromP3(2·generator))`", new(projP1xP1).Add(generator, new(projCached).FromP3(gk[2])))
	g.def("xG34", "`new(projP1xP1).Sub(3·generator, new(projCached).FromP3(4·generator))`", new(projP1xP1).Sub(gk[3], new(projCached).FromP3(gk[4])))
	g.def("xD3", "`new(projP1xP1).Double(new(projP2).FromP3(3·generator))`", new(projP1xP1).Double(new(projP2).FromP3(gk[3])))

	S := func(xs ...string) []string { return xs }
	I := func(xs ...int) []int { return xs }
	msgCtl := func(xs ...string) []string { return xs }

	// Constructors.
	g.section("NewIdentityPoint")
	g.vec("NewIdentityPoint", "a fresh copy of identity", nil, nil, nil, nil)
	g.section("NewGeneratorPoint")
	g.vec("NewGeneratorPoint", "a fresh copy of generator", nil, nil, nil, nil)
	g.section("projP2.Zero")
	g.vec("projP2.Zero", "zero receiver", S("p2U"), I(0), nil, nil)
	g.vec("projP2.Zero", "receiver holding 3·generator", S("p2G3"), I(0), nil, nil)
	g.section("projCached.Zero")
	g.vec("projCached.Zero", "zero receiver", S("cU"), I(0), nil, nil)
	g.vec("projCached.Zero", "receiver holding 5·generator", S("cG5"), I(0), nil, nil)
	g.section("affineCached.Zero")
	g.vec("affineCached.Zero", "zero receiver", S("aU"), I(0), nil, nil)
	g.vec("affineCached.Zero", "receiver holding 5·generator", S("aG5"), I(0), nil, nil)

	// Assignment.
	g.section("Point.Set")
	g.vec("Point.Set", "zero receiver, u = generator", S("pU", "pG1"), I(0, 1), nil, nil)
	g.vec("Point.Set", "v = 2·generator, u = 5·generator: every coordinate differs", S("pG2", "pG5"), I(0, 1), nil, nil)
	g.vec("Point.Set", "v = identity, u = 3·generator", S("pId", "pG3"), I(0, 1), nil, nil)
	g.vec("Point.Set", "v = 4·generator, u = identity", S("pG4", "pId"), I(0, 1), nil, nil)
	g.vec("Point.Set", "v.Set(v), v = 3·generator", S("pG3"), I(0, 0), nil, nil)

	// Conversions.
	g.section("projP2.FromP1xP1")
	g.vec("projP2.FromP1xP1", "zero receiver", S("p2U", "xG12"), I(0, 1), nil, nil)
	g.vec("projP2.FromP1xP1", "receiver holding generator", S("p2G1", "xD3"), I(0, 1), nil, nil)
	g.vec("projP2.FromP1xP1", "receiver holding 3·generator", S("p2G3", "xG34"), I(0, 1), nil, nil)
	g.section("projP2.FromP3")
	g.vec("projP2.FromP3", "zero receiver, generator", S("p2U", "pG1"), I(0, 1), nil, nil)
	g.vec("projP2.FromP3", "receiver holding generator, 4·generator", S("p2G1", "pG4"), I(0, 1), nil, nil)
	g.vec("projP2.FromP3", "zero receiver, identity", S("p2U", "pId"), I(0, 1), nil, nil)
	g.section("Point.fromP1xP1")
	g.vec("Point.fromP1xP1", "zero receiver", S("pU", "xG12"), I(0, 1), nil, nil)
	g.vec("Point.fromP1xP1", "receiver holding generator", S("pG1", "xD3"), I(0, 1), nil, nil)
	g.vec("Point.fromP1xP1", "receiver holding 2·generator", S("pG2", "xG34"), I(0, 1), nil, nil)
	g.section("Point.fromP2")
	g.vec("Point.fromP2", "zero receiver", S("pU", "p2G1"), I(0, 1), nil, nil)
	g.vec("Point.fromP2", "receiver holding 5·generator", S("pG5", "p2G3"), I(0, 1), nil, nil)
	g.vec("Point.fromP2", "receiver holding generator, identity", S("pG1", "p2Id"), I(0, 1), nil, nil)
	g.section("projCached.FromP3")
	g.vec("projCached.FromP3", "zero receiver, generator", S("cU", "pG1"), I(0, 1), nil, nil)
	g.vec("projCached.FromP3", "receiver holding generator, 3·generator", S("cG1", "pG3"), I(0, 1), nil, nil)
	g.vec("projCached.FromP3", "zero receiver, identity", S("cU", "pId"), I(0, 1), nil, nil)
	g.vec("projCached.FromP3", "receiver holding 2·generator, generator scaled", S("cG2", "pG1s"), I(0, 1), nil, nil)
	g.section("affineCached.FromP3")
	g.vec("affineCached.FromP3", "zero receiver, generator", S("aU", "pG1"), I(0, 1), nil, nil)
	g.vec("affineCached.FromP3", "receiver holding generator, 3·generator", S("aG1", "pG3"), I(0, 1), nil, nil)
	g.vec("affineCached.FromP3", "zero receiver, identity", S("aU", "pId"), I(0, 1), nil, nil)
	g.vec("affineCached.FromP3", "zero receiver, generator scaled: the same affine point as generator", S("aU", "pG1s"), I(0, 1), nil, nil)

	// Addition and subtraction of Points.
	for _, m := range []string{"Point.Add", "Point.Subtract"} {
		g.section(m)
		f := strings.TrimPrefix(m, "Point.")
		g.vec(m, "zero receiver, identity and generator", S("pU", "pId", "pG1"), I(0, 1, 2), nil, nil)
		g.vec(m, "zero receiver, generator and identity", S("pU", "pG1", "pId"), I(0, 1, 2), nil, nil)
		g.vec(m, "zero receiver, p and p, p = generator", S("pU", "pG1", "pG1"), I(0, 1, 2), nil, nil)
		g.vec(m, "zero receiver, p and -p, p = generator", S("pU", "pG1", "pNegG1"), I(0, 1, 2), nil, nil)
		g.vec(m, "zero receiver, p and -p, p = 3·generator", S("pU", "pG3", "pNegG3"), I(0, 1, 2), nil, nil)
		g.vec(m, "receiver 2·generator, 3·generator and 5·generator", S("pG2", "pG3", "pG5"), I(0, 1, 2), nil, nil)
		g.vec(m, "receiver 8·generator, 7·generator and generator scaled", S("pG8", "pG7", "pG1s"), I(0, 1, 2), nil, nil)
		g.vec(m, "zero receiver, 6·generator and 5·generator scaled", S("pU", "pG6", "pG5s"), I(0, 1, 2), nil, nil)
		g.vec(m, "zero receiver, the identity with zero limbs in x and 2·generator", S("pU", "pIdR", "pG2"), I(0, 1, 2), nil, nil)
		g.vec(m, "zero receiver, 2·generator and the identity with zero limbs in x", S("pU", "pG2", "pIdR"), I(0, 1, 2), nil, nil)
		g.vec(m, "v."+f+"(v, v), v = 3·generator", S("pG3"), I(0, 0, 0), nil, nil)
		g.vec(m, "v."+f+"(v, q), v = 3·generator, q = 2·generator", S("pG3", "pG2"), I(0, 0, 1), nil, nil)
		g.vec(m, "v."+f+"(p, v), v = 3·generator, p = 2·generator", S("pG3", "pG2"), I(0, 1, 0), nil, nil)
		g.vec(m, "v."+f+"(p, p), v = 3·generator, p = 2·generator", S("pG3", "pG2"), I(0, 1, 1), nil, nil)
		g.vec(m, "first operand uninitialized: panics", S("pG1", "pU", "pG2"), I(0, 1, 2), nil, msgCtl("pG1", "pG1", "pG2"))
		g.vec(m, "second operand uninitialized: panics", S("pG1", "pG2", "pU"), I(0, 1, 2), nil, msgCtl("pG1", "pG2", "pG1"))
		g.vec(m, "first operand with x and y zero, z and t one: panics", S("pG1", "pUx", "pG2"), I(0, 1, 2), nil, msgCtl("pG1", "pG1", "pG2"))
		g.vec(m, "v."+f+"(v, v) with v uninitialized: panics", S("pU"), I(0, 0, 0), nil, msgCtl("pG1"))
	}

	// projP1xP1 additions and doubling.
	for _, m := range []string{"projP1xP1.Add", "projP1xP1.Sub"} {
		g.section(m)
		g.vec(m, "zero receiver, generator and cached 2·generator", S("xU", "pG1", "cG2"), I(0, 1, 2), nil, nil)
		g.vec(m, "receiver holding a result, 3·generator and cached 5·generator", S("xG12", "pG3", "cG5"), I(0, 1, 2), nil, nil)
		g.vec(m, "zero receiver, identity and cached generator", S("xU", "pId", "cG1"), I(0, 1, 2), nil, nil)
		g.vec(m, "zero receiver, generator and cached identity", S("xU", "pG1", "cId"), I(0, 1, 2), nil, nil)
		g.vec(m, "zero receiver, generator scaled and cached generator", S("xU", "pG1s", "cG1"), I(0, 1, 2), nil, nil)
	}
	for _, m := range []string{"projP1xP1.AddAffine", "projP1xP1.SubAffine"} {
		g.section(m)
		g.vec(m, "zero receiver, generator and affine 2·generator", S("xU", "pG1", "aG2"), I(0, 1, 2), nil, nil)
		g.vec(m, "receiver holding a result, 3·generator and affine 5·generator", S("xG12", "pG3", "aG5"), I(0, 1, 2), nil, nil)
		g.vec(m, "zero receiver, identity and affine generator", S("xU", "pId", "aG1"), I(0, 1, 2), nil, nil)
		g.vec(m, "zero receiver, generator and affine identity", S("xU", "pG1", "aId"), I(0, 1, 2), nil, nil)
		g.vec(m, "zero receiver, generator scaled and affine generator", S("xU", "pG1s", "aG1"), I(0, 1, 2), nil, nil)
	}
	g.section("projP1xP1.Double")
	g.vec("projP1xP1.Double", "zero receiver, generator", S("xU", "p2G1"), I(0, 1), nil, nil)
	g.vec("projP1xP1.Double", "receiver holding a result, 3·generator", S("xG12", "p2G3"), I(0, 1), nil, nil)
	g.vec("projP1xP1.Double", "zero receiver, identity", S("xU", "p2Id"), I(0, 1), nil, nil)

	// Negation.
	g.section("Point.Negate")
	g.vec("Point.Negate", "zero receiver, generator", S("pU", "pG1"), I(0, 1), nil, nil)
	g.vec("Point.Negate", "receiver 2·generator, identity", S("pG2", "pId"), I(0, 1), nil, nil)
	g.vec("Point.Negate", "zero receiver, the identity with zero limbs in x", S("pU", "pIdR"), I(0, 1), nil, nil)
	g.vec("Point.Negate", "zero receiver, x one and y zero", S("pU", "pY0"), I(0, 1), nil, nil)
	g.vec("Point.Negate", "v.Negate(v), v = 3·generator", S("pG3"), I(0, 0), nil, nil)
	g.vec("Point.Negate", "operand uninitialized: panics", S("pG1", "pU"), I(0, 1), nil, msgCtl("pG1", "pG1"))
	g.vec("Point.Negate", "operand with x and y zero, z and t one: panics", S("pG1", "pUx"), I(0, 1), nil, msgCtl("pG1", "pG1"))
	g.vec("Point.Negate", "v.Negate(v) with v uninitialized: panics", S("pU"), I(0, 0), nil, msgCtl("pG1"))

	// Equality.
	g.section("Point.Equal")
	g.vec("Point.Equal", "generator and generator", S("pG1", "pG1"), I(0, 1), nil, nil)
	g.vec("Point.Equal", "generator and generator scaled by 12345", S("pG1", "pG1s"), I(0, 1), nil, nil)
	g.vec("Point.Equal", "generator scaled and generator", S("pG1s", "pG1"), I(0, 1), nil, nil)
	g.vec("Point.Equal", "5·generator and 5·generator scaled", S("pG5", "pG5s"), I(0, 1), nil, nil)
	g.vec("Point.Equal", "3·generator and 5·generator - 2·generator", S("pG3", "pG3b"), I(0, 1), nil, nil)
	g.vec("Point.Equal", "identity and the identity with zero limbs in x", S("pId", "pIdR"), I(0, 1), nil, nil)
	g.vec("Point.Equal", "generator and 2·generator", S("pG1", "pG2"), I(0, 1), nil, nil)
	g.vec("Point.Equal", "generator and -generator", S("pG1", "pNegG1"), I(0, 1), nil, nil)
	g.vec("Point.Equal", "generator scaled and 2·generator", S("pG1s", "pG2"), I(0, 1), nil, nil)
	g.vec("Point.Equal", "v.Equal(v), v = 2·generator", S("pG2"), I(0, 0), nil, nil)
	g.vec("Point.Equal", "receiver uninitialized: panics", S("pU", "pG1"), I(0, 1), nil, msgCtl("pG1", "pG1"))
	g.vec("Point.Equal", "argument uninitialized: panics", S("pG1", "pU"), I(0, 1), nil, msgCtl("pG1", "pG1"))
	g.vec("Point.Equal", "argument with x and y zero, z and t one: panics", S("pG1", "pUx"), I(0, 1), nil, msgCtl("pG1", "pG1"))
	g.vec("Point.Equal", "v.Equal(v) with v uninitialized: panics", S("pU"), I(0, 0), nil, msgCtl("pG1"))

	// Constant-time operations.
	for _, s := range []struct{ m, u, a, b string }{
		{"projCached.Select", "cU", "cG1", "cG2"},
		{"affineCached.Select", "aU", "aG1", "aG2"},
	} {
		g.section(s.m)
		for _, c := range []int{0, 1} {
			g.vec(s.m, fmt.Sprintf("zero receiver, cond %d", c), S(s.u, s.a, s.b), I(0, 1, 2), I(c), nil)
		}
		for _, c := range []int{0, 1} {
			g.vec(s.m, fmt.Sprintf("v.Select(v, b, %d)", c), S(s.a, s.b), I(0, 0, 1), I(c), nil)
		}
		for _, c := range []int{0, 1} {
			g.vec(s.m, fmt.Sprintf("v.Select(a, v, %d)", c), S(s.a, s.b), I(0, 1, 0), I(c), nil)
		}
		g.vec(s.m, "v.Select(v, v, 1)", S(s.a), I(0, 0, 0), I(1), nil)
	}
	for _, s := range []struct{ m, g1, id, u string }{
		{"projCached.CondNeg", "cG1", "cId", "cG5"},
		{"affineCached.CondNeg", "aG1", "aId", "aG5"},
	} {
		g.section(s.m)
		for _, c := range []int{0, 1} {
			g.vec(s.m, fmt.Sprintf("generator, cond %d", c), S(s.g1), I(0), I(c), nil)
		}
		for _, c := range []int{0, 1} {
			g.vec(s.m, fmt.Sprintf("5·generator, cond %d", c), S(s.u), I(0), I(c), nil)
		}
		g.vec(s.m, "identity, cond 1", S(s.id), I(0), I(1), nil)
	}

	// checkInitialized, called directly with the slice of its arguments.
	g.section("checkInitialized")
	g.vec("checkInitialized", "generator", S("pG1"), I(0), nil, nil)
	g.vec("checkInitialized", "generator, 2·generator", S("pG1", "pG2"), I(0, 1), nil, nil)
	g.vec("checkInitialized", "identity, generator, 8·generator", S("pId", "pG1", "pG8"), I(0, 1, 2), nil, nil)
	g.vec("checkInitialized", "the identity with zero limbs in x", S("pIdR"), I(0), nil, nil)
	g.vec("checkInitialized", "x one, y zero", S("pY0"), I(0), nil, nil)
	g.vec("checkInitialized", "generator twice", S("pG1"), I(0, 0), nil, nil)
	g.vec("checkInitialized", "uninitialized: panics", S("pU"), I(0), nil, msgCtl("pG1"))
	g.vec("checkInitialized", "generator, then uninitialized: panics", S("pG1", "pU"), I(0, 1), nil, msgCtl("pG1", "pG2"))
	g.vec("checkInitialized", "x and y zero, z and t one: panics", S("pUx"), I(0), nil, msgCtl("pG1"))

	if err := os.WriteFile(out, []byte(g.defs.String()+g.b.String()), 0o644); err != nil {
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
