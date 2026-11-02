// Copied into crypto/internal/fips140/edwards25519 by tools/gen-tables-kat.sh
// for the duration of one run, and removed afterwards. It prints the
// known-answer vectors of Tests/TablesKAT.lean: the six lookup-table
// functions of tables.go in scope (the four FromP3 methods and the two
// SelectInto methods of the NAF tables), run on operands built by the
// package's own code, with the package's own code computing every expected
// value. It is built with the `purego` tag, so the generic field files
// pinned in reference/go1.24.7/ are the ones compiled.
//
// An operand is a Point, projCached or affineCached, written as the limbs of
// its field.Element coordinates in declaration order, or a table, written as
// its array of projCached or affineCached elements. The limbs are unexported
// in package field, so they are read through unsafe.Pointer as the [5]uint64
// the struct is laid out as; the test first checks that on elements the
// field package sets itself.
//
// Every vector names its operands, the operand each pointer argument points
// to, the int8 argument of SelectInto, and the value of every operand after
// the call, which Go computes here. A SelectInto whose index is out of range
// panics with Go's run-time error; it is written with a control call, the
// same call with an index in range, which must return.
//
// A file placed in a fips140 package must not use a switch with many cases
// (the FIPS linker refuses the jump table), so dispatch is by if chains.
package edwards25519

import (
	"fmt"
	"os"
	"runtime"
	"strings"
	"testing"
	"unsafe"

	"crypto/internal/fips140/edwards25519/field"
)

func tkL(e *field.Element) [5]uint64 { return *(*[5]uint64)(unsafe.Pointer(e)) }

func tkElems(es ...*field.Element) string {
	ps := make([]string, len(es))
	for i, e := range es {
		l := tkL(e)
		ps[i] = fmt.Sprintf("#v[%d, %d, %d, %d, %d]", l[0], l[1], l[2], l[3], l[4])
	}
	return "[" + strings.Join(ps, ", ") + "]"
}

func tkCached(p *projCached) string {
	return "cachedV " + tkElems(&p.YplusX, &p.YminusX, &p.Z, &p.T2d)
}

func tkAffine(p *affineCached) string {
	return "affineV " + tkElems(&p.YplusX, &p.YminusX, &p.T2d)
}

func tkTable(es []string) string {
	return "tableValue\n    [" + strings.Join(es, ",\n     ") + "]"
}

// tkLean is the Lean value of the operand x.
func tkLean(x any) string {
	if p, ok := x.(*Point); ok {
		return "pointV " + tkElems(&p.x, &p.y, &p.z, &p.t)
	}
	if p, ok := x.(*projCached); ok {
		return tkCached(p)
	}
	if p, ok := x.(*affineCached); ok {
		return tkAffine(p)
	}
	if t, ok := x.(*projLookupTable); ok {
		es := make([]string, len(t.points))
		for i := range t.points {
			es[i] = tkCached(&t.points[i])
		}
		return tkTable(es)
	}
	if t, ok := x.(*nafLookupTable5); ok {
		es := make([]string, len(t.points))
		for i := range t.points {
			es[i] = tkCached(&t.points[i])
		}
		return tkTable(es)
	}
	if t, ok := x.(*affineLookupTable); ok {
		es := make([]string, len(t.points))
		for i := range t.points {
			es[i] = tkAffine(&t.points[i])
		}
		return tkTable(es)
	}
	if t, ok := x.(*nafLookupTable8); ok {
		es := make([]string, len(t.points))
		for i := range t.points {
			es[i] = tkAffine(&t.points[i])
		}
		return tkTable(es)
	}
	panic("tk: not an operand type")
}

// tkCopy is a fresh object holding x's value. Every operand type is a
// struct of arrays, with no pointer in it, so a copy of the struct is a deep
// copy.
func tkCopy(x any) any {
	if p, ok := x.(*Point); ok {
		c := *p
		return &c
	}
	if p, ok := x.(*projCached); ok {
		c := *p
		return &c
	}
	if p, ok := x.(*affineCached); ok {
		c := *p
		return &c
	}
	if p, ok := x.(*projLookupTable); ok {
		c := *p
		return &c
	}
	if p, ok := x.(*affineLookupTable); ok {
		c := *p
		return &c
	}
	if p, ok := x.(*nafLookupTable5); ok {
		c := *p
		return &c
	}
	if p, ok := x.(*nafLookupTable8); ok {
		c := *p
		return &c
	}
	panic("tk: not an operand type")
}

// tkCall runs method m with a[k] the operand pointer argument k points to
// (a[0] the receiver) and x the int8 argument of SelectInto.
func tkCall(m string, a []any, x []int8) {
	if m == "projLookupTable.FromP3" {
		a[0].(*projLookupTable).FromP3(a[1].(*Point))
	} else if m == "affineLookupTable.FromP3" {
		a[0].(*affineLookupTable).FromP3(a[1].(*Point))
	} else if m == "nafLookupTable5.FromP3" {
		a[0].(*nafLookupTable5).FromP3(a[1].(*Point))
	} else if m == "nafLookupTable8.FromP3" {
		a[0].(*nafLookupTable8).FromP3(a[1].(*Point))
	} else if m == "nafLookupTable5.SelectInto" {
		a[0].(*nafLookupTable5).SelectInto(a[1].(*projCached), x[0])
	} else if m == "nafLookupTable8.SelectInto" {
		a[0].(*nafLookupTable8).SelectInto(a[1].(*affineCached), x[0])
	} else {
		panic("tk: unknown method " + m)
	}
}

type tkGen struct {
	defs  strings.Builder
	b     strings.Builder
	ids   strings.Builder
	vals  map[string]any
	names map[string]string
	count map[string]int
	order []string
	hint  []string
	t     *testing.T
}

// def records operand name, holding x's current value.
func (g *tkGen) def(name, doc string, x any) {
	if _, ok := g.vals[name]; ok {
		g.t.Fatalf("operand %s defined twice", name)
	}
	g.vals[name] = tkCopy(x)
	v := tkLean(x)
	if _, ok := g.names[v]; !ok {
		g.names[v] = name
	}
	fmt.Fprintf(&g.defs, "/-- %s. -/\ndef %s : GoValue :=\n  %s\n\n", doc, name, v)
}

// ref is the name of an operand holding x's value, or the value written out.
// Where two operands hold the same value, the section's own (`hint`) is
// named first.
func (g *tkGen) ref(x any) string {
	v := tkLean(x)
	for _, n := range g.hint {
		if tkLean(g.get(n)) == v {
			return n
		}
	}
	if n, ok := g.names[v]; ok {
		return n
	}
	return "(" + strings.ReplaceAll(v, "\n", "\n  ") + ")"
}

func (g *tkGen) get(name string) any {
	v, ok := g.vals[name]
	if !ok {
		g.t.Fatalf("no operand %s", name)
	}
	return v
}

func tkInts(xs []int) string {
	p := make([]string, len(xs))
	for i, x := range xs {
		p[i] = fmt.Sprint(x)
	}
	return "[" + strings.Join(p, ", ") + "]"
}

func tkExtra(xs []int8) string {
	p := make([]string, len(xs))
	for i, x := range xs {
		if x < 0 {
			p[i] = fmt.Sprintf(".i8 (%d)", x)
		} else {
			p[i] = fmt.Sprintf(".i8 %d", x)
		}
	}
	return "[" + strings.Join(p, ", ") + "]"
}

// run calls m on fresh copies of the operands ops, pointer argument k
// pointing to ops[refs[k]]. It returns the objects, and the run-time error's
// message if it panicked.
func (g *tkGen) run(m string, ops []string, refs []int, x []int8) (objs []any, msg string, panicked bool) {
	objs = make([]any, len(ops))
	for i, n := range ops {
		objs[i] = tkCopy(g.get(n))
	}
	a := make([]any, len(refs))
	for k, r := range refs {
		a[k] = objs[r]
	}
	func() {
		defer func() {
			if r := recover(); r != nil {
				panicked = true
				e, ok := r.(runtime.Error)
				if !ok {
					g.t.Fatalf("%s panicked with %v, not a run-time error", m, r)
				}
				msg = e.Error()
			}
		}()
		tkCall(m, a, x)
	}()
	return
}

// vec emits one vector of m. ctl, for a call that panics, is the control
// call's int8 argument (same operands), which must return.
func (g *tkGen) vec(m, comment string, ops []string, refs []int, x []int8, ctl []int8) {
	if _, ok := g.count[m]; !ok {
		g.order = append(g.order, m)
	}
	g.count[m]++
	id := fmt.Sprintf("%s/%d", m, g.count[m])
	objs, msg, panicked := g.run(m, ops, refs, x)
	opsL := "[" + strings.Join(ops, ", ") + "]"
	var prop string
	if panicked {
		if ctl == nil {
			g.t.Fatalf("%s panicked (%s) with no control", id, msg)
		}
		if !strings.Contains(msg, "index out of range") {
			g.t.Fatalf("%s panicked with %q, not an index out of range", id, msg)
		}
		if _, cm, cp := g.run(m, ops, refs, ctl); cp {
			g.t.Fatalf("%s: the control call panicked too (%s)", id, cm)
		}
		comment += " (Go: " + msg + ")"
		prop = fmt.Sprintf("tableStop edPointProg %q %s %s %s %s = some .typeError", m, opsL, tkInts(refs), tkExtra(x), tkExtra(ctl))
	} else {
		if ctl != nil {
			g.t.Fatalf("%s returned but has a control", id)
		}
		after := make([]string, len(objs))
		for i, o := range objs {
			after[i] = g.ref(o)
		}
		prop = fmt.Sprintf("tableCall edPointProg %q %s %s %s =\n  some [%s]", m, opsL, tkInts(refs), tkExtra(x), strings.Join(after, ", "))
	}
	fmt.Fprintf(&g.b, "-- %s: %s\n#guard %s\n", id, comment, prop)
	fmt.Fprintf(&g.ids, "%s\t%s\n", id, strings.ReplaceAll(prop, "\n", " "))
}

func (g *tkGen) section(m string) {
	fmt.Fprintf(&g.b, "\n/-! ### `%s` -/\n\n", m)
}

func TestGenTablesKAT(t *testing.T) {
	out := os.Getenv("KAT_OUT")
	if out == "" {
		t.Skip("KAT_OUT not set")
	}
	var one, zero field.Element
	one.One()
	zero.Zero()
	if tkL(&one) != [5]uint64{1, 0, 0, 0, 0} || tkL(&zero) != [5]uint64{} {
		t.Fatalf("field.Element is not laid out as [5]uint64: One %v, Zero %v", tkL(&one), tkL(&zero))
	}
	g := &tkGen{vals: map[string]any{}, names: map[string]string{}, count: map[string]int{}, t: t}

	// Points, and the zero elements SelectInto writes into.
	g3 := new(Point).Add(new(Point).Add(generator, generator), generator)
	g.def("pId", "`identity`, the package variable", identity)
	g.def("pG1", "`generator`, the package variable", generator)
	g.def("pG3", "3·generator, as `new(Point).Add(new(Point).Add(generator, generator), generator)` leaves it", g3)
	g.def("cU", "the zero value of `projCached`", new(projCached))
	g.def("aU", "the zero value of `affineCached`", new(affineCached))

	// The tables: the zero values, and each FromP3 of identity, generator
	// and 3·generator.
	g.def("tpU", "the zero value of `projLookupTable`", new(projLookupTable))
	g.def("t5U", "the zero value of `nafLookupTable5`, the same value as `tpU`", new(nafLookupTable5))
	g.def("taU", "the zero value of `affineLookupTable`", new(affineLookupTable))
	g.def("t8U", "the zero value of `nafLookupTable8`", new(nafLookupTable8))
	for _, q := range []struct {
		s, doc string
		p      *Point
	}{{"Id", "identity", identity}, {"G1", "generator", generator}, {"G3", "3·generator", g3}} {
		pt := new(projLookupTable)
		pt.FromP3(q.p)
		g.def("tp"+q.s, "`projLookupTable.FromP3(" + q.doc + ")`: elements 1·q to 8·q", pt)
		at := new(affineLookupTable)
		at.FromP3(q.p)
		g.def("ta"+q.s, "`affineLookupTable.FromP3(" + q.doc + ")`: elements 1·q to 8·q", at)
		t5 := new(nafLookupTable5)
		t5.FromP3(q.p)
		g.def("t5"+q.s, "`nafLookupTable5.FromP3(" + q.doc + ")`: elements 1·q, 3·q, …, 15·q", t5)
		t8 := new(nafLookupTable8)
		t8.FromP3(q.p)
		g.def("t8"+q.s, "`nafLookupTable8.FromP3(" + q.doc + ")`: elements 1·q, 3·q, …, 127·q", t8)
	}

	S := func(xs ...string) []string { return xs }
	I := func(xs ...int) []int { return xs }
	X := func(xs ...int8) []int8 { return xs }

	for _, s := range []struct{ m, u, p string }{
		{"projLookupTable.FromP3", "tpU", "tp"},
		{"affineLookupTable.FromP3", "taU", "ta"},
		{"nafLookupTable5.FromP3", "t5U", "t5"},
		{"nafLookupTable8.FromP3", "t8U", "t8"},
	} {
		g.section(s.m)
		g.hint = S(s.u, s.p+"Id", s.p+"G1", s.p+"G3", "pId", "pG1", "pG3")
		g.vec(s.m, "zero receiver, identity", S(s.u, "pId"), I(0, 1), nil, nil)
		g.vec(s.m, "zero receiver, generator", S(s.u, "pG1"), I(0, 1), nil, nil)
		g.vec(s.m, "receiver holding the generator's table, 3·generator: every element rewritten", S(s.p+"G1", "pG3"), I(0, 1), nil, nil)
	}

	sel := []struct {
		m, t, d string
		ok      []int8
		bad     []int8
	}{
		{"nafLookupTable5.SelectInto", "t5G1", "cU", nil, X(-3, -2, 16, 17, 127, -128)},
		{"nafLookupTable8.SelectInto", "t8G1", "aU", nil, X(-3, -2, -128)},
	}
	for x := int8(1); x <= 15; x += 2 {
		sel[0].ok = append(sel[0].ok, x)
	}
	for x := 1; x <= 127; x += 2 {
		sel[1].ok = append(sel[1].ok, int8(x))
	}
	sel[0].ok = append(sel[0].ok, -1, 0, 14)
	sel[1].ok = append(sel[1].ok, -1, 0, 126)
	for _, s := range sel {
		g.section(s.m)
		g.hint = S(s.t, s.d)
		for _, x := range s.ok {
			c := fmt.Sprintf("x = %d: element %d", x, x/2)
			if x < 0 {
				c += ", as -1/2 is 0 in Go"
			}
			g.vec(s.m, c, S(s.t, s.d), I(0, 1), X(x), nil)
		}
		for _, x := range s.bad {
			g.vec(s.m, fmt.Sprintf("x = %d: index %d, out of range: panics", x, x/2), S(s.t, s.d), I(0, 1), X(x), X(1))
		}
	}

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
