package subtle

// Generator for the ConstantTimeCompare and copy vectors in
// Tests/SlicesKAT.lean. It lives inside the real
// crypto/internal/fips140/subtle package, so every expected value of
// ConstantTimeCompare comes from calling the package's own function.
// tools/gen-slices-kat.sh drops it into GOROOT for one run, builds with the
// `purego` tag, and removes it afterwards.
//
// The `copy` vectors come from the small driver functions below, run by Go.
// The generator reads its own source, prints each driver's signature and
// body with go/printer, and emits them as Go text that the Lean side
// translates with `Go.lowerProgFn`: the function Lean runs is translated
// from the same text that Go ran.

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/parser"
	"go/printer"
	"go/token"
	"os"
	"strings"
	"testing"
)

// The copy drivers. Each takes a byte slice and returns the count `copy`
// returns. Every statement fits on one line.

func copySelf(s []byte) int {
	n := copy(s, s)
	return n
}

func copyUp(s []byte) int {
	n := copy(s[1:], s)
	return n
}

func copyDown(s []byte) int {
	n := copy(s, s[1:])
	return n
}

func copyHalvesUp(s []byte) int {
	n := copy(s[2:6], s[:4])
	return n
}

func copyHalvesDown(s []byte) int {
	n := copy(s[:4], s[2:6])
	return n
}

func copyDisjoint(s []byte) int {
	n := copy(s[4:], s[:4])
	return n
}

func copyShort(s []byte) int {
	n := copy(s[6:], s)
	return n
}

// callDriver runs the driver named `name` on s. A chain of ifs, not a map of
// funcs or a switch: a FIPS module package may not hold a static table with
// relocations, and a switch can compile to a jump table.
func callDriver(t *testing.T, name string, s []byte) int {
	if name == "copySelf" {
		return copySelf(s)
	}
	if name == "copyUp" {
		return copyUp(s)
	}
	if name == "copyDown" {
		return copyDown(s)
	}
	if name == "copyHalvesUp" {
		return copyHalvesUp(s)
	}
	if name == "copyHalvesDown" {
		return copyHalvesDown(s)
	}
	if name == "copyDisjoint" {
		return copyDisjoint(s)
	}
	if name == "copyShort" {
		return copyShort(s)
	}
	t.Fatalf("no driver %s", name)
	return 0
}

type driver struct {
	name, sig, body string
}

// drivers reads the driver functions' text from this file, in order.
func drivers(t *testing.T) []driver {
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, "zz_slices_subtle_kat_gen_test.go", nil, 0)
	if err != nil {
		t.Fatal(err)
	}
	var ds []driver
	for _, d := range f.Decls {
		fd, ok := d.(*ast.FuncDecl)
		if !ok || !strings.HasPrefix(fd.Name.Name, "copy") {
			continue
		}
		var sb bytes.Buffer
		body := fd.Body
		fd.Body = nil
		if err := printer.Fprint(&sb, fset, fd); err != nil {
			t.Fatal(err)
		}
		fd.Body = body
		sig := strings.TrimSpace(sb.String())
		var stmts []string
		for _, s := range body.List {
			var b bytes.Buffer
			if err := printer.Fprint(&b, fset, s); err != nil {
				t.Fatal(err)
			}
			if strings.Contains(b.String(), "\n") {
				t.Fatalf("%s: a statement over more than one line", fd.Name.Name)
			}
			stmts = append(stmts, b.String())
		}
		ds = append(ds, driver{fd.Name.Name, sig, strings.Join(stmts, "; ")})
	}
	return ds
}

func listBytes(v []byte) string {
	p := make([]string, len(v))
	for i, w := range v {
		p[i] = fmt.Sprint(w)
	}
	return "[" + strings.Join(p, ", ") + "]"
}

func cellsLit(cells [][]byte) string {
	p := make([]string, len(cells))
	for i, c := range cells {
		p[i] = listBytes(c)
	}
	return "[" + strings.Join(p, ", ") + "]"
}

// seq returns n bytes start, start+1, ….
func seq(start, n int) []byte {
	b := make([]byte, n)
	for i := range b {
		b[i] = byte(start + i)
	}
	return b
}

func clone(b []byte) []byte { return append([]byte{}, b...) }

type gen struct {
	b     *strings.Builder
	count map[string]int
	order []string
}

func (g *gen) emit(fn, comment, prop string) {
	if _, ok := g.count[fn]; !ok {
		g.order = append(g.order, fn)
	}
	g.count[fn]++
	fmt.Fprintf(g.b, "-- %s\n#guard %s\n", comment, prop)
}

func TestGenSlicesSubtleKAT(t *testing.T) {
	out := os.Getenv("KAT_OUT")
	if out == "" {
		t.Skip("KAT_OUT not set")
	}
	var b strings.Builder
	g := &gen{b: &b, count: map[string]int{}}

	// ConstantTimeCompare. Each case is a list of byte arrays, one per heap
	// cell, and the two slices (cell, off, len); the arrays are left as they
	// were, which the harness checks too.
	b.WriteString("/-! ## `subtle.ConstantTimeCompare` -/\n\n")
	ctc := func(desc string, cells [][]byte, x, y [3]int) {
		before := make([][]byte, len(cells))
		for i, c := range cells {
			before[i] = clone(c)
		}
		xs := cells[x[0]][x[1] : x[1]+x[2]]
		ys := cells[y[0]][y[1] : y[1]+y[2]]
		r := ConstantTimeCompare(xs, ys)
		for i := range cells {
			if !bytes.Equal(before[i], cells[i]) {
				t.Fatalf("ConstantTimeCompare changed its input: %s", desc)
			}
		}
		g.emit("ConstantTimeCompare", desc, fmt.Sprintf("ctCompare subtleLinkProg %s (%d, %d, %d) (%d, %d, %d) = some (.i64 %d)",
			cellsLit(before), x[0], x[1], x[2], y[0], y[1], y[2], r))
	}
	a16 := seq(1, 16)
	ctc("equal, 16 bytes, two arrays", [][]byte{a16, clone(a16)}, [3]int{0, 0, 16}, [3]int{1, 0, 16})
	first := clone(a16)
	first[0] ^= 0x80
	ctc("unequal in the first byte", [][]byte{a16, first}, [3]int{0, 0, 16}, [3]int{1, 0, 16})
	last := clone(a16)
	last[15] ^= 1
	ctc("unequal in the last byte", [][]byte{a16, last}, [3]int{0, 0, 16}, [3]int{1, 0, 16})
	mid := clone(a16)
	mid[7] = 0
	ctc("unequal in a middle byte", [][]byte{a16, mid}, [3]int{0, 0, 16}, [3]int{1, 0, 16})
	ctc("different lengths, equal prefix", [][]byte{seq(1, 3), seq(1, 4)}, [3]int{0, 0, 3}, [3]int{1, 0, 4})
	ctc("different lengths, the second longer by one, windows of one array", [][]byte{seq(1, 8)}, [3]int{0, 0, 4}, [3]int{0, 0, 5})
	ctc("empty and non-empty", [][]byte{{}, seq(1, 1)}, [3]int{0, 0, 0}, [3]int{1, 0, 1})
	ctc("both empty, two arrays", [][]byte{{}, {}}, [3]int{0, 0, 0}, [3]int{1, 0, 0})
	ctc("both empty windows of a non-empty array", [][]byte{seq(1, 4)}, [3]int{0, 1, 0}, [3]int{0, 3, 0})
	ctc("one slice passed twice", [][]byte{a16}, [3]int{0, 0, 16}, [3]int{0, 0, 16})
	ctc("one empty slice passed twice", [][]byte{{}}, [3]int{0, 0, 0}, [3]int{0, 0, 0})
	rep := []byte{1, 2, 1, 2, 1, 2}
	ctc("overlapping windows of one array, equal", [][]byte{rep}, [3]int{0, 0, 4}, [3]int{0, 2, 4})
	ctc("overlapping windows of one array, unequal", [][]byte{rep}, [3]int{0, 0, 3}, [3]int{0, 1, 3})
	ctc("all 0xff against all 0", [][]byte{bytes.Repeat([]byte{0xff}, 32), make([]byte, 32)}, [3]int{0, 0, 32}, [3]int{1, 0, 32})
	ctc("all 0xff, equal", [][]byte{bytes.Repeat([]byte{0xff}, 32), bytes.Repeat([]byte{0xff}, 32)}, [3]int{0, 0, 32}, [3]int{1, 0, 32})
	b.WriteString("\n")

	// copy.
	ds := drivers(t)
	b.WriteString("/-! ## `copy`\n\n  The driver functions of tools/kat/zz_slices_subtle_kat_gen_test.go,\n  each translated here from the Go text the generator read from its own\n  source, and run by Go on the same inputs. -/\n\n")
	var names []string
	for _, d := range ds {
		fmt.Fprintf(&b, "/-- `%s`. -/\ndef %sSig : SSig := fromExternal go_sig \"%s\"\n", d.sig, d.name, d.sig)
		// The compiler runs the translation first (the same claim the kernel
		// checks below): a refusal fails at these guards, at once.
		fmt.Fprintf(&b, "set_option maxRecDepth 100000 in\n#guard (Go.sigTable [] [%sSig]).isOk\n", d.name)
		fmt.Fprintf(&b, "set_option maxRecDepth 100000 in\n#guard (Go.lowerProgFn ((({} : Pkg)).withName \"drv\") [] (sigTabled [] [%sSig] (by decide)) %sSig\n    (fromExternal go \"%s\")).isOk\n", d.name, d.name, d.body)
		fmt.Fprintf(&b, "set_option maxRecDepth 100000 in\n/-- `%s`'s body, translated. -/\n", d.name)
		fmt.Fprintf(&b, "def %sFn : GoFunc :=\n  Go.loweredProgFn ((({} : Pkg)).withName \"drv\") [] (sigTabled [] [%sSig] (by decide)) %sSig\n    (fromExternal go \"%s\") (by decide +kernel)\n\n",
			d.name, d.name, d.name, d.body)
		names = append(names, fmt.Sprintf("(\"%s\", %sFn)", d.name, d.name))
	}
	fmt.Fprintf(&b, "/-- The drivers, linked as the package `drv`. -/\ndef drvProg : Program :=\n  linkFuncs [{ name := \"drv\", funcs := [%s] }]\n\n", strings.Join(names, ", "))

	cp := func(name string, cell []byte, off, n int) {
		before := clone(cell)
		after := clone(cell)
		r := callDriver(t, name, after[off:off+n])
		g.emit("copy", fmt.Sprintf("%s(a[%d:%d]), a = %s", name, off, off+n, listBytes(before)),
			fmt.Sprintf("runSlices drvProg 1 \"drv.%s\" [%s] [.sl 0 %d %d] = some (some (.i64 %d), [%s])",
				name, listBytes(before), off, n, r, listBytes(after)))
	}
	for _, d := range ds {
		cp(d.name, seq(1, 8), 0, 8)
	}
	cp("copySelf", seq(1, 10), 1, 8)
	cp("copyUp", seq(1, 10), 1, 8)
	cp("copyDown", seq(1, 10), 1, 8)
	cp("copyUp", seq(1, 1), 0, 1)
	cp("copyDown", seq(1, 1), 0, 1)
	cp("copyHalvesUp", seq(11, 9), 1, 8)
	cp("copyHalvesDown", seq(11, 9), 1, 8)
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
