package sha512

// Generator for Tests/Sha512DepsKAT.lean: known answers for the calls the
// SHA-512 hashing path makes outside its package, bits.RotateLeft64 and
// byteorder.BEPutUint64, and for two small callers written the way
// sha512block.go and sha512.go call them. It lives inside the real
// crypto/internal/fips140/sha512 package, so each call goes through the
// imports the package itself uses (math/bits, and
// crypto/internal/fips140deps/byteorder, which forwards to
// internal/byteorder). tools/gen-sha512-deps-kat.sh drops it into GOROOT for
// one run, builds with the `purego` tag, and removes it afterwards.
//
// The callers' bodies are printed with go/printer and emitted beside their
// vectors, so the Lean side can check that the text it translates is the
// text Go ran.

import (
	"bytes"
	"crypto/internal/fips140"
	"crypto/internal/fips140deps/byteorder"
	"fmt"
	"go/ast"
	"go/parser"
	"go/printer"
	"go/token"
	"math/bits"
	"os"
	"strings"
	"testing"
)

// The callers. Each statement fits on one line.

func miniSigma1(v1 uint64) uint64 {
	t1 := bits.RotateLeft64(v1, -19) ^ bits.RotateLeft64(v1, -61) ^ (v1 >> 6)
	return t1
}

func miniPut(b []byte, v uint64) {
	byteorder.BEPutUint64(b, bits.RotateLeft64(v, 8))
	fips140.RecordApproved()
}

var depsWords = []uint64{
	0, 1, 1 << 63, 1<<64 - 1,
	0x0123456789abcdef, 0x9e3779b97f4a7c15, 0xd1b54a32d192ed03,
}

var depsCounts = []int{
	-9223372036854775808, -129, -128, -65, -64, -63, -61, -41, -39, -34, -28,
	-19, -18, -14, -8, -1, 0, 1, 8, 19, 63, 64, 65, 127, 128, 9223372036854775807,
}

func leanBytes(b []byte) string {
	parts := make([]string, len(b))
	for i, x := range b {
		parts[i] = fmt.Sprintf("%d", x)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func leanInt(k int) string {
	if k < 0 {
		return fmt.Sprintf("(%d)", k)
	}
	return fmt.Sprintf("%d", k)
}

// bodyText is the body of the function `name` in this file, one statement
// per line joined by ";\n", as go/printer prints each statement.
func bodyText(t *testing.T, name string) string {
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, "zz_sha512_deps_kat_gen_test.go", nil, 0)
	if err != nil {
		t.Fatal(err)
	}
	for _, d := range f.Decls {
		fd, ok := d.(*ast.FuncDecl)
		if !ok || fd.Name.Name != name {
			continue
		}
		var stmts []string
		for _, s := range fd.Body.List {
			var buf bytes.Buffer
			if err := printer.Fprint(&buf, fset, s); err != nil {
				t.Fatal(err)
			}
			stmts = append(stmts, buf.String())
		}
		return strings.Join(stmts, ";\n")
	}
	t.Fatalf("no function %s", name)
	return ""
}

func TestGenSha512DepsKAT(t *testing.T) {
	var b strings.Builder
	counts := map[string]int{}
	emit := func(group, line string) {
		counts[group]++
		b.WriteString("#guard " + line + "\n")
	}

	b.WriteString("/-! ## `bits.RotateLeft64` -/\n\n")
	for _, x := range depsWords {
		for _, k := range depsCounts {
			y := bits.RotateLeft64(x, k)
			emit("bits.RotateLeft64 (lowered source)",
				fmt.Sprintf("rotateLeft64 bitsProg %#x %s = some %#x", x, leanInt(k), y))
			emit("bits.RotateLeft64 (rotateLeft64Go)",
				fmt.Sprintf("rotateLeft64Go %#x %s = %#x", x, leanInt(k), y))
		}
	}

	b.WriteString("\n/-! ## `byteorder.BEPutUint64` -/\n\n")
	be := func(arr []byte, off, n int, v uint64) {
		after := append([]byte{}, arr...)
		panicked := func() (p bool) {
			defer func() {
				if recover() != nil {
					p = true
				}
			}()
			byteorder.BEPutUint64(after[off:off+n], v)
			return false
		}()
		if panicked {
			emit("byteorder.BEPutUint64",
				fmt.Sprintf("bePutUint64Panics beProg %s %d %d %#x", leanBytes(arr), off, n, v))
		} else {
			emit("byteorder.BEPutUint64",
				fmt.Sprintf("bePutUint64 beProg %s %d %d %#x = some %s", leanBytes(arr), off, n, v, leanBytes(after)))
		}
	}
	zero8 := make([]byte, 8)
	fill := func(n int) []byte { return bytes.Repeat([]byte{0xaa}, n) }
	for _, v := range depsWords {
		be(zero8, 0, 8, v)
	}
	be(fill(10), 1, 8, 0x0102030405060708)
	be(fill(10), 2, 8, 1)
	be(fill(10), 0, 9, 0x0102030405060708)
	be(fill(10), 0, 7, 0x0102030405060708)
	be(fill(10), 3, 0, 1)

	b.WriteString("\n/-! ## Callers translated from Go text -/\n\n")
	emit("caller texts", fmt.Sprintf("miniSigma1Src = %q", bodyText(t, "miniSigma1")))
	emit("caller texts", fmt.Sprintf("miniPutSrc = %q", bodyText(t, "miniPut")))
	for _, v := range depsWords {
		emit("miniSigma1", fmt.Sprintf("miniSigma1Run miniProg %#x = some %#x", v, miniSigma1(v)))
	}
	put := func(arr []byte, off, n int, v uint64) {
		after := append([]byte{}, arr...)
		miniPut(after[off:off+n], v)
		emit("miniPut", fmt.Sprintf("miniPutRun miniProg %s %d %d %#x = some %s", leanBytes(arr), off, n, v, leanBytes(after)))
	}
	for _, v := range depsWords {
		put(zero8, 0, 8, v)
	}
	put(fill(10), 1, 8, 0x0123456789abcdef)

	if err := os.WriteFile(os.Getenv("KAT_OUT"), []byte(b.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	var c strings.Builder
	for _, g := range []string{"bits.RotateLeft64 (lowered source)", "bits.RotateLeft64 (rotateLeft64Go)",
		"byteorder.BEPutUint64", "caller texts", "miniSigma1", "miniPut"} {
		fmt.Fprintf(&c, "%s %d\n", g, counts[g])
	}
	if err := os.WriteFile(os.Getenv("KAT_COUNTS"), []byte(c.String()), 0o644); err != nil {
		t.Fatal(err)
	}
}
