// goprobe-append pins the Go-side values for three statement forms of
// GoFips140Lean/Go/Semantics.lean: `append` (`GoStmt.appendTo`, the
// elements listed, and `GoStmt.appendSpread`, `append(s, src...)`), the
// n-way assignment `p1, …, pn = e1, …, en` (`GoStmt.storeN`) and the n-way
// definition `x1, …, xn := e1, …, en` (`GoStmt.defineN`). Every expected
// value in the "`append` and n-way assignment" section of
// Tests/SemanticsStmt.lean is read off a real toolchain here, and each
// function below is the Go text of one statement list there, under the same
// name.
//
// What it covers:
//   - append within capacity: written in place, the result shares the array,
//     and the old slice sees it (appendIn);
//   - append beyond capacity: a new array; the old slice and its array are
//     unchanged (appendOut);
//   - spread append of a sub-slice of the same array, within capacity and
//     overlapping the part written, and beyond capacity (spreadIn,
//     spreadOut);
//   - append of nothing, spreading an empty slice: the slice itself
//     (appendNone; `append(s)` with no values means the same, but `go vet`
//     flags that call, so it is not written here);
//   - append onto a []uint64 (appendU64);
//   - two appends onto one grown slice past its length (afterGrowth): gc
//     writes both into the grown slice's spare capacity; the model does not
//     know that capacity and refuses (see Semantics.lean, "A grown slice's
//     capacity is UNKNOWN, and depending on it is refused");
//   - an append onto a re-slice of a grown slice that stays within the
//     elements the growth put there: in place in gc whatever its capacity,
//     and in the model (grownInLB);
//   - what `Sum` does: spread a prefix of an array onto an empty slice of
//     capacity 0 (sumLike);
//   - an 8-target assignment that rotates, and one over slice elements and
//     locals with swaps, a sum of old values and a repeated target (rot8,
//     mixed8);
//   - an 8-name definition from an array, and `a, b := y, x` into fresh
//     names in an inner block (def8, defSwap);
//   - `x, y := *b, 0` with `x` already declared in the same block, which Go
//     ASSIGNS, seen through a slice of `x` (redecl): the model refuses an
//     n-way definition of a name already bound;
//   - an n-way assignment whose later target's index, or pointer, is an
//     earlier target: written at the old index, through the old pointer
//     (idxTarget, ptrTarget).
//
// After a growth gc's capacity comes from its growth policy, which the
// model does not follow: a grown slice's capacity is unknown to the model,
// `cap` of it is refused, and so is anything that depends on it. The `gc cap`
// values below are printed to show gc's value only; afterGrowth's line is
// what the model refuses to reproduce, and so is redecl's. Every other value
// is the model's too.
//
// Run: cd tools/goprobe-append && go run .
// Last run: go1.24.7 darwin/arm64, 2026-11-04, GOTOOLCHAIN=local, the whole
// program; `go vet` and `gofmt -l` are clean. Output:
//
//	appendIn t [1 2 9 10] 4 8 a [1 2 9 10 5 6 7 8] s [1 2] 2 8 s[0:4] [1 2 9 10]
//	appendIn after t[0]=77 s[0] 77 a[0] 77
//	appendOut t [7 8 9] 3 gc cap 8 a [1 2 3 4 5 6 7 8] s [7 8] 2 2
//	appendOut after t[0]=77 s[0] 7 a[6] 7
//	spreadIn t [1 2 2 3 4] 5 8 a [1 2 2 3 4 6 7 8]
//	spreadOut t [7 8 1 2 3] 5 gc cap 8 a [1 2 3 4 5 6 7 8]
//	appendNone t [99 4 5] 3 6 s[0] 99
//	appendU64 t [5 100 200] 3 3 b [5 100 200]
//	afterGrowth g [1 2 3] 3 gc cap 8 x[3] y[3] 5 5
//	grownInLB g [1 2 9] h [1 2 9] 3
//	sumLike out [1 2 3 4 5 6] 6 gc cap 8 in 0 0
//	rot8 8 1 2 3 4 5 6 7
//	mixed8 s [4 3 2 1] x y z w 20 10 30 1
//	mixed8 repeated x 2
//	def8 10 20 30 40 50 60 70 80
//	defSwap rx ry x y 2 1 1 2
//	redecl r 1
//	idxTarget i s 1 [9 0 0]
//	ptrTarget *o *q p==q 5 0 true
package main

import "fmt"

func bytes8() *[8]byte {
	a := new([8]byte)
	for i := range a {
		a[i] = byte(i + 1)
	}
	return a
}

func appendIn() {
	a := bytes8()
	s := a[0:2]
	t := append(s, 9, 10)
	fmt.Println("appendIn t", t, len(t), cap(t), "a", *a, "s", s, len(s), cap(s), "s[0:4]", s[0:4])
	t[0] = 77
	fmt.Println("appendIn after t[0]=77 s[0]", s[0], "a[0]", a[0])
}

func appendOut() {
	a := bytes8()
	s := a[6:8]
	t := append(s, 9)
	fmt.Println("appendOut t", t, len(t), "gc cap", cap(t), "a", *a, "s", s, len(s), cap(s))
	t[0] = 77
	fmt.Println("appendOut after t[0]=77 s[0]", s[0], "a[6]", a[6])
}

func spreadIn() {
	a := bytes8()
	s := a[0:2]
	t := append(s, a[1:4]...)
	fmt.Println("spreadIn t", t, len(t), cap(t), "a", *a)
}

func spreadOut() {
	a := bytes8()
	s := a[6:8]
	t := append(s, a[0:3]...)
	fmt.Println("spreadOut t", t, len(t), "gc cap", cap(t), "a", *a)
}

func appendNone() {
	a := bytes8()
	s := a[2:5]
	t := append(s, a[0:0]...)
	t[0] = 99
	fmt.Println("appendNone t", t, len(t), cap(t), "s[0]", s[0])
}

func appendU64() {
	b := new([3]uint64)
	b[0], b[1], b[2] = 5, 6, 7
	s := b[0:1]
	t := append(s, 100, 200)
	fmt.Println("appendU64 t", t, len(t), cap(t), "b", *b)
}

func afterGrowth() {
	a := new([2]byte)
	a[0], a[1] = 1, 2
	s := a[0:2]
	g := append(s, 3)
	x := append(g, 4)
	y := append(g, 5)
	fmt.Println("afterGrowth g", g, len(g), "gc cap", cap(g), "x[3] y[3]", x[3], y[3])
}

func grownInLB() {
	a := new([2]byte)
	a[0], a[1] = 1, 2
	s := a[0:2]
	g := append(s, 3)
	h := append(g[0:2], 9)
	fmt.Println("grownInLB g", g, "h", h, len(h))
}

func sumLike() {
	in := make([]byte, 0)
	hash := bytes8()
	out := append(in, hash[:6]...)
	fmt.Println("sumLike out", out, len(out), "gc cap", cap(out), "in", len(in), cap(in))
}

func rot8() {
	var a, b, c, d, e, f, g, h uint64 = 1, 2, 3, 4, 5, 6, 7, 8
	a, b, c, d, e, f, g, h = h, a, b, c, d, e, f, g
	fmt.Println("rot8", a, b, c, d, e, f, g, h)
}

func mixed8() {
	arr := new([4]byte)
	s := arr[:]
	s[0], s[1], s[2], s[3] = 1, 2, 3, 4
	x, y := 10, 20
	z := 0
	var w byte
	s[0], s[1], s[2], s[3], x, y, z, w = s[3], s[2], s[1], s[0], y, x, x+y, s[0]
	fmt.Println("mixed8 s", s, "x y z w", x, y, z, w)
	x, x = 1, 2
	fmt.Println("mixed8 repeated x", x)
}

func def8() {
	dig := new([8]uint64)
	for i := range dig {
		dig[i] = uint64(10 * (i + 1))
	}
	a, b, c, d, e, f, g, h := dig[0], dig[1], dig[2], dig[3], dig[4], dig[5], dig[6], dig[7]
	fmt.Println("def8", a, b, c, d, e, f, g, h)
}

func defSwap() {
	x, y := 1, 2
	rx, ry := 0, 0
	if x == 1 {
		a, b := y, x
		rx, ry = a, b
	}
	fmt.Println("defSwap rx ry x y", rx, ry, x, y)
}

func redecl() {
	var x [4]byte
	s := x[:]
	b := new([4]byte)
	b[0] = 1
	x, y := *b, 0
	_ = y
	r := s[0]
	fmt.Println("redecl r", r)
}

func idxTarget() {
	arr := new([3]byte)
	s := arr[:]
	i := 0
	i, s[i] = 1, 9
	fmt.Println("idxTarget i s", i, s)
}

func ptrTarget() {
	p := new(int)
	q := new(int)
	o := p
	p, *p = q, 5
	fmt.Println("ptrTarget *o *q p==q", *o, *q, p == q)
}

func main() {
	appendIn()
	appendOut()
	spreadIn()
	spreadOut()
	appendNone()
	appendU64()
	afterGrowth()
	grownInLB()
	sumLike()
	rot8()
	mixed8()
	def8()
	defSwap()
	redecl()
	idxTarget()
	ptrTarget()
}
