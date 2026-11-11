// goprobe-lowering pins the Go-side values for the statement forms the
// grammar and `Go.lowerProgFn` (GoFips140Lean/Go/Lower.lean) translate onto
// `ifElse`, `forCond`, `appendTo`/`appendSpread` and `storeN`: a general
// `if`, `else if` and `else`; `switch` with a case list and a `default`
// that panics; the condition loop; n-way `:=` and `=`; `append` with listed
// and spread elements, into an assigned name, a shadowing `:=` and a
// `return`; named results with a bare `return`, inside an `if` too; and
// `l = copy(…)` and a slice of a field. The functions below are the Go text
// of the miniature package `sh` in Tests/Lower.lean ("The general `if`,
// `switch`, the condition loop, n-way assignment and `append`"), under the
// same names; the package is shaped like crypto/internal/fips140/sha512 at
// go1.24.7 (a digest with a buffer, `Reset` by a switch on the size, `Write`
// through the buffer, `Sum` appending a copy's checksum), but is not that
// package and computes no hash.
//
// The functions after `wr0` are the Go text of a second miniature package,
// `emb` in Tests/Lower.lean ("Embedded fields, unnamed results, three-clause
// loops and returned multi-result calls"), for the forms the grammar and
// `Go.lowerProgFn` gained for crypto/internal/fips140/aes: promoted fields
// two embedded levels deep, the three-clause loop with an assigned init, no
// init and a step of 4, a condition (and a counted loop's bound) holding a
// call whose value changes inside the loop, `return f(…)` of a call with
// two results, a counted loop bounded by a field whose body ends in a
// four-way assignment of bare variables, `break` in a three-clause loop
// (with and without a call in the condition), `i--`, `<=`, a condition on
// another variable, and a post statement holding a call.
//
// Run with the pinned toolchain:
//
//	GOTOOLCHAIN=local ~/sdk/go1.24.7/bin/go run .
//
// Output (go1.24.7 darwin/arm64), quoted beside each guard:
//
//	r1 [252]
//	r2a [72 216 104]
//	r2b [72 216 104]
//	r2len 1600
//	r3 panic: unknown size
//	grow [9 7 8 0 5] 5
//	sw 231
//	wr0 0
//	emb fillI 5
//	emb run1 50873625
//	emb count1 3
//	emb r4 127
//	emb enc 7 8 31 101 334 0 0 0
//	emb brk 3 24
//	emb loops 54321 10 410 26
//	gcmmini wide 0 2026619832316723200 16212958658533785600
//	gcmmini chk bad <nil> true
//	gcmmini pair -1 true range
//	gcmmini pair 3 false <nil>
//	gcmmini pair 10 true range
//	gcmmini order 12 12
//	gcmmini orderOp 34 4
//	gcmmini elems 102 102
//	gcmmini mk 60
//	gcmmini upd 8863650332417591051 1374181813275465619
//
// `Sum` declares its checksum `var hash [4]byte; hash = d0.check()` where
// the pinned sha512.Digest.Sum writes `hash := d0.checkSum()`: an array bound
// by `:=` and then sliced is not moved to the heap by the lowering, so that
// spelling is not translated (see Tests/Lower.lean). The values are the same
// either way.
package main

import (
	"errors"
	"fmt"
)

type D struct {
	h    [4]uint64
	x    [8]byte
	nx   int
	len  uint64
	size int
}

func (d *D) Reset() {
	switch d.size {
	case 1:
		d.h[0] = 10
		d.h[1] = 11
		d.h[2] = 12
		d.h[3] = 13
	case 2, 3:
		d.h[0] = 20
		d.h[1] = 21
		d.h[2] = 22
		d.h[3] = 23
	default:
		panic("unknown size")
	}
	d.nx = 0
	d.len = 0
}

func New(size int) *D {
	d := &D{size: size}
	d.Reset()
	return d
}

func (d *D) blk(p []byte) {
	h0, h1, h2, h3 := d.h[0], d.h[1], d.h[2], d.h[3]
	for len(p) >= 8 {
		a, b, c, e := h0, h1, h2, h3
		for i := 0; i < 8; i++ {
			t := a*3 + uint64(p[i])
			a = b
			b = c
			c = e
			e = t
		}
		h0 += a
		h1 += b
		h2 += c
		h3 += e
		p = p[8:]
	}
	d.h[0], d.h[1], d.h[2], d.h[3] = h0, h1, h2, h3
}

func (d *D) Write(p []byte) (nn int, err error) {
	nn = len(p)
	if nn == 0 {
		return
	}
	d.len += uint64(nn)
	if d.nx > 0 {
		n := copy(d.x[d.nx:], p)
		d.nx += n
		if d.nx == 8 {
			d.blk(d.x[:])
			d.nx = 0
		}
		p = p[n:]
	}
	if len(p) >= 8 {
		n := len(p) &^ 7
		d.blk(p[:n])
		p = p[n:]
	}
	if len(p) > 0 {
		d.nx = copy(d.x[:], p)
	}
	return
}

func (d *D) check() [4]byte {
	var t uint64
	if d.len%8 < 4 {
		t = 4 - d.len%8
	} else if d.len%8 == 4 {
		t = 8
	} else {
		t = 12 - d.len%8
	}
	var pad [16]byte
	pad[0] = 0x80
	d.Write(pad[:t])
	var out [4]byte
	out[0] = byte(d.h[0])
	out[1] = byte(d.h[1])
	out[2] = byte(d.h[2])
	out[3] = byte(d.h[3])
	return out
}

func (d *D) Sum(in []byte) []byte {
	d0 := new(D)
	*d0 = *d
	var hash [4]byte
	hash = d0.check()
	return append(in, hash[:d.size]...)
}

func r1() []byte {
	d := New(1)
	p := make([]byte, 13)
	for i := 0; i < 13; i++ {
		p[i] = byte(i * 7)
	}
	d.Write(p[:3])
	d.Write(p[3:])
	out := make([]byte, 0)
	return d.Sum(out)
}

func r2a() []byte {
	d := New(3)
	p := make([]byte, 16)
	for i := 0; i < 16; i++ {
		p[i] = byte(i + 1)
	}
	d.Write(p)
	out := make([]byte, 0)
	return d.Sum(out)
}

// r2b: Sum twice on one digest; the second sees the same state.
func r2b() []byte {
	d := New(3)
	p := make([]byte, 16)
	for i := 0; i < 16; i++ {
		p[i] = byte(i + 1)
	}
	d.Write(p)
	o1 := make([]byte, 0)
	d.Sum(o1)
	o2 := make([]byte, 0)
	return d.Sum(o2)
}

// r2len: the digest's length and buffer count after a write and a Sum,
// as len*100 + nx.
func r2len() uint64 {
	d := New(3)
	p := make([]byte, 16)
	for i := 0; i < 16; i++ {
		p[i] = byte(i + 1)
	}
	d.Write(p)
	out := make([]byte, 0)
	d.Sum(out)
	return d.len*100 + uint64(d.nx)
}

func r3() uint64 {
	New(9)
	return 1
}

func grow() []byte {
	s := make([]byte, 4)
	x := s[:]
	if len(x) > 0 {
		x := append(x[:1], 7, 8)
		x[0] = 9
	}
	return append(x, 5)
}

func sw() uint64 {
	a, b, c := uint64(1), uint64(2), uint64(3)
	a, b, c = b, c, a
	return a*100 + b*10 + c
}

func wr0() int {
	d := New(1)
	p := make([]byte, 0)
	nn, err := d.Write(p)
	if err != nil {
		return 100
	}
	return nn
}

// The miniature package `emb` of Tests/Lower.lean ("Embedded fields,
// unnamed results, three-clause loops and returned multi-result calls"),
// shaped like crypto/internal/fips140/aes at go1.24.7 (a struct embedded two
// levels deep, its round count and round keys reached through promoted
// fields, the key expansion's three loop shapes, `New` returning a call's two
// results), but not that package; it computes no cipher.

type inner struct {
	rounds int
	enc    [8]uint32
}

type mid struct {
	inner
}

type Outer struct {
	mid
}

func (b *inner) size() int {
	return (b.rounds + 1) * 2
}

// fill: `for i = 0; …` assigns an outer `i`, which the second loop, with no
// init, continues from; its condition calls a method whose value changes
// during the loop (the body sets c.rounds at i == 4).
func fill(c *inner, n int) int {
	c.rounds = n
	var i int
	v := uint32(7)
	for i = 0; i < 2; i++ {
		c.enc[i] = v
		v += 1
	}
	for ; i < c.size(); i++ {
		c.enc[i] = c.enc[i-1]*3 + c.enc[i-2]
		if i == 4 {
			c.rounds = 1
		}
	}
	return i
}

// sched: a loop stepping by 4 around a counted loop.
func sched(c *inner) uint32 {
	n := 8
	var s uint32
	for i := 0; i < n; i += 4 {
		for j := 0; j < 4; j++ {
			s = s*5 + c.enc[i+j]
		}
	}
	return s
}

// rounds4: a counted loop bounded by a field, its body ending in a four-way
// assignment of bare variables.
func rounds4(c *inner) uint32 {
	s0, s1, s2, s3 := uint32(1), uint32(2), uint32(3), uint32(4)
	var t0, t1, t2, t3 uint32
	for r := 0; r < c.rounds-1; r++ {
		t0 = s1 ^ c.enc[r]
		t1 = s2 + s0
		t2 = s3 * 3
		t3 = s0 + 1
		s0, s1, s2, s3 = t0, t1, t2, t3
	}
	return s0 ^ s1 ^ s2 ^ s3
}

// build: the address of a field promoted from two levels down.
func build(c *Outer, n int) (*Outer, error) {
	fill(&c.inner, n)
	c.rounds = c.rounds + 4
	return c, nil
}

// newO: a returned call with two results.
func newO(n int) (*Outer, error) {
	return build(&Outer{}, n)
}

func fillI() int {
	c := new(inner)
	return fill(c, 3)
}

func run1() int {
	o, err := newO(3)
	if err != nil {
		return 1000
	}
	s := int(sched(&o.inner))
	return o.rounds*10000000 + s
}

// count1: a counted loop whose bound is a call; the body changes its value.
func count1() int {
	c := new(inner)
	c.rounds = 3
	k := 0
	for i := 0; i < c.size(); i++ {
		k += i
		if i == 2 {
			c.rounds = 0
		}
	}
	return k
}

func r4() uint32 {
	o, _ := newO(3)
	return rounds4(&o.inner)
}

func encAt(k int) uint32 {
	o, _ := newO(3)
	return o.enc[k]
}

// brk1: a `break` in a three-clause loop leaves it before the post
// statement; brk2: the same with a call in the condition.
func brk1() int {
	k := 0
	for i := 0; i < 10; i += 1 {
		if i == 3 {
			break
		}
		k += i
	}
	return k
}

func brk2() int {
	c := new(inner)
	c.rounds = 9
	k := 0
	for i := 0; i < c.size(); i += 2 {
		if i == 6 {
			break
		}
		k = k*10 + i
	}
	return k
}

// dec1: `i--`; le1: `<=`; other1: a condition on another variable.
func dec1() int {
	k := 0
	for i := 5; i > 0; i-- {
		k = k*10 + i
	}
	return k
}

func le1() int {
	k := 0
	for i := 0; i <= 4; i++ {
		k += i
	}
	return k
}

func other1() int {
	k := 0
	j := 0
	for i := 0; j < 10; i++ {
		j += i
		k = i
	}
	return k*100 + j
}

// The functions below are the Go text of a third miniature package,
// `gcmmini` in Tests/Lower.lean ("A package table of uint16, an error
// variable, guarded returns, a call in a target's index, element types and
// make"), for the forms the grammar and `Go.lowerProgFn` gained for
// crypto/internal/fips140/aes/gcm: a `[]uint16` package table read and
// widened (`uint64(tab[i]) << 48`, as ghashMul reads ghashReductionTable),
// a package variable `errors.New("…")` returned under a guard that holds and
// one that does not, `errors.New` in a guarded multi-value return behind
// `||`, `a[f(…)] = g(&a[f(…)])` and `a[f(…)] += …` with `f` recording its
// calls, so their order is visible, `t := a[i]; t.lo ^ t.hi` through a
// pointer to an array of structs and through a slice of them, `make`, and
// `y.lo ^= ro(b)`, a field read next to a call of a function that writes
// nothing.

var tab = []uint16{0x0000, 0x1c20, 0xe100}

func wide(i int) uint64 {
	return uint64(tab[i]) << 48
}

var errBad = errors.New("bad")

func chk(n int) error {
	if n != 1 {
		return errBad
	}
	return nil
}

type T struct {
	n int
}

func pair(n int) (*T, error) {
	if n < 0 || n > 9 {
		return nil, errors.New("range")
	}
	return &T{}, nil
}

type C struct {
	calls int
}

func f(c *C, i int) int {
	c.calls = c.calls*10 + i
	return i
}

func g(p *uint64) uint64 {
	return *p + 5
}

func order() (int, uint64) {
	c := new(C)
	var a [4]uint64
	a[2] = 7
	a[f(c, 1)] = g(&a[f(c, 2)])
	return c.calls, a[1]
}

func orderOp() (int, uint64) {
	c := new(C)
	var a [4]uint64
	a[f(c, 3)] += uint64(f(c, 4))
	return c.calls, a[3]
}

type E struct {
	lo uint64
	hi uint64
}

func elemSum(a *[4]E) uint64 {
	var s uint64
	for i := 0; i < 4; i++ {
		t := a[i]
		s += t.lo ^ t.hi
	}
	return s
}

func elemSumS(a []E) uint64 {
	var s uint64
	for i := 0; i < 4; i++ {
		t := a[i]
		s += t.lo ^ t.hi
	}
	return s
}

func elems() (uint64, uint64) {
	var a [4]E
	for i := 0; i < 4; i++ {
		a[i] = E{uint64(i), uint64(i * 16)}
	}
	return elemSum(&a), elemSumS(a[:])
}

func mk() int {
	b := make([]byte, 16)
	for i := 0; i < 16; i++ {
		b[i] = byte(i * 3)
	}
	return int(b[5]) + int(b[15])
}

// ro reads its slice and writes nothing, as byteorder.BEUint64 does; upd
// reads a field through a pointer next to a call of it, `y.lo ^= ro(b)`, as
// ghashUpdate does with `y.low ^= byteorder.BEUint64(blocks)`. Go leaves the
// order of the field's read and the call unspecified; since ro writes
// nothing, both orders give the same result.
func ro(b []byte) uint64 {
	_ = b[7]
	return uint64(b[0]) | uint64(b[7])<<56
}

func upd(y *E, b []byte) {
	y.lo ^= ro(b)
	y.hi ^= ro(b[8:])
}

// postCall1: a post statement holding a call.
func step(i int) int {
	return i + 1
}

func postCall1() int {
	k := 0
	for i := 0; i < 20; i += step(i) {
		k += i
	}
	return k
}

func main() {
	fmt.Println("r1", r1())
	fmt.Println("r2a", r2a())
	fmt.Println("r2b", r2b())
	fmt.Println("r2len", r2len())
	func() {
		defer func() { fmt.Println("r3 panic:", recover()) }()
		r3()
	}()
	g := grow()
	fmt.Println("grow", g, len(g))
	fmt.Println("sw", sw())
	fmt.Println("wr0", wr0())
	fmt.Println("emb fillI", fillI())
	fmt.Println("emb run1", run1())
	fmt.Println("emb count1", count1())
	fmt.Println("emb r4", r4())
	fmt.Println("emb enc", encAt(0), encAt(1), encAt(2), encAt(3), encAt(4), encAt(5), encAt(6), encAt(7))
	fmt.Println("emb brk", brk1(), brk2())
	fmt.Println("emb loops", dec1(), le1(), other1(), postCall1())
	fmt.Println("gcmmini wide", wide(0), wide(1), wide(2))
	fmt.Println("gcmmini chk", chk(0), chk(1), chk(2) == errBad)
	for _, n := range []int{-1, 3, 10} {
		p, err := pair(n)
		fmt.Println("gcmmini pair", n, p == nil, err)
	}
	fmt.Println("gcmmini order", fmt.Sprint(order()))
	fmt.Println("gcmmini orderOp", fmt.Sprint(orderOp()))
	fmt.Println("gcmmini elems", fmt.Sprint(elems()))
	fmt.Println("gcmmini mk", mk())
	y := &E{0x0102030405060708, 0x1112131415161718}
	b := make([]byte, 16)
	for i := 0; i < 16; i++ {
		b[i] = byte(i*17 + 3)
	}
	upd(y, b)
	fmt.Println("gcmmini upd", y.lo, y.hi)
}
