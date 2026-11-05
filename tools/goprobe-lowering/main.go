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
//
// `Sum` declares its checksum `var hash [4]byte; hash = d0.check()` where
// the pinned sha512.Digest.Sum writes `hash := d0.checkSum()`: an array bound
// by `:=` and then sliced is not moved to the heap by the lowering, so that
// spelling is not translated (see Tests/Lower.lean). The values are the same
// either way.
package main

import "fmt"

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
}
