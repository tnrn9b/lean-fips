//go:build purego

package gcm

// Generator for the known-answer tables of Tests/GCMKAT.lean and
// Tests/GCMCavp128.lean, GCMCavp192.lean and GCMCavp256.lean: the AES-GCM core
// of go1.24.7, run inside the real crypto/internal/fips140/aes/gcm package with
// the `purego` tag, so the code compiled is the generic one of the pinned
// gcm_noasm.go, gcm_generic.go and ghash.go. tools/gen-gcm-kat.sh drops this
// file into GOROOT for one run and removes it afterwards.
//
// Every expected value is computed with the package's own `seal` and `open`
// (and the internal functions for the internal vectors). For a sealed or opened
// message the generator refuses to write unless the public Seal and Open give
// the same bytes or the same error; for a CAVP row it also refuses unless the
// result is NIST's CT and Tag (or NIST's FAIL).
//
// Byte patterns: patternByte i = (31*i + 7) mod 256, patternBytes(off, n) is
// n of them from index off. The generator reads the CAVP selection from the
// file named by KAT_CAVP and writes into the directory KAT_OUTDIR:
// kat.lean/kat.counts and cavp128.lean/.counts, cavp192.*, cavp256.*.

import (
	"bytes"
	"crypto/internal/fips140/aes"
	"crypto/internal/fips140/subtle"
	"encoding/hex"
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
)

func katPatternByte(i int) byte { return byte((31*i + 7) % 256) }

func katPattern(off, n int) []byte {
	b := make([]byte, n)
	for j := range b {
		b[j] = katPatternByte(off + j)
	}
	return b
}

func katHex(b []byte) string { return hex.EncodeToString(b) }

func katUnhex(t *testing.T, s string) []byte {
	b, err := hex.DecodeString(s)
	if err != nil {
		t.Fatal(err)
	}
	return b
}

func katHexList(ss []string) string {
	parts := make([]string, len(ss))
	for i, s := range ss {
		parts[i] = fmt.Sprintf("\"%s\"", s)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func katNatList(ns []uint64) string {
	parts := make([]string, len(ns))
	for i, n := range ns {
		parts[i] = fmt.Sprintf("0x%x", n)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

// katTable collects the rows of one output table and counts them per group.
type katTable struct {
	rows   []string
	counts map[string]int
	order  []string
}

func newKatTable() *katTable { return &katTable{counts: map[string]int{}} }

func (k *katTable) add(group, row string) {
	if _, ok := k.counts[group]; !ok {
		k.order = append(k.order, group)
	}
	k.counts[group]++
	k.rows = append(k.rows, row)
}

// write emits the table in chunks of 32 vectors (def vectorsNN) and the
// concatenation `vectors`, and the per-group counts.
func (k *katTable) write(t *testing.T, typ, leanPath, countsPath string) {
	const chunk = 32
	var b strings.Builder
	var names []string
	for c := 0; c*chunk < len(k.rows); c++ {
		name := fmt.Sprintf("vectors%02d", c)
		names = append(names, name)
		end := (c + 1) * chunk
		if end > len(k.rows) {
			end = len(k.rows)
		}
		fmt.Fprintf(&b, "def %s : List %s := [\n", name, typ)
		for i, r := range k.rows[c*chunk : end] {
			sep := "  "
			if i > 0 {
				sep = ", "
			}
			fmt.Fprintf(&b, "%s%s\n", sep, r)
		}
		b.WriteString("]\n\n")
	}
	fmt.Fprintf(&b, "def vectors : List %s :=\n  %s\n", typ, strings.Join(names, " ++ "))
	if err := os.WriteFile(leanPath, []byte(b.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	var c strings.Builder
	for _, g := range k.order {
		fmt.Fprintf(&c, "%s %d\n", g, k.counts[g])
	}
	if err := os.WriteFile(countsPath, []byte(c.String()), 0o644); err != nil {
		t.Fatal(err)
	}
}

type katEnv struct {
	t *testing.T
}

func (e katEnv) block(key []byte) *aes.Block {
	b, err := aes.New(key)
	if err != nil || b == nil {
		e.t.Fatalf("aes.New(%d bytes): %v", len(key), err)
	}
	return b
}

func (e katEnv) gcm(key []byte, nonceSize, tagSize int) *GCM {
	g, err := New(e.block(key), nonceSize, tagSize)
	if err != nil || g == nil {
		e.t.Fatalf("New(%d bytes key, %d, %d): %v", len(key), nonceSize, tagSize, err)
	}
	return g
}

// seal returns the output of the package's `seal` (ciphertext followed by the
// tag) after checking that the public Seal gives the same bytes, and that an
// in-place Seal does too.
func (e katEnv) seal(g *GCM, nonce, pt, aad []byte) []byte {
	t := e.t
	out := make([]byte, len(pt)+g.tagSize)
	seal(out, g, nonce, pt, aad)
	pub := g.Seal(nil, nonce, pt, aad)
	if !bytes.Equal(out, pub) {
		t.Fatalf("seal %x, Seal %x", out, pub)
	}
	pre := append([]byte("prefix"), 0xee)
	pub2 := g.Seal(pre, nonce, pt, aad)
	if !bytes.Equal(pub2[:len(pre)], pre) || !bytes.Equal(pub2[len(pre):], out) {
		t.Fatalf("Seal with a prefix gives %x", pub2)
	}
	buf := make([]byte, len(pt)+g.tagSize)
	copy(buf, pt)
	in := g.Seal(buf[:0], nonce, buf[:len(pt)], aad)
	if !bytes.Equal(in, out) {
		t.Fatalf("in-place Seal gives %x, seal %x", in, out)
	}
	buf2 := make([]byte, len(pt)+g.tagSize)
	copy(buf2, pt)
	seal(buf2, g, nonce, buf2[:len(pt)], aad)
	if !bytes.Equal(buf2, out) {
		t.Fatalf("in-place seal gives %x, seal %x", buf2, out)
	}
	return out
}

// open returns the plaintext of the package's `open`, after checking that the
// public Open, and an in-place open, give the same.
func (e katEnv) open(g *GCM, nonce, sealed, aad []byte) []byte {
	t := e.t
	out := make([]byte, len(sealed)-g.tagSize)
	if err := open(out, g, nonce, sealed, aad); err != nil {
		t.Fatalf("open: %v", err)
	}
	pub, err := g.Open(nil, nonce, sealed, aad)
	if err != nil || !bytes.Equal(pub, out) {
		t.Fatalf("Open gives %x, %v; open %x", pub, err, out)
	}
	buf := append([]byte(nil), sealed...)
	in, err := g.Open(buf[:0], nonce, buf, aad)
	if err != nil || !bytes.Equal(in, out) {
		t.Fatalf("in-place Open gives %x, %v; open %x", in, err, out)
	}
	buf2 := append([]byte(nil), sealed...)
	if err := open(buf2[:len(out)], g, nonce, buf2, aad); err != nil || !bytes.Equal(buf2[:len(out)], out) {
		t.Fatalf("in-place open gives %x, %v; open %x", buf2[:len(out)], err, out)
	}
	return out
}

// openFail runs `open` on an output buffer filled with 0xa5, checks that it
// returns errOpen and returns the buffer after the call; the public Open must
// give (nil, errOpen).
func (e katEnv) openFail(g *GCM, nonce, sealed, aad []byte) (string, []byte) {
	t := e.t
	out := bytes.Repeat([]byte{0xa5}, len(sealed)-g.tagSize)
	err := open(out, g, nonce, sealed, aad)
	if err != errOpen {
		t.Fatalf("open of %x: %v, want errOpen", sealed, err)
	}
	pub, perr := g.Open(nil, nonce, sealed, aad)
	if perr != errOpen || pub != nil {
		t.Fatalf("Open of %x: %x, %v; want nil, errOpen", sealed, pub, perr)
	}
	return err.Error(), out
}

func TestGenGcmKAT(t *testing.T) {
	e := katEnv{t}
	kat := newKatTable()

	const hdr = "label := %q, kind := .%s"
	msg := func(key []byte, nonce, pt, aad []byte, tagSize int) (ct, tag []byte) {
		g := e.gcm(key, len(nonce), tagSize)
		sealed := e.seal(g, nonce, pt, aad)
		if back := e.open(g, nonce, sealed, aad); !bytes.Equal(back, pt) {
			t.Fatalf("open(seal(%x)) = %x", pt, back)
		}
		return sealed[:len(pt)], sealed[len(pt):]
	}
	// addMsg adds a sealed-and-opened vector of the given kind.
	addMsg := func(kind, label string, key, nonce, pt, aad []byte, tagSize int) (ct, tag []byte) {
		ct, tag = msg(key, nonce, pt, aad, tagSize)
		kat.add(kind, fmt.Sprintf("{ "+hdr+", key := \"%s\", nonceSize := %d, tagSize := %d, nonce := \"%s\", pt := \"%s\", aad := \"%s\", ct := \"%s\", tag := \"%s\" }",
			label, kind, katHex(key), len(nonce), tagSize, katHex(nonce), katHex(pt), katHex(aad), katHex(ct), katHex(tag)))
		return
	}

	// ---- spec: test cases 1, 2, 4, 6 and 16 of "The Galois/Counter Mode of
	// Operation (GCM)" (McGrew and Viega). tools/gen-gcm-kat.sh compares the
	// tags (and TC2's ciphertext) with the specification's own values.
	zero16 := make([]byte, 16)
	zero12 := make([]byte, 12)
	tc4Key := katUnhex(t, "feffe9928665731c6d6a8f9467308308")
	tc4Nonce := katUnhex(t, "cafebabefacedbaddecaf888")
	tc4PT := katUnhex(t, "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39")
	tc4AAD := katUnhex(t, "feedfacedeadbeeffeedfacedeadbeefabaddad2")
	tc6Nonce := katUnhex(t, "9313225df88406e555909c5aff5269aa6a7a9538534f7da1e4c303d2a318a728c3c0c95156809539fcf0e2429a6b525416aedbf5a0de6a57a637b39b")
	if len(tc6Nonce) != 60 || len(tc4PT) != 60 {
		t.Fatalf("test case inputs of length %d and %d", len(tc6Nonce), len(tc4PT))
	}
	addMsg("spec", "gcm-spec-tc1", zero16, zero12, nil, nil, 16)
	addMsg("spec", "gcm-spec-tc2", zero16, zero12, zero16, nil, 16)
	addMsg("spec", "gcm-spec-tc4", tc4Key, tc4Nonce, tc4PT, tc4AAD, 16)
	addMsg("spec", "gcm-spec-tc6", tc4Key, tc6Nonce, tc4PT, tc4AAD, 16)
	addMsg("spec", "gcm-spec-tc16", append(append([]byte{}, tc4Key...), tc4Key...), tc4Nonce, tc4PT, tc4AAD, 16)

	// ---- len: plaintext lengths with n mod 33 bytes of additional data, and
	// additional-data lengths with 20 bytes of plaintext, per key size.
	for _, kl := range []int{16, 24, 32} {
		key := katPattern(1, kl)
		nonce := katPattern(100, 12)
		for _, n := range []int{0, 1, 15, 16, 17, 31, 32, 33, 63, 64, 65, 255, 256} {
			addMsg("len", fmt.Sprintf("len-%d-pt%d", kl*8, n), key, nonce, katPattern(200, n), katPattern(300, n%33), 16)
		}
		for _, m := range []int{0, 1, 15, 16, 17, 32, 33, 255} {
			addMsg("len", fmt.Sprintf("len-%d-aad%d", kl*8, m), key, nonce, katPattern(200, 20), katPattern(300, m), 16)
		}
	}

	// ---- long: one 1024-byte plaintext, AES-256.
	addMsg("long", "long-256-1024", katPattern(1, 32), katPattern(100, 12), katPattern(200, 1024), katPattern(300, 29), 16)

	// ---- nonce: nonce lengths other than 12 (and 12's neighbours).
	for _, n := range []int{1, 7, 8, 11, 13, 16, 17, 32, 60, 128, 255} {
		addMsg("nonce", fmt.Sprintf("nonce-256-%d", n), katPattern(1, 32), katPattern(100, n), katPattern(200, 33), katPattern(300, 20), 16)
	}
	for _, n := range []int{1, 13, 60} {
		addMsg("nonce", fmt.Sprintf("nonce-128-%d", n), katPattern(1, 16), katPattern(100, n), katPattern(200, 33), katPattern(300, 20), 16)
	}

	// ---- tag: tag sizes 12 to 16.
	for _, kl := range []int{16, 32} {
		for ts := 12; ts <= 16; ts++ {
			addMsg("tag", fmt.Sprintf("tag-%d-%d", kl*8, ts), katPattern(1, kl), katPattern(100, 12), katPattern(200, 33), katPattern(300, 20), ts)
		}
	}

	// ---- inplace: sealed and opened in place (the plaintext slice is the
	// output slice); the expected bytes are those of the out-of-place seal.
	for _, kl := range []int{16, 32} {
		for _, n := range []int{0, 1, 16, 33} {
			key, nonce, pt, aad := katPattern(1, kl), katPattern(100, 12), katPattern(200, n), katPattern(300, 13)
			g := e.gcm(key, 12, 16)
			sealed := e.seal(g, nonce, pt, aad) // checks the in-place Seal and seal
			e.open(g, nonce, sealed, aad)       // checks the in-place Open and open
			kat.add("inplace", fmt.Sprintf("{ "+hdr+", key := \"%s\", nonceSize := 12, tagSize := 16, nonce := \"%s\", pt := \"%s\", aad := \"%s\", ct := \"%s\", tag := \"%s\" }",
				fmt.Sprintf("inplace-%d-%d", kl*8, n), "inplace", katHex(key), katHex(nonce), katHex(pt), katHex(aad),
				katHex(sealed[:n]), katHex(sealed[n:])))
		}
	}

	// ---- newErr: the constructor's errors.
	{
		key := katPattern(1, 16)
		for _, c := range [][2]int{{12, 11}, {12, 17}, {12, 0}, {12, -1}, {0, 16}, {-1, 16}, {0, 11}} {
			g, err := New(e.block(key), c[0], c[1])
			if g != nil || err == nil {
				t.Fatalf("New(%d, %d) = %v, %v; want nil, error", c[0], c[1], g, err)
			}
			kat.add("newErr", fmt.Sprintf("{ label := \"newerr-%d-%d\", kind := .newErr, key := \"%s\", nonceSize := %d, tagSize := %d, err := %q }",
				c[0], c[1], katHex(key), c[0], c[1], err.Error()))
		}
	}

	// ---- fail: authentication failures on one 33-byte AES-256 vector.
	{
		key := katPattern(1, 32)
		nonce := katPattern(100, 12)
		pt := katPattern(200, 33)
		aad := katPattern(300, 20)
		g := e.gcm(key, 12, 16)
		sealed := e.seal(g, nonce, pt, aad)
		failRow := func(label string, ts int, g *GCM, nonce, sealed, aad []byte) {
			errText, out := e.openFail(g, nonce, sealed, aad)
			kat.add("fail", fmt.Sprintf("{ label := %q, kind := .fail, key := \"%s\", nonceSize := %d, tagSize := %d, nonce := \"%s\", aad := \"%s\", sealed := \"%s\", err := %q, out := \"%s\" }",
				label, katHex(key), len(nonce), ts, katHex(nonce), katHex(aad), katHex(sealed), errText, katHex(out)))
		}
		flip := func(b []byte, i int) []byte {
			c := append([]byte(nil), b...)
			c[i] ^= 1
			return c
		}
		for i := 0; i < 16; i++ {
			failRow(fmt.Sprintf("fail-tag%d", i), 16, g, nonce, flip(sealed, len(pt)+i), aad)
		}
		failRow("fail-ct-first", 16, g, nonce, flip(sealed, 0), aad)
		failRow("fail-ct-last", 16, g, nonce, flip(sealed, len(pt)-1), aad)
		failRow("fail-aad", 16, g, nonce, sealed, flip(aad, 0))
		failRow("fail-nonce", 16, g, flip(nonce, 0), sealed, aad)
		failRow("fail-short", 16, g, nonce, sealed[:len(sealed)-1], aad)
		g12 := e.gcm(key, 12, 12)
		sealed12 := e.seal(g12, nonce, pt, aad)
		e.open(g12, nonce, sealed12, aad)
		failRow("fail-tag12-last", 12, g12, nonce, flip(sealed12, len(sealed12)-1), aad)
	}

	// ---- inc32: gcmInc32 on the last four bytes.
	for i, tail := range []string{"00000000", "00000001", "000000ff", "00ffffff", "fffffffe", "ffffffff"} {
		cb := append(katPattern(10*i, 12), katUnhex(t, tail)...)
		in := katHex(cb)
		var a [16]byte
		copy(a[:], cb)
		gcmInc32(&a)
		kat.add("inc32", fmt.Sprintf("{ label := \"inc32-%s\", kind := .inc32, counter := \"%s\", out := \"%s\" }", tail, in, katHex(a[:])))
	}

	// ---- ctr: gcmCounterCryptGeneric across the 32-bit wrap.
	for _, n := range []int{48, 17, 0} {
		key := katPattern(1, 16)
		b := e.block(key)
		var ctr [16]byte
		copy(ctr[:], append(katPattern(77, 12), 0xff, 0xff, 0xff, 0xfe))
		in := katHex(ctr[:])
		src := katPattern(200, n)
		out := make([]byte, n)
		gcmCounterCryptGeneric(b, out, src, &ctr)
		kat.add("ctr", fmt.Sprintf("{ label := \"ctr-%d\", kind := .ctr, key := \"%s\", counter := \"%s\", pt := \"%s\", ct := \"%s\", out := \"%s\" }",
			n, katHex(key), in, katHex(src), katHex(out), katHex(ctr[:])))
	}

	// ---- j0: deriveCounterGeneric.
	for _, n := range []int{1, 7, 8, 11, 12, 13, 16, 17, 32, 60, 128, 255} {
		key := katPattern(1, 16)
		b := e.block(key)
		var H, counter [16]byte
		aes.EncryptBlockInternal(b, H[:], H[:])
		nonce := katPattern(100, n)
		deriveCounterGeneric(&H, &counter, nonce)
		kat.add("j0", fmt.Sprintf("{ label := \"j0-%d\", kind := .j0, key := \"%s\", h := \"%s\", nonce := \"%s\", out := \"%s\" }",
			n, katHex(key), katHex(H[:]), katHex(nonce), katHex(counter[:])))
	}

	// ---- ghash.
	{
		hPat := [16]byte(katPattern(500, 16))
		var hZero, hFF [16]byte
		for i := range hFF {
			hFF[i] = 0xff
		}
		type gh struct {
			label  string
			h      [16]byte
			inputs [][]byte
		}
		cases := []gh{
			{"ghash-none", hPat, nil},
			{"ghash-empty", hPat, [][]byte{{}}},
			{"ghash-1", hPat, [][]byte{katPattern(600, 1)}},
			{"ghash-15", hPat, [][]byte{katPattern(600, 15)}},
			{"ghash-16", hPat, [][]byte{katPattern(600, 16)}},
			{"ghash-17", hPat, [][]byte{katPattern(600, 17)}},
			{"ghash-16-16", hPat, [][]byte{katPattern(600, 16), katPattern(700, 16)}},
			{"ghash-20-33-16", hPat, [][]byte{katPattern(600, 20), katPattern(700, 33), katPattern(800, 16)}},
			{"ghash-h0", hZero, [][]byte{katPattern(600, 40)}},
			{"ghash-hff", hFF, [][]byte{katPattern(600, 40)}},
		}
		for _, c := range cases {
			h := c.h
			var out [16]byte
			ghash(&out, &h, c.inputs...)
			if pub := GHASH(&h, c.inputs...); !bytes.Equal(pub, out[:]) {
				t.Fatalf("%s: GHASH gives %x, ghash %x", c.label, pub, out)
			}
			ins := make([]string, len(c.inputs))
			for i, in := range c.inputs {
				ins[i] = katHex(in)
			}
			kat.add("ghash", fmt.Sprintf("{ label := %q, kind := .ghash, h := \"%s\", inputs := %s, out := \"%s\" }",
				c.label, katHex(h[:]), katHexList(ins), katHex(out[:])))
		}
	}

	// ---- field: reverseBits, ghashDouble, ghashAdd.
	{
		var args, res []uint64
		for i := 0; i < 16; i++ {
			args = append(args, uint64(i))
			res = append(res, uint64(reverseBits(i)))
		}
		kat.add("field", fmt.Sprintf("{ label := \"reversebits\", kind := .field, fn := \"reverseBits\", args := %s, res := %s }",
			katNatList(args), katNatList(res)))
		for i, x := range []gcmFieldElement{
			{0, 0},
			{0x0123456789abcdef, 0xfedcba9876543210},
			{0x8000000000000001, 0x0000000000000001},
			{0xffffffffffffffff, 0xffffffffffffffff},
		} {
			x := x
			d := ghashDouble(&x)
			kat.add("field", fmt.Sprintf("{ label := \"double-%d\", kind := .field, fn := \"ghashDouble\", args := %s, res := %s }",
				i, katNatList([]uint64{x.low, x.high}), katNatList([]uint64{d.low, d.high})))
		}
		for i, p := range [][2]gcmFieldElement{
			{{0x0123456789abcdef, 0xfedcba9876543210}, {0xffff0000ffff0000, 0x00ff00ff00ff00ff}},
			{{0xffffffffffffffff, 0}, {0xffffffffffffffff, 0xffffffffffffffff}},
		} {
			x, y := p[0], p[1]
			s := ghashAdd(&x, &y)
			kat.add("field", fmt.Sprintf("{ label := \"add-%d\", kind := .field, fn := \"ghashAdd\", args := %s, res := %s }",
				i, katNatList([]uint64{x.low, x.high, y.low, y.high}), katNatList([]uint64{s.low, s.high})))
		}
	}

	// ---- xor: subtle.XORBytes. dst is filled with 0xa5 first; `overlap` "x" or
	// "y" makes dst the same slice as x or y; `n` is the result and `out` dst
	// afterwards.
	{
		xorRow := func(label string, x, y []byte, dstLen int, overlap string) {
			var dst []byte
			switch overlap {
			case "x":
				x = append([]byte(nil), x...)
				dst = x
			case "y":
				y = append([]byte(nil), y...)
				dst = y
			default:
				dst = bytes.Repeat([]byte{0xa5}, dstLen)
			}
			xs, ys := katHex(x), katHex(y)
			n := subtle.XORBytes(dst, x, y)
			kat.add("xor", fmt.Sprintf("{ label := %q, kind := .xor, x := \"%s\", y := \"%s\", dstLen := %d, overlap := %q, n := %d, out := \"%s\" }",
				label, xs, ys, len(dst), overlap, n, katHex(dst)))
		}
		xorRow("xor-0", nil, katPattern(10, 3), 3, "")
		xorRow("xor-1", katPattern(10, 1), katPattern(20, 1), 1, "")
		xorRow("xor-16", katPattern(10, 16), katPattern(20, 16), 16, "")
		xorRow("xor-33", katPattern(10, 33), katPattern(20, 33), 33, "")
		xorRow("xor-unequal", katPattern(10, 20), katPattern(20, 33), 20, "")
		xorRow("xor-dst-longer", katPattern(10, 16), katPattern(20, 16), 40, "")
		xorRow("xor-dst-is-x", katPattern(10, 33), katPattern(20, 33), 33, "x")
		xorRow("xor-dst-is-y", katPattern(10, 33), katPattern(20, 33), 33, "y")
	}

	// ---- size: NonceSize and Overhead.
	for _, c := range [][2]int{{12, 16}, {7, 13}} {
		g := e.gcm(katPattern(1, 16), c[0], c[1])
		kat.add("size", fmt.Sprintf("{ label := \"size-%d-%d\", kind := .size, nonceSize := %d, tagSize := %d, res := %s }",
			c[0], c[1], c[0], c[1], katNatList([]uint64{uint64(g.NonceSize()), uint64(g.Overhead())})))
	}

	// ------------------------------------------------------------------
	// The CAVP selection, through seal/open, the public Seal/Open, and NIST's
	// expected output.
	cavp := map[int]*katTable{128: newKatTable(), 192: newKatTable(), 256: newKatTable()}
	raw, err := os.ReadFile(os.Getenv("KAT_CAVP"))
	if err != nil {
		t.Fatal(err)
	}
	for ln, line := range strings.Split(string(raw), "\n") {
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		f := strings.Split(line, "\t")
		if len(f) != 11 {
			t.Fatalf("gcm-cavp.tsv line %d: %d columns", ln+1, len(f))
		}
		kind, file, grp := f[0], f[2], f[3]
		bits, _ := strconv.Atoi(f[1])
		count, _ := strconv.Atoi(f[4])
		key, iv, inp, aad, ct, tag := katUnhex(t, f[5]), katUnhex(t, f[6]), katUnhex(t, f[7]), katUnhex(t, f[8]), katUnhex(t, f[9]), katUnhex(t, f[10])
		if len(key)*8 != bits {
			t.Fatalf("line %d: %d-bit key in a %d-bit row", ln+1, len(key)*8, bits)
		}
		label := fmt.Sprintf("%s %s #%d", file, grp, count)
		g := e.gcm(key, len(iv), len(tag))
		switch kind {
		case "enc":
			sealed := e.seal(g, iv, inp, aad)
			if !bytes.Equal(sealed, append(append([]byte(nil), ct...), tag...)) {
				t.Fatalf("%s: seal gives %x, NIST gives %x%x", label, sealed, ct, tag)
			}
			if back := e.open(g, iv, sealed, aad); !bytes.Equal(back, inp) {
				t.Fatalf("%s: open gives %x, NIST plaintext %x", label, back, inp)
			}
			cavp[bits].add("enc", fmt.Sprintf("{ label := %q, kind := .enc, bits := %d, key := \"%s\", iv := \"%s\", pt := \"%s\", aad := \"%s\", ct := \"%s\", tag := \"%s\" }",
				label, bits, f[5], f[6], f[7], f[8], f[9], f[10]))
		case "fail":
			e.openFail(g, iv, append(append([]byte(nil), inp...), tag...), aad)
			cavp[bits].add("fail", fmt.Sprintf("{ label := %q, kind := .fail, bits := %d, key := \"%s\", iv := \"%s\", pt := \"\", aad := \"%s\", ct := \"%s\", tag := \"%s\" }",
				label, bits, f[5], f[6], f[8], f[7], f[10]))
		default:
			t.Fatalf("line %d: kind %q", ln+1, kind)
		}
	}

	out := os.Getenv("KAT_OUTDIR")
	kat.write(t, "GcmVector", filepath.Join(out, "kat.lean"), filepath.Join(out, "kat.counts"))
	for _, bits := range []int{128, 192, 256} {
		cavp[bits].write(t, "CavpVector", filepath.Join(out, fmt.Sprintf("cavp%d.lean", bits)), filepath.Join(out, fmt.Sprintf("cavp%d.counts", bits)))
	}
}
