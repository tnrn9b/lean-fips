// Command sha512 prints the SHA-384/512 known-answer vector table, as Lean
// data, on standard output. It is run by tools/gen-sha512-kat.sh with a
// go1.24.7 toolchain and the `purego` build tag, so every digest is computed
// by crypto/internal/fips140/sha512 (reached through crypto/sha512) with the
// generic block function of the pinned sha512block.go.
//
// Every message is a prefix of one fixed byte pattern, byte i being
// (31*i + 7) mod 256, except "abc". A vector is a sequence of operations on
// one fresh digest: `write lo hi` writes pattern[lo:hi] (lo = hi is an empty
// write), `writeAbc` writes "abc", `sum` calls Sum(nil) and `reset` calls
// Reset. The vector records, in order, the hex of every Sum's result.
//
// Every vector is run three times on three fresh digests, with Sum called as
// Sum(nil), Sum([]byte{}) and Sum(make([]byte, 0)); the program exits 1,
// naming the vector, unless at every sum the three results have equal bytes,
// equal len and equal cap and none is nil. The table records the Sum(nil) run.
package main

import (
	"crypto/sha512"
	"encoding/hex"
	"fmt"
	"hash"
	"os"
	"reflect"
	"strings"
)

type variant struct {
	lean string
	mk   func() hash.Hash
}

var variants = []variant{
	{"sha384", sha512.New384},
	{"sha512", sha512.New},
	{"sha512_224", sha512.New512_224},
	{"sha512_256", sha512.New512_256},
}

type op struct {
	kind   int // 0 write, 1 writeAbc, 2 sum, 3 reset
	lo, hi int
}

func write(lo, hi int) op { return op{0, lo, hi} }

var (
	writeAbc = op{kind: 1}
	sum      = op{kind: 2}
	reset    = op{kind: 3}
)

func patternByte(i int) byte { return byte((31*i + 7) % 256) }

func pattern(n int) []byte {
	b := make([]byte, n)
	for i := range b {
		b[i] = patternByte(i)
	}
	return b
}

const maxLen = 300

func (o op) lean() string {
	switch o.kind {
	case 0:
		return fmt.Sprintf(".write %d %d", o.lo, o.hi)
	case 1:
		return ".writeAbc"
	case 3:
		return ".reset"
	}
	return ".sum"
}

type vector struct {
	variant string
	ops     []op
	sums    []string
}

// The three ways of passing an empty slice to Sum.
var sumArgs = []func() []byte{
	func() []byte { return nil },
	func() []byte { return []byte{} },
	func() []byte { return make([]byte, 0) },
}

type sumResult struct {
	hex      string
	len, cap int
}

func run(v variant, ops []op) vector {
	msg := pattern(maxLen)
	var runs [][]sumResult
	for _, arg := range sumArgs {
		h := v.mk()
		if p := reflect.TypeOf(h).Elem().PkgPath(); p != "crypto/internal/fips140/sha512" {
			fmt.Fprintf(os.Stderr, "sha512 kat: %s digest comes from %q, not crypto/internal/fips140/sha512\n", v.lean, p)
			os.Exit(1)
		}
		var rs []sumResult
		for _, o := range ops {
			switch o.kind {
			case 0:
				if _, err := h.Write(msg[o.lo:o.hi]); err != nil {
					panic(err)
				}
			case 1:
				if _, err := h.Write([]byte("abc")); err != nil {
					panic(err)
				}
			case 2:
				r := h.Sum(arg())
				if r == nil {
					fmt.Fprintf(os.Stderr, "sha512 kat: %s %s: Sum returned nil\n", v.lean, leanOps(ops))
					os.Exit(1)
				}
				rs = append(rs, sumResult{hex.EncodeToString(r), len(r), cap(r)})
			case 3:
				h.Reset()
			}
		}
		runs = append(runs, rs)
	}
	for k := 1; k < len(runs); k++ {
		if !reflect.DeepEqual(runs[0], runs[k]) {
			fmt.Fprintf(os.Stderr, "sha512 kat: %s %s: Sum(nil), Sum([]byte{}) and Sum(make([]byte, 0)) differ in bytes, length or capacity: %v vs %v\n", v.lean, leanOps(ops), runs[0], runs[k])
			os.Exit(1)
		}
	}
	sums := make([]string, len(runs[0]))
	for i, r := range runs[0] {
		sums[i] = r.hex
	}
	return vector{v.lean, ops, sums}
}

func leanOps(ops []op) string {
	ss := make([]string, len(ops))
	for i, o := range ops {
		ss[i] = o.lean()
	}
	return "[" + strings.Join(ss, ", ") + "]"
}

// The operation sequences, the same for every variant.
func cases() [][]op {
	var cs [][]op
	// "abc", and one write of every length 0 to 300 (0 is the empty message;
	// 111, 112, 127, 128, 239, 240, 255 and 256 are among them).
	cs = append(cs, []op{writeAbc, sum})
	for n := 0; n <= maxLen; n++ {
		cs = append(cs, []op{write(0, n), sum})
	}
	// Three multi-piece splits for each length class: empty writes around
	// one whole write; two halves; 13-byte pieces, which straddle the
	// 128-byte block, after an empty write.
	classes := []int{0, 1, 3, 111, 112, 113, 127, 128, 129, 239, 240, 255, 256, 300}
	for _, n := range classes {
		cs = append(cs, []op{write(0, 0), write(0, n), write(n, n), sum})
		k := n / 2
		cs = append(cs, []op{write(0, k), write(k, n), sum})
		c := []op{write(0, 0)}
		for lo := 0; lo < n; lo += 13 {
			hi := lo + 13
			if hi > n {
				hi = n
			}
			c = append(c, write(lo, hi))
		}
		cs = append(cs, append(c, sum))
	}
	// Sum twice on one digest.
	for _, n := range []int{0, 3, 111, 112, 128, 300} {
		cs = append(cs, []op{write(0, n), sum, sum})
	}
	cs = append(cs, []op{writeAbc, sum, sum})
	// Write after Sum: the second Sum is of the whole message.
	for _, kn := range [][2]int{{0, 3}, {1, 3}, {100, 128}, {112, 129}, {128, 256}, {129, 300}} {
		k, n := kn[0], kn[1]
		cs = append(cs, []op{write(0, k), sum, write(k, n), sum})
	}
	return cs
}

// The reset sequences, the same for every variant: each has at least one
// Reset. The constructors call Reset on a zero digest, so these are what
// show Reset's effect on a digest that has state.
func resetCases() [][]op {
	return [][]op{
		{reset, sum},
		{reset, writeAbc, sum},
		{write(0, 3), reset, sum},
		{write(0, 130), reset, sum},
		{write(0, 100), reset, write(0, 3), sum},
		{write(0, 200), reset, write(0, 111), sum},
		{write(0, 129), reset, write(0, 112), sum},
		{write(0, 300), reset, write(0, 300), sum},
		{write(0, 5), sum, reset, write(5, 50), sum},
		{write(0, 128), sum, reset, sum, write(0, 7), sum},
		{write(0, 50), reset, reset, write(50, 290), sum},
		{write(0, 77), reset, write(0, 0), write(0, 13), write(13, 128), write(128, 140), sum, sum},
	}
}

const chunk = 64

func emit(b *strings.Builder, name string, vs []vector) {
	fmt.Fprintf(b, "def %s : List KatVector := [\n", name)
	for i, v := range vs {
		ops := make([]string, len(v.ops))
		for j, o := range v.ops {
			ops[j] = o.lean()
		}
		sums := make([]string, len(v.sums))
		for j, s := range v.sums {
			sums[j] = "\"" + s + "\""
		}
		sep := "  "
		if i > 0 {
			sep = ", "
		}
		fmt.Fprintf(b, "%s⟨.%s, [%s],\n    [%s]⟩\n", sep, v.variant, strings.Join(ops, ", "), strings.Join(sums, ",\n     "))
	}
	b.WriteString("]\n\n")
}

func main() {
	var vs []vector
	for _, v := range variants {
		for _, ops := range cases() {
			vs = append(vs, run(v, ops))
		}
	}
	var rvs []vector
	for _, v := range variants {
		for _, ops := range resetCases() {
			rvs = append(rvs, run(v, ops))
		}
	}
	var b strings.Builder
	fmt.Fprintf(&b, "/-! The vector table: %d vectors, %d operation sequences for each of the\n", len(vs), len(vs)/len(variants))
	b.WriteString("    four variants. Data only: no `#guard` here. -/\n\n")
	b.WriteString("inductive Variant | sha384 | sha512 | sha512_224 | sha512_256\n  deriving DecidableEq, Repr\n\n")
	b.WriteString("/-- `write lo hi` writes `pattern[lo:hi]`; `writeAbc` writes \"abc\"; `sum` calls `Sum(nil)`; `reset` calls `Reset`. -/\n")
	b.WriteString("inductive Op | write (lo hi : Nat) | writeAbc | sum | reset\n  deriving DecidableEq, Repr\n\n")
	b.WriteString("/-- The ops run on one fresh digest of `variant`; `sums` is the hex of every\n    `Sum` result, in order. -/\n")
	b.WriteString("structure KatVector where\n  variant : Variant\n  ops : List Op\n  sums : List String\n  deriving Repr\n\n")
	b.WriteString("/-- Byte `i` of the message pattern every `write` reads. -/\n")
	b.WriteString("def patternByte (i : Nat) : UInt8 := UInt8.ofNat ((31 * i + 7) % 256)\n\n")
	var names []string
	for c := 0; c*chunk < len(vs); c++ {
		name := fmt.Sprintf("vectors%02d", c)
		names = append(names, name)
		end := (c + 1) * chunk
		if end > len(vs) {
			end = len(vs)
		}
		emit(&b, name, vs[c*chunk:end])
	}
	fmt.Fprintf(&b, "def vectors : List KatVector :=\n  %s\n", strings.Join(names, " ++ "))
	fmt.Fprintf(&b, "\n/-! The reset vectors: %d vectors, %d operation sequences for each of the four variants, each with at least one Reset. -/\n\n", len(rvs), len(rvs)/len(variants))
	emit(&b, "resetVectors", rvs)
	os.Stdout.WriteString(b.String())
}
