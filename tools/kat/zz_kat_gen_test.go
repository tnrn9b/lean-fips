package subtle

// Generator for the Lean differential KAT. Lives inside the real package so
// the vectors come from the actual stdlib implementation, not a copy.

import (
	"fmt"
	"math"
	"math/rand"
	"os"
	"runtime"
	"strings"
	"testing"
)

func bytesLit(b []byte) string {
	if len(b) == 0 {
		return "#[]"
	}
	p := make([]string, len(b))
	for i, v := range b {
		p[i] = fmt.Sprint(v)
	}
	return "#[" + strings.Join(p, ",") + "]"
}

// i32 renders a Go int32 as a Lean Int32 literal.
func i32(v int32) string {
	if v < 0 {
		return fmt.Sprintf("(%d)", v)
	}
	return fmt.Sprint(v)
}

func i64(v int) string {
	if v < 0 {
		return fmt.Sprintf("(%d)", v)
	}
	return fmt.Sprint(v)
}

func TestGenKAT(t *testing.T) {
	out := os.Getenv("KAT_OUT")
	if out == "" {
		t.Skip("KAT_OUT not set")
	}
	sum := os.Getenv("KAT_SRC_SHA")
	if sum == "" {
		t.Fatal("KAT_SRC_SHA not set")
	}

	rng := rand.New(rand.NewSource(20261028))
	var b strings.Builder

	fmt.Fprintf(&b, `/-
  AUTO-GENERATED — do not edit by hand.

  Differential known-answer vectors for the shallow embedding in
  GoFips140Lean/Fips140/Subtle.lean.

  Every expected value below was produced by CALLING the real
  crypto/internal/fips140/subtle functions, from a generator compiled inside
  that package. These theorems therefore witness that the Lean model agrees
  with Go, which is a different claim from the specs in Subtle.lean (that the
  Lean model satisfies its specification). Both are needed: a faithful model
  of the wrong function, or an unfaithful model of the right one, would each
  pass only one of the two.

  Provenance
    go version   %s
    GOARCH       %s
    source       crypto/internal/fips140/subtle/constant_time.go
    sha256       %s
    seed         20261028 (math/rand, deterministic)

  Regenerate with tools/gen-kat.sh. That script's version guard refuses to run
  against a stdlib whose constant_time.go or xor.go sha256 differs from the
  pinned one, so the vectors cannot be silently regenerated against another Go
  release. Nothing re-checks them after the fact: the guard is the protection.
-/
import GoFips140Lean.Fips140.Subtle

namespace Go.Fips140.Subtle.KAT

open Go

/-- Total wrapper: the embedding takes the length equality as a proof
    argument, which a vector list cannot supply inline. -/
def copyKat (v : Int64) (x y : Array UInt8) : Array UInt8 :=
  if h : x.size = y.size then constantTimeCopy v x y h else #[]

`, runtime.Version(), runtime.GOARCH, sum)

	// ---- ConstantTimeByteEq -------------------------------------------------
	// Exhaustive on the Go side; we ship a sample plus every edge byte.
	edges8 := []uint8{0, 1, 2, 0x0F, 0x10, 0x7F, 0x80, 0xFE, 0xFF}
	type be struct{ x, y uint8 }
	var beV []be
	for _, x := range edges8 {
		for _, y := range edges8 {
			beV = append(beV, be{x, y})
		}
	}
	for i := 0; i < 48; i++ {
		x := uint8(rng.Intn(256))
		beV = append(beV, be{x, x}) // force equal cases
		beV = append(beV, be{uint8(rng.Intn(256)), uint8(rng.Intn(256))})
	}
	fmt.Fprintf(&b, "def byteEqVectors : List (UInt8 × UInt8 × Int64) := [\n")
	for i, v := range beV {
		sep := ","
		if i == len(beV)-1 {
			sep = ""
		}
		fmt.Fprintf(&b, "  (%d, %d, %s)%s\n", v.x, v.y, i64(ConstantTimeByteEq(v.x, v.y)), sep)
	}
	fmt.Fprintf(&b, "]\n\n#guard decide (byteEqVectors.all (fun v => constantTimeByteEq v.1 v.2.1 == v.2.2) = true)\ntheorem byteEq_kat :\n    byteEqVectors.all (fun v => constantTimeByteEq v.1 v.2.1 == v.2.2) = true := by\n  decide\n\n")

	// ---- ConstantTimeEq -----------------------------------------------------
	edges32 := []int32{math.MinInt32, math.MinInt32 + 1, -2, -1, 0, 1, 2, math.MaxInt32 - 1, math.MaxInt32}
	type eqv struct{ x, y int32 }
	var eqV []eqv
	for _, x := range edges32 {
		for _, y := range edges32 {
			eqV = append(eqV, eqv{x, y})
		}
	}
	for i := 0; i < 40; i++ {
		x := int32(rng.Uint32())
		eqV = append(eqV, eqv{x, x})
		eqV = append(eqV, eqv{int32(rng.Uint32()), int32(rng.Uint32())})
	}
	fmt.Fprintf(&b, "def eqVectors : List (Int32 × Int32 × Int64) := [\n")
	for i, v := range eqV {
		sep := ","
		if i == len(eqV)-1 {
			sep = ""
		}
		fmt.Fprintf(&b, "  (%s, %s, %s)%s\n", i32(v.x), i32(v.y), i64(ConstantTimeEq(v.x, v.y)), sep)
	}
	fmt.Fprintf(&b, "]\n\n#guard decide (eqVectors.all (fun v => constantTimeEq v.1 v.2.1 == v.2.2) = true)\ntheorem eq_kat :\n    eqVectors.all (fun v => constantTimeEq v.1 v.2.1 == v.2.2) = true := by\n  decide\n\n")

	// ---- ConstantTimeSelect -------------------------------------------------
	selEdges := []int{math.MinInt64, -1, 0, 1, 0xAA, 0x55, math.MaxInt64}
	type selv struct{ v, x, y int }
	var selV []selv
	for _, v := range []int{0, 1} {
		for _, x := range selEdges {
			for _, y := range selEdges {
				selV = append(selV, selv{v, x, y})
			}
		}
	}
	fmt.Fprintf(&b, "def selectVectors : List (Int64 × Int64 × Int64 × Int64) := [\n")
	for i, s := range selV {
		sep := ","
		if i == len(selV)-1 {
			sep = ""
		}
		fmt.Fprintf(&b, "  (%s, %s, %s, %s)%s\n", i64(s.v), i64(s.x), i64(s.y), i64(ConstantTimeSelect(s.v, s.x, s.y)), sep)
	}
	fmt.Fprintf(&b, "]\n\n#guard decide (selectVectors.all (fun v => constantTimeSelect v.1 v.2.1 v.2.2.1 == v.2.2.2) = true)\ntheorem select_kat :\n    selectVectors.all (fun v => constantTimeSelect v.1 v.2.1 v.2.2.1 == v.2.2.2) = true := by\n  decide\n\n")

	// ---- ConstantTimeLessOrEq -----------------------------------------------
	// Documented domain is 0 <= x,y <= 2^31-1. Stay inside it: outside, the Go
	// function's behaviour is explicitly undefined and pinning it would be
	// encoding an accident as a requirement.
	leEdges := []int{0, 1, 2, 1 << 15, math.MaxInt32 - 1, math.MaxInt32}
	type lev struct{ x, y int }
	var leV []lev
	for _, x := range leEdges {
		for _, y := range leEdges {
			leV = append(leV, lev{x, y})
		}
	}
	for i := 0; i < 40; i++ {
		x := rng.Intn(math.MaxInt32)
		leV = append(leV, lev{x, x}, lev{x, rng.Intn(math.MaxInt32)})
	}
	fmt.Fprintf(&b, "def lessOrEqVectors : List (Int64 × Int64 × Int64) := [\n")
	for i, v := range leV {
		sep := ","
		if i == len(leV)-1 {
			sep = ""
		}
		fmt.Fprintf(&b, "  (%s, %s, %s)%s\n", i64(v.x), i64(v.y), i64(ConstantTimeLessOrEq(v.x, v.y)), sep)
	}
	fmt.Fprintf(&b, "]\n\n#guard decide (lessOrEqVectors.all (fun v => constantTimeLessOrEq v.1 v.2.1 == v.2.2) = true)\ntheorem lessOrEq_kat :\n    lessOrEqVectors.all (fun v => constantTimeLessOrEq v.1 v.2.1 == v.2.2) = true := by\n  decide\n\n")

	// ---- ConstantTimeCompare ------------------------------------------------
	type cmpv struct{ x, y []byte }
	var cmpV []cmpv
	cmpV = append(cmpV,
		cmpv{[]byte{}, []byte{}},
		cmpv{[]byte{}, []byte{0}},
		cmpv{[]byte{0}, []byte{}},
		cmpv{[]byte{0}, []byte{0}},
		cmpv{[]byte{1, 2, 3}, []byte{1, 2, 3}},
		cmpv{[]byte{1, 2, 3}, []byte{1, 2, 4}},
		cmpv{[]byte{1, 2, 3}, []byte{1, 2}},
		cmpv{[]byte{0xFF, 0x00}, []byte{0xFF, 0x00}},
	)
	for i := 0; i < 40; i++ {
		n := rng.Intn(9)
		x := make([]byte, n)
		rng.Read(x)
		y := make([]byte, n)
		copy(y, x)
		cmpV = append(cmpV, cmpv{x, y}) // equal
		if n > 0 {
			z := make([]byte, n)
			copy(z, x)
			z[rng.Intn(n)] ^= byte(1 + rng.Intn(255))
			cmpV = append(cmpV, cmpv{x, z}) // differ in one byte
		}
		w := make([]byte, rng.Intn(9))
		rng.Read(w)
		cmpV = append(cmpV, cmpv{x, w}) // possibly different lengths
	}
	fmt.Fprintf(&b, "def compareVectors : List (Array UInt8 × Array UInt8 × Int64) := [\n")
	for i, v := range cmpV {
		sep := ","
		if i == len(cmpV)-1 {
			sep = ""
		}
		fmt.Fprintf(&b, "  (%s, %s, %s)%s\n", bytesLit(v.x), bytesLit(v.y), i64(ConstantTimeCompare(v.x, v.y)), sep)
	}
	fmt.Fprintf(&b, "]\n\n#guard decide (compareVectors.all (fun v => constantTimeCompare v.1 v.2.1 == v.2.2) = true)\ntheorem compare_kat :\n    compareVectors.all (fun v => constantTimeCompare v.1 v.2.1 == v.2.2) = true := by\n  decide\n\n")

	// ---- ConstantTimeCopy ---------------------------------------------------
	type cpv struct {
		v    int
		x, y []byte
	}
	var cpV []cpv
	for i := 0; i < 36; i++ {
		n := rng.Intn(9)
		x := make([]byte, n)
		rng.Read(x)
		y := make([]byte, n)
		rng.Read(y)
		cpV = append(cpV, cpv{rng.Intn(2), x, y})
	}
	cpV = append(cpV,
		cpv{0, []byte{}, []byte{}},
		cpv{1, []byte{}, []byte{}},
		cpv{1, []byte{0x00, 0xFF}, []byte{0xFF, 0x00}},
		cpv{0, []byte{0x00, 0xFF}, []byte{0xFF, 0x00}},
	)
	fmt.Fprintf(&b, "def copyVectors : List (Int64 × Array UInt8 × Array UInt8 × Array UInt8) := [\n")
	for i, c := range cpV {
		dst := make([]byte, len(c.x))
		copy(dst, c.x)
		ConstantTimeCopy(c.v, dst, c.y)
		sep := ","
		if i == len(cpV)-1 {
			sep = ""
		}
		fmt.Fprintf(&b, "  (%s, %s, %s, %s)%s\n", i64(c.v), bytesLit(c.x), bytesLit(c.y), bytesLit(dst), sep)
	}
	fmt.Fprintf(&b, "]\n\n#guard decide (copyVectors.all (fun v => copyKat v.1 v.2.1 v.2.2.1 == v.2.2.2) = true)\ntheorem copy_kat :\n    copyVectors.all (fun v => copyKat v.1 v.2.1 v.2.2.1 == v.2.2.2) = true := by\n  decide\n\n")

	fmt.Fprintf(&b, "end Go.Fips140.Subtle.KAT\n")

	if err := os.WriteFile(out, []byte(b.String()), 0644); err != nil {
		t.Fatal(err)
	}
	t.Logf("wrote %s: %d byteEq, %d eq, %d select, %d lessOrEq, %d compare, %d copy",
		out, len(beV), len(eqV), len(selV), len(leV), len(cmpV), len(cpV))
}

// Independent exhaustive check: ConstantTimeByteEq really is the equality
// indicator over its whole domain. Combined with the exhaustive Lean proof of
// the same statement, this gives Go/Lean agreement on all 65536 pairs without
// shipping 65536 vectors.
func TestByteEqExhaustive(t *testing.T) {
	for i := 0; i < 256; i++ {
		for j := 0; j < 256; j++ {
			want := 0
			if i == j {
				want = 1
			}
			if got := ConstantTimeByteEq(uint8(i), uint8(j)); got != want {
				t.Fatalf("ConstantTimeByteEq(%d,%d) = %d, want %d", i, j, got, want)
			}
		}
	}
}
