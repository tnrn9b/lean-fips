//go:build purego

package aes

// Generator for the known-answer table of Tests/AESKAT.lean: the AES block
// cipher of go1.24.7, run inside the real crypto/internal/fips140/aes
// package with the `purego` tag, so the code compiled is the generic one of
// the pinned aes_noasm.go and aes_generic.go. tools/gen-aes-kat.sh drops
// this file into GOROOT for one run and removes it afterwards.
//
// Every vector is computed by New, (*Block).Encrypt and (*Block).Decrypt;
// the generator also checks, for every key and block it emits, that Decrypt
// inverts Encrypt and that EncryptBlockInternal agrees with Encrypt.
//
// Byte patterns: patternByte i = (31*i + 7) mod 256. Pattern vector v of
// key size n uses key[j] = patternByte(64*v + j) and
// pt[j] = patternByte(64*v + 40 + j).

import (
	"bytes"
	"encoding/hex"
	"fmt"
	"os"
	"strings"
	"testing"
)

func patternByte(i int) byte { return byte((31*i + 7) % 256) }

func patternBytes(off, n int) []byte {
	b := make([]byte, n)
	for j := range b {
		b[j] = patternByte(off + j)
	}
	return b
}

func hx(b []byte) string { return hex.EncodeToString(b) }

func leanWords(ws []uint32) string {
	parts := make([]string, len(ws))
	for i, w := range ws {
		parts[i] = fmt.Sprintf("0x%08x", w)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func mustHex(t *testing.T, s string) []byte {
	b, err := hex.DecodeString(s)
	if err != nil {
		t.Fatal(err)
	}
	return b
}

func TestGenAesKAT(t *testing.T) {
	var rows []string
	counts := map[string]int{}
	order := []string{}
	add := func(group, row string) {
		if _, ok := counts[group]; !ok {
			order = append(order, group)
		}
		counts[group]++
		rows = append(rows, row)
	}

	newBlock := func(key []byte) *Block {
		b, err := New(key)
		if err != nil {
			t.Fatalf("New(%d bytes): %v", len(key), err)
		}
		if b == nil {
			t.Fatalf("New(%d bytes): nil block", len(key))
		}
		return b
	}
	// encrypt returns Encrypt's output, after checking that Decrypt inverts
	// it and that EncryptBlockInternal agrees.
	encrypt := func(b *Block, pt []byte) []byte {
		ct := make([]byte, 16)
		b.Encrypt(ct, pt)
		back := make([]byte, 16)
		b.Decrypt(back, ct)
		if !bytes.Equal(back, pt) {
			t.Fatalf("Decrypt(Encrypt(%x)) = %x", pt, back)
		}
		in := make([]byte, 16)
		EncryptBlockInternal(b, in, pt)
		if !bytes.Equal(in, ct) {
			t.Fatalf("EncryptBlockInternal(%x) = %x, Encrypt gives %x", pt, in, ct)
		}
		return ct
	}
	block := func(group, label string, key, pt []byte) {
		ct := encrypt(newBlock(key), pt)
		add(group, fmt.Sprintf("{ label := %q, kind := .block, keyLen := %d, key := \"%s\", pt := \"%s\", ct := \"%s\" }",
			label, len(key), hx(key), hx(pt), hx(ct)))
	}
	roundKeys := func(group, label string, key []byte) {
		b := newBlock(key)
		n := b.roundKeysSize()
		if n != (b.rounds+1)*4 {
			t.Fatalf("roundKeysSize %d for %d rounds", n, b.rounds)
		}
		add(group, fmt.Sprintf("{ label := %q, kind := .roundKeys, keyLen := %d, key := \"%s\",\n    num := %d, enc := %s,\n    dec := %s }",
			label, len(key), hx(key), b.rounds, leanWords(b.enc[:n]), leanWords(b.dec[:n])))
	}

	// FIPS 197 Appendix C.1 to C.3: key 00 01 02 ..., plaintext
	// 00 11 22 ... ff. The script checks the three ciphertexts against the
	// standard's values; they are not taken from this output.
	fipsPT := mustHex(t, "00112233445566778899aabbccddeeff")
	fipsKeys := []struct {
		label string
		key   []byte
	}{
		{"fips197-C.1", patternSeq(16)},
		{"fips197-C.2", patternSeq(24)},
		{"fips197-C.3", patternSeq(32)},
	}
	for _, k := range fipsKeys {
		block("FIPS 197 C.1-C.3", k.label, k.key, fipsPT)
	}

	// AESAVS-style: VarTxt (zero key, the first i bits of the plaintext
	// set, i = 1..128) for each key size.
	zeroBlock := make([]byte, 16)
	for _, n := range []int{16, 24, 32} {
		for i := 1; i <= 128; i++ {
			block("varying plaintext", fmt.Sprintf("vartxt-%d-%d", n*8, i), make([]byte, n), leadingOnes(i, 16))
		}
	}
	// VarKey (zero plaintext, the first i bits of the key set).
	for _, n := range []int{16, 24, 32} {
		for i := 1; i <= n*8; i++ {
			block("varying key", fmt.Sprintf("varkey-%d-%d", n*8, i), leadingOnes(i, n), zeroBlock)
		}
	}

	// Pattern keys and plaintexts: 32 per key size.
	for _, n := range []int{16, 24, 32} {
		for v := 0; v < 32; v++ {
			block("pattern", fmt.Sprintf("pattern-%d-%d", n*8, v), patternBytes(64*v, n), patternBytes(64*v+40, 16))
		}
	}

	// Expanded keys: the three FIPS 197 keys, and four pattern keys per size.
	for _, k := range fipsKeys {
		roundKeys("expanded keys", k.label, k.key)
	}
	for _, n := range []int{16, 24, 32} {
		for v := 0; v < 4; v++ {
			roundKeys("expanded keys", fmt.Sprintf("pattern-%d-%d", n*8, v), patternBytes(64*v, n))
		}
	}

	// Bad key lengths: nil block and KeySizeError(len).
	for _, n := range []int{0, 1, 8, 15, 17, 23, 25, 31, 33, 48} {
		b, err := New(patternBytes(0, n))
		if b != nil || err == nil {
			t.Fatalf("New(%d bytes) = %v, %v; want nil, error", n, b, err)
		}
		kse, ok := err.(KeySizeError)
		if !ok {
			t.Fatalf("New(%d bytes): error of type %T", n, err)
		}
		add("bad key lengths", fmt.Sprintf("{ label := \"badkey-%d\", kind := .badKey, keyLen := %d, key := \"%s\", num := %d }",
			n, n, hx(patternBytes(0, n)), int(kse)))
	}

	// BlockSize.
	add("BlockSize", fmt.Sprintf("{ label := \"blocksize\", kind := .blockSize, keyLen := 16, key := \"%s\", num := %d }",
		hx(fipsKeys[0].key), newBlock(fipsKeys[0].key).BlockSize()))

	// EncryptBlockInternal against Encrypt, on four blocks under the
	// AES-128 key of C.1.
	for v := 0; v < 4; v++ {
		b := newBlock(fipsKeys[0].key)
		pt := patternBytes(64*v+40, 16)
		ct := make([]byte, 16)
		b.Encrypt(ct, pt)
		in := make([]byte, 16)
		EncryptBlockInternal(b, in, pt)
		if !bytes.Equal(in, ct) {
			t.Fatalf("EncryptBlockInternal(%x) = %x, Encrypt gives %x", pt, in, ct)
		}
		add("EncryptBlockInternal", fmt.Sprintf("{ label := \"internal-%d\", kind := .internal, keyLen := 16, key := \"%s\", pt := \"%s\", ct := \"%s\" }",
			v, hx(fipsKeys[0].key), hx(pt), hx(in)))
	}

	// The table, in chunks of 64 vectors (as the SHA-512 table is).
	const chunk = 64
	var b strings.Builder
	var names []string
	for c := 0; c*chunk < len(rows); c++ {
		name := fmt.Sprintf("vectors%02d", c)
		names = append(names, name)
		end := (c + 1) * chunk
		if end > len(rows) {
			end = len(rows)
		}
		fmt.Fprintf(&b, "def %s : List AesVector := [\n", name)
		for i, r := range rows[c*chunk : end] {
			sep := "  "
			if i > 0 {
				sep = ", "
			}
			fmt.Fprintf(&b, "%s%s\n", sep, r)
		}
		b.WriteString("]\n\n")
	}
	fmt.Fprintf(&b, "def vectors : List AesVector :=\n  %s\n", strings.Join(names, " ++ "))
	if err := os.WriteFile(os.Getenv("KAT_OUT"), []byte(b.String()), 0o644); err != nil {
		t.Fatal(err)
	}

	var c strings.Builder
	for _, g := range order {
		fmt.Fprintf(&c, "%s %d\n", g, counts[g])
	}
	if err := os.WriteFile(os.Getenv("KAT_COUNTS"), []byte(c.String()), 0o644); err != nil {
		t.Fatal(err)
	}
}

// patternSeq is 00 01 02 ... (n bytes), FIPS 197 Appendix C's keys.
func patternSeq(n int) []byte {
	b := make([]byte, n)
	for i := range b {
		b[i] = byte(i)
	}
	return b
}

// leadingOnes is n bytes whose first i bits are 1 and the rest 0.
func leadingOnes(i, n int) []byte {
	b := make([]byte, n)
	for k := 0; k < i; k++ {
		b[k/8] |= 0x80 >> (k % 8)
	}
	return b
}
