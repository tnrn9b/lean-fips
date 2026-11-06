// goprobe-nil pins the Go-side values behind two evaluator values: the nil
// pointer (GoValue.nilPtr) and an error of a declared integer type
// (GoValue.errVal). It is the probe cited by GoFips140Lean/Go/Value.lean and
// GoFips140Lean/Go/Semantics.lean for them, and every expected value in the
// `NilErr` section of Tests/Lower.lean and the nil-pointer and typed-error
// guards of Tests/SemanticsStmt.lean is read off its output.
//
// `f` is the shape of crypto/internal/fips140/aes's newOutlined: on a bad
// argument it returns a nil pointer and a value of a declared integer type
// as its error; otherwise a fresh pointer and the nil error. The program
// prints, for each argument:
//   - whether the pointer is nil and whether the error is nil;
//   - the error's dynamic type and value, read back by the type assertion
//     err.(E) and compared with E(n), as a harness reads KeySizeError;
//   - whether reading a field through the returned nil pointer panics;
//   - `p == nil` and `nil != p` computed inside the program (isNil, notNil);
//   - two typed errors compared (cmp): E(5) and F(5), of different dynamic
//     types, are not equal, which is why lowering refuses to carry a typed
//     error into an `error` as a bare integer;
//   - two pointer conversions of one *int compared as errors (l5, l6): *E
//     and *F are different dynamic types, so they are not equal, which is
//     why a call whose signature lowering lacks is refused outright (a
//     pointer conversion lowers to its bare operand), and why so is an
//     append to a slice whose element type lowering lacks (l7).
//
// Run: cd tools/goprobe-nil && go run .
// Last run: go1.24.7 darwin/arm64, 2026-11-06 (GOTOOLCHAIN=local). The values
// do not depend on the platform (no int size, shift or layout is involved).
package main

import "fmt"

type T struct{ x int }

type E int

// Error makes E an error, as KeySizeError.Error does (whose body, strconv,
// is outside the fragment and is not what the harness reads).
func (e E) Error() string { return "E" }

func f(n int) (*T, error) {
	if n != 1 {
		return nil, E(n)
	}
	return new(T), nil
}

// g reads a field through f's pointer when f returned an error: a nil
// dereference, which panics.
func g(n int) int {
	p, err := f(n)
	if err != nil {
		return p.x
	}
	return 0
}

func derefPanics(n int) (panicked bool) {
	defer func() {
		if recover() != nil {
			panicked = true
		}
	}()
	g(n)
	return false
}

// isNil and notNil compare f's pointer with nil inside the program, as a
// translated function does.
func isNil(n int) bool {
	p, _ := f(n)
	return p == nil
}

func notNil(n int) bool {
	p, _ := f(n)
	return nil != p
}

// cmp compares two errors; two typed errors of different dynamic types
// with the same integer value are not equal.
func cmp(a error, b error) bool { return a == b }

type F int

func (e F) Error() string { return "F" }

// l5 and l6 pass pointer conversions of a *int to cmp: *E and *F each
// implement error (their method sets include E.Error and F.Error), and the
// two dynamic types differ, so the errors are not equal even when both
// pointers are one. Lowering translates (*E)(p) to the bare p, so it cannot
// tell such an argument from one that is never an error; a call whose
// signature it does not have is refused outright.
func l5(p *int) bool { return cmp((*E)(p), (*F)(p)) }

func l6(p *int, q *int) bool { return cmp((*E)(p), (*F)(q)) }

// S2 holds a slice of errors; l7 appends the same two pointer conversions
// to it through a field and compares the elements. Lowering does not know a
// field's element type, so an append to it is refused rather than cleared.
type S2 struct{ es []error }

func l7(p *int) bool {
	s := new(S2)
	s.es = append(s.es, (*E)(p), (*F)(p))
	return s.es[0] == s.es[1]
}

func main() {
	x := 7
	fmt.Printf("l5(&x) %v; l6(&x, &x) %v; l7(&x) %v\n", l5(&x), l6(&x, &x), l7(&x))
	for _, n := range []int{5, 1} {
		fmt.Printf("isNil(%d) %v; notNil(%d) %v\n", n, isNil(n), n, notNil(n))
	}
	fmt.Printf("cmp(E(5), F(5)) %v; cmp(E(5), E(5)) %v\n", cmp(E(5), F(5)), cmp(E(5), E(5)))
	for _, n := range []int{5, 1, 0, 16} {
		p, err := f(n)
		e, isE := err.(E)
		fmt.Printf("f(%d): p == nil %v; err == nil %v; err.(E) ok %v; err.(E) == E(%d) %v; value %d; deref panics %v\n",
			n, p == nil, err == nil, isE, n, isE && e == E(n), int(e), derefPanics(n))
	}
}
