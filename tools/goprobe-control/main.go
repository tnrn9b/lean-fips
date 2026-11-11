// goprobe-control pins the Go-side values for two statement forms of
// GoFips140Lean/Go/Semantics.lean: the general `if c { … } else { … }`
// (`GoStmt.ifElse`) and the condition loop `for c { … }` (`GoStmt.forCond`).
// Every expected value in the "General if/else and condition loops" section
// of Tests/SemanticsStmt.lean is read off a real toolchain here, and each
// function below is the Go text of one statement list there, under the same
// name.
//
// What it covers:
//   - each branch of an `if`/`else` taken (ifElse);
//   - a branch is a block: a name it declares is gone after it, and an
//     assignment to an outer name survives it (ifScope);
//   - nested `if`/`else` with a `return` in a branch, and the statement after
//     the `if` reached only when no branch returned (nested);
//   - a condition loop summing until its condition fails, with the number of
//     iterations it ran, which is the least loop fuel the model needs
//     (sumCond);
//   - `break` inside a condition loop, as `if c { break }` and inside an
//     `else` branch, and `return` inside one (brkCond, brkElse, retCond);
//   - a condition false at the first test: no iteration (noIter);
//   - a name the loop body declares is gone after each iteration (bodyScope);
//   - a `break` in an inner loop inside a condition loop leaves the inner
//     loop only, and the outer one runs on (brkInner);
//   - a name shadowed inside a branch, and assigned there, is the outer
//     variable again after the `if` (ifShadow);
//   - `||` on two bools: its truth table, and that `true || panics()` does
//     not call `panics` (orTable); and the `||` miniature of
//     Tests/Lower.lean, `a < 12 || a > 16` (orRange). The `||` lines pin
//     the Go side of `binVal .or` on bools (Tests/SemanticsExpr.lean) and of
//     the lowered miniature (Tests/Lower.lean). The model evaluates both
//     operands; lowering refuses a call, `new(T)` or package variable in the
//     right operand, so the order cannot be observed.
//
// Loop fuel itself has no Go counterpart: Go runs a condition loop until its
// condition fails. The model's out-of-fuel result says only that more fuel
// is needed; the iteration counts printed here are what the guards' fuel is
// measured against.
//
// Run: cd tools/goprobe-control && go run .
// Last run: go1.24.7 darwin/arm64, 2026-11-11, GOTOOLCHAIN=local, the whole
// program, for orTable and orRange (added then); `go vet` and `gofmt -l` are
// clean. Before that: go1.24.7 darwin/arm64, 2026-11-04. Output:
//
//	ifElse(5) 10
//	ifElse(1) 20
//	ifScope y w 1 5
//	nested(20) 2
//	nested(5) 1
//	nested(-1) 0
//	sumCond s i iterations 10 5 5
//	brkCond s i 21 7
//	brkElse s i 15 6
//	retCond 40
//	noIter 0
//	bodyScope t i 100 3
//	brkInner i c 3 6
//	ifShadow 1
//	or false false false
//	or false true true
//	or true false true
//	or true true true
//	true || panics() true (no panic)
//	orRange 11 true
//	orRange 12 false
//	orRange 16 false
//	orRange 17 true
package main

import "fmt"

func ifElse(x int) int {
	r := 0
	if x > 3 {
		r = 10
	} else {
		r = 20
	}
	return r
}

func ifScope() (int, int) {
	y := 1
	w := 1
	if y == 1 {
		y := 2
		z := 3
		_, _ = y, z
		w = 5
	} else {
	}
	return y, w
}

func nested(x int) int {
	if x > 0 {
		if x > 10 {
			return 2
		} else {
			return 1
		}
	} else {
	}
	return 0
}

func sumCond() (int, int, int) {
	s := 0
	i := 0
	iters := 0
	for i < 5 {
		s += i
		i++
		iters++
	}
	return s, i, iters
}

func brkCond() (int, int) {
	s := 0
	i := 0
	for i < 100 {
		if i == 7 {
			break
		}
		s += i
		i++
	}
	return s, i
}

func brkElse() (int, int) {
	s := 0
	i := 0
	for i < 100 {
		if s > 10 {
			break
		} else {
			s += i
		}
		i++
	}
	return s, i
}

func retCond() int {
	i := 0
	for i < 100 {
		if i == 4 {
			return i * 10
		} else {
		}
		i++
	}
	return -1
}

func noIter() int {
	n := 0
	for n > 0 {
		n++
	}
	return n
}

func bodyScope() (int, int) {
	t := 100
	i := 0
	for i < 3 {
		t := i
		_ = t
		i++
	}
	return t, i
}

func brkInner() (int, int) {
	i := 0
	c := 0
	for i < 3 {
		j := 0
		for j < 10 {
			if j == 2 {
				break
			}
			c++
			j++
		}
		i++
	}
	return i, c
}

func ifShadow() int {
	x := 1
	if x == 1 {
		x := 2
		x = 3
		_ = x
	} else {
	}
	return x
}

func main() {
	fmt.Println("ifElse(5)", ifElse(5))
	fmt.Println("ifElse(1)", ifElse(1))
	y, w := ifScope()
	fmt.Println("ifScope y w", y, w)
	fmt.Println("nested(20)", nested(20))
	fmt.Println("nested(5)", nested(5))
	fmt.Println("nested(-1)", nested(-1))
	s, i, iters := sumCond()
	fmt.Println("sumCond s i iterations", s, i, iters)
	s, i = brkCond()
	fmt.Println("brkCond s i", s, i)
	s, i = brkElse()
	fmt.Println("brkElse s i", s, i)
	fmt.Println("retCond", retCond())
	fmt.Println("noIter", noIter())
	t, i := bodyScope()
	fmt.Println("bodyScope t i", t, i)
	i, c := brkInner()
	fmt.Println("brkInner i c", i, c)
	fmt.Println("ifShadow", ifShadow())
	orTable()
}

// panics stops the program if it is ever called; orTable calls it only as
// the right operand of a `||` whose left operand is true.
func panics() bool {
	panic("the right operand of || was evaluated")
}

// orTable prints `a || b` for the four pairs of bools, then the result of
// `true || panics()`: Go evaluates the right operand of `||` only when the
// left one is false, so the program does not panic. Variables, not
// constants, so nothing is folded at compile time.
func orTable() {
	for _, a := range []bool{false, true} {
		for _, b := range []bool{false, true} {
			fmt.Println("or", a, b, a || b)
		}
	}
	t := true
	fmt.Println("true || panics()", t || panics(), "(no panic)")
	for _, a := range []int{11, 12, 16, 17} {
		fmt.Println("orRange", a, orRange(a, 0))
	}
}

// orRange is the miniature of Tests/Lower.lean that lowers `||`, the shape
// of newGCM's tag-size check.
func orRange(a, b int) bool {
	return a < 12 || a > 16
}
