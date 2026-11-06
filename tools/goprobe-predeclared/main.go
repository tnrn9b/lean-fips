// goprobe-predeclared pins what Go does with a package-level declaration
// whose name is a predeclared identifier: the declaration shadows the
// universe block's meaning throughout the package.
//
//   - `type int8 int`: w's parameter and result are 64-bit integers, so
//     w(100) is 200. Lowering reads a basic type name as the predeclared
//     type without consulting the package's declarations, which would give
//     -56 (the 8-bit wrap).
//   - `func min(a, b int) int { return a - b }`: m(5, 3) is 2. Lowering
//     reads a call of min as the builtin, which would give 3.
//   - `func uint8(x int) int { return x + 1 }`: k(300) is 301. Lowering
//     reads uint8(n) as the conversion, which would give 44.
//   - `const len = 7` and `var make = 9`: lm() is 16; lowering would read
//     the names as the builtins.
//
// So `typeTable`, `sigTable`, `pkgOf` and the package tables refuse every
// package-level declaration (type, func, const, var) named like a
// predeclared identifier (GoFips140Lean/Go/Lower.lean, `predeclaredIdent`,
// `declNameOk`). A method may carry such a name; it shadows nothing. The
// refusals are guarded in Tests/Lower.lean.
//
// Run: cd tools/goprobe-predeclared && go run .
// Last run: go1.24.7 darwin/arm64, 2026-11-06 (GOTOOLCHAIN=local). The
// values depend on int being 64 bits wide, as it is on every target in
// scope.
package main

import "fmt"

type int8 int

func w(a int8) int8 { return a + 100 }

func min(a int, b int) int { return a - b }

func m(a int, b int) int { return min(a, b) }

func uint8(x int) int { return x + 1 }

func k(n int) int { return uint8(n) }

const len = 7

var make = 9

func lm() int { return len + make }

func main() {
	fmt.Println("w(100)", w(100))
	fmt.Println("m(5, 3)", m(5, 3))
	fmt.Println("k(300)", k(300))
	fmt.Println("lm()", lm())
}
