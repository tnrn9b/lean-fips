// goprobe-predeclared pins what Go does with a package type declaration
// whose name is a predeclared type name. Here `type int8 int` shadows the
// universe block's int8 throughout the package, so `w`'s parameter and
// result are 64-bit integers and w(100) is 200. Lowering reads a basic type
// name as the predeclared type without consulting the package's
// declarations, which would give -56 (the 8-bit wrap); so `typeTable`
// refuses such a declaration by name, for every predeclared type name
// (GoFips140Lean/Go/Lower.lean, `predeclaredTypeName`). The refusal is
// guarded in Tests/Lower.lean.
//
// Run: cd tools/goprobe-predeclared && go run .
// Last run: go1.24.7 darwin/arm64, 2026-11-06 (GOTOOLCHAIN=local). The value
// depends on int being 64 bits wide, as it is on every target in scope.
package main

import "fmt"

type int8 int

func w(a int8) int8 { return a + 100 }

func main() { fmt.Println("w(100)", w(100)) }
