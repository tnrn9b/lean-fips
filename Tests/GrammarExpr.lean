import GoFips140Lean.Go.Grammar
import GoFips140Lean.Go.Semantics
import Tests.Lower

/-! # Expression grammar

**Since Phase 1 the grammar parses into the surface tree** (`Go/Surface.lean`).
Every parse below is read through `GoTest.lx` or `GoTest.ls`
(`Tests/Lower.lean`), which lower it onto the evaluated tree, so the trees
pinned here are the ones pinned before. Where a note says a text parses to
`Go.rejectStmt`, it now parses to a surface statement that `Go.lower`
refuses, and `GoTest.ls` marks that statement `Go.rejectStmt`; the derivation
itself (`Go.lowered`) refuses the whole body instead.

The `go` external category parses Go expression text into `Go.GoExpr`. The
grammar is a parser and nothing else: `Go.evalExpr` is what gives the tree
meaning, and it is partial. So a rule can be wrong in two distinct ways, and
this file checks both for every rule declared:

1. it parses to the wrong tree, or
2. it parses to a well-formed tree that `evalExpr` then refuses.

The second is the dangerous one, because the AST looks fine on inspection and
only turns into `none` downstream. Every section below therefore pairs an AST
assertion with an evaluation, and the negative-literal section exists entirely
because of it.

The precedence guard in the second section is the one that distinguishes Go's
grammar from Lean's. -/

open Go

/-! ## States used by the checks -/

/-- Backing array 0 holds `#[10, 20, 30, 40]`; every other array is empty. -/
def gStore : Store := { arrays := fun i => if i = 0 then #[10, 20, 30, 40] else #[] }

/-- `x = y = 7 : uint8`, the state the `ConstantTimeByteEq` body is read in. -/
def gEq : State := { env := [("x", .u8 7), ("y", .u8 7)], store := gStore }

/-- Typed numerics of several widths, plus a bool and two aliased slices. -/
def gV : State :=
  { env :=
      [ ("a", .u32 5), ("b", .u8 1), ("c", .u64 5)
      , ("px", .i32 5), ("nx", .i32 (-1)), ("ni", .i64 (-8))
      , ("s", .sl ⟨0, 1, 2⟩), ("t", .sl ⟨0, 1, 2⟩)
      , ("flag", .bool true), ("i1", .i64 1), ("im", .i64 (-1)) ]
  , store := gStore }

/-- `v`, `x`, `y` at `int`, the state `ConstantTimeSelect`'s body is read in. -/
def gSel (v x y : Int64) : State :=
  { env := [("v", .i64 v), ("x", .i64 x), ("y", .i64 y)], store := gStore }

/-! ## The real `ConstantTimeByteEq` body

  `func ConstantTimeByteEq(x, y uint8) int {`
  `  return int((uint32(x^y) - 1) >> 31)`
  `}`

  The expression text below is the `return` operand of that function,
  character for character. -/

#guard (GoTest.lx (fromExternal go "int((uint32(x^y) - 1) >> 31)"))
  = .conv .int
      (.bin .shr
        (.bin .sub (.conv .uint32 (.bin .xor (.var "x") (.var "y"))) (.lit 1))
        (.lit 31))

-- and the parse evaluates, to the value the expression semantics pinned for this body
#guard evalExpr gEq (GoTest.lx (fromExternal go "int((uint32(x^y) - 1) >> 31)"))
  = some (GoValue.i64 1)
#guard evalExpr { env := [("x", .u8 7), ("y", .u8 9)], store := gStore }
    (GoTest.lx (fromExternal go "int((uint32(x^y) - 1) >> 31)")) = some (GoValue.i64 0)

/-! ### `ConstantTimeEq`'s body, the other embedded expression

  `return int((uint64(uint32(x^y)) - 1) >> 63)` -/

#guard (GoTest.lx (fromExternal go "int((uint64(uint32(x^y)) - 1) >> 63)"))
  = .conv .int
      (.bin .shr
        (.bin .sub (.conv .uint64 (.conv .uint32 (.bin .xor (.var "x") (.var "y"))))
          (.lit 1))
        (.lit 63))

#guard evalExpr { env := [("x", .i32 5), ("y", .i32 5)], store := gStore }
    (GoTest.lx (fromExternal go "int((uint64(uint32(x^y)) - 1) >> 63)")) = some (GoValue.i64 1)
#guard evalExpr { env := [("x", .i32 5), ("y", .i32 6)], store := gStore }
    (GoTest.lx (fromExternal go "int((uint64(uint32(x^y)) - 1) >> 63)")) = some (GoValue.i64 0)

/-! ### `ConstantTimeLessOrEq`'s body

  `return int(((x32 - y32 - 1) >> 31) & 1)` — load-bearing for LEFT
  associativity: `x32 - y32 - 1` must be `(x32 - y32) - 1`. Read
  right-associatively it would be `x32 - (y32 - 1)`, a different function. -/

#guard (GoTest.lx (fromExternal go "int(((x32 - y32 - 1) >> 31) & 1)"))
  = .conv .int
      (.bin .and
        (.bin .shr (.bin .sub (.bin .sub (.var "x32") (.var "y32")) (.lit 1)) (.lit 31))
        (.lit 1))

#guard evalExpr { env := [("x32", .i32 3), ("y32", .i32 5)], store := gStore }
    (GoTest.lx (fromExternal go "int(((x32 - y32 - 1) >> 31) & 1)")) = some (GoValue.i64 1)
#guard evalExpr { env := [("x32", .i32 5), ("y32", .i32 3)], store := gStore }
    (GoTest.lx (fromExternal go "int(((x32 - y32 - 1) >> 31) & 1)")) = some (GoValue.i64 0)

/-! ## Go's operator precedence, which is not Lean's

  Go has five binary levels, highest first: `* / % << >> & &^`, then
  `+ - | ^`, then the comparisons, then `&&`, then `||`. Two of those
  placements are where a C or Lean intuition gives the wrong tree: `&` binds
  TIGHTER than `+`, and `|` and `^` sit at the SAME level as `+`.

  This is the mandated guard. It is load-bearing: with DSLean's
  argument-precedence line left commented out as upstream ships it, the same
  input parses as `^((v-1) & (x | ((v-1)&y)))` — a single `bnot` at the root
  instead of an `or`. -/

-- ^(v-1)&x | (v-1)&y groups as ((^(v-1))&x) | ((v-1)&y)
#guard (GoTest.lx (fromExternal go "^(v-1)&x | (v-1)&y"))
  = .bin .or (.bin .and (.bnot (.bin .sub (.var "v") (.lit 1))) (.var "x"))
             (.bin .and (.bin .sub (.var "v") (.lit 1)) (.var "y"))

-- The parse is `ConstantTimeSelect`, so it must select: `v=1` takes `x`,
-- `v=0` takes `y`. A mis-associated parse does not have this behaviour.
#guard evalExpr (gSel 1 42 99) (GoTest.lx (fromExternal go "^(v-1)&x | (v-1)&y"))
  = some (GoValue.i64 42)
#guard evalExpr (gSel 0 42 99) (GoTest.lx (fromExternal go "^(v-1)&x | (v-1)&y"))
  = some (GoValue.i64 99)

/-! ### The precedence ladder, level by level

  Each pair below is a case where getting the level wrong changes the tree. -/

-- `&` binds TIGHTER than `+`. (In C this would be `(1+2)&3`.)
#guard (GoTest.lx (fromExternal go "1 + 2 & 3"))
  = .bin .add (.lit 1) (.bin .and (.lit 2) (.lit 3))
#guard (GoTest.lx (fromExternal go "1 & 2 + 3"))
  = .bin .add (.bin .and (.lit 1) (.lit 2)) (.lit 3)
-- `&^` likewise.
#guard (GoTest.lx (fromExternal go "1 + 2 &^ 3"))
  = .bin .add (.lit 1) (.bin .andNot (.lit 2) (.lit 3))
-- shifts are at the `&` level too, so tighter than `+`
#guard (GoTest.lx (fromExternal go "1 + 2 << 3"))
  = .bin .add (.lit 1) (.bin .shl (.lit 2) (.lit 3))
#guard (GoTest.lx (fromExternal go "1 + 2 >> 3"))
  = .bin .add (.lit 1) (.bin .shr (.lit 2) (.lit 3))
-- `*` at that level as well
#guard (GoTest.lx (fromExternal go "1 + 2 * 3"))
  = .bin .add (.lit 1) (.bin .mul (.lit 2) (.lit 3))
#guard (GoTest.lx (fromExternal go "1 * 2 + 3 * 4"))
  = .bin .add (.bin .mul (.lit 1) (.lit 2)) (.bin .mul (.lit 3) (.lit 4))

-- `|` and `^` sit at the SAME level as `+` and `-`, not below. So these
-- associate left by the level rule rather than nesting by precedence.
#guard (GoTest.lx (fromExternal go "1 + 2 | 3"))
  = .bin .or (.bin .add (.lit 1) (.lit 2)) (.lit 3)
#guard (GoTest.lx (fromExternal go "1 | 2 + 3"))
  = .bin .add (.bin .or (.lit 1) (.lit 2)) (.lit 3)
#guard (GoTest.lx (fromExternal go "1 - 2 ^ 3"))
  = .bin .xor (.bin .sub (.lit 1) (.lit 2)) (.lit 3)
-- and the mixed case: `&` tighter than both of them
#guard (GoTest.lx (fromExternal go "1 & 2 | 3 & 4"))
  = .bin .or (.bin .and (.lit 1) (.lit 2)) (.bin .and (.lit 3) (.lit 4))
#guard (GoTest.lx (fromExternal go "1 & 2 ^ 3 & 4"))
  = .bin .xor (.bin .and (.lit 1) (.lit 2)) (.bin .and (.lit 3) (.lit 4))

-- the comparisons are looser than every arithmetic and bitwise operator
#guard (GoTest.lx (fromExternal go "1 + 2 < 3 * 4"))
  = .bin .lt (.bin .add (.lit 1) (.lit 2)) (.bin .mul (.lit 3) (.lit 4))
#guard (GoTest.lx (fromExternal go "1 | 2 == 3 & 4"))
  = .bin .eq (.bin .or (.lit 1) (.lit 2)) (.bin .and (.lit 3) (.lit 4))

-- unary binds tighter than every binary operator
#guard (GoTest.lx (fromExternal go "^x * y")) = .bin .mul (.bnot (.var "x")) (.var "y")
#guard (GoTest.lx (fromExternal go "^x + y")) = .bin .add (.bnot (.var "x")) (.var "y")
#guard (GoTest.lx (fromExternal go "^x | y")) = .bin .or (.bnot (.var "x")) (.var "y")
#guard (GoTest.lx (fromExternal go "-x + y")) = .bin .add (.neg (.var "x")) (.var "y")
#guard (GoTest.lx (fromExternal go "-x * y")) = .bin .mul (.neg (.var "x")) (.var "y")

-- indexing is a primary, so tighter than unary
#guard (GoTest.lx (fromExternal go "^s[1]")) = .bnot (.index (.var "s") (.lit 1))
#guard (GoTest.lx (fromExternal go "s[0] ^ s[1]"))
  = .bin .xor (.index (.var "s") (.lit 0)) (.index (.var "s") (.lit 1))

/-! ### Left associativity at each level

  Go's binary operators of equal precedence associate left. For `-` and `>>`
  this changes the value, not just the shape. -/

#guard (GoTest.lx (fromExternal go "1 - 2 - 3"))
  = .bin .sub (.bin .sub (.lit 1) (.lit 2)) (.lit 3)
#guard (GoTest.lx (fromExternal go "1 + 2 + 3"))
  = .bin .add (.bin .add (.lit 1) (.lit 2)) (.lit 3)
#guard (GoTest.lx (fromExternal go "1 | 2 | 3"))
  = .bin .or (.bin .or (.lit 1) (.lit 2)) (.lit 3)
#guard (GoTest.lx (fromExternal go "1 ^ 2 ^ 3"))
  = .bin .xor (.bin .xor (.lit 1) (.lit 2)) (.lit 3)
#guard (GoTest.lx (fromExternal go "1 * 2 * 3"))
  = .bin .mul (.bin .mul (.lit 1) (.lit 2)) (.lit 3)
#guard (GoTest.lx (fromExternal go "1 & 2 & 3"))
  = .bin .and (.bin .and (.lit 1) (.lit 2)) (.lit 3)
#guard (GoTest.lx (fromExternal go "1 >> 2 >> 3"))
  = .bin .shr (.bin .shr (.lit 1) (.lit 2)) (.lit 3)
#guard (GoTest.lx (fromExternal go "1 << 2 << 3"))
  = .bin .shl (.bin .shl (.lit 1) (.lit 2)) (.lit 3)

-- Left association is observable: `uint64(64) >> 1 >> 1` is 16 read left and
-- would be 64 read right (`64 >> (1 >> 1)` = `64 >> 0`).
#guard evalExpr gV (GoTest.lx (fromExternal go "uint64(64) >> 1 >> 1")) = some (GoValue.u64 16)

/-! ### Parentheses override the ladder -/

#guard (GoTest.lx (fromExternal go "(1 + 2) * 3"))
  = .bin .mul (.bin .add (.lit 1) (.lit 2)) (.lit 3)
#guard (GoTest.lx (fromExternal go "(1 | 2) & 3"))
  = .bin .and (.bin .or (.lit 1) (.lit 2)) (.lit 3)
#guard (GoTest.lx (fromExternal go "1 - (2 - 3)"))
  = .bin .sub (.lit 1) (.bin .sub (.lit 2) (.lit 3))
#guard (GoTest.lx (fromExternal go "^(x | y)")) = .bnot (.bin .or (.var "x") (.var "y"))
-- redundant parens leave no trace in the AST
#guard (GoTest.lx (fromExternal go "((x))")) = .var "x"
#guard (GoTest.lx (fromExternal go "(1)")) = .lit 1

/-! ## Leaves

  A Go identifier is DATA: it becomes `GoExpr.var` with its own name,
  regardless of what Lean has in scope under that name. The `Nat` and `List`
  cases are the guard on that — both are Lean constants, and neither may be
  captured. -/

#guard (GoTest.lx (fromExternal go "x")) = .var "x"
#guard (GoTest.lx (fromExternal go "x32")) = .var "x32"
#guard (GoTest.lx (fromExternal go "v")) = .var "v"
#guard (GoTest.lx (fromExternal go "Nat")) = .var "Nat"
#guard (GoTest.lx (fromExternal go "List")) = .var "List"
#guard (GoTest.lx (fromExternal go "evalExpr")) = .var "evalExpr"

-- A name that is NOT a declared atom is a `var`, however Go-ish it looks.
#guard (GoTest.lx (fromExternal go "length")) = .var "length"
#guard (GoTest.lx (fromExternal go "minimum")) = .var "minimum"
-- Since spec Amendment 2, `len`, `min` and the conversion names
-- are no longer atoms either: each is an ordinary identifier, as in Go
-- (predeclared, not keywords), and a call of one is an ordinary call that
-- `lower` recognises by name. Until then each was the head of a rule and
-- failed on its own; `Tests/Rejection.lean` has the re-pinned guards.
#guard (GoTest.lx (fromExternal go "len")) = .var "len"
#guard (GoTest.lx (fromExternal go "uint32")) = .var "uint32"
#guard ((GoTest.lx (fromExternal go "lengthy")) matches .var _)

#guard (GoTest.lx (fromExternal go "0")) = .lit 0
#guard (GoTest.lx (fromExternal go "1")) = .lit 1
#guard (GoTest.lx (fromExternal go "31")) = .lit 31
#guard (GoTest.lx (fromExternal go "4294967295")) = .lit 4294967295
#guard (GoTest.lx (fromExternal go "18446744073709551615")) = .lit 18446744073709551615

-- A bound variable evaluates to its value; an unbound one is `none`, which is
-- the semantics' business and not the grammar's.
#guard evalExpr gV (GoTest.lx (fromExternal go "a")) = some (GoValue.u32 5)
#guard evalExpr gV (GoTest.lx (fromExternal go "nope")) = none
-- A bare literal has no type, so no value (leaf-determined typing).
#guard evalExpr gV (GoTest.lx (fromExternal go "1")) = none

/-! ## Every declared rule, parsed and evaluated

  One check per rule in the table, each paired with an evaluation, so a rule
  that parses to a tree `evalExpr` refuses cannot pass. -/

/-! ### Binary arithmetic and bitwise -/

#guard (GoTest.lx (fromExternal go "a + a")) = .bin .add (.var "a") (.var "a")
#guard evalExpr gV (GoTest.lx (fromExternal go "a + a")) = some (GoValue.u32 10)
#guard (GoTest.lx (fromExternal go "a - a")) = .bin .sub (.var "a") (.var "a")
#guard evalExpr gV (GoTest.lx (fromExternal go "a - a")) = some (GoValue.u32 0)
#guard (GoTest.lx (fromExternal go "a * a")) = .bin .mul (.var "a") (.var "a")
#guard evalExpr gV (GoTest.lx (fromExternal go "a * a")) = some (GoValue.u32 25)
#guard (GoTest.lx (fromExternal go "a ^ a")) = .bin .xor (.var "a") (.var "a")
#guard evalExpr gV (GoTest.lx (fromExternal go "a ^ a")) = some (GoValue.u32 0)
#guard (GoTest.lx (fromExternal go "a & a")) = .bin .and (.var "a") (.var "a")
#guard evalExpr gV (GoTest.lx (fromExternal go "a & a")) = some (GoValue.u32 5)
#guard (GoTest.lx (fromExternal go "a | a")) = .bin .or (.var "a") (.var "a")
#guard evalExpr gV (GoTest.lx (fromExternal go "a | a")) = some (GoValue.u32 5)
-- `&^` is Go's AND NOT: 12 &^ 10 = 4.
#guard (GoTest.lx (fromExternal go "int64(12) &^ int64(10)"))
  = .bin .andNot (.conv .int64 (.lit 12)) (.conv .int64 (.lit 10))
#guard evalExpr gV (GoTest.lx (fromExternal go "int64(12) &^ int64(10)")) = some (GoValue.i64 4)
-- shifts
#guard (GoTest.lx (fromExternal go "a << 1")) = .bin .shl (.var "a") (.lit 1)
#guard evalExpr gV (GoTest.lx (fromExternal go "a << 1")) = some (GoValue.u32 10)
#guard (GoTest.lx (fromExternal go "a >> 1")) = .bin .shr (.var "a") (.lit 1)
#guard evalExpr gV (GoTest.lx (fromExternal go "a >> 1")) = some (GoValue.u32 2)

/-! ### Comparisons

  Each yields a `GoValue.bool`, which is what makes `(x < y) + 1` refuse. -/

#guard (GoTest.lx (fromExternal go "a == a")) = .bin .eq (.var "a") (.var "a")
#guard evalExpr gV (GoTest.lx (fromExternal go "a == a")) = some (GoValue.bool true)
#guard (GoTest.lx (fromExternal go "a != a")) = .bin .ne (.var "a") (.var "a")
#guard evalExpr gV (GoTest.lx (fromExternal go "a != a")) = some (GoValue.bool false)
#guard (GoTest.lx (fromExternal go "a < 6")) = .bin .lt (.var "a") (.lit 6)
#guard evalExpr gV (GoTest.lx (fromExternal go "a < 6")) = some (GoValue.bool true)
#guard (GoTest.lx (fromExternal go "a <= 5")) = .bin .le (.var "a") (.lit 5)
#guard evalExpr gV (GoTest.lx (fromExternal go "a <= 5")) = some (GoValue.bool true)
#guard (GoTest.lx (fromExternal go "a > 4")) = .bin .gt (.var "a") (.lit 4)
#guard evalExpr gV (GoTest.lx (fromExternal go "a > 4")) = some (GoValue.bool true)
#guard (GoTest.lx (fromExternal go "a >= 6")) = .bin .ge (.var "a") (.lit 6)
#guard evalExpr gV (GoTest.lx (fromExternal go "a >= 6")) = some (GoValue.bool false)
-- `<=` and `>=` are single tokens, not `<` followed by `=`.
#guard (GoTest.lx (fromExternal go "a <= 5")) ≠ (GoTest.lx (fromExternal go "a < 5"))

/-! ### Unary

  Go spells bitwise NOT `^`, not `~`. The binary `^` is xor, and the two are
  told apart by position alone. -/

#guard (GoTest.lx (fromExternal go "^a")) = .bnot (.var "a")
#guard evalExpr gV (GoTest.lx (fromExternal go "^a")) = some (GoValue.u32 4294967290)
#guard (GoTest.lx (fromExternal go "-a")) = .neg (.var "a")
#guard evalExpr gV (GoTest.lx (fromExternal go "-a")) = some (GoValue.u32 4294967291)
-- the same character, both ways, in one expression
#guard (GoTest.lx (fromExternal go "^a ^ a"))
  = .bin .xor (.bnot (.var "a")) (.var "a")
#guard evalExpr gV (GoTest.lx (fromExternal go "^a ^ a")) = some (GoValue.u32 4294967295)
-- `-x` is `0 - x`, wrapping. Go: `-uint8(5)` is 251.
#guard evalExpr gV (GoTest.lx (fromExternal go "-uint8(5)")) = some (GoValue.u8 251)
#guard evalExpr gV (GoTest.lx (fromExternal go "-px")) = some (GoValue.i32 (-5))

/-! ### Conversions, one per integer type -/

#guard (GoTest.lx (fromExternal go "byte(b)")) = .conv .byte (.var "b")
#guard evalExpr gV (GoTest.lx (fromExternal go "byte(b)")) = some (GoValue.u8 1)
#guard (GoTest.lx (fromExternal go "uint8(b)")) = .conv .uint8 (.var "b")
#guard evalExpr gV (GoTest.lx (fromExternal go "uint8(b)")) = some (GoValue.u8 1)
#guard (GoTest.lx (fromExternal go "uint32(b)")) = .conv .uint32 (.var "b")
#guard evalExpr gV (GoTest.lx (fromExternal go "uint32(b)")) = some (GoValue.u32 1)
#guard (GoTest.lx (fromExternal go "uint64(a)")) = .conv .uint64 (.var "a")
#guard evalExpr gV (GoTest.lx (fromExternal go "uint64(a)")) = some (GoValue.u64 5)
#guard (GoTest.lx (fromExternal go "int32(ni)")) = .conv .int32 (.var "ni")
#guard evalExpr gV (GoTest.lx (fromExternal go "int32(ni)")) = some (GoValue.i32 (-8))
#guard (GoTest.lx (fromExternal go "int64(px)")) = .conv .int64 (.var "px")
#guard evalExpr gV (GoTest.lx (fromExternal go "int64(px)")) = some (GoValue.i64 5)
#guard (GoTest.lx (fromExternal go "int(nx)")) = .conv .int (.var "nx")
#guard evalExpr gV (GoTest.lx (fromExternal go "int(nx)")) = some (GoValue.i64 (-1))
-- `byte` and `uint8` stay distinct in the AST, as they do in source text,
-- even though `evalExpr` treats them as one type.
#guard (GoTest.lx (fromExternal go "byte(b)")) ≠ (GoTest.lx (fromExternal go "uint8(b)"))
-- conversions nest
#guard (GoTest.lx (fromExternal go "uint64(uint32(b))"))
  = .conv .uint64 (.conv .uint32 (.var "b"))
#guard evalExpr gV (GoTest.lx (fromExternal go "uint64(uint32(b))")) = some (GoValue.u64 1)
-- a conversion types the literal it wraps
#guard evalExpr gV (GoTest.lx (fromExternal go "uint8(7)")) = some (GoValue.u8 7)
#guard evalExpr gV (GoTest.lx (fromExternal go "a + uint32(6)")) = some (GoValue.u32 11)

/-! ### `index`, `len`, `min`

  `s = ⟨base 0, off 1, len 2⟩` over `#[10, 20, 30, 40]`, so the window is
  `[20, 30]`. -/

#guard (GoTest.lx (fromExternal go "s[0]")) = .index (.var "s") (.lit 0)
#guard evalExpr gV (GoTest.lx (fromExternal go "s[0]")) = some (GoValue.u8 20)
#guard (GoTest.lx (fromExternal go "s[1]")) = .index (.var "s") (.lit 1)
#guard evalExpr gV (GoTest.lx (fromExternal go "s[1]")) = some (GoValue.u8 30)
-- a computed index
#guard (GoTest.lx (fromExternal go "s[b]")) = .index (.var "s") (.var "b")
#guard evalExpr gV (GoTest.lx (fromExternal go "s[b]")) = some (GoValue.u8 30)
-- A compound subscript. This shape is what justifies DSLean's delimited-
-- argument change: without it `s[1 - 1]` fails to parse with "expected ']'"
-- while `s[1]` and `s[(1 - 1)]` succeed, a parenthesis requirement Go does
-- not have. Pinned by parse AND by evaluation — `s[1 - 1]` itself is `none`,
-- because `1 - 1` is two untyped constants with nothing to type them
-- (leaf-determined typing), so the evaluating guards use a typed left operand.
#guard (GoTest.lx (fromExternal go "s[1 - 1]"))
  = .index (.var "s") (.bin .sub (.lit 1) (.lit 1))
#guard evalExpr gV (GoTest.lx (fromExternal go "s[1 - 1]")) = none
-- The same compound-subscript shape with a typed operand, which runs. These
-- are the guards that make the DSLean change stand on an evaluable shape.
#guard (GoTest.lx (fromExternal go "s[i1 - 1]"))
  = .index (.var "s") (.bin .sub (.var "i1") (.lit 1))
#guard evalExpr gV (GoTest.lx (fromExternal go "s[i1 - 1]")) = some (GoValue.u8 20)
#guard (GoTest.lx (fromExternal go "s[len(s) - 1]"))
  = .index (.var "s") (.bin .sub (.len (.var "s")) (.lit 1))
#guard evalExpr gV (GoTest.lx (fromExternal go "s[len(s) - 1]")) = some (GoValue.u8 30)
-- and a compound argument in `min`'s two delimited positions, likewise
#guard evalExpr gV (GoTest.lx (fromExternal go "min(i1 - 1, i1)")) = some (GoValue.i64 0)
-- out of the slice's own bounds is `none`, not a fabricated byte
#guard evalExpr gV (GoTest.lx (fromExternal go "s[2]")) = none

#guard (GoTest.lx (fromExternal go "len(s)")) = .len (.var "s")
#guard evalExpr gV (GoTest.lx (fromExternal go "len(s)")) = some (GoValue.i64 2)
-- `len` is `int`, so it combines with `int64` and not with `int32`
#guard evalExpr gV (GoTest.lx (fromExternal go "i1 < len(s)")) = some (GoValue.bool true)
#guard evalExpr gV (GoTest.lx (fromExternal go "px + len(s)")) = none

#guard (GoTest.lx (fromExternal go "min(a, a)")) = .min2 (.var "a") (.var "a")
#guard evalExpr gV (GoTest.lx (fromExternal go "min(a, a)")) = some (GoValue.u32 5)
#guard (GoTest.lx (fromExternal go "min(nx, px)")) = .min2 (.var "nx") (.var "px")
-- Go: min(int32(-1), int32(5)) = -1, by the operand type's own order.
#guard evalExpr gV (GoTest.lx (fromExternal go "min(nx, px)")) = some (GoValue.i32 (-1))
#guard (GoTest.lx (fromExternal go "min(len(s), len(t))"))
  = .min2 (.len (.var "s")) (.len (.var "t"))
#guard evalExpr gV (GoTest.lx (fromExternal go "min(len(s), len(t))")) = some (GoValue.i64 2)
-- the sibling types the literal inside `min` too
#guard evalExpr gV (GoTest.lx (fromExternal go "min(a, 3)")) = some (GoValue.u32 3)

/-! ## Negative literals

  **Go has no negative literal.** The spec's `int_lit` is unsigned; `-5` is a
  unary expression. So `-e` maps to `GoExpr.neg e` and nothing else, which is
  the faithful structural map — and which interacts with the
  literal-coercion rule in a way that must be pinned by EVALUATION rather than
  by parsing, because the wrong spelling parses perfectly and then evaluates
  to `none`.

  **The rule, in two lines:** always give a negative constant a type — a bare
  `-1` as an operand evaluates to `none` wherever it appears. With it typed,
  write `-T(n)` and never `T(-n)`; and at a signed type's minimum neither of
  those works, so go through a wider intermediate.

  Each clause below is checked by evaluating, not just by parsing, and the
  refused shapes are paired with the spelling that works. -/

/-! ### A BARE negative constant: legal Go, and `none` here

  `a & -1` is ordinary Go and parses fine. It does not evaluate, and the cause
  is not the negation but `Semantics.lean`'s `litLike`, which matches `.lit`
  and nothing else — so only a node that IS a `.lit` takes its type from a
  sibling. `.neg (.lit 1)` is not a `.lit`, acquires a type from nowhere, and
  is `none`.

  That is deliberate (leaf-determined types, fail rather than
  default), so the fix is to type the constant, not to widen `litLike`. Each
  refused shape below is paired with the spelling that works, so the
  limitation and its remedy are pinned together and neither can drift. -/

-- refused: the constant has no type and nothing gives it one
#guard (GoTest.lx (fromExternal go "a & -1"))
  = .bin .and (.var "a") (.neg (.lit 1))
#guard evalExpr gV (GoTest.lx (fromExternal go "a & -1")) = none
-- works: type the constant
#guard (GoTest.lx (fromExternal go "a & -uint32(1)"))
  = .bin .and (.var "a") (.neg (.conv .uint32 (.lit 1)))
#guard evalExpr gV (GoTest.lx (fromExternal go "a & -uint32(1)")) = some (GoValue.u32 5)

-- the same pairing at the other positions where a sibling would be expected
-- to supply the type
#guard evalExpr gV (GoTest.lx (fromExternal go "i1 + -1")) = none
#guard evalExpr gV (GoTest.lx (fromExternal go "i1 + -int64(1)")) = some (GoValue.i64 0)
#guard evalExpr gV (GoTest.lx (fromExternal go "min(i1, -1)")) = none
#guard evalExpr gV (GoTest.lx (fromExternal go "min(i1, -int64(1))")) = some (GoValue.i64 (-1))

-- An index or a shift count cannot be negative in Go at all (both are
-- run-time panics), so these are `none` on two independent grounds and have
-- no working spelling.
#guard evalExpr gV (GoTest.lx (fromExternal go "s[-1]")) = none
#guard evalExpr gV (GoTest.lx (fromExternal go "i1 << -1")) = none

/-! ### `-T(n)` is the spelling that works -/

#guard (GoTest.lx (fromExternal go "-int32(5)")) = .neg (.conv .int32 (.lit 5))
#guard evalExpr gV (GoTest.lx (fromExternal go "-int32(5)")) = some (GoValue.i32 (-5))
#guard evalExpr gV (GoTest.lx (fromExternal go "-int64(5)")) = some (GoValue.i64 (-5))
#guard evalExpr gV (GoTest.lx (fromExternal go "-int(5)")) = some (GoValue.i64 (-5))
-- up to one short of the minimum's magnitude, it keeps working
#guard evalExpr gV (GoTest.lx (fromExternal go "-int32(2147483647)"))
  = some (GoValue.i32 (-2147483647))
#guard evalExpr gV (GoTest.lx (fromExternal go "-int64(9223372036854775807)"))
  = some (GoValue.i64 (-9223372036854775807))
-- and on an unsigned type it wraps, as Go's `-x` does
#guard evalExpr gV (GoTest.lx (fromExternal go "-uint8(1)")) = some (GoValue.u8 255)
#guard evalExpr gV (GoTest.lx (fromExternal go "-uint32(1)")) = some (GoValue.u32 4294967295)

/-! ### `T(-n)` parses but does NOT evaluate

  The inner `neg` has no sibling to type its literal, so the literal stays
  untyped and the whole expression is `none`. This is the leaf-determined typing
  behaviour — fail, do not default — seen through the grammar. -/

#guard (GoTest.lx (fromExternal go "int32(-5)")) = .conv .int32 (.neg (.lit 5))
#guard evalExpr gV (GoTest.lx (fromExternal go "int32(-5)")) = none
#guard evalExpr gV (GoTest.lx (fromExternal go "int64(-5)")) = none
#guard evalExpr gV (GoTest.lx (fromExternal go "uint8(-1)")) = none
-- The two spellings are genuinely different trees, not the same tree twice.
#guard (GoTest.lx (fromExternal go "-int32(5)")) ≠ (GoTest.lx (fromExternal go "int32(-5)"))

/-! ### At a signed type's minimum, `-T(n)` fails too

  `|min|` is one past the type's maximum, and `coerceLit` rejects it BEFORE
  the negation applies. So the naive spelling is `none` at exactly the one
  value where it matters most. -/

#guard (GoTest.lx (fromExternal go "-int32(2147483648)"))
  = .neg (.conv .int32 (.lit 2147483648))
#guard evalExpr gV (GoTest.lx (fromExternal go "-int32(2147483648)")) = none
#guard evalExpr gV (GoTest.lx (fromExternal go "-int64(9223372036854775808)")) = none
#guard evalExpr gV (GoTest.lx (fromExternal go "int64(-9223372036854775808)")) = none

/-! ### The minimum is reachable, through a wider intermediate

  `int32`'s minimum fits in `int64`, so convert down from there. `int64`'s
  minimum fits in nothing wider, so reach it as `-max - 1`. Both of these are
  ordinary Go text and both parse through the rules already declared; no
  special rule is involved. -/

#guard (GoTest.lx (fromExternal go "int32(-int64(2147483648))"))
  = .conv .int32 (.neg (.conv .int64 (.lit 2147483648)))
#guard evalExpr gV (GoTest.lx (fromExternal go "int32(-int64(2147483648))"))
  = some (GoValue.i32 (-2147483648))

#guard (GoTest.lx (fromExternal go "-int64(9223372036854775807) - int64(1)"))
  = .bin .sub (.neg (.conv .int64 (.lit 9223372036854775807))) (.conv .int64 (.lit 1))
#guard evalExpr gV (GoTest.lx (fromExternal go "-int64(9223372036854775807) - int64(1)"))
  = some (GoValue.i64 (-9223372036854775808))

-- Double negation round-trips, so `neg` is not quietly dropped.
--
-- RE-PINNED when the lexical pre-scan was added (spec Amendment 8). Before, these guards read the
-- text `--int32(5)` and got `neg (neg …)`. That text is not Go: Go's lexer
-- reads `--` as the decrement token, so go/parser refuses it, and Go writes a
-- double negation `- -int32(5)`. (It parsed here only because Lean's
-- tokenizer happened to split `--` at the very start of the input; anywhere
-- else Lean read it as a comment.) Now the guards use the Go spelling, and
-- the old text is refused by the Go lexical pre-scan, which rewrites `--` to
-- its reserved spelling (DSLean change 8).
#guard (GoTest.lx (fromExternal go "- -int32(5)")) = .neg (.neg (.conv .int32 (.lit 5)))
#guard evalExpr gV (GoTest.lx (fromExternal go "- -int32(5)")) = some (GoValue.i32 5)

/-- error: Syntax error in input: some (expected go) -/
#guard_msgs(error) in
#check (fromExternal go "--int32(5)" : Go.Surface.SExpr)

-- `-` is unary in prefix position and binary in infix position. The grammar
-- tells them apart by position, not by spelling.
#guard (GoTest.lx (fromExternal go "a - -int32(1)"))
  = .bin .sub (.var "a") (.neg (.conv .int32 (.lit 1)))
#guard (GoTest.lx (fromExternal go "-a - a"))
  = .bin .sub (.neg (.var "a")) (.var "a")
#guard evalExpr gV (GoTest.lx (fromExternal go "-a - a")) = some (GoValue.u32 4294967286)

/-! ## A literal out of range for its type is refused, through the grammar

  Not a grammar rule — `coerceLit`'s bound — but worth pinning here, because
  the text parses and only the evaluation says no. -/

#guard (GoTest.lx (fromExternal go "uint8(256)")) = .conv .uint8 (.lit 256)
#guard evalExpr gV (GoTest.lx (fromExternal go "uint8(256)")) = none
#guard evalExpr gV (GoTest.lx (fromExternal go "uint8(255)")) = some (GoValue.u8 255)
#guard evalExpr gV (GoTest.lx (fromExternal go "int32(2147483648)")) = none
#guard evalExpr gV (GoTest.lx (fromExternal go "int32(2147483647)")) = some (GoValue.i32 2147483647)

/-! ## Whitespace is not significant

  The same expression with and without spaces must give the same tree, since
  the Go source text the derivation embeds is not normalised. -/

#guard (GoTest.lx (fromExternal go "x^y")) = (GoTest.lx (fromExternal go "x ^ y"))
#guard (GoTest.lx (fromExternal go "^(v-1)&x|(v-1)&y"))
  = (GoTest.lx (fromExternal go "^(v - 1) & x | (v - 1) & y"))
#guard (GoTest.lx (fromExternal go "int((uint32(x^y) - 1) >> 31)"))
  = (GoTest.lx (fromExternal go "int( ( uint32( x ^ y ) - 1 ) >> 31 )"))

/-! ## Calls, selectors and the remaining operators (Phase 1)

  These guards pin the SURFACE tree, the tree `go-oracle asts` prints, and not
  a lowered one: `Go.lower` refuses every form in this section except a call of
  `len`, `min` or one of the eight conversions, because the evaluated tree has
  no call, selector, `!`, `&`, `/`, `%`, `&&` or `||`. The refusals are pinned
  in `Tests/Lower.lean` and `Tests/Rejection.lean`.

  `tools/oracle-fixtures/asts-fixtures.json` (named `asts-exprs.json` until
  an earlier phase) holds nine expressions
  and the precedence cases below, and `tools/oracle-check.sh asts` checks that
  go/parser reads each one as this grammar does. -/

section ExprTrees
open Go.Surface

-- Nine expression trees.
#guard (fromExternal go "f()" : SExpr) = .call (.ident "f") []
#guard (fromExternal go "bits.Mul64(x, y)" : SExpr)
  = .call (.sel (.ident "bits") "Mul64") [.ident "x", .ident "y"]
#guard (fromExternal go "a.b.c" : SExpr) = .sel (.sel (.ident "a") "b") "c"
#guard (fromExternal go "!p" : SExpr) = .unop "!" (.ident "p")
#guard (fromExternal go "&x" : SExpr) = .addrOf (.ident "x")
-- `/` and `%` are Go level 5, with `*`, and associate left.
#guard (fromExternal go "a / b % c" : SExpr)
  = .binop "%" (.binop "/" (.ident "a") (.ident "b")) (.ident "c")
-- `&&` (level 2) binds tighter than `||` (level 1).
#guard (fromExternal go "a || b && c" : SExpr)
  = .binop "||" (.ident "a") (.binop "&&" (.ident "b") (.ident "c"))
-- The comparisons (level 3) bind tighter than `&&`.
#guard (fromExternal go "a == b && c < d" : SExpr)
  = .binop "&&" (.binop "==" (.ident "a") (.ident "b")) (.binop "<" (.ident "c") (.ident "d"))
-- A conversion to a defined type is a call, as go/parser reads it.
#guard (fromExternal go "uint64(p256Uint1(x))" : SExpr)
  = .call (.ident "uint64") [.call (.ident "p256Uint1") [.ident "x"]]

-- Calls of any arity, through one rule over a comma-separated list.
#guard (fromExternal go "f(a)" : SExpr) = .call (.ident "f") [.ident "a"]
#guard (fromExternal go "f(a, b, c)" : SExpr)
  = .call (.ident "f") [.ident "a", .ident "b", .ident "c"]
#guard (fromExternal go "f(a, b, c, d, e)" : SExpr)
  = .call (.ident "f") [.ident "a", .ident "b", .ident "c", .ident "d", .ident "e"]
-- An argument may be any expression, including the loosest operators: the
-- comma sits below `||`.
#guard (fromExternal go "f(a || b, c && d)" : SExpr)
  = .call (.ident "f")
      [.binop "||" (.ident "a") (.ident "b"), .binop "&&" (.ident "c") (.ident "d")]
#guard (fromExternal go "f(a + b, c * d)" : SExpr)
  = .call (.ident "f")
      [.binop "+" (.ident "a") (.ident "b"), .binop "*" (.ident "c") (.ident "d")]
-- Nested calls keep their own argument lists.
#guard (fromExternal go "f(g(a, b), c)" : SExpr)
  = .call (.ident "f") [.call (.ident "g") [.ident "a", .ident "b"], .ident "c"]
#guard (fromExternal go "f(g(a), h())" : SExpr)
  = .call (.ident "f") [.call (.ident "g") [.ident "a"], .call (.ident "h") []]
-- `len`, `min` and the conversions are ordinary calls (spec Amendment 2), and lower
-- as before.
#guard (fromExternal go "len(s)" : SExpr) = .call (.ident "len") [.ident "s"]
#guard (fromExternal go "min(a, b)" : SExpr) = .call (.ident "min") [.ident "a", .ident "b"]
#guard (fromExternal go "uint32(x)" : SExpr) = .call (.ident "uint32") [.ident "x"]

-- Calls, indexing and selectors are primaries and chain left to right.
#guard (fromExternal go "f(x)(y)" : SExpr)
  = .call (.call (.ident "f") [.ident "x"]) [.ident "y"]
#guard (fromExternal go "f(x).y" : SExpr) = .sel (.call (.ident "f") [.ident "x"]) "y"
#guard (fromExternal go "s[i].f" : SExpr) = .sel (.index (.ident "s") (.ident "i")) "f"
#guard (fromExternal go "c.f[i]" : SExpr) = .index (.sel (.ident "c") "f") (.ident "i")
#guard (fromExternal go "c.f(x)" : SExpr) = .call (.sel (.ident "c") "f") [.ident "x"]
#guard (fromExternal go "f(x)[i]" : SExpr) = .index (.call (.ident "f") [.ident "x"]) (.ident "i")
-- A dotted name is a selector wherever it stands, never one identifier.
#guard (fromExternal go "c.f + 1" : SExpr) = .binop "+" (.sel (.ident "c") "f") (.lit 1)
#guard (fromExternal go "(c).f" : SExpr) = .sel (.ident "c") "f"
#guard (fromExternal go "c . f" : SExpr) = .sel (.ident "c") "f"

-- Unary operators bind tighter than every binary one and looser than a
-- primary.
#guard (fromExternal go "-c.f" : SExpr) = .unop "-" (.sel (.ident "c") "f")
#guard (fromExternal go "!f(x)" : SExpr) = .unop "!" (.call (.ident "f") [.ident "x"])
#guard (fromExternal go "&x[i]" : SExpr) = .addrOf (.index (.ident "x") (.ident "i"))
#guard (fromExternal go "&c.f" : SExpr) = .addrOf (.sel (.ident "c") "f")
#guard (fromExternal go "!a == b" : SExpr) = .binop "==" (.unop "!" (.ident "a")) (.ident "b")
#guard (fromExternal go "!!p" : SExpr) = .unop "!" (.unop "!" (.ident "p"))
-- Unary `&` and binary `&`, told apart by position.
#guard (fromExternal go "a & &b" : SExpr) = .binop "&" (.ident "a") (.addrOf (.ident "b"))

-- The two new rungs, level by level.
#guard (fromExternal go "a && b || c" : SExpr)
  = .binop "||" (.binop "&&" (.ident "a") (.ident "b")) (.ident "c")
#guard (fromExternal go "a || b || c" : SExpr)
  = .binop "||" (.binop "||" (.ident "a") (.ident "b")) (.ident "c")
#guard (fromExternal go "a && b && c" : SExpr)
  = .binop "&&" (.binop "&&" (.ident "a") (.ident "b")) (.ident "c")
#guard (fromExternal go "a < b || c >= d" : SExpr)
  = .binop "||" (.binop "<" (.ident "a") (.ident "b")) (.binop ">=" (.ident "c") (.ident "d"))
#guard (fromExternal go "a + b == c && d" : SExpr)
  = .binop "&&" (.binop "==" (.binop "+" (.ident "a") (.ident "b")) (.ident "c")) (.ident "d")
-- `/` and `%` are at the `*` level: tighter than `+`, left-associative with `*`.
#guard (fromExternal go "a + b / c" : SExpr)
  = .binop "+" (.ident "a") (.binop "/" (.ident "b") (.ident "c"))
#guard (fromExternal go "a % b * c" : SExpr)
  = .binop "*" (.binop "%" (.ident "a") (.ident "b")) (.ident "c")
#guard (fromExternal go "a * b / c" : SExpr)
  = .binop "/" (.binop "*" (.ident "a") (.ident "b")) (.ident "c")
#guard (fromExternal go "a / b / c" : SExpr)
  = .binop "/" (.binop "/" (.ident "a") (.ident "b")) (.ident "c")
-- Parentheses still override the ladder.
#guard (fromExternal go "(a || b) && c" : SExpr)
  = .binop "&&" (.binop "||" (.ident "a") (.ident "b")) (.ident "c")

-- In statement position.
#guard (fromExternal go "return c.f" : List SStmt) = [.ret [.sel (.ident "c") "f"]]
#guard (fromExternal go "return bits.Mul64(x, y)" : List SStmt)
  = [.ret [.call (.sel (.ident "bits") "Mul64") [.ident "x", .ident "y"]]]
#guard (fromExternal go "x = f(a, b)" : List SStmt)
  = [.assign [.ident "x"] [.call (.ident "f") [.ident "a", .ident "b"]]]
#guard (fromExternal go "x := a && b || c" : List SStmt)
  = [.define ["x"] [.binop "||" (.binop "&&" (.ident "a") (.ident "b")) (.ident "c")]]

-- A trailing comma, as gofmt writes a call whose `)` sits on its own line
-- The multi-line form is what the normalizer passes through.
#guard (fromExternal go "f(a, b,)" : SExpr) = .call (.ident "f") [.ident "a", .ident "b"]
#guard (fromExternal go "f(a,)" : SExpr) = .call (.ident "f") [.ident "a"]
#guard (fromExternal go "f(
    a,
    b,
)" : SExpr) = .call (.ident "f") [.ident "a", .ident "b"]
#guard (fromExternal go "f(g(a,), b,)" : SExpr)
  = .call (.ident "f") [.call (.ident "g") [.ident "a"], .ident "b"]

-- `/` before a unary `-`, written as the normalizer writes it (spec Amendment 8).
#guard (fromExternal go "a/ -b" : SExpr) = .binop "/" (.ident "a") (.unop "-" (.ident "b"))

end ExprTrees

/-! ## Types, composite literals and the header rule (Phase 1)

  The surface tree, as `go-oracle asts` prints it. Types parse as go/parser
  reads them: `T` and `pkg.T` are names (`SType.basic` for a predeclared
  integer type or `bool`, `SType.named` otherwise), `[N]T` is an array with a
  literal length, `[]T` a slice and `*T` a pointer. A composite literal's
  type is a name, `pkg.T`, `[N]T` or `[]T`; an inner literal may elide its
  type (`composite none …`), and only inside an outer literal. `Go.lower`
  refuses every composite, type and `&`; `tools/oracle-fixtures/asts-fixtures.json`
  holds these forms for `tools/oracle-check.sh asts`. -/

section CompositeLiterals
open Go.Surface

-- Eight expression trees.
#guard (fromExternal go "&Modulus{nat: n}" : SExpr)
  = .addrOf (.composite (some (.named none "Modulus")) [(some (.ident "nat"), .ident "n")])
#guard (fromExternal go "[4]uint64{0x1, 0x2, 0x3, 0x4}" : SExpr)
  = .composite (some (.array 4 (.basic "uint64")))
      [(none, .lit 1), (none, .lit 2), (none, .lit 3), (none, .lit 4)]
#guard (fromExternal go "[4]uint64{0: x}" : SExpr)
  = .composite (some (.array 4 (.basic "uint64"))) [(some (.lit 0), .ident "x")]
#guard (fromExternal go "T{{1}, {2}}" : SExpr)
  = .composite (some (.named none "T"))
      [(none, .composite none [(none, .lit 1)]), (none, .composite none [(none, .lit 2)])]
#guard (fromExternal go "T{a: 1,}" : SExpr)
  = .composite (some (.named none "T")) [(some (.ident "a"), .lit 1)]
#guard (fromExternal go "fiat.P256Element{}" : SExpr)
  = .composite (some (.named (some "fiat") "P256Element")) []
#guard (fromExternal go "var x [4]uint64" : List SStmt)
  = [.varDecl "x" (.array 4 (.basic "uint64"))]
#guard (fromExternal go "var p *T" : List SStmt) = [.varDecl "p" (.ptr (.named none "T"))]

-- Every element form: positional and keyed, any count, mixed, nested with an
-- explicit or an elided type, and a trailing comma after any of them.
#guard (fromExternal go "T{}" : SExpr) = .composite (some (.named none "T")) []
#guard (fromExternal go "T{a}" : SExpr) = .composite (some (.named none "T")) [(none, .ident "a")]
#guard (fromExternal go "T{a, b, c}" : SExpr)
  = .composite (some (.named none "T")) [(none, .ident "a"), (none, .ident "b"), (none, .ident "c")]
#guard (fromExternal go "T{a: 1, b: 2, c: 3}" : SExpr)
  = .composite (some (.named none "T"))
      [(some (.ident "a"), .lit 1), (some (.ident "b"), .lit 2), (some (.ident "c"), .lit 3)]
#guard (fromExternal go "[3]uint64{1, 2: x, 4}" : SExpr)
  = .composite (some (.array 3 (.basic "uint64")))
      [(none, .lit 1), (some (.lit 2), .ident "x"), (none, .lit 4)]
#guard (fromExternal go "T{1, 2,}" : SExpr)
  = .composite (some (.named none "T")) [(none, .lit 1), (none, .lit 2)]
#guard (fromExternal go "T{{1},}" : SExpr)
  = .composite (some (.named none "T")) [(none, .composite none [(none, .lit 1)])]
#guard (fromExternal go "T{a: {1}, b: {}}" : SExpr)
  = .composite (some (.named none "T"))
      [(some (.ident "a"), .composite none [(none, .lit 1)]), (some (.ident "b"), .composite none [])]
#guard (fromExternal go "T{a: U{b: 1}}" : SExpr)
  = .composite (some (.named none "T"))
      [(some (.ident "a"), .composite (some (.named none "U")) [(some (.ident "b"), .lit 1)])]
#guard (fromExternal go "T{
    a: 1,
    b: f(x, y),
}" : SExpr)
  = .composite (some (.named none "T"))
      [(some (.ident "a"), .lit 1), (some (.ident "b"), .call (.ident "f") [.ident "x", .ident "y"])]
-- A value or key may be any expression, including the loosest operator.
#guard (fromExternal go "T{a: x || y, b: x + 1}" : SExpr)
  = .composite (some (.named none "T"))
      [(some (.ident "a"), .binop "||" (.ident "x") (.ident "y")),
       (some (.ident "b"), .binop "+" (.ident "x") (.lit 1))]
-- Slice and array types, and a predeclared element type.
#guard (fromExternal go "[]byte{1, 2}" : SExpr)
  = .composite (some (.slice (.basic "byte"))) [(none, .lit 1), (none, .lit 2)]
#guard (fromExternal go "[2]fiat.P256Element{}" : SExpr)
  = .composite (some (.array 2 (.named (some "fiat") "P256Element"))) []
#guard (fromExternal go "[2]*T{}" : SExpr)
  = .composite (some (.array 2 (.ptr (.named none "T")))) []
-- A literal is a primary: indexing, selecting and `&` apply to it whole.
#guard (fromExternal go "[2]uint64{1, 2}[i]" : SExpr)
  = .index (.composite (some (.array 2 (.basic "uint64"))) [(none, .lit 1), (none, .lit 2)]) (.ident "i")
#guard (fromExternal go "T{}.f" : SExpr) = .sel (.composite (some (.named none "T")) []) "f"
#guard (fromExternal go "&T{}" : SExpr) = .addrOf (.composite (some (.named none "T")) [])
#guard (fromExternal go "a + T{}" : SExpr)
  = .binop "+" (.ident "a") (.composite (some (.named none "T")) [])

-- `var` with each kind of type.
#guard (fromExternal go "var s []byte" : List SStmt) = [.varDecl "s" (.slice (.basic "byte"))]
#guard (fromExternal go "var e fiat.P256Element" : List SStmt)
  = [.varDecl "e" (.named (some "fiat") "P256Element")]
#guard (fromExternal go "var m Modulus" : List SStmt) = [.varDecl "m" (.named none "Modulus")]
#guard (fromExternal go "var t [2][3]uint32" : List SStmt)
  = [.varDecl "t" (.array 2 (.array 3 (.basic "uint32")))]
#guard (fromExternal go "var q *[4]uint64" : List SStmt)
  = [.varDecl "q" (.ptr (.array 4 (.basic "uint64")))]
#guard (fromExternal go "var r [4]uint64; r[0] = 1" : List SStmt)
  = [.varDecl "r" (.array 4 (.basic "uint64")), .assign [.index (.ident "r") (.lit 0)] [.lit 1]]

-- In statement position.
#guard (fromExternal go "x := T{a: 1}" : List SStmt)
  = [.define ["x"] [.composite (some (.named none "T")) [(some (.ident "a"), .lit 1)]]]
#guard (fromExternal go "return &Modulus{nat: n}, nil" : List SStmt)
  = [.ret [.addrOf (.composite (some (.named none "Modulus")) [(some (.ident "nat"), .ident "n")]),
           .ident "nil"]]

/-! ### The header rule

  go/parser reads an unparenthesized `T{` in an `if`, `for` or `switch`
  header as the block: `if x == T{} { return 1 }` fails there with
  "expected ';', found '{'". Parentheses, brackets, braces and argument
  lists lift the restriction, and so does an array or slice type before the
  `{`, which cannot be mistaken for an expression. -/

#guard (fromExternal go "if x == (T{}) { return 1 }" : List SStmt)
  = [.ifReturn (.binop "==" (.ident "x") (.composite (some (.named none "T")) [])) [.lit 1]]
#guard (fromExternal go "if x == (T{a: U{}}) { return 1 }" : List SStmt)
  = [.ifReturn
      (.binop "==" (.ident "x")
        (.composite (some (.named none "T")) [(some (.ident "a"), .composite (some (.named none "U")) [])]))
      [.lit 1]]
#guard (fromExternal go "for i := 0; i < len([4]uint64{1, 2, 3, 4}); i++ { n = n }" : List SStmt)
  = [.forCount "i"
      (.call (.ident "len")
        [.composite (some (.array 4 (.basic "uint64")))
          [(none, .lit 1), (none, .lit 2), (none, .lit 3), (none, .lit 4)]])
      [.assign [.ident "n"] [.ident "n"]]]
-- Brackets and an argument list lift it too, as in Go.
#guard (fromExternal go "if x == f(T{}) { return 1 }" : List SStmt)
  = [.ifReturn (.binop "==" (.ident "x") (.call (.ident "f") [.composite (some (.named none "T")) []]))
      [.lit 1]]
#guard (fromExternal go "if s[T{}.i] == 0 { return 1 }" : List SStmt)
  = [.ifReturn
      (.binop "==" (.index (.ident "s") (.sel (.composite (some (.named none "T")) []) "i")) (.lit 0))
      [.lit 1]]
-- An array or slice type before the `{` is a literal even unparenthesized,
-- as go/parser reads it.
#guard (fromExternal go "if x == [2]uint64{1, 2} { return 1 }" : List SStmt)
  = [.ifReturn
      (.binop "==" (.ident "x") (.composite (some (.array 2 (.basic "uint64"))) [(none, .lit 1), (none, .lit 2)]))
      [.lit 1]]
-- Inside a literal's braces in a header, a bare `T{` is a literal again.
#guard (fromExternal go "if x == [1]T{T{}} { return 1 }" : List SStmt)
  = [.ifReturn
      (.binop "==" (.ident "x")
        (.composite (some (.array 1 (.named none "T"))) [(none, .composite (some (.named none "T")) [])]))
      [.lit 1]]
-- The guards the header rule must not disturb.
#guard (fromExternal go "if x == y { return 1 }" : List SStmt)
  = [.ifReturn (.binop "==" (.ident "x") (.ident "y")) [.lit 1]]
#guard (fromExternal go "for i := 0; i < n; i++ { n = T{} }" : List SStmt)
  = [.forCount "i" (.ident "n") [.assign [.ident "n"] [.composite (some (.named none "T")) []]]]
#guard (fromExternal go "if x == y { return T{} }" : List SStmt)
  = [.ifReturn (.binop "==" (.ident "x") (.ident "y")) [.composite (some (.named none "T")) []]]

-- RE-PINNED with the general `if` (the three refusals below that name an
-- `if`). Before: "some (expected 'break', 'panic' or 'return')", the old
-- guard rules wanting their keyword after the `{`. Now the one `if` rule
-- reads `if x == T` as the header and `{` as its block, which holds `}`
-- where a statement is wanted: "some (expected go)". Still a parse failure,
-- as go/parser's.
/-- error: Syntax error in input: some (expected go) -/
#guard_msgs(error) in
#check (fromExternal go "if x == T{} { return 1 }" : List SStmt)

/-- error: Syntax error in input: some (expected ';') -/
#guard_msgs(error) in
#check (fromExternal go "for i := 0; i < T{}; i++ { n = n }" : List SStmt)

/-- error: Syntax error in input: some (expected go) -/
#guard_msgs(error) in
#check (fromExternal go "if p == &T{} { return 1 }" : List SStmt)

/-- error: Syntax error in input: some (expected go) -/
#guard_msgs(error) in
#check (fromExternal go "if x == fiat.P256Element{} { return 1 }" : List SStmt)

end CompositeLiterals

/-! ## `errors.New("…")` and `make([]T, k)`

  A string literal as a call's one argument is `str`, the argument
  `errors.New` takes (any callee parses so, as in go/parser; `Go.lowerProgFn`
  refuses the string elsewhere). `make([]T, k)` has a rule of its own and
  is the call go/parser reads, its first argument the type `[]T`.
  `Tests/Rejection.lean` pins the forms that stay refused;
  `tools/oracle-fixtures/asts-fixtures.json` holds these for
  `tools/oracle-check.sh asts`. -/

section ErrorsMake
open Go.Surface

#guard (fromExternal go "errors.New(\"cipher: message authentication failed\")" : SExpr)
  = .call (.sel (.ident "errors") "New") [.str "cipher: message authentication failed"]
#guard (fromExternal go "f(\"x\")" : SExpr) = .call (.ident "f") [.str "x"]
#guard (fromExternal go "make([]byte, 16)" : SExpr)
  = .call (.ident "make") [.typeExpr (.slice (.basic "byte")), .lit 16]
#guard (fromExternal go "make([]*T, n+1)" : SExpr)
  = .call (.ident "make") [.typeExpr (.slice (.ptr (.named none "T"))), .binop "+" (.ident "n") (.lit 1)]
#guard (fromExternal go "make([]fiat.E, 2)" : SExpr)
  = .call (.ident "make") [.typeExpr (.slice (.named (some "fiat") "E")), .lit 2]
-- `make` as an argument, and with no length or with a capacity (refused by
-- the lowering).
#guard (fromExternal go "f(make([]byte, 16), 1)" : SExpr)
  = .call (.ident "f") [.call (.ident "make") [.typeExpr (.slice (.basic "byte")), .lit 16], .lit 1]
#guard (fromExternal go "make([]byte)" : SExpr) = .call (.ident "make") [.ident "byte"]
#guard (fromExternal go "make([]byte, 16, 32)" : SExpr)
  = .call (.ident "make") [.ident "byte", .lit 16, .lit 32]
-- `make` is an atom: as a selector's name it fails to parse (Go allows it).
/-- error: Type mismatch when filling in blank 'e': identifier 'x.make' contains '.', and its parts 'x . make' do not parse in this language -/
#guard_msgs(error) in
#check (fromExternal go "y := x.make" : List SStmt)

end ErrorsMake
