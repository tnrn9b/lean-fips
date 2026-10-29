import GoFips140Lean.Go.Grammar
import GoFips140Lean.Go.Semantics

/-! # Expression grammar (Task 7)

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

#guard (fromExternal go "int((uint32(x^y) - 1) >> 31)" : GoExpr)
  = .conv .int
      (.bin .shr
        (.bin .sub (.conv .uint32 (.bin .xor (.var "x") (.var "y"))) (.lit 1))
        (.lit 31))

-- and the parse evaluates, to the value Task 5 pinned for this body
#guard evalExpr gEq (fromExternal go "int((uint32(x^y) - 1) >> 31)")
  = some (GoValue.i64 1)
#guard evalExpr { env := [("x", .u8 7), ("y", .u8 9)], store := gStore }
    (fromExternal go "int((uint32(x^y) - 1) >> 31)") = some (GoValue.i64 0)

/-! ### `ConstantTimeEq`'s body, the other embedded expression

  `return int((uint64(uint32(x^y)) - 1) >> 63)` -/

#guard (fromExternal go "int((uint64(uint32(x^y)) - 1) >> 63)" : GoExpr)
  = .conv .int
      (.bin .shr
        (.bin .sub (.conv .uint64 (.conv .uint32 (.bin .xor (.var "x") (.var "y"))))
          (.lit 1))
        (.lit 63))

#guard evalExpr { env := [("x", .i32 5), ("y", .i32 5)], store := gStore }
    (fromExternal go "int((uint64(uint32(x^y)) - 1) >> 63)") = some (GoValue.i64 1)
#guard evalExpr { env := [("x", .i32 5), ("y", .i32 6)], store := gStore }
    (fromExternal go "int((uint64(uint32(x^y)) - 1) >> 63)") = some (GoValue.i64 0)

/-! ### `ConstantTimeLessOrEq`'s body

  `return int(((x32 - y32 - 1) >> 31) & 1)` — load-bearing for LEFT
  associativity: `x32 - y32 - 1` must be `(x32 - y32) - 1`. Read
  right-associatively it would be `x32 - (y32 - 1)`, a different function. -/

#guard (fromExternal go "int(((x32 - y32 - 1) >> 31) & 1)" : GoExpr)
  = .conv .int
      (.bin .and
        (.bin .shr (.bin .sub (.bin .sub (.var "x32") (.var "y32")) (.lit 1)) (.lit 31))
        (.lit 1))

#guard evalExpr { env := [("x32", .i32 3), ("y32", .i32 5)], store := gStore }
    (fromExternal go "int(((x32 - y32 - 1) >> 31) & 1)") = some (GoValue.i64 1)
#guard evalExpr { env := [("x32", .i32 5), ("y32", .i32 3)], store := gStore }
    (fromExternal go "int(((x32 - y32 - 1) >> 31) & 1)") = some (GoValue.i64 0)

/-! ## Review Focus 1: Go's operator precedence, which is not Lean's

  Go has five binary levels, highest first: `* / % << >> & &^`, then
  `+ - | ^`, then the comparisons, then `&&`, then `||`. Two of those
  placements are where a C or Lean intuition gives the wrong tree: `&` binds
  TIGHTER than `+`, and `|` and `^` sit at the SAME level as `+`.

  This is the brief's mandated guard. It is load-bearing: with DSLean's
  argument-precedence line left commented out as upstream ships it, the same
  input parses as `^((v-1) & (x | ((v-1)&y)))` — a single `bnot` at the root
  instead of an `or`. -/

-- Review Focus 1: ^(v-1)&x | (v-1)&y groups as ((^(v-1))&x) | ((v-1)&y)
#guard (fromExternal go "^(v-1)&x | (v-1)&y" : GoExpr)
  = .bin .or (.bin .and (.bnot (.bin .sub (.var "v") (.lit 1))) (.var "x"))
             (.bin .and (.bin .sub (.var "v") (.lit 1)) (.var "y"))

-- The parse is `ConstantTimeSelect`, so it must select: `v=1` takes `x`,
-- `v=0` takes `y`. A mis-associated parse does not have this behaviour.
#guard evalExpr (gSel 1 42 99) (fromExternal go "^(v-1)&x | (v-1)&y")
  = some (GoValue.i64 42)
#guard evalExpr (gSel 0 42 99) (fromExternal go "^(v-1)&x | (v-1)&y")
  = some (GoValue.i64 99)

/-! ### The precedence ladder, level by level

  Each pair below is a case where getting the level wrong changes the tree. -/

-- `&` binds TIGHTER than `+`. (In C this would be `(1+2)&3`.)
#guard (fromExternal go "1 + 2 & 3" : GoExpr)
  = .bin .add (.lit 1) (.bin .and (.lit 2) (.lit 3))
#guard (fromExternal go "1 & 2 + 3" : GoExpr)
  = .bin .add (.bin .and (.lit 1) (.lit 2)) (.lit 3)
-- `&^` likewise.
#guard (fromExternal go "1 + 2 &^ 3" : GoExpr)
  = .bin .add (.lit 1) (.bin .andNot (.lit 2) (.lit 3))
-- shifts are at the `&` level too, so tighter than `+`
#guard (fromExternal go "1 + 2 << 3" : GoExpr)
  = .bin .add (.lit 1) (.bin .shl (.lit 2) (.lit 3))
#guard (fromExternal go "1 + 2 >> 3" : GoExpr)
  = .bin .add (.lit 1) (.bin .shr (.lit 2) (.lit 3))
-- `*` at that level as well
#guard (fromExternal go "1 + 2 * 3" : GoExpr)
  = .bin .add (.lit 1) (.bin .mul (.lit 2) (.lit 3))
#guard (fromExternal go "1 * 2 + 3 * 4" : GoExpr)
  = .bin .add (.bin .mul (.lit 1) (.lit 2)) (.bin .mul (.lit 3) (.lit 4))

-- `|` and `^` sit at the SAME level as `+` and `-`, not below. So these
-- associate left by the level rule rather than nesting by precedence.
#guard (fromExternal go "1 + 2 | 3" : GoExpr)
  = .bin .or (.bin .add (.lit 1) (.lit 2)) (.lit 3)
#guard (fromExternal go "1 | 2 + 3" : GoExpr)
  = .bin .add (.bin .or (.lit 1) (.lit 2)) (.lit 3)
#guard (fromExternal go "1 - 2 ^ 3" : GoExpr)
  = .bin .xor (.bin .sub (.lit 1) (.lit 2)) (.lit 3)
-- and the mixed case: `&` tighter than both of them
#guard (fromExternal go "1 & 2 | 3 & 4" : GoExpr)
  = .bin .or (.bin .and (.lit 1) (.lit 2)) (.bin .and (.lit 3) (.lit 4))
#guard (fromExternal go "1 & 2 ^ 3 & 4" : GoExpr)
  = .bin .xor (.bin .and (.lit 1) (.lit 2)) (.bin .and (.lit 3) (.lit 4))

-- the comparisons are looser than every arithmetic and bitwise operator
#guard (fromExternal go "1 + 2 < 3 * 4" : GoExpr)
  = .bin .lt (.bin .add (.lit 1) (.lit 2)) (.bin .mul (.lit 3) (.lit 4))
#guard (fromExternal go "1 | 2 == 3 & 4" : GoExpr)
  = .bin .eq (.bin .or (.lit 1) (.lit 2)) (.bin .and (.lit 3) (.lit 4))

-- unary binds tighter than every binary operator
#guard (fromExternal go "^x * y" : GoExpr) = .bin .mul (.bnot (.var "x")) (.var "y")
#guard (fromExternal go "^x + y" : GoExpr) = .bin .add (.bnot (.var "x")) (.var "y")
#guard (fromExternal go "^x | y" : GoExpr) = .bin .or (.bnot (.var "x")) (.var "y")
#guard (fromExternal go "-x + y" : GoExpr) = .bin .add (.neg (.var "x")) (.var "y")
#guard (fromExternal go "-x * y" : GoExpr) = .bin .mul (.neg (.var "x")) (.var "y")

-- indexing is a primary, so tighter than unary
#guard (fromExternal go "^s[1]" : GoExpr) = .bnot (.index (.var "s") (.lit 1))
#guard (fromExternal go "s[0] ^ s[1]" : GoExpr)
  = .bin .xor (.index (.var "s") (.lit 0)) (.index (.var "s") (.lit 1))

/-! ### Left associativity at each level

  Go's binary operators of equal precedence associate left. For `-` and `>>`
  this changes the value, not just the shape. -/

#guard (fromExternal go "1 - 2 - 3" : GoExpr)
  = .bin .sub (.bin .sub (.lit 1) (.lit 2)) (.lit 3)
#guard (fromExternal go "1 + 2 + 3" : GoExpr)
  = .bin .add (.bin .add (.lit 1) (.lit 2)) (.lit 3)
#guard (fromExternal go "1 | 2 | 3" : GoExpr)
  = .bin .or (.bin .or (.lit 1) (.lit 2)) (.lit 3)
#guard (fromExternal go "1 ^ 2 ^ 3" : GoExpr)
  = .bin .xor (.bin .xor (.lit 1) (.lit 2)) (.lit 3)
#guard (fromExternal go "1 * 2 * 3" : GoExpr)
  = .bin .mul (.bin .mul (.lit 1) (.lit 2)) (.lit 3)
#guard (fromExternal go "1 & 2 & 3" : GoExpr)
  = .bin .and (.bin .and (.lit 1) (.lit 2)) (.lit 3)
#guard (fromExternal go "1 >> 2 >> 3" : GoExpr)
  = .bin .shr (.bin .shr (.lit 1) (.lit 2)) (.lit 3)
#guard (fromExternal go "1 << 2 << 3" : GoExpr)
  = .bin .shl (.bin .shl (.lit 1) (.lit 2)) (.lit 3)

-- Left association is observable: `uint64(64) >> 1 >> 1` is 16 read left and
-- would be 64 read right (`64 >> (1 >> 1)` = `64 >> 0`).
#guard evalExpr gV (fromExternal go "uint64(64) >> 1 >> 1") = some (GoValue.u64 16)

/-! ### Parentheses override the ladder -/

#guard (fromExternal go "(1 + 2) * 3" : GoExpr)
  = .bin .mul (.bin .add (.lit 1) (.lit 2)) (.lit 3)
#guard (fromExternal go "(1 | 2) & 3" : GoExpr)
  = .bin .and (.bin .or (.lit 1) (.lit 2)) (.lit 3)
#guard (fromExternal go "1 - (2 - 3)" : GoExpr)
  = .bin .sub (.lit 1) (.bin .sub (.lit 2) (.lit 3))
#guard (fromExternal go "^(x | y)" : GoExpr) = .bnot (.bin .or (.var "x") (.var "y"))
-- redundant parens leave no trace in the AST
#guard (fromExternal go "((x))" : GoExpr) = .var "x"
#guard (fromExternal go "(1)" : GoExpr) = .lit 1

/-! ## Leaves

  A Go identifier is DATA: it becomes `GoExpr.var` with its own name,
  regardless of what Lean has in scope under that name. The `Nat` and `List`
  cases are the guard on that — both are Lean constants, and neither may be
  captured. -/

#guard (fromExternal go "x" : GoExpr) = .var "x"
#guard (fromExternal go "x32" : GoExpr) = .var "x32"
#guard (fromExternal go "v" : GoExpr) = .var "v"
#guard (fromExternal go "Nat" : GoExpr) = .var "Nat"
#guard (fromExternal go "List" : GoExpr) = .var "List"
#guard (fromExternal go "evalExpr" : GoExpr) = .var "evalExpr"

-- A name that is NOT a declared atom is a `var`, however Go-ish it looks.
#guard (fromExternal go "length" : GoExpr) = .var "length"
#guard (fromExternal go "minimum" : GoExpr) = .var "minimum"
-- But `len`, `min` and the conversion names ARE atoms, so they cannot be Go
-- variable names here: each is the head of a rule and fails on its own.
-- Go permits them as identifiers (predeclared, not keywords), so a body that
-- shadows one is outside the fragment. `constant_time.go` shadows none.
#guard ((fromExternal go "lengthy" : GoExpr) matches .var _)

#guard (fromExternal go "0" : GoExpr) = .lit 0
#guard (fromExternal go "1" : GoExpr) = .lit 1
#guard (fromExternal go "31" : GoExpr) = .lit 31
#guard (fromExternal go "4294967295" : GoExpr) = .lit 4294967295
#guard (fromExternal go "18446744073709551615" : GoExpr) = .lit 18446744073709551615

-- A bound variable evaluates to its value; an unbound one is `none`, which is
-- the semantics' business and not the grammar's.
#guard evalExpr gV (fromExternal go "a") = some (GoValue.u32 5)
#guard evalExpr gV (fromExternal go "nope") = none
-- A bare literal has no type, so no value (Task 5's Review Focus 3).
#guard evalExpr gV (fromExternal go "1") = none

/-! ## Every declared rule, parsed and evaluated

  One check per rule in the table, each paired with an evaluation, so a rule
  that parses to a tree `evalExpr` refuses cannot pass. -/

/-! ### Binary arithmetic and bitwise -/

#guard (fromExternal go "a + a" : GoExpr) = .bin .add (.var "a") (.var "a")
#guard evalExpr gV (fromExternal go "a + a") = some (GoValue.u32 10)
#guard (fromExternal go "a - a" : GoExpr) = .bin .sub (.var "a") (.var "a")
#guard evalExpr gV (fromExternal go "a - a") = some (GoValue.u32 0)
#guard (fromExternal go "a * a" : GoExpr) = .bin .mul (.var "a") (.var "a")
#guard evalExpr gV (fromExternal go "a * a") = some (GoValue.u32 25)
#guard (fromExternal go "a ^ a" : GoExpr) = .bin .xor (.var "a") (.var "a")
#guard evalExpr gV (fromExternal go "a ^ a") = some (GoValue.u32 0)
#guard (fromExternal go "a & a" : GoExpr) = .bin .and (.var "a") (.var "a")
#guard evalExpr gV (fromExternal go "a & a") = some (GoValue.u32 5)
#guard (fromExternal go "a | a" : GoExpr) = .bin .or (.var "a") (.var "a")
#guard evalExpr gV (fromExternal go "a | a") = some (GoValue.u32 5)
-- `&^` is Go's AND NOT: 12 &^ 10 = 4.
#guard (fromExternal go "int64(12) &^ int64(10)" : GoExpr)
  = .bin .andNot (.conv .int64 (.lit 12)) (.conv .int64 (.lit 10))
#guard evalExpr gV (fromExternal go "int64(12) &^ int64(10)") = some (GoValue.i64 4)
-- shifts
#guard (fromExternal go "a << 1" : GoExpr) = .bin .shl (.var "a") (.lit 1)
#guard evalExpr gV (fromExternal go "a << 1") = some (GoValue.u32 10)
#guard (fromExternal go "a >> 1" : GoExpr) = .bin .shr (.var "a") (.lit 1)
#guard evalExpr gV (fromExternal go "a >> 1") = some (GoValue.u32 2)

/-! ### Comparisons

  Each yields a `GoValue.bool`, which is what makes `(x < y) + 1` refuse. -/

#guard (fromExternal go "a == a" : GoExpr) = .bin .eq (.var "a") (.var "a")
#guard evalExpr gV (fromExternal go "a == a") = some (GoValue.bool true)
#guard (fromExternal go "a != a" : GoExpr) = .bin .ne (.var "a") (.var "a")
#guard evalExpr gV (fromExternal go "a != a") = some (GoValue.bool false)
#guard (fromExternal go "a < 6" : GoExpr) = .bin .lt (.var "a") (.lit 6)
#guard evalExpr gV (fromExternal go "a < 6") = some (GoValue.bool true)
#guard (fromExternal go "a <= 5" : GoExpr) = .bin .le (.var "a") (.lit 5)
#guard evalExpr gV (fromExternal go "a <= 5") = some (GoValue.bool true)
#guard (fromExternal go "a > 4" : GoExpr) = .bin .gt (.var "a") (.lit 4)
#guard evalExpr gV (fromExternal go "a > 4") = some (GoValue.bool true)
#guard (fromExternal go "a >= 6" : GoExpr) = .bin .ge (.var "a") (.lit 6)
#guard evalExpr gV (fromExternal go "a >= 6") = some (GoValue.bool false)
-- `<=` and `>=` are single tokens, not `<` followed by `=`.
#guard (fromExternal go "a <= 5" : GoExpr) ≠ (fromExternal go "a < 5" : GoExpr)

/-! ### Unary

  Go spells bitwise NOT `^`, not `~`. The binary `^` is xor, and the two are
  told apart by position alone. -/

#guard (fromExternal go "^a" : GoExpr) = .bnot (.var "a")
#guard evalExpr gV (fromExternal go "^a") = some (GoValue.u32 4294967290)
#guard (fromExternal go "-a" : GoExpr) = .neg (.var "a")
#guard evalExpr gV (fromExternal go "-a") = some (GoValue.u32 4294967291)
-- the same character, both ways, in one expression
#guard (fromExternal go "^a ^ a" : GoExpr)
  = .bin .xor (.bnot (.var "a")) (.var "a")
#guard evalExpr gV (fromExternal go "^a ^ a") = some (GoValue.u32 4294967295)
-- `-x` is `0 - x`, wrapping. Go: `-uint8(5)` is 251.
#guard evalExpr gV (fromExternal go "-uint8(5)") = some (GoValue.u8 251)
#guard evalExpr gV (fromExternal go "-px") = some (GoValue.i32 (-5))

/-! ### Conversions, one per integer type -/

#guard (fromExternal go "byte(b)" : GoExpr) = .conv .byte (.var "b")
#guard evalExpr gV (fromExternal go "byte(b)") = some (GoValue.u8 1)
#guard (fromExternal go "uint8(b)" : GoExpr) = .conv .uint8 (.var "b")
#guard evalExpr gV (fromExternal go "uint8(b)") = some (GoValue.u8 1)
#guard (fromExternal go "uint32(b)" : GoExpr) = .conv .uint32 (.var "b")
#guard evalExpr gV (fromExternal go "uint32(b)") = some (GoValue.u32 1)
#guard (fromExternal go "uint64(a)" : GoExpr) = .conv .uint64 (.var "a")
#guard evalExpr gV (fromExternal go "uint64(a)") = some (GoValue.u64 5)
#guard (fromExternal go "int32(ni)" : GoExpr) = .conv .int32 (.var "ni")
#guard evalExpr gV (fromExternal go "int32(ni)") = some (GoValue.i32 (-8))
#guard (fromExternal go "int64(px)" : GoExpr) = .conv .int64 (.var "px")
#guard evalExpr gV (fromExternal go "int64(px)") = some (GoValue.i64 5)
#guard (fromExternal go "int(nx)" : GoExpr) = .conv .int (.var "nx")
#guard evalExpr gV (fromExternal go "int(nx)") = some (GoValue.i64 (-1))
-- `byte` and `uint8` stay distinct in the AST, as they do in source text,
-- even though `evalExpr` treats them as one type.
#guard (fromExternal go "byte(b)" : GoExpr) ≠ (fromExternal go "uint8(b)" : GoExpr)
-- conversions nest
#guard (fromExternal go "uint64(uint32(b))" : GoExpr)
  = .conv .uint64 (.conv .uint32 (.var "b"))
#guard evalExpr gV (fromExternal go "uint64(uint32(b))") = some (GoValue.u64 1)
-- a conversion types the literal it wraps (Task 5, clause 1)
#guard evalExpr gV (fromExternal go "uint8(7)") = some (GoValue.u8 7)
#guard evalExpr gV (fromExternal go "a + uint32(6)") = some (GoValue.u32 11)

/-! ### `index`, `len`, `min`

  `s = ⟨base 0, off 1, len 2⟩` over `#[10, 20, 30, 40]`, so the window is
  `[20, 30]`. -/

#guard (fromExternal go "s[0]" : GoExpr) = .index (.var "s") (.lit 0)
#guard evalExpr gV (fromExternal go "s[0]") = some (GoValue.u8 20)
#guard (fromExternal go "s[1]" : GoExpr) = .index (.var "s") (.lit 1)
#guard evalExpr gV (fromExternal go "s[1]") = some (GoValue.u8 30)
-- a computed index
#guard (fromExternal go "s[b]" : GoExpr) = .index (.var "s") (.var "b")
#guard evalExpr gV (fromExternal go "s[b]") = some (GoValue.u8 30)
-- A compound subscript. This shape is what justifies DSLean's delimited-
-- argument change: without it `s[1 - 1]` fails to parse with "expected ']'"
-- while `s[1]` and `s[(1 - 1)]` succeed, a parenthesis requirement Go does
-- not have. Pinned by parse AND by evaluation — `s[1 - 1]` itself is `none`,
-- because `1 - 1` is two untyped constants with nothing to type them
-- (Review Focus 3), so the evaluating guards use a typed left operand.
#guard (fromExternal go "s[1 - 1]" : GoExpr)
  = .index (.var "s") (.bin .sub (.lit 1) (.lit 1))
#guard evalExpr gV (fromExternal go "s[1 - 1]") = none
-- The same compound-subscript shape with a typed operand, which runs. These
-- are the guards that make the DSLean change stand on an evaluable shape.
#guard (fromExternal go "s[i1 - 1]" : GoExpr)
  = .index (.var "s") (.bin .sub (.var "i1") (.lit 1))
#guard evalExpr gV (fromExternal go "s[i1 - 1]") = some (GoValue.u8 20)
#guard (fromExternal go "s[len(s) - 1]" : GoExpr)
  = .index (.var "s") (.bin .sub (.len (.var "s")) (.lit 1))
#guard evalExpr gV (fromExternal go "s[len(s) - 1]") = some (GoValue.u8 30)
-- and a compound argument in `min`'s two delimited positions, likewise
#guard evalExpr gV (fromExternal go "min(i1 - 1, i1)") = some (GoValue.i64 0)
-- out of the slice's own bounds is `none`, not a fabricated byte
#guard evalExpr gV (fromExternal go "s[2]") = none

#guard (fromExternal go "len(s)" : GoExpr) = .len (.var "s")
#guard evalExpr gV (fromExternal go "len(s)") = some (GoValue.i64 2)
-- `len` is `int`, so it combines with `int64` and not with `int32`
#guard evalExpr gV (fromExternal go "i1 < len(s)") = some (GoValue.bool true)
#guard evalExpr gV (fromExternal go "px + len(s)") = none

#guard (fromExternal go "min(a, a)" : GoExpr) = .min2 (.var "a") (.var "a")
#guard evalExpr gV (fromExternal go "min(a, a)") = some (GoValue.u32 5)
#guard (fromExternal go "min(nx, px)" : GoExpr) = .min2 (.var "nx") (.var "px")
-- Go: min(int32(-1), int32(5)) = -1, by the operand type's own order.
#guard evalExpr gV (fromExternal go "min(nx, px)") = some (GoValue.i32 (-1))
#guard (fromExternal go "min(len(s), len(t))" : GoExpr)
  = .min2 (.len (.var "s")) (.len (.var "t"))
#guard evalExpr gV (fromExternal go "min(len(s), len(t))") = some (GoValue.i64 2)
-- the sibling types the literal inside `min` too (Task 5, clause 2)
#guard evalExpr gV (fromExternal go "min(a, 3)") = some (GoValue.u32 3)

/-! ## Negative literals

  **Go has no negative literal.** The spec's `int_lit` is unsigned; `-5` is a
  unary expression. So `-e` maps to `GoExpr.neg e` and nothing else, which is
  the faithful structural map — and which interacts with Task 5's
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

  That is deliberate (Review Focus 3: leaf-determined types, fail rather than
  default), so the fix is to type the constant, not to widen `litLike`. Each
  refused shape below is paired with the spelling that works, so the
  limitation and its remedy are pinned together and neither can drift. -/

-- refused: the constant has no type and nothing gives it one
#guard (fromExternal go "a & -1" : GoExpr)
  = .bin .and (.var "a") (.neg (.lit 1))
#guard evalExpr gV (fromExternal go "a & -1") = none
-- works: type the constant
#guard (fromExternal go "a & -uint32(1)" : GoExpr)
  = .bin .and (.var "a") (.neg (.conv .uint32 (.lit 1)))
#guard evalExpr gV (fromExternal go "a & -uint32(1)") = some (GoValue.u32 5)

-- the same pairing at the other positions where a sibling would be expected
-- to supply the type
#guard evalExpr gV (fromExternal go "i1 + -1") = none
#guard evalExpr gV (fromExternal go "i1 + -int64(1)") = some (GoValue.i64 0)
#guard evalExpr gV (fromExternal go "min(i1, -1)") = none
#guard evalExpr gV (fromExternal go "min(i1, -int64(1))") = some (GoValue.i64 (-1))

-- An index or a shift count cannot be negative in Go at all (both are
-- run-time panics), so these are `none` on two independent grounds and have
-- no working spelling.
#guard evalExpr gV (fromExternal go "s[-1]") = none
#guard evalExpr gV (fromExternal go "i1 << -1") = none

/-! ### `-T(n)` is the spelling that works -/

#guard (fromExternal go "-int32(5)" : GoExpr) = .neg (.conv .int32 (.lit 5))
#guard evalExpr gV (fromExternal go "-int32(5)") = some (GoValue.i32 (-5))
#guard evalExpr gV (fromExternal go "-int64(5)") = some (GoValue.i64 (-5))
#guard evalExpr gV (fromExternal go "-int(5)") = some (GoValue.i64 (-5))
-- up to one short of the minimum's magnitude, it keeps working
#guard evalExpr gV (fromExternal go "-int32(2147483647)")
  = some (GoValue.i32 (-2147483647))
#guard evalExpr gV (fromExternal go "-int64(9223372036854775807)")
  = some (GoValue.i64 (-9223372036854775807))
-- and on an unsigned type it wraps, as Go's `-x` does
#guard evalExpr gV (fromExternal go "-uint8(1)") = some (GoValue.u8 255)
#guard evalExpr gV (fromExternal go "-uint32(1)") = some (GoValue.u32 4294967295)

/-! ### `T(-n)` parses but does NOT evaluate

  The inner `neg` has no sibling to type its literal, so the literal stays
  untyped and the whole expression is `none`. This is Task 5's Review Focus 3
  behaviour — fail, do not default — seen through the grammar. -/

#guard (fromExternal go "int32(-5)" : GoExpr) = .conv .int32 (.neg (.lit 5))
#guard evalExpr gV (fromExternal go "int32(-5)") = none
#guard evalExpr gV (fromExternal go "int64(-5)") = none
#guard evalExpr gV (fromExternal go "uint8(-1)") = none
-- The two spellings are genuinely different trees, not the same tree twice.
#guard (fromExternal go "-int32(5)" : GoExpr) ≠ (fromExternal go "int32(-5)" : GoExpr)

/-! ### At a signed type's minimum, `-T(n)` fails too

  `|min|` is one past the type's maximum, and `coerceLit` rejects it BEFORE
  the negation applies. So the naive spelling is `none` at exactly the one
  value where it matters most. -/

#guard (fromExternal go "-int32(2147483648)" : GoExpr)
  = .neg (.conv .int32 (.lit 2147483648))
#guard evalExpr gV (fromExternal go "-int32(2147483648)") = none
#guard evalExpr gV (fromExternal go "-int64(9223372036854775808)") = none
#guard evalExpr gV (fromExternal go "int64(-9223372036854775808)") = none

/-! ### The minimum is reachable, through a wider intermediate

  `int32`'s minimum fits in `int64`, so convert down from there. `int64`'s
  minimum fits in nothing wider, so reach it as `-max - 1`. Both of these are
  ordinary Go text and both parse through the rules already declared; no
  special rule is involved. -/

#guard (fromExternal go "int32(-int64(2147483648))" : GoExpr)
  = .conv .int32 (.neg (.conv .int64 (.lit 2147483648)))
#guard evalExpr gV (fromExternal go "int32(-int64(2147483648))")
  = some (GoValue.i32 (-2147483648))

#guard (fromExternal go "-int64(9223372036854775807) - int64(1)" : GoExpr)
  = .bin .sub (.neg (.conv .int64 (.lit 9223372036854775807))) (.conv .int64 (.lit 1))
#guard evalExpr gV (fromExternal go "-int64(9223372036854775807) - int64(1)")
  = some (GoValue.i64 (-9223372036854775808))

-- Double negation round-trips, so `neg` is not quietly dropped.
#guard (fromExternal go "--int32(5)" : GoExpr) = .neg (.neg (.conv .int32 (.lit 5)))
#guard evalExpr gV (fromExternal go "--int32(5)") = some (GoValue.i32 5)

-- `-` is unary in prefix position and binary in infix position. The grammar
-- tells them apart by position, not by spelling.
#guard (fromExternal go "a - -int32(1)" : GoExpr)
  = .bin .sub (.var "a") (.neg (.conv .int32 (.lit 1)))
#guard (fromExternal go "-a - a" : GoExpr)
  = .bin .sub (.neg (.var "a")) (.var "a")
#guard evalExpr gV (fromExternal go "-a - a") = some (GoValue.u32 4294967286)

/-! ## A literal out of range for its type is refused, through the grammar

  Not a grammar rule — `coerceLit`'s bound — but worth pinning here, because
  the text parses and only the evaluation says no. -/

#guard (fromExternal go "uint8(256)" : GoExpr) = .conv .uint8 (.lit 256)
#guard evalExpr gV (fromExternal go "uint8(256)") = none
#guard evalExpr gV (fromExternal go "uint8(255)") = some (GoValue.u8 255)
#guard evalExpr gV (fromExternal go "int32(2147483648)") = none
#guard evalExpr gV (fromExternal go "int32(2147483647)") = some (GoValue.i32 2147483647)

/-! ## Whitespace is not significant

  The same expression with and without spaces must give the same tree, since
  the Go source text Task 9 embeds is not normalised. -/

#guard (fromExternal go "x^y" : GoExpr) = (fromExternal go "x ^ y" : GoExpr)
#guard (fromExternal go "^(v-1)&x|(v-1)&y" : GoExpr)
  = (fromExternal go "^(v - 1) & x | (v - 1) & y" : GoExpr)
#guard (fromExternal go "int((uint32(x^y) - 1) >> 31)" : GoExpr)
  = (fromExternal go "int( ( uint32( x ^ y ) - 1 ) >> 31 )" : GoExpr)
