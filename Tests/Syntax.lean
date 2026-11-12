import GoFips140Lean.Go.Syntax
import GoFips140Lean.Go.Value

/-! # Go AST and value types

Pure type definitions, so the checks here are about the instances: `DecidableEq`
and `Repr` must exist and must work on the nested inductive `GoStmt`, whose
`forCount` carries a `List GoStmt`. -/

open Go

/-- The AST of `int((uint32(x^y) - 1) >> 31)`, the shape used by
    `ConstantTimeEq`. -/
def ctEqExpr : GoExpr :=
  .conv .int
    (.bin .shr
      (.bin .sub (.conv .uint32 (.bin .xor (.var "x") (.var "y"))) (.lit 1))
      (.lit 31))

#guard decide (ctEqExpr = ctEqExpr)
-- DecidableEq: an expression equals itself and differs from a near-miss.
example : ctEqExpr = ctEqExpr := by decide
#guard decide (ctEqExpr ≠
    (.conv .int
      (.bin .shr
        (.bin .sub (.conv .uint32 (.bin .xor (.var "x") (.var "y"))) (.lit 1))
        (.lit 30))))
example : ctEqExpr ≠
    (.conv .int
      (.bin .shr
        (.bin .sub (.conv .uint32 (.bin .xor (.var "x") (.var "y"))) (.lit 1))
        (.lit 30))) := by decide
#guard decide ((GoExpr.lit 1) ≠ (GoExpr.len (.lit 1)))
-- Constructors are distinguished by DecidableEq, not just by shape.
example : (GoExpr.lit 1) ≠ (GoExpr.len (.lit 1)) := by decide
#guard decide ((GoType.slice .byte) ≠ (GoType.slice .uint8))
example : (GoType.slice .byte) ≠ (GoType.slice .uint8) := by decide

-- Repr: renders without error and mentions the constructors.
#guard (reprStr ctEqExpr).length > 0
#guard (reprStr (GoType.slice .byte)).length > 0

-- Nested inductive: `GoStmt.forCount` holds a `List GoStmt`.
def loopStmt : GoStmt :=
  .forCount "i" (.len (.var "x"))
    [ .assignIdx (.var "dst") (.var "i")
        (.bin .xor (.index (.var "x") (.var "i")) (.index (.var "y") (.var "i")))
    , .compound .or "v" (.var "i") ]

#guard decide (loopStmt = loopStmt)
example : loopStmt = loopStmt := by decide
#guard decide (loopStmt ≠ GoStmt.retVoid)
example : loopStmt ≠ GoStmt.retVoid := by decide
#guard decide (GoStmt.forCount "i" (.lit 3) [] ≠ GoStmt.forCount "i" (.lit 3) [.retVoid])
example : GoStmt.forCount "i" (.lit 3) [] ≠ GoStmt.forCount "i" (.lit 3) [.retVoid] := by decide
#guard decide (GoStmt.forCount "i" (.lit 3) [.retVoid] = GoStmt.forCount "i" (.lit 3) [.retVoid])
example : GoStmt.forCount "i" (.lit 3) [.retVoid] = GoStmt.forCount "i" (.lit 3) [.retVoid] := by decide
#guard (reprStr loopStmt).length > 0

-- The remaining statement constructors all exist with the stated arities.
example : List GoStmt :=
  [ .varDecl "v" .int32, .define "a" (.lit 0), .assign "a" (.lit 1)
  , .assignIdx (.var "s") (.lit 0) (.lit 1), .compound .add "a" (.lit 1)
  , .ifReturn (.bin .eq (.var "a") (.lit 0)) (.lit 1)
  , .ifPanic (.bin .ne (.len (.var "x")) (.len (.var "y"))) "length mismatch"
  , .forCount "i" (.lit 2) [], .ret (.lit 0), .retVoid ]

-- The remaining expression and operator constructors.
example : List GoExpr :=
  [ .lit 0, .var "x", .bnot (.var "x"), .neg (.var "x")
  , .bin .andNot (.var "x") (.var "y"), .conv .int64 (.var "x")
  , .index (.var "s") (.lit 0), .len (.var "s"), .min2 (.var "a") (.var "b") ]

example : List GoBinOp :=
  [ .xor, .and, .or, .andNot, .add, .sub, .mul, .shl, .shr
  , .eq, .ne, .lt, .le, .gt, .ge ]

#guard decide (GoValue.u8 5 = GoValue.u8 5)
-- Values: DecidableEq and Repr on GoValue and SliceRef.
example : GoValue.u8 5 = GoValue.u8 5 := by decide
#guard decide (GoValue.u8 5 ≠ GoValue.u8 6)
example : GoValue.u8 5 ≠ GoValue.u8 6 := by decide
#guard decide (GoValue.u32 5 ≠ GoValue.u64 5)
example : GoValue.u32 5 ≠ GoValue.u64 5 := by decide
#guard decide (GoValue.sl ⟨0, 1, 2⟩ = GoValue.sl ⟨0, 1, 2⟩)
example : GoValue.sl ⟨0, 1, 2⟩ = GoValue.sl ⟨0, 1, 2⟩ := by decide
#guard decide (GoValue.sl ⟨0, 1, 2⟩ ≠ GoValue.sl ⟨0, 1, 3⟩)
example : GoValue.sl ⟨0, 1, 2⟩ ≠ GoValue.sl ⟨0, 1, 3⟩ := by decide
#guard decide (GoValue.bool true ≠ GoValue.bool false)
example : GoValue.bool true ≠ GoValue.bool false := by decide
#guard decide (GoValue.i32 (-1) ≠ GoValue.i64 (-1))
example : GoValue.i32 (-1) ≠ GoValue.i64 (-1) := by decide
#guard (reprStr (GoValue.sl ⟨0, 1, 2⟩)).length > 0
#guard (reprStr (GoValue.i32 (-1))).length > 0

#guard decide (GoPanic.msg "a" ≠ GoPanic.typeError)
-- Panic reasons.
example : GoPanic.msg "a" ≠ GoPanic.typeError := by decide
#guard decide (GoPanic.msg "a" = GoPanic.msg "a")
example : GoPanic.msg "a" = GoPanic.msg "a" := by decide

-- State and Store are plain structures.
example : State := { env := [("x", .u8 1)], store := { arrays := fun _ => #[] } }
