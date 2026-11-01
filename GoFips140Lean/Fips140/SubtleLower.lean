/-
  Fips140/SubtleLower.lean — the translation's effect on the six `subtle`
  bodies, as theorems.

  Five of them: `ConstantTimeCompare` calls `ConstantTimeByteEq`, and
  `Go.lower` translates no call, so it has no `<prefix>Ast`. It is translated
  whole, with its signature, by `Go.lowerProgFn` (`compareFn`), and
  `Fips140/SubtleDerived.lean` pins that translation (`compareFn_eq`).

  `Go.lower` (`Go/Lower.lean`) is on the derivation path: each derived
  `<prefix>Ast` in the generated `Fips140/SubtleSrc.lean` is
  `Go.lowered <prefix>Surface _`. So `lower` is trusted, and these five
  equalities pin exactly what it produces for every function proved today:
  the evaluated tree the grammar produced directly before it was retargeted
  at the surface tree. Each right-hand side is written out constructor for
  constructor, from the exact-AST guards in `Tests/Derived.lean`, and not
  from `lower`'s own output.

  Hand-written, beside the generated file; each closes by `rfl`, since
  `lower` recurses structurally and reduces in the kernel.
-/
import GoFips140Lean.Fips140.SubtleSrc

namespace Go.Fips140.Subtle.Src

open Go

theorem byteEq_lower_eq :
    Go.lower byteEqSurface = .ok
      [ GoStmt.ret (.conv .int
          (.bin .shr
            (.bin .sub (.conv .uint32 (.bin .xor (.var "x") (.var "y"))) (.lit 1))
            (.lit 31))) ] := by rfl

theorem eq_lower_eq :
    Go.lower eqSurface = .ok
      [ GoStmt.ret (.conv .int
          (.bin .shr
            (.bin .sub
              (.conv .uint64 (.conv .uint32 (.bin .xor (.var "x") (.var "y"))))
              (.lit 1))
            (.lit 63))) ] := by rfl

theorem select_lower_eq :
    Go.lower selectSurface = .ok
      [ GoStmt.ret
          (.bin .or
            (.bin .and (.bnot (.bin .sub (.var "v") (.lit 1))) (.var "x"))
            (.bin .and (.bin .sub (.var "v") (.lit 1)) (.var "y"))) ] := by rfl

theorem lessOrEq_lower_eq :
    Go.lower lessOrEqSurface = .ok
      [ GoStmt.define "x32" (.conv .int32 (.var "x"))
      , GoStmt.define "y32" (.conv .int32 (.var "y"))
      , GoStmt.ret (.conv .int
          (.bin .and
            (.bin .shr
              (.bin .sub (.bin .sub (.var "x32") (.var "y32")) (.lit 1))
              (.lit 31))
            (.lit 1))) ] := by rfl

theorem copy_lower_eq :
    Go.lower copySurface = .ok
      [ GoStmt.ifPanic (.bin .ne (.len (.var "x")) (.len (.var "y")))
          "subtle: slices have different lengths"
      , GoStmt.define "xmask" (.conv .byte (.bin .sub (.var "v") (.lit 1)))
      , GoStmt.define "ymask" (.conv .byte (.bnot (.bin .sub (.var "v") (.lit 1))))
      , GoStmt.forCount "i" (.len (.var "x"))
          [ .assignIdx (.var "x") (.var "i")
              (.bin .or
                (.bin .and (.index (.var "x") (.var "i")) (.var "xmask"))
                (.bin .and (.index (.var "y") (.var "i")) (.var "ymask"))) ] ] := by rfl

end Go.Fips140.Subtle.Src
