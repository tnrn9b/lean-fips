import GoFips140Lean.Phase1.NistecFiatProg
import GoFips140Lean.Phase1.P256Ref
import Tests.FiatKAT

/-! # Spot-checks of the P-256 Element evaluation equalities

Each equality in GoFips140Lean/Gate/P256Eval.lean is checked here by
evaluation, on two operand sets from the P-256 section of Tests/FiatKAT.lean
(the Go program's own inputs), before and independently of its proof. The
right-hand side is the generated reference with fiat's own masked move,
`p256CmovznzU64Ref`, as the evaluator runs it. The aliased forms
(`e.Mul(e, e)`, `e.Add(e, t)`, `e.Sub(e, t)`, `e.Square(e)` and
`v.Select(v, b, c)`) are checked the same way: each must give the reference
applied to the receiver's value before the call. -/

open Go.Phase1.NistecFiat Go.Phase1.P256Ref Tests.FiatKAT

namespace Tests.P256Eval

abbrev cm := p256CmovznzU64Ref

/-! ## Distinct operands -/

#guard runElement p256Prog "P256Element.Add" p256Op7 [p256Op5, p256Op6]
  = some (p256AddRefWith cm p256Op5 p256Op6)
#guard runElement p256Prog "P256Element.Add" p256Op5 [p256Op3, p256Op4]
  = some (p256AddRefWith cm p256Op3 p256Op4)

#guard runElement p256Prog "P256Element.Sub" p256Op7 [p256Op5, p256Op6]
  = some (p256SubRefWith cm p256Op5 p256Op6)
#guard runElement p256Prog "P256Element.Sub" p256Op1 [p256Op7, p256Op5]
  = some (p256SubRefWith cm p256Op7 p256Op5)

#guard runElement p256Prog "P256Element.Mul" p256Op7 [p256Op5, p256Op6]
  = some (p256MulRefWith cm p256Op5 p256Op6)
#guard runElement p256Prog "P256Element.Mul" p256Op0 [p256Op6, p256Op7]
  = some (p256MulRefWith cm p256Op6 p256Op7)

#guard runElement p256Prog "P256Element.Square" p256Op7 [p256Op5]
  = some (p256SquareRefWith cm p256Op5)
#guard runElement p256Prog "P256Element.Square" p256Op6 [p256Op4]
  = some (p256SquareRefWith cm p256Op4)

-- `v.Select(a, b, c)` is `p256Selectznz(&v.x, c, &b.x, &a.x)`: `b` when
-- `c = 0`, `a` when `c = 1`.
#guard runElement p256Prog "P256Element.Select" p256Op6 [p256Op4, p256Op5] [.i64 0]
  = some (p256SelectznzRefWith cm (0 : Int64).toUInt64 p256Op5 p256Op4)
#guard runElement p256Prog "P256Element.Select" p256Op7 [p256Op5, p256Op6] [.i64 1]
  = some (p256SelectznzRefWith cm (1 : Int64).toUInt64 p256Op6 p256Op5)
-- The equality is unconditional in `c`: with `c = 2` both sides mix the inputs.
#guard runElement p256Prog "P256Element.Select" p256Op7 [p256Op5, p256Op6] [.i64 2]
  = some (p256SelectznzRefWith cm (2 : Int64).toUInt64 p256Op6 p256Op5)

/-! ## Aliased operands -/

#guard runElementAt p256Prog "P256Element.Mul" [p256Op2] [0, 0, 0]
  = some (p256MulRefWith cm p256Op2 p256Op2)
#guard runElementAt p256Prog "P256Element.Mul" [p256Op5] [0, 0, 0]
  = some (p256MulRefWith cm p256Op5 p256Op5)

#guard runElementAt p256Prog "P256Element.Add" [p256Op2, p256Op4] [0, 0, 1]
  = some (p256AddRefWith cm p256Op2 p256Op4)
#guard runElementAt p256Prog "P256Element.Add" [p256Op6, p256Op3] [0, 0, 1]
  = some (p256AddRefWith cm p256Op6 p256Op3)

#guard runElementAt p256Prog "P256Element.Sub" [p256Op2, p256Op4] [0, 0, 1]
  = some (p256SubRefWith cm p256Op2 p256Op4)
#guard runElementAt p256Prog "P256Element.Sub" [p256Op6, p256Op7] [0, 0, 1]
  = some (p256SubRefWith cm p256Op6 p256Op7)

#guard runElementAt p256Prog "P256Element.Square" [p256Op5] [0, 0]
  = some (p256SquareRefWith cm p256Op5)
#guard runElementAt p256Prog "P256Element.Square" [p256Op7] [0, 0]
  = some (p256SquareRefWith cm p256Op7)

#guard runElementAt p256Prog "P256Element.Select" [p256Op5, p256Op6] [0, 0, 1] [.i64 0]
  = some (p256SelectznzRefWith cm (0 : Int64).toUInt64 p256Op6 p256Op5)
#guard runElementAt p256Prog "P256Element.Select" [p256Op7, p256Op4] [0, 0, 1] [.i64 1]
  = some (p256SelectznzRefWith cm (1 : Int64).toUInt64 p256Op4 p256Op7)

/-! ## The right-hand sides are Go's answers

  So that no equality above holds with both sides wrong in the same way, one
  vector per method from Tests/FiatKAT.lean, computed by the Go code. -/

#guard p256AddRefWith cm p256Op5 p256Op6
  = #v[0x574bdd9417857bf0, 0x372eaba8e860a1a1, 0x89674e436d349fd9, 0xd03c77cef7e9262c]
#guard p256SubRefWith cm p256Op5 p256Op6
  = #v[0x75ed6765b4a0c676, 0x733c18c34cf464c7, 0xb0c7341080d91c22, 0x19657cb6ae605347]
#guard p256MulRefWith cm p256Op5 p256Op6
  = #v[0x8fd857e700b6feee, 0xf3faa13cf327c597, 0xfbaa4006ec8ad5a2, 0xe07528c6ea017649]
#guard p256SquareRefWith cm p256Op5
  = #v[0x2a89e4b7b025732, 0x18f5c508f65108e0, 0xf3e2471f2d415e36, 0xab728c31811dd39a]
#guard p256SelectznzRefWith cm (1 : Int64).toUInt64 p256Op6 p256Op5 = p256Op5
#guard p256SelectznzRefWith cm (0 : Int64).toUInt64 p256Op5 p256Op4 = p256Op5

end Tests.P256Eval
