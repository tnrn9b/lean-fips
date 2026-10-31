/-
  Go/Bits.lean — the `math/bits` functions the fiat files call.

  `bits.Mul64`, `bits.Add64` and `bits.Sub64` are the evaluator's built-in
  word operations, bound to the definitions of the same name in
  Arith/Word.lean. The evaluator's `tuple` statement calls these three and
  nothing else. They are justified by Go's own source: Gate/Bits.lean lowers
  `Mul64`, `Add64` and `Sub64` from the pinned `math/bits/bits.go` (go1.24.7),
  runs them with the evaluator, and proves the results equal these built-ins
  (`add64_source`, `sub64_source`, `mul64_source`, with `bitsAdd64_source`,
  `bitsSub64_source` and `bitsMul64_source` stating the same thing with the
  names below).
-/
import GoFips140Lean.Arith.Word

namespace Go

/-- Go `bits.Mul64(x, y) (hi, lo uint64)`: the 128-bit product, high word
    first. Bound to `Go.Arith.mul64`. Equal to the run of the lowered Go
    source: `Go.Gate.Bits.bitsMul64_source`. -/
def bitsMul64 (x y : UInt64) : UInt64 × UInt64 := Go.Arith.mul64 x y

/-- Go `bits.Add64(x, y, carry uint64) (sum, carryOut uint64)`. Bound to
    `Go.Arith.add64`, which is Go's formula for every carry-in. Equal to the
    run of the lowered Go source: `Go.Gate.Bits.bitsAdd64_source`. -/
def bitsAdd64 (x y carry : UInt64) : UInt64 × UInt64 := Go.Arith.add64 x y carry

/-- Go `bits.Sub64(x, y, borrow uint64) (diff, borrowOut uint64)`. Bound to
    `Go.Arith.sub64`, which is Go's formula for every borrow-in. Equal to the
    run of the lowered Go source: `Go.Gate.Bits.bitsSub64_source`. -/
def bitsSub64 (x y borrow : UInt64) : UInt64 × UInt64 := Go.Arith.sub64 x y borrow

end Go
