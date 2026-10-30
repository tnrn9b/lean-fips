/-
  Go/Bits.lean — the `math/bits` functions the fiat files call.

  `bits.Mul64`, `bits.Add64` and `bits.Sub64` are DECLARED STAND-INS: each is
  bound to the word operation of the same name in Arith/Word.lean, which is
  written from Go's documentation of `math/bits` (go1.24.7), not derived from
  the Go source of `math/bits`. The evaluator's `tuple` statement calls these
  three and nothing else. Each is marked `GOFIPS: declared`, so the axiom gate
  counts it and fails if a theorem's statement names one.
-/
import GoFips140Lean.Arith.Word

namespace Go

/-- Go `bits.Mul64(x, y) (hi, lo uint64)`: the 128-bit product, high word
    first. Bound to `Go.Arith.mul64`.

    -- GOFIPS: declared, not derived. Taken from the documented behaviour of
    `math/bits`, not from its Go source. -/
def bitsMul64 (x y : UInt64) : UInt64 × UInt64 := Go.Arith.mul64 x y

/-- Go `bits.Add64(x, y, carry uint64) (sum, carryOut uint64)`. Bound to
    `Go.Arith.add64`; Go documents a carry-in above 1 as undefined, and the
    fiat callers never supply one.

    -- GOFIPS: declared, not derived. Taken from the documented behaviour of
    `math/bits`, not from its Go source. -/
def bitsAdd64 (x y carry : UInt64) : UInt64 × UInt64 := Go.Arith.add64 x y carry

/-- Go `bits.Sub64(x, y, borrow uint64) (diff, borrowOut uint64)`. Bound to
    `Go.Arith.sub64`; Go documents a borrow-in above 1 as undefined, and the
    fiat callers never supply one.

    -- GOFIPS: declared, not derived. Taken from the documented behaviour of
    `math/bits`, not from its Go source. -/
def bitsSub64 (x y borrow : UInt64) : UInt64 × UInt64 := Go.Arith.sub64 x y borrow

end Go
