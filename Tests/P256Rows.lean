import GoFips140Lean.Phase1.P256Ref
import GoFips140Lean.Arith.Curves
import Tests.FiatKAT

/-! # Spot-checks of the P-256 row equalities

Each equality in GoFips140Lean/Gate/P256Rows.lean is checked here by
evaluation, on operands from the P-256 section of Tests/FiatKAT.lean (the Go
program's own inputs), before and independently of its proof:

  * row 0 of fiat's `p256Mul` against `montRow` from the zero accumulator;
  * a later row against `montRow` from arbitrary accumulators, including ones
    that no run of `p256Mul` reaches (top word all ones, limbs not below p),
    since the equality is stated with no hypothesis on the accumulator;
  * fiat's final subtraction against the tail of `montMul`;
  * the whole of `p256MulRef` against `montMul`. -/

open Go.Arith Go.Phase1.P256Ref Tests.FiatKAT

namespace Tests.P256Rows

def p := Curves.p256.p

/-- Not below p: every limb all ones. -/
def opMax : Vector UInt64 4 :=
  #v[0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]

/-- Four operand pairs from the Go vectors, and one with every limb all ones. -/
def pairs : List (Vector UInt64 4 × Vector UInt64 4) :=
  [(p256Op3, p256Op4), (p256Op5, p256Op6), (p256Op6, p256Op7), (p256Op7, p256Op5),
   (opMax, opMax)]

def accEq (x y : Acc 4) : Bool := x.lo == y.lo && x.hi == y.hi

/-- Accumulators: zero, reachable ones, and unreachable ones. -/
def accs : List (Acc 4) :=
  [⟨zeroV 4, 0⟩, ⟨p256Op5, 0⟩, ⟨p256Op4, 1⟩, ⟨p256Op2, 1⟩, ⟨opMax, 0xffffffffffffffff⟩,
   ⟨p256Op7, 0x8000000000000000⟩]

def tailRhs (r : Acc 4) : Vector UInt64 4 :=
  let t := subChain r.lo p 0
  selectV (sub64 r.hi 0 t.2).2 t.1 r.lo

-- row 0
#guard pairs.all fun (a, b) => accEq (p256MulRow0 a b) (montRow p 1 ⟨zeroV 4, 0⟩ a[0] b)
-- rows 1 to 3, from every accumulator and with every limb of `a`
#guard pairs.all fun (a, b) => accs.all fun acc =>
  [a[1], a[2], a[3], a[0]].all fun ai => accEq (p256MulRow acc ai b) (montRow p 1 acc ai b)
-- the final subtraction
#guard accs.all fun r => p256MulTail cmov r == tailRhs r
#guard pairs.all fun (a, b) => p256MulTail cmov ⟨a, 1⟩ == tailRhs ⟨a, 1⟩ &&
  p256MulTail cmov ⟨b, 0⟩ == tailRhs ⟨b, 0⟩
-- the whole multiplication
#guard pairs.all fun (a, b) => p256MulRef a b == montMul p 1 a b

-- Square, Add, Sub and Select against the generic operations, including the
-- operand with every limb all ones (not below p).
#guard pairs.all fun (a, _) => p256SquareRef a == montSquare p 1 a
#guard pairs.all fun (a, _) => p256SquareRef a == p256MulRef a a
#guard pairs.all fun (a, b) => p256AddRef a b == modAdd p a b
#guard pairs.all fun (a, b) => p256SubRef a b == modSub p a b
#guard pairs.all fun (a, b) => p256SelectznzRef 0 a b == modSelect 0 a b &&
  p256SelectznzRef 1 a b == modSelect 1 a b
-- fiat's argument order: cond 0 gives the first vector, cond 1 the second.
#guard p256SelectznzRef 0 p256Op3 p256Op4 == p256Op3
#guard p256SelectznzRef 1 p256Op3 p256Op4 == p256Op4
-- The bridges from fiat's masked move, including the operand not below p.
#guard pairs.all fun (a, b) => p256AddRefWith p256CmovznzU64Ref a b == p256AddRef a b
#guard pairs.all fun (a, b) => p256SubRefWith p256CmovznzU64Ref a b == p256SubRef a b
#guard pairs.all fun (a, _) => p256SquareRefWith p256CmovznzU64Ref a == p256SquareRef a
#guard pairs.all fun (a, b) => [0, 1].all fun c =>
  p256SelectznzRefWith p256CmovznzU64Ref c a b == p256SelectznzRef c a b
-- A condition of 2 is outside the hypothesis of `selectznz_eq`. The generic
-- `cmov` returns the second vector for every nonzero condition; fiat's mask
-- `2 * 0xffffffffffffffff = 0xfffffffffffffffe` mixes the two bit by bit.
-- Recorded for operands p256Op3, p256Op4: the generic move gives the second
-- vector; fiat's mask gives a mixture.
#guard p256SelectznzRef 2 p256Op3 p256Op4 == p256Op4
#guard p256SelectznzRefWith p256CmovznzU64Ref 2 p256Op3 p256Op4 ==
  #v[18446744073709546955, 4294967294, 1, 18446744069414584320]
#guard p256SelectznzRefWith p256CmovznzU64Ref 2 p256Op3 p256Op4 != p256Op4

end Tests.P256Rows
