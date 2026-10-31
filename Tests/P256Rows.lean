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

end Tests.P256Rows
