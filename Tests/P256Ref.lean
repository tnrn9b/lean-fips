import GoFips140Lean.Phase1.P256Ref
import GoFips140Lean.Arith.Curves
import GoFips140Lean.Arith.Montgomery
import GoFips140Lean.Arith.ModArith

/-! # Spot-checks of the generated P-256 references

`Go.Phase1.P256Ref` (GoFips140Lean/Phase1/P256Ref.lean) is generated from
fiat's bodies by tools/shallow-go.py. These checks run each reference on
operands taken from the P-256 section of Tests/FiatKAT.lean (the Go program's
own results) and compare it with the generic arithmetic of
`GoFips140Lean/Arith`, which is written independently of the generated code:

  * `p256MulRef` and `p256SquareRef` against `montMul` and `montSquare` at the
    P-256 instance (`m' = 1`);
  * `p256AddRef` and `p256SubRef` against `modAdd` and `modSub`;
  * `p256SelectznzRef c x y` against `modSelect c x y` for `c` in `{0, 1}`;
  * each `...RefWith p256CmovznzU64Ref` (fiat's masked move) against the
    same function with `cmov`;
  * each Montgomery row against `montRow`, from the zero accumulator and from
    arbitrary accumulators (in the second case the accumulator is not
    bounded, so this shows the row functions agree with `montRow` as
    functions and not only on reachable states);
  * a few results against the values the Go program printed.

All of these are decided by evaluation. -/

open Go.Arith Go.Phase1.P256Ref

namespace Tests.P256Ref

def op0 : Vector UInt64 4 := #v[0x0, 0x0, 0x0, 0x0]
def op1 : Vector UInt64 4 := #v[0x1, 0x0, 0x0, 0x0]
def op2 : Vector UInt64 4 := #v[0xfffffffffffffffe, 0x1ffffffff, 0x0, 0xfffffffe00000002]
def op3 : Vector UInt64 4 := #v[0x1, 0xffffffff00000000, 0xffffffffffffffff, 0xfffffffe]
def op4 : Vector UInt64 4 := #v[0xffffffffffffedcb, 0xffffffff, 0x0, 0xffffffff00000001]
def op5 : Vector UInt64 4 := #v[0x669ca27ce6132133, 0xd53562361aaa8334, 0x1d174129f706ddfd, 0x74d0fa42d324bcba]
def op6 : Vector UInt64 4 := #v[0xf0af3b1731725abd, 0x61f94972cdb61e6c, 0x6c500d19762dc1db, 0x5b6b7d8c24c46972]
def op7 : Vector UInt64 4 := #v[0x2c3c9426bd7584de, 0x973fff2e1113c860, 0xbe6402796241609a, 0xee58149b20f61417]
/-- Not below p: every limb all ones. -/
def opMax : Vector UInt64 4 := #v[0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]

/-- The operand pairs. -/
def pairs : List (Vector UInt64 4 × Vector UInt64 4) :=
  [(op0, op1), (op3, op3), (op2, op2), (op3, op4), (op5, op6), (op6, op7),
   (op7, op5), (opMax, op6), (opMax, opMax)]

def p := Curves.p256.p

-- Mul and Square
#guard pairs.all fun (a, b) => p256MulRef a b == montMul p 1 a b
#guard pairs.all fun (a, _) => p256SquareRef a == montSquare p 1 a
#guard Curves.p256.m' == 1
-- Add and Sub
#guard pairs.all fun (a, b) => p256AddRef a b == modAdd p a b
#guard pairs.all fun (a, b) => p256SubRef a b == modSub p a b
-- Selectznz, for each condition
#guard pairs.all fun (x, y) => p256SelectznzRef 0 x y == modSelect 0 x y
#guard pairs.all fun (x, y) => p256SelectznzRef 1 x y == modSelect 1 x y
#guard p256SelectznzRef 0 op5 op6 == op5
#guard p256SelectznzRef 1 op5 op6 == op6

-- fiat's masked move against `cmov`, in each function that uses it
#guard [(op5, op6), (opMax, op4)].all fun (a, b) =>
  p256AddRefWith p256CmovznzU64Ref a b == p256AddRef a b
#guard [(op5, op6), (op4, opMax)].all fun (a, b) =>
  p256SubRefWith p256CmovznzU64Ref a b == p256SubRef a b
#guard [op6, opMax].all fun a => p256SquareRefWith p256CmovznzU64Ref a == p256SquareRef a
#guard [(op5, op6), (op7, opMax)].all fun (x, y) => [0, 1].all fun c =>
  p256SelectznzRefWith p256CmovznzU64Ref c x y == p256SelectznzRef c x y

-- Rows
def zeroAcc : Acc 4 := ⟨zeroV 4, 0⟩
def accs : List (Acc 4) := [zeroAcc, ⟨op5, 0⟩, ⟨op6, 1⟩, ⟨opMax, 0xffffffffffffffff⟩, ⟨op3, 7⟩]
def accEq (x y : Acc 4) : Bool := x.lo == y.lo && x.hi == y.hi

#guard pairs.all fun (a, b) => accEq (p256MulRow0 a b) (montRow p 1 zeroAcc a[0] b)
#guard pairs.all fun (a, b) =>
  accEq (p256MulRow (p256MulRow0 a b) a[1] b)
    (montRow p 1 (montRow p 1 zeroAcc a[0] b) a[1] b)
#guard pairs.all fun (a, b) => accs.all fun acc =>
  accEq (p256MulRow acc a[2] b) (montRow p 1 acc a[2] b)
#guard pairs.all fun (a, b) => accs.all fun acc =>
  accEq (p256MulRow acc a[3] b) (montRow p 1 acc a[3] b)

-- Results the Go program printed (Tests/FiatKAT.lean)
#guard p256AddRef op6 op7 == #v[0x1cebcf3deee7df9c, 0xf939489fdec9e6cd, 0x2ab40f92d86f2275, 0x49c3922845ba7d89]
#guard p256SubRef op6 op7 == #v[0xc472a6f073fcd5de, 0xcab94a45bca2560c, 0xadec0aa013ec6140, 0x6d1368f003ce555b]
#guard p256AddRef op7 op5 == #v[0x92d936a3a388a612, 0x6c7561632bbe4b94, 0xdb7b43a359483e98, 0x63290edef41ad0d0]

end Tests.P256Ref
