import GoFips140Lean.Arith.Curves
import GoFips140Lean.Gate.P256
import Tests.FiatKAT

/-! # The P-256 gate: the right-hand sides reproduce Go's own answers

The equality theorems of GoFips140Lean/Gate/P256.lean say that running a
`P256Element` method through the evaluator gives the generic arithmetic
(`montMul`, `montSquare`, `modAdd`, `modSub`, `modSelect`) applied to the
operands. An equality of that kind would hold vacuously if the right-hand side
were, say, always `none` or a constant, so each right-hand side is evaluated
here on operands of the P-256 section of Tests/FiatKAT.lean and compared with
the limbs Go itself produced for those operands (the generator calls the real
`crypto/internal/fips140/nistec/fiat` code; see the header of that file).

Distinct calls take the operand pair of a FiatKAT vector and its expected
limbs. Aliased calls (`e.Mul(e, e)`, `e.Add(e, t)`, ...) take the same
operands, because Go's answer for an aliased call is the answer for the
distinct call on the same values (that is the theorem). For `Mul` and `Add`
FiatKAT also has aliased vectors, which are repeated here as they stand. For
`Select`, `v.Select(a, b, c)` is `modSelect c b a`: `a` for `c = 1` and `b` for
`c = 0`, and both conditions are checked. -/

open Go.Arith Tests.FiatKAT

namespace Tests.P256Gate

/-- The P-256 prime, as in the gate theorems, with its limb count written as 4
    so that `=` on the results is decidable. -/
abbrev P : Vector UInt64 4 := Go.Arith.Curves.p256.p

/-! ## Distinct calls -/

-- Mul: e.Mul(operand 5, operand 6), (operand 6, operand 7), (operand 3, operand 4).
#guard montMul P 1 p256Op5 p256Op6
  = #v[0x8fd857e700b6feee, 0xf3faa13cf327c597, 0xfbaa4006ec8ad5a2, 0xe07528c6ea017649]
#guard montMul P 1 p256Op6 p256Op7
  = #v[0x7ee918ed011a2507, 0xd22a91672f1b2fe0, 0xc8bb558ba2178f2d, 0x593ef74a91370fd9]
#guard montMul P 1 p256Op3 p256Op4
  = #v[0xffffffffffffedcb, 0xffffffff, 0x0, 0xffffffff00000001]

-- Square: operand 5, operand 6, operand 7.
#guard montSquare P 1 p256Op5
  = #v[0x2a89e4b7b025732, 0x18f5c508f65108e0, 0xf3e2471f2d415e36, 0xab728c31811dd39a]
#guard montSquare P 1 p256Op6
  = #v[0x1a1c87d6ba0a9bba, 0xd4dd1a821202b4df, 0x14efbfb654c3cbed, 0xb246ef27edb2e9a8]
#guard montSquare P 1 p256Op7
  = #v[0x35c2c1573b911f9c, 0xe6184b5136ccd063, 0xdb07cf48487e995f, 0x683eb72c9245eb66]

-- Add: (operand 5, operand 6), (operand 6, operand 7), (operand 7, operand 5).
#guard modAdd P p256Op5 p256Op6
  = #v[0x574bdd9417857bf0, 0x372eaba8e860a1a1, 0x89674e436d349fd9, 0xd03c77cef7e9262c]
#guard modAdd P p256Op6 p256Op7
  = #v[0x1cebcf3deee7df9c, 0xf939489fdec9e6cd, 0x2ab40f92d86f2275, 0x49c3922845ba7d89]
#guard modAdd P p256Op7 p256Op5
  = #v[0x92d936a3a388a612, 0x6c7561632bbe4b94, 0xdb7b43a359483e98, 0x63290edef41ad0d0]

-- Sub: (operand 5, operand 6), (operand 6, operand 7), (operand 7, operand 5).
#guard modSub P p256Op5 p256Op6
  = #v[0x75ed6765b4a0c676, 0x733c18c34cf464c7, 0xb0c7341080d91c22, 0x19657cb6ae605347]
#guard modSub P p256Op6 p256Op7
  = #v[0xc472a6f073fcd5de, 0xcab94a45bca2560c, 0xadec0aa013ec6140, 0x6d1368f003ce555b]
#guard modSub P p256Op7 p256Op5
  = #v[0xc59ff1a9d76263ab, 0xc20a9cf7f669452b, 0xa14cc14f6b3a829c, 0x79871a584dd1575d]

-- Select: `v.Select(a, b, c)` is `modSelect c b a`.
-- Select(operand 4, operand 5, 0) is operand 5; Select(operand 5, operand 6, 1) is operand 5.
#guard modSelect (0 : Int64).toUInt64 p256Op5 p256Op4
  = #v[0x669ca27ce6132133, 0xd53562361aaa8334, 0x1d174129f706ddfd, 0x74d0fa42d324bcba]
#guard modSelect (1 : Int64).toUInt64 p256Op6 p256Op5
  = #v[0x669ca27ce6132133, 0xd53562361aaa8334, 0x1d174129f706ddfd, 0x74d0fa42d324bcba]
-- Select(operand 6, operand 7, 0) is operand 7; Select(operand 7, operand 0, 1) is operand 7.
#guard modSelect (0 : Int64).toUInt64 p256Op7 p256Op6
  = #v[0x2c3c9426bd7584de, 0x973fff2e1113c860, 0xbe6402796241609a, 0xee58149b20f61417]
#guard modSelect (1 : Int64).toUInt64 p256Op0 p256Op7
  = #v[0x2c3c9426bd7584de, 0x973fff2e1113c860, 0xbe6402796241609a, 0xee58149b20f61417]

/-! ## Aliased calls -/

-- Mul, the FiatKAT aliased vectors: e.Mul(e, e) for e = operand 2 and operand 4.
#guard montMul P 1 p256Op2 p256Op2
  = #v[0x1, 0xffffffff00000000, 0xffffffffffffffff, 0xfffffffe]
#guard montMul P 1 p256Op4 p256Op4
  = #v[0x3e20fb0014b5a8f, 0x14b5a90fd694ae0, 0xfc1df0500296b520, 0xfeb4a56f03e20fb0]

-- Add, the FiatKAT aliased vectors: e.Add(e, t) for (operand 2, operand 4), (operand 6, operand 3).
#guard modAdd P p256Op2 p256Op4
  = #v[0xffffffffffffedca, 0x1ffffffff, 0x0, 0xfffffffe00000002]
#guard modAdd P p256Op6 p256Op3
  = #v[0xf0af3b1731725abe, 0x61f94971cdb61e6c, 0x6c500d19762dc1db, 0x5b6b7d8d24c46971]

-- Square: e.Square(e) for e = operand 5 and operand 7 (the distinct vectors on the same value).
#guard montSquare P 1 p256Op5
  = #v[0x2a89e4b7b025732, 0x18f5c508f65108e0, 0xf3e2471f2d415e36, 0xab728c31811dd39a]
#guard montSquare P 1 p256Op7
  = #v[0x35c2c1573b911f9c, 0xe6184b5136ccd063, 0xdb07cf48487e995f, 0x683eb72c9245eb66]

-- Sub: e.Sub(e, t) for (operand 5, operand 6) and (operand 6, operand 7).
#guard modSub P p256Op5 p256Op6
  = #v[0x75ed6765b4a0c676, 0x733c18c34cf464c7, 0xb0c7341080d91c22, 0x19657cb6ae605347]
#guard modSub P p256Op6 p256Op7
  = #v[0xc472a6f073fcd5de, 0xcab94a45bca2560c, 0xadec0aa013ec6140, 0x6d1368f003ce555b]

-- Select: v.Select(v, b, c), both conditions. `v = a`, so the result is `modSelect c b v`.
-- v = operand 4, b = operand 5, c = 0 gives b; v = operand 5, b = operand 6, c = 1 gives v.
#guard modSelect (0 : Int64).toUInt64 p256Op5 p256Op4
  = #v[0x669ca27ce6132133, 0xd53562361aaa8334, 0x1d174129f706ddfd, 0x74d0fa42d324bcba]
#guard modSelect (1 : Int64).toUInt64 p256Op6 p256Op5
  = #v[0x669ca27ce6132133, 0xd53562361aaa8334, 0x1d174129f706ddfd, 0x74d0fa42d324bcba]

end Tests.P256Gate
