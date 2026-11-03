import GoFips140Lean.Gate.P256Points

/-! # The nistec point formulas on concrete points

  1. The specification against Go: Algorithms 4, 6 and 5 of eprint 2015/1060
     at P-256 (`rcbAdd`, `rcbDouble`, `rcbAddMixed`), applied to the decoded
     inputs of known-answer vectors from Tests/NistecKAT.lean, give the
     decoded outputs Go computed. The vectors are P256Point.Add/6
     (3·G + G), P256Point.Double/1 (2·G) and P256Point.AddAffine/1
     (2·G + affine G, infinity 0), with P256Point.Negate/2 for `Negate`.
     Each point is checked to be the value the harness builds from the
     vector's limbs (`nPoint`), and the run to give the vector's output.
  2. A `Select` condition, `Negate` condition or `AddAffine` infinity flag
     outside {0, 1} is not a choice: with 2 the result is neither of the
     two outcomes, which is why the theorems assume 0 or 1.
  3. An input coordinate equal to p is not below p, so it does not satisfy
     the decoded theorems' hypothesis; it decodes to the same element as 0. -/

namespace Tests.NistecFormulas

open Go Go.Arith Go.Spec Go.Gate.P256Points Go.Phase1.NistecFiat

/-- The generator, z one. -/
def G : MPoint 4 :=
  ⟨#v[8784043285714375740, 8483257759279461889, 8789745728267363600, 1770019616739251654],
   #v[15992936863339206154, 10037038012062884956, 15197544864945402661, 9615747158586711429],
   #v[1, 18446744069414584320, 18446744073709551615, 4294967294]⟩

/-- 2·G as `Double(G)` leaves it. -/
def G2 : MPoint 4 :=
  ⟨#v[10634854829044225757, 351552716085025155, 10645315080955407736, 3609262091244858135],
   #v[15760741698986874125, 14936374388219697827, 15751360096993017895, 18012233706239762398],
   #v[1993877568177495041, 10345888787846536528, 7746511691117935375, 14517043990409914413]⟩

/-- 3·G as `Add(2·G, G)` leaves it. -/
def G3 : MPoint 4 :=
  ⟨#v[14122549297570634151, 16934610359517083771, 5724511325497097418, 8983432969107448705],
   #v[2687429970334080245, 16525396802810050288, 7602596488871585854, 4813919589149203084],
   #v[7680395813780804519, 6687709583048023590, 18086445169104142027, 9637814708330203929]⟩

/-- 3·G + G as `Add` leaves it (P256Point.Add/6). -/
def G3pG : MPoint 4 :=
  ⟨#v[14785108459960679090, 3838023279095023581, 3555615526157830307, 5177066488380472871],
   #v[18218186719108038403, 16281556341699656105, 1524227924561461191, 4148060517641909597],
   #v[2858290374115363433, 8942772026334130620, 3034451298319885113, 8447866036736640940]⟩

/-- -G: G with y replaced by 0 - y. -/
def NegG : MPoint 4 :=
  ⟨G.x,
   #v[2453807210370345461, 8409706065941633955, 3249199208764148954, 8830996910827872891],
   G.z⟩

/-- The zero receiver. -/
def Z : MPoint 4 := ⟨#v[0, 0, 0, 0], #v[0, 0, 0, 0], #v[0, 0, 0, 0]⟩

/-- G as a `p256AffinePoint`. -/
def aG : MAffine 4 := ⟨G.x, G.y⟩

-- The points are the values the known-answer harness builds from the limbs.
#guard ptP G == Phase1.Nistec.nPoint [[8784043285714375740, 8483257759279461889, 8789745728267363600, 1770019616739251654], [15992936863339206154, 10037038012062884956, 15197544864945402661, 9615747158586711429], [1, 18446744069414584320, 18446744073709551615, 4294967294]]
#guard ptP G3pG == Phase1.Nistec.nPoint [[14785108459960679090, 3838023279095023581, 3555615526157830307, 5177066488380472871], [18218186719108038403, 16281556341699656105, 1524227924561461191, 4148060517641909597], [2858290374115363433, 8942772026334130620, 3034451298319885113, 8447866036736640940]]
#guard affA aG == Phase1.Nistec.nAffine [[8784043285714375740, 8483257759279461889, 8789745728267363600, 1770019616739251654], [15992936863339206154, 10037038012062884956, 15197544864945402661, 9615747158586711429]]

-- Every input is below p, so it meets the theorems' hypotheses.
#guard [G, G2, G3].all fun P => val P.x < c256.p && val P.y < c256.p && val P.z < c256.p

/-! ## The decoded specification gives Go's outputs -/

-- P256Point.Add/6: 3·G + G.
#guard Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.Add"
  [ptP G2, ptP G3, ptP G] [0, 1, 2] [] == some [ptP G3pG, ptP G3, ptP G]
#guard rcbAdd c256.bF (c256.decP G3) (c256.decP G) == c256.decP G3pG

-- P256Point.Double/1: 2·G.
#guard Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.Double"
  [ptP Z, ptP G] [0, 1] [] == some [ptP G2, ptP G]
#guard rcbDouble c256.bF (c256.decP G) == c256.decP G2

-- P256Point.AddAffine/1: 2·G + affine G, infinity 0.
#guard Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.AddAffine"
  [ptP Z, ptP G2, affA aG] [0, 1, 2] [.i64 0] == some [ptP G3, ptP G2, affA aG]
#guard rcbAddMixed c256.bF (c256.decP G2) (c256.dec aG.x) (c256.dec aG.y) == c256.decP G3

-- P256Point.Negate/2: G with condition 1 is -G, whose decoded y is -y.
#guard Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.Negate"
  [ptP G] [0] [.i64 1] == some [ptP NegG]
#guard c256.decP NegG == ⟨(c256.decP G).x, -(c256.decP G).y, (c256.decP G).z⟩

-- The guards above are not satisfied by any formula: with a different b,
-- or with one operand changed (2·G for G), the specification no longer gives
-- Go's output for Add/6.
#guard rcbAdd (c256.bF + 1) (c256.decP G3) (c256.decP G) != c256.decP G3pG
#guard rcbAdd c256.bF (c256.decP G3) (c256.decP G2) != c256.decP G3pG
#guard rcbDouble (c256.bF + 1) (c256.decP G) != c256.decP G2

/-! ## A `Select` condition of 2 is not a choice -/

/-- The receiver after `Select` with condition `c`. -/
def selectRecv (c : Int64) : Option GoValue :=
  (Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.Select"
    [ptP Z, ptP G, ptP G2] [0, 1, 2] [.i64 c]).bind (·.head?)

#guard selectRecv 1 == some (ptP G)
#guard selectRecv 0 == some (ptP G2)
-- With 2 the run returns, and the receiver is neither operand.
#guard (selectRecv 2).isSome
#guard selectRecv 2 != some (ptP G)
#guard selectRecv 2 != some (ptP G2)

/-! ## `Negate` and `AddAffine` with a flag of 2

  Like `Select`, both use fiat's `Select` with the flag as its condition.
  With 2 the run returns but chooses nothing: fiat's mask on 2 mixes the
  operands' low bits. -/

/-- `p.Negate(2)` on G. -/
def negate2 : Option (List GoValue) :=
  Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.Negate" [ptP G] [0] [.i64 2]

#guard negate2.isSome
#guard negate2 != some [ptP G]
#guard negate2 != some [ptP NegG]
-- What the run leaves: x and z unchanged, and y with -y's limbs except
-- that each limb's low bit is y's.
#guard negate2 == some [ptP ⟨G.x,
  #v[2453807210370345460, 8409706065941633954, 3249199208764148955, 8830996910827872891], G.z⟩]

/-- `q.AddAffine(2·G, aG, 2)`. -/
def addAffine2 : Option (List GoValue) :=
  Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.AddAffine"
    [ptP Z, ptP G2, affA aG] [0, 1, 2] [.i64 2]

-- The run returns, and the receiver is neither `p1` (flag 1) nor
-- Algorithm 5's result (flag 0).
#guard addAffine2.isSome
#guard addAffine2 != some [ptP G2, ptP G2, affA aG]
#guard addAffine2 != some [ptP G3, ptP G2, affA aG]

/-! ## An input equal to p -/

/-- G with x replaced by p's limbs. -/
def Gp : MPoint 4 := ⟨Go.Arith.Curves.p256.p, G.y, G.z⟩

-- Its x is not below p, so `Gp` does not meet the hypothesis `c256.LtP`;
-- it decodes to the element 0, as the zero limbs do.
#guard !(val Gp.x < c256.p)
#guard c256.dec Gp.x == c256.dec c256.zeroLimbs

end Tests.NistecFormulas
