import GoFips140Lean.Gate.P256Points
import GoFips140Lean.Gate.P384Points
import GoFips140Lean.Gate.P224Points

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

/-! # P-384 and P-224

  The same three checks for the curves whose points hold pointers, with the
  vectors P384Point.Add/6 and P224Point.Add/6 (3·G + G) and
  P384Point.Double/1 and P224Point.Double/1 (2·G) of Tests/NistecKAT.lean.
  Each point is checked against the value the harness builds from the
  vector's limbs (`nPoint`), and each run, through the harness's pointer
  layout, against the vector's output. -/

namespace Tests.NistecFormulas.P384

open Go Go.Arith Go.Spec

/-- A P-384 point as the harness's operand value. -/
abbrev pt (P : MPoint 6) : GoValue := Go.Gate.PointRun.ptP P

/-- The generator, z one. -/
def G : MPoint 6 :=
  ⟨#v[4454189113653900584, 2369870743683386936, 9771750146904378734, 7229551204834152191, 9308930686126579243, 5564951339003155731],
   #v[2523209505731486974, 11655219901025790380, 10064955099576512592, 14322381509056856025, 15960759442596276288, 3132442392059561449],
   #v[18446744069414584321, 4294967295, 1, 0, 0, 0]⟩

/-- 2·G as `Double(G)` leaves it. -/
def G2 : MPoint 6 :=
  ⟨#v[11047024039828759948, 12656096397520358150, 17698110439319315394, 14002159992570252333, 8846712357746357099, 5396651299337185545],
   #v[15678769880326740448, 408905045493674612, 7745990363376232150, 17668477669709631535, 1949881694200660802, 5327622444736464936],
   #v[11309760235837188258, 8965573767459763684, 3200935687869859094, 4615104551267911519, 5948248623156717468, 6957863650892192726]⟩

/-- 3·G as `Add(2·G, G)` leaves it. -/
def G3 : MPoint 6 :=
  ⟨#v[3961758423941342111, 8970137510863797506, 8395471940524943113, 17636474652553785407, 11268218071750764333, 5748938770156520369],
   #v[12176229890445169686, 8283208116004449431, 16651707061811499010, 14316504329950960702, 11912608290326428873, 657006286597646190],
   #v[17193610729018688559, 17439279111904320867, 9087458323380489702, 17782490662619265731, 2790370682632281535, 17750094483579430093]⟩

/-- 3·G + G as `Add` leaves it (P384Point.Add/6). -/
def G3pG : MPoint 6 :=
  ⟨#v[991512682941289568, 11532075954550811886, 13945363206339712691, 2501247438505774101, 15353927960313000137, 16936200358212773559],
   #v[15338883948471839347, 15049927912166741971, 14953881487707516480, 11933357830028645619, 5446183018782938456, 1369654970212854613],
   #v[5014019021366588423, 17019442794405268042, 10565331790671847454, 11097125998610660049, 12653175850439004016, 3416613716534834159]⟩

/-- The zero receiver. -/
def Z : MPoint 6 := ⟨#v[0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0]⟩

-- The points are the values the known-answer harness builds from the limbs.
#guard pt G == Phase1.Nistec.nPoint [[4454189113653900584, 2369870743683386936, 9771750146904378734, 7229551204834152191, 9308930686126579243, 5564951339003155731], [2523209505731486974, 11655219901025790380, 10064955099576512592, 14322381509056856025, 15960759442596276288, 3132442392059561449], [18446744069414584321, 4294967295, 1, 0, 0, 0]]
#guard pt G3pG == Phase1.Nistec.nPoint [[991512682941289568, 11532075954550811886, 13945363206339712691, 2501247438505774101, 15353927960313000137, 16936200358212773559], [15338883948471839347, 15049927912166741971, 14953881487707516480, 11933357830028645619, 5446183018782938456, 1369654970212854613], [5014019021366588423, 17019442794405268042, 10565331790671847454, 11097125998610660049, 12653175850439004016, 3416613716534834159]]

-- Every input is below p, so it meets the theorems' hypotheses.
#guard [G, G2, G3].all fun P => val P.x < c384.p && val P.y < c384.p && val P.z < c384.p

-- P384Point.Add/6: 3·G + G.
#guard Phase1.Nistec.nCall Phase1.Nistec.p384Prog Phase1.Nistec.c384 "P384Point.Add"
  [pt G2, pt G3, pt G] [0, 1, 2] [] == some [pt G3pG, pt G3, pt G]
#guard rcbAdd c384.bF (c384.decP G3) (c384.decP G) == c384.decP G3pG

-- P384Point.Double/1: 2·G.
#guard Phase1.Nistec.nCall Phase1.Nistec.p384Prog Phase1.Nistec.c384 "P384Point.Double"
  [pt Z, pt G] [0, 1] [] == some [pt G2, pt G]
#guard rcbDouble c384.bF (c384.decP G) == c384.decP G2

-- The specification is not met trivially: a different b, or one operand
-- changed, no longer gives Go's output.
#guard rcbAdd (c384.bF + 1) (c384.decP G3) (c384.decP G) != c384.decP G3pG
#guard rcbAdd c384.bF (c384.decP G3) (c384.decP G2) != c384.decP G3pG
#guard rcbDouble (c384.bF + 1) (c384.decP G) != c384.decP G2

/-- The receiver after `Select` with condition `c`. -/
def selectRecv (c : Int64) : Option GoValue :=
  (Phase1.Nistec.nCall Phase1.Nistec.p384Prog Phase1.Nistec.c384 "P384Point.Select"
    [pt Z, pt G, pt G2] [0, 1, 2] [.i64 c]).bind (·.head?)

#guard selectRecv 1 == some (pt G)
#guard selectRecv 0 == some (pt G2)
-- With 2 the run returns, and the receiver is neither operand.
#guard (selectRecv 2).isSome
#guard selectRecv 2 != some (pt G)
#guard selectRecv 2 != some (pt G2)

/-- G with x replaced by p's limbs. -/
def Gp : MPoint 6 := ⟨Go.Arith.Curves.p384.p, G.y, G.z⟩

-- Its x is not below p, so `Gp` does not meet `c384.LtP`; it decodes to 0.
#guard !(val Gp.x < c384.p)
#guard c384.dec Gp.x == c384.dec c384.zeroLimbs

end Tests.NistecFormulas.P384

namespace Tests.NistecFormulas.P224

open Go Go.Arith Go.Spec

/-- A P-224 point as the harness's operand value. -/
abbrev pt (P : MPoint 4) : GoValue := Go.Gate.PointRun.ptP P

/-- The generator, z one. -/
def G : MPoint 4 :=
  ⟨#v[13587450400768412394, 9594240840978972586, 7913862054659484677, 2719702624],
   #v[3376751829566352872, 17928099126100318827, 12585807984843548792, 1632077553],
   #v[18446744069414584320, 18446744073709551615, 0, 0]⟩

/-- 2·G as `Double(G)` leaves it. -/
def G2 : MPoint 4 :=
  ⟨#v[15748425405530505402, 14713634293126627068, 2182299946100697470, 495215858],
   #v[6675049006315602856, 17971858441412842347, 3702435803582122617, 2122054284],
   #v[5061604306427306629, 1078280596727933971, 18042948935310107061, 2878589472]⟩

/-- 3·G as `Add(2·G, G)` leaves it. -/
def G3 : MPoint 4 :=
  ⟨#v[9395810189666912182, 17428150026371299556, 9353032436176885104, 72619774],
   #v[318820882271910394, 12975825574148795559, 11267669910332817173, 1441842484],
   #v[7269125513629260604, 11232787340225021499, 5356944720342529470, 1823133123]⟩

/-- 3·G + G as `Add` leaves it (P224Point.Add/6). -/
def G3pG : MPoint 4 :=
  ⟨#v[1639217020343301447, 4650461817935567278, 14022612007940338020, 2184650738],
   #v[421089255172428136, 14449139206160688689, 3708674514751512682, 862113996],
   #v[7810334357578244457, 7544883159511396545, 8862436513104639141, 776920210]⟩

/-- The zero receiver. -/
def Z : MPoint 4 := ⟨#v[0, 0, 0, 0], #v[0, 0, 0, 0], #v[0, 0, 0, 0]⟩

-- The points are the values the known-answer harness builds from the limbs.
#guard pt G == Phase1.Nistec.nPoint [[13587450400768412394, 9594240840978972586, 7913862054659484677, 2719702624], [3376751829566352872, 17928099126100318827, 12585807984843548792, 1632077553], [18446744069414584320, 18446744073709551615, 0, 0]]
#guard pt G3pG == Phase1.Nistec.nPoint [[1639217020343301447, 4650461817935567278, 14022612007940338020, 2184650738], [421089255172428136, 14449139206160688689, 3708674514751512682, 862113996], [7810334357578244457, 7544883159511396545, 8862436513104639141, 776920210]]

-- Every input is below p, so it meets the theorems' hypotheses.
#guard [G, G2, G3].all fun P => val P.x < c224.p && val P.y < c224.p && val P.z < c224.p

-- P224Point.Add/6: 3·G + G.
#guard Phase1.Nistec.nCall Phase1.Nistec.p224Prog Phase1.Nistec.c224 "P224Point.Add"
  [pt G2, pt G3, pt G] [0, 1, 2] [] == some [pt G3pG, pt G3, pt G]
#guard rcbAdd c224.bF (c224.decP G3) (c224.decP G) == c224.decP G3pG

-- P224Point.Double/1: 2·G.
#guard Phase1.Nistec.nCall Phase1.Nistec.p224Prog Phase1.Nistec.c224 "P224Point.Double"
  [pt Z, pt G] [0, 1] [] == some [pt G2, pt G]
#guard rcbDouble c224.bF (c224.decP G) == c224.decP G2

-- The specification is not met trivially: a different b, or one operand
-- changed, no longer gives Go's output.
#guard rcbAdd (c224.bF + 1) (c224.decP G3) (c224.decP G) != c224.decP G3pG
#guard rcbAdd c224.bF (c224.decP G3) (c224.decP G2) != c224.decP G3pG
#guard rcbDouble (c224.bF + 1) (c224.decP G) != c224.decP G2

/-- The receiver after `Select` with condition `c`. -/
def selectRecv (c : Int64) : Option GoValue :=
  (Phase1.Nistec.nCall Phase1.Nistec.p224Prog Phase1.Nistec.c224 "P224Point.Select"
    [pt Z, pt G, pt G2] [0, 1, 2] [.i64 c]).bind (·.head?)

#guard selectRecv 1 == some (pt G)
#guard selectRecv 0 == some (pt G2)
-- With 2 the run returns, and the receiver is neither operand.
#guard (selectRecv 2).isSome
#guard selectRecv 2 != some (pt G)
#guard selectRecv 2 != some (pt G2)

/-- G with x replaced by p's limbs. -/
def Gp : MPoint 4 := ⟨Go.Arith.Curves.p224.p, G.y, G.z⟩

-- Its x is not below p, so `Gp` does not meet `c224.LtP`; it decodes to 0.
#guard !(val Gp.x < c224.p)
#guard c224.dec Gp.x == c224.dec c224.zeroLimbs

end Tests.NistecFormulas.P224
