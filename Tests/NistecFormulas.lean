import GoFips140Lean.Gate.P256Points
import GoFips140Lean.Gate.P384Points
import GoFips140Lean.Gate.P224Points
import GoFips140Lean.Gate.P521Points
import GoFips140Lean.Gate.Group
import Tests.NistecFormulaKAT

/-! # The nistec point formulas on concrete points

  1. The specification against Go: Algorithms 4, 6 and 5 of eprint 2015/1060
     at P-256 (`rcbAdd`, `rcbDouble`, `rcbAddMixed`), applied to the decoded
     inputs of known-answer vectors from Tests/NistecKAT.lean, give the
     decoded outputs Go computed. The vectors are P256Point.Add/6
     (3·G + G), P256Point.Double/1 (2·G) and P256Point.AddAffine/1
     (2·G + affine G, infinity 0), with P256Point.Negate/2 for `Negate`.
     Each point is checked to be the value the harness builds from the
     vector's limbs (`nPoint`), and the run to give the vector's output.
     The same vectors then agree with affine addition: the inputs are on
     the curve and Go's decoded result has affine image `affAdd` of the
     inputs' (GoFips140Lean/Gate/Group.lean), some with Z ≠ 1.
  2. A `Select` condition, `Negate` condition or `AddAffine` infinity flag
     outside {0, 1} is not a choice: with 2 the result is neither of the
     two outcomes, which is why the theorems assume 0 or 1.
  3. An input coordinate equal to p is not below p, so it does not satisfy
     the decoded theorems' hypothesis; it decodes to the same element as 0.
  4. At the end of the file, every known answer: the decoded specification
     gives Go's output for all 110 of the 157 vectors whose function is in
     the design's table, P-521's included; and for every `Add` and
     `Double` vector whose inputs are on the curve, agreement with `affAdd`.
  5. Last, a `#check` of each P-521 point theorem that
     Tests/NistecFormulaKAT.lean names. -/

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

/-! ## Agreement with affine addition on these vectors

  The inputs decode to points on the curve, and the affine image of Go's
  decoded result is `affAdd` of the inputs' affine images, with `Fp.inv`
  evaluated: what `p256_add_aff`, `p256_double_aff` and `p256_addAffine_aff`
  (Gate/Group.lean) state of these calls. G2 and G3 have Z ≠ 1. -/

#guard [G, G2, G3].all fun P => decide (ProjOnCurve c256.bF (c256.decP P))
#guard decide (OnCurve c256.bF (c256.dec aG.x) (c256.dec aG.y))
#guard (c256.decP G).z == 1 && (c256.decP G2).z != 1 && (c256.decP G3).z != 1

-- P256Point.Add/6: 3·G + G, the first input with Z ≠ 1.
#guard decide (ProjOnCurve c256.bF (c256.decP G3pG))
#guard toAff (c256.decP G3pG) == affAdd c256.bF (toAff (c256.decP G3)) (toAff (c256.decP G))
-- P256Point.Double/1: 2·G, a result with Z ≠ 1.
#guard toAff (c256.decP G2) == affAdd c256.bF (toAff (c256.decP G)) (toAff (c256.decP G))
-- P256Point.AddAffine/1: 2·G + affine G, infinity 0, the projective input with Z ≠ 1.
#guard toAff (c256.decP G3) ==
  affAdd c256.bF (toAff (c256.decP G2)) (some (c256.dec aG.x, c256.dec aG.y))
-- 3·G is an affine point, not the identity, and is G + G + G however the
-- sums are bracketed.
#guard toAff (c256.decP G3) != none
#guard toAff (c256.decP G3) ==
  affAdd c256.bF (toAff (c256.decP G)) (affAdd c256.bF (toAff (c256.decP G)) (toAff (c256.decP G)))
-- With the wrong operand the affine sum is another point.
#guard toAff (c256.decP G3pG) != affAdd c256.bF (toAff (c256.decP G3)) (toAff (c256.decP G2))

-- AddAffine with infinity 1 leaves `p1` in the receiver, Algorithm 5 unused:
-- the `inf = 1` branch of `p256_addAffine_aff`.
#guard Phase1.Nistec.nCall Phase1.Nistec.p256Prog Phase1.Nistec.c256 "P256Point.AddAffine"
  [ptP Z, ptP G2, affA aG] [0, 1, 2] [.i64 1] == some [ptP G2, ptP G2, affA aG]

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

/-! # Every known answer: the decoded specification gives Go's output

  The 157 vectors of Tests/NistecKAT.lean, as Tests/NistecFormulaKAT.lean
  holds them (generated from that file by tools/gen-formula-kat.py). For
  each vector whose function is in the design's table (`Add`, `Double` and
  `Select` of the four curves, and P-256's `Negate`, `Projective` and
  `AddAffine`: 110 vectors), the check reads the operands and Go's answer as
  points, decodes them out of the Montgomery domain, and requires what the
  point theorems state of that call:
  - the inputs are below p and the condition or flag is 0 or 1 (the
    theorems' hypotheses), so the vector is one the theorems speak of;
  - the receiver Go left is below p, and decodes to the specification on the
    decoded inputs (Algorithm 4, 6 or 5, the chosen operand, y negated, or
    z one);
  - every other operand is left as it was.
  The receiver and the operands are found through the vector's pointer
  arguments, so the aliased calls (`q.Add(q, q)`, `q.Select(q, b, 0)`,
  `q.AddAffine(q, a, 1)`, …) are read as Go made them.

  P-521's 24 vectors are included. 20 of them are calls that the point
  theorems of GoFips140Lean/Gate/P521Points.lean state; Tests/NistecFormulaKAT.lean
  names the theorem before each P-521 vector, or says that none states it.

  The other 47 vectors (`NewPNNNPoint`, `Set`, `Polynomial`, `Sqrt` and
  `p256AffinePoint.Negate`) call functions outside the table and are only
  counted. tools/formula-mutations.sh runs this section, copied into a
  scratch file, against planted bugs in the specification, in `c256`'s b
  and in the `Select` clause. -/

namespace Tests.NistecFormulas.Agree

open Go Go.Arith Go.Spec Go.Phase1.NistecFiat Tests.NistecFormulaKAT

/-- The point an operand value holds, at `n` limbs. -/
def point? (n : Nat) : GoValue → Option (MPoint n)
  | .strct [("x", x), ("y", y), ("z", z)] => do
      return ⟨← limbsOf? n x, ← limbsOf? n y, ← limbsOf? n z⟩
  | _ => none

/-- The affine point an operand value holds, at `n` limbs. -/
def affine? (n : Nat) : GoValue → Option (MAffine n)
  | .strct [("x", x), ("y", y)] => do return ⟨← limbsOf? n x, ← limbsOf? n y⟩
  | _ => none

/-- The curve of a function of the linked programs, from its name. -/
def curveOf (f : String) : Option Curve :=
  if f.startsWith "P224Point." then some c224
  else if f.startsWith "P256Point." || f.startsWith "p256AffinePoint." then some c256
  else if f.startsWith "P384Point." then some c384
  else if f.startsWith "P521Point." then some c521
  else none

/-- The functions of the design's table. -/
def table : List String :=
  ["P224Point.Add", "P224Point.Double", "P224Point.Select",
   "P256Point.Add", "P256Point.Double", "P256Point.Select",
   "P256Point.Negate", "P256Point.AddAffine", "p256AffinePoint.Projective",
   "P384Point.Add", "P384Point.Double", "P384Point.Select",
   "P521Point.Add", "P521Point.Double", "P521Point.Select"]

/-- Every coordinate below p, as a `Bool`. -/
def ltP (c : Curve) (P : MPoint c.limbs) : Bool := val P.x < c.p && val P.y < c.p && val P.z < c.p

/-- Both coordinates below p, as a `Bool`. -/
def ltA (c : Curve) (A : MAffine c.limbs) : Bool := val A.x < c.p && val A.y < c.p

/-- Every operand but the receiver `r` is left as it was. -/
def kept (ops outs : List GoValue) (r : Nat) : Bool :=
  ops.length == outs.length && (List.range ops.length).all fun i => i == r || ops[i]? == outs[i]?

/-- A vector of `nCall`: the check above, or `none` if a value is not of the
    expected shape (which counts as a failure). -/
def agreeCall (f : String) (ops : List GoValue) (refs : List Nat) (extra outs : List GoValue) :
    Option Bool := do
  let c ← curveOf f
  let pt (i : Nat) : Option (MPoint c.limbs) := do point? c.limbs (← ops[i]?)
  let res (i : Nat) : Option (MPoint c.limbs) := do point? c.limbs (← outs[i]?)
  match (f.splitOn ".").getLastD "", refs, extra with
  | "Add", [r, a, b], [] =>
    let P1 ← pt a; let P2 ← pt b; let R ← res r
    return kept ops outs r && ltP c P1 && ltP c P2 && ltP c R &&
      c.decP R == rcbAdd c.bF (c.decP P1) (c.decP P2)
  | "Double", [r, a], [] =>
    let P ← pt a; let R ← res r
    return kept ops outs r && ltP c P && ltP c R && c.decP R == rcbDouble c.bF (c.decP P)
  | "Select", [r, a, b], [.i64 k] =>
    let P1 ← pt a; let P2 ← pt b; let R ← res r
    return kept ops outs r && (k == 0 || k == 1) && ltP c P1 && ltP c P2 && ltP c R &&
      c.decP R == if k == 1 then c.decP P1 else c.decP P2
  | "Negate", [r], [.i64 k] =>
    let P ← pt r; let R ← res r
    return kept ops outs r && (k == 0 || k == 1) && ltP c P && ltP c R &&
      c.decP R == if k == 1 then ⟨(c.decP P).x, -(c.decP P).y, (c.decP P).z⟩ else c.decP P
  | "AddAffine", [r, a, b], [.i64 k] =>
    let P1 ← pt a; let A ← affine? c.limbs (← ops[b]?); let R ← res r
    return kept ops outs r && (k == 0 || k == 1) && ltP c P1 && ltA c A && ltP c R &&
      c.decP R == if k == 1 then c.decP P1
        else rcbAddMixed c.bF (c.decP P1) (c.dec A.x) (c.dec A.y)
  | _, _, _ => none

/-- A vector of `nFresh` (`Projective`): the new point is (x, y, 1), and the
    operand is left as it was. -/
def agreeFresh (f : String) (ops : List GoValue) (refs : List Nat) (extra : List GoValue)
    (v : GoValue) (outs : List GoValue) : Option Bool := do
  let c ← curveOf f
  match (f.splitOn ".").getLastD "", ops, refs, extra with
  | "Projective", [a], [0], [] =>
    let A ← affine? c.limbs a; let R ← point? c.limbs v
    return outs == ops && ltA c A && ltP c R &&
      c.decP R == (⟨c.dec A.x, c.dec A.y, 1⟩ : Proj c.p)
  | _, _, _, _ => none

/-- Whether the decoded specification gives Go's output for a vector. -/
def agrees : Vec → Bool
  | .call _ f ops refs extra outs => (agreeCall f ops refs extra outs).getD false
  | .fresh _ f ops refs extra v outs => (agreeFresh f ops refs extra v outs).getD false
  | _ => false

/-- The vectors whose function is in the table. -/
def inTable : List Vec := vectors.filter (table.contains ·.fn)

/-- The ids of the vectors in the table for which the decoded specification
    is not Go's output. -/
def disagreements : List String := (inTable.filter (!agrees ·)).map Vec.id

-- All 157 vectors, 110 of them in the table, 24 of those P-521's.
#guard vectors.length == 157
#guard inTable.length == 110
#guard (inTable.filter (·.fn.startsWith "P521")).length == 24
-- Every function of the table has vectors, and the rest are these five kinds.
#guard table.all fun f => inTable.any (·.fn == f)
#guard ((vectors.filter (!table.contains ·.fn)).map Vec.fn).eraseDups ==
  ["NewP224Point", "P224Point.Set", "p224Polynomial",
   "NewP256Point", "P256Point.Set", "p256Polynomial", "p256AffinePoint.Negate", "p256Sqrt",
   "NewP384Point", "P384Point.Set", "p384Polynomial", "p384Sqrt",
   "NewP521Point", "P521Point.Set", "p521Polynomial", "p521Sqrt"]

-- The decoded specification gives Go's output for every one of the 110.
#guard disagreements == []

end Tests.NistecFormulas.Agree

/-! ## Agreement with affine addition on every `Add` and `Double` vector

  For each `Add` and `Double` vector, the check reads the operands and Go's
  receiver as points and decodes them; when the inputs are on the curve
  (`ProjOnCurve`, which admits (0 : Y : 0) with Y ≠ 0), Go's decoded
  receiver is on the curve and its affine image is `affAdd` of the inputs'
  affine images, with `Fp.inv` evaluated. That is what the corollaries of
  GoFips140Lean/Gate/Group.lean (`pNNN_add_aff`, `pNNN_double_aff`) state of
  these calls. The P-256 and P-521 vectors are the ones the design names;
  P-224's and P-384's are checked the same way. This sits outside the
  section `Tests.NistecFormulas.Agree`, which tools/formula-mutations.sh
  copies on its own. -/

namespace Tests.NistecFormulas.AffineLaw

open Go Go.Arith Go.Spec Tests.NistecFormulaKAT Tests.NistecFormulas.Agree

/-- For an `Add` or `Double` vector: whether its inputs are on the curve,
    whether one of them has Z ∉ {0, 1}, and whether Go's receiver is on the
    curve with affine image `affAdd` of the inputs' affine images. `none`
    if a value is not of the expected shape. With `wrong`, the first input
    stands in for Go's receiver (to show the check can fail). -/
def affCall (wrong : Bool) (f : String) (ops : List GoValue) (refs : List Nat)
    (extra outs : List GoValue) : Option (Bool × Bool × Bool) := do
  let c ← curveOf f
  let pt (i : Nat) : Option (MPoint c.limbs) := do point? c.limbs (← ops[i]?)
  let res (i : Nat) : Option (MPoint c.limbs) := do point? c.limbs (← outs[i]?)
  let on (P : MPoint c.limbs) : Bool := decide (ProjOnCurve c.bF (c.decP P))
  let zOther (P : MPoint c.limbs) : Bool := (c.decP P).z != 0 && (c.decP P).z != 1
  match (f.splitOn ".").getLastD "", refs, extra with
  | "Add", [r, a, b], [] =>
    let P1 ← pt a; let P2 ← pt b; let R ← if wrong then pt a else res r
    return (on P1 && on P2, zOther P1 || zOther P2,
      on R && toAff (c.decP R) == affAdd c.bF (toAff (c.decP P1)) (toAff (c.decP P2)))
  | "Double", [r, a], [] =>
    let P ← pt a; let R ← if wrong then pt a else res r
    return (on P, zOther P,
      on R && toAff (c.decP R) == affAdd c.bF (toAff (c.decP P)) (toAff (c.decP P)))
  | _, _, _ => none

/-- The `Add` and `Double` vectors of a curve, by the prefix of their
    function names. -/
def addDouble (pre : String) : List Vec :=
  vectors.filter fun v => v.fn == pre ++ "Add" || v.fn == pre ++ "Double"

/-- The check of `affCall` on a vector, `none` for a vector of another kind. -/
def affOf' (wrong : Bool) : Vec → Option (Bool × Bool × Bool)
  | .call _ f ops refs extra outs => affCall wrong f ops refs extra outs
  | _ => none

/-- The check of `affCall` on a vector, with Go's receiver. -/
def affOf : Vec → Option (Bool × Bool × Bool) := affOf' false

/-- Counts for a curve: vectors, vectors read, inputs on the curve, of those
    with an input whose Z ∉ {0, 1}, and of those agreeing with `affAdd`. -/
def affCounts (pre : String) : Nat × Nat × Nat × Nat × Nat :=
  let rs := (addDouble pre).filterMap affOf
  let on := rs.filter (·.1)
  ((addDouble pre).length, rs.length, on.length, (on.filter (·.2.1)).length,
    (on.filter (·.2.2)).length)

-- Each curve has 17 `Add` and `Double` vectors (P256Point.Add/1–10 and
-- Double/1–7, and the same for the others); every one is read, has its
-- inputs on the curve (the point at infinity (0 : 1 : 0) among them), and
-- agrees with `affAdd`. In 8 of them an input has Z ∉ {0, 1}.
#guard affCounts "P256Point." == (17, 17, 17, 8, 17)
#guard affCounts "P521Point." == (17, 17, 17, 8, 17)
#guard affCounts "P224Point." == (17, 17, 17, 8, 17)
#guard affCounts "P384Point." == (17, 17, 17, 8, 17)

-- The check is not met by any receiver: with Go's receiver replaced by the
-- first input, it holds only where the sum is that input: G + ∞, ∞ + ∞ and
-- 2·∞ (Add/2, Add/3, Double/2).
#guard ((addDouble "P256Point.").filter fun v => (affOf' true v).any (·.2.2)).map Vec.id ==
  ["P256Point.Add/2", "P256Point.Add/3", "P256Point.Double/2"]
#guard ((addDouble "P521Point.").filter fun v => (affOf' true v).any (·.2.2)).map Vec.id ==
  ["P521Point.Add/2", "P521Point.Add/3", "P521Point.Double/2"]

end Tests.NistecFormulas.AffineLaw

/-! ## The P-521 theorems the vectors name

  Tests/NistecFormulaKAT.lean names, in a comment before 20 of the 24 P-521
  vectors, the theorem of GoFips140Lean/Gate/P521Points.lean that states its
  call. Those 20 comments name the eight theorems below. Each `#check` fails
  if its theorem is renamed or removed, and tools/gen-formula-kat.py fails
  unless the names its comments use are exactly the names checked here. -/

#check @Go.Gate.P521Points.add_correct
#check @Go.Gate.P521Points.add_alias
#check @Go.Gate.P521Points.add_alias_left
#check @Go.Gate.P521Points.add_alias_right
#check @Go.Gate.P521Points.double_correct
#check @Go.Gate.P521Points.double_alias
#check @Go.Gate.P521Points.select_correct
#check @Go.Gate.P521Points.select_alias
