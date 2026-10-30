import GoFips140Lean.Arith.Curves

/-! Known-answer checks for the four curve instances.

For each curve the operands are `0`, `1`, `p - 1`, and the value with every
limb `0x8000000000000000` reduced mod `p`. `montMul`, `modAdd` and `modSub`
are compared with the number formulas on every ordered pair. `R⁻¹ mod p` is an
explicit literal whose inverse property is checked alongside it. `2 (p - 1)`
exceeds `R` for P-256 and P-384, so `p - 1` operands exercise the carry out of
the top limb in `modAdd`; for P-224 and P-521 `2p` stays below `R`, so the
final reduction is exercised without a carry out. -/

open Go.Arith Go.Arith.Curves

/-- The `n`-limb vector for `x`, least significant limb first. -/
def toV (n x : Nat) : Vector UInt64 n :=
  Vector.ofFn fun i => UInt64.ofNat (x / 2 ^ (64 * i.val) % 2 ^ 64)

#guard val (toV 4 0x0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef)
  = 0x0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef

/-! ## p224 -/

namespace Tp224

def P : Nat := 26959946667150639794667015087019630673557916260026308143510066298881
def R : Nat := 2 ^ 256
/-- `R⁻¹ mod p`. -/
def rinv : Nat := 6277101733925179126504886505003981583349178936664977833984

#guard P = val Curves.p224.p
#guard R * rinv % P = 1
#guard rinv < P

/-- Every limb `0x8000000000000000`, reduced mod `p`. -/
def half : Nat := 3138550867693340382258177078524771671523775701698492760064
#guard half = (0x8000000000000000*2^0+0x8000000000000000*2^64+0x8000000000000000*2^128+0x8000000000000000*2^192) % P

def ops : List Nat := [0, 1, P - 1, half]

#guard ops.all fun a => ops.all fun b =>
  val (montMul Curves.p224.p Curves.p224.m' (toV Curves.p224.limbs a) (toV Curves.p224.limbs b)) = a * b * rinv % P
#guard ops.all fun a => ops.all fun b =>
  val (modAdd Curves.p224.p (toV Curves.p224.limbs a) (toV Curves.p224.limbs b)) = (a + b) % P
#guard ops.all fun a => ops.all fun b =>
  val (modSub Curves.p224.p (toV Curves.p224.limbs a) (toV Curves.p224.limbs b)) = (a + P - b) % P
#guard ops.all fun a =>
  val (montSquare Curves.p224.p Curves.p224.m' (toV Curves.p224.limbs a)) = a * a * rinv % P

-- Literal results.
#guard montMul Curves.p224.p Curves.p224.m' (toV Curves.p224.limbs (P - 1)) (toV Curves.p224.limbs (P - 1)) = toV Curves.p224.limbs 6277101733925179126504886505003981583349178936664977833984

#guard montMul Curves.p224.p Curves.p224.m' (toV Curves.p224.limbs 0) (toV Curves.p224.limbs (P - 1)) = toV Curves.p224.limbs 0

#guard montMul Curves.p224.p Curves.p224.m' (toV Curves.p224.limbs half) (toV Curves.p224.limbs half) = toV Curves.p224.limbs 6739986668356935381782673144388685931990684675531891340292151836673

#guard modAdd Curves.p224.p (toV Curves.p224.limbs (P - 1)) (toV Curves.p224.limbs (P - 1)) = toV Curves.p224.limbs 26959946667150639794667015087019630673557916260026308143510066298879

#guard modAdd Curves.p224.p (toV Curves.p224.limbs (P - 1)) (toV Curves.p224.limbs 1) = toV Curves.p224.limbs 0

#guard modSub Curves.p224.p (toV Curves.p224.limbs 0) (toV Curves.p224.limbs 1) = toV Curves.p224.limbs 26959946667150639794667015087019630673557916260026308143510066298880

#guard modSub Curves.p224.p (toV Curves.p224.limbs half) (toV Curves.p224.limbs (P - 1)) = toV Curves.p224.limbs 3138550867693340382258177078524771671523775701698492760065


end Tp224

/-! ## p256 -/

namespace Tp256

def P : Nat := 115792089210356248762697446949407573530086143415290314195533631308867097853951
def R : Nat := 2 ^ 256
/-- `R⁻¹ mod p`. -/
def rinv : Nat := 115792089183396302114378112356516095823261736990586219612555396166510339686400

#guard P = val Curves.p256.p
#guard R * rinv % P = 1
#guard rinv < P

/-- Every limb `0x8000000000000000`, reduced mod `p`. -/
def half : Nat := 57896044618658097714924043372037294308723028227884584459520880401941320957952
#guard half = (0x8000000000000000*2^0+0x8000000000000000*2^64+0x8000000000000000*2^128+0x8000000000000000*2^192) % P

def ops : List Nat := [0, 1, P - 1, half]

#guard ops.all fun a => ops.all fun b =>
  val (montMul Curves.p256.p Curves.p256.m' (toV Curves.p256.limbs a) (toV Curves.p256.limbs b)) = a * b * rinv % P
#guard ops.all fun a => ops.all fun b =>
  val (modAdd Curves.p256.p (toV Curves.p256.limbs a) (toV Curves.p256.limbs b)) = (a + b) % P
#guard ops.all fun a => ops.all fun b =>
  val (modSub Curves.p256.p (toV Curves.p256.limbs a) (toV Curves.p256.limbs b)) = (a + P - b) % P
#guard ops.all fun a =>
  val (montSquare Curves.p256.p Curves.p256.m' (toV Curves.p256.limbs a)) = a * a * rinv % P

-- Literal results.
#guard montMul Curves.p256.p Curves.p256.m' (toV Curves.p256.limbs (P - 1)) (toV Curves.p256.limbs (P - 1)) = toV Curves.p256.limbs 115792089183396302114378112356516095823261736990586219612555396166510339686400

#guard montMul Curves.p256.p Curves.p256.m' (toV Curves.p256.limbs 0) (toV Curves.p256.limbs (P - 1)) = toV Curves.p256.limbs 0

#guard montMul Curves.p256.p Curves.p256.m' (toV Curves.p256.limbs half) (toV Curves.p256.limbs half) = toV Curves.p256.limbs 13479973336713870764661472516605407869213277825107993066333431398401

#guard modAdd Curves.p256.p (toV Curves.p256.limbs (P - 1)) (toV Curves.p256.limbs (P - 1)) = toV Curves.p256.limbs 115792089210356248762697446949407573530086143415290314195533631308867097853949

#guard modAdd Curves.p256.p (toV Curves.p256.limbs (P - 1)) (toV Curves.p256.limbs 1) = toV Curves.p256.limbs 0

#guard modSub Curves.p256.p (toV Curves.p256.limbs 0) (toV Curves.p256.limbs 1) = toV Curves.p256.limbs 115792089210356248762697446949407573530086143415290314195533631308867097853950

#guard modSub Curves.p256.p (toV Curves.p256.limbs half) (toV Curves.p256.limbs (P - 1)) = toV Curves.p256.limbs 57896044618658097714924043372037294308723028227884584459520880401941320957953


end Tp256

/-! ## p384 -/

namespace Tp384

def P : Nat := 39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319
def R : Nat := 2 ^ 384
/-- `R⁻¹ mod p`. -/
def rinv : Nat := 183479889321925461653251752109332205360611897149516305954304919627392402791260477631193651879713439593005062

#guard P = val Curves.p384.p
#guard R * rinv % P = 1
#guard rinv < P

/-- Every limb `0x8000000000000000`, reduced mod `p`. -/
def half : Nat := 19701003098197239607207513568032261943795276532936157488990423006673224565030849137846127574792298975816736359579648
#guard half = (0x8000000000000000*2^0+0x8000000000000000*2^64+0x8000000000000000*2^128+0x8000000000000000*2^192+0x8000000000000000*2^256+0x8000000000000000*2^320) % P

def ops : List Nat := [0, 1, P - 1, half]

#guard ops.all fun a => ops.all fun b =>
  val (montMul Curves.p384.p Curves.p384.m' (toV Curves.p384.limbs a) (toV Curves.p384.limbs b)) = a * b * rinv % P
#guard ops.all fun a => ops.all fun b =>
  val (modAdd Curves.p384.p (toV Curves.p384.limbs a) (toV Curves.p384.limbs b)) = (a + b) % P
#guard ops.all fun a => ops.all fun b =>
  val (modSub Curves.p384.p (toV Curves.p384.limbs a) (toV Curves.p384.limbs b)) = (a + P - b) % P
#guard ops.all fun a =>
  val (montSquare Curves.p384.p Curves.p384.m' (toV Curves.p384.limbs a)) = a * a * rinv % P

-- Literal results.
#guard montMul Curves.p384.p Curves.p384.m' (toV Curves.p384.limbs (P - 1)) (toV Curves.p384.limbs (P - 1)) = toV Curves.p384.limbs 183479889321925461653251752109332205360611897149516305954304919627392402791260477631193651879713439593005062

#guard montMul Curves.p384.p Curves.p384.m' (toV Curves.p384.limbs 0) (toV Curves.p384.limbs (P - 1)) = toV Curves.p384.limbs 0

#guard montMul Curves.p384.p Curves.p384.m' (toV Curves.p384.limbs half) (toV Curves.p384.limbs half) = toV Curves.p384.limbs 9850501533044129491139259443635826375226567705371015447252317000320851965536476163980020725694288219005007377203199

#guard modAdd Curves.p384.p (toV Curves.p384.limbs (P - 1)) (toV Curves.p384.limbs (P - 1)) = toV Curves.p384.limbs 39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112317

#guard modAdd Curves.p384.p (toV Curves.p384.limbs (P - 1)) (toV Curves.p384.limbs 1) = toV Curves.p384.limbs 0

#guard modSub Curves.p384.p (toV Curves.p384.limbs 0) (toV Curves.p384.limbs 1) = toV Curves.p384.limbs 39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112318

#guard modSub Curves.p384.p (toV Curves.p384.limbs half) (toV Curves.p384.limbs (P - 1)) = toV Curves.p384.limbs 19701003098197239607207513568032261943795276532936157488990423006673224565030849137846127574792298975816736359579649


end Tp384

/-! ## p521 -/

namespace Tp521

def P : Nat := 6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151
def R : Nat := 2 ^ 576
/-- `R⁻¹ mod p`. -/
def rinv : Nat := 190536410541747572716161940294993060653600960856016305594430966774009505543198585212421026798308836130360530463953040948208494609331560382464

#guard P = val Curves.p521.p
#guard R * rinv % P = 1
#guard rinv < P

/-- Every limb `0x8000000000000000`, reduced mod `p`. -/
def half : Nat := 6703903964971298550150431861250726509034045817338396195645808915772573307121313864524192950629141098514784679015155657345104329783898672933815260186411008
#guard half = (0x8000000000000000*2^0+0x8000000000000000*2^64+0x8000000000000000*2^128+0x8000000000000000*2^192+0x8000000000000000*2^256+0x8000000000000000*2^320+0x8000000000000000*2^384+0x8000000000000000*2^448+0x8000000000000000*2^512) % P

def ops : List Nat := [0, 1, P - 1, half]

#guard ops.all fun a => ops.all fun b =>
  val (montMul Curves.p521.p Curves.p521.m' (toV Curves.p521.limbs a) (toV Curves.p521.limbs b)) = a * b * rinv % P
#guard ops.all fun a => ops.all fun b =>
  val (modAdd Curves.p521.p (toV Curves.p521.limbs a) (toV Curves.p521.limbs b)) = (a + b) % P
#guard ops.all fun a => ops.all fun b =>
  val (modSub Curves.p521.p (toV Curves.p521.limbs a) (toV Curves.p521.limbs b)) = (a + P - b) % P
#guard ops.all fun a =>
  val (montSquare Curves.p521.p Curves.p521.m' (toV Curves.p521.limbs a)) = a * a * rinv % P

-- Literal results.
#guard montMul Curves.p521.p Curves.p521.m' (toV Curves.p521.limbs (P - 1)) (toV Curves.p521.limbs (P - 1)) = toV Curves.p521.limbs 190536410541747572716161940294993060653600960856016305594430966774009505543198585212421026798308836130360530463953040948208494609331560382464

#guard montMul Curves.p521.p Curves.p521.m' (toV Curves.p521.limbs 0) (toV Curves.p521.limbs (P - 1)) = toV Curves.p521.limbs 0

#guard montMul Curves.p521.p Curves.p521.m' (toV Curves.p521.limbs half) (toV Curves.p521.limbs half) = toV Curves.p521.limbs 6703903964971299201579638511188402194145950398891617386101954442008075178964696009531734412266686452229390940458007418980711730066353133699797787263107074

#guard modAdd Curves.p521.p (toV Curves.p521.limbs (P - 1)) (toV Curves.p521.limbs (P - 1)) = toV Curves.p521.limbs 6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057149

#guard modAdd Curves.p521.p (toV Curves.p521.limbs (P - 1)) (toV Curves.p521.limbs 1) = toV Curves.p521.limbs 0

#guard modSub Curves.p521.p (toV Curves.p521.limbs 0) (toV Curves.p521.limbs 1) = toV Curves.p521.limbs 6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057150

#guard modSub Curves.p521.p (toV Curves.p521.limbs half) (toV Curves.p521.limbs (P - 1)) = toV Curves.p521.limbs 6703903964971298550150431861250726509034045817338396195645808915772573307121313864524192950629141098514784679015155657345104329783898672933815260186411009


end Tp521
