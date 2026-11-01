/-
  Tests/PointVars.lean — the edwards25519 package variables checked.

  `d`, `identity` and `generator` are set when the package loads, by
  `SetBytes` on 32 bytes written in edwards25519.go; `d2` by
  `new(field.Element).Add(d, d)`. Their limbs come from Go
  (GoFips140Lean/Phase1/PointVars.lean, tools/gen-points-vars.sh), and `d2`
  is evaluated from its initialiser (GoFips140Lean/Phase1/Edwards25519Prog.lean).
  Here they are checked with translated functions only, run in the linked
  point program (`runPointAll`), against the bytes that tools/normalize-go.py
  copied from the pinned file into GoFips140Lean/Phase1/Edwards25519Src.lean
  (`edwards25519Link<Name>Bytes`):

  * `Element.Bytes(d)` is `d`'s bytes;
  * `d2` is the evaluator's result of `new(Element).Add(d, d)`: the value
    `initD2` returns, and what `Element.Add` gives on `d` and `d` again;
  * `identity`'s coordinates are the field elements 0, 1, 1, 0 (by their
    encodings, since Go leaves x and t as the limbs of 2^255 - 19, which
    is 0 but not reduced), and its encoding is its bytes;
  * `generator`'s encoding is its bytes;
  * for both points, the extended-coordinates relation X·Y = Z·T and the
    curve equation -X² + Y² = Z² + d·T², by the translated `Multiply`,
    `Square`, `Add`, `Subtract` and `Bytes`;
  * the limbs: every limb of `d`, `identity` and `generator` is below 2^51,
    and the integer the limbs spell is below p = 2^255 - 19 for each element
    but `identity`'s x and t, where it is exactly p.

  A point's encoding is that of `Point.Bytes` (RFC 8032, section 5.1.2): y/z,
  with the sign of x/z in the top bit of the last byte. `Point.Bytes` is not
  translated (it belongs with the decoders), so the encoding is computed here
  as its body computes it, from the translated `Invert`, `Multiply`, `Bytes`
  and `IsNegative`.

  Why these pin the values. A field element has one encoding, so `Bytes`
  fixes `d` and identity's coordinates. For `generator`, the encoding fixes
  y/z and the sign of x/z; the curve equation, with z ≠ 0 (z·z⁻¹ encodes as
  1), fixes (x/z)², so x/z is the one root with that sign; and X·Y = Z·T
  fixes T/Z = (x/z)·(y/z). These are ratios, but the coordinates themselves
  are fixed as well: the inverse of z the checks use is the literal 1
  (`identityZInv`, `generatorZInv`), and z·1 encoding as 1 gives z = 1, so
  x, y and t are x/z, y/z and T/Z themselves. Each field value then has
  one limb vector with limbs below 2^51 spelling an integer below p, and
  one spelling p (for 0), so the limb checks fix the limbs the program runs
  on, not only their values. What is left assumed is that Go's `SetBytes`
  returns the element or point whose encoding is its input, the round trip
  Go's own tests check (NOTES.md); the values here are Go's own either way.
-/
import GoFips140Lean.Phase1.Edwards25519Prog

open Go Go.Phase1.Edwards25519 Go.Phase1.Edwards25519.Src Go.Phase1.Edwards25519.PointVars

namespace Tests.PointVars

/-- The zero element, as a receiver to write into. -/
def z0 : Vector UInt64 5 := #v[0, 0, 0, 0, 0]

/-- The encoding of the field element 0. -/
def enc0 : List UInt8 := List.replicate 32 0

/-- The encoding of the field element 1. -/
def enc1 : List UInt8 := 1 :: List.replicate 31 0

/-- The encoding of the point with coordinates x, y, z, t, given `zInv`, as
    `Point.bytes` computes it after `zInv.Invert(&v.z)`:

        x.Multiply(&v.x, &zInv); y.Multiply(&v.y, &zInv)
        out := copyFieldElement(buf, &y); out[31] |= byte(x.IsNegative() << 7)

    with `x` and `y` fresh, and `y.Bytes()` for the copy. `none` if a run
    does not return or `IsNegative` gives anything but 0 or 1. -/
def encodeWith (zInv : Vector UInt64 5) : List (Vector UInt64 5) → Option (List UInt8)
  | [x, y, _, _] => do
      let xa ← runElement "Element.Multiply" z0 [x, zInv]
      let ya ← runElement "Element.Multiply" z0 [y, zInv]
      let b ← elementBytes ya
      let last ← b.getLast?
      match ← elementIsNegative xa with
      | .i64 0 => pure b
      | .i64 1 => pure (b.dropLast ++ [last ||| 0x80])
      | _ => none
  | _ => none

/-- The point's z coordinate. -/
def zOf (p : List (Vector UInt64 5)) : Vector UInt64 5 := p[2]?.getD z0

/-- The encoding of a point, as `Point.bytes` computes it: `zInv.Invert(&v.z)`
    with `zInv` fresh, then `encodeWith`. -/
def encode (p : List (Vector UInt64 5)) : Option (List UInt8) := do
  encodeWith (← runElement "Element.Invert" z0 [zOf p]) p

/-- Is `w` the inverse of `z` in the field: does `z·w`, by the translated
    `Multiply`, encode as 1? A field element has one encoding, so this holds
    of the one inverse, whatever its limbs. -/
def isInverse (z w : Vector UInt64 5) : Bool :=
  (runElement "Element.Multiply" z0 [z, w]).bind elementBytes == some enc1

/-- `r` is `Some` of an element whose encoding is that of `s`'s. -/
def sameEnc (r s : Option (Vector UInt64 5)) : Bool :=
  match r.bind elementBytes, s.bind elementBytes with
  | some u, some v => u == v
  | _, _ => false

/-- `a·b`, `a²`, `a + b` and `a - b`, by the translated `Multiply`,
    `Square`, `Add` and `Subtract`, each into a fresh receiver. -/
def fmul (a b : Vector UInt64 5) := runElement "Element.Multiply" z0 [a, b]
def fsq (a : Vector UInt64 5) := runElement "Element.Square" z0 [a]
def fadd (a b : Vector UInt64 5) := runElement "Element.Add" z0 [a, b]
def fsub (a b : Vector UInt64 5) := runElement "Element.Subtract" z0 [a, b]

/-- The extended-coordinates relation of a point (X, Y, Z, T): X·Y = Z·T,
    so T/Z = (X/Z)·(Y/Z). -/
def relationOk : List (Vector UInt64 5) → Bool
  | [x, y, z, t] => sameEnc (fmul x y) (fmul z t)
  | _ => false

/-- The curve equation of edwards25519, -x² + y² = 1 + d·x²·y², for the point
    (X, Y, Z, T) in extended coordinates: -X² + Y² = Z² + d·T². Given
    X·Y = Z·T and Z ≠ 0, it is the affine equation multiplied by Z². -/
def curveOk : List (Vector UInt64 5) → Bool
  | [x, y, z, t] =>
      sameEnc (do fsub (← fsq y) (← fsq x)) (do fadd (← fsq z) (← fmul dLimbs (← fsq t)))
  | _ => false

/-- p = 2^255 - 19. -/
def p25519 : Nat := 2 ^ 255 - 19

/-- The integer five 51-bit limbs spell, l0 + l1·2^51 + … + l4·2^204. -/
def limbsNat (l : Vector UInt64 5) : Nat :=
  l[0].toNat + l[1].toNat * 2 ^ 51 + l[2].toNat * 2 ^ 102 + l[3].toNat * 2 ^ 153 +
    l[4].toNat * 2 ^ 204

/-- Every limb is below 2^51. -/
def limbsBelow (l : Vector UInt64 5) : Bool := l.toList.all (·.toNat < 2 ^ 51)

/-- The limbs are below 2^51 and spell an integer below p: the one limb
    vector with its field value in that form. -/
def canonical (l : Vector UInt64 5) : Bool := limbsBelow l && decide (limbsNat l < p25519)

/-- The limbs are below 2^51 and spell exactly p: the one such limb vector
    other than zero's whose field value is 0. -/
def spellsP (l : Vector UInt64 5) : Bool := limbsBelow l && limbsNat l == p25519

/-- The limbs, not only the field values: `d` and each coordinate of
    `generator` are canonical, and so are `identity`'s y and z, while Go
    leaves `identity`'s x and t spelling p. Each limb vector is then the only
    one with its checked field value and its form. -/
def limbsOk : Bool :=
  canonical dLimbs && generatorLimbs.all canonical &&
  (match identityLimbs with
   | [x, y, z, t] => spellsP x && canonical y && canonical z && spellsP t
   | _ => false)

/-! ## `d` -/

#guard elementBytes dLimbs == some edwards25519LinkDBytes

/-! ## `d2`

`d2Value?` is `initD2`'s result, `return new(Element).Add(d, d)` translated
from the pinned initialiser; `edPointGlobals` holds it; and `Element.Add`
on `d` and `d`, run again, gives the same limbs. -/

#guard d2Value? == some (elementValue d2Limbs)
#guard edPointGlobals.lookup "d2" == some (elementLit d2Limbs)
#guard runElement "Element.Add" z0 [dLimbs, dLimbs] == some d2Limbs

/-! ## `identity` -/

#guard identityLimbs.mapM elementBytes == some [enc0, enc1, enc1, enc0]
#guard encode identityLimbs == some edwards25519LinkIdentityBytes

#guard relationOk identityLimbs && curveOk identityLimbs

/-! ## `generator`

The encoding gives y/z and the sign of x/z. The curve equation then gives
(x/z)², so x/z is fixed by its sign, and the relation X·Y = Z·T fixes t. -/

#guard encode generatorLimbs == some edwards25519LinkGeneratorBytes
#guard relationOk generatorLimbs && curveOk generatorLimbs

/-! ## The limbs -/

#guard limbsOk

/-! ## The kernel

`point_vars_kernel` checks the four facts again by `decide +kernel`. The
kernel cannot afford `Invert` (about 265 field operations; measured: it
reached 16 GB in under five minutes and was stopped), so for each point the
kernel takes the inverse of z that `Invert` returns, `zInv` below, as given,
checks that it is z's inverse (`isInverse`, by `Multiply` and `Bytes`), and
encodes with it (`encodeWith`). That `Invert` returns exactly `zInv` is the
`#guard` beside it, run by the interpreter; and since a field element has
one inverse, the kernel's encoding is y/z with the sign of x/z whatever
`Invert`'s limbs. -/

/-- What `Invert` returns on `identity`'s z, and on `generator`'s. -/
def identityZInv : Vector UInt64 5 := #v[1, 0, 0, 0, 0]
def generatorZInv : Vector UInt64 5 := #v[1, 0, 0, 0, 0]

#guard runElement "Element.Invert" z0 [zOf identityLimbs] == some identityZInv
#guard runElement "Element.Invert" z0 [zOf generatorLimbs] == some generatorZInv
#guard encodeWith identityZInv identityLimbs == encode identityLimbs
#guard encodeWith generatorZInv generatorLimbs == encode generatorLimbs

/-- The four facts, as one `Bool`. -/
def pointVarsOk : Bool :=
  elementBytes dLimbs == some edwards25519LinkDBytes &&
  runElement "Element.Add" z0 [dLimbs, dLimbs] == some d2Limbs &&
  d2Value? == some (elementValue d2Limbs) &&
  identityLimbs.mapM elementBytes == some [enc0, enc1, enc1, enc0] &&
  isInverse (zOf identityLimbs) identityZInv &&
  encodeWith identityZInv identityLimbs == some edwards25519LinkIdentityBytes &&
  relationOk identityLimbs && curveOk identityLimbs &&
  isInverse (zOf generatorLimbs) generatorZInv &&
  encodeWith generatorZInv generatorLimbs == some edwards25519LinkGeneratorBytes &&
  relationOk generatorLimbs && curveOk generatorLimbs &&
  limbsOk

#guard pointVarsOk

set_option maxRecDepth 100000 in
/-- `d`, `d2`, `identity` and `generator`, checked by the kernel: see above. -/
theorem point_vars_kernel : pointVarsOk = true := by
  decide +kernel

end Tests.PointVars
