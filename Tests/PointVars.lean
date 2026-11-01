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
  * `generator`'s encoding is its bytes.

  A point's encoding is that of `Point.Bytes` (RFC 8032, section 5.1.2): y/z,
  with the sign of x/z in the top bit of the last byte. `Point.Bytes` is not
  translated (it belongs with the decoders), so the encoding is computed here
  as its body computes it, from the translated `Invert`, `Multiply`, `Bytes`
  and `IsNegative`.

  A field element has one encoding, and a valid point one encoding, so these
  checks pin the values: what is left assumed is that Go's `SetBytes`
  returns the element or point whose encoding is its input, the round trip
  Go's own tests check (NOTES.md).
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

/-! ## `generator` -/

#guard encode generatorLimbs == some edwards25519LinkGeneratorBytes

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
  isInverse (zOf generatorLimbs) generatorZInv &&
  encodeWith generatorZInv generatorLimbs == some edwards25519LinkGeneratorBytes

#guard pointVarsOk

set_option maxRecDepth 100000 in
/-- `d`, `d2`, `identity` and `generator`, checked by the kernel: see above. -/
theorem point_vars_kernel : pointVarsOk = true := by
  decide +kernel

end Tests.PointVars
