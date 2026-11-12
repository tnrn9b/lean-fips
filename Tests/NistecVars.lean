/-
  Tests/NistecVars.lean — the curve constants b checked, and nistec's helper
  `p256Square` at the edge of its loop.

  Each curve's `_pNNNB` is set, the first time `pNNNB()` runs, by `SetBytes`
  on 28, 32, 48 or 66 bytes written in pNNN.go. Its limbs come from Go
  (GoFips140Lean/Phase1/NistecVars.lean, tools/gen-nistec-vars.sh), and the
  program holds them in a heap cell set up at load
  (GoFips140Lean/Phase1/NistecProg.lean). Here they are checked with
  translated functions only, run in the curve's linked program
  (`runNistec`), against the bytes tools/normalize-go.py copied from the
  pinned file into GoFips140Lean/Phase1/NistecSrc.lean
  (`nistecPNNNLink_pNNNBBytes`):

  * the translated `pNNNB()` returns the pointer to `_pNNNB`'s cell;
  * `PNNNElement.Bytes` on that cell gives the bytes, and leaves the cell
    unchanged;
  * the limbs spell an integer below p (x[0] the least significant word).

  Why these pin the values. A field element has one encoding, so `Bytes`
  fixes the field element `_pNNNB` holds. The fiat Element holds it in the
  Montgomery domain, as limbs below p, and one limb vector below p
  represents each field element, so the limb check fixes the limbs the
  program runs on, not only their value. What is left assumed is that Go's
  `SetBytes` returns the element whose encoding is its input, the round trip
  Go's own tests check, and that the `sync.Once` cannot be observed (NOTES.md);
  the values here are Go's own either way.

  `nistec_vars_kernel` checks the same again by `decide +kernel`.

  Last, nistec's helper `p256Square(e, x, n)` (`nistecP256Square`), whose
  loop `for i := 1; i < n; i++` runs n - 1 times for n ≥ 1 and not at all
  otherwise: run on `x` = `_p256B` and `e` = 1, it gives Go's own results
  (GoFips140Lean/Phase1/NistecVars.lean) for n = -1, 0, 1 and 2, leaving `x`
  unchanged, and with `e` and `x` the same Element for n = 2.
-/
import GoFips140Lean.Phase1.NistecProg

open Go Go.Phase1 Go.Phase1.Nistec Go.Phase1.Nistec.Src Go.Phase1.Nistec.Vars

namespace Tests.NistecVars

/-- The integer the limbs spell, x[0] the least significant 64-bit word. -/
def limbsNat {n : Nat} (l : Vector UInt64 n) : Nat :=
  l.toList.foldr (fun w acc => w.toNat + 2 ^ 64 * acc) 0

/-- The four primes. -/
def p224 : Nat := 2 ^ 224 - 2 ^ 96 + 1
def p256 : Nat := 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1
def p384 : Nat := 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1
def p521 : Nat := 2 ^ 521 - 1

/-- `pNNNB()` returns the pointer to `_pNNNB`'s cell, the first after the
    operands, here none: `hptr 0 []`. -/
def bPtrOk (prog : Program) (vars : List (String × GoValue)) (f : String) : Bool :=
  (runNistec prog vars f []).map Prod.fst == some (some (.hptr 0 []))

/-- Each curve's three facts: `pNNNB()` names the cell, `Bytes` on it gives
    the source bytes, and the limbs are below p. -/
def p224Ok : Bool :=
  bPtrOk p224Prog p224Vars "p224B" &&
  elementBytesAt p224Prog p224Vars "P224Element" [] 0 == some nistecP224Link_p224BBytes &&
  decide (limbsNat p224BLimbs < p224)

def p256Ok : Bool :=
  bPtrOk p256Prog p256Vars "p256B" &&
  elementBytesAt p256Prog p256Vars "P256Element" [] 0 == some nistecP256Link_p256BBytes &&
  decide (limbsNat p256BLimbs < p256)

def p384Ok : Bool :=
  bPtrOk p384Prog p384Vars "p384B" &&
  elementBytesAt p384Prog p384Vars "P384Element" [] 0 == some nistecP384Link_p384BBytes &&
  decide (limbsNat p384BLimbs < p384)

def p521Ok : Bool :=
  bPtrOk p521Prog p521Vars "p521B" &&
  elementBytesAt p521Prog p521Vars "P521Element" [] 0 == some nistecP521Link_p521BBytes &&
  decide (limbsNat p521BLimbs < p521)

/-! ## The constants, by the interpreter -/

#guard bPtrOk p224Prog p224Vars "p224B"
#guard elementBytesAt p224Prog p224Vars "P224Element" [] 0 == some nistecP224Link_p224BBytes
#guard nistecP224Link_p224BBytes.length == 28
#guard decide (limbsNat p224BLimbs < p224)

#guard bPtrOk p256Prog p256Vars "p256B"
#guard elementBytesAt p256Prog p256Vars "P256Element" [] 0 == some nistecP256Link_p256BBytes
#guard nistecP256Link_p256BBytes.length == 32
#guard decide (limbsNat p256BLimbs < p256)

#guard bPtrOk p384Prog p384Vars "p384B"
#guard elementBytesAt p384Prog p384Vars "P384Element" [] 0 == some nistecP384Link_p384BBytes
#guard nistecP384Link_p384BBytes.length == 48
#guard decide (limbsNat p384BLimbs < p384)

#guard bPtrOk p521Prog p521Vars "p521B"
#guard elementBytesAt p521Prog p521Vars "P521Element" [] 0 == some nistecP521Link_p521BBytes
#guard nistecP521Link_p521BBytes.length == 66
#guard decide (limbsNat p521BLimbs < p521)

/-- The four curves' facts, as one `Bool`. -/
def nistecVarsOk : Bool := p224Ok && p256Ok && p384Ok && p521Ok

#guard nistecVarsOk

/-! ## The kernel

  One kernel check per curve, so each stays within budget (measured: P-224
  3.4 s, P-256 3.1 s, P-384 10.4 s, P-521 28.9 s and 9.2 GB, most of it
  `p521FromMontgomery` on nine limbs), and `nistec_vars_kernel`, their
  conjunction, by rewriting with them. -/

set_option maxRecDepth 100000 in
#guard decide (p224Ok = true)
set_option maxRecDepth 100000 in
/-- `_p224B`, checked by the kernel. -/
theorem nistec_vars_p224_kernel : p224Ok = true := by
  decide +kernel

set_option maxRecDepth 100000 in
#guard decide (p256Ok = true)
set_option maxRecDepth 100000 in
/-- `_p256B`, checked by the kernel. -/
theorem nistec_vars_p256_kernel : p256Ok = true := by
  decide +kernel

set_option maxRecDepth 100000 in
#guard decide (p384Ok = true)
set_option maxRecDepth 100000 in
/-- `_p384B`, checked by the kernel. -/
theorem nistec_vars_p384_kernel : p384Ok = true := by
  decide +kernel

set_option maxRecDepth 100000 in
#guard decide (p521Ok = true)
set_option maxRecDepth 100000 in
/-- `_p521B`, checked by the kernel. -/
theorem nistec_vars_p521_kernel : p521Ok = true := by
  decide +kernel

/-- `_p224B`, `_p256B`, `_p384B` and `_p521B`, each checked by the kernel
    above. -/
theorem nistec_vars_kernel : nistecVarsOk = true := by
  unfold nistecVarsOk
  rw [nistec_vars_p224_kernel, nistec_vars_p256_kernel, nistec_vars_p384_kernel,
    nistec_vars_p521_kernel]
  rfl

/-! ## `p256Square` at the edge of its loop -/

/-- `nistecP256Square(e, x, n)` with `e` = 1 in cell 0 and `x` = `_p256B`'s
    limbs in cell 1: `e`'s limbs after the call, provided it returns nothing
    and leaves `x` unchanged. -/
def square (n : Int) : Option (Vector UInt64 4) := do
  let x := NistecFiat.elementValue p256BLimbs
  let (r, st) ← runNistec p256Prog p256Vars "nistecP256Square"
    [.hptr 0 [], .hptr 1 [], .i64 (Int64.ofInt n)] [NistecFiat.elementValue p256OneLimbs, x]
  if r.isNone && st.heap[1]? == some x then
    NistecFiat.limbsOf? 4 (← st.heap[0]?)
  else none

-- n = 1 runs the loop zero times (x²), n = 2 once (x⁴); n = 0 and n = -1
-- run it zero times too, as Go does.
#guard square 1 == (p256SquareKAT.lookup 1)
#guard square 2 == (p256SquareKAT.lookup 2)
#guard square 0 == (p256SquareKAT.lookup 0)
#guard square (-1) == (p256SquareKAT.lookup (-1))
#guard p256SquareKAT.map Prod.fst == [-1, 0, 1, 2]
-- The results differ where the loop ran: x⁴ is not x².
#guard p256SquareKAT.lookup 1 != p256SquareKAT.lookup 2

-- `e` and `x` the same Element: `nistecP256Square(a, a, 2)`.
#guard (do
    let (_, st) ← runNistec p256Prog p256Vars "nistecP256Square"
      [.hptr 0 [], .hptr 0 [], .i64 2] [NistecFiat.elementValue p256BLimbs]
    NistecFiat.limbsOf? 4 (← st.heap[0]?)) == some p256SquareAlias2

end Tests.NistecVars
