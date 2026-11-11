/-
  Phase2/Indicator.lean — `fips140.RecordApproved`, the FIPS service
  indicator, as a program sees it.

  The hashing path of crypto/internal/fips140/sha512 calls
  `fips140.RecordApproved()` (in `Digest.Sum`), declared in the pinned
  reference/go1.24.7/indicator.go as

      func RecordApproved() {
          if getIndicator() == indicatorUnset {
              setIndicator(indicatorTrue)
          }
      }

  `getIndicator` and `setIndicator` have no Go body: they are bound by
  `//go:linkname` to the runtime, which keeps the indicator in a
  per-goroutine value that no other code of the module reads. The call takes
  no argument, returns nothing and writes nothing a caller can reach, so on
  the state the evaluator models (frames, store and heap) it does nothing.

  So `recordApprovedFn` is DECLARED, not derived: its body (none) is written
  by hand from that documented behaviour, it is counted in `DECLARED_COUNT`
  in tools/check-axioms.sh, and no theorem statement names it
  (`ALLOW_DECLARED_USE` is empty; any theorem naming it fails the gate). What
  rests on it: `Go.Gate.Indicator.indicatorNoop_of_lookup` unfolds it (a
  program whose `fips140.RecordApproved` is the empty function satisfies
  `IndicatorNoop`), `Go.Gate.Sha512Hash.recordApproved_eq` uses that, and the
  SHA-384/512 theorems either take `IndicatorNoop` as a hypothesis or
  discharge it through `recordApproved_eq`. What it leaves out is the
  indicator itself: nothing in this development says whether a service was
  approved.

  The signature is the pinned head, `func RecordApproved()`, parsed by the
  `go_sig` grammar; a caller sees it through `fips140Imports`, and a program
  links it as `fips140.RecordApproved` (`fips140Pkg`).
-/
import GoFips140Lean.Go.Grammar
import GoFips140Lean.Go.Lower
import GoFips140Lean.Go.Program

namespace Go.Phase2.Indicator

open Go

/-- `RecordApproved`'s head in reference/go1.24.7/indicator.go, parsed. -/
def recordApprovedSig : Surface.SSig := fromExternal go_sig "func RecordApproved()"

/-- `fips140.RecordApproved()`: no parameters and an empty body, so a call
    returns at once and changes nothing in the state the evaluator models.
    Go's body sets the per-goroutine service indicator, which the runtime
    holds and nothing modelled reads (see the module header).

    -- GOFIPS: declared, not derived. A no-op on the functional state. -/
def recordApprovedFn : GoFunc := { params := [], body := [] }

#guard (extTable [] [recordApprovedSig]).isOk
#guard (match extTable [] [recordApprovedSig] with
  | .ok t => t == [("RecordApproved", ([], []))]
  | .error _ => false)

/-- The package `fips140` as a caller sees it: `RecordApproved`, with no
    parameters and no results. -/
def fips140Imports : PkgTable :=
  [("fips140", extTabled [] [recordApprovedSig] (by decide))]

/-- The package `fips140` for linking: `RecordApproved` alone. -/
def fips140Pkg : GoPackage := { name := "fips140", funcs := [("RecordApproved", recordApprovedFn)] }

end Go.Phase2.Indicator
