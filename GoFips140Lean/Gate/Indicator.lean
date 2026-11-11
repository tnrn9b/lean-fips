/-
  Gate/Indicator.lean — the FIPS service indicator as a hypothesis.

  `fips140.RecordApproved` is declared, not derived (Phase2/Indicator.lean):
  its body is empty, written by hand from Go's documented behaviour. A
  theorem about a program that calls it can therefore take that behaviour as
  a hypothesis, `IndicatorNoop`, instead of resting on the declared body.
  `indicatorNoop_of_lookup` is the one place where the declared body is
  unfolded: a program whose `fips140.RecordApproved` is the empty function
  satisfies the hypothesis.
-/
import GoFips140Lean.Compose.Slices

namespace Go.Gate.Indicator

open Go Go.Compose

/-- A call of `fips140.RecordApproved` returns nothing and leaves every
    modelled part of the state as it was. This is Go's documented behaviour:
    the function sets only the per-goroutine service indicator, which nothing
    modelled reads. -/
def IndicatorNoop (prog : Program) : Prop :=
  ∀ (n : Nat) (S : State), callWith prog (n + 1) "fips140.RecordApproved" [] S = .ok (none, S)

/-- A program whose `fips140.RecordApproved` is the empty function satisfies
    `IndicatorNoop`. -/
theorem indicatorNoop_of_lookup (prog : Program)
    (h : prog.lookup "fips140.RecordApproved" = some { params := [], body := [] }) :
    IndicatorNoop prog := by
  intro n S
  rw [callWith_succ]
  exact invoke_eq prog _ "fips140.RecordApproved" { params := [], body := [] } [] S
    { S with env := [], frames := S.frames ++ [S.env] } none [] h rfl rfl
    (evalStmts_of_fallthrough _ _ [] _ _ (by simp [evalStmtList])) rfl

end Go.Gate.Indicator
