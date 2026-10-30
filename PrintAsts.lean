import GoFips140Lean.Go.Sexp
import GoFips140Lean.Generated.AstTable

/-! # `lake exe print-asts`

Prints one line per entry of the generated `Go.Generated.astTable`, in table
(= manifest) order, each the parsed surface tree `<prefix>Surface` in the
format of `Go.Surface.stmtsToSexp` (`Go/Sexp.lean`):

    <GoName> TAB (stmt ...)

`tools/oracle-check.sh asts` diffs this with `go-oracle asts`, which renders
the same lines from the normalized Go text with `go/parser`.

Test hook: with `PRINT_ASTS_MUTATE=1` the first `(lit 1)` printed becomes
`(lit 2)`, so `tools/oracle-check.sh mutation-asts` can prove the comparison
fails when the two sides differ. Any other non-empty value is refused. -/

/-- Replace the first occurrence of `(lit 1)` with `(lit 2)`; `none` if there
    is none, which would make the hook a silent no-op. -/
def mutateFirstLit (s : String) : Option String :=
  match s.splitOn "(lit 1)" with
  | [] | [_] => none
  | first :: rest => some (first ++ "(lit 2)" ++ "(lit 1)".intercalate rest)

def main : IO UInt32 := do
  let lines := Go.Generated.astTable.map fun (name, ast) =>
    name ++ "\t" ++ Go.Surface.stmtsToSexp ast ++ "\n"
  let out := String.join lines
  match (← IO.getEnv "PRINT_ASTS_MUTATE") with
  | none | some "" =>
      IO.print out
      return 0
  | some "1" =>
      match mutateFirstLit out with
      | some m =>
          IO.print m
          return 0
      | none =>
          IO.eprintln "print-asts: PRINT_ASTS_MUTATE=1 but no `(lit 1)` to mutate"
          return 1
  | some v =>
      IO.eprintln s!"print-asts: unknown PRINT_ASTS_MUTATE={v} (only 1 is defined)"
      return 1
