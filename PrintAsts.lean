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
fails when the two sides differ. With `PRINT_ASTS_MUTATE_FN=<GoName>` as well
(a name as printed in the first column, e.g. `nistec/fiat.p256Mul`), the change
lands in that function's line instead: its first `(lit N)` becomes
`(lit 1N)`, a different number whatever N is. So the planted change can be
put in any function, not only in `subtle`. A name with no line, or a line
with no `(lit`, is refused rather than ignored. Any `PRINT_ASTS_MUTATE` value
other than `1` is refused. -/

/-- Replace the first occurrence of `(lit 1)` with `(lit 2)`; `none` if there
    is none, which would make the hook a silent no-op. -/
def mutateFirstLit (s : String) : Option String :=
  match s.splitOn "(lit 1)" with
  | [] | [_] => none
  | first :: rest => some (first ++ "(lit 2)" ++ "(lit 1)".intercalate rest)

/-- In the line for `fn` (the line that starts `fn TAB`), turn the first
    `(lit ` into `(lit 1`, so `(lit N)` reads `(lit 1N)`. `none` if no line
    is `fn`'s or that line holds no literal. -/
def mutateFnLit (fn : String) : List String → Option (List String)
  | [] => none
  | l :: rest =>
    if l.startsWith (fn ++ "\t") then
      match l.splitOn "(lit " with
      | [] | [_] => none
      | first :: more => some ((first ++ "(lit 1" ++ "(lit ".intercalate more) :: rest)
    else (mutateFnLit fn rest).map (l :: ·)

def main : IO UInt32 := do
  let lines := Go.Generated.astTable.map fun (name, ast) =>
    name ++ "\t" ++ Go.Surface.stmtsToSexp ast ++ "\n"
  let out := String.join lines
  match (← IO.getEnv "PRINT_ASTS_MUTATE") with
  | none | some "" =>
      IO.print out
      return 0
  | some "1" =>
      match (← IO.getEnv "PRINT_ASTS_MUTATE_FN") with
      | none | some "" =>
          match mutateFirstLit out with
          | some m =>
              IO.print m
              return 0
          | none =>
              IO.eprintln "print-asts: PRINT_ASTS_MUTATE=1 but no `(lit 1)` to mutate"
              return 1
      | some fn =>
          match mutateFnLit fn lines with
          | some m =>
              IO.print (String.join m)
              return 0
          | none =>
              IO.eprintln s!"print-asts: PRINT_ASTS_MUTATE_FN={fn}: no such line, or no `(lit` in it"
              return 1
  | some v =>
      IO.eprintln s!"print-asts: unknown PRINT_ASTS_MUTATE={v} (only 1 is defined)"
      return 1
