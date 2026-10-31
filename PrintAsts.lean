import GoFips140Lean.Go.Sexp
import GoFips140Lean.Generated.AstTable

/-! # `lake exe print-asts`

Prints one line per entry of the generated `Go.Generated.astTable`, in table
(= manifest) order, each the parsed surface tree `<prefix>Surface` in the
format of `Go.Surface.stmtsToSexp` (`Go/Sexp.lean`):

    <GoName> TAB (stmt ...)

then one line per entry of `Go.Generated.sigTable`, each the parsed
`<prefix>Sig`, then per package of `Go.Generated.typesTable`, in order, its
line of that table, its line of `Go.Generated.packageTable`, and its line of
`Go.Generated.declsTable` when it has one (the package-level declarations of
a program package):

    <GoName>#sig TAB (sig ...)
    <package>#types TAB (decl ...)
    <package>#package TAB "name"
    <package>#vars TAB (stmt ...)

`tools/oracle-check.sh asts` diffs this with `go-oracle asts`, which renders
the same lines from the normalized Go text with `go/parser`.

Test hooks, for `tools/oracle-check.sh mutation-asts`, which proves the
comparison fails when the two sides differ:

* `PRINT_ASTS_MUTATE=1`: the first `(lit 1)` printed becomes `(lit 2)`. With
  `PRINT_ASTS_MUTATE_FN=<GoName>` as well (a name as printed in the first
  column, e.g. `nistec/fiat.p256Mul`), the change lands in that function's
  line instead: its first `(lit N)` becomes `(lit 1N)`, a different number
  whatever N is. So the planted change can be put in any function, not only
  in `subtle`. A name with no line, or a line with no `(lit`, is refused
  rather than ignored.
* `PRINT_ASTS_MUTATE=swap-params`: in the first signature with at least two
  parameter names, the first two names are swapped (each group keeps its
  size and type), as a grammar that misgrouped or reordered parameters would
  print them. With `PRINT_ASTS_MUTATE_FN=<GoName>#sig`, in that signature. The
  signature is named on stderr; one with fewer than two names, or no such
  line, is refused.
* `PRINT_ASTS_MUTATE=swap-results`: the same, for the names of NAMED
  results: in the first signature with at least two (or the one
  `PRINT_ASTS_MUTATE_FN=<GoName>#sig` names), the first two result names are
  swapped, as a grammar that misgrouped or reordered named results would
  print them.

Any other `PRINT_ASTS_MUTATE` value is refused. -/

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

/-- The flattened parameter names of a signature, in order. -/
def sigNames (s : Go.Surface.SSig) : List String :=
  s.params.flatMap (·.names)

/-- Regroup `names` into groups of the sizes of `ps`, each keeping its type. -/
def regroup : List Go.Surface.SParam → List String → List Go.Surface.SParam
  | [], _ => []
  | p :: ps, names =>
      { p with names := names.take p.names.length } :: regroup ps (names.drop p.names.length)

/-- `s` with its first two parameter names swapped, and the two names;
    `none` if it has fewer than two. -/
def swapFirstTwo (s : Go.Surface.SSig) : Option (Go.Surface.SSig × String × String) :=
  match sigNames s with
  | a :: b :: rest => some ({ s with params := regroup s.params (b :: a :: rest) }, a, b)
  | _ => none

/-- `s` with its first two named-result names swapped, and the two names;
    `none` if it has fewer than two. -/
def swapFirstTwoResults (s : Go.Surface.SSig) : Option (Go.Surface.SSig × String × String) :=
  match s.namedResults.flatMap (·.names) with
  | a :: b :: rest =>
      some ({ s with namedResults := regroup s.namedResults (b :: a :: rest) }, a, b)
  | _ => none

/-- The `swap-params` (or, with `swapFirstTwoResults`, `swap-results`) hook
    over the signature table: the first signature with two such names (that
    of `fn`, as `<GoName>#sig`, if given) has its first two swapped. Returns
    the table, the name and the two names. -/
def mutateSigs (swap : Go.Surface.SSig → Option (Go.Surface.SSig × String × String))
    (fn : Option String) : List (String × Go.Surface.SSig) →
    Option (List (String × Go.Surface.SSig) × String × String × String)
  | [] => none
  | (n, s) :: rest =>
      match (if fn.all (· == n ++ "#sig") then swap s else none) with
      | some (s', a, b) => some ((n, s') :: rest, n, a, b)
      | none => (mutateSigs swap fn rest).map fun (r, x) => ((n, s) :: r, x)

/-- The body lines, one per function. -/
def bodyLines : List String :=
  Go.Generated.astTable.map fun (name, ast) =>
    name ++ "\t" ++ Go.Surface.stmtsToSexp ast ++ "\n"

/-- The signature, type-declaration and package lines, after the body
    lines. -/
def declOut (sigs : List (String × Go.Surface.SSig)) : String :=
  let sigLines := sigs.map fun (name, s) => name ++ "#sig\t" ++ s.toSexp ++ "\n"
  -- Per package, in table order: its `#types`, `#package` and (when it has
  -- one) `#vars` line, as `go-oracle asts` prints each package entry.
  let pkgLines := Go.Generated.typesTable.map fun (name, ds) =>
    name ++ "#types\t" ++ Go.Surface.typeDeclsToSexp ds ++ "\n" ++
      (match Go.Generated.packageTable.lookup name with
       | some p => name ++ "#package\t" ++ Go.sexpQuote p ++ "\n"
       | none => "") ++
      match Go.Generated.declsTable.lookup name with
      | some ds => name ++ "#vars\t" ++ Go.Surface.stmtsToSexp ds ++ "\n"
      | none => ""
  String.join (sigLines ++ pkgLines)

def main : IO UInt32 := do
  let body := String.join bodyLines
  let decls := declOut Go.Generated.sigTable
  let fn := match (← IO.getEnv "PRINT_ASTS_MUTATE_FN") with
    | none | some "" => none
    | some f => some f
  match (← IO.getEnv "PRINT_ASTS_MUTATE") with
  | none | some "" =>
      IO.print (body ++ decls)
      return 0
  | some "1" =>
      match fn with
      | none =>
          match mutateFirstLit body with
          | some m =>
              IO.print (m ++ decls)
              return 0
          | none =>
              IO.eprintln "print-asts: PRINT_ASTS_MUTATE=1 but no `(lit 1)` to mutate"
              return 1
      | some fn =>
          match mutateFnLit fn bodyLines with
          | some m =>
              IO.print (String.join m ++ decls)
              return 0
          | none =>
              IO.eprintln s!"print-asts: PRINT_ASTS_MUTATE_FN={fn}: no such line, or no `(lit` in it"
              return 1
  | some "swap-params" =>
      match mutateSigs swapFirstTwo fn Go.Generated.sigTable with
      | some (sigs, n, a, b) =>
          IO.eprintln s!"print-asts: PRINT_ASTS_MUTATE=swap-params: {n}#sig: swapped {a} and {b}"
          IO.print (body ++ declOut sigs)
          return 0
      | none =>
          IO.eprintln "print-asts: PRINT_ASTS_MUTATE=swap-params: no signature with two parameter names (or none named by PRINT_ASTS_MUTATE_FN)"
          return 1
  | some "swap-results" =>
      match mutateSigs swapFirstTwoResults fn Go.Generated.sigTable with
      | some (sigs, n, a, b) =>
          IO.eprintln s!"print-asts: PRINT_ASTS_MUTATE=swap-results: {n}#sig: swapped {a} and {b}"
          IO.print (body ++ declOut sigs)
          return 0
      | none =>
          IO.eprintln "print-asts: PRINT_ASTS_MUTATE=swap-results: no signature with two named results (or none named by PRINT_ASTS_MUTATE_FN)"
          return 1
  | some v =>
      IO.eprintln s!"print-asts: unknown PRINT_ASTS_MUTATE={v} (only 1, swap-params and swap-results are defined)"
      return 1
