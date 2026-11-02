/-
  tools/gen-nistec-lower.lean — run by tools/gen-nistec-lower.sh (`lake env
  lean`), never imported. It prints the body of Tests/NistecLower.lean: for
  each nistec point function and helper of the four programs
  (GoFips140Lean/Phase1/NistecProg.lean), the tree `Go.lowerProgFn` gives it
  today, as a Lean literal, and a theorem that `Go.lowerProgFn`, run on the
  library's own tables, signature and surface, gives exactly that tree.

  The literal is printed with `repr`; the theorem is what checks it, so the
  printed text is not trusted. A later change to the lowering that changes
  a tree makes the theorem fail, and `tools/gen-nistec-lower.sh --check`
  fail, until the file is regenerated and the change is looked at.
-/
import GoFips140Lean.Phase1.NistecProg

open Go Go.Phase1.Nistec

/-- The Lean prefix of a function's generated declarations, from its key:
    the dot removed and the first letter lowered (`P256Point.Add` is
    `p256PointAdd`, `NewP224Point` is `newP224Point`). -/
def prefixOf (key : String) : String :=
  let s := key.replace "." ""
  match s.toList with
  | c :: cs => String.ofList (c.toLower :: cs)
  | [] => s

/-- The four sets: the curve's declaration prefix in NistecSrc and its
    point functions. -/
def sets : List (String × Program) :=
  [("nistecP224", p224PointFns), ("nistecP256", p256PointFns),
   ("nistecP384", p384PointFns), ("nistecP521", p521PointFns)]

def main : IO Unit := do
  for (pre, fns) in sets do
    IO.println s!"/-! ## `{pre}` -/"
    IO.println ""
    for (key, fn) in fns do
      let p := prefixOf key
      let args := s!"{pre}LinkPkg {pre}LinkTypeTable {pre}LinkSigTable {p}Sig {p}Surface"
      IO.println "set_option maxRecDepth 100000 in"
      IO.println s!"/-- What `{key}` lowers to. -/"
      IO.println s!"def {p}Tree : Go.GoFunc :="
      IO.println ("  { params :=\n      " ++ ((repr fn.params).pretty 96).replace "\n" "\n      ")
      IO.println ("  , body :=\n      " ++ ((repr fn.body).pretty 96).replace "\n" "\n      " ++ " }")
      IO.println ""
      IO.println "set_option maxRecDepth 100000 in"
      IO.println s!"#guard decide (Go.lowerProgFn {args} = .ok {p}Tree)"
      IO.println ""
      IO.println "set_option maxRecDepth 100000 in"
      IO.println "set_option maxHeartbeats 800000 in"
      IO.println s!"/-- `{key}`, lowered from its source body with the library's tables. -/"
      IO.println s!"theorem {p}_lower_eq :"
      IO.println s!"    Go.lowerProgFn {args} = .ok {p}Tree := by"
      IO.println "  decide +kernel"
      IO.println ""

#eval main
