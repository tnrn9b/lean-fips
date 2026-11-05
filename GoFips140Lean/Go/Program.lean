/-
  Go/Program.lean — programs: tables of functions, and calls between them.

  A program maps function names to bodies. A method is an ordinary entry
  keyed `"<Type>.<Method>"` whose first parameter is the receiver. A call
  looks the callee up, pushes the caller's environment onto the frame stack,
  binds the parameters, runs the body, and pops the caller's frame back,
  keeping whatever the callee wrote into it through pointers. The heap is
  not popped: cells the callee allocated stay, and the caller sees them
  through any `hptr` the callee returned or stored. The callee's returned
  value goes back to the caller with the state, for `callTo` to write.

  A program made of several packages is one table under package-qualified
  names, built by linking (`linkFuncs`, `linkGlobals`, `runPkgs`, at the
  end of this file).

  Evaluation is a total Lean function, so calls carry FUEL: each call made by
  `callWith prog n` runs its callee with `callWith prog (n - 1)`, and
  `callWith prog 0` refuses with `GoPanic.outOfFuel`. Fuel bounds the call
  depth, not the number of steps. Running out is never `.ok` with a partial
  state: the error propagates through every caller.
-/
import GoFips140Lean.Go.Semantics

namespace Go

/-- A function: its parameters, in order, and its body. A method's receiver
    is its first parameter. The parameter types are recorded but not checked
    against the arguments, as for `runFn`: an argument of the wrong type is
    refused where it is first used. -/
structure GoFunc where
  params : List (String × GoType)
  body : List GoStmt

/-- A program: function names to functions. A method is keyed
    `"P256Element.Add"`. The first entry with a name wins. -/
abbrev Program := List (String × GoFunc)

/-- The last element of a list and the rest, or `none` for the empty list. -/
def unsnoc? {α : Type} : List α → Option (List α × α)
  | [] => none
  | [a] => some ([], a)
  | a :: as => (unsnoc? as).map (fun (init, last) => (a :: init, last))

/-- Run function `f` of `prog` on `args`, with `calls` for the calls its body
    makes. The caller's `env` is pushed onto `frames`, so the callee's frame
    number is one more than the caller's and pointers into the caller's frame
    stay valid; the parameters are bound by name; the body runs; and the
    caller's frame is popped back into `env`, with any writes the callee made
    through pointers. Returns the value the body returned, if any.

    An unknown function, a wrong arity and duplicate parameter names are
    refusals, as in `runFn`. So is a body that takes the address of a local
    it declares more than once (`addrShadowFree`). That check is defensive:
    a pointer names a variable by name, but since a pointer cannot be stored
    (`reqNoPtr`) or returned into its own frame (`reqRet`), it never outlives
    the call it is passed to, so no later declaration could meet it. The
    check keeps "a name means one variable" true syntactically as well.
    `runFn`, which runs with `Calls.none`, does not make it. -/
def invoke (prog : Program) (calls : Calls) (f : String) (args : List GoValue)
    (st : State) : Except GoPanic (Option GoValue × State) := do
  let fn ← reqVal (prog.lookup f)
  let names := fn.params.map Prod.fst
  if !allDistinct names || !addrShadowFree names fn.body then .error .typeError
  else do
    let env ← reqVal (bindParams names args)
    let (st', v) ←
      evalStmts { st with env := env, frames := st.frames ++ [st.env] } fn.body calls
    let (frames, callerEnv) ← reqVal (unsnoc? st'.frames)
    .ok (v, { st' with env := callerEnv, frames := frames })

/-- The `Calls` of a program with `n` units of fuel: a call runs its callee
    with `n - 1`, and with no fuel left a call is `.outOfFuel`. Structurally
    recursive on the fuel. -/
def callWith (prog : Program) : Nat → Calls
  | 0 => fun _ _ _ => .error .outOfFuel
  | n + 1 => fun f args st => invoke prog (callWith prog n) f args st

/-- Run function `f` of `prog` on `args` from state `st`, with `fuel` for the
    call depth: the top-level call itself takes one unit. Returns the value
    `f` returned, if any, and the state after it returned. -/
def runProg (prog : Program) (fuel : Nat) (f : String) (args : List GoValue)
    (st : State) : Except GoPanic (Option GoValue × State) :=
  match fuel with
  | 0 => .error .outOfFuel
  | n + 1 => invoke prog (callWith prog n) f args st

/-! ## Package variables

  A program's package variables are given as a separate list of names and
  initialisers, `List (String × GoExpr)`, so that `Program` stays a plain
  function table and every existing table keeps its meaning. `runProgWith`
  allocates each one in its own heap cell, in order, and records the cell in
  `State.globals`, where `global x` finds it; then it runs the program as
  `runProg` does. With no package variables it is `runProg` from the same
  state.

  An initialiser is evaluated by `evalExpr` in the starting state: it must be
  an ordinary expression, such as a struct literal of constants, and may not
  allocate or name another package variable. Its value may not contain a
  frame pointer (`reqNoPtr`). A duplicate name, an initialiser that does not
  evaluate, and a name already bound in `st.globals` are refusals.

  One initialiser is not an expression's value: a slice literal
  `sliceLit t es`, which here stands for the array literal `[N]t{es}` of a
  package array (`var x = [N]T{…}`, Go/Lower.lean's `Pkg.tables`). The
  variable's cell holds the array of the elements' values, evaluated in
  order (`evalElems`), every one of them of `t`'s kind; `t` must have a zero
  value, and the literal must not be empty. So `global x` is a pointer to
  the array itself, as Go's `&x` is. -/

/-- The value a package variable's cell starts with: the array of a slice
    literal's elements (see the note above), or an expression's value. -/
def initVal (st : State) : GoExpr → Except GoPanic GoValue
  | .sliceLit t es =>
      match evalElems st es, zeroVal t with
      | some (v :: vs), some z =>
          if (v :: vs).all (sameKind z) then .ok (.arr (v :: vs)) else .error .typeError
      | _, _ => .error .typeError
  | e => do reqNoPtr (← reqVal (evalExpr st e))

/-- Allocate the package variables `gs` in the heap of `st`, in order. -/
def allocGlobals (st : State) : List (String × GoExpr) → Except GoPanic State
  | [] => .ok st
  | (x, e) :: gs => do
      if (st.globals.lookup x).isSome then .error .typeError
      else do
        let v ← initVal st e
        allocGlobals
          { st with heap := st.heap ++ [v], globals := (x, st.heap.length) :: st.globals } gs

/-- `runProg`, after allocating the package variables `globals` (see the
    note above). -/
def runProgWith (globals : List (String × GoExpr)) (prog : Program) (fuel : Nat)
    (f : String) (args : List GoValue) (st : State) :
    Except GoPanic (Option GoValue × State) := do
  let st' ← allocGlobals st globals
  runProg prog fuel f args st'

/-! ## Programs made of several packages

  A package is a function table and a list of package variables, each under
  its name within the package. Linking several packages qualifies every name
  with its package's (`subtle.ConstantTimeCompare`,
  `fiat.P256Element.Equal`, `edwards25519.feOne`) and joins the results into
  one `Program` and one list of package variables, so each package keeps its
  own variables and a call into another package is a call by its qualified
  name. Bodies already refer to functions and package variables by their
  qualified names; linking does not rewrite them. Linking that defines a
  qualified function name twice is refused (`runPkgs`), whether by two
  packages of one name or by names that meet across the dot (a function
  `b.F` of package `a` and a function `F` of package `a.b`). -/

/-- A package: its name, its functions and its package variables, each keyed
    by its name within the package. -/
structure GoPackage where
  name : String
  funcs : Program
  globals : List (String × GoExpr) := []

/-- `pkg.x`, the qualified name of `x` in package `pkg`. -/
def qualify (pkg x : String) : String := pkg ++ "." ++ x

/-- The functions of `pkgs`, each under its qualified name, in order. -/
def linkFuncs : List GoPackage → Program
  | [] => []
  | p :: ps => p.funcs.map (fun (f, fn) => (qualify p.name f, fn)) ++ linkFuncs ps

/-- The package variables of `pkgs`, each under its qualified name, in
    order: the merged list `runProgWith` takes. -/
def linkGlobals : List GoPackage → List (String × GoExpr)
  | [] => []
  | p :: ps => p.globals.map (fun (x, e) => (qualify p.name x, e)) ++ linkGlobals ps

/-- Run the function with qualified name `f` of the program the packages
    `pkgs` make, after allocating all their package variables. Duplicate
    package names, and any qualified function name that linking defines
    twice, are refusals. A qualified package variable defined twice is
    refused by `allocGlobals`. -/
def runPkgs (pkgs : List GoPackage) (fuel : Nat) (f : String) (args : List GoValue)
    (st : State) : Except GoPanic (Option GoValue × State) :=
  if !allDistinct (pkgs.map GoPackage.name)
      || !allDistinct ((linkFuncs pkgs).map Prod.fst) then .error .typeError
  else runProgWith (linkGlobals pkgs) (linkFuncs pkgs) fuel f args st

end Go
