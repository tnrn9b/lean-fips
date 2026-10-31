/-
  Go/Program.lean — programs: tables of functions, and calls between them.

  A program maps function names to bodies. A method is an ordinary entry
  keyed `"<Type>.<Method>"` whose first parameter is the receiver. A call
  looks the callee up, pushes the caller's environment onto the frame stack,
  binds the parameters, runs the body, and pops the caller's frame back,
  keeping whatever the callee wrote into it through pointers.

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
  | n + 1 => fun f args st => do
      let (_, st') ← invoke prog (callWith prog n) f args st
      .ok st'

/-- Run function `f` of `prog` on `args` from state `st`, with `fuel` for the
    call depth: the top-level call itself takes one unit. Returns the value
    `f` returned, if any, and the state after it returned. -/
def runProg (prog : Program) (fuel : Nat) (f : String) (args : List GoValue)
    (st : State) : Except GoPanic (Option GoValue × State) :=
  match fuel with
  | 0 => .error .outOfFuel
  | n + 1 => invoke prog (callWith prog n) f args st

end Go
