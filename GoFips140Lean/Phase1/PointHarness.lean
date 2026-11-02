/-
  Phase1/PointHarness.lean — running the edwards25519 point functions.

  The harnesses here run one function of a linked point program the way Go
  code holding its operands on the heap calls it (`Go.Phase1.Edwards25519.runPointIn`):
  operand `i` is heap cell `i`, each pointer argument names an operand by
  its index, and the package variables `edPointGlobals` are allocated after
  the operands. Every harness takes the program it runs as its first
  argument, so a changed program (tools/points-mutations.sh) can be run on
  the same vectors as `edPointProg`.

  A harness gives the value of EVERY operand after the call, so a vector
  states both the receiver's new value and that the operands Go leaves alone
  are left alone. It gives `none` unless the call returns normally within
  the fuel, leaves the package variables as they were, and, for a method that
  returns its receiver, returns the pointer to the receiver.

  A panic counts only when the run stops with `GoPanic.msg`, which is what
  the evaluator gives for a `panic(…)` the Go source executes and nothing
  else (not running out of fuel, and not a fault of the fragment), AND a
  control call, the same function with the same arguments on initialized
  operands, returns normally. The message is part of the result, so a vector
  states which panic it expects. A table's `SelectInto` with an index out of
  range panics at run time, which the evaluator reports as `.typeError`, so
  `tableStop` counts any stop but running out of fuel, again only with a
  control call that returns.

  Nothing here is translated or written from Go. Tests/PointsKAT.lean and
  Tests/TablesKAT.lean check these runs against values computed by the Go
  code itself.
-/
import GoFips140Lean.Phase1.Edwards25519Prog

namespace Go.Phase1.Points

open Go Go.Phase1.Edwards25519

/-! ## Values -/

/-- A `Point` with coordinates x, y, z, t, from their limbs. -/
def pointV (ls : List (Vector UInt64 5)) : GoValue := elementsValue ["x", "y", "z", "t"] ls

/-- A `projP1xP1` with coordinates X, Y, Z, T. -/
def p1xp1V (ls : List (Vector UInt64 5)) : GoValue := elementsValue ["X", "Y", "Z", "T"] ls

/-- A `projP2` with coordinates X, Y, Z. -/
def p2V (ls : List (Vector UInt64 5)) : GoValue := elementsValue ["X", "Y", "Z"] ls

/-- A `projCached` with coordinates YplusX, YminusX, Z, T2d. -/
def cachedV (ls : List (Vector UInt64 5)) : GoValue :=
  elementsValue ["YplusX", "YminusX", "Z", "T2d"] ls

/-- An `affineCached` with coordinates YplusX, YminusX, T2d. -/
def affineV (ls : List (Vector UInt64 5)) : GoValue :=
  elementsValue ["YplusX", "YminusX", "T2d"] ls

/-! ## The package variables -/

/-- The package variables' values as `Go.runProgWith` allocates them, before
    any call. Each is a struct of limbs, holding no pointer, so its value
    does not depend on the cell it is put in. -/
def pointGlobalsInit : Option (List GoValue) :=
  match allocGlobals (heapOps []) edPointGlobals with
  | .ok st => some st.heap
  | .error _ => none

#guard pointGlobalsInit.map List.length == some edPointGlobals.length

/-- Whether the heap `h` after a call on `n` operands still holds the
    package variables' initial values, in the cells after the operands. -/
def globalsKept (n : Nat) (h : List GoValue) : Bool :=
  match pointGlobalsInit with
  | some gs => (h.drop n).take gs.length == gs
  | none => false

/-! ## The harnesses -/

/-- Run `f` of `prog` on the operands `vals`, pointer argument `k` pointing
    to operand `refs[k]` and `extra` following them. The outcome, provided
    the call returns normally and leaves the package variables as they
    were. -/
def pointRun (prog : Program) (f : String) (vals : List GoValue) (refs : List Nat)
    (extra : List GoValue) : Option Outcome :=
  match runPointIn edPointGlobals prog f vals (refs.map .ref ++ extra.map .val) with
  | some o => if globalsKept vals.length o.heap then some o else none
  | none => none

/-- A method that returns its receiver, `refs[0]`: every operand's value
    after the call, provided it returns the pointer to the receiver. -/
def pointCall (prog : Program) (f : String) (vals : List GoValue) (refs : List Nat)
    (extra : List GoValue) : Option (List GoValue) :=
  match pointRun prog f vals refs extra with
  | some { ret := some (.hptr c []), vars := vs, .. } => if refs.head? = some c then some vs else none
  | _ => none

/-- A method that returns a value (`Point.Equal`'s `int`): the value, and
    every operand's value after the call. -/
def pointCallRet (prog : Program) (f : String) (vals : List GoValue) (refs : List Nat)
    (extra : List GoValue) : Option (GoValue × List GoValue) :=
  match pointRun prog f vals refs extra with
  | some { ret := some r, vars := vs, .. } => some (r, vs)
  | _ => none

/-- A function with no operands that returns a pointer to a new cell
    (`NewIdentityPoint`): the value of that cell. -/
def pointNew (prog : Program) (f : String) : Option GoValue :=
  match pointRun prog f [] [] [] with
  | some { ret := some (.hptr c []), heap := h, .. } => h[c]?
  | _ => none

/-- The message of the panic of `f` on `vals`. `none` unless the run stops
    with a `panic` of the Go source and the control call, the same call on
    `ctlVals`, returns normally. -/
def pointPanic (prog : Program) (f : String) (vals : List GoValue) (refs : List Nat)
    (extra : List GoValue) (ctlVals : List GoValue) : Option String :=
  match runPointPanicIn edPointGlobals prog f vals (refs.map .ref ++ extra.map .val) with
  | some (.msg s) => if (pointRun prog f ctlVals refs extra).isSome then some s else none
  | _ => none

/-! ### The tables

  A table method returns nothing (`FromP3`, `SelectInto`). `tableCall`
  gives every operand's value after the call, so a vector states both what
  the method writes (the table `FromP3` fills, the element `SelectInto`
  copies into `dest`) and that the operand Go leaves alone (`q`, or the
  table) is left alone.

  `SelectInto` with an index out of range is a Go run-time panic, not a
  `panic(…)` of the source, and the evaluator gives it as `.typeError` (an
  index out of range is `none` in an expression; see the reading of
  `GoPanic` in Semantics.lean), never `.msg`. So `tableStop` counts any
  abnormal stop but running out of fuel, and only when a control call, the
  same call with the plain arguments `ctlExtra` (an index in range) on the
  same operands, returns normally: a fault of the fragment, or a function
  that cannot start, fails the control too. The reason is part of the
  result, so a vector states which stop it expects. -/

/-- A method that returns nothing: every operand's value after the call,
    provided it returns normally and leaves the package variables as they
    were. -/
def tableCall (prog : Program) (f : String) (vals : List GoValue) (refs : List Nat)
    (extra : List GoValue) : Option (List GoValue) :=
  match pointRun prog f vals refs extra with
  | some { ret := none, vars := vs, .. } => some vs
  | _ => none

/-- The reason the call of `f` on `vals` stopped, with the plain arguments
    `extra`: `none` unless it stopped abnormally, not for lack of fuel
    (`fuel`, for the call that stops only), and the control call with
    `ctlExtra` returns normally. -/
def tableStop (prog : Program) (f : String) (vals : List GoValue) (refs : List Nat)
    (extra ctlExtra : List GoValue) (fuel : Nat := edPointFuel) : Option GoPanic :=
  match runPointPanicIn edPointGlobals prog f vals (refs.map .ref ++ extra.map .val) fuel with
  | some .outOfFuel => none
  | some p => if (tableCall prog f vals refs ctlExtra).isSome then some p else none
  | none => none

/-! ### `checkInitialized`, called directly

  `checkInitialized(points ...*Point)` takes the slice of its arguments.
  A Go call `checkInitialized(p, q)` builds it as a new array `[p, q]`
  (`GoExpr.sliceLit`, a heap cell); here the array is the cell after the
  operands, holding pointer `refs[k]` to an operand at index `k`, and the
  argument is the slice of all of it. -/

/-- The heap and the argument of a direct call of `checkInitialized`. -/
def checkInitArgs (vals : List GoValue) (refs : List Nat) : List GoValue × GoValue :=
  (vals ++ [.arr (refs.map fun i => .hptr i [])],
   .hslice vals.length [] 0 refs.length refs.length)

/-- Run `checkInitialized` of `prog` on the slice of pointers `refs` to the
    operands `vals`. -/
def checkInitRun (prog : Program) (vals : List GoValue) (refs : List Nat) :
    Except GoPanic (Option GoValue × State) :=
  let (h, a) := checkInitArgs vals refs
  runProgWith edPointGlobals prog edPointFuel "checkInitialized" [a] (heapOps h)

/-- Every operand's value after `checkInitialized` returns, which returns
    nothing; `none` unless the package variables are left as they were. -/
def checkInit (prog : Program) (vals : List GoValue) (refs : List Nat) :
    Option (List GoValue) :=
  match checkInitRun prog vals refs with
  | .ok (none, st) =>
      if globalsKept (vals.length + 1) st.heap then some (st.heap.take vals.length) else none
  | _ => none

/-- The message of the panic of `checkInitialized` on `vals`, provided the
    control call on `ctlVals` returns normally. -/
def checkInitPanic (prog : Program) (vals : List GoValue) (refs : List Nat)
    (ctlVals : List GoValue) : Option String :=
  match checkInitRun prog vals refs with
  | .error (.msg s) => if (checkInit prog ctlVals refs).isSome then some s else none
  | _ => none

/-! ## A program without `Element.Invert`

  `Element.Invert` is too dear for the kernel (one run passes 16 GB), so the
  vectors the kernel checks must not run it. `withoutInvert prog` is `prog`
  with `Element.Invert` taken out: a run that reaches it stops (an unknown
  function), so a vector that still holds on it does not run `Invert`. -/

/-- `prog` without `Element.Invert`. -/
def withoutInvert (prog : Program) : Program := prog.filter (·.1 != "Element.Invert")

#guard (withoutInvert edPointProg).length + 1 == edPointProg.length

-- `affineCached.FromP3` inverts Z: it returns on `edPointProg` and stops
-- without `Invert`.
#guard (pointCall edPointProg "affineCached.FromP3" [affineV (List.replicate 3 #v[0, 0, 0, 0, 0]),
  pointValue Go.Phase1.Edwards25519.PointVars.generatorLimbs] [0, 1] []).isSome
#guard (pointCall (withoutInvert edPointProg) "affineCached.FromP3"
  [affineV (List.replicate 3 #v[0, 0, 0, 0, 0]),
   pointValue Go.Phase1.Edwards25519.PointVars.generatorLimbs] [0, 1] []).isNone

/-! ## The harnesses refuse what is not a Go panic

  Running out of fuel is not a panic, nor is a call that cannot start (an
  unknown function, or a control that fails too). -/

/-- The generator, as an operand. -/
def hG : GoValue := pointValue Go.Phase1.Edwards25519.PointVars.generatorLimbs

/-- The zero `Point`, not initialized, as an operand. -/
def hU : GoValue := pointV (List.replicate 4 #v[0, 0, 0, 0, 0])

#guard pointPanic edPointProg "Point.Negate" [hG, hU] [0, 1] [] [hG, hG]
  = some "edwards25519: use of uninitialized Point"
-- A control that panics as well: not counted.
#guard pointPanic edPointProg "Point.Negate" [hG, hU] [0, 1] [] [hG, hU] = none
-- An unknown function: not counted.
#guard pointPanic edPointProg "Point.NoSuchMethod" [hG, hU] [0, 1] [] [hG, hG] = none
-- Out of fuel: a run that stops for lack of fuel gives `.outOfFuel`, never
-- `.msg`, so `pointPanic` does not count it (`Point.Add` with no fuel).
#guard (match runPointPanicIn edPointGlobals edPointProg "Point.Add" [hG, hG, hG]
    [.ref 0, .ref 1, .ref 2] 0 with
  | some .outOfFuel => true
  | _ => false)
#guard checkInitPanic edPointProg [hU] [0] [hG] = some "edwards25519: use of uninitialized Point"
#guard checkInitPanic edPointProg [hU] [0] [hU] = none
#guard checkInit edPointProg [hG] [0, 0] = some [hG]
-- `pointCall` needs the receiver pointer back: `Equal` returns an `int`, refused.
#guard (pointCall edPointProg "Point.Set" [hU, hG] [0, 1] []).isSome
#guard pointCall edPointProg "Point.Equal" [hG, hG] [0, 1] [] = none

-- `SelectInto` out of range: x = -3 (`-3/2` is -1) and x = 16 stop, and the
-- control with x = 1 returns. Not counted: a control out of range too, an
-- unknown function, a run out of fuel, or `tableCall` of a method that
-- returns a value.
#guard tableStop edPointProg "nafLookupTable5.SelectInto" naf5Ops [0, 1] [.i8 (-3)] [.i8 1]
  = some .typeError
#guard tableStop edPointProg "nafLookupTable5.SelectInto" naf5Ops [0, 1] [.i8 16] [.i8 1]
  = some .typeError
#guard tableStop edPointProg "nafLookupTable5.SelectInto" naf5Ops [0, 1] [.i8 (-3)] [.i8 16]
  = none
#guard tableStop edPointProg "nafLookupTable5.NoSuchMethod" naf5Ops [0, 1] [.i8 (-3)] [.i8 1]
  = none
#guard tableStop edPointProg "nafLookupTable5.FromP3" [projTable0, hG] [0, 1] [] [] (fuel := 7)
  = none
#guard tableCall edPointProg "nafLookupTable5.SelectInto" naf5Ops [0, 1] [.i8 1]
  = some [naf5K, cachedK 0]
#guard tableCall edPointProg "Point.Set" [hU, hG] [0, 1] [] = none

end Go.Phase1.Points
