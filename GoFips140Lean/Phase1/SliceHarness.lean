/-
  Phase1/SliceHarness.lean — running the functions that take or return byte
  slices.

  The link functions of the edwards25519 field and of the fiat curves
  (`edFieldLinkProg`, `p224LinkProg` … `p521LinkProg`), `byteorder` and
  `subtle` take or return `[]byte`. A slice is a heap slice
  (`GoValue.hslice`): a window on an array held in a heap cell. The harnesses
  here run such a function the way Go code calls it:

  * a byte slice argument is a window `a[off : off+len]` on a byte array `a`
    that the harness puts in a heap cell of its own before the call
    (`SArg.sl`); after the call every cell is read back, so a write through
    the slice is seen, and so is a write outside the window;
  * an Element operand is a variable of the caller's frame, passed by
    pointer, as in `runIn` and `runElementAt`;
  * a returned slice is read from the heap after the call (`sliceBytes?`).

  Nothing here is translated or written from Go. Tests/SlicesKAT.lean checks
  these runs against values computed by the Go code itself.
-/
import GoFips140Lean.Phase1.Edwards25519Prog
import GoFips140Lean.Phase1.NistecFiatProg

namespace Go.Phase1.Slices

open Go

/-! ## Byte arrays in heap cells -/

/-- A `[n]byte` array value, as a heap cell holds it. -/
def byteCell (b : List UInt8) : GoValue := .arr (b.map .u8)

/-- The bytes of a `[n]byte` array value, or `none` if it is not one. -/
def bytesOf? : GoValue → Option (List UInt8)
  | .arr es => es.mapM fun
      | .u8 w => some w
      | _ => none
  | _ => none

/-- A state with an empty frame and the heap `h`. -/
def heapState (h : List GoValue) : State :=
  { env := [], store := { arrays := fun _ => #[] }, heap := h }

/-- The bytes a heap slice names in the state `st`. -/
def sliceBytes? (st : State) : GoValue → Option (List UInt8)
  | .hslice c path off len _ =>
      (readRange st c path off len).bind fun vs => vs.mapM fun
        | .u8 w => some w
        | _ => none
  | _ => none

/-- An argument: the slice `a[off : off+len]` of the byte array in heap cell
    `cell`, whose capacity runs to the end of the array as Go's does; or a
    plain value. -/
inductive SArg where
  | sl (cell off len : Nat)
  | val (v : GoValue)

/-- The argument value an `SArg` passes, given the arrays' lengths. -/
def SArg.value (sizes : List Nat) : SArg → GoValue
  | .sl c off len => .hslice c [] off len ((sizes[c]?.getD 0) - off)
  | .val v => v

/-- Run `f` of `prog` with `fuel` on `args`, from a state whose heap holds
    the byte arrays `cells`, one per cell, and nothing else. The value
    returned and every cell's bytes after the call; `none` unless the call
    returns normally and every cell still holds a byte array. -/
def runSlices (prog : Program) (fuel : Nat) (f : String) (cells : List (List UInt8))
    (args : List SArg) : Option (Option GoValue × List (List UInt8)) :=
  match runProg prog fuel f (args.map (SArg.value (cells.map List.length)))
      (heapState (cells.map byteCell)) with
  | .ok (r, st) => (st.heap.mapM bytesOf?).map fun h => (r, h)
  | .error _ => none

/-- A Go panic of the call `f(args)` on the arrays `cells`, told apart from
    any other fault. The evaluator gives one fault for every abnormal stop
    other than running out of fuel (an index out of range as well as an
    unknown function or an ill-typed argument), so the fault alone cannot
    say which happened. A panic therefore counts only when the call stops
    abnormally, not for lack of fuel, AND a control call of the same
    function in the same program, `f(ctlArgs)` on `ctlCells`, which differs
    from it only in the bounds of its slices, returns normally. A missing
    function, a wrong argument kind or a translation that cannot run fails
    the control, so it is never taken for a panic. -/
def slicesPanic (prog : Program) (fuel : Nat) (f : String) (cells : List (List UInt8))
    (args : List SArg) (ctlCells : List (List UInt8)) (ctlArgs : List SArg) : Bool :=
  (match runProg prog fuel f (args.map (SArg.value (cells.map List.length)))
      (heapState (cells.map byteCell)) with
    | .error .outOfFuel => false
    | .error _ => true
    | .ok _ => false)
  && (runSlices prog fuel f ctlCells ctlArgs).isSome

/-! ## `byteorder.LEPutUint64` and `subtle.ConstantTimeCompare` -/

open Go.Phase1.Edwards25519 in
/-- The package `byteorder` linked on its own. -/
def byteorderProg : Program := linkFuncs [edByteorderPkg]

open Go.Phase1.Edwards25519 in
/-- The package `subtle` linked on its own: `ConstantTimeCompare` and
    `ConstantTimeByteEq`, translated from source. -/
def subtleLinkProg : Program := linkFuncs [edSubtlePkg]

/-- `byteorder.LEPutUint64(a[off:off+len], v)` on the array `a`, run in
    `prog` (`byteorderProg`): its bytes after the call, or `none` unless the
    call returns normally. -/
def lePutUint64 (prog : Program) (a : List UInt8) (off len : Nat) (v : UInt64) :
    Option (List UInt8) :=
  match runSlices prog 1 "byteorder.LEPutUint64" [a] [.sl 0 off len, .val (.u64 v)] with
  | some (none, [a']) => some a'
  | _ => none

/-- `byteorder.LEPutUint64(a[off:off+len], v)` panics: it stops abnormally,
    and the same call on an eight-byte window at `off` of `a` padded with
    eight zero bytes returns normally (the control of `slicesPanic`). -/
def lePutUint64Panics (prog : Program) (a : List UInt8) (off len : Nat) (v : UInt64) : Bool :=
  slicesPanic prog 1 "byteorder.LEPutUint64" [a] [.sl 0 off len, .val (.u64 v)]
    [a ++ List.replicate 8 0] [.sl 0 off 8, .val (.u64 v)]

/-- `subtle.ConstantTimeCompare(x, y)`, with `x` and `y` slices
    `(cell, off, len)` of the byte arrays `cells` (the same cell, for an
    aliased call), run in `prog` (`subtleLinkProg`). The `int` it returns;
    `none` unless the call returns normally and leaves every array as it
    was. -/
def ctCompare (prog : Program) (cells : List (List UInt8)) (x y : Nat × Nat × Nat) :
    Option GoValue :=
  match runSlices prog 2 "subtle.ConstantTimeCompare" cells
      [.sl x.1 x.2.1 x.2.2, .sl y.1 y.2.1 y.2.2] with
  | some (some v, cells') => if cells' = cells then some v else none
  | _ => none

-- A run that cannot start is not a panic: an unknown function, and a
-- slice argument where a value is wanted, each fail the control.
#guard slicesPanic byteorderProg 1 "byteorder.NoSuchFunction" [[0, 0, 0, 0]] [.sl 0 0 4]
  [List.replicate 12 0] [.sl 0 0 8] = false
#guard slicesPanic byteorderProg 1 "byteorder.LEPutUint64" [[0, 0, 0, 0]]
  [.val (.u64 1), .val (.u64 1)] [[0, 0, 0, 0]] [.val (.u64 1), .val (.u64 1)] = false
#guard lePutUint64Panics [] [0, 0, 0, 0] 0 4 1 = false
-- A slice too short for it is one.
#guard lePutUint64Panics byteorderProg [0, 0, 0, 0] 0 4 1 = true

/-! ## The edwards25519 field -/

section Field

open Go.Phase1.Edwards25519

/-- The call depth the linked field program needs, plus one spare level.
    The deepest chain is eight calls long, counting the harness's:
    `SqrtRatio` → `Absolute` → `IsNegative` → `Bytes` → `bytes` → `reduce`
    → `carryPropagate` → `carryPropagateGeneric`. `Equal` and `IsNegative`
    need six (`Bytes` → `bytes` → `reduce` → `carryPropagate` →
    `carryPropagateGeneric` below them). The checks at the end of this file
    measure it. -/
def fieldLinkFuel : Nat := 9

/-- Run `f` of `prog`, the linked field program `edFieldLinkProg`, with its
    package variables, on `Element` operands. Each harness below takes the
    program as its first argument, as the fiat harnesses do. -/
def runFieldLink (prog : Program) (vals : List (Vector UInt64 5)) (f : String) (args : List Arg)
    (fuel : Nat := fieldLinkFuel) : Option Outcome :=
  runIn edFieldLinkGlobals prog f (vals.map elementValue) args fuel

/-- `v.Bytes()`: the bytes of the slice it returns. `none` unless the call
    returns normally and leaves `v` unchanged. -/
def fieldBytes (prog : Program) (v : Vector UInt64 5) : Option (List UInt8) := do
  let o ← runFieldLink prog [v] "Element.Bytes" [.ref 0]
  if o.vars = [elementValue v] then sliceBytes? (heapState o.heap) (← o.ret) else none

/-- The value a run returned, provided it left the operands `vals`
    unchanged. -/
def retIfUnchanged (vals : List (Vector UInt64 5)) (o : Outcome) : Option GoValue :=
  if o.vars = vals.map elementValue then o.ret else none

/-- `v.Equal(u)`: the `int` it returns. `none` unless the call leaves `v`
    and `u` unchanged. -/
def fieldEqual (prog : Program) (v u : Vector UInt64 5) : Option GoValue :=
  (runFieldLink prog [v, u] "Element.Equal" [.ref 0, .ref 1]).bind (retIfUnchanged [v, u])

/-- `v.Equal(v)`, one operand passed twice, left unchanged. -/
def fieldEqualSelf (prog : Program) (v : Vector UInt64 5) : Option GoValue :=
  (runFieldLink prog [v] "Element.Equal" [.ref 0, .ref 0]).bind (retIfUnchanged [v])

/-- `v.IsNegative()`: the `int` it returns, with `v` left unchanged. -/
def fieldIsNegative (prog : Program) (v : Vector UInt64 5) : Option GoValue :=
  (runFieldLink prog [v] "Element.IsNegative" [.ref 0]).bind (retIfUnchanged [v])

/-- The limbs of operand 0 after a run that returned a pointer to it. -/
def recvLimbs (o : Outcome) : Option (Vector UInt64 5) :=
  match o.ret, o.vars with
  | some (.ptr ⟨0, x, []⟩), r :: _ => if x = opVar 0 then elementLimbs? r else none
  | _, _ => none

/-- `v.Absolute(u)`: `v`'s limbs after the call, which returns `v`. `none`
    unless `u` is left unchanged. -/
def fieldAbsolute (prog : Program) (v u : Vector UInt64 5) : Option (Vector UInt64 5) :=
  (runFieldLink prog [v, u] "Element.Absolute" [.ref 0, .ref 1]).bind fun o =>
    if o.vars[1]? = some (elementValue u) then recvLimbs o else none

/-- `v.Absolute(v)`. -/
def fieldAbsoluteSelf (prog : Program) (v : Vector UInt64 5) : Option (Vector UInt64 5) :=
  (runFieldLink prog [v] "Element.Absolute" [.ref 0, .ref 0]).bind recvLimbs

/-- `r.SqrtRatio(u, v)`: `r`'s limbs after the call, which returns `r` as
    its first result, and its second result, `wasSquare`. -/
def fieldSqrtRatio (prog : Program) (r u v : Vector UInt64 5) :
    Option (Vector UInt64 5 × GoValue) := do
  let o ← runFieldLink prog [r, u, v] "Element.SqrtRatio" [.ref 0, .ref 1, .ref 2]
  match o.ret with
  | some (.strct [(_, p), (_, w)]) =>
      let l ← recvLimbs { o with ret := some p }
      pure (l, w)
  | _ => none

end Field

/-! ## The fiat curves -/

section Fiat

open Go.Phase1.NistecFiat

/-- The call depth the linked fiat programs need, plus one spare level. The
    deepest chain is five calls long, counting the harness's: `Equal` →
    `Bytes` → `bytes` → `<curve>FromMontgomery` → `<curve>CmovznzU64`;
    `Equal` → `subtle.ConstantTimeCompare` → `subtle.ConstantTimeByteEq` is
    three. The checks at the end of this file measure it. -/
def fiatLinkFuel : Nat := 6

/-- Run `f` of a linked fiat program with fuel `fuel` on pointers to the
    Element operands `vals`, held in the caller's frame: `refs` gives, for
    each argument in turn, the index of the operand it points to. -/
def runFiatLink {n : Nat} (prog : Program) (f : String) (vals : List (Vector UInt64 n))
    (refs : List Nat) (fuel : Nat := fiatLinkFuel) : Except GoPanic (Option GoValue × State) :=
  runProg prog fuel f (refs.map fun i => GoValue.ptr ⟨0, operandVar i, []⟩)
    { env := harnessEnv 0 vals, store := { arrays := fun _ => #[] } }

/-- `e.Bytes()`: the bytes of the slice it returns. `none` unless the call
    returns normally and leaves `e` unchanged. -/
def fiatBytes {n : Nat} (prog : Program) (method : String) (e : Vector UInt64 n) :
    Option (List UInt8) :=
  match runFiatLink prog method [e] [0] with
  | .ok (some r, st) =>
      if st.env.lookup (operandVar 0) = some (elementValue e) then sliceBytes? st r else none
  | _ => none

/-- `e.Equal(t)`: the `int` it returns. `none` unless the call leaves `e`
    and `t` unchanged. -/
def fiatEqual {n : Nat} (prog : Program) (method : String) (e t : Vector UInt64 n) :
    Option GoValue :=
  match runFiatLink prog method [e, t] [0, 1] with
  | .ok (r, st) =>
      if st.env.lookup (operandVar 0) = some (elementValue e)
          && st.env.lookup (operandVar 1) = some (elementValue t) then r else none
  | .error _ => none

/-- `e.Equal(e)`, one operand passed twice, left unchanged. -/
def fiatEqualSelf {n : Nat} (prog : Program) (method : String) (e : Vector UInt64 n) :
    Option GoValue :=
  match runFiatLink prog method [e] [0, 0] with
  | .ok (r, st) => if st.env.lookup (operandVar 0) = some (elementValue e) then r else none
  | .error _ => none

/-- `<curve>InvertEndianness(a[off:off+len])` on the array `a`, in place:
    its bytes after the call. -/
def fiatInvert (prog : Program) (f : String) (a : List UInt8) (off len : Nat) :
    Option (List UInt8) :=
  match runSlices prog 1 f [a] [.sl 0 off len] with
  | some (none, [a']) => some a'
  | _ => none

end Fiat

/-! ## The depth of calls, measured

  With the fuel exactly eight, field `SqrtRatio` returns, and with seven it
  runs out; field `Equal` and `IsNegative` return with six and run out with
  five; fiat `Equal` returns with five and runs out with four. -/

section Depth

open Go.Phase1.Edwards25519 Go.Phase1.NistecFiat

/-- The operands of the field depth checks. -/
def depthField : List GoValue :=
  [#v[0, 0, 0, 0, 0], #v[4, 0, 0, 0, 0], #v[1, 0, 0, 0, 0]].map Edwards25519.elementValue

#guard runPanic edFieldLinkGlobals edFieldLinkProg "Element.SqrtRatio" depthField
  [.ref 0, .ref 1, .ref 2] 8 = none
#guard runPanic edFieldLinkGlobals edFieldLinkProg "Element.SqrtRatio" depthField
  [.ref 0, .ref 1, .ref 2] 7 = some .outOfFuel
#guard runPanic edFieldLinkGlobals edFieldLinkProg "Element.Equal" depthField [.ref 1, .ref 2] 6
  = none
#guard runPanic edFieldLinkGlobals edFieldLinkProg "Element.Equal" depthField [.ref 1, .ref 2] 5
  = some .outOfFuel
#guard runPanic edFieldLinkGlobals edFieldLinkProg "Element.IsNegative" depthField [.ref 1] 6
  = none
#guard runPanic edFieldLinkGlobals edFieldLinkProg "Element.IsNegative" depthField [.ref 1] 5
  = some .outOfFuel

/-- Whether a run of a fiat `Equal` returned a value, ran out of fuel, or
    neither. -/
def fiatDepth : Except GoPanic (Option GoValue × State) → Option Bool
  | .ok (some _, _) => some true
  | .error .outOfFuel => some false
  | _ => none

#guard [ fiatDepth (runFiatLink p224LinkProg "P224Element.Equal"
           [(#v[1, 0, 0, 0] : Vector UInt64 4), #v[2, 0, 0, 0]] [0, 1] 5)
       , fiatDepth (runFiatLink p256LinkProg "P256Element.Equal"
           [(#v[1, 0, 0, 0] : Vector UInt64 4), #v[2, 0, 0, 0]] [0, 1] 5)
       , fiatDepth (runFiatLink p384LinkProg "P384Element.Equal"
           [(#v[1, 0, 0, 0, 0, 0] : Vector UInt64 6), #v[2, 0, 0, 0, 0, 0]] [0, 1] 5)
       , fiatDepth (runFiatLink p521LinkProg "P521Element.Equal"
           [(#v[1, 0, 0, 0, 0, 0, 0, 0, 0] : Vector UInt64 9), #v[2, 0, 0, 0, 0, 0, 0, 0, 0]]
           [0, 1] 5) ] == [some true, some true, some true, some true]
#guard [ fiatDepth (runFiatLink p224LinkProg "P224Element.Equal"
           [(#v[1, 0, 0, 0] : Vector UInt64 4), #v[2, 0, 0, 0]] [0, 1] 4)
       , fiatDepth (runFiatLink p256LinkProg "P256Element.Equal"
           [(#v[1, 0, 0, 0] : Vector UInt64 4), #v[2, 0, 0, 0]] [0, 1] 4)
       , fiatDepth (runFiatLink p384LinkProg "P384Element.Equal"
           [(#v[1, 0, 0, 0, 0, 0] : Vector UInt64 6), #v[2, 0, 0, 0, 0, 0]] [0, 1] 4)
       , fiatDepth (runFiatLink p521LinkProg "P521Element.Equal"
           [(#v[1, 0, 0, 0, 0, 0, 0, 0, 0] : Vector UInt64 9), #v[2, 0, 0, 0, 0, 0, 0, 0, 0]]
           [0, 1] 4) ] == [some false, some false, some false, some false]

end Depth

end Go.Phase1.Slices
