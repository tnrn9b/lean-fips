/-
  Phase1/NistecHarness.lean — running the nistec point functions on points.

  The harnesses here run one function of a curve's linked program
  (`p224Prog`, `p256Prog`, `p384Prog`, `p521Prog`,
  GoFips140Lean/Phase1/NistecProg.lean) the way Go code holding its operands
  on the heap calls it (`runNistec`): operand `i` is heap cell `i`, each
  pointer argument names an operand by its index, and the curve's package
  variable `_pNNNB` follows. Every harness takes the program it runs as its
  first argument, so a changed program (tools/nistec-mutations.sh) can be run
  on the same vectors.

  An operand is written as its value with every coordinate an Element
  (`nPoint`, `nAffine`, `nElem`). A P-256 point holds its coordinates as
  values, so that is the value in its cell. A P-224, P-384 or P-521 point
  holds three pointers: there the harness puts each point operand's x, y and
  z in three cells of their own, after all the operands, and the point's
  cell holds the three pointers, as three `new` calls leave it in Go. After
  the call each operand is read back the same way, every pointer field read
  through its path (`viewOf`), never as a cell on its own: a point that
  `NewP384Point` makes is `hptr c [idx 0]`, a struct inside a fresh cell
  (the spec's Amendment 2).

  A harness gives the value of EVERY operand after the call, so a vector
  states both what the call writes and that the operands Go leaves alone are
  left alone. It gives `none` unless the call returns normally within the
  fuel, leaves `_pNNNB` as it was (no target writes through b), leaves every
  pointer-field point naming the coordinate cells it named, and, for a
  method that returns its receiver, returns the pointer to the receiver.

  Nothing here is translated or written from Go. Tests/NistecKAT.lean checks
  these runs against values computed by the Go code itself.
-/
import GoFips140Lean.Phase1.NistecProg

namespace Go.Phase1.Nistec

open Go

/-! ## Curves and values -/

/-- A curve as the harnesses run it: its package variables, and whether its
    points hold their coordinates through pointers. -/
structure NCurve where
  vars : List (String × GoValue)
  ptrs : Bool

/-- P-224: points of pointers. -/
def c224 : NCurve := ⟨p224Vars, true⟩
/-- P-256: points of values. -/
def c256 : NCurve := ⟨p256Vars, false⟩
/-- P-384: points of pointers. -/
def c384 : NCurve := ⟨p384Vars, true⟩
/-- P-521: points of pointers. -/
def c521 : NCurve := ⟨p521Vars, true⟩

/-- An Element holding the limbs `l`, x[0] first: Go's `PNNNElement{x}`. -/
def nElem (l : List UInt64) : GoValue := .strct [("x", .arr (l.map .u64))]

/-- A point with coordinates x, y, z, each an Element, from their limbs. -/
def nPoint (ls : List (List UInt64)) : GoValue := .strct (["x", "y", "z"].zip (ls.map nElem))

/-- A `p256AffinePoint` with coordinates x, y. -/
def nAffine (ls : List (List UInt64)) : GoValue := .strct (["x", "y"].zip (ls.map nElem))

-- `nElem` is the Element value the fiat programs use.
#guard nElem [1, 2, 3, 4] == NistecFiat.elementValue #v[1, 2, 3, 4]

/-! ## The heap a call starts from -/

/-- The cells of a curve whose points hold pointers: each operand written
    `.strct [x, y, z]` becomes a struct of three pointers to cells `base`,
    `base + 1`, `base + 2`, which hold its coordinates, and each next point
    takes the three cells after. The operands' cells, and the coordinate
    cells in order. -/
def ptrLayout (base : Nat) : List GoValue → List GoValue × List GoValue
  | [] => ([], [])
  | v :: vs =>
    match v with
    | .strct [("x", x), ("y", y), ("z", z)] =>
      let (cs, es) := ptrLayout (base + 3) vs
      (.strct [("x", .hptr base []), ("y", .hptr (base + 1) []), ("z", .hptr (base + 2) [])] :: cs,
       x :: y :: z :: es)
    | _ =>
      let (cs, es) := ptrLayout base vs
      (v :: cs, es)

/-- The operands as heap cells: operand `i` in cell `i`; on a curve whose
    points hold pointers, the coordinate cells follow all the operands. -/
def layoutOps (ptrs : Bool) (ops : List GoValue) : List GoValue :=
  if ptrs then
    let (cs, es) := ptrLayout ops.length ops
    cs ++ es
  else ops

/-! ## Reading an operand back -/

/-- A field's value, read through it if it is a heap pointer. -/
def derefField (h : List GoValue) : GoValue → Option GoValue
  | .hptr c p => do readPath (← h[c]?) p
  | v => some v

/-- A value with every field that is a heap pointer replaced by the value it
    points to: a point of pointers reads as the point of values it stands
    for, and a point of values as itself. -/
def viewOf (h : List GoValue) : GoValue → Option GoValue
  | .strct fs => do
      let gs ← fs.mapM fun (f, v) => do pure (f, ← derefField h v)
      pure (.strct gs)
  | v => some v

/-- The cells a value's pointer fields name. -/
def fieldCells : GoValue → List Nat
  | .strct fs => fs.filterMap fun
      | (_, .hptr c _) => some c
      | _ => none
  | _ => []

/-- No number appears twice. -/
def natsDistinct : List Nat → Bool
  | [] => true
  | n :: ns => !ns.contains n && natsDistinct ns

/-- Whether every operand cell the layout `h` wrote a point of pointers
    into (one where `h` differs from `ops`) still holds the same pointers in
    the heap `after`. -/
def ptrsKept (ops h after : List GoValue) : Bool :=
  (List.range ops.length).all fun i => h[i]? == ops[i]? || after[i]? == h[i]?

/-! ## The harnesses -/

/-- What a call left: the value it returned, every operand's value read back
    (`viewOf`), and the heap. -/
structure NOut where
  ret : Option GoValue
  vals : List GoValue
  heap : List GoValue

/-- Run `f` of `prog` on the operands `ops` of curve `cv`, pointer argument
    `k` pointing to operand `refs[k]` and the plain arguments `extra`
    following them. The outcome, provided the call returns normally, leaves
    `_pNNNB` as it was, and leaves each operand that is a point of pointers
    naming the same coordinate cells. -/
def nRun (prog : Program) (cv : NCurve) (f : String) (ops : List GoValue) (refs : List Nat)
    (extra : List GoValue) : Option NOut := do
  let h := layoutOps cv.ptrs ops
  let (r, st) ← runNistec prog cv.vars f (refs.map (.hptr · []) ++ extra) h
  if (st.heap.drop h.length).take cv.vars.length != cv.vars.map Prod.snd then none
  else if !ptrsKept ops h st.heap then none
  else
    let vs ← (st.heap.take ops.length).mapM (viewOf st.heap)
    pure { ret := r, vals := vs, heap := st.heap }

/-- A method that returns its receiver, `refs[0]` (or `pNNNPolynomial`,
    which returns its first argument): every operand's value after the call,
    provided it returns the pointer to the receiver. -/
def nCall (prog : Program) (cv : NCurve) (f : String) (ops : List GoValue) (refs : List Nat)
    (extra : List GoValue) : Option (List GoValue) := do
  let o ← nRun prog cv f ops refs extra
  match o.ret, refs.head? with
  | some (.hptr c []), some r => if c == r then some o.vals else none
  | _, _ => none

/-- A function that returns a value (`pNNNSqrt`'s `bool`): the value, and
    every operand's value after the call. -/
def nCallRet (prog : Program) (cv : NCurve) (f : String) (ops : List GoValue) (refs : List Nat)
    (extra : List GoValue) : Option (GoValue × List GoValue) := do
  let o ← nRun prog cv f ops refs extra
  match o.ret with
  | some v => some (v, o.vals)
  | none => none

/-- A function that returns a pointer to a point it made
    (`p256AffinePoint.Projective`, `NewPNNNPoint`): the point, read through
    the pointer's path and its fields (`viewOf`), and every operand's value
    after the call. `none` unless the point is in a cell made by the call
    (after the operands, their coordinates and the package variables), and,
    on a curve whose points hold pointers, its three fields name three
    distinct cells. -/
def nFresh (prog : Program) (cv : NCurve) (f : String) (ops : List GoValue) (refs : List Nat)
    (extra : List GoValue) : Option (GoValue × List GoValue) := do
  let o ← nRun prog cv f ops refs extra
  match o.ret with
  | some (.hptr c path) =>
    if c < (layoutOps cv.ptrs ops).length + cv.vars.length then none
    else
      let p ← readPath (← o.heap[c]?) path
      let cs := fieldCells p
      if cv.ptrs && !(cs.length == 3 && natsDistinct cs) then none
      else some (← viewOf o.heap p, o.vals)
  | _ => none

/-- A function with no operands that returns a new point (`NewPNNNPoint`):
    the point (`nFresh`). -/
def nNew (prog : Program) (cv : NCurve) (f : String) : Option GoValue :=
  (nFresh prog cv f [] [] []).map Prod.fst

/-! ## What the harnesses check

  Two P-384 points of pointers, and a P-256 point of values. -/

/-- Points whose coordinates are small field elements in the Montgomery
    domain (not on the curve; enough to see where each value goes). -/
def hA : GoValue := nPoint [[1, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0], [3, 0, 0, 0, 0, 0]]
def hB : GoValue := nPoint [[4, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0], [6, 0, 0, 0, 0, 0]]

-- The layout: each point's cell holds pointers to its own three coordinate
-- cells, after both operands.
#guard layoutOps true [hA, hB] ==
  [ .strct [("x", .hptr 2 []), ("y", .hptr 3 []), ("z", .hptr 4 [])]
  , .strct [("x", .hptr 5 []), ("y", .hptr 6 []), ("z", .hptr 7 [])]
  , nElem [1, 0, 0, 0, 0, 0], nElem [2, 0, 0, 0, 0, 0], nElem [3, 0, 0, 0, 0, 0]
  , nElem [4, 0, 0, 0, 0, 0], nElem [5, 0, 0, 0, 0, 0], nElem [6, 0, 0, 0, 0, 0] ]
#guard layoutOps false [hA, hB] == [hA, hB]
-- Read back, the operands are what was given.
#guard ((layoutOps true [hA, hB]).take 2).mapM (viewOf (layoutOps true [hA, hB])) == some [hA, hB]

-- `Set` copies through the pointers: the receiver's coordinate cells now
-- hold `hB`'s values, and `hB` is left alone.
#guard nCall p384Prog c384 "P384Point.Set" [hA, hB] [0, 1] [] = some [hB, hB]
-- `Select` with the receiver aliased: `q.Select(q, b, 0)` is `b`.
#guard nCall p384Prog c384 "P384Point.Select" [hA, hB] [0, 0, 1] [.i64 0] = some [hB, hB]
#guard nCall p384Prog c384 "P384Point.Select" [hA, hB] [0, 0, 1] [.i64 1] = some [hA, hB]
-- The receiver may be any operand: `b.Set(a)`.
#guard nCall p384Prog c384 "P384Point.Set" [hA, hB] [1, 0] [] = some [hA, hA]
-- `nCall` needs the receiver back: `Equal` returns an `int`, refused, which
-- `nCallRet` gives.
#guard nCall p384Prog c384 "P384Element.Equal" [nElem [1, 0, 0, 0, 0, 0], nElem [1, 0, 0, 0, 0, 0]]
  [0, 1] [] = none
#guard nCallRet p384Prog c384 "P384Element.Equal"
  [nElem [1, 0, 0, 0, 0, 0], nElem [1, 0, 0, 0, 0, 0]] [0, 1] [] =
  some (.i64 1, [nElem [1, 0, 0, 0, 0, 0], nElem [1, 0, 0, 0, 0, 0]])

-- `NewP384Point` is the point at infinity (0, 1, 0) in three distinct cells
-- of its own, read through `hptr c [idx 0]`.
#guard (match nRun p384Prog c384 "NewP384Point" [] [] [] with
  | some { ret := some (.hptr _ [.idx 0]), .. } => true
  | _ => false)
#guard (nNew p384Prog c384 "NewP384Point").isSome
#guard (nNew p256Prog c256 "NewP256Point").isSome

-- A program that writes through `_p384B` is refused: here `Set` with its
-- argument named as b's cell (cell 8, after two operands and their six
-- coordinates) would write b, and `nRun` refuses the run. A run that writes
-- only the operands passes.
#guard (runNistec p384Prog c384.vars "P384Element.Set" [.hptr 8 [], .hptr 2 []]
  (layoutOps true [hA, hB])).isSome
#guard nRun p384Prog c384 "P384Element.Set" [hA, hB] [8, 2] [] |>.isNone
#guard nRun p384Prog c384 "P384Element.Set" [hA, hB] [2, 5] [] |>.isSome

-- A heap after the call in which a point's pointer fields name other cells
-- is refused (`ptrsKept`): here point 0's cell names point 1's coordinates.
-- A point of values may change.
#guard ptrsKept [hA, hB] (layoutOps true [hA, hB]) (layoutOps true [hA, hB])
#guard !ptrsKept [hA, hB] (layoutOps true [hA, hB])
  ((layoutOps true [hA, hB]).set 0 ((layoutOps true [hA, hB]).getD 1 (.u8 0)))
#guard ptrsKept [hA, hB] [hA, hB] [hB, hB]

/-! ## Programs without the dear functions

  The vectors the kernel checks must not run a square root
  (`pNNNSqrt`, `pNNNSqrtCandidate`, and `nistecP256Square`, which only
  `p256Sqrt` calls), nor an inversion (`PNNNElement.Invert`) or a table's
  `FromP3`. No linked program holds an inversion or a `FromP3` (the guards
  below list every key `dearKey` names); `withoutDear prog` is `prog` with
  the others taken out, so a run that reaches one stops (an unknown
  function), and a vector that still holds on it does not run them. -/

/-- A key of a function the kernel must not run. -/
def dearKey (k : String) : Bool :=
  k.endsWith "Sqrt" || k.endsWith "SqrtCandidate" || k == "nistecP256Square" ||
  k.endsWith ".Invert" || k.endsWith "FromP3"

/-- `prog` without the functions `dearKey` names. -/
def withoutDear (prog : Program) : Program := prog.filter fun (k, _) => !dearKey k

#guard (p224Prog.filter (dearKey ·.1)).map Prod.fst == []
#guard (p256Prog.filter (dearKey ·.1)).map Prod.fst == ["p256Sqrt", "nistecP256Square"]
#guard (p384Prog.filter (dearKey ·.1)).map Prod.fst == ["p384Sqrt", "p384SqrtCandidate"]
#guard (p521Prog.filter (dearKey ·.1)).map Prod.fst == ["p521Sqrt", "p521SqrtCandidate"]

-- `p256Sqrt` returns on `p256Prog` and stops without its square roots.
#guard (runNistec p256Prog p256Vars "p256Sqrt" [.hptr 0 [], .hptr 1 []]
  [zeroElement 4, zeroElement 4]).isSome
#guard (runNistec (withoutDear p256Prog) p256Vars "p256Sqrt" [.hptr 0 [], .hptr 1 []]
  [zeroElement 4, zeroElement 4]).isNone

end Go.Phase1.Nistec
