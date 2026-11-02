/-
  Phase1/NistecProg.lean — the nistec point functions as four programs.

  One linked `Go.Program` per curve, `p224Prog`, `p256Prog`, `p384Prog` and
  `p521Prog`: the curve's point functions and their helpers, the link
  functions of the curve's linked set in GoFips140Lean/Phase1/NistecSrc.lean
  (the subsections of "Linked functions"), translated with the fiat names
  unqualified, followed by the curve's whole linked fiat field
  (`NistecFiat.p224LinkProg` and the others: the Element methods, every
  function of the curve's `_fiat64.go`, and the package `subtle`). The point
  functions come first; the field's keys are not among theirs, so every
  function the field's own functions call is found where it was.

  Methods are keyed by receiver type (`"P384Point.Add"`, `"P384Element.Mul"`),
  functions by their Go name, as `Go.Program` keys them; nistec's
  `p256Square(e, x, n)` is `nistecP256Square` (its manifest rename), beside
  fiat's `p256Square`. Nothing here is translated or written by hand except
  the tables and the harness.

  Each curve's package variable `_pNNNB`, the constant b, is a heap cell set
  up when the program loads (`loadState`), holding the limbs Go's `pNNNB()`
  leaves (GoFips140Lean/Phase1/NistecVars.lean, generated from Go; checked by
  Tests/NistecVars.lean). The link section types it `*PNNNElement`, and the
  translated `pNNNB()` returns the pointer to that cell.

  The harness, `runNistec`, runs one function of a program the way Go code
  holding the operands on the heap calls it: operand `i` is heap cell `i`,
  the package variables follow them, and each argument is a value, a heap
  pointer `.hptr i []` to an operand among them. A P-256 point holds its
  coordinates as values; a P-224, P-384 or P-521 point holds three pointers
  to Element cells. A point that `NewP384Point` makes is `hptr c [idx 0]`
  (built whole in a fresh one-element cell, see the spec's Amendment 2), so a
  harness reads a point through its path (`readPath`), never as `heap[c]`.
-/
import GoFips140Lean.Go.Program
import GoFips140Lean.Phase1.NistecSrc
import GoFips140Lean.Phase1.NistecFiatProg
import GoFips140Lean.Phase1.NistecVars

namespace Go.Phase1.Nistec

open Go Go.Phase1.Nistec.Src

/-! ## The programs -/

/-- The P-224 point functions, in the order of `nistecP224LinkSigs`. -/
def p224PointFns : Program :=
  [ ("NewP224Point", newP224PointFn)
  , ("P224Point.Set", p224PointSetFn)
  , ("p224B", p224BFn)
  , ("p224Polynomial", p224PolynomialFn)
  , ("P224Point.Add", p224PointAddFn)
  , ("P224Point.Double", p224PointDoubleFn)
  , ("P224Point.Select", p224PointSelectFn) ]

/-- The P-256 point functions and their helper `nistecP256Square`, in the
    order of `nistecP256LinkSigs`. -/
def p256PointFns : Program :=
  [ ("NewP256Point", newP256PointFn)
  , ("P256Point.Set", p256PointSetFn)
  , ("p256B", p256BFn)
  , ("p256Polynomial", p256PolynomialFn)
  , ("P256Point.Add", p256PointAddFn)
  , ("P256Point.Double", p256PointDoubleFn)
  , ("p256AffinePoint.Projective", p256AffinePointProjectiveFn)
  , ("P256Point.AddAffine", p256PointAddAffineFn)
  , ("P256Point.Select", p256PointSelectFn)
  , ("P256Point.Negate", p256PointNegateFn)
  , ("p256AffinePoint.Negate", p256AffinePointNegateFn)
  , ("p256Sqrt", p256SqrtFn)
  , ("nistecP256Square", nistecP256SquareFn) ]

/-- The P-384 point functions and their helper `p384SqrtCandidate`, in the
    order of `nistecP384LinkSigs`. -/
def p384PointFns : Program :=
  [ ("NewP384Point", newP384PointFn)
  , ("P384Point.Set", p384PointSetFn)
  , ("p384B", p384BFn)
  , ("p384Polynomial", p384PolynomialFn)
  , ("P384Point.Add", p384PointAddFn)
  , ("P384Point.Double", p384PointDoubleFn)
  , ("P384Point.Select", p384PointSelectFn)
  , ("p384Sqrt", p384SqrtFn)
  , ("p384SqrtCandidate", p384SqrtCandidateFn) ]

/-- The P-521 point functions and their helper `p521SqrtCandidate`, in the
    order of `nistecP521LinkSigs`. -/
def p521PointFns : Program :=
  [ ("NewP521Point", newP521PointFn)
  , ("P521Point.Set", p521PointSetFn)
  , ("p521B", p521BFn)
  , ("p521Polynomial", p521PolynomialFn)
  , ("P521Point.Add", p521PointAddFn)
  , ("P521Point.Double", p521PointDoubleFn)
  , ("P521Point.Select", p521PointSelectFn)
  , ("p521Sqrt", p521SqrtFn)
  , ("p521SqrtCandidate", p521SqrtCandidateFn) ]

/-- P-224's linked program: its point functions and its linked fiat field. -/
def p224Prog : Program := p224PointFns ++ NistecFiat.p224LinkProg

/-- P-256's linked program. -/
def p256Prog : Program := p256PointFns ++ NistecFiat.p256LinkProg

/-- P-384's linked program. -/
def p384Prog : Program := p384PointFns ++ NistecFiat.p384LinkProg

/-- P-521's linked program. -/
def p521Prog : Program := p521PointFns ++ NistecFiat.p521LinkProg

-- Each point function is under the key lowering gives its signature
-- (`Go.Lower.sigKey`), in the order of its set's signature list, whose first
-- entries are the point functions'; so a call `p256B()`, `t0.Mul(…)` on a
-- point's coordinate or `q.Add(q, q)` that lowering keyed finds the function
-- it means.
#guard ((nistecP224LinkSigs.take 7).mapM Go.Lower.sigKey).toOption == some (p224PointFns.map Prod.fst)
#guard ((nistecP256LinkSigs.take 13).mapM Go.Lower.sigKey).toOption ==
  some (p256PointFns.map Prod.fst)
#guard ((nistecP384LinkSigs.take 9).mapM Go.Lower.sigKey).toOption == some (p384PointFns.map Prod.fst)
#guard ((nistecP521LinkSigs.take 9).mapM Go.Lower.sigKey).toOption == some (p521PointFns.map Prod.fst)

-- The rest of each signature list is the fiat methods the point functions
-- call, each a key of the curve's linked fiat program, which holds the
-- function translated from the same head.
#guard [(nistecP224LinkSigs, 7, NistecFiat.p224LinkProg),
        (nistecP256LinkSigs, 13, NistecFiat.p256LinkProg),
        (nistecP384LinkSigs, 9, NistecFiat.p384LinkProg),
        (nistecP521LinkSigs, 9, NistecFiat.p521LinkProg)].all fun (sigs, k, field) =>
  match (sigs.drop k).mapM Go.Lower.sigKey with
  | .ok ks => ks.all fun n => (field.lookup n).isSome
  | .error _ => false

-- Every key of each linked program is distinct, so `Program.lookup` finds the
-- one function of that name: `nistecP256Square` is not fiat's `p256Square`.
#guard p224Prog.length == 31 && allDistinct (p224Prog.map Prod.fst)
#guard p256Prog.length == 37 && allDistinct (p256Prog.map Prod.fst)
#guard p384Prog.length == 33 && allDistinct (p384Prog.map Prod.fst)
#guard p521Prog.length == 33 && allDistinct (p521Prog.map Prod.fst)
#guard (p256Prog.lookup "p256Square").isSome && (p256Prog.lookup "nistecP256Square").isSome

-- No type of a set's type table (the fiat types and the package's own) is
-- named like the linked package `subtle`, so a method key `T.m` cannot
-- resolve to a function of `subtle`.
#guard [nistecP224LinkTypeTable, nistecP256LinkTypeTable, nistecP384LinkTypeTable,
        nistecP521LinkTypeTable].all fun tt =>
  tt.all fun (n, _) => n != NistecFiat.fiatSubtlePkg.name

-- Each set's type table and the declarations its package is given as written
-- come from the one constant `nistec<Set>LinkTypes`.
#guard nistecP224LinkPkg.decls == nistecP224LinkTypes
#guard nistecP256LinkPkg.decls == nistecP256LinkTypes
#guard nistecP384LinkPkg.decls == nistecP384LinkTypes
#guard nistecP521LinkPkg.decls == nistecP521LinkTypes

/-! ## The package variables -/

/-- P-224's package variables: `_p224B`, from Go's limbs. -/
def p224Vars : List (String × GoValue) :=
  [("_p224B", NistecFiat.elementValue Vars.p224BLimbs)]

/-- P-256's package variables: `_p256B`. -/
def p256Vars : List (String × GoValue) :=
  [("_p256B", NistecFiat.elementValue Vars.p256BLimbs)]

/-- P-384's package variables: `_p384B`. -/
def p384Vars : List (String × GoValue) :=
  [("_p384B", NistecFiat.elementValue Vars.p384BLimbs)]

/-- P-521's package variables: `_p521B`. -/
def p521Vars : List (String × GoValue) :=
  [("_p521B", NistecFiat.elementValue Vars.p521BLimbs)]

-- Each curve's variables are those its link section types, each `*T` with
-- its value a `T`.
#guard p224Vars.map Prod.fst == nistecP224LinkVarTypes.map Prod.fst
#guard p256Vars.map Prod.fst == nistecP256LinkVarTypes.map Prod.fst
#guard p384Vars.map Prod.fst == nistecP384LinkVarTypes.map Prod.fst
#guard p521Vars.map Prod.fst == nistecP521LinkVarTypes.map Prod.fst
#guard [nistecP224LinkVarTypes, nistecP256LinkVarTypes, nistecP384LinkVarTypes,
        nistecP521LinkVarTypes].map (·.map Prod.snd) ==
  ["224", "256", "384", "521"].map fun c => [.ptr (.named none s!"P{c}Element")]

/-! ## The harness -/

/-- The state with the operands `ops` as heap cells 0, 1, … and nothing
    else, the state `Go.allocGlobals` starts from below. -/
def opsState (ops : List GoValue) : State :=
  { env := [], store := { arrays := fun _ => #[] }, heap := ops }

/-- `Go.allocGlobals` with each initialiser's value given rather than an
    expression: each variable in turn gets a new cell at the end of the heap,
    recorded by prepending `(x, cell)` to `State.globals`, so the list comes
    out last variable first, as `allocGlobals` leaves it. A name already
    bound, and a value with a frame pointer in it (`GoValue.hasPtr`, the test
    `reqNoPtr` makes), are refused, as `allocGlobals` refuses them. A fiat
    Element holds an array, which no `GoExpr` literal writes, so
    `allocGlobals` itself cannot load `_pNNNB`; the guards after `runNistec`
    compare the two on variables an expression can write. -/
def allocVals (st : State) : List (String × GoValue) → Option State
  | [] => some st
  | (x, v) :: vs =>
      if (st.globals.lookup x).isSome || v.hasPtr then none
      else allocVals
        { st with heap := st.heap ++ [v], globals := (x, st.heap.length) :: st.globals } vs

/-- The state a run starts from: the operands `ops` as heap cells 0, 1, …,
    then the package variables of `vars`, each in its own cell, in order
    (`allocVals`). `none` if a name repeats or a value holds a frame
    pointer. -/
def loadState (vars : List (String × GoValue)) (ops : List GoValue) : Option State :=
  allocVals (opsState ops) vars

/-- The call depth the deepest function needs, six (`pNNNSqrt` →
    `Equal` → `Bytes` → `bytes` → `<curve>FromMontgomery` →
    `<curve>CmovznzU64`), plus one spare level; measured below. -/
def nistecFuel : Nat := 7

/-- Run function `fn` of `prog` with the package variables `vars`, on the
    arguments `args`, the operands `ops` on the heap (`loadState`). The value
    `fn` returned, if any, and the state after it returned; `none` unless the
    variables load and `fn` returns normally within `fuel`. -/
def runNistec (prog : Program) (vars : List (String × GoValue)) (fn : String)
    (args : List GoValue) (ops : List GoValue := []) (fuel : Nat := nistecFuel) :
    Option (Option GoValue × State) := do
  match runProg prog fuel fn args (← loadState vars ops) with
  | .ok r => some r
  | .error _ => none

/-- The reason a run stopped abnormally, or `none` if it returned; a
    refusal to load the variables is `.typeError`, as `allocGlobals` gives. -/
def nistecPanic (prog : Program) (vars : List (String × GoValue)) (fn : String)
    (args : List GoValue) (ops : List GoValue := []) (fuel : Nat := nistecFuel) :
    Option GoPanic :=
  match loadState vars ops with
  | none => some .typeError
  | some st =>
    match runProg prog fuel fn args st with
    | .ok _ => none
    | .error p => some p

/-- The elements of the heap slice `v` in `st`, as bytes. -/
def sliceBytes (st : State) : GoValue → Option (List UInt8)
  | .hslice c path off len _ => (readRange st c path off len).bind fun vs => vs.mapM fun
      | .u8 b => some b
      | _ => none
  | _ => none

/-- `e.Bytes()` for the Element in heap cell `c` after `vars` and `ops` are
    loaded, in the program `prog` of the curve whose Element type is `ty`:
    the bytes of the slice it returns, provided `e` is left unchanged. -/
def elementBytesAt (prog : Program) (vars : List (String × GoValue)) (ty : String)
    (ops : List GoValue) (c : Nat) : Option (List UInt8) := do
  let (r, st) ← runNistec prog vars s!"{ty}.Bytes" [.hptr c []] ops
  let before ← (← loadState vars ops).heap[c]?
  let after ← st.heap[c]?
  if after == before then sliceBytes st (← r) else none

/-! ### The depth of calls, measured

  `pNNNB()` returns the pointer to its variable's cell, which follows the
  operands. With no operands, `p224B()` is `hptr 0 []`; with two, `hptr 2
  []`.

  `p256Polynomial` calls `Add`, which calls `p256Add`, which calls
  `p256CmovznzU64`: four levels with the harness's call, so four returns and
  three runs out. `p256Sqrt` calls `Equal`, which calls `Bytes`, which calls
  `bytes`, which calls `p256FromMontgomery`, which calls `p256CmovznzU64`:
  six, so six returns and five runs out. -/

#guard (runNistec p224Prog p224Vars "p224B" []).map Prod.fst == some (some (.hptr 0 []))
#guard (runNistec p521Prog p521Vars "p521B" [] [.i64 0, .i64 0]).map Prod.fst ==
  some (some (.hptr 2 []))

/-- An Element operand of `n` limbs, all zero. -/
def zeroElement (n : Nat) : GoValue := NistecFiat.elementValue (Vector.replicate n (0 : UInt64))

#guard nistecPanic p256Prog p256Vars "p256Polynomial" [.hptr 0 [], .hptr 1 []]
  [zeroElement 4, zeroElement 4] 4 = none
#guard nistecPanic p256Prog p256Vars "p256Polynomial" [.hptr 0 [], .hptr 1 []]
  [zeroElement 4, zeroElement 4] 3 = some .outOfFuel
#guard nistecPanic p256Prog p256Vars "p256Sqrt" [.hptr 0 [], .hptr 1 []]
  [zeroElement 4, zeroElement 4] 6 = none
#guard nistecPanic p256Prog p256Vars "p256Sqrt" [.hptr 0 [], .hptr 1 []]
  [zeroElement 4, zeroElement 4] 5 = some .outOfFuel

/-! ### Loading the package variables, against `allocGlobals`

  Each curve's variables have distinct names and no frame pointer, so
  `loadState` accepts them. On variables whose initialisers an expression
  can write, two of them so that their order shows, `loadState` gives the
  heap and `State.globals` that `Go.allocGlobals` gives, after operands; and
  both refuse a repeated name and a frame pointer. -/

#guard [p224Vars, p256Vars, p384Vars, p521Vars].all fun vs =>
  allDistinct (vs.map Prod.fst) && vs.all (fun (_, v) => !v.hasPtr) &&
  (loadState vs [zeroElement 4]).isSome

/-- Two initialisers an expression writes, and their values. -/
def layoutExprs : List (String × GoExpr) :=
  [("_a", .conv .uint64 (.lit 7)), ("_b", .strctLit [("x", .conv .uint64 (.lit 9))])]
def layoutVals : List (String × GoValue) :=
  [("_a", .u64 7), ("_b", .strct [("x", .u64 9)])]

/-- The heap and globals of a state. -/
def layoutOf (st : State) : List GoValue × List (String × Nat) := (st.heap, st.globals)

#guard (loadState layoutVals [zeroElement 4, zeroElement 6]).map layoutOf ==
  (match allocGlobals (opsState [zeroElement 4, zeroElement 6]) layoutExprs with
   | .ok st => some (layoutOf st)
   | .error _ => none)
-- The globals come out last variable first, cells 2 and 3 after two operands.
#guard (loadState layoutVals [zeroElement 4, zeroElement 6]).map (·.globals) ==
  some [("_b", 3), ("_a", 2)]
-- A repeated name, and a frame pointer, are refused by both.
#guard (loadState [("_a", .u64 1), ("_a", .u64 2)] []).isNone &&
  (match allocGlobals (opsState []) [("_a", .conv .uint64 (.lit 1)), ("_a", .conv .uint64 (.lit 2))]
   with | .ok _ => false | .error _ => true)
#guard (loadState [("_a", .ptr ⟨0, "v", []⟩)] []).isNone

end Go.Phase1.Nistec
