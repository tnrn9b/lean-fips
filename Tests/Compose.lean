import GoFips140Lean.Gate.P256Any
import GoFips140Lean.Gate.P521MulRows
import GoFips140Lean.Compose.RelocAlloc

/-! # Patched calls, the any-state Element methods, and `grind`

  1. `stubbed` agrees with `callWith` on concrete calls: from the state the
     P-256 gate's harness builds (frame pointers, where the stubs decline),
     and from a state with frames below the call, unrelated heap cells
     before the operands, and operands inside point structs (heap pointers,
     where the stubs answer), with and without aliasing.
  2. The stubs decline where they must: too little fuel, a frame pointer, a
     `Select` condition other than 0 or 1, overlapping operands.
  3. Straight-line blocks: a list run as two halves is the list run whole,
     and row 1 of P-521's `p521Mul` run from a state with unrelated
     bindings, frames, heap cells, package variables and store, its `arg2`
     a heap pointer, leaves `montRow` of the operands.
  4. `grind` proves the closed form of the Z coordinate of Algorithm 4 of
     Renes, Costello and Batina (eprint 2015/1060), the complete addition for
     a = -3, over `Int` and over `Fin p` for the P-256 prime. -/

namespace Tests.Compose

open Go Go.Compose Go.Arith Go.Phase1.NistecFiat Go.Gate.P256Any

/-! ## `stubbed` and `callWith` on concrete calls -/

/-- What a call's outcome says, in a comparable form: the returned value, the
    heap, the environment and the frames, or `none` if it did not return. -/
def outcome (r : Except GoPanic (Option GoValue × State)) :
    Option (Option GoValue × List GoValue × List (String × GoValue) × List (List (String × GoValue))) :=
  match r with
  | .ok (v, st) => some (v, st.heap, st.env, st.frames)
  | .error _ => none

def tv (k : UInt64) : Vector UInt64 4 := #v[k, k + 1, k + 2, k + 3]

/-- A P-256 point of values with coordinates `tv x`, `tv y`, `tv z`. -/
def pt (x y z : UInt64) : GoValue :=
  .strct [("x", elementValue (tv x)), ("y", elementValue (tv y)), ("z", elementValue (tv z))]

/-- A state with two frames below the caller, a caller environment, two
    unrelated heap cells, a point in cell 2, a lone Element in cell 3 and a
    point in cell 4. -/
def bigState : State :=
  { env := [("w", .u64 1)], store := ⟨fun _ => #[]⟩,
    frames := [[("z", .u64 7)], [("y", .u8 3)]],
    heap := [.u8 9, .strct [("junk", .u64 5)], pt 1 5 9, elementValue (tv 13), pt 17 21 25] }

def agree (f : String) (args : List GoValue) (st : State) : Bool :=
  outcome (stubbed p256LinkProg p256ElemStubs fiatFuel f args st) ==
    outcome (callWith p256LinkProg fiatFuel f args st)

def fires (f : String) (args : List GoValue) (st : State) : Bool :=
  ((p256ElemStubs.lookup f).bind fun s => s (fiatFuel - 1) args st).isSome

-- The harness state of the gate: the receiver and operands are frame
-- variables, the pointers frame pointers. The stubs decline and the call runs
-- the body, so the two agree trivially.
def harness : State :=
  { env := [("v0", elementValue (tv 1)), ("v1", elementValue (tv 5)), ("v2", elementValue (tv 9))],
    store := ⟨fun _ => #[]⟩ }
def hargs : List GoValue := [.ptr ⟨0, "v0", []⟩, .ptr ⟨0, "v1", []⟩, .ptr ⟨0, "v2", []⟩]
#guard !fires "P256Element.Mul" hargs harness
#guard agree "P256Element.Mul" hargs harness
#guard (outcome (stubbed p256LinkProg p256ElemStubs fiatFuel "P256Element.Mul" hargs harness)).isSome
-- The method's own body run with patched calls for the calls it makes.
#guard outcome (invoke p256LinkProg (stubbed p256LinkProg p256ElemStubs fiatFuel) "P256Element.Mul"
    hargs harness) ==
  outcome (invoke p256LinkProg (callWith p256LinkProg fiatFuel) "P256Element.Mul" hargs harness)

-- The big state: `t.Mul(p.x, q.y)` with the receiver the lone Element in
-- cell 3, `p` the point in cell 2 and `q` the point in cell 4. The stub
-- answers, and its answer is the run's.
def mulArgs : List GoValue := [.hptr 3 [], .hptr 2 [.fld "x"], .hptr 4 [.fld "y"]]
#guard fires "P256Element.Mul" mulArgs bigState
#guard agree "P256Element.Mul" mulArgs bigState
#guard outcome (invoke p256LinkProg (stubbed p256LinkProg p256ElemStubs fiatFuel) "P256Element.Mul"
    mulArgs bigState) ==
  outcome (invoke p256LinkProg (callWith p256LinkProg fiatFuel) "P256Element.Mul" mulArgs bigState)
-- The receiver now holds the Montgomery product, and nothing else changed.
#guard (outcome (stubbed p256LinkProg p256ElemStubs fiatFuel "P256Element.Mul" mulArgs bigState)).map
    (fun o => o.2.1) ==
  some [.u8 9, .strct [("junk", .u64 5)], pt 1 5 9,
    elementValue (montMul Curves.p256.p 1 (tv 1) (tv 21)), pt 17 21 25]
-- Two fields of one point: `t.Add(p.x, p.y)`.
#guard fires "P256Element.Add" [.hptr 3 [], .hptr 2 [.fld "x"], .hptr 2 [.fld "y"]] bigState
#guard agree "P256Element.Add" [.hptr 3 [], .hptr 2 [.fld "x"], .hptr 2 [.fld "y"]] bigState
-- Aliased: `p.x.Mul(p.x, p.x)`, `p.z.Sub(p.z, q.x)`, `p.y.Square(p.y)`,
-- `p.x.Select(p.x, q.z, 1)` and `p.x.Select(q.z, p.x, 0)`.
#guard fires "P256Element.Mul" [.hptr 2 [.fld "x"], .hptr 2 [.fld "x"], .hptr 2 [.fld "x"]] bigState
#guard agree "P256Element.Mul" [.hptr 2 [.fld "x"], .hptr 2 [.fld "x"], .hptr 2 [.fld "x"]] bigState
#guard agree "P256Element.Sub" [.hptr 2 [.fld "z"], .hptr 2 [.fld "z"], .hptr 4 [.fld "x"]] bigState
#guard agree "P256Element.Square" [.hptr 2 [.fld "y"], .hptr 2 [.fld "y"]] bigState
#guard agree "P256Element.Square" [.hptr 3 [], .hptr 4 [.fld "z"]] bigState
#guard agree "P256Element.Select" [.hptr 2 [.fld "x"], .hptr 2 [.fld "x"], .hptr 4 [.fld "z"], .i64 1]
  bigState
#guard agree "P256Element.Select" [.hptr 2 [.fld "x"], .hptr 4 [.fld "z"], .hptr 2 [.fld "x"], .i64 0]
  bigState
#guard fires "P256Element.Select" [.hptr 2 [.fld "x"], .hptr 4 [.fld "z"], .hptr 2 [.fld "x"], .i64 0]
  bigState

/-! ## Where the stubs decline -/

-- A `Select` condition of 2 is not a choice. The stub declines and both
-- calls agree. The run (fiat's mask on 2) leaves in the receiver neither
-- operand and not `modSelect 2 b a`: here `a` is `p.x`, and `b` is an
-- Element in a cell of its own whose limbs differ from `a`'s in the low bit,
-- where the mask on 2 mixes.
def sel2 : List GoValue := [.hptr 3 [], .hptr 2 [.fld "x"], .hptr 5 [], .i64 2]
def sel2State : State := { bigState with heap := bigState.heap ++ [elementValue (tv 2)] }
#guard !fires "P256Element.Select" sel2 sel2State
#guard agree "P256Element.Select" sel2 sel2State
def sel2Recv : Option (Option GoValue) :=
  (outcome (callWith p256LinkProg fiatFuel "P256Element.Select" sel2 sel2State)).map fun o => o.2.1[3]?
#guard sel2Recv != some (some (elementValue (tv 1)))
#guard sel2Recv != some (some (elementValue (tv 2)))
#guard sel2Recv != some (some (elementValue (modSelect (2 : Int64).toUInt64 (tv 2) (tv 1))))
#guard sel2Recv.isSome
-- Too little fuel: the stub declines at fuel 1, and both calls run out.
#guard (elemStub Curves.p256.p 1 .mul 1 mulArgs bigState).isNone
#guard outcome (stubbed p256LinkProg p256ElemStubs 2 "P256Element.Mul" mulArgs bigState) == none
#guard outcome (callWith p256LinkProg 2 "P256Element.Mul" mulArgs bigState) == none
-- A receiver that holds a point, and an operand inside an operand: the
-- pointers overlap without being equal, and the stub declines.
#guard !fires "P256Element.Mul" [.hptr 2 [], .hptr 2 [.fld "x"], .hptr 3 []] bigState
-- A frame pointer among the arguments: declined.
#guard !fires "P256Element.Mul" [.hptr 3 [], .ptr ⟨0, "z", []⟩, .hptr 3 []] bigState
-- An argument that is not an Element: the stub declines.
#guard !fires "P256Element.Mul" [.hptr 3 [], .hptr 1 [], .hptr 3 []] bigState

/-! ## Straight-line blocks -/

/-- A statement list's outcome, in a comparable form. -/
def listOutcome (r : Except GoPanic (State × Flow)) :
    Option (List (String × GoValue) × List GoValue × List (List (String × GoValue)) × Flow) :=
  match r with
  | .ok (st, fl) => some (st.env, st.heap, st.frames, fl)
  | .error _ => none

-- `evalStmtList` on `s₁ ++ s₂` is `s₁` and then `s₂`, on three statements.
def seq1 : List GoStmt := [.varDecl "a" .uint64, .define "b" (.bin .add (.var "a") (.lit 1))]
def seq2 : List GoStmt := [.define "c" (.bin .xor (.var "b") (.var "z"))]
def seqState : State := { env := [("z", .u64 7)], store := ⟨fun _ => #[]⟩ }
#guard listOutcome (evalStmtList seqState (seq1 ++ seq2)) ==
  match evalStmtList seqState seq1 with
  | .ok (st₁, .fallthrough) => listOutcome (evalStmtList st₁ seq2)
  | _ => none
#guard (listOutcome (evalStmtList seqState (seq1 ++ seq2))).isSome
#guard straightLine (seq1 ++ seq2)
#guard !straightLine [.retVoid]

section
open Go.Gate.P521MulRows (p521MulRow1 runOut row1Decls row1ReadExprs)

#guard straightLine p521MulRow1 == true
#guard blockOver row1ReadExprs row1Decls p521MulRow1

/-- P-521 operands: `r2` with limbs near the top of the word, `r3 = 2^521`. -/
def r2 : Vector UInt64 9 := #v[0xfffffffffffffff0, 0xffffffff00000001, 0x123456789abcdef0, 0xffffffffffffffff, 0x8000000000000000, 0xfedcba9876543210, 0xffffffffffffffff, 0x0123456789abcdef, 0x1fe]
def r3 : Vector UInt64 9 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0x200]
def accR : Acc 9 := Go.Phase1.P521Ref.p521MulRow0 r2 r3

/-- Row 1's reads in a state unlike the one `mulRow1_lit` uses: an unrelated
    binding first and last, two caller frames, `arg2` a heap pointer into a
    struct field, heap cells before it, a package variable and a non-empty
    store. -/
def rowState : State :=
  { env := [("junk", .u8 5), ("x1", .u64 r2[1]),
      ("x82", .u64 accR.lo[0]), ("x84", .u64 accR.lo[1]), ("x86", .u64 accR.lo[2]),
      ("x88", .u64 accR.lo[3]), ("x90", .u64 accR.lo[4]), ("x92", .u64 accR.lo[5]),
      ("x94", .u64 accR.lo[6]), ("x96", .u64 accR.lo[7]), ("x98", .u64 accR.lo[8]),
      ("x99", .u64 accR.hi), ("arg2", .hptr 2 [.fld "x"]), ("w", .u64 1)],
    store := ⟨fun _ => #[1, 2, 3]⟩,
    frames := [[("z", .u64 7)], [("y", .u8 3)]],
    heap := [.u8 9, .strct [("junk", .u64 5)], elementValue r3],
    globals := [("g", 1)] }

-- Row 1 leaves `montRow` of the operands, and only puts bindings in front.
#guard (runOut (evalStmtList rowState p521MulRow1)).map (fun a => a.lo.toList ++ [a.hi]) ==
  some ((fun a => a.lo.toList ++ [a.hi]) (montRow Curves.p521.p Curves.p521.m' accR r2[1] r3))
#guard match evalStmtList rowState p521MulRow1 with
  | .ok (st, .fallthrough) =>
      st.env.drop (st.env.length - rowState.env.length) == rowState.env &&
      st.heap == rowState.heap && st.frames == rowState.frames && st.globals == rowState.globals &&
      (List.range 4).all (fun j => st.store.arrays j == rowState.store.arrays j) &&
      (st.env.take (st.env.length - rowState.env.length)).all (fun p => row1Decls.contains p.1)
  | _ => false
end

/-! ## `grind` on the closed form of Algorithm 4's Z₃

  Algorithm 4 of eprint 2015/1060 (complete addition, a = -3), as the
  straight-line program it is, over any commutative ring; it returns
  `(X3, Y3, Z3)`, and the identity below is about `Z3`. The closed form is the paper's
  `Z3 = (Y1 Z2 + Y2 Z1)(Y1 Y2 + a (X1 Z2 + X2 Z1) + 3b Z1 Z2) + (X1 Y2 + X2 Y1)(3 X1 X2 + a Z1 Z2)`
  at a = -3. -/

def alg4Z {R : Type} [Add R] [Sub R] [Mul R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let t0 := X1 * X2
  let t1 := Y1 * Y2
  let t2 := Z1 * Z2
  let t3 := X1 + Y1
  let t4 := X2 + Y2
  let t3 := t3 * t4
  let t4 := t0 + t1
  let t3 := t3 - t4
  let t4 := Y1 + Z1
  let X3 := Y2 + Z2
  let t4 := t4 * X3
  let X3 := t1 + t2
  let t4 := t4 - X3
  let X3 := X1 + Z1
  let Y3 := X2 + Z2
  let X3 := X3 * Y3
  let Y3 := t0 + t2
  let Y3 := X3 - Y3
  let Z3 := b * t2
  let X3 := Y3 - Z3
  let Z3 := X3 + X3
  let X3 := X3 + Z3
  let Z3 := t1 - X3
  let X3 := t1 + X3
  let Y3 := b * Y3
  let t1 := t2 + t2
  let t2 := t1 + t2
  let Y3 := Y3 - t2
  let Y3 := Y3 - t0
  let t1 := Y3 + Y3
  let Y3 := t1 + Y3
  let t1 := t0 + t0
  let t0 := t1 + t0
  let t0 := t0 - t2
  let t1 := t4 * Y3
  let t2 := t0 * Y3
  let Y3 := X3 * Z3
  let Y3 := Y3 + t2
  let X3 := t3 * X3
  let X3 := X3 - t1
  let Z3 := t4 * Z3
  let t1 := t3 * t0
  let Z3 := Z3 + t1
  (X3, Y3, Z3)

theorem alg4Z_int (b X1 Y1 Z1 X2 Y2 Z2 : Int) :
    (alg4Z b X1 Y1 Z1 X2 Y2 Z2).2.2 =
      (Y1 * Z2 + Y2 * Z1) * (Y1 * Y2 - 3 * (X1 * Z2 + X2 * Z1) + 3 * b * (Z1 * Z2)) +
        (X1 * Y2 + X2 * Y1) * (3 * (X1 * X2) - 3 * (Z1 * Z2)) := by
  unfold alg4Z
  grind

/-- The P-256 prime. -/
abbrev P256 : Nat := 115792089210356248762697446949407573530086143415290314195533631308867097853951

theorem alg4Z_fin (b X1 Y1 Z1 X2 Y2 Z2 : Fin P256) :
    (alg4Z b X1 Y1 Z1 X2 Y2 Z2).2.2 =
      (Y1 * Z2 + Y2 * Z1) * (Y1 * Y2 - 3 * (X1 * Z2 + X2 * Z1) + 3 * b * (Z1 * Z2)) +
        (X1 * Y2 + X2 * Y1) * (3 * (X1 * X2) - 3 * (Z1 * Z2)) := by
  unfold alg4Z
  grind

/-! ## Relocation of a run that allocates and reads a package variable

  `F(p)` reads the package variable `_tB` (a pointer to an Element), makes a
  new Element holding a copy of it, copies that into `*p`, and returns the
  new Element. Run from the canonical state (`*p` in cell 0, the `_tB` cell
  in cell 1, no frames) and from a real state with a frame below the call,
  unrelated cells before, between and after the roots, `*p` inside an array
  cell and extra package variables, the two runs are related by the
  `RelocA` that sends cell 0 to cell 1 at `[1]`, cell 1 to cell 3, and the
  fresh cell 2 to cell 5, the real heap's length at the call. -/

def eT : GoType := .strct [("x", .array 2 .uint64)]
def eV (a b : UInt64) : GoValue := .strct [("x", .arr [.u64 a, .u64 b])]

/-- `Copy(e, a)`: `e.x = a.x; return e`. -/
def copyFn : GoFunc :=
  { params := [("e", .ptr eT), ("a", .ptr eT)],
    body := [.store (.fld (.deref (.var "e")) "x") (.load (.fld (.deref (.var "a")) "x")),
             .ret (.var "e")] }

/-- `F(p)`: `b := _tB; t := new(E).Copy(b); p.Copy(t); return t`. -/
def allocFn : GoFunc :=
  { params := [("p", .ptr eT)],
    body := [.define "b" (.global "_tB"),
             .callTo (some (.var "t")) "Copy" [.newObj eT, .var "b"],
             .call "Copy" [.var "p", .var "t"],
             .ret (.var "t")] }

def allocProg : Program := [("F", allocFn), ("Copy", copyFn)]

def realG : List (String × Nat) := [("_x", 0), ("_tB", 3)]

def canonSt : State :=
  { env := [], store := ⟨fun _ => #[]⟩, frames := [], heap := [eV 1 2, eV 7 8],
    globals := ("_tB", 1) :: realG }

def realSt : State :=
  { env := [("w", .u64 2)], store := ⟨fun _ => #[]⟩, frames := [[("q", .u64 1)]],
    heap := [.u64 99, .arr [eV 0 0, eV 1 2], .u64 5, eV 7 8, .u64 42], globals := realG }

def ρA : RelocA := RelocA.ofRoots realSt.frames.length [(1, [.idx 1]), (3, [])] realSt.heap.length 1

def canonRun := invoke allocProg (callWith allocProg 3) "F" [.hptr 0 []] canonSt
def realRun := invoke allocProg (callWith allocProg 3) "F" ([.hptr 0 []].map (mapV ρA.toReloc)) realSt

/-- What `invoke_topA` says the real run gives: the moved result, and the real
    heap with the first `n` final canonical cells put at their roots, followed
    by the fresh ones. -/
def predicted : Option (Option GoValue × List GoValue) :=
  match canonRun with
  | .ok (r, sc') =>
    match putAll (.arr realSt.heap) (ρA.toReloc.paths.take ρA.n)
        (mapVs ρA.toReloc (sc'.heap.take ρA.n)) with
    | some (.arr Hp) => some (r.map (mapV ρA.toReloc), Hp ++ mapVs ρA.toReloc (sc'.heap.drop ρA.n))
    | _ => none
  | .error _ => none

#guard [GoValue.hptr 0 []].map (mapV ρA.toReloc) == [.hptr 1 [.idx 1]]
#guard mapV ρA.toReloc (.hptr 2 []) == .hptr 5 []
#guard predicted.isSome
#guard (outcome realRun).map (fun o => (o.1, o.2.1)) == predicted
#guard (outcome canonRun).map (·.1) == some (some (.hptr 2 []))
#guard (outcome realRun).map (·.1) == some (some (.hptr 5 []))
#guard (outcome realRun).map (·.2.1) ==
  some [.u64 99, .arr [eV 0 0, eV 7 8], .u64 5, eV 7 8, .u64 42, eV 7 8]
#guard (outcome realRun).map (fun o => (o.2.2.1, o.2.2.2)) == some (realSt.env, realSt.frames)
#guard (match realRun with | .ok (_, st) => st.globals == realG | .error _ => false)
-- The fragment: `F` and `Copy` pass; a read of another package variable, a
-- callee not in the list, an undefined callee and a nested package-variable
-- read do not.
#guard fragPtProg allocProg "_tB" ["F", "Copy"]
#guard !fragPtProg allocProg "_tC" ["F", "Copy"]
#guard !fragPtProg allocProg "_tB" ["F"]
#guard !fragPtProg allocProg "_tB" ["F", "Copy", "Missing"]
#guard !fragPt "_tB" ["Copy"]
  (.store (.fld (.deref (.var "e")) "x") (.load (.fld (.deref (.global "_tB")) "x")))
#guard !fragPt "_tB" [] (.define "y" (.bin .add (.global "_tB") (.lit 1)))
#guard !fragPt "_tB" ["Copy"] (.callTo (some (.var "t")) "Copy" [.newObj eT, .global "_tC"])
-- `append` and the n-way forms have no simulation proof, so neither the
-- field code's fragment nor the point code's admits them.
#guard !fragS ["F"] (.appendTo (.var "t") (.var "s") [.var "x"])
#guard !fragS ["F"] (.appendSpread (.var "t") (.var "s") (.var "u"))
#guard !fragS ["F"] (.storeN [.var "a", .var "b"] [.var "b", .var "a"])
#guard !fragS ["F"] (.defineN ["a", "b"] [.var "x", .var "y"])
#guard !fragPt "_tB" ["F"] (.appendTo (.var "t") (.var "s") [.var "x"])
#guard !fragPt "_tB" ["F"] (.appendSpread (.var "t") (.var "s") (.var "u"))
#guard !fragPt "_tB" ["F"] (.storeN [.var "a", .var "b"] [.var "b", .var "a"])
#guard !fragPt "_tB" ["F"] (.defineN ["a", "b"] [.var "x", .var "y"])

end Tests.Compose
