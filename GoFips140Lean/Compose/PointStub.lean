/-
  Compose/PointStub.lean — stubs for the nistec point functions, answered
  from a canonical run, sound from any state.

  The field layer answers an Element method from any state by a stub
  (GoFips140Lean/Gate/ElemAny.lean): the stub reads its operands, writes the
  limb-level result, and is sound because a canonical run, moved into place
  by Compose/Reloc.lean, is the real run. This file does the same once for
  every nistec point function, over the relocation with allocation and the
  package variable `_pNNNB` of Compose/RelocAlloc.lean.

  * A point function is described by its argument pattern (`PointShape`):
    the kind of each pointer argument (a projective point `x, y, z` or an
    affine point `x, y`), the receiver first; whether a final `int`
    condition follows; the aliasing patterns it answers (each pointer
    argument's canonical operand, numbered in order of first use, so
    `[0, 1, 2]` is all distinct and `[0, 0, 1]` the receiver equal to the
    first operand); and which pointer arguments must hold limbs below p.
  * Two layouts (`Layout`). `inline`: a point is a struct of three (or two)
    Elements. `ptrs`: a point is a struct of three pointers to Element
    cells (P-224, P-384, P-521).
  * The canonical state of a call holds the distinct operands in cells
    `0 … k-1`; for `ptrs` their coordinate cells follow, three per point, in
    order; then the cell of b (`canonCells`). Its globals bind `_pNNNB` to
    the b cell in front of any others.
  * A function's result is given by `F pat args c : PtOut`, a function of
    the aliasing pattern, the points the pointer arguments hold and the
    condition: the receiver's new value (or none), whether the call returns
    the receiver or a cell it made, and the cells the call makes, in order.
  * `pointStub` answers a call only when it is of the shape: every pointer
    argument a heap pointer to a point of the right kind (for `ptrs`, whose
    coordinate pointers are heap pointers to Elements); the aliasing pattern
    listed; all the locations involved (distinct points, coordinate cells,
    the b cell) pairwise disjoint (`pwDisj`); the package variable bound to
    a whole cell holding exactly the limbs `bL`; the condition 0 or 1; the
    listed operands' limbs passing `ltp`; and the fuel at least `fuel`. It
    then answers without running the body: the receiver written, the result
    pointer returned, the cells the call makes appended to the heap.
  * `pointStub_sound`: if every canonical run of the shape gives the
    canonical answer (`PointCanon`), every answer of the stub is the real
    run, `invoke prog (callWith prog n) f args st`, from any state. The
    proof moves the canonical run into place with `invoke_topA`.

  Every check the stub makes is a `Bool` evaluated on the call's arguments
  and state: decoding values, comparing roots and paths, and the `pwDisj`
  check of Compose/Paths.lean.
-/
import GoFips140Lean.Compose.Calls
import GoFips140Lean.Compose.RelocAlloc
import GoFips140Lean.Phase1.NistecFiatProg
import GoFips140Lean.Spec.Curve

set_option autoImplicit false

namespace Go.Compose

open Go Go.Spec Go.Phase1.NistecFiat

/-! ## Points, shapes and results -/

/-- How a point holds its coordinates: as Elements in the point's struct
    (`inline`, P-256), or as pointers to Element cells (`ptrs`, P-224,
    P-384, P-521). -/
inductive Layout
  | inline
  | ptrs
  deriving DecidableEq, Repr

/-- A projective point (`x, y, z`) or an affine one (`x, y`). -/
inductive PtKind
  | proj
  | aff
  deriving DecidableEq, Repr

/-- The coordinates of a point argument. -/
inductive APt (n : Nat) where
  | proj (P : MPoint n)
  | aff (A : MAffine n)
  deriving DecidableEq, Repr

namespace APt

variable {n : Nat}

def kind : APt n → PtKind
  | .proj _ => .proj
  | .aff _ => .aff

def coords : APt n → List (Vector UInt64 n)
  | .proj P => [P.x, P.y, P.z]
  | .aff A => [A.x, A.y]

/-- The point as a struct of Elements (the `inline` layout). -/
def val : APt n → GoValue
  | .proj P => .strct [("x", elementValue P.x), ("y", elementValue P.y), ("z", elementValue P.z)]
  | .aff A => .strct [("x", elementValue A.x), ("y", elementValue A.y)]

end APt

/-- A cell a call makes: an Element or a point of Elements. -/
inductive FCell (n : Nat) where
  | elem (v : Vector UInt64 n)
  | pt (a : APt n)

def FCell.val {n : Nat} : FCell n → GoValue
  | .elem v => elementValue v
  | .pt a => a.val

/-- What a point call does: the receiver's new coordinates (`none`: left as
    it was), what it returns (`none`: the receiver's pointer; `some j`: a
    pointer to the `j`-th cell it makes), and the cells it makes, in order,
    with their contents at the return. -/
structure PtOut (n : Nat) where
  recv : Option (APt n)
  ret : Option Nat
  fresh : List (FCell n)

/-- A point function's arguments: the kinds of its pointer arguments, the
    receiver first; whether a final `int` condition (0 or 1) follows; the
    aliasing patterns answered, each the canonical operand of each pointer
    argument, numbered in order of first use; and the pointer arguments
    whose limbs must pass the stub's `ltp` check. -/
structure PointShape where
  kinds : List PtKind
  cond : Bool
  pats : List (List Nat)
  lt : List Nat

/-! ## The canonical call -/

/-- A point of pointers whose coordinates are the cells `c`, `c+1`, `c+2`. -/
def pcell (c : Nat) : GoValue :=
  .strct [("x", .hptr c []), ("y", .hptr (c + 1) []), ("z", .hptr (c + 2) [])]

/-- `k` points of pointers, the first one's coordinates at cell `c`. -/
def pcells : Nat → Nat → List GoValue
  | _, 0 => []
  | c, k + 1 => pcell c :: pcells (c + 3) k

/-- The coordinate cells of the points, in order. -/
def coordCells {n : Nat} (ops : List (APt n)) : List GoValue :=
  ops.flatMap fun a => a.coords.map elementValue

/-- The canonical heap of a call on the distinct operands `ops`: the
    operands, then (`ptrs`) their coordinate cells, then the b cell. -/
def canonCells {n : Nat} (lay : Layout) (bL : Vector UInt64 n) (ops : List (APt n)) : List GoValue :=
  match lay with
  | .inline => ops.map APt.val ++ [elementValue bL]
  | .ptrs => pcells ops.length ops.length ++ coordCells ops ++ [elementValue bL]

/-- The canonical b cell, for `k` distinct operands. -/
def bIdx (lay : Layout) (k : Nat) : Nat :=
  match lay with
  | .inline => k
  | .ptrs => 4 * k

/-- The number of canonical operands of an aliasing pattern. -/
def width (pat : List Nat) : Nat := pat.foldr (fun j m => max (j + 1) m) 0

/-- The points the pointer arguments hold, for the pattern `pat`. -/
def pick {n : Nat} (ops : List (APt n)) (pat : List Nat) : List (APt n) := pat.filterMap (nth? ops)

/-- The condition argument, if the shape has one. -/
def condArgs (sh : PointShape) (c : Int64) : List GoValue := if sh.cond then [.i64 c] else []

/-- The canonical arguments: pointers to the canonical operands. -/
def canonArgs (sh : PointShape) (pat : List Nat) (c : Int64) : List GoValue :=
  pat.map (fun j => .hptr j []) ++ condArgs sh c

/-- The operands with the receiver (operand 0) replaced. -/
def setRecv {n : Nat} (ops : List (APt n)) : Option (APt n) → List (APt n)
  | none => ops
  | some a => ops.set 0 a

/-- The canonical returned pointer, for `k` distinct operands. -/
def canonRet (lay : Layout) (k : Nat) : Option Nat → GoValue
  | none => .hptr 0 []
  | some j => .hptr (bIdx lay k + 1 + j) []

/-- The condition is 0 or 1, if there is one. -/
def condOk (sh : PointShape) (c : Int64) : Bool := !sh.cond || (decide (c = 0) || decide (c = 1))

/-- Each listed pointer argument's limbs pass `ltp`. -/
def ltOk {n : Nat} (ltp : Vector UInt64 n → Bool) (lt : List Nat) (args : List (APt n)) : Bool :=
  lt.all fun i => match nth? args i with
    | some a => a.coords.all ltp
    | none => false

/-- A canonical state: no frames, an empty environment, the given store,
    package variables and heap. -/
def cstate (s : Store) (g : List (String × Nat)) (cells : List GoValue) : State :=
  { env := [], store := s, frames := [], heap := cells, globals := g }

/-- **The canonical runs of a point function.** For every listed aliasing
    pattern, every choice of operands of the right kinds meeting the
    conditions, every fuel from `fuel` up, every store and every list of
    other package variables: the run of `f` from the canonical state
    returns the canonical result pointer and leaves the canonical cells with
    the receiver replaced by `F`'s result, followed by exactly the cells
    `F` names, and the environment, frames, store and package variables as
    they were. -/
def PointCanon (prog : Program) (f : String) (n : Nat) (bL : Vector UInt64 n)
    (ltp : Vector UInt64 n → Bool) (lay : Layout) (sh : PointShape)
    (F : List Nat → List (APt n) → Int64 → PtOut n) (bName : String) (fuel : Nat) : Prop :=
  ∀ pat, pat ∈ sh.pats → ∀ (ops : List (APt n)) (c : Int64) (m : Nat) (s : Store)
    (g : List (String × Nat)),
    ops.length = width pat → (pick ops pat).map APt.kind = sh.kinds → condOk sh c = true →
    ltOk ltp sh.lt (pick ops pat) = true →
    invoke prog (callWith prog (m + fuel)) f (canonArgs sh pat c)
      (cstate s ((bName, bIdx lay ops.length) :: g) (canonCells lay bL ops)) =
    .ok (some (canonRet lay ops.length (F pat (pick ops pat) c).ret),
      cstate s ((bName, bIdx lay ops.length) :: g)
        (canonCells lay bL (setRecv ops (F pat (pick ops pat) c).recv) ++
          (F pat (pick ops pat) c).fresh.map FCell.val))

/-! ## Reading the call -/

/-- The heap pointers among the arguments, or `none` if one is not. -/
def ptrArgs : List GoValue → Option (List (Nat × List Step))
  | [] => some []
  | .hptr c q :: as => (ptrArgs as).map ((c, q) :: ·)
  | _ :: _ => none

/-- The pointer arguments' roots and the condition (0 if there is none). -/
def splitArgs (sh : PointShape) (args : List GoValue) : Option (List (Nat × List Step) × Int64) := do
  let rs ← ptrArgs (args.take sh.kinds.length)
  match sh.cond, args.drop sh.kinds.length with
  | true, [.i64 c] => some (rs, c)
  | false, [] => some (rs, 0)
  | _, _ => none

/-- The position of `r` in `us`. -/
def idxOf? (r : Nat × List Step) : List (Nat × List Step) → Option Nat
  | [] => none
  | u :: us => if u = r then some 0 else (idxOf? r us).map (· + 1)

/-- The aliasing pattern of the roots `rs`, and the distinct roots in order
    of first use, after `acc` and `pat`. -/
def normGo : List (Nat × List Step) → List Nat → List (Nat × List Step) →
    List Nat × List (Nat × List Step)
  | acc, pat, [] => (pat, acc)
  | acc, pat, r :: rs =>
    match idxOf? r acc with
    | some j => normGo acc (pat ++ [j]) rs
    | none => normGo (acc ++ [r]) (pat ++ [acc.length]) rs

/-- The aliasing pattern of the roots, and the distinct roots. -/
def normRoots (rs : List (Nat × List Step)) : List Nat × List (Nat × List Step) := normGo [] [] rs

/-- The Element at a heap location. -/
def readEl (n : Nat) (st : State) (r : Nat × List Step) : Option (Vector UInt64 n) :=
  (readPath (.arr st.heap) (.idx r.1 :: r.2)).bind (limbsOf? n)

/-- A point of Elements. -/
def decPt (n : Nat) : GoValue → Option (APt n)
  | .strct fs =>
    match fs with
    | [(fx, x), (fy, y), (fz, z)] =>
      if fx = "x" ∧ fy = "y" ∧ fz = "z" then do
        let x ← limbsOf? n x
        let y ← limbsOf? n y
        let z ← limbsOf? n z
        some (.proj ⟨x, y, z⟩)
      else none
    | [(fx, x), (fy, y)] =>
      if fx = "x" ∧ fy = "y" then do
        let x ← limbsOf? n x
        let y ← limbsOf? n y
        some (.aff ⟨x, y⟩)
      else none
    | _ => none
  | _ => none

/-- A point of three heap pointers to coordinate cells. -/
def ptrStruct : List (Nat × List Step) → GoValue
  | [(cx, qx), (cy, qy), (cz, qz)] => .strct [("x", .hptr cx qx), ("y", .hptr cy qy), ("z", .hptr cz qz)]
  | _ => .strct []

/-- The coordinate roots of a point of pointers. -/
def ptrsOf : GoValue → Option (List (Nat × List Step))
  | .strct fs =>
    match fs with
    | [(fx, .hptr cx qx), (fy, .hptr cy qy), (fz, .hptr cz qz)] =>
      if fx = "x" ∧ fy = "y" ∧ fz = "z" then some [(cx, qx), (cy, qy), (cz, qz)] else none
    | _ => none
  | _ => none

/-- A point of pointers, its coordinates read through them, and its
    coordinate roots. -/
def decPtr (n : Nat) (st : State) (v : GoValue) : Option (APt n × List (Nat × List Step)) :=
  match ptrsOf v with
  | some [rx, ry, rz] => do
    let x ← readEl n st rx
    let y ← readEl n st ry
    let z ← readEl n st rz
    some (.proj ⟨x, y, z⟩, [rx, ry, rz])
  | _ => none

/-- A point in the layout, and its coordinate roots (none for `inline`). -/
def decode (n : Nat) (lay : Layout) (st : State) (v : GoValue) :
    Option (APt n × List (Nat × List Step)) :=
  match lay with
  | .inline => (decPt n v).map fun a => (a, [])
  | .ptrs => decPtr n st v

/-- The distinct operands at the roots `us`, and their coordinate roots. -/
def readOps (n : Nat) (lay : Layout) (st : State) :
    List (Nat × List Step) → Option (List (APt n) × List (List (Nat × List Step)))
  | [] => some ([], [])
  | r :: us => do
    let v ← readPath (.arr st.heap) (.idx r.1 :: r.2)
    let pa ← decode n lay st v
    let rest ← readOps n lay st us
    some (pa.1 :: rest.1, pa.2 :: rest.2)

/-! ## The answer -/

/-- `H` with the value at the root `r` replaced by `v`. -/
def modArr (H : List GoValue) (r : Nat × List Step) (v : GoValue) : Option (List GoValue) :=
  match modP (.arr H) (.idx r.1 :: r.2) (fun _ => some v) with
  | some (.arr h) => some h
  | _ => none

/-- The heap with the receiver written: for `inline` its cell, for `ptrs`
    its three coordinate cells. -/
def writeRecv {n : Nat} (lay : Layout) (H : List GoValue) (us : List (Nat × List Step))
    (ts : List (List (Nat × List Step))) : Option (APt n) → Option (List GoValue)
  | none => some H
  | some a =>
    match lay with
    | .inline =>
      match us with
      | r :: _ => modArr H r a.val
      | [] => none
    | .ptrs =>
      match a, ts with
      | .proj P, [rx, ry, rz] :: _ => do
        let h1 ← modArr H rx (elementValue P.x)
        let h2 ← modArr h1 ry (elementValue P.y)
        modArr h2 rz (elementValue P.z)
      | _, _ => none

/-- The returned pointer: the receiver's, or the `j`-th cell made, which
    lands at `base + j`. -/
def retVal {n : Nat} (us : List (Nat × List Step)) (base : Nat) (out : PtOut n) : Option GoValue :=
  match out.ret with
  | none =>
    match us with
    | (c, q) :: _ => some (.hptr c q)
    | [] => none
  | some j => if j < out.fresh.length then some (.hptr (base + j) []) else none

/-- The checks on a decoded call: the aliasing pattern is listed; the
    roots (distinct points, coordinate cells, b cell) are pairwise
    disjoint; the b cell holds `bL`; the kinds are the shape's; the number
    of distinct operands is the pattern's; the condition is 0 or 1; the
    listed operands pass `ltp`. -/
def callOk {n : Nat} (bL : Vector UInt64 n) (ltp : Vector UInt64 n → Bool) (sh : PointShape)
    (pat : List Nat) (c : Int64) (ops : List (APt n)) (R : List (Nat × List Step))
    (bv : Vector UInt64 n) : Bool :=
  sh.pats.contains pat && pwDisj (R.map fun r => .idx r.1 :: r.2) && decide (bv = bL) &&
    decide ((pick ops pat).map APt.kind = sh.kinds) && decide (ops.length = width pat) &&
    condOk sh c && ltOk ltp sh.lt (pick ops pat)

/-- The stub's answer to a call of the shape, without the fuel check. -/
def pointAnswer (n : Nat) (bL : Vector UInt64 n) (ltp : Vector UInt64 n → Bool) (lay : Layout)
    (sh : PointShape) (F : List Nat → List (APt n) → Int64 → PtOut n) (bName : String)
    (args : List GoValue) (st : State) : Option (Option GoValue × State) := do
  let rc ← splitArgs sh args
  let pu := normRoots rc.1
  let cr ← st.globals.lookup bName
  let ot ← readOps n lay st pu.2
  let bv ← readEl n st (cr, [])
  if callOk bL ltp sh pu.1 rc.2 ot.1 (pu.2 ++ ot.2.flatten ++ [(cr, [])]) bv then
    let out := F pu.1 (pick ot.1 pu.1) rc.2
    let h ← writeRecv lay st.heap pu.2 ot.2 out.recv
    let v ← retVal pu.2 st.heap.length out
    some (some v, { st with heap := h ++ out.fresh.map FCell.val })
  else none

/-- **The point stub** of a function of the shape `sh` in layout `lay`, with
    `n`-limb Elements, b's limbs `bL`, the limb check `ltp`, result `F`, b's
    package variable `bName` and canonical fuel `fuel`: it answers a call
    of the shape with at least `fuel` callee fuel, and declines (`none`)
    every other call. -/
def pointStub (n : Nat) (bL : Vector UInt64 n) (ltp : Vector UInt64 n → Bool) (lay : Layout)
    (sh : PointShape) (F : List Nat → List (APt n) → Int64 → PtOut n) (bName : String)
    (fuel : Nat) : Stub :=
  fun k args st =>
    if k < fuel then none
    else (pointAnswer n bL ltp lay sh F bName args st).map Except.ok

/-! ## Elements, points and made cells hold no pointer -/

theorem optBind_some {α β : Type} {o : Option α} {g : α → Option β} {v : β}
    (h : o.bind g = some v) : ∃ a, o = some a ∧ g a = some v := by
  cases o <;> simp_all

theorem mapM_u64_eq : ∀ (es : List GoValue) (ws : List UInt64),
    es.mapM (fun | .u64 w => some w | _ => none) = some ws → es = ws.map .u64
  | [], ws, h => by simp at h; subst h; rfl
  | e :: es, ws, h => by
      rw [List.mapM_cons] at h
      cases e with
      | u64 w =>
        cases hm : es.mapM (fun | .u64 w => some w | _ => none) with
        | none => simp [hm] at h
        | some ws' => simp [hm] at h; subst h; simp [mapM_u64_eq es ws' hm]
      | _ => simp at h

theorem limbsOf?_elem {n : Nat} {w : GoValue} {v : Vector UInt64 n} (h : limbsOf? n w = some v) :
    w = elementValue v := by
  unfold limbsOf? at h
  split at h
  · rename_i es
    simp only [Option.bind_eq_bind] at h
    obtain ⟨ws, hws, h2⟩ := optBind_some h
    have hes : es = ws.map .u64 := mapM_u64_eq es ws hws
    split at h2
    · simp only [Option.some.injEq] at h2; subst h2; subst hes
      simp [elementValue]
    · simp at h2
  · simp at h

theorem readEl_eq {n : Nat} {st : State} {r : Nat × List Step} {v : Vector UInt64 n}
    (h : readEl n st r = some v) :
    readPath (.arr st.heap) (.idx r.1 :: r.2) = some (elementValue v) := by
  unfold readEl at h
  cases hr : readPath (.arr st.heap) (.idx r.1 :: r.2) with
  | none => simp [hr] at h
  | some w => simp only [hr, Option.bind_some] at h; rw [limbsOf?_elem h]

theorem mapVs_u64s (ρ : Reloc) : ∀ (l : List UInt64), mapVs ρ (l.map .u64) = l.map .u64
  | [] => rfl
  | _ :: l => by simp [mapVs, mapV, mapVs_u64s ρ l]

theorem mapV_elemVal (ρ : Reloc) {n : Nat} (v : Vector UInt64 n) :
    mapV ρ (elementValue v) = elementValue v := by
  simp [elementValue, mapV, mapFs, mapVs_u64s]

theorem mapV_aptVal (ρ : Reloc) {n : Nat} (a : APt n) : mapV ρ a.val = a.val := by
  cases a <;> simp [APt.val, mapV, mapFs, mapV_elemVal]

theorem mapV_fcellVal (ρ : Reloc) {n : Nat} (c : FCell n) : mapV ρ c.val = c.val := by
  cases c <;> simp [FCell.val, mapV_elemVal, mapV_aptVal]

theorem mapVs_id (ρ : Reloc) : ∀ (l : List GoValue), (∀ v ∈ l, mapV ρ v = v) → mapVs ρ l = l
  | [], _ => rfl
  | v :: l, h => by
      simp only [mapVs]
      rw [h v List.mem_cons_self, mapVs_id ρ l (fun w hw => h w (List.mem_cons_of_mem _ hw))]

theorem mapVs_fcells (ρ : Reloc) {n : Nat} (l : List (FCell n)) :
    mapVs ρ (l.map FCell.val) = l.map FCell.val :=
  mapVs_id ρ _ (fun v hv => by
    simp only [List.mem_map] at hv; obtain ⟨c, _, rfl⟩ := hv; exact mapV_fcellVal ρ c)

theorem mapVs_aptVals (ρ : Reloc) {n : Nat} (l : List (APt n)) :
    mapVs ρ (l.map APt.val) = l.map APt.val :=
  mapVs_id ρ _ (fun v hv => by
    simp only [List.mem_map] at hv; obtain ⟨c, _, rfl⟩ := hv; exact mapV_aptVal ρ c)

theorem mapVs_coordCells (ρ : Reloc) {n : Nat} (ops : List (APt n)) :
    mapVs ρ (coordCells ops) = coordCells ops :=
  mapVs_id ρ _ (fun v hv => by
    simp only [coordCells, List.mem_flatMap, List.mem_map] at hv
    obtain ⟨_, _, x, _, rfl⟩ := hv; exact mapV_elemVal ρ x)

theorem mapVs_app (ρ : Reloc) (A C : List GoValue) : mapVs ρ (A ++ C) = mapVs ρ A ++ mapVs ρ C := by
  simp [mapVs_eq_map]

/-! ## Values read at roots -/

/-- Each root holds the matching value. -/
def Reads (st : State) : List (Nat × List Step) → List GoValue → Prop
  | [], [] => True
  | r :: R, v :: vs => readPath (.arr st.heap) (.idx r.1 :: r.2) = some v ∧ Reads st R vs
  | _, _ => False

theorem Reads.length {st : State} : ∀ (R : List (Nat × List Step)) (vs : List GoValue),
    Reads st R vs → R.length = vs.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Reads] at h
  | _ :: _, [], h => by simp [Reads] at h
  | _ :: R, _ :: vs, h => by simp [Reads.length R vs h.2]

theorem Reads.append {st : State} : ∀ (R1 : List (Nat × List Step)) (v1 : List GoValue)
    {R2 : List (Nat × List Step)} {v2 : List GoValue},
    Reads st R1 v1 → Reads st R2 v2 → Reads st (R1 ++ R2) (v1 ++ v2)
  | [], [], _, _, _, h => h
  | [], _ :: _, _, _, h, _ => by simp [Reads] at h
  | _ :: _, [], _, _, h, _ => by simp [Reads] at h
  | _ :: R1, _ :: v1, _, _, h, h2 => by
      simp only [List.cons_append, Reads]; exact ⟨h.1, Reads.append R1 v1 h.2 h2⟩

theorem Reads.read {st : State} : ∀ (R : List (Nat × List Step)) (vs : List GoValue),
    Reads st R vs → ∀ i r v, nth? R i = some r → nth? vs i = some v →
      readPath (.arr st.heap) (.idx r.1 :: r.2) = some v
  | [], _, _, _, _, _, hi, _ => by simp [nth?] at hi
  | _ :: _, [], _, _, _, _, _, hv => by simp [nth?] at hv
  | _ :: _, _ :: _, h, 0, _, _, hi, hv => by
      simp only [nth?, Option.some.injEq] at hi hv; subst hi; subst hv; exact h.1
  | _ :: R, _ :: vs, h, i + 1, r, v, hi, hv => Reads.read R vs h.2 i r v hi hv

theorem Reads.put {st : State} (R : List (Nat × List Step)) (vs : List GoValue)
    (h : Reads st R vs) :
    putAll (.arr st.heap) (R.map fun r => .idx r.1 :: r.2) vs = some (.arr st.heap) := by
  refine putAll_self _ _ _ (by simp [Reads.length R vs h]) ?_
  intro i Q c hQ hc
  rw [nth?_map] at hQ
  cases hri : nth? R i with
  | none => simp [hri] at hQ
  | some r =>
    simp only [hri, Option.map_some, Option.some.injEq] at hQ
    subst hQ
    exact Reads.read R vs h i r c hri hc

/-! ## The aliasing pattern -/

/-- Each pattern entry names, in `us`, the matching root. -/
def Pairs (us : List (Nat × List Step)) : List Nat → List (Nat × List Step) → Prop
  | [], [] => True
  | j :: js, r :: rs => nth? us j = some r ∧ Pairs us js rs
  | _, _ => False

theorem Pairs.mono {us : List (Nat × List Step)} (t : List (Nat × List Step)) :
    ∀ (js : List Nat) (rs : List (Nat × List Step)), Pairs us js rs → Pairs (us ++ t) js rs
  | [], [], _ => trivial
  | [], _ :: _, h => by simp [Pairs] at h
  | _ :: _, [], h => by simp [Pairs] at h
  | j :: js, _ :: rs, h => by
      simp only [Pairs]
      exact ⟨by rw [nth?_append_left _ _ _ (nth?_lt _ _ _ h.1)]; exact h.1, Pairs.mono t js rs h.2⟩

theorem Pairs.snoc {us : List (Nat × List Step)} :
    ∀ (js : List Nat) (rs : List (Nat × List Step)) (j : Nat) (r : Nat × List Step),
    Pairs us js rs → nth? us j = some r → Pairs us (js ++ [j]) (rs ++ [r])
  | [], [], _, _, _, h => by simp only [List.nil_append, Pairs]; exact ⟨h, trivial⟩
  | [], _ :: _, _, _, h, _ => by simp [Pairs] at h
  | _ :: _, [], _, _, h, _ => by simp [Pairs] at h
  | _ :: js, _ :: rs, j, r, h, hj => by
      simp only [List.cons_append, Pairs]; exact ⟨h.1, Pairs.snoc js rs j r h.2 hj⟩

theorem idxOf?_nth : ∀ (us : List (Nat × List Step)) (r : Nat × List Step) (j : Nat),
    idxOf? r us = some j → nth? us j = some r
  | [], _, _, h => by simp [idxOf?] at h
  | u :: us, r, j, h => by
      unfold idxOf? at h
      by_cases hu : u = r
      · simp only [hu, ite_true, Option.some.injEq] at h; subst h; subst hu; rfl
      · simp only [hu, ite_false] at h
        cases hi : idxOf? r us with
        | none => simp [hi] at h
        | some j' =>
          simp only [hi, Option.map_some, Option.some.injEq] at h; subst h
          exact idxOf?_nth us r j' hi

theorem normGo_pairs : ∀ (rs acc : List (Nat × List Step)) (pat : List Nat)
    (done : List (Nat × List Step)), Pairs acc pat done →
    Pairs (normGo acc pat rs).2 (normGo acc pat rs).1 (done ++ rs)
  | [], acc, pat, done, h => by simpa [normGo] using h
  | r :: rs, acc, pat, done, h => by
      cases hi : idxOf? r acc with
      | some j =>
        have := normGo_pairs rs acc (pat ++ [j]) (done ++ [r])
          (Pairs.snoc pat done j r h (idxOf?_nth acc r j hi))
        simpa [normGo, hi] using this
      | none =>
        have hn : nth? (acc ++ [r]) acc.length = some r := by
          have := nth?_append_right acc [r] 0; simpa [nth?] using this
        have := normGo_pairs rs (acc ++ [r]) (pat ++ [acc.length]) (done ++ [r])
          (Pairs.snoc pat done acc.length r (Pairs.mono [r] pat done h) hn)
        simpa [normGo, hi] using this

theorem normRoots_pairs (rs : List (Nat × List Step)) :
    Pairs (normRoots rs).2 (normRoots rs).1 rs := by
  simpa [normRoots] using normGo_pairs rs [] [] [] trivial

theorem pairs_mapV (ρ : Reloc) {us : List (Nat × List Step)}
    (hr : ∀ j r, nth? us j = some r → nth? ρ.roots j = some r) :
    ∀ (js : List Nat) (rs : List (Nat × List Step)), Pairs us js rs →
      js.map (fun j => mapV ρ (.hptr j [])) = rs.map (fun r => .hptr r.1 r.2)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Pairs] at h
  | _ :: _, [], h => by simp [Pairs] at h
  | j :: js, (c, q) :: rs, h => by
      rw [List.map_cons, List.map_cons, pairs_mapV ρ hr js rs h.2]
      simp only [mapV, Reloc.cell, hr j _ h.1, List.append_nil]

/-! ## The arguments -/

theorem ptrArgs_eq : ∀ (as : List GoValue) (rs : List (Nat × List Step)),
    ptrArgs as = some rs → as = rs.map (fun r => .hptr r.1 r.2)
  | [], rs, h => by simp [ptrArgs] at h; subst h; rfl
  | v :: as, rs, h => by
      cases v with
      | hptr c q =>
        simp only [ptrArgs] at h
        cases h' : ptrArgs as with
        | none => simp [h'] at h
        | some rs' =>
          simp only [h', Option.map_some, Option.some.injEq] at h; subst h
          simp [ptrArgs_eq as rs' h']
      | _ => simp [ptrArgs] at h

theorem splitArgs_eq {sh : PointShape} {args : List GoValue} {rs : List (Nat × List Step)}
    {c : Int64} (h : splitArgs sh args = some (rs, c)) :
    args = rs.map (fun r => GoValue.hptr r.1 r.2) ++ condArgs sh c := by
  unfold splitArgs at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨rs', h1, h2⟩ := optBind_some h
  have e1 := ptrArgs_eq _ _ h1
  have hta := List.take_append_drop sh.kinds.length args
  generalize args.drop sh.kinds.length = d at h2 hta
  rw [← hta, e1]
  cases hc : sh.cond <;> simp only [hc] at h2 <;> simp only [condArgs, hc]
  · rcases d with _ | ⟨v, d⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2; rfl
    · simp at h2
  · rcases d with _ | ⟨v, _ | ⟨w, d⟩⟩
    · simp at h2
    · cases v <;> simp at h2
      obtain ⟨rfl, rfl⟩ := h2; rfl
    · cases v <;> simp at h2

theorem condArgs_mapV (ρ : Reloc) (sh : PointShape) (c : Int64) :
    (condArgs sh c).map (mapV ρ) = condArgs sh c := by
  unfold condArgs; split <;> rfl

/-! ## Decoding points -/

theorem decPt_eq {n : Nat} {v : GoValue} {a : APt n} (h : decPt n v = some a) : v = a.val := by
  unfold decPt at h
  split at h
  · split at h
    · split at h
      · rename_i hn
        obtain ⟨rfl, rfl, rfl⟩ := hn
        simp only [Option.bind_eq_bind] at h
        obtain ⟨x, hx, h⟩ := optBind_some h
        obtain ⟨y, hy, h⟩ := optBind_some h
        obtain ⟨z, hz, h⟩ := optBind_some h
        simp only [Option.some.injEq] at h; subst h
        simp [APt.val, limbsOf?_elem hx, limbsOf?_elem hy, limbsOf?_elem hz]
      · simp at h
    · split at h
      · rename_i hn
        obtain ⟨rfl, rfl⟩ := hn
        simp only [Option.bind_eq_bind] at h
        obtain ⟨x, hx, h⟩ := optBind_some h
        obtain ⟨y, hy, h⟩ := optBind_some h
        simp only [Option.some.injEq] at h; subst h
        simp [APt.val, limbsOf?_elem hx, limbsOf?_elem hy]
      · simp at h
    · simp at h
  · simp at h

theorem ptrsOf_eq {v : GoValue} {t : List (Nat × List Step)} (h : ptrsOf v = some t) :
    v = ptrStruct t := by
  unfold ptrsOf at h
  split at h
  · split at h
    · split at h
      · rename_i hn
        obtain ⟨rfl, rfl, rfl⟩ := hn
        simp only [Option.some.injEq] at h; subst h; rfl
      · simp at h
    · simp at h
  · simp at h

theorem decPtr_eq {n : Nat} {st : State} {v : GoValue} {a : APt n} {t : List (Nat × List Step)}
    (h : decPtr n st v = some (a, t)) :
    ∃ (rx ry rz : Nat × List Step) (P : MPoint n), t = [rx, ry, rz] ∧ a = .proj P ∧ v = ptrStruct [rx, ry, rz] ∧
      Reads st [rx, ry, rz] [elementValue P.x, elementValue P.y, elementValue P.z] := by
  unfold decPtr at h
  split at h
  · rename_i rx ry rz hp
    simp only [Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := optBind_some h
    obtain ⟨y, hy, h⟩ := optBind_some h
    obtain ⟨z, hz, h⟩ := optBind_some h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rx, ry, rz, ⟨x, y, z⟩, rfl, rfl, ptrsOf_eq hp,
      readEl_eq hx, readEl_eq hy, readEl_eq hz, trivial⟩
  · simp at h

/-- What `readOps` read, in the `ptrs` layout: each distinct root holds a
    point of three pointers, the coordinate roots listed, each holding the
    matching coordinate. -/
def PtrDec {n : Nat} (st : State) : List (Nat × List Step) → List (APt n) →
    List (List (Nat × List Step)) → Prop
  | [], [], [] => True
  | u :: us, a :: as, t :: ts => ∃ (rx ry rz : Nat × List Step) (P : MPoint n), t = [rx, ry, rz] ∧ a = .proj P ∧
      readPath (.arr st.heap) (.idx u.1 :: u.2) = some (ptrStruct t) ∧
      Reads st t [elementValue P.x, elementValue P.y, elementValue P.z] ∧ PtrDec st us as ts
  | _, _, _ => False

theorem readOps_inline {n : Nat} {st : State} : ∀ (us : List (Nat × List Step)) (ops : List (APt n))
    (ts : List (List (Nat × List Step))), readOps n .inline st us = some (ops, ts) →
    Reads st us (ops.map APt.val) ∧ ts.flatten = []
  | [], ops, ts, h => by
      simp only [readOps, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨trivial, rfl⟩
  | r :: us, ops, ts, h => by
      simp only [readOps, Option.bind_eq_bind] at h
      obtain ⟨v, hv, h⟩ := optBind_some h
      obtain ⟨pa, hpa, h⟩ := optBind_some h
      obtain ⟨⟨ops', ts'⟩, hrest, h⟩ := optBind_some h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [decode] at hpa
      cases ha : decPt n v with
      | none => simp [ha] at hpa
      | some a =>
        simp only [ha, Option.map_some, Option.some.injEq] at hpa
        subst hpa
        obtain ⟨ih1, ih2⟩ := readOps_inline us ops' ts' hrest
        refine ⟨⟨by rw [hv, ← decPt_eq ha], ih1⟩, by simpa using ih2⟩

theorem readOps_ptrs {n : Nat} {st : State} : ∀ (us : List (Nat × List Step)) (ops : List (APt n))
    (ts : List (List (Nat × List Step))), readOps n .ptrs st us = some (ops, ts) →
    PtrDec st us ops ts
  | [], ops, ts, h => by
      simp only [readOps, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact trivial
  | r :: us, ops, ts, h => by
      simp only [readOps, Option.bind_eq_bind] at h
      obtain ⟨v, hv, h⟩ := optBind_some h
      obtain ⟨⟨a, t⟩, hpa, h⟩ := optBind_some h
      obtain ⟨⟨ops', ts'⟩, hrest, h⟩ := optBind_some h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [decode] at hpa
      obtain ⟨rx, ry, rz, P, rfl, rfl, hvP, hR⟩ := decPtr_eq hpa
      exact ⟨rx, ry, rz, P, rfl, rfl, by rw [hv, hvP], hR, readOps_ptrs us ops' ts' hrest⟩

theorem PtrDec.lengths {n : Nat} {st : State} : ∀ (us : List (Nat × List Step)) (ops : List (APt n))
    (ts : List (List (Nat × List Step))), PtrDec st us ops ts →
    us.length = ops.length ∧ ts.length = ops.length ∧ ts.flatten.length = 3 * ops.length
  | [], [], [], _ => ⟨rfl, rfl, rfl⟩
  | u :: us, a :: as, t :: ts, h => by
      obtain ⟨rx, ry, rz, P, rfl, rfl, _, _, h⟩ := h
      obtain ⟨h1, h2, h3⟩ := PtrDec.lengths us as ts h
      simp [h1, h2, h3]; omega
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
      simp [PtrDec] at h

theorem PtrDec.reads {n : Nat} {st : State} : ∀ (us : List (Nat × List Step)) (ops : List (APt n))
    (ts : List (List (Nat × List Step))), PtrDec st us ops ts →
    Reads st us (ts.map ptrStruct) ∧ Reads st ts.flatten (coordCells ops)
  | [], [], [], _ => ⟨trivial, trivial⟩
  | u :: us, a :: as, t :: ts, h => by
      obtain ⟨rx, ry, rz, P, rfl, rfl, hu, hR, h⟩ := h
      obtain ⟨h1, h2⟩ := PtrDec.reads us as ts h
      refine ⟨⟨hu, h1⟩, ?_⟩
      have := Reads.append _ _ hR h2
      simpa [coordCells, APt.coords] using this
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
      simp [PtrDec] at h

/-- Points of pointers, moved: each canonical coordinate pointer lands at
    the matching coordinate root. -/
theorem mapVs_pcells (ρ : Reloc) : ∀ (ts : List (List (Nat × List Step))) (base : Nat),
    (∀ t ∈ ts, t.length = 3) →
    (∀ i, i < ts.flatten.length → nth? ρ.roots (base + i) = nth? ts.flatten i) →
    mapVs ρ (pcells base ts.length) = ts.map ptrStruct
  | [], _, _, _ => rfl
  | t :: ts, base, h3, hr => by
      have ht : t.length = 3 := h3 t List.mem_cons_self
      match t, ht with
      | [rx, ry, rz], _ =>
        have h0 := hr 0 (by simp)
        have h1 := hr 1 (by simp)
        have h2 := hr 2 (by simp)
        simp only [List.flatten_cons, List.cons_append, nth?, Nat.add_zero] at h0 h1 h2
        have ih := mapVs_pcells ρ ts (base + 3) (fun t ht => h3 t (List.mem_cons_of_mem _ ht))
          (fun i hi => by
            have := hr (3 + i) (by
              simp only [List.flatten_cons, List.length_append, List.length_cons, List.length_nil]
              omega)
            rw [show base + (3 + i) = base + 3 + i by omega] at this
            rw [this, List.flatten_cons]
            exact nth?_append_right [rx, ry, rz] ts.flatten i)
        obtain ⟨cx, qx⟩ := rx; obtain ⟨cy, qy⟩ := ry; obtain ⟨cz, qz⟩ := rz
        simp only [List.length_cons, pcells, mapVs, ih, List.map_cons, pcell, mapV, mapFs,
          Reloc.cell, h0, h1, h2, List.append_nil, ptrStruct]

theorem PtrDec.triples {n : Nat} {st : State} : ∀ (us : List (Nat × List Step)) (ops : List (APt n))
    (ts : List (List (Nat × List Step))), PtrDec st us ops ts → ∀ t ∈ ts, t.length = 3
  | [], [], [], _, _, ht => by simp at ht
  | u :: us, a :: as, t :: ts, h, t', ht => by
      obtain ⟨rx, ry, rz, P, rfl, rfl, _, _, h⟩ := h
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · rfl
      · exact PtrDec.triples us as ts h t' ht
  | [], [], _ :: _, h, _, _ | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _
  | _ :: _, _ :: _, [], h, _, _ => by simp [PtrDec] at h

/-! ## Writes -/

theorem putAll_len : ∀ (v : GoValue) (qs : List (List Step)) (cs : List GoValue) (v' : GoValue),
    putAll v qs cs = some v' → qs.length = cs.length
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, _, h => by simp [putAll] at h
  | _, _ :: _, [], _, h => by simp [putAll] at h
  | v, q :: qs, c :: cs, v', h => by
      obtain ⟨v1, _, h2⟩ := putAll_cons h
      simp [putAll_len v1 qs cs v' h2]

/-- A write at a root, after the roots' values are put, is the put of the
    values with that one changed. -/
theorem putAll_modArr {H0 H1 h2 : List GoValue} {qs : List (List Step)} {cs : List GoValue}
    {i : Nat} {r : Nat × List Step} {c v : GoValue} (hd : pwDisj qs = true)
    (hp : putAll (.arr H0) qs cs = some (.arr H1)) (hq : nth? qs i = some (.idx r.1 :: r.2))
    (hc : nth? cs i = some c) (hm : modArr H1 r v = some h2) :
    ∃ cs', setNth? cs i v = some cs' ∧ putAll (.arr H0) qs cs' = some (.arr h2) := by
  obtain ⟨v'', cs', hm', hs, hp'⟩ :=
    putAll_mod qs cs _ _ i _ c v (fun _ => some v) hd hp hq hc rfl
  unfold modArr at hm
  rw [hm'] at hm
  cases v'' <;> simp at hm
  subst hm
  exact ⟨cs', hs, hp'⟩

/-- The three coordinate writes of a point of pointers. -/
theorem putAll_write3 {H0 H1 h1 h2 h3 : List GoValue} (U : List (Nat × List Step))
    (rx ry rz : Nat × List Step) (W : List (Nat × List Step)) (A : List GoValue)
    (x y z x' y' z' : GoValue) (C : List GoValue) (hA : A.length = U.length)
    (hd : pwDisj ((U ++ (rx :: ry :: rz :: W)).map fun r => .idx r.1 :: r.2) = true)
    (hp : putAll (.arr H0) ((U ++ (rx :: ry :: rz :: W)).map fun r => .idx r.1 :: r.2)
      (A ++ (x :: y :: z :: C)) = some (.arr H1))
    (m1 : modArr H1 rx x' = some h1) (m2 : modArr h1 ry y' = some h2)
    (m3 : modArr h2 rz z' = some h3) :
    putAll (.arr H0) ((U ++ (rx :: ry :: rz :: W)).map fun r => .idx r.1 :: r.2)
      (A ++ (x' :: y' :: z' :: C)) = some (.arr h3) := by
  have hq : ∀ j r, nth? (rx :: ry :: rz :: W) j = some r →
      nth? ((U ++ (rx :: ry :: rz :: W)).map fun r => .idx r.1 :: r.2) (U.length + j) =
        some (.idx r.1 :: r.2) := by
    intro j r hj; rw [nth?_map, nth?_append_right, hj]; rfl
  have hc : ∀ (D : List GoValue) j, nth? (A ++ D) (U.length + j) = nth? D j := by
    intro D j; rw [← hA, nth?_append_right]
  have hs : ∀ (D : List GoValue) j v (D' : List GoValue), setNth? D j v = some D' →
      setNth? (A ++ D) (U.length + j) v = some (A ++ D') := by
    intro D j v D' h; rw [← hA, setNth?_append_right, h]; rfl
  obtain ⟨c1, s1, p1⟩ := putAll_modArr hd hp (hq 0 rx rfl) (by rw [hc]; rfl) m1
  rw [hs _ 0 x' (x' :: y :: z :: C) rfl] at s1; cases s1
  obtain ⟨c2, s2, p2⟩ := putAll_modArr hd p1 (hq 1 ry rfl) (by rw [hc]; rfl) m2
  rw [hs _ 1 y' (x' :: y' :: z :: C) rfl] at s2; cases s2
  obtain ⟨c3, s3, p3⟩ := putAll_modArr hd p2 (hq 2 rz rfl) (by rw [hc]; rfl) m3
  rw [hs _ 2 z' (x' :: y' :: z' :: C) rfl] at s3; cases s3
  exact p3

/-! ## A canonical run, moved into place -/

/-- The relocation of a call with real roots `R` and `K` made cells. -/
abbrev ptReloc (st : State) (R : List (Nat × List Step)) (K : Nat) : Reloc :=
  (RelocA.ofRoots st.frames.length R st.heap.length K).toReloc

/-- A canonical run whose cells are read, moved, at the roots `R`, and which
    leaves `cellsF` there followed by the cells `fresh` it made, is the real
    run on the moved arguments: it returns the moved result, and leaves the
    real heap with the moved `cellsF` put at the roots, followed by `fresh`
    moved. -/
theorem core_sound {prog : Program} {names : List String} {bName : String}
    (hp : FragPtProg prog bName names) {f : String} (hf : names.contains f = true)
    (m : Nat) (st : State) (R : List (Nat × List Step)) (cells cellsF fresh cargs : List GoValue)
    (ret : GoValue) (cb cr : Nat) (hcb : nth? R cb = some (cr, []))
    (hg : st.globals.lookup bName = some cr)
    (hdisj : pwDisj (R.map fun r => .idx r.1 :: r.2) = true)
    (hreads : Reads st R (mapVs (ptReloc st R fresh.length) cells))
    (hlenF : cellsF.length = R.length)
    (hk : invoke prog (callWith prog m) f cargs (cstate st.store ((bName, cb) :: st.globals) cells) =
      .ok (some ret, cstate st.store ((bName, cb) :: st.globals) (cellsF ++ fresh))) :
    ∃ H', putAll (.arr st.heap) (R.map fun r => .idx r.1 :: r.2)
        (mapVs (ptReloc st R fresh.length) cellsF) = some (.arr H') ∧
      invoke prog (callWith prog m) f (cargs.map (mapV (ptReloc st R fresh.length))) st =
        .ok (some (mapV (ptReloc st R fresh.length) ret),
          { st with heap := H' ++ mapVs (ptReloc st R fresh.length) fresh }) := by
  obtain ⟨fn, hfn, hb⟩ := hp f hf
  have hlen : cells.length = R.length := by
    have := Reads.length _ _ hreads; rw [mapVs_length] at this; omega
  obtain ⟨H', hinv, hput'⟩ := invoke_topA hp m f fn hfn hb st R cells cargs fresh.length cb cr _
    rfl hdisj hlen (Reads.put R _ hreads) hcb hg hk (by simp [cstate]; omega)
  have htake : (cellsF ++ fresh).take R.length = cellsF := by rw [← hlenF]; simp
  have hdrop : (cellsF ++ fresh).drop R.length = fresh := by rw [← hlenF]; simp
  refine ⟨H', ?_, ?_⟩
  · have := hput'; simp only [cstate, htake] at this; exact this
  · rw [hinv]; simp only [cstate, hdrop, Option.map_some]

theorem retVal_eq {n : Nat} (st : State) (lay : Layout) (k : Nat) (us rest : List (Nat × List Step))
    (out : PtOut n) (v : GoValue) (hlenR : (us ++ rest).length = bIdx lay k + 1)
    (h : retVal us st.heap.length out = some v) :
    mapV (ptReloc st (us ++ rest) (out.fresh.map FCell.val).length) (canonRet lay k out.ret) = v := by
  unfold retVal at h
  cases hr : out.ret with
  | none =>
    rw [hr] at h
    cases us with
    | nil => simp at h
    | cons u us =>
      obtain ⟨c0, q0⟩ := u
      simp at h; subst h
      simp [canonRet, mapV, Reloc.cell, ptReloc, RelocA.ofRoots, nth?]
  | some j =>
    rw [hr] at h
    simp only at h
    split at h
    next hj =>
      simp only [Option.some.injEq] at h; subst h
      have : nth? (ptReloc st (us ++ rest) (out.fresh.map FCell.val).length).roots
          ((us ++ rest).length + j) = some (st.heap.length + j, []) := by
        show nth? ((us ++ rest) ++ freshRoots _ _) _ = _
        rw [nth?_append_right, nth?_freshRoots _ _ _ (by simpa using hj)]
      simp only [canonRet, mapV, Reloc.cell]
      rw [← hlenR, this]; rfl
    next => cases h

/-- The last step, for either layout: from the canonical run, the cells read
    at the roots `us ++ rest`, and the receiver written into the real heap,
    the stub's answer is the real run. -/
theorem finish_sound {prog : Program} {names : List String} {bName : String}
    (hp : FragPtProg prog bName names) {f : String} (hf : names.contains f = true)
    {n : Nat} (m : Nat) (st : State) (lay : Layout) (sh : PointShape) (bL : Vector UInt64 n)
    (us rest : List (Nat × List Step)) (ops : List (APt n)) (pat : List Nat)
    (rs : List (Nat × List Step)) (c : Int64) (out : PtOut n) (cr : Nat) (hw : List GoValue)
    (v : GoValue)
    (hlenR : (us ++ rest).length = bIdx lay ops.length + 1)
    (hcb : nth? (us ++ rest) (bIdx lay ops.length) = some (cr, []))
    (hg : st.globals.lookup bName = some cr)
    (hdisj : pwDisj ((us ++ rest).map fun r => .idx r.1 :: r.2) = true)
    (hreads : Reads st (us ++ rest)
      (mapVs (ptReloc st (us ++ rest) (out.fresh.map FCell.val).length) (canonCells lay bL ops)))
    (hW : putAll (.arr st.heap) ((us ++ rest).map fun r => .idx r.1 :: r.2)
      (mapVs (ptReloc st (us ++ rest) (out.fresh.map FCell.val).length)
        (canonCells lay bL (setRecv ops out.recv))) = some (.arr hw))
    (hpairs : Pairs us pat rs) (hv : retVal us st.heap.length out = some v)
    (hk : invoke prog (callWith prog m) f (canonArgs sh pat c)
      (cstate st.store ((bName, bIdx lay ops.length) :: st.globals) (canonCells lay bL ops)) =
      .ok (some (canonRet lay ops.length out.ret),
        cstate st.store ((bName, bIdx lay ops.length) :: st.globals)
          (canonCells lay bL (setRecv ops out.recv) ++ out.fresh.map FCell.val))) :
    Except.ok (some v, { st with heap := hw ++ out.fresh.map FCell.val }) =
      invoke prog (callWith prog m) f (rs.map (fun r => GoValue.hptr r.1 r.2) ++ condArgs sh c) st := by
  have hlenF : (canonCells lay bL (setRecv ops out.recv)).length = (us ++ rest).length := by
    have := putAll_len _ _ _ _ hW; rw [List.length_map, mapVs_length] at this; exact this.symm
  obtain ⟨H', hput, hinv⟩ :=
    core_sound hp hf m st (us ++ rest) _ _ _ _ _ _ cr hcb hg hdisj hreads hlenF hk
  rw [hW] at hput
  simp only [Option.some.injEq, GoValue.arr.injEq] at hput
  subst hput
  have hpre : ∀ j r, nth? us j = some r →
      nth? (ptReloc st (us ++ rest) (out.fresh.map FCell.val).length).roots j = some r := by
    intro j r hj
    show nth? ((us ++ rest) ++ freshRoots _ _) j = some r
    rw [List.append_assoc, nth?_append_left _ _ _ (nth?_lt _ _ _ hj)]; exact hj
  have hca : (canonArgs sh pat c).map (mapV (ptReloc st (us ++ rest) (out.fresh.map FCell.val).length)) =
      rs.map (fun r => GoValue.hptr r.1 r.2) ++ condArgs sh c := by
    simp only [canonArgs, List.map_append, condArgs_mapV, List.map_map]
    rw [← pairs_mapV _ hpre pat rs hpairs]; rfl
  rw [← hca, hinv, mapVs_fcells, retVal_eq st lay ops.length us rest out v hlenR hv]

/-! ## Soundness -/

/-- Every answer `pointAnswer` gives is the real run, at any fuel from
    `fuel` up. -/
theorem pointAnswer_sound {prog : Program} {names : List String} {bName : String}
    (hp : FragPtProg prog bName names) {f : String} (hf : names.contains f = true)
    {n : Nat} {bL : Vector UInt64 n} {ltp : Vector UInt64 n → Bool} {lay : Layout}
    {sh : PointShape} {F : List Nat → List (APt n) → Int64 → PtOut n} {fuel : Nat}
    (K : PointCanon prog f n bL ltp lay sh F bName fuel) (m : Nat) (args : List GoValue)
    (st : State) (r : Option GoValue × State)
    (h : pointAnswer n bL ltp lay sh F bName args st = some r) :
    Except.ok r = invoke prog (callWith prog (m + fuel)) f args st := by
  unfold pointAnswer at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨⟨rs, c⟩, hsplit, h⟩ := optBind_some h
  generalize hpu : normRoots rs = pu at h
  obtain ⟨pat, us⟩ := pu
  have hpairs : Pairs us pat rs := by have := normRoots_pairs rs; rw [hpu] at this; exact this
  obtain ⟨cr, hcr, h⟩ := optBind_some h
  obtain ⟨⟨ops, ts⟩, hops, h⟩ := optBind_some h
  obtain ⟨bv, hbv, h⟩ := optBind_some h
  simp only at h
  split at h
  next hok =>
    obtain ⟨hw, hwr, h⟩ := optBind_some h
    obtain ⟨v, hv, h⟩ := optBind_some h
    simp only [Option.some.injEq] at h
    subst h
    simp only [callOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨hpat, hdisj⟩, hbL⟩, hkinds⟩, hwidth⟩, hcond⟩, hlt⟩ := hok
    have hpat' : pat ∈ sh.pats := by simpa using hpat
    subst hbL
    have hk := K pat hpat' ops c m st.store st.globals hwidth hkinds hcond hlt
    rw [splitArgs_eq hsplit]
    generalize F pat (pick ops pat) c = out at hk hwr hv ⊢
    have hRb : Reads st [(cr, [])] [elementValue bv] := ⟨readEl_eq hbv, trivial⟩
    cases lay with
    | inline =>
      obtain ⟨hR1, hflat⟩ := readOps_inline us ops ts hops
      have hlu : us.length = ops.length := by have := Reads.length _ _ hR1; simpa using this
      rw [hflat, List.append_nil] at hdisj
      have hfix : ∀ (ρ : Reloc) (os : List (APt n)),
          mapVs ρ (canonCells .inline bv os) = os.map APt.val ++ [elementValue bv] := by
        intro ρ os; simp [canonCells, mapVs_app, mapVs_aptVals, mapVs, mapV_elemVal]
      have hreads := Reads.append _ _ hR1 hRb
      have hput0 := Reads.put _ _ hreads
      have hW : putAll (.arr st.heap) ((us ++ [(cr, [])]).map fun (r : Nat × List Step) => Step.idx r.1 :: r.2)
          ((setRecv ops out.recv).map APt.val ++ [elementValue bv]) = some (.arr hw) := by
        cases hrec : out.recv with
        | none =>
          simp only [writeRecv, hrec, Option.some.injEq] at hwr; subst hwr; exact hput0
        | some a =>
          rw [hrec] at hwr
          cases us with
          | nil => simp [writeRecv] at hwr
          | cons u0 us' =>
            cases ops with
            | nil => simp at hlu
            | cons o os =>
              simp only [writeRecv] at hwr
              obtain ⟨cs', hs, hp'⟩ := putAll_modArr (i := 0) (c := o.val) hdisj hput0 rfl rfl hwr
              simp only [List.map_cons, List.cons_append, setNth?, Option.some.injEq] at hs
              subst hs
              exact hp'
      exact finish_sound hp hf (m + fuel) st .inline sh bv us [(cr, [])] ops pat rs c out cr hw v
        (by simp [bIdx, hlu])
        (by have := nth?_append_right us [(cr, [])] 0; simpa [bIdx, hlu, nth?] using this)
        hcr hdisj (by rw [hfix]; exact hreads) (by rw [hfix]; exact hW) hpairs hv hk
    | ptrs =>
      have hD := readOps_ptrs us ops ts hops
      obtain ⟨hlu, hlt', hlf⟩ := PtrDec.lengths us ops ts hD
      obtain ⟨hRp, hRc⟩ := PtrDec.reads us ops ts hD
      have h3 := PtrDec.triples us ops ts hD
      rw [List.append_assoc] at hdisj
      have hroots : ∀ (K : Nat) i, i < ts.flatten.length →
          nth? (ptReloc st (us ++ (ts.flatten ++ [(cr, [])])) K).roots (ops.length + i) =
            nth? ts.flatten i := by
        intro K i hi
        show nth? ((us ++ (ts.flatten ++ [(cr, [])])) ++ freshRoots _ _) _ = _
        rw [List.append_assoc, ← hlu, nth?_append_right, List.append_assoc,
          nth?_append_left _ _ _ hi]
      have hfix : ∀ (K : Nat) (os : List (APt n)), os.length = ops.length →
          mapVs (ptReloc st (us ++ (ts.flatten ++ [(cr, [])])) K) (canonCells .ptrs bv os) =
            ts.map ptrStruct ++ (coordCells os ++ [elementValue bv]) := by
        intro K os hl
        have hp3 := mapVs_pcells _ ts ops.length h3 (hroots K)
        rw [hlt'] at hp3
        simp only [canonCells, hl, mapVs_app, hp3, mapVs_coordCells, List.append_assoc]
        simp [mapVs, mapV_elemVal]
      have hreads := Reads.append _ _ hRp (Reads.append _ _ hRc hRb)
      have hput0 := Reads.put _ _ hreads
      have hW : putAll (.arr st.heap)
          ((us ++ (ts.flatten ++ [(cr, [])])).map fun (r : Nat × List Step) => Step.idx r.1 :: r.2)
          (ts.map ptrStruct ++ (coordCells (setRecv ops out.recv) ++ [elementValue bv])) =
            some (.arr hw) ∧ (setRecv ops out.recv).length = ops.length := by
        cases hrec : out.recv with
        | none =>
          simp only [writeRecv, hrec, Option.some.injEq] at hwr; subst hwr; exact ⟨hput0, rfl⟩
        | some a =>
          rw [hrec] at hwr
          cases ts with
          | nil => cases a <;> simp [writeRecv] at hwr
          | cons t0 ts' =>
            cases ops with
            | nil => cases us <;> simp [PtrDec] at hD
            | cons o os =>
              cases us with
              | nil => simp [PtrDec] at hD
              | cons u0 us' =>
                obtain ⟨rx, ry, rz, Q, rfl, rfl, _, _, _⟩ := hD
                cases a with
                | aff A => simp [writeRecv] at hwr
                | proj P =>
                  simp only [writeRecv, Option.bind_eq_bind] at hwr
                  obtain ⟨h1, m1, hwr⟩ := optBind_some hwr
                  obtain ⟨h2, m2, m3⟩ := optBind_some hwr
                  refine ⟨?_, by simp [setRecv]⟩
                  have e : ([rx, ry, rz] :: ts').flatten ++ [(cr, [])] =
                      rx :: ry :: rz :: (ts'.flatten ++ [(cr, [])]) := rfl
                  rw [e] at hdisj hput0
                  exact putAll_write3 (u0 :: us') rx ry rz (ts'.flatten ++ [(cr, [])])
                    (([rx, ry, rz] :: ts').map ptrStruct) (elementValue Q.x) (elementValue Q.y)
                    (elementValue Q.z) _ _ _ (coordCells os ++ [elementValue bv])
                    (by simp only [List.length_map, List.length_cons] at hlu hlt' ⊢; omega)
                    hdisj hput0 m1 m2 m3
      exact finish_sound hp hf (m + fuel) st .ptrs sh bv us (ts.flatten ++ [(cr, [])]) ops pat rs c
        out cr hw v
        (by simp [bIdx, hlu, hlf]; omega)
        (by
          rw [show bIdx .ptrs ops.length = us.length + (ts.flatten.length + 0) by
            simp only [bIdx]; omega, nth?_append_right, nth?_append_right]; rfl)
        hcr hdisj (by rw [hfix _ ops rfl]; exact hreads) (by rw [hfix _ _ hW.2]; exact hW.1)
        hpairs hv hk
  next => cases h

/-- **The point stub is sound.** If `f` is a function of the point fragment
    for the package variable `bName`, and its canonical runs are `F`'s
    (`PointCanon`), every answer of `pointStub` for it is the outcome of
    running its body: at every callee fuel `k`, on every arguments and from
    every state. This is the clause of `StubSound` for the key `f`. -/
theorem pointStub_sound {prog : Program} {names : List String} {bName : String}
    (hp : FragPtProg prog bName names) {f : String} (hf : names.contains f = true)
    {n : Nat} {bL : Vector UInt64 n} {ltp : Vector UInt64 n → Bool} {lay : Layout}
    {sh : PointShape} {F : List Nat → List (APt n) → Int64 → PtOut n} {fuel : Nat}
    (K : PointCanon prog f n bL ltp lay sh F bName fuel) :
    ∀ (k : Nat) (args : List GoValue) (st : State) r,
      pointStub n bL ltp lay sh F bName fuel k args st = some r →
      r = invoke prog (callWith prog k) f args st := by
  intro k args st r h
  unfold pointStub at h
  split at h
  · cases h
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + fuel := ⟨k - fuel, by omega⟩
    cases ha : pointAnswer n bL ltp lay sh F bName args st with
    | none => simp [ha] at h
    | some a =>
      simp only [ha, Option.map_some, Option.some.injEq] at h
      subst h
      exact pointAnswer_sound hp hf K m args st a ha

/-- `StubSound` for a stub list, one key at a time: each listed stub's
    answers are its function's runs. -/
theorem stubSound_of_each {prog : Program} {stubs : List (String × Stub)}
    (h : ∀ f s, (f, s) ∈ stubs → ∀ (k : Nat) (args : List GoValue) (st : State) r,
      s k args st = some r → r = invoke prog (callWith prog k) f args st) :
    StubSound prog stubs := by
  intro f s hs
  induction stubs with
  | nil => simp [List.lookup] at hs
  | cons p stubs ih =>
    obtain ⟨g, t⟩ := p
    simp only [List.lookup] at hs
    split at hs
    · next hg =>
      cases hs
      have : g = f := (beq_iff_eq.mp hg).symm
      subst this
      exact h _ _ List.mem_cons_self
    · exact ih (fun f' s' hm => h f' s' (List.mem_cons_of_mem _ hm)) hs

/-! ## Guards on a toy program

  One-limb Elements, b's limbs `[7]`, and the package variable `_tB`.
  `Op(e, a, b)` sets `e.x[0] = a.x[0] + b.x[0]` (a fiat-like call) and
  `Copy(e, a)` sets `e.x = a.x`.

  * `TAdd(q, p1, p2)`, two-field points of Elements (`inline`, affine):
    `b := _tB; t := new(E).Op(&p1.x, &p2.x); u := new(E).Op(&p1.y, b);
    q.x.Copy(t); q.y.Copy(u); return q`.
  * `TAddP(q, p1, p2)`, points of three pointers (`ptrs`): the same with a
    third coordinate, `w := new(E).Op(p1.z, p2.z)`, `q.z.Copy(w)`.
  * `TNew(p)` (`inline`): `b := _tB; r := new(P); r.x.Copy(&p.x);
    r.y.Op(&p.y, b); return r`, which returns a cell it makes.

  The real states have a frame below the call, an environment, cells
  before, between and after the points, points inside an array cell,
  coordinate cells scattered (one inside an array cell), and other package
  variables. Each answer is compared with the real run, and each canonical
  run with what `PointCanon` states. -/

private def tE : GoType := .strct [("x", .array 1 .uint64)]

private def tOp : GoFunc :=
  { params := [("e", .ptr tE), ("a", .ptr tE), ("b", .ptr tE)],
    body := [.store (.idx (.fld (.deref (.var "e")) "x") (.lit 0))
               (.bin .add (.load (.idx (.fld (.deref (.var "a")) "x") (.lit 0)))
                          (.load (.idx (.fld (.deref (.var "b")) "x") (.lit 0)))),
             .ret (.var "e")] }

private def tCopy : GoFunc :=
  { params := [("e", .ptr tE), ("a", .ptr tE)],
    body := [.store (.fld (.deref (.var "e")) "x") (.load (.fld (.deref (.var "a")) "x")),
             .ret (.var "e")] }

private def tAffT : GoType := .strct [("x", tE), ("y", tE)]

private def tPtrT : GoType := .strct [("x", .ptr tE), ("y", .ptr tE), ("z", .ptr tE)]

private def fx (v : String) (f : String) : GoPlace := .fld (.deref (.var v)) f

private def tAdd : GoFunc :=
  { params := [("q", .ptr tAffT), ("p1", .ptr tAffT), ("p2", .ptr tAffT)],
    body := [.define "b" (.global "_tB"),
             .callTo (some (.var "t")) "Op" [.newObj tE, .addr (fx "p1" "x"), .addr (fx "p2" "x")],
             .callTo (some (.var "u")) "Op" [.newObj tE, .addr (fx "p1" "y"), .var "b"],
             .call "Copy" [.addr (fx "q" "x"), .var "t"],
             .call "Copy" [.addr (fx "q" "y"), .var "u"],
             .ret (.var "q")] }

private def tAddP : GoFunc :=
  { params := [("q", .ptr tPtrT), ("p1", .ptr tPtrT), ("p2", .ptr tPtrT)],
    body := [.define "b" (.global "_tB"),
             .callTo (some (.var "t")) "Op" [.newObj tE, .load (fx "p1" "x"), .load (fx "p2" "x")],
             .callTo (some (.var "u")) "Op" [.newObj tE, .load (fx "p1" "y"), .var "b"],
             .callTo (some (.var "w")) "Op" [.newObj tE, .load (fx "p1" "z"), .load (fx "p2" "z")],
             .call "Copy" [.load (fx "q" "x"), .var "t"],
             .call "Copy" [.load (fx "q" "y"), .var "u"],
             .call "Copy" [.load (fx "q" "z"), .var "w"],
             .ret (.var "q")] }

private def tNew : GoFunc :=
  { params := [("p", .ptr tAffT)],
    body := [.define "b" (.global "_tB"),
             .define "r" (.newObj tAffT),
             .call "Copy" [.addr (fx "r" "x"), .addr (fx "p" "x")],
             .call "Op" [.addr (fx "r" "y"), .addr (fx "p" "y"), .var "b"],
             .ret (.var "r")] }

private def tProg : Program :=
  [("TAdd", tAdd), ("TAddP", tAddP), ("TNew", tNew), ("Op", tOp), ("Copy", tCopy)]

private def tNames : List String := ["TAdd", "TAddP", "TNew", "Op", "Copy"]

-- The toy is in the point fragment for `_tB`, the hypothesis of
-- `pointStub_sound`.
#guard fragPtProg tProg "_tB" tNames

private def tv (k : UInt64) : Vector UInt64 1 := #v[k]
private def tadd (a b : Vector UInt64 1) : Vector UInt64 1 := #v[a[0] + b[0]]
private def tbL : Vector UInt64 1 := tv 7
private def tltp (v : Vector UInt64 1) : Bool := v.toList.all (· < 1000)

private def tFI : List Nat → List (APt 1) → Int64 → PtOut 1
  | _, [_, .aff A1, .aff A2], _ =>
    { recv := some (.aff ⟨tadd A1.x A2.x, tadd A1.y tbL⟩), ret := none,
      fresh := [.elem (tadd A1.x A2.x), .elem (tadd A1.y tbL)] }
  | _, _, _ => { recv := none, ret := none, fresh := [] }

private def tFP : List Nat → List (APt 1) → Int64 → PtOut 1
  | _, [_, .proj P1, .proj P2], _ =>
    { recv := some (.proj ⟨tadd P1.x P2.x, tadd P1.y tbL, tadd P1.z P2.z⟩), ret := none,
      fresh := [.elem (tadd P1.x P2.x), .elem (tadd P1.y tbL), .elem (tadd P1.z P2.z)] }
  | _, _, _ => { recv := none, ret := none, fresh := [] }

private def tFN : List Nat → List (APt 1) → Int64 → PtOut 1
  | _, [.aff A], _ => { recv := none, ret := some 0, fresh := [.pt (.aff ⟨A.x, tadd A.y tbL⟩)] }
  | _, _, _ => { recv := none, ret := none, fresh := [] }

private def shI : PointShape :=
  { kinds := [.aff, .aff, .aff], cond := false, pats := [[0, 1, 2], [0, 0, 1], [0, 0, 0]], lt := [1, 2] }
private def shP : PointShape :=
  { kinds := [.proj, .proj, .proj], cond := false, pats := [[0, 1, 2], [0, 0, 1], [0, 0, 0]],
    lt := [1, 2] }
private def shN : PointShape := { kinds := [.aff], cond := false, pats := [[0]], lt := [0] }

private def stubI : Stub := pointStub 1 tbL tltp .inline shI tFI "_tB" 1
private def stubP : Stub := pointStub 1 tbL tltp .ptrs shP tFP "_tB" 1
private def stubN : Stub := pointStub 1 tbL tltp .inline shN tFN "_tB" 1

/-- An answer agrees with a run: the same result, heap, environment, frames
    and package variables (`Store` has no `==`). -/
private def agree (o : Option (Except GoPanic (Option GoValue × State)))
    (r : Except GoPanic (Option GoValue × State)) : Bool :=
  match o, r with
  | some (.ok (v, s1)), .ok (w, s2) =>
    v == w && s1.heap == s2.heap && s1.env == s2.env && s1.frames == s2.frames &&
      s1.globals == s2.globals
  | _, _ => false

private def aff (x y : UInt64) : APt 1 := .aff ⟨tv x, tv y⟩
private def eV (k : UInt64) : GoValue := elementValue (tv k)

private def tStore : Store := ⟨fun _ => #[]⟩

/-- A real state: `heap`, a frame below the call, and `_tB` bound to `cb`
    after another package variable. -/
private def realSt (heap : List GoValue) (g : List (String × Nat)) : State :=
  { env := [("w", .u64 2)], store := tStore, frames := [[("q", .u64 1)]], heap := heap, globals := g }

private def gB : List (String × Nat) := [("_x", 0), ("_tB", 3)]

-- `inline`: q at cell 1 [0], p1 at cell 1 [1] (inside an array), b at 3, p2 at 4.
private def hI (p1x : UInt64) : List GoValue :=
  [.u64 99, .arr [(aff 1 2).val, (aff p1x 20).val], .u64 5, eV 7, (aff 100 200).val, .u64 42]

private def argsI : List GoValue := [.hptr 1 [.idx 0], .hptr 1 [.idx 1], .hptr 4 []]

-- All distinct, the receiver the first operand, all the same: the stub
-- answers, as the real run.
#guard [argsI, [.hptr 1 [.idx 0], .hptr 1 [.idx 0], .hptr 4 []],
    [.hptr 4 [], .hptr 4 [], .hptr 4 []]].all fun a =>
  agree (stubI 3 a (realSt (hI 10) gB)) (invoke tProg (callWith tProg 3) "TAdd" a (realSt (hI 10) gB))
-- The answer itself: q = (10 + 100, 20 + 7); the two cells made land after
-- the six.
#guard (match stubI 3 argsI (realSt (hI 10) gB) with
  | some (.ok (some r, st)) => r == .hptr 1 [.idx 0] &&
      st.heap == [.u64 99, .arr [(aff 110 27).val, (aff 10 20).val], .u64 5, eV 7,
        (aff 100 200).val, .u64 42, eV 110, eV 27]
  | _ => false)
-- It declines: a pattern not listed (q = p2); the receiver the b cell; a
-- point overlapping another (p1 the array holding q); `_tB` unbound; `_tB`
-- bound to a cell that is not b; fuel below the canonical run's; an operand
-- whose limbs fail `ltp`; an argument that is not a pointer.
#guard (stubI 3 [.hptr 1 [.idx 0], .hptr 1 [.idx 1], .hptr 1 [.idx 0]] (realSt (hI 10) gB)).isNone
#guard (stubI 3 [.hptr 3 [], .hptr 1 [.idx 1], .hptr 4 []] (realSt (hI 10) gB)).isNone
#guard (stubI 3 [.hptr 1 [.idx 0], .hptr 1 [], .hptr 4 []] (realSt (hI 10) gB)).isNone
#guard (stubI 3 argsI (realSt (hI 10) [("_x", 0)])).isNone
#guard (stubI 3 argsI (realSt (hI 10) [("_tB", 2)])).isNone
#guard (stubI 3 argsI (realSt ((hI 10).set 3 (eV 8)) gB)).isNone
#guard (stubI 0 argsI (realSt (hI 10) gB)).isNone
#guard (stubI 3 argsI (realSt (hI 5000) gB)).isNone
#guard (stubI 3 [.hptr 1 [.idx 0], .u64 3, .hptr 4 []] (realSt (hI 10) gB)).isNone
-- The canonical runs are what `PointCanon` states, for each pattern.
#guard [([0, 1, 2], [aff 1 2, aff 10 20, aff 100 200]), ([0, 0, 1], [aff 10 20, aff 100 200]),
    ([0, 0, 0], [aff 10 20])].all fun (pat, ops) =>
  let out := tFI pat (pick ops pat) 0
  agree (some (.ok (some (canonRet .inline ops.length out.ret),
      cstate tStore (("_tB", bIdx .inline ops.length) :: gB)
        (canonCells .inline tbL (setRecv ops out.recv) ++ out.fresh.map FCell.val))))
    (invoke tProg (callWith tProg 1) "TAdd" (canonArgs shI pat 0)
      (cstate tStore (("_tB", bIdx .inline ops.length) :: gB) (canonCells .inline tbL ops)))

-- `TNew`: the stub answers with a pointer to the cell made, at the real
-- heap's length.
#guard agree (stubN 3 [.hptr 1 [.idx 1]] (realSt (hI 10) gB))
  (invoke tProg (callWith tProg 3) "TNew" [.hptr 1 [.idx 1]] (realSt (hI 10) gB))
#guard (match stubN 3 [.hptr 1 [.idx 1]] (realSt (hI 10) gB) with
  | some (.ok (some r, st)) => r == .hptr 6 [] && st.heap == hI 10 ++ [(aff 10 27).val]
  | _ => false)
#guard (let ops := [aff 10 20]; let out := tFN [0] ops 0
  agree (some (.ok (some (canonRet .inline 1 out.ret),
      cstate tStore (("_tB", 1) :: gB) (canonCells .inline tbL ops ++ out.fresh.map FCell.val))))
    (invoke tProg (callWith tProg 1) "TNew" (canonArgs shN [0] 0)
      (cstate tStore (("_tB", 1) :: gB) (canonCells .inline tbL ops))))

-- `ptrs`: q at cell 1 [0] and p1 at cell 1 [1] (inside an array), b at 3,
-- p2 at 4; q's z coordinate and p2's z coordinate inside the array cell 6.
private def pS (x y z : Nat × List Step) : GoValue := ptrStruct [x, y, z]

private def hP (p2x : Nat × List Step) (qx : Nat × List Step) : List GoValue :=
  [.u64 99, .arr [pS qx (5, []) (6, [.idx 0]), pS (7, []) (8, []) (9, [])], eV 1, eV 7,
    pS p2x (11, []) (6, [.idx 1]), eV 2, .arr [eV 3, eV 300], eV 10, eV 20, eV 30, eV 100,
    eV 200, .u64 42]

private def hP0 : List GoValue := hP (10, []) (2, [])

#guard [argsI, [.hptr 1 [.idx 0], .hptr 1 [.idx 0], .hptr 4 []],
    [.hptr 4 [], .hptr 4 [], .hptr 4 []]].all fun a =>
  agree (stubP 3 a (realSt hP0 gB)) (invoke tProg (callWith tProg 3) "TAddP" a (realSt hP0 gB))
#guard (match stubP 3 argsI (realSt hP0 gB) with
  | some (.ok (some r, st)) => r == .hptr 1 [.idx 0] &&
      st.heap == [.u64 99, .arr [pS (2, []) (5, []) (6, [.idx 0]), pS (7, []) (8, []) (9, [])],
        eV 110, eV 7, pS (10, []) (11, []) (6, [.idx 1]), eV 27, .arr [eV 330, eV 300], eV 10,
        eV 20, eV 30, eV 100, eV 200, .u64 42, eV 110, eV 27, eV 330]
  | _ => false)
-- It declines: two points sharing a coordinate cell (p2's x is p1's); the
-- receiver's coordinate the b cell; the receiver the b cell; `_tB`
-- unbound; fuel below the canonical run's.
#guard (stubP 3 argsI (realSt (hP (7, []) (2, [])) gB)).isNone
#guard (stubP 3 argsI (realSt (hP (10, []) (3, [])) gB)).isNone
#guard (stubP 3 [.hptr 3 [], .hptr 1 [.idx 1], .hptr 4 []] (realSt hP0 gB)).isNone
#guard (stubP 3 argsI (realSt hP0 [("_x", 0)])).isNone
#guard (stubP 0 argsI (realSt hP0 gB)).isNone
#guard [([0, 1, 2], [APt.proj ⟨tv 1, tv 2, tv 3⟩, .proj ⟨tv 10, tv 20, tv 30⟩,
      .proj ⟨tv 100, tv 200, tv 300⟩]),
    ([0, 0, 1], [APt.proj ⟨tv 10, tv 20, tv 30⟩, .proj ⟨tv 100, tv 200, tv 300⟩]),
    ([0, 0, 0], [APt.proj ⟨tv 10, tv 20, tv 30⟩])].all fun (pat, ops) =>
  let out := tFP pat (pick ops pat) 0
  agree (some (.ok (some (canonRet .ptrs ops.length out.ret),
      cstate tStore (("_tB", bIdx .ptrs ops.length) :: gB)
        (canonCells .ptrs tbL (setRecv ops out.recv) ++ out.fresh.map FCell.val))))
    (invoke tProg (callWith tProg 1) "TAddP" (canonArgs shP pat 0)
      (cstate tStore (("_tB", bIdx .ptrs ops.length) :: gB) (canonCells .ptrs tbL ops)))

/-! ## What the curves' stubs share

  * The fragment check `FragPtProg` assembled from checks of the parts of a
    literal callee list (`FragPtProg.of_parts`), so that each part can be a
    kernel check of its own: a curve whose whole-list check would hold too
    many large bodies at once checks them a few at a time. A part may also
    come from the field layer's check of the same body
    (`fragPtSub_of_fragS`), so that a large fiat body is checked only once.
  * Operand lists of a given length (`aptList1`, `aptList2`, `aptList3`),
    for any limb count.
  * The cells the nistec `Add` and `Double` bodies make (`rcbAddCells`,
    `rcbDoubleCells`), for any limb count and any b: P-224, P-384 and P-521
    have the same bodies, as P-256 does with its coordinates inline. -/

/-- The fragment check of the functions `fs`, each call among `names`. -/
def fragPtSub (prog : Program) (bname : String) (names fs : List String) : Bool :=
  fs.all fun f =>
    match prog.lookup f with
    | some fn => fn.body.all (fragPt bname names)
    | none => false

/-- Every part passes the fragment check, each call among `names`. -/
def FragParts (prog : Program) (bname : String) (names : List String) : List (List String) → Prop
  | [] => True
  | p :: ps => fragPtSub prog bname names p = true ∧ FragParts prog bname names ps

theorem fragPtSub_flatten {prog : Program} {bname : String} {names : List String} :
    ∀ {parts : List (List String)}, FragParts prog bname names parts →
      fragPtSub prog bname names parts.flatten = true
  | [], _ => rfl
  | p :: ps, ⟨h1, h2⟩ => by
    have ih := fragPtSub_flatten h2
    simp only [fragPtSub, List.flatten_cons, List.all_append, Bool.and_eq_true] at h1 ih ⊢
    exact ⟨h1, ih⟩

/-- **The fragment check from its parts.** If the parts of a callee list
    each pass the check (calls among the whole list), the whole list does. -/
theorem FragPtProg.of_parts {prog : Program} {bname : String} {names : List String}
    (parts : List (List String)) (hn : parts.flatten = names)
    (h : FragParts prog bname names parts) : FragPtProg prog bname names := by
  apply FragPtProg.of_check
  have h' := fragPtSub_flatten h
  rw [hn] at h'
  exact h'

/-- A right-hand side of the field code is one of the point code. -/
theorem fragPtA_of_fragE {bname : String} {e : GoExpr} (h : fragE e = true) :
    fragPtA bname e = true := by
  cases e <;> simp_all [fragPtA, fragE]

/-- A statement of the field code, its calls among `names1`, is one of the
    point code with its calls among `names2`, when `names2` holds every name
    of `names1`. -/
theorem fragPt_of_fragS {bname : String} {names1 names2 : List String}
    (hsub : ∀ g, names1.contains g = true → names2.contains g = true) {s : GoStmt}
    (h : fragS names1 s = true) : fragPt bname names2 s = true := by
  cases s
  case define x e => exact fragPtA_of_fragE h
  case call f args =>
    simp only [fragS, Bool.and_eq_true] at h
    simp only [fragPt, fragS, Bool.and_eq_true]
    exact ⟨hsub f h.1, h.2⟩
  case callTo lhs f args => simp [fragS] at h
  case varDecl x t => cases t <;> first | rfl | simp [fragS] at h
  all_goals exact h

/-- **A part from the field layer's check.** A function whose body the field
    layer has checked (`fragS`, calls among `names1`, in a program `link`
    that agrees with `prog` on it) passes the point check, calls among any
    `names2` holding `names1`. The large fiat bodies are checked once, by the
    field layer, and not again here. -/
theorem fragPtSub_of_fragS {prog link : Program} {bname : String} {names1 names2 : List String}
    {f : String} (hl : link.lookup f = prog.lookup f) (hsub : names1.all names2.contains = true)
    (h : ∃ fn, link.lookup f = some fn ∧ fn.body.all (fragS names1) = true) :
    fragPtSub prog bname names2 [f] = true := by
  have hs : ∀ g, names1.contains g = true → names2.contains g = true := fun g hg =>
    (List.all_eq_true.mp hsub) g (by simpa using hg)
  obtain ⟨fn, hfn, hb⟩ := h
  rw [hl] at hfn
  simp only [fragPtSub, List.all_cons, List.all_nil, Bool.and_true, hfn]
  rw [List.all_eq_true] at hb ⊢
  exact fun s hs' => fragPt_of_fragS hs (hb s hs')

theorem aptList1 {n : Nat} {ops : List (APt n)} (h : ops.length = 1) : ∃ a, ops = [a] := by
  rcases ops with _ | ⟨a, _ | ⟨_, _⟩⟩
  all_goals (try (simp only [List.length_cons, List.length_nil] at h; omega))
  exact ⟨a, rfl⟩

theorem aptList2 {n : Nat} {ops : List (APt n)} (h : ops.length = 2) : ∃ a b, ops = [a, b] := by
  rcases ops with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
  all_goals (try (simp only [List.length_cons, List.length_nil] at h; omega))
  exact ⟨a, b, rfl⟩

theorem aptList3 {n : Nat} {ops : List (APt n)} (h : ops.length = 3) : ∃ a b c, ops = [a, b, c] := by
  rcases ops with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩
  all_goals (try (simp only [List.length_cons, List.length_nil] at h; omega))
  exact ⟨a, b, c, rfl⟩

/-- The cells `q.Add(p1, p2)` makes, at the field operations `Fm`, `Fa`,
    `Fs` and b's limbs `bL`: `t0, t1, t2, t3, t4, x3, y3, z3`, in the order
    the body makes them (`new(E)`), each as it stands at the return. -/
def rcbAddCells {n : Nat} (bL : Vector UInt64 n)
    (Fm Fa Fs : Vector UInt64 n → Vector UInt64 n → Vector UInt64 n) (P1 P2 : MPoint n) :
    List (Vector UInt64 n) :=
  let t0 := Fm P1.x P2.x
  let t1 := Fm P1.y P2.y
  let t2 := Fm P1.z P2.z
  let t3 := Fa P1.x P1.y
  let t4 := Fa P2.x P2.y
  let t3 := Fm t3 t4
  let t4 := Fa t0 t1
  let t3 := Fs t3 t4
  let t4 := Fa P1.y P1.z
  let x3 := Fa P2.y P2.z
  let t4 := Fm t4 x3
  let x3 := Fa t1 t2
  let t4 := Fs t4 x3
  let x3 := Fa P1.x P1.z
  let y3 := Fa P2.x P2.z
  let x3 := Fm x3 y3
  let y3 := Fa t0 t2
  let y3 := Fs x3 y3
  let z3 := Fm bL t2
  let x3 := Fs y3 z3
  let z3 := Fa x3 x3
  let x3 := Fa x3 z3
  let z3 := Fs t1 x3
  let x3 := Fa t1 x3
  let y3 := Fm bL y3
  let t1 := Fa t2 t2
  let t2 := Fa t1 t2
  let y3 := Fs y3 t2
  let y3 := Fs y3 t0
  let t1 := Fa y3 y3
  let y3 := Fa t1 y3
  let t1 := Fa t0 t0
  let t0 := Fa t1 t0
  let t0 := Fs t0 t2
  let t1 := Fm t4 y3
  let t2 := Fm t0 y3
  let y3 := Fm x3 z3
  let y3 := Fa y3 t2
  let x3 := Fm t3 x3
  let x3 := Fs x3 t1
  let z3 := Fm t4 z3
  let t1 := Fm t3 t0
  let z3 := Fa z3 t1
  [t0, t1, t2, t3, t4, x3, y3, z3]

/-- The cells `q.Double(p)` makes, at the field operations `Fm`, `Fa`, `Fs`,
    `Fq` and b's limbs `bL`: `t0, t1, t2, t3, z3, y3, x3`, in the order the
    body makes them, each as it stands at the return. -/
def rcbDoubleCells {n : Nat} (bL : Vector UInt64 n)
    (Fm Fa Fs : Vector UInt64 n → Vector UInt64 n → Vector UInt64 n)
    (Fq : Vector UInt64 n → Vector UInt64 n) (P : MPoint n) : List (Vector UInt64 n) :=
  let t0 := Fq P.x
  let t1 := Fq P.y
  let t2 := Fq P.z
  let t3 := Fm P.x P.y
  let t3 := Fa t3 t3
  let z3 := Fm P.x P.z
  let z3 := Fa z3 z3
  let y3 := Fm bL t2
  let y3 := Fs y3 z3
  let x3 := Fa y3 y3
  let y3 := Fa x3 y3
  let x3 := Fs t1 y3
  let y3 := Fa t1 y3
  let y3 := Fm x3 y3
  let x3 := Fm x3 t3
  let t3 := Fa t2 t2
  let t2 := Fa t2 t3
  let z3 := Fm bL z3
  let z3 := Fs z3 t2
  let z3 := Fs z3 t0
  let t3 := Fa z3 z3
  let z3 := Fa z3 t3
  let t3 := Fa t0 t0
  let t0 := Fa t3 t0
  let t0 := Fs t0 t2
  let t0 := Fm t0 z3
  let y3 := Fa y3 t0
  let t0 := Fm P.y P.z
  let t0 := Fa t0 t0
  let z3 := Fm t0 z3
  let x3 := Fs x3 z3
  let z3 := Fm t0 t1
  let z3 := Fa z3 z3
  let z3 := Fa z3 z3
  [t0, t1, t2, t3, z3, y3, x3]

end Go.Compose
