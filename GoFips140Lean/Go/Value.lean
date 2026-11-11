/-
  Go/Value.lean — runtime values, the slice store, and the evaluation state of
  the Go fragment.

  Only type definitions live here. Slices are references into a store rather
  than Lean arrays, so that aliasing (two slices over one backing array) is
  observable; see `Store` below and NOTES.md, "Aliasing is stated over the store model because it cannot be stated over `Array`".
-/

namespace Go

/-- A Go slice header: backing array `base`, then `len` elements starting at
    element offset `off`. -/
structure SliceRef where
  base : Nat
  off : Nat
  len : Nat
  deriving DecidableEq, Repr

/-- One step of a path into a value: element `i` of an array, or field `f` of
    a struct. -/
inductive Step where
  | idx (i : Nat)
  | fld (f : String)
  deriving DecidableEq, Repr

/-- A pointer: variable `var` of call frame `frame`, then `path` into its
    value. Frame `k` counts from the bottom of the call stack (see
    `State.frames`), so a pointer to a caller's local stays valid while the
    callee runs: the caller's frame keeps its number. -/
structure Ptr where
  frame : Nat
  var : String
  path : List Step
  deriving DecidableEq, Repr

/-- Runtime values.

    `arr` and `strct` are VALUES, not references: assigning one copies it, as
    Go's arrays and structs are copied. A struct is its fields in declaration
    order. A `ptr` names a location in a call frame (see `Ptr`). An `hptr`
    names heap cell `cell` of `State.heap`, then `path` into its value; heap
    cells are never freed, so an `hptr` stays valid for the rest of the run.
    `nilPtr` is Go's nil pointer, written by lowering only for `nil` as a
    returned result of pointer type: it may be returned and compared, and a
    dereference or a store through it names no location, so it stops the
    run (Go's nil-dereference panic). There is no nil slice.

    Two kinds of slice. `sl` is a byte slice over the store (`SliceRef`),
    used by the embedded `subtle` functions. `hslice cell path off len cap`
    is a slice of the array held in heap cell `cell` at `path`: `len`
    elements starting at element `off`, with room for `cap` elements from
    `off`. It is built only from a heap pointer or another heap slice, never
    from a frame location, so it stays valid for the rest of the run, as an
    `hptr` does.

    `err msg` is a value of Go's `error` interface: `none` is the nil error
    and `some m` an error made by `errors.New(m)`. `errVal t v` is another
    value of `error`: one whose dynamic type is the declared type `t`, whose
    underlying type is an integer, and whose value is the integer `v`
    (`KeySizeError(n)` in aes). It is never the nil error.

    `nilPtr` and `errVal` follow `err`, so every earlier constructor keeps
    its index. Both were checked against go1.24.7 by tools/goprobe-nil.

    `u16` is a value of Go's `uint16`. It is only read and widened to
    `uint64` (Prelude's `u16_to_u64`); no operator takes one. It is last,
    so every earlier constructor keeps its index.

    `GoValue` is a nested inductive (`arr` holds a `List GoValue`), so
    `DecidableEq` is written by hand below, as for `GoStmt`. -/
inductive GoValue where
  | u8 (v : UInt8)
  | u32 (v : UInt32)
  | u64 (v : UInt64)
  | i8 (v : Int8)
  | i32 (v : Int32)
  | i64 (v : Int64)
  | sl (s : SliceRef)
  | bool (b : Bool)
  | arr (es : List GoValue)
  | strct (fs : List (String × GoValue))
  | ptr (p : Ptr)
  | hptr (cell : Nat) (path : List Step)
  | hslice (cell : Nat) (path : List Step) (off len cap : Nat)
  | err (msg : Option String)
  | nilPtr
  | errVal (t : String) (v : GoValue)
  | u16 (v : UInt16)
  deriving Repr

/-! ### `DecidableEq GoValue`

  Hand-written because of the nesting: three mutually recursive functions, for
  a value, a list of values and a list of fields, each structurally recursive.
  Off-diagonal constructor pairs are closed by `nofun`. -/

mutual

def GoValue.eqDec : (a b : GoValue) → Decidable (a = b)
  | .u8 x, b => by
      cases b
      case u8 y =>
        exact decidable_of_iff (x = y)
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .u32 x, b => by
      cases b
      case u32 y =>
        exact decidable_of_iff (x = y)
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .u64 x, b => by
      cases b
      case u64 y =>
        exact decidable_of_iff (x = y)
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .i8 x, b => by
      cases b
      case i8 y =>
        exact decidable_of_iff (x = y)
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .i32 x, b => by
      cases b
      case i32 y =>
        exact decidable_of_iff (x = y)
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .i64 x, b => by
      cases b
      case i64 y =>
        exact decidable_of_iff (x = y)
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .sl x, b => by
      cases b
      case sl y =>
        exact decidable_of_iff (x = y)
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .bool x, b => by
      cases b
      case bool y =>
        exact decidable_of_iff (x = y)
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .arr xs, b => by
      cases b
      case arr ys =>
        exact match GoValue.eqDecList xs ys with
          | isTrue h => isTrue (by subst h; rfl)
          | isFalse h => isFalse (by intro e; injection e with e1; exact h e1)
      all_goals exact isFalse nofun
  | .strct xs, b => by
      cases b
      case strct ys =>
        exact match GoValue.eqDecFields xs ys with
          | isTrue h => isTrue (by subst h; rfl)
          | isFalse h => isFalse (by intro e; injection e with e1; exact h e1)
      all_goals exact isFalse nofun
  | .ptr x, b => by
      cases b
      case ptr y =>
        exact decidable_of_iff (x = y)
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .hptr c p, b => by
      cases b
      case hptr c' p' =>
        exact decidable_of_iff (c = c' ∧ p = p')
          ⟨fun ⟨h1, h2⟩ => by subst h1 h2; rfl,
           fun h => by injection h with h1 h2; exact ⟨h1, h2⟩⟩
      all_goals exact isFalse nofun
  | .hslice c p o l k, b => by
      cases b
      case hslice c' p' o' l' k' =>
        exact decidable_of_iff (c = c' ∧ p = p' ∧ o = o' ∧ l = l' ∧ k = k')
          ⟨fun ⟨h1, h2, h3, h4, h5⟩ => by subst h1 h2 h3 h4 h5; rfl,
           fun h => by injection h with h1 h2 h3 h4 h5; exact ⟨h1, h2, h3, h4, h5⟩⟩
      all_goals exact isFalse nofun
  | .err m, b => by
      cases b
      case err m' =>
        exact decidable_of_iff (m = m')
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun
  | .nilPtr, b => by
      cases b
      case nilPtr => exact isTrue rfl
      all_goals exact isFalse nofun
  | .errVal t v, b => by
      cases b
      case errVal t' v' =>
        exact match decEq t t', GoValue.eqDec v v' with
          | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
          | isFalse h, _ => isFalse (by intro e; injection e with e1 e2; exact h e1)
          | _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)
      all_goals exact isFalse nofun
  | .u16 x, b => by
      cases b
      case u16 y =>
        exact decidable_of_iff (x = y)
          ⟨fun h => by subst h; rfl, fun h => by injection h⟩
      all_goals exact isFalse nofun

def GoValue.eqDecList : (as bs : List GoValue) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun
  | a :: as, b :: bs =>
      match GoValue.eqDec a b, GoValue.eqDecList as bs with
      | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
      | isFalse h, _ => isFalse (by intro e; injection e with e1 e2; exact h e1)
      | _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)

def GoValue.eqDecFields : (as bs : List (String × GoValue)) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun
  | (x, a) :: as, (y, b) :: bs =>
      match decEq x y, GoValue.eqDec a b, GoValue.eqDecFields as bs with
      | isTrue h1, isTrue h2, isTrue h3 => isTrue (by subst h1 h2 h3; rfl)
      | isFalse h, _, _ =>
          isFalse (by intro e; injection e with e1 e2; injection e1 with e3; exact h e3)
      | _, isFalse h, _ =>
          isFalse (by intro e; injection e with e1 e2; injection e1 with e3 e4; exact h e4)
      | _, _, isFalse h => isFalse (by intro e; injection e with e1 e2; exact h e2)

end

instance : DecidableEq GoValue := GoValue.eqDec

/-- Backing arrays, indexed by `SliceRef.base`. Function-valued, so `Store`
    has neither `DecidableEq` nor `Repr`. -/
structure Store where
  arrays : Nat → Array UInt8

/-- Evaluation state: variable environment, the store, the call stack, the
    heap and the package variables.

    `env` is the CURRENT frame. `frames` holds the callers' environments,
    bottom first: frame `k` is `frames[k]` for `k < frames.length`, and the
    current frame's number is `frames.length`. A call pushes the caller's
    `env` on the end and a return pops it, so frame numbers below the current
    one never change while a callee runs.

    `heap` holds the cells that `new(T)`, `make`, the package variables and
    the locals declared on the heap (`varDeclHeap`) allocate, cell `n` at
    index `n`. It only grows: no cell is ever freed or popped, so an
    `hptr` to it stays valid across returns. `globals` maps each package
    variable to its cell. -/
structure State where
  env : List (String × GoValue)
  store : Store
  frames : List (List (String × GoValue)) := []
  heap : List GoValue := []
  globals : List (String × Nat) := []

/-- Why evaluation stopped abnormally. -/
inductive GoPanic where
  | msg (s : String)
  | typeError
  /-- The call depth exceeded the fuel given to the program runner.

      NOT A GO PANIC. Go has no such outcome; it is an artefact of making the
      evaluator a total Lean function. A result of `.outOfFuel` says nothing
      about what the Go program does, only that more fuel is needed to find
      out. -/
  | outOfFuel
  deriving DecidableEq, Repr

end Go
