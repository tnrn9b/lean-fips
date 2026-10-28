/-
  Go/Value.lean — runtime values, the slice store, and the evaluation state of
  the Go fragment.

  Only type definitions live here. Slices are references into a store rather
  than Lean arrays, so that aliasing (two slices over one backing array) is
  observable; see Review Focus item 5 in the plan.
-/

namespace Go

/-- A Go slice header: backing array `base`, then `len` elements starting at
    element offset `off`. -/
structure SliceRef where
  base : Nat
  off : Nat
  len : Nat
  deriving DecidableEq, Repr

/-- Runtime values. -/
inductive GoValue where
  | u8 (v : UInt8)
  | u32 (v : UInt32)
  | u64 (v : UInt64)
  | i32 (v : Int32)
  | i64 (v : Int64)
  | sl (s : SliceRef)
  | bool (b : Bool)
  deriving DecidableEq, Repr

/-- Backing arrays, indexed by `SliceRef.base`. Function-valued, so `Store`
    has neither `DecidableEq` nor `Repr`. -/
structure Store where
  arrays : Nat → Array UInt8

/-- Evaluation state: variable environment and the store. -/
structure State where
  env : List (String × GoValue)
  store : Store

/-- Why evaluation stopped abnormally. -/
inductive GoPanic where
  | msg (s : String)
  | typeError
  deriving DecidableEq, Repr

end Go
