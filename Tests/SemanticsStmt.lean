import GoFips140Lean.Go.Semantics

/-! # Statement semantics

`evalStmts` runs a statement list; `runFn` binds named parameters and runs a
function body. Both have a panic channel (`Except GoPanic`) that `evalExpr`
does not, so the three things that distinguish statements from expressions are
pinned here: sequencing (a taken `return` stops the list), panics (`ifPanic`
is an `Except.error`, never a return value), and the counted loop.

Every section below states what it pins. -/

open Go

/-! ## Comparing results

  `Store` is function-valued, so it has no `DecidableEq` and a result
  containing one cannot be `#guard`ed directly. The original design writes

      #guard runFn compareBody ["x", "y"] [emptySlice, emptySlice] store0
        = .ok (some (GoValue.i64 1), store0)

  which does not elaborate for that reason. The projections below recover the
  decidable parts: the returned value, the panic, the final environment, and
  one backing array at a time. `none` from `retOf` means "panicked", which the
  companion `panOf` then names, so no case is silently conflated. -/

/-- The value a `runFn` returned, or `none` if it panicked. The inner `Option`
    is the function's own result: `some none` is a void return. -/
def retOf (r : Except GoPanic (Option GoValue × Store)) : Option (Option GoValue) :=
  match r with
  | .ok (v, _) => some v
  | .error _ => none

/-- The panic a `runFn` raised, if it raised one. -/
def panOf (r : Except GoPanic (Option GoValue × Store)) : Option GoPanic :=
  match r with
  | .ok _ => none
  | .error p => some p

/-- Backing array `b` after a `runFn`, or `none` if it panicked. -/
def arrOf (r : Except GoPanic (Option GoValue × Store)) (b : Nat) : Option (Array UInt8) :=
  match r with
  | .ok (_, s) => some (s.arrays b)
  | .error _ => none

/-- The value an `evalStmts` returned, or `none` if it panicked. -/
def sRetOf (r : Except GoPanic (State × Option GoValue)) : Option (Option GoValue) :=
  match r with
  | .ok (_, v) => some v
  | .error _ => none

/-- The panic an `evalStmts` raised, if it raised one. -/
def sPanOf (r : Except GoPanic (State × Option GoValue)) : Option GoPanic :=
  match r with
  | .ok _ => none
  | .error p => some p

/-- The environment after an `evalStmts`, or `none` if it panicked. -/
def sEnvOf (r : Except GoPanic (State × Option GoValue)) :
    Option (List (String × GoValue)) :=
  match r with
  | .ok (st, _) => some st.env
  | .error _ => none

/-- Backing array `b` after an `evalStmts`. -/
def sArrOf (r : Except GoPanic (State × Option GoValue)) (b : Nat) : Option (Array UInt8) :=
  match r with
  | .ok (st, _) => some (st.store.arrays b)
  | .error _ => none

/-- Which way control left a statement list, at the `Flow` level that
    `evalStmts` collapses. -/
def flowOf (r : Except GoPanic (State × Flow)) : Option Flow :=
  match r with
  | .ok (_, fl) => some fl
  | .error _ => none

/-! ## Fixtures

  Array 0 is `#[1,2,3,4]`, array 1 is an identical copy, array 2 is
  `#[9,9,9,9]`, array 3 is `#[1,2,9,4]` (differs from array 0 at index 2).
  Every other array is empty. -/

def store0 : Store :=
  { arrays := fun i =>
      if i = 0 then #[1, 2, 3, 4]
      else if i = 1 then #[1, 2, 3, 4]
      else if i = 2 then #[9, 9, 9, 9]
      else if i = 3 then #[1, 2, 9, 4]
      else #[] }

/-- A zero-length slice. the subject. -/
def emptySlice : GoValue := .sl ⟨0, 0, 0⟩
/-- A second zero-length slice, over a different backing array. -/
def emptySlice' : GoValue := .sl ⟨2, 0, 0⟩
def oneByte : GoValue := .sl ⟨0, 0, 1⟩
def oneByte' : GoValue := .sl ⟨1, 0, 1⟩
def oneByteNe : GoValue := .sl ⟨2, 0, 1⟩
def fullA : GoValue := .sl ⟨0, 0, 4⟩
def fullB : GoValue := .sl ⟨1, 0, 4⟩
def fullC : GoValue := .sl ⟨2, 0, 4⟩
def fullD : GoValue := .sl ⟨3, 0, 4⟩
def shortSlice : GoValue := .sl ⟨0, 0, 2⟩
def longSlice : GoValue := .sl ⟨1, 0, 4⟩
def one : GoValue := .i64 1
def zero : GoValue := .i64 0

/-- The empty state over `store0`. -/
def est : State := { env := [], store := store0 }

/-! ## The embedded bodies

  `ConstantTimeCompare` and `ConstantTimeCopy` from
  `crypto/internal/fips140/subtle/constant_time.go`, as statement lists.
  `GoExpr` has no call constructor, so `ConstantTimeByteEq(v, 0)` is inlined
  as its own body `int((uint32(v^0) - 1) >> 31)`, which the expression semantics pinned.

  The loop counter in both is Go's `int` (`i := 0` with `len(x)` as the
  bound), so `forCount` binds it as `GoValue.i64`. -/

/-- ```go
    func ConstantTimeCompare(x, y []byte) int {
        if len(x) != len(y) { return 0 }
        var v byte
        for i := 0; i < len(x); i++ { v |= x[i] ^ y[i] }
        return ConstantTimeByteEq(v, 0)
    }
    ``` -/
def compareBody : List GoStmt :=
  [ .ifReturn (.bin .ne (.len (.var "x")) (.len (.var "y"))) (.conv .int (.lit 0))
  , .varDecl "v" .byte
  , .forCount "i" (.len (.var "x"))
      [ .compound .or "v"
          (.bin .xor (.index (.var "x") (.var "i")) (.index (.var "y") (.var "i"))) ]
  , .ret (.conv .int
      (.bin .shr
        (.bin .sub (.conv .uint32 (.bin .xor (.var "v") (.lit 0))) (.lit 1))
        (.lit 31))) ]

/-- ```go
    func ConstantTimeCopy(v int, x, y []byte) {
        if len(x) != len(y) { panic("subtle: slices have different lengths") }
        xmask := byte(v - 1)
        ymask := byte(^(v - 1))
        for i := 0; i < len(x); i++ { x[i] = x[i]&xmask | y[i]&ymask }
    }
    ``` -/
def copyBody : List GoStmt :=
  [ .ifPanic (.bin .ne (.len (.var "x")) (.len (.var "y")))
      "subtle: slices have different lengths"
  , .define "xmask" (.conv .byte (.bin .sub (.var "v") (.lit 1)))
  , .define "ymask" (.conv .byte (.bnot (.bin .sub (.var "v") (.lit 1))))
  , .forCount "i" (.len (.var "x"))
      [ .assignIdx (.var "x") (.var "i")
          (.bin .or
            (.bin .and (.index (.var "x") (.var "i")) (.var "xmask"))
            (.bin .and (.index (.var "y") (.var "i")) (.var "ymask"))) ]
  , .retVoid ]

/-! ## The two basic checks

  Adapted as described under "Comparing results": the value component is
  compared, and the store is compared array by array where it matters. -/

-- a loop bounded by len of an empty slice runs zero
-- iterations, and ConstantTimeCompare of two empty slices is 1.
#guard retOf (runFn compareBody ["x", "y"] [emptySlice, emptySlice] store0)
  = some (some (GoValue.i64 1))
-- ... and the store is untouched, which is the other half of `= (…, store0)`.
#guard arrOf (runFn compareBody ["x", "y"] [emptySlice, emptySlice] store0) 0
  = some #[1, 2, 3, 4]

-- ifPanic with a true condition yields an error, not a return value.
#guard retOf (runFn copyBody ["v", "x", "y"] [one, shortSlice, longSlice] store0) = none
#guard panOf (runFn copyBody ["v", "x", "y"] [one, shortSlice, longSlice] store0)
  = some (GoPanic.msg "subtle: slices have different lengths")

/-! ### The empty case is genuinely exercised, not short-circuited

  the empty-slice case asks that the empty case not pass by accident. It does
  not: with `x` and `y` empty, a loop that ran even ONE iteration would
  evaluate `x[0]`, which `evalExpr` refuses out of bounds, and `runFn` would
  be `.error .typeError` rather than `.ok (some 1)`. So the `some (some 1)`
  above can only come from zero iterations.

  The guards below make that reasoning checkable rather than asserted: the
  same loop over the same store with a NON-empty slice does run, and `x[0]`
  is reachable, so the refusal in the empty case is about the count and not
  about the store being unusable. -/

-- One element, equal: the loop runs once and the answer is still 1.
#guard retOf (runFn compareBody ["x", "y"] [oneByte, oneByte'] store0)
  = some (some (GoValue.i64 1))
-- One element, unequal (1 vs 9): the loop runs once and the answer is 0.
#guard retOf (runFn compareBody ["x", "y"] [oneByte, oneByteNe] store0)
  = some (some (GoValue.i64 0))
-- Four elements, equal.
#guard retOf (runFn compareBody ["x", "y"] [fullA, fullB] store0)
  = some (some (GoValue.i64 1))
-- Four elements differing only at index 2: caught, so every iteration ran.
#guard retOf (runFn compareBody ["x", "y"] [fullA, fullD] store0)
  = some (some (GoValue.i64 0))
-- Length mismatch: the `ifReturn` guard fires and returns 0 WITHOUT panicking.
#guard retOf (runFn compareBody ["x", "y"] [shortSlice, longSlice] store0)
  = some (some (GoValue.i64 0))
#guard panOf (runFn compareBody ["x", "y"] [shortSlice, longSlice] store0) = none
-- An empty slice against a non-empty one is a length mismatch, so 0 — NOT 1.
-- This is the case that would be wrong if the empty-slice answer came from
-- the length guard being skipped rather than from the loop not running.
#guard retOf (runFn compareBody ["x", "y"] [emptySlice, oneByte] store0)
  = some (some (GoValue.i64 0))
-- Two empty slices over DIFFERENT backing arrays: still 1. The answer depends
-- on the lengths and the (vacuous) loop, not on which array is behind them.
#guard retOf (runFn compareBody ["x", "y"] [emptySlice, emptySlice'] store0)
  = some (some (GoValue.i64 1))

/-! ### A zero-bound loop in isolation

  Stripped of `ConstantTimeCompare`, so the zero-iteration behaviour is
  pinned on its own: the body is a statement that WOULD fail if it ran. -/

-- The body indexes an empty slice, so it cannot run. Bound 0 ⇒ it does not.
#guard sRetOf (evalStmts { env := [("e", emptySlice), ("v", .u8 0)], store := store0 }
    [ .forCount "i" (.len (.var "e"))
        [ .compound .or "v" (.index (.var "e") (.var "i")) ] ])
  = some none
-- `v` is untouched, confirming zero iterations rather than a swallowed error.
#guard sEnvOf (evalStmts { env := [("e", emptySlice), ("v", .u8 0)], store := store0 }
    [ .forCount "i" (.len (.var "e"))
        [ .compound .or "v" (.index (.var "e") (.var "i")) ] ])
  = some [("e", emptySlice), ("v", GoValue.u8 0)]
-- The same loop over a length-1 slice DOES run, and fails nothing: proof the
-- body is well-formed and the zero-iteration result above is about the count.
#guard sEnvOf (evalStmts { env := [("e", oneByte), ("v", .u8 0)], store := store0 }
    [ .forCount "i" (.len (.var "e"))
        [ .compound .or "v" (.index (.var "e") (.var "i")) ] ])
  = some [("e", oneByte), ("v", GoValue.u8 1)]
-- A literal zero bound, with a body that would be refused if it ran.
#guard sRetOf (evalStmts est
    [ .forCount "i" (.conv .int (.lit 0)) [ .ret (.var "undeclared") ] ])
  = some none
-- Bound 1 with that same body: the body DOES run and the refusal surfaces.
#guard sPanOf (evalStmts est
    [ .forCount "i" (.conv .int (.lit 1)) [ .ret (.var "undeclared") ] ])
  = some GoPanic.typeError

/-! ## `ConstantTimeCopy`: the store, and `ifPanic`

  Go's own doc: "ConstantTimeCopy copies the contents of y into x iff v == 1."
  So `v = 1` COPIES (`x` becomes `y`) and `v = 0` keeps `x`. The masks are
  `xmask = byte(v-1)` and `ymask = byte(^(v-1))`, so at `v = 1` they are
  `0x00` and `0xFF` — `x[i]&0 | y[i]&0xFF` is `y[i]`. Checked by evaluating
  the two mask expressions directly, because the polarity is easy to get
  backwards from the names alone.

  Array 0 is `#[1,2,3,4]` and array 2 is `#[9,9,9,9]`. -/

-- v = 1: x is overwritten with y, which is Go's "copies y into x iff v == 1".
#guard arrOf (runFn copyBody ["v", "x", "y"] [one, fullA, fullC] store0) 0
  = some #[9, 9, 9, 9]
-- v = 0: x is kept.
#guard arrOf (runFn copyBody ["v", "x", "y"] [zero, fullA, fullC] store0) 0
  = some #[1, 2, 3, 4]
-- The masks themselves, pinned so the polarity above is not taken on trust.
#guard evalExpr { env := [("v", .i64 1)], store := store0 }
    (.conv .byte (.bin .sub (.var "v") (.lit 1))) = some (GoValue.u8 0)
#guard evalExpr { env := [("v", .i64 1)], store := store0 }
    (.conv .byte (.bnot (.bin .sub (.var "v") (.lit 1)))) = some (GoValue.u8 255)
#guard evalExpr { env := [("v", .i64 0)], store := store0 }
    (.conv .byte (.bin .sub (.var "v") (.lit 1))) = some (GoValue.u8 255)
#guard evalExpr { env := [("v", .i64 0)], store := store0 }
    (.conv .byte (.bnot (.bin .sub (.var "v") (.lit 1)))) = some (GoValue.u8 0)
-- y is never written, whichever way the selection goes.
#guard arrOf (runFn copyBody ["v", "x", "y"] [one, fullA, fullC] store0) 2
  = some #[9, 9, 9, 9]
-- A void function returns no value, and that is `some none`, not a panic.
#guard retOf (runFn copyBody ["v", "x", "y"] [zero, fullA, fullC] store0) = some none
-- the empty-slice case for the copy: empty slices mean zero iterations, no panic,
-- and an untouched store.
#guard retOf (runFn copyBody ["v", "x", "y"] [zero, emptySlice, emptySlice] store0)
  = some none
#guard arrOf (runFn copyBody ["v", "x", "y"] [zero, emptySlice, emptySlice] store0) 0
  = some #[1, 2, 3, 4]
-- `off` is respected: a window over elements 1..2 writes only those.
#guard arrOf (runFn copyBody ["v", "x", "y"]
    [one, .sl ⟨0, 1, 2⟩, .sl ⟨2, 1, 2⟩] store0) 0
  = some #[1, 9, 9, 4]

/-! ### `ifPanic` is an error, never a return value

  A panic is modelled behaviour: the model says what the Go function DOES on a
  length mismatch, rather than assuming the case away. Both directions of the
  mismatch are pinned, and the panic is checked to carry the Go source's own
  message so a caller can tell this panic from any other. -/

#guard panOf (runFn copyBody ["v", "x", "y"] [one, longSlice, shortSlice] store0)
  = some (GoPanic.msg "subtle: slices have different lengths")
-- Nothing after the panic runs: the store is NOT the post-loop store, and the
-- result carries no value at all.
#guard arrOf (runFn copyBody ["v", "x", "y"] [one, shortSlice, longSlice] store0) 0
  = none
-- An empty slice against a non-empty one panics, rather than copying nothing.
#guard panOf (runFn copyBody ["v", "x", "y"] [zero, emptySlice, oneByte] store0)
  = some (GoPanic.msg "subtle: slices have different lengths")
-- A false `ifPanic` condition simply falls through.
#guard sRetOf (evalStmts est [ .ifPanic (.bin .eq (.conv .int (.lit 0)) (.conv .int (.lit 1))) "no" ])
  = some none
#guard sPanOf (evalStmts est [ .ifPanic (.bin .eq (.conv .int (.lit 0)) (.conv .int (.lit 1))) "no" ])
  = none
-- The message is carried verbatim, so two different panics are distinguishable.
#guard sPanOf (evalStmts est
    [ .ifPanic (.bin .eq (.conv .int (.lit 1)) (.conv .int (.lit 1))) "first" ])
  = some (GoPanic.msg "first")
#guard sPanOf (evalStmts est
    [ .ifPanic (.bin .eq (.conv .int (.lit 1)) (.conv .int (.lit 1))) "second" ])
  = some (GoPanic.msg "second")
-- A panic is NOT a typeError: the two channels are distinguishable, so a
-- caller can tell "the Go program panicked" from "the fragment refuses this".
#guard sPanOf (evalStmts est
    [ .ifPanic (.bin .eq (.conv .int (.lit 1)) (.conv .int (.lit 1))) "boom" ])
  ≠ some GoPanic.typeError

/-! ## Conditions must be `bool`

  Go has no truthiness. the comparisons yield `GoValue.bool`, so a
  numeric condition means the transliteration is wrong, and that is an error
  rather than a falsy value — which is the dangerous reading, because a
  numeric-as-falsy would silently skip a guard. -/

#guard sPanOf (evalStmts est [ .ifReturn (.conv .int (.lit 0)) (.conv .int (.lit 7)) ])
  = some GoPanic.typeError
#guard sPanOf (evalStmts est [ .ifReturn (.conv .int (.lit 1)) (.conv .int (.lit 7)) ])
  = some GoPanic.typeError
#guard sPanOf (evalStmts est [ .ifPanic (.conv .int (.lit 1)) "m" ])
  = some GoPanic.typeError
#guard sPanOf (evalStmts { env := [("s", fullA)], store := store0 }
    [ .ifReturn (.var "s") (.conv .int (.lit 7)) ]) = some GoPanic.typeError
-- An ill-typed condition is refused too, rather than treated as false.
#guard sPanOf (evalStmts est [ .ifReturn (.lit 1) (.conv .int (.lit 7)) ])
  = some GoPanic.typeError
-- A genuine bool works both ways.
#guard sRetOf (evalStmts { env := [("b", .bool true)], store := store0 }
    [ .ifReturn (.var "b") (.conv .int (.lit 7)) ]) = some (some (GoValue.i64 7))
#guard sRetOf (evalStmts { env := [("b", .bool false)], store := store0 }
    [ .ifReturn (.var "b") (.conv .int (.lit 7)) ]) = some none

/-! ## Sequencing

  Statements run in order; the first `return` stops the list and nothing after
  it runs. A panic propagates and nothing after it runs either. -/

#guard sRetOf (evalStmts est
    [ .define "a" (.conv .int (.lit 1))
    , .ret (.var "a")
    , .ret (.conv .int (.lit 99)) ]) = some (some (GoValue.i64 1))
-- A statement after the return does not run: a refusal there is not reached.
#guard sPanOf (evalStmts est
    [ .ret (.conv .int (.lit 1)), .ret (.var "undeclared") ]) = none
-- Nor does a statement after a panic.
#guard sPanOf (evalStmts est
    [ .ifPanic (.bin .eq (.conv .int (.lit 1)) (.conv .int (.lit 1))) "stop"
    , .ret (.var "undeclared") ]) = some (GoPanic.msg "stop")
-- An empty list falls through with no value and changes nothing.
#guard sRetOf (evalStmts est []) = some none
#guard sEnvOf (evalStmts est []) = some []
-- `retVoid` stops the list and produces no value — the same `none` as falling
-- off the end, which is what `evalStmts` collapsing `Flow` means.
#guard sRetOf (evalStmts est [ .retVoid, .ret (.conv .int (.lit 9)) ]) = some none
-- Earlier statements' effects survive into later ones.
#guard sRetOf (evalStmts est
    [ .define "a" (.conv .int (.lit 2))
    , .define "b" (.bin .mul (.var "a") (.conv .int (.lit 3)))
    , .ret (.var "b") ]) = some (some (GoValue.i64 6))

/-! ## `varDecl`, `define`, `assign`, `compound` -/

-- `var x T` is T's zero value, at each scalar type.
#guard sRetOf (evalStmts est [ .varDecl "z" .byte, .ret (.var "z") ])
  = some (some (GoValue.u8 0))
#guard sRetOf (evalStmts est [ .varDecl "z" .uint8, .ret (.var "z") ])
  = some (some (GoValue.u8 0))
#guard sRetOf (evalStmts est [ .varDecl "z" .uint32, .ret (.var "z") ])
  = some (some (GoValue.u32 0))
#guard sRetOf (evalStmts est [ .varDecl "z" .uint64, .ret (.var "z") ])
  = some (some (GoValue.u64 0))
#guard sRetOf (evalStmts est [ .varDecl "z" .int32, .ret (.var "z") ])
  = some (some (GoValue.i32 0))
#guard sRetOf (evalStmts est [ .varDecl "z" .int64, .ret (.var "z") ])
  = some (some (GoValue.i64 0))
#guard sRetOf (evalStmts est [ .varDecl "z" .int, .ret (.var "z") ])
  = some (some (GoValue.i64 0))
-- `var x []byte` is refused: Go's zero slice is `nil`, which the fragment
-- does not have, and a zero-length header over array 0 is not the same thing.
#guard sPanOf (evalStmts est [ .varDecl "z" (.slice .byte) ])
  = some GoPanic.typeError

-- `x := e` prepends, so it shadows rather than overwriting, as Go's `:=` does
-- in a new block. The outer binding is still there underneath.
#guard sEnvOf (evalStmts { env := [("a", .i64 1)], store := store0 }
    [ .define "a" (.conv .int (.lit 2)) ])
  = some [("a", GoValue.i64 2), ("a", GoValue.i64 1)]
#guard sRetOf (evalStmts { env := [("a", .i64 1)], store := store0 }
    [ .define "a" (.conv .int (.lit 2)), .ret (.var "a") ])
  = some (some (GoValue.i64 2))

-- `x = e` updates in place: the list does not grow.
#guard sEnvOf (evalStmts { env := [("a", .i64 1), ("b", .i64 5)], store := store0 }
    [ .assign "a" (.conv .int (.lit 2)) ])
  = some [("a", GoValue.i64 2), ("b", GoValue.i64 5)]
-- ... and reaches a binding that is not first.
#guard sEnvOf (evalStmts { env := [("a", .i64 1), ("b", .i64 5)], store := store0 }
    [ .assign "b" (.conv .int (.lit 9)) ])
  = some [("a", GoValue.i64 1), ("b", GoValue.i64 9)]
-- `x = e` on an undeclared `x` is REFUSED, not a declaration. Go rejects it
-- at compile time, so a transliteration that dropped the declaration fails
-- loudly instead of acquiring a variable.
#guard sPanOf (evalStmts est [ .assign "nope" (.conv .int (.lit 1)) ])
  = some GoPanic.typeError
-- An ill-typed right-hand side is refused before the environment changes.
#guard sPanOf (evalStmts { env := [("a", .i64 1)], store := store0 }
    [ .assign "a" (.lit 2) ]) = some GoPanic.typeError

-- `x op= e` is `x = x op e`, so the literal-coercion rule applies to the
-- literal exactly as it would spelled out: `v` types it.
#guard sRetOf (evalStmts { env := [("v", .u8 8)], store := store0 }
    [ .compound .or "v" (.lit 1), .ret (.var "v") ]) = some (some (GoValue.u8 9))
#guard sRetOf (evalStmts { env := [("v", .u8 8)], store := store0 }
    [ .compound .add "v" (.lit 1), .ret (.var "v") ]) = some (some (GoValue.u8 9))
#guard sRetOf (evalStmts { env := [("v", .u8 255)], store := store0 }
    [ .compound .xor "v" (.lit 255), .ret (.var "v") ]) = some (some (GoValue.u8 0))
-- The same coercion REFUSALS apply, so there is demonstrably no second copy
-- of the rule: 300 is not a `uint8`.
#guard sPanOf (evalStmts { env := [("v", .u8 8)], store := store0 }
    [ .compound .add "v" (.lit 300) ]) = some GoPanic.typeError
-- A compound assignment to an undeclared variable is refused.
#guard sPanOf (evalStmts est [ .compound .or "v" (.lit 1) ])
  = some GoPanic.typeError
-- A compound COMPARISON is refused: `v <= e` is not an assignable value of
-- `v`'s type. Go has no `<=` assignment operator, so this cannot arise from
-- real source, but the desugaring must not fabricate a bool into `v`.
-- Refused by `envSet`'s type check, which this is the reason for.
#guard sPanOf (evalStmts { env := [("v", .u8 8)], store := store0 }
    [ .compound .lt "v" (.lit 1) ]) = some GoPanic.typeError
#guard sPanOf (evalStmts { env := [("v", .u8 8)], store := store0 }
    [ .compound .eq "v" (.lit 8) ]) = some GoPanic.typeError

/-! ### `assign` cannot change a variable's type

  Go's `x = e` requires `e` to have `x`'s type. `envSet` checks it, so a
  declared variable keeps its type for the whole function. Without the check,
  the `compound` desugaring above would quietly rebind a `uint8` to a bool. -/

#guard sPanOf (evalStmts { env := [("v", .u8 8)], store := store0 }
    [ .assign "v" (.conv .int (.lit 1)) ]) = some GoPanic.typeError
#guard sPanOf (evalStmts { env := [("v", .u8 8), ("b", .bool true)], store := store0 }
    [ .assign "v" (.var "b") ]) = some GoPanic.typeError
#guard sPanOf (evalStmts { env := [("v", .i64 8), ("s", fullA)], store := store0 }
    [ .assign "v" (.var "s") ]) = some GoPanic.typeError
-- Same type goes through, at the shadowed binding's type too: `assign` hits
-- the FIRST `a`, which is the `uint8` one, so an `int` value is refused even
-- though a later `a` would accept it.
#guard sRetOf (evalStmts { env := [("v", .u8 8)], store := store0 }
    [ .assign "v" (.conv .byte (.lit 1)), .ret (.var "v") ])
  = some (some (GoValue.u8 1))
#guard sPanOf (evalStmts { env := [("a", .u8 1), ("a", .i64 2)], store := store0 }
    [ .assign "a" (.conv .int (.lit 5)) ]) = some GoPanic.typeError
-- A slice variable may be reassigned to another slice: `[]byte` is one type,
-- whatever the header's length. (Inside a loop bounded by it, the static
-- guard refuses this — see the loop section — but the rule itself permits it.)
#guard sEnvOf (evalStmts { env := [("x", fullA), ("y", shortSlice)], store := store0 }
    [ .assign "x" (.var "y") ])
  = some [("x", shortSlice), ("y", shortSlice)]

/-! ## `assignIdx` writes through the slice

  `x[i] = v` writes into the BACKING ARRAY, so the write is visible through
  every other slice over that array. That is what makes aliasing observable
  (aliasing, the subject); it is pinned here because the
  statement layer is where the write happens. -/

#guard sArrOf (evalStmts { env := [("x", fullA)], store := store0 }
    [ .assignIdx (.var "x") (.conv .int (.lit 0)) (.conv .byte (.lit 77)) ]) 0
  = some #[77, 2, 3, 4]
-- `off` is added to the index, so a window writes the right element.
#guard sArrOf (evalStmts { env := [("w", .sl ⟨0, 1, 2⟩)], store := store0 }
    [ .assignIdx (.var "w") (.conv .int (.lit 0)) (.conv .byte (.lit 77)) ]) 0
  = some #[1, 77, 3, 4]
-- Other arrays are untouched.
#guard sArrOf (evalStmts { env := [("x", fullA)], store := store0 }
    [ .assignIdx (.var "x") (.conv .int (.lit 0)) (.conv .byte (.lit 77)) ]) 2
  = some #[9, 9, 9, 9]
-- ALIASING: two slices over array 0, a write through one is read through the
-- other. This is the behaviour the hand-written embedding could not express.
#guard sRetOf (evalStmts { env := [("x", fullA), ("y", fullA)], store := store0 }
    [ .assignIdx (.var "x") (.conv .int (.lit 0)) (.conv .byte (.lit 77))
    , .ret (.index (.var "y") (.conv .int (.lit 0))) ])
  = some (some (GoValue.u8 77))
-- A write past the slice's own `len` is refused, even where the backing array
-- has the element — the same rule `evalExpr` applies to a read.
#guard sPanOf (evalStmts { env := [("w", .sl ⟨0, 0, 2⟩)], store := store0 }
    [ .assignIdx (.var "w") (.conv .int (.lit 2)) (.conv .byte (.lit 77)) ])
  = some GoPanic.typeError
-- A header overrunning its backing array: the write itself is refused.
#guard sPanOf (evalStmts { env := [("b", .sl ⟨0, 0, 99⟩)], store := store0 }
    [ .assignIdx (.var "b") (.conv .int (.lit 50)) (.conv .byte (.lit 77)) ])
  = some GoPanic.typeError
-- A non-byte right-hand side is refused: only `[]byte` exists in the fragment.
#guard sPanOf (evalStmts { env := [("x", fullA)], store := store0 }
    [ .assignIdx (.var "x") (.conv .int (.lit 0)) (.conv .int (.lit 77)) ])
  = some GoPanic.typeError
-- A non-slice target is refused.
#guard sPanOf (evalStmts { env := [("a", .u32 1)], store := store0 }
    [ .assignIdx (.var "a") (.conv .int (.lit 0)) (.conv .byte (.lit 77)) ])
  = some GoPanic.typeError
-- A negative index is refused (via `natOperand`), not wrapped.
#guard sPanOf (evalStmts { env := [("x", fullA), ("n", .i32 (-1))], store := store0 }
    [ .assignIdx (.var "x") (.var "n") (.conv .byte (.lit 77)) ])
  = some GoPanic.typeError

/-! ## The counted loop

  `forCount i bound body` is `for i := 0; i < bound; i++ { body }`.
  The counter is bound as `GoValue.i64` (Go's `int`) at each iteration — see
  the implementation note, and the hand-off from the expression semantics: `len` is `int`, so a
  counter of any other type would make `i < len(x)` ill-typed. -/

-- The counter runs 0, 1, …, bound-1 and is an `int`, so it combines with
-- `len` and with other `int`s. Accumulating it gives 0+1+2 = 3.
#guard sRetOf (evalStmts { env := [("acc", .i64 0)], store := store0 }
    [ .forCount "i" (.conv .int (.lit 3)) [ .compound .add "acc" (.var "i") ]
    , .ret (.var "acc") ]) = some (some (GoValue.i64 3))
#guard sRetOf (evalStmts { env := [("acc", .i64 0)], store := store0 }
    [ .forCount "i" (.conv .int (.lit 5)) [ .compound .add "acc" (.var "i") ]
    , .ret (.var "acc") ]) = some (some (GoValue.i64 10))
-- The counter IS an `int64`: `i + int64` works...
#guard sRetOf (evalStmts { env := [("acc", .i64 0)], store := store0 }
    [ .forCount "i" (.conv .int (.lit 1))
        [ .assign "acc" (.bin .add (.var "i") (.conv .int64 (.lit 7))) ]
    , .ret (.var "acc") ]) = some (some (GoValue.i64 7))
-- ... and `i + int32` does NOT. This is that hand-off made visible: the counter
-- is not an `int32`, and the fragment says so rather than coercing.
#guard sPanOf (evalStmts { env := [("acc", .i32 0)], store := store0 }
    [ .forCount "i" (.conv .int (.lit 1))
        [ .assign "acc" (.bin .add (.var "i") (.conv .int32 (.lit 7))) ] ])
  = some GoPanic.typeError
-- `i < len(x)` is well-typed, which is the comparison the Go source writes.
#guard sRetOf (evalStmts { env := [("x", fullA), ("acc", .bool false)], store := store0 }
    [ .forCount "i" (.len (.var "x"))
        [ .assign "acc" (.bin .lt (.var "i") (.len (.var "x"))) ]
    , .ret (.var "acc") ]) = some (some (GoValue.bool true))

-- The bound must be an `int`. A `uint32` bound is refused, not coerced:
-- `i < bound` in Go requires `bound` to have `i`'s type.
#guard sPanOf (evalStmts est [ .forCount "i" (.conv .uint32 (.lit 3)) [] ])
  = some GoPanic.typeError
#guard sPanOf (evalStmts est [ .forCount "i" (.conv .int32 (.lit 3)) [] ])
  = some GoPanic.typeError
#guard sPanOf (evalStmts est [ .forCount "i" (.conv .uint64 (.lit 3)) [] ])
  = some GoPanic.typeError
-- An untyped-literal bound is refused: `.lit` has no type (the rule).
#guard sPanOf (evalStmts est [ .forCount "i" (.lit 3) [] ])
  = some GoPanic.typeError
-- A bool or slice bound is refused.
#guard sPanOf (evalStmts { env := [("b", .bool true)], store := store0 }
    [ .forCount "i" (.var "b") [] ]) = some GoPanic.typeError
-- An ill-typed bound is refused.
#guard sPanOf (evalStmts est [ .forCount "i" (.var "nope") [] ])
  = some GoPanic.typeError

-- A NEGATIVE bound is zero iterations, as Go's `i := 0; i < bound` is — not a
-- refusal, and emphatically not a wrapped-around huge count.
#guard sRetOf (evalStmts { env := [("acc", .i64 7)], store := store0 }
    [ .forCount "i" (.neg (.conv .int (.lit 3)))
        [ .compound .add "acc" (.conv .int (.lit 1)) ]
    , .ret (.var "acc") ]) = some (some (GoValue.i64 7))
-- Bound 0 likewise.
#guard sRetOf (evalStmts { env := [("acc", .i64 7)], store := store0 }
    [ .forCount "i" (.conv .int (.lit 0))
        [ .compound .add "acc" (.conv .int (.lit 1)) ]
    , .ret (.var "acc") ]) = some (some (GoValue.i64 7))

-- A `return` inside the body leaves the loop AND the enclosing list: the
-- statement after the loop does not run.
#guard sRetOf (evalStmts { env := [("acc", .i64 0)], store := store0 }
    [ .forCount "i" (.conv .int (.lit 5))
        [ .ifReturn (.bin .eq (.var "i") (.conv .int (.lit 2))) (.var "i") ]
    , .ret (.conv .int (.lit 99)) ]) = some (some (GoValue.i64 2))
-- ... and it stops at the right iteration, so the accumulator shows only two
-- completed passes before it.
#guard sRetOf (evalStmts { env := [("acc", .i64 0)], store := store0 }
    [ .forCount "i" (.conv .int (.lit 5))
        [ .compound .add "acc" (.conv .int (.lit 1))
        , .ifReturn (.bin .eq (.var "i") (.conv .int (.lit 2))) (.var "acc") ] ])
  = some (some (GoValue.i64 3))
-- A panic inside the body escapes the loop.
#guard sPanOf (evalStmts est
    [ .forCount "i" (.conv .int (.lit 5))
        [ .ifPanic (.bin .eq (.var "i") (.conv .int (.lit 2))) "mid-loop" ] ])
  = some (GoPanic.msg "mid-loop")
-- A refusal inside the body escapes the loop as a typeError.
#guard sPanOf (evalStmts est
    [ .forCount "i" (.conv .int (.lit 2)) [ .assign "nope" (.var "i") ] ])
  = some GoPanic.typeError
-- An empty body is fine and changes nothing.
#guard sEnvOf (evalStmts { env := [("a", .i64 1)], store := store0 }
    [ .forCount "i" (.conv .int (.lit 3)) [] ])
  = some [("a", GoValue.i64 1)]

/-! ### Loop scope

  `i` and anything the body `define`s are scoped to the iteration.
  Assignments to variables declared OUTSIDE the loop survive — which is what
  `ConstantTimeCompare`'s accumulator `v` relies on. -/

-- `i` is not visible after the loop.
#guard sPanOf (evalStmts est
    [ .forCount "i" (.conv .int (.lit 3)) [], .ret (.var "i") ])
  = some GoPanic.typeError
#guard sEnvOf (evalStmts est [ .forCount "i" (.conv .int (.lit 3)) [] ])
  = some []
-- A `define` in the body does not leak, and does not accumulate one entry per
-- iteration either.
#guard sEnvOf (evalStmts est
    [ .forCount "i" (.conv .int (.lit 3))
        [ .define "tmp" (.conv .int (.lit 1)) ] ]) = some []
#guard sPanOf (evalStmts est
    [ .forCount "i" (.conv .int (.lit 3)) [ .define "tmp" (.conv .int (.lit 1)) ]
    , .ret (.var "tmp") ]) = some GoPanic.typeError
-- An outer variable ASSIGNED in the body keeps its new value after the loop,
-- and the environment does not grow.
#guard sEnvOf (evalStmts { env := [("acc", .i64 0)], store := store0 }
    [ .forCount "i" (.conv .int (.lit 3)) [ .compound .add "acc" (.var "i") ] ])
  = some [("acc", GoValue.i64 3)]
-- A body `define` that SHADOWS the counter does not corrupt the next
-- iteration's counter: it is discarded with the rest of the iteration.
#guard sRetOf (evalStmts { env := [("acc", .i64 0)], store := store0 }
    [ .forCount "i" (.conv .int (.lit 3))
        [ .compound .add "acc" (.var "i")
        , .define "i" (.conv .int (.lit 99)) ]
    , .ret (.var "acc") ]) = some (some (GoValue.i64 3))
-- Store writes in the body survive the loop; only the environment is scoped.
#guard sArrOf (evalStmts { env := [("x", fullA)], store := store0 }
    [ .forCount "i" (.len (.var "x"))
        [ .assignIdx (.var "x") (.var "i") (.conv .byte (.lit 7)) ] ]) 0
  = some #[7, 7, 7, 7]
-- Nested loops: the inner counter shadows nothing of the outer one, and the
-- outer counter is still correct after the inner loop finishes. 3 × 2 = 6.
#guard sRetOf (evalStmts { env := [("acc", .i64 0)], store := store0 }
    [ .forCount "i" (.conv .int (.lit 3))
        [ .forCount "j" (.conv .int (.lit 2))
            [ .compound .add "acc" (.conv .int (.lit 1)) ] ]
    , .ret (.var "acc") ]) = some (some (GoValue.i64 6))
-- Nested, accumulating the OUTER counter from inside the inner loop:
-- 2*(0+1+2) = 6. Wrong if the inner loop's scope restoration clobbered `i`.
#guard sRetOf (evalStmts { env := [("acc", .i64 0)], store := store0 }
    [ .forCount "i" (.conv .int (.lit 3))
        [ .forCount "j" (.conv .int (.lit 2)) [ .compound .add "acc" (.var "i") ] ]
    , .ret (.var "acc") ]) = some (some (GoValue.i64 6))
-- Nested, accumulating i*j over i<3, j<2: (0+0)+(0+1)+(0+2) = 3.
#guard sRetOf (evalStmts { env := [("acc", .i64 0)], store := store0 }
    [ .forCount "i" (.conv .int (.lit 3))
        [ .forCount "j" (.conv .int (.lit 2))
            [ .compound .add "acc" (.bin .mul (.var "i") (.var "j")) ] ]
    , .ret (.var "acc") ]) = some (some (GoValue.i64 3))

/-! ### The bound is evaluated once, and the fragment protects that

  `forCount` evaluates `bound` once. Go re-tests `i < bound` every iteration,
  so the two agree only when the body cannot move the bound. The model does
  not assume that — it REFUSES a body that could, statically, before the bound
  is evaluated. The checks below pin both halves: the refusals, and the
  `assignIdx` case that must NOT be refused because `ConstantTimeCopy` needs
  it. -/

-- A body that ASSIGNS a variable the bound reads is refused. `n` is the
-- bound's variable, so `n = 0` inside the body could move the bound.
#guard sPanOf (evalStmts { env := [("n", .i64 3), ("acc", .i64 0)], store := store0 }
    [ .forCount "i" (.var "n") [ .assign "n" (.conv .int (.lit 0)) ] ])
  = some GoPanic.typeError
-- A compound assignment to it is refused too.
#guard sPanOf (evalStmts { env := [("n", .i64 3)], store := store0 }
    [ .forCount "i" (.var "n") [ .compound .add "n" (.conv .int (.lit 1)) ] ])
  = some GoPanic.typeError
-- The bound variable read under a `len`: still refused, because `len(x)` moves
-- when `x` is rebound.
#guard sPanOf (evalStmts { env := [("x", fullA), ("y", shortSlice)], store := store0 }
    [ .forCount "i" (.len (.var "x")) [ .assign "x" (.var "y") ] ])
  = some GoPanic.typeError
-- Refused from inside a NESTED loop body too: the analysis recurses.
#guard sPanOf (evalStmts { env := [("n", .i64 3)], store := store0 }
    [ .forCount "i" (.var "n")
        [ .forCount "j" (.conv .int (.lit 2))
            [ .assign "n" (.conv .int (.lit 0)) ] ] ])
  = some GoPanic.typeError
-- Assigning the COUNTER is refused: the loop would no longer be the counted
-- loop `forCount` claims to model.
#guard sPanOf (evalStmts est
    [ .forCount "i" (.conv .int (.lit 3)) [ .assign "i" (.conv .int (.lit 0)) ] ])
  = some GoPanic.typeError
#guard sPanOf (evalStmts { env := [("acc", .i64 0)], store := store0 }
    [ .forCount "i" (.conv .int (.lit 3)) [ .compound .add "i" (.conv .int (.lit 1)) ] ])
  = some GoPanic.typeError
-- The guard is STATIC: it fires before the bound is evaluated, so it fires
-- even when the bound is zero and the body would never have run.
#guard sPanOf (evalStmts { env := [("n", .i64 0)], store := store0 }
    [ .forCount "i" (.var "n") [ .assign "n" (.conv .int (.lit 5)) ] ])
  = some GoPanic.typeError

-- NOT refused: `assignIdx` through the bound slice. It writes into the backing
-- array, so the slice HEADER and hence `len(x)` are unchanged. This is exactly
-- `ConstantTimeCopy`'s body, so refusing it would break the one function this
-- check exists to support.
#guard sArrOf (evalStmts { env := [("x", fullA)], store := store0 }
    [ .forCount "i" (.len (.var "x"))
        [ .assignIdx (.var "x") (.var "i") (.conv .byte (.lit 5)) ] ]) 0
  = some #[5, 5, 5, 5]
-- NOT refused: a `define` that shadows the bound's variable. It is discarded
-- at the end of the iteration and cannot reach the outer binding, so the
-- bound genuinely does not move.
#guard sRetOf (evalStmts { env := [("n", .i64 3), ("acc", .i64 0)], store := store0 }
    [ .forCount "i" (.var "n")
        [ .define "n" (.conv .int (.lit 0))
        , .compound .add "acc" (.conv .int (.lit 1)) ]
    , .ret (.var "acc") ]) = some (some (GoValue.i64 3))
-- NOT refused: assigning a variable the bound does not read.
#guard sRetOf (evalStmts { env := [("n", .i64 3), ("acc", .i64 0)], store := store0 }
    [ .forCount "i" (.var "n") [ .compound .add "acc" (.conv .int (.lit 1)) ]
    , .ret (.var "acc") ]) = some (some (GoValue.i64 3))

/-! ### Route 2: a bound that READS the store, and a body that writes it

  The gap a names-only guard misses, and the reason `loopBoundSafe` has two
  clauses. `GoExpr.vars` returns names, so for a bound `int(uint32(x[0]))` it
  returns `["x"]`; an `assignIdx` through `x` contributes nothing to
  `GoStmt.assignedList` (by design — it does not move a slice HEADER). So a
  names-only check sees no collision and ACCEPTS the loop.

  With array 0 holding `#[3,2,3,4]` the bound is 3, and the model would run
  three iterations while Go — re-testing `i < int(uint32(x[0]))` each time,
  and seeing `x[0]` become 0 after the first — runs exactly ONE. A silent
  disagreement with Go on an accepted program, which is the one outcome the
  fragment must never produce. It is refused instead. -/

/-- Array 0 = `#[3,2,3,4]`, so `x[0]` is 3: a bound that reads the store. -/
def cxStore : Store := { arrays := fun i => if i = 0 then #[3, 2, 3, 4] else #[] }

/-- `int(uint32(x[0]))` — a bound whose value comes from a backing array. -/
def cxBound : GoExpr := .conv .int (.conv .uint32 (.index (.var "x") (.lit 0)))

-- The bound really does evaluate to 3, so the loop would really run 3 times.
#guard evalExpr { env := [("x", fullA)], store := cxStore } cxBound
  = some (GoValue.i64 3)
-- The names-only analysis genuinely sees no collision: this is why clause 1
-- alone is not enough, pinned rather than asserted.
#guard cxBound.vars = ["x"]
#guard GoStmt.assignedList
    [ .assignIdx (.var "x") (.lit 0) (.conv .byte (.lit 0))
    , .compound .add "acc" (.conv .int (.lit 1)) ] = ["acc"]
-- And the loop is REFUSED, by clause 2.
#guard sPanOf (evalStmts { env := [("x", fullA), ("acc", .i64 0)], store := cxStore }
    [ .forCount "i" cxBound
        [ .assignIdx (.var "x") (.lit 0) (.conv .byte (.lit 0))
        , .compound .add "acc" (.conv .int (.lit 1)) ] ])
  = some GoPanic.typeError
#guard loopBoundSafe "i" cxBound
    [ .assignIdx (.var "x") (.lit 0) (.conv .byte (.lit 0)) ] = false
-- Refused even when the write is to a DIFFERENT slice: the analysis cannot
-- prove two `SliceRef`s have different `base`s, so any store write counts.
#guard loopBoundSafe "i" cxBound
    [ .assignIdx (.var "z") (.lit 0) (.conv .byte (.lit 0)) ] = false
-- Refused from inside a NESTED body too.
#guard loopBoundSafe "i" cxBound
    [ .forCount "j" (.conv .int (.lit 2))
        [ .assignIdx (.var "x") (.lit 0) (.conv .byte (.lit 0)) ] ] = false
-- A store-reading bound with a body that does NOT write the store is fine:
-- clause 2 needs both halves, so it is not a blanket ban on `.index` bounds.
#guard loopBoundSafe "i" cxBound [ .compound .add "acc" (.conv .int (.lit 1)) ] = true
#guard sRetOf (evalStmts { env := [("x", fullA), ("acc", .i64 0)], store := cxStore }
    [ .forCount "i" cxBound [ .compound .add "acc" (.conv .int (.lit 1)) ]
    , .ret (.var "acc") ]) = some (some (GoValue.i64 3))

/-! ### The asymmetry that keeps `ConstantTimeCopy` working

  `len` does not read the store — it reads the slice HEADER out of the
  environment — so a `len` bound trips neither clause even when the body
  writes through the very slice it is bounded by. This is what makes the
  exemption sound where it is sound, and it is the regression test for the
  fix: a cruder remedy (banning any `assignIdx` in a loop body, or any
  store-reading bound outright) would break `ConstantTimeCopy`. -/

#guard (GoExpr.len (.var "x")).readsStore = false
#guard cxBound.readsStore = true
#guard (GoExpr.conv .int (.conv .uint32 (.len (.var "x")))).readsStore = false
-- `len(x)` bound + `assignIdx` through x: ACCEPTED, and it must stay so.
#guard loopBoundSafe "i" (.len (.var "x"))
    [ .assignIdx (.var "x") (.var "i") (.conv .byte (.lit 5)) ] = true
-- ConstantTimeCopy itself still runs, which is the point of the asymmetry.
#guard arrOf (runFn copyBody ["v", "x", "y"] [one, fullA, fullC] store0) 0
  = some #[9, 9, 9, 9]
#guard retOf (runFn compareBody ["x", "y"] [fullA, fullB] store0)
  = some (some (GoValue.i64 1))

/-! ### `writesStore` over statements

  `assignIdx` is the only statement that writes a backing array. Pinned per
  constructor so that adding a `GoStmt` constructor without deciding its
  store behaviour shows up here. -/

#guard GoStmt.writesStoreList [] = false
#guard GoStmt.writesStoreList [.varDecl "x" .byte] = false
#guard GoStmt.writesStoreList [.define "x" (.conv .int (.lit 1))] = false
#guard GoStmt.writesStoreList [.assign "x" (.conv .int (.lit 1))] = false
#guard GoStmt.writesStoreList [.compound .add "x" (.conv .int (.lit 1))] = false
#guard GoStmt.writesStoreList [.ifReturn (.var "b") (.var "x")] = false
#guard GoStmt.writesStoreList [.ifPanic (.var "b") "m"] = false
#guard GoStmt.writesStoreList [.ret (.var "x")] = false
#guard GoStmt.writesStoreList [.retVoid] = false
#guard GoStmt.writesStoreList
    [.assignIdx (.var "x") (.lit 0) (.conv .byte (.lit 1))] = true
-- Recurses into a nested loop body.
#guard GoStmt.writesStoreList
    [.forCount "j" (.conv .int (.lit 1))
      [.assignIdx (.var "x") (.lit 0) (.conv .byte (.lit 1))]] = true
#guard GoStmt.writesStoreList [.forCount "j" (.conv .int (.lit 1)) []] = false
-- Found anywhere in the list, not just at the head.
#guard GoStmt.writesStoreList
    [.retVoid, .assignIdx (.var "x") (.lit 0) (.conv .byte (.lit 1))] = true

/-! ### `readsStore` over expressions

  `.index` is the only form `evalExpr` consults the store for. Pinned per
  constructor, including that it finds an `.index` nested under each of the
  compound forms. -/

#guard (GoExpr.lit 1).readsStore = false
#guard (GoExpr.var "x").readsStore = false
#guard (GoExpr.index (.var "x") (.lit 0)).readsStore = true
#guard (GoExpr.bnot (.index (.var "x") (.lit 0))).readsStore = true
#guard (GoExpr.neg (.index (.var "x") (.lit 0))).readsStore = true
#guard (GoExpr.conv .int (.index (.var "x") (.lit 0))).readsStore = true
#guard (GoExpr.bin .add (.var "a") (.index (.var "x") (.lit 0))).readsStore = true
#guard (GoExpr.bin .add (.index (.var "x") (.lit 0)) (.var "a")).readsStore = true
#guard (GoExpr.min2 (.var "a") (.index (.var "x") (.lit 0))).readsStore = true
-- An `.index` in the INDEX position of another index still counts.
#guard (GoExpr.index (.var "x") (.index (.var "y") (.lit 0))).readsStore = true
-- `len` of a slice does not read the store, even though its argument is a
-- slice: it reads the header. This single fact is what the asymmetry rests on.
#guard (GoExpr.len (.var "x")).readsStore = false
#guard (GoExpr.bin .ne (.len (.var "x")) (.len (.var "y"))).readsStore = false
-- ... but `len` applied to something containing an index would read it.
#guard (GoExpr.len (.index (.var "x") (.lit 0))).readsStore = true

/-! ## `runFn`

  Binds named parameters to argument values positionally and runs the body.
  Arity mismatch and duplicate names are refusals; a TYPE mismatch has nothing
  to check against, because the interface carries names and not declared
  types, so it surfaces at the first operator applied to the argument. Both
  are pinned below. -/

-- The happy path: parameters are bound in order, by position.
#guard retOf (runFn [.ret (.var "a")] ["a", "b"] [.i64 1, .i64 2] store0)
  = some (some (GoValue.i64 1))
#guard retOf (runFn [.ret (.var "b")] ["a", "b"] [.i64 1, .i64 2] store0)
  = some (some (GoValue.i64 2))
-- Zero parameters.
#guard retOf (runFn [.ret (.conv .int (.lit 5))] [] [] store0)
  = some (some (GoValue.i64 5))
-- A body that falls off the end returns no value.
#guard retOf (runFn [] [] [] store0) = some none
#guard retOf (runFn [.retVoid] [] [] store0) = some none
-- The final store is returned, so a void function's effect is observable.
#guard arrOf (runFn
    [ .assignIdx (.var "x") (.conv .int (.lit 0)) (.conv .byte (.lit 42)) ]
    ["x"] [fullA] store0) 0 = some #[42, 2, 3, 4]
-- An unmodified store comes back unmodified.
#guard arrOf (runFn [.retVoid] [] [] store0) 0 = some #[1, 2, 3, 4]

-- ARITY MISMATCH is a refusal, in both directions. Go rejects a wrong-arity
-- call at compile time, so there is no run-time behaviour to model; padding
-- or dropping would produce `.ok` for a program Go does not accept.
#guard panOf (runFn [.retVoid] ["a", "b"] [.i64 1] store0) = some GoPanic.typeError
#guard panOf (runFn [.retVoid] ["a"] [.i64 1, .i64 2] store0) = some GoPanic.typeError
#guard panOf (runFn [.retVoid] ["a"] [] store0) = some GoPanic.typeError
#guard panOf (runFn [.retVoid] [] [.i64 1] store0) = some GoPanic.typeError
-- Note the refusal is a typeError and NOT a panic message: an arity mismatch
-- is the fragment refusing, not the Go program panicking.
#guard retOf (runFn [.retVoid] ["a", "b"] [.i64 1] store0) = none

-- DUPLICATE PARAMETER NAMES are refused. Go rejects them; allowing them would
-- make the second binding silently unreachable, since the environment is
-- searched front-to-back.
#guard panOf (runFn [.ret (.var "a")] ["a", "a"] [.i64 1, .i64 2] store0)
  = some GoPanic.typeError
#guard panOf (runFn [.retVoid] ["x", "y", "x"] [fullA, fullB, fullC] store0)
  = some GoPanic.typeError
-- Distinct names of course go through.
#guard retOf (runFn [.ret (.var "a")] ["a", "b", "c"] [.i64 1, .i64 2, .i64 3] store0)
  = some (some (GoValue.i64 1))

-- A TYPE MISMATCH surfaces at the first operator applied, not at the call
-- boundary. `compareBody` wants `[]byte` arguments; given `int`s, it fails at
-- `len(x)`. The failure is reported — just not localised to the parameter.
#guard panOf (runFn compareBody ["x", "y"] [.i64 0, .i64 0] store0)
  = some GoPanic.typeError
#guard panOf (runFn copyBody ["v", "x", "y"] [fullA, fullA, fullB] store0)
  = some GoPanic.typeError
-- A body that never touches a wrongly-typed parameter SUCCEEDS, which is the
-- flip side of not checking types at the boundary. Stated so the limitation
-- is pinned rather than discovered later.
#guard retOf (runFn [.ret (.var "a")] ["a", "b"] [.i64 1, .bool true] store0)
  = some (some (GoValue.i64 1))

-- A panic inside the body reaches `runFn`'s caller as an error, carrying the
-- Go source's message.
#guard panOf (runFn
    [ .ifPanic (.bin .eq (.conv .int (.lit 1)) (.conv .int (.lit 1))) "from runFn" ]
    [] [] store0) = some (GoPanic.msg "from runFn")

/-! ## `evalStmts` collapses `Flow`

  `Flow` distinguishes a bare `return` from falling off the end while a
  statement list is being walked; at a function boundary both mean "no value",
  so `evalStmts` reports `none` for each. The `Flow`-level behaviour is pinned
  directly here so the collapse is visible rather than hidden. -/

#guard flowOf (evalStmtList est []) = some Flow.fallthrough
#guard flowOf (evalStmtList est [.retVoid]) = some (Flow.returned none)
#guard flowOf (evalStmtList est [.ret (.conv .int (.lit 1))])
  = some (Flow.returned (some (GoValue.i64 1)))
-- Both collapse to `none` at the `evalStmts` boundary.
#guard sRetOf (evalStmts est []) = some none
#guard sRetOf (evalStmts est [.retVoid]) = some none

/-! ## General `if`/`else` and condition loops

  `ifElse c t e` is Go's `if c { t } else { e }` and `forCond c body` its
  `for c { body }`. Each statement list below is the Go function of the same
  name in tools/goprobe-control/main.go, and every expected value is that
  program's output on go1.24.7 (darwin/arm64), quoted beside its guard.

  A condition loop runs under loop fuel, the last argument of `evalStmts`
  (after `calls`): each iteration spends one unit, and with the condition
  still true and no unit left the run stops with `GoPanic.outOfFuel`, never a
  value. Go has no fuel; the fuel guards below are measured against the
  iteration counts the probe prints. -/

/-- An `int` constant, as lowering writes one. -/
def iv (n : Nat) : GoExpr := .conv .int (.lit n)

/-- `ifElse(x)`: `r := 0; if x > 3 { r = 10 } else { r = 20 }; return r`. -/
def ifElseBody : List GoStmt :=
  [ .define "r" (iv 0)
  , .ifElse (.bin .gt (.var "x") (.lit 3)) [.assign "r" (iv 10)] [.assign "r" (iv 20)]
  , .ret (.var "r") ]

-- probe: `ifElse(5) 10`, `ifElse(1) 20`: each branch is taken.
#guard retOf (runFn ifElseBody ["x"] [.i64 5] store0) = some (some (GoValue.i64 10))
#guard retOf (runFn ifElseBody ["x"] [.i64 1] store0) = some (some (GoValue.i64 20))

/-- `ifScope()`: a branch is a block. `y := 2` and `z := 3` inside it are gone
    after it; `w = 5` to the outer `w` survives it. The `else` is empty. -/
def ifScopeBody : List GoStmt :=
  [ .define "y" (iv 1), .define "w" (iv 1)
  , .ifElse (.bin .eq (.var "y") (.lit 1))
      [.define "y" (iv 2), .define "z" (iv 3), .assign "w" (iv 5)] [] ]

-- probe: `ifScope y w 1 5`.
#guard sEnvOf (evalStmts est ifScopeBody)
  = some [("w", GoValue.i64 5), ("y", GoValue.i64 1)]

/-- `nested(x)`: an `if`/`else` with a `return` in each branch, inside the
    `then` branch of another; the statement after the outer `if` runs only
    when no branch returned. -/
def nestedBody : List GoStmt :=
  [ .ifElse (.bin .gt (.var "x") (.lit 0))
      [ .ifElse (.bin .gt (.var "x") (.lit 10)) [.ret (iv 2)] [.ret (iv 1)] ]
      []
  , .ret (iv 0) ]

-- probe: `nested(20) 2`, `nested(5) 1`, `nested(-1) 0`.
#guard retOf (runFn nestedBody ["x"] [.i64 20] store0) = some (some (GoValue.i64 2))
#guard retOf (runFn nestedBody ["x"] [.i64 5] store0) = some (some (GoValue.i64 1))
#guard retOf (runFn nestedBody ["x"] [.i64 (-1)] store0) = some (some (GoValue.i64 0))
-- The `return` inside the inner `if` reaches the list as a return, through
-- both `if`s.
#guard flowOf (evalStmtList { est with env := [("x", .i64 20)] } nestedBody)
  = some (Flow.returned (some (GoValue.i64 2)))

/-- `sumCond()` without its `return`: `s, i := 0, 0; for i < 5 { s += i; i++ }`. -/
def sumCondLoop : List GoStmt :=
  [ .define "s" (iv 0), .define "i" (iv 0)
  , .forCond (.bin .lt (.var "i") (.lit 5))
      [.compound .add "s" (.var "i"), .compound .add "i" (.lit 1)] ]

/-- `sumCond()`, returning `s`. -/
def sumCondBody : List GoStmt := sumCondLoop ++ [.ret (.var "s")]

-- probe: `sumCond s i iterations 10 5 5`. The condition is re-tested before
-- every iteration, and the loop stops when it fails.
#guard sRetOf (evalStmts est sumCondBody) = some (some (GoValue.i64 10))
#guard sEnvOf (evalStmts est sumCondLoop)
  = some [("i", GoValue.i64 5), ("s", GoValue.i64 10)]
-- Five iterations need exactly five units of loop fuel. With five the result
-- is Go's; with one fewer the run stops with `.outOfFuel` and gives no value,
-- never a sum of four iterations.
#guard sRetOf (evalStmts est sumCondBody Calls.none 5) = some (some (GoValue.i64 10))
#guard sRetOf (evalStmts est sumCondBody Calls.none 4) = none
#guard sPanOf (evalStmts est sumCondBody Calls.none 4) = some GoPanic.outOfFuel
#guard sPanOf (evalStmts est sumCondBody Calls.none 0) = some GoPanic.outOfFuel

/-- `brkCond()`: `for i < 100 { if i == 7 { break }; s += i; i++ }`, then a
    statement after the loop, which runs: the `break` leaves the loop only. -/
def brkCondBody : List GoStmt :=
  [ .define "s" (iv 0), .define "i" (iv 0)
  , .forCond (.bin .lt (.var "i") (.lit 100))
      [ .brkIf (.bin .eq (.var "i") (.lit 7))
      , .compound .add "s" (.var "i"), .compound .add "i" (.lit 1) ]
  , .define "after" (iv 1) ]

-- probe: `brkCond s i 21 7`.
#guard sEnvOf (evalStmts est brkCondBody)
  = some [("after", GoValue.i64 1), ("i", GoValue.i64 7), ("s", GoValue.i64 21)]
-- Seven full iterations and an eighth that breaks: the breaking iteration
-- spends a unit too, so eight are needed.
#guard sEnvOf (evalStmts est brkCondBody Calls.none 8)
  = some [("after", GoValue.i64 1), ("i", GoValue.i64 7), ("s", GoValue.i64 21)]
#guard sPanOf (evalStmts est brkCondBody Calls.none 7) = some GoPanic.outOfFuel

/-- `brkElse()`: the `break` is in a branch of an `if`/`else` in the loop
    body. An `if` is not a loop, so the `break` goes through it and leaves
    the condition loop. -/
def brkElseBody : List GoStmt :=
  [ .define "s" (iv 0), .define "i" (iv 0)
  , .forCond (.bin .lt (.var "i") (.lit 100))
      [ .ifElse (.bin .gt (.var "s") (.lit 10)) [.brk] [.compound .add "s" (.var "i")]
      , .compound .add "i" (.lit 1) ] ]

-- probe: `brkElse s i 15 6`.
#guard sEnvOf (evalStmts est brkElseBody)
  = some [("i", GoValue.i64 6), ("s", GoValue.i64 15)]

/-- `retCond()`: a `return` in a branch inside the loop leaves the function. -/
def retCondBody : List GoStmt :=
  [ .define "i" (iv 0)
  , .forCond (.bin .lt (.var "i") (.lit 100))
      [ .ifElse (.bin .eq (.var "i") (.lit 4)) [.ret (.bin .mul (.var "i") (.lit 10))] []
      , .compound .add "i" (.lit 1) ]
  , .ret (.neg (iv 1)) ]

-- probe: `retCond 40`.
#guard sRetOf (evalStmts est retCondBody) = some (some (GoValue.i64 40))

/-- `noIter()`: `n := 0; for n > 0 { n++ }; return n`. -/
def noIterBody : List GoStmt :=
  [ .define "n" (iv 0)
  , .forCond (.bin .gt (.var "n") (.lit 0)) [.compound .add "n" (.lit 1)]
  , .ret (.var "n") ]

-- probe: `noIter 0`. A condition false at the first test runs no iteration
-- and needs no fuel.
#guard sRetOf (evalStmts est noIterBody Calls.none 0) = some (some (GoValue.i64 0))

/-- `bodyScope()`: each iteration is a block; its `t := i` is gone after it. -/
def bodyScopeBody : List GoStmt :=
  [ .define "t" (iv 100), .define "i" (iv 0)
  , .forCond (.bin .lt (.var "i") (.lit 3))
      [.define "t" (.var "i"), .compound .add "i" (.lit 1)] ]

-- probe: `bodyScope t i 100 3`.
#guard sEnvOf (evalStmts est bodyScopeBody)
  = some [("i", GoValue.i64 3), ("t", GoValue.i64 100)]

/-! ### Loop fuel is per loop

  The fuel is passed unchanged into nested statement lists, so each condition
  loop that runs is given all of it: it bounds each loop's iterations, not
  their total. Two outer iterations of three inner ones run with fuel 3,
  though six inner iterations run in all; with fuel 2 the inner loop runs
  out. -/

def nestedLoops : List GoStmt :=
  [ .define "c" (iv 0), .define "i" (iv 0)
  , .forCond (.bin .lt (.var "i") (.lit 2))
      [ .define "j" (iv 0)
      , .forCond (.bin .lt (.var "j") (.lit 3))
          [.compound .add "j" (.lit 1), .compound .add "c" (.lit 1)]
      , .compound .add "i" (.lit 1) ] ]

#guard sEnvOf (evalStmts est nestedLoops Calls.none 3)
  = some [("i", GoValue.i64 2), ("c", GoValue.i64 6)]
#guard sPanOf (evalStmts est nestedLoops Calls.none 2) = some GoPanic.outOfFuel

/-! ### Refusals and the loop that never ends

  The condition must be a `bool`, in both forms; Go rejects any other at
  compile time, and the model refuses. A loop whose condition never fails
  runs out of fuel, however much it is given: no result, never a value. -/

#guard sPanOf (evalStmts est [.ifElse (iv 1) [] []]) = some GoPanic.typeError
#guard sPanOf (evalStmts est [.forCond (iv 1) []]) = some GoPanic.typeError
#guard sPanOf (evalStmts est [.forCond (.boolLit true) []] Calls.none 10)
  = some GoPanic.outOfFuel
#guard sPanOf (evalStmts est [.forCond (.boolLit true) [.define "k" (iv 0)]] Calls.none 100)
  = some GoPanic.outOfFuel
-- A `break` in an `if` outside any loop is still a `break` outside any loop,
-- and is refused.
#guard sPanOf (evalStmts est [.ifElse (.boolLit true) [.brk] []]) = some GoPanic.typeError
-- A panic in a branch, or in a loop body, propagates.
#guard sPanOf (evalStmts est [.ifElse (.boolLit false) [] [.ifPanic (.boolLit true) "p"]])
  = some (GoPanic.msg "p")
#guard sPanOf (evalStmts est [.forCond (.boolLit true) [.ifPanic (.boolLit true) "q"]])
  = some (GoPanic.msg "q")

/-! ### Syntax and analysis

  `DecidableEq GoStmt` tells the new forms apart, and the per-statement
  analyses look into both branches and the loop body. -/

#guard (GoStmt.ifElse (.var "a") [.brk] [] == .ifElse (.var "a") [.brk] []) = true
#guard (GoStmt.ifElse (.var "a") [.brk] [] == .ifElse (.var "a") [] [.brk]) = false
#guard (GoStmt.forCond (.var "a") [.brk] == .forCond (.var "b") [.brk]) = false
#guard (GoStmt.forCond (.var "a") [] == .ifElse (.var "a") [] []) = false
#guard GoStmt.assigned (.ifElse (.var "c") [.assign "a" (iv 1)] [.assign "b" (iv 2)])
  = ["a", "b"]
#guard GoStmt.assigned (.forCond (.var "c") [.compound .add "n" (iv 1)]) = ["n"]
#guard GoStmt.writesStore (.ifElse (.var "c") [] [.store (.var "p") (iv 1)]) = true
#guard GoStmt.declared (.forCond (.var "c") [.define "t" (iv 1)]) = ["t"]
-- A counted loop whose body changes its bound inside an `if` or a condition
-- loop is still refused by the bound check.
#guard loopBoundSafe "i" (.var "n")
  [.ifElse (.boolLit true) [.assign "n" (iv 1)] []] = false
#guard loopBoundSafe "i" (.var "n")
  [.forCond (.boolLit false) [.assign "n" (iv 1)]] = false
#guard GoStmt.isLoop (.forCond (.boolLit true) []) = true
#guard GoStmt.isLoop (.ifElse (.boolLit true) [] []) = false

/-! ### A `break` in an inner loop, and a name shadowed in a branch

  `brkInner()`: a `break` inside an `if` inside an inner condition loop,
  itself inside an outer condition loop, leaves the inner loop only; the
  outer loop runs all its iterations. `ifShadow()`: `x := 2` inside a
  branch shadows the outer `x`, and `x = 3` there assigns the inner one;
  after the `if` the name is the outer variable again. Both are in
  tools/goprobe-control. -/

def brkInnerBody : List GoStmt :=
  [ .define "i" (iv 0), .define "c" (iv 0)
  , .forCond (.bin .lt (.var "i") (.lit 3))
      [ .define "j" (iv 0)
      , .forCond (.bin .lt (.var "j") (.lit 10))
          [ .ifElse (.bin .eq (.var "j") (.lit 2)) [.brk] []
          , .compound .add "c" (.lit 1), .compound .add "j" (.lit 1) ]
      , .compound .add "i" (.lit 1) ] ]

-- probe: `brkInner i c 3 6`.
#guard sEnvOf (evalStmts est brkInnerBody)
  = some [("c", GoValue.i64 6), ("i", GoValue.i64 3)]
-- Each inner run is two full iterations and a breaking third, so fuel 3
-- suffices for both loops; the outer loop did not stop at the first `break`.
#guard sEnvOf (evalStmts est brkInnerBody Calls.none 3)
  = some [("c", GoValue.i64 6), ("i", GoValue.i64 3)]

def ifShadowBody : List GoStmt :=
  [ .define "x" (iv 1)
  , .ifElse (.bin .eq (.var "x") (.lit 1)) [.define "x" (iv 2), .assign "x" (iv 3)] []
  , .ret (.var "x") ]

-- probe: `ifShadow 1`.
#guard sRetOf (evalStmts est ifShadowBody) = some (some (GoValue.i64 1))
#guard sEnvOf (evalStmts est (ifShadowBody.take 2)) = some [("x", GoValue.i64 1)]

/-! ## `append` and n-way assignment

  `appendTo lhs s xs` is `lhs = append(s, x1, …, xn)` and `appendSpread lhs
  s src` is `lhs = append(s, src...)`; `storeN ps es` is `p1, …, pn = e1,
  …, en` and `defineN xs es` is `x1, …, xn := e1, …, en`. Each statement
  list below is the Go function of the same name in
  tools/goprobe-append/main.go, and every expected value is that program's
  output on go1.24.7 (darwin/arm64), quoted beside its guard. The one
  thing the model does not reproduce is the capacity gc's growth policy
  gives a grown slice: the model does not know it, and refuses `cap` of a
  grown slice and everything else whose result depends on it (`afterGrowth`
  is refused). See "A grown slice's capacity is UNKNOWN, and depending on it
  is refused" in Go/Semantics.lean. -/

namespace AppendN

/-- The variable `x` after `evalStmts`, or `none` if it stopped abnormally
    or `x` is unbound. -/
def varOf (r : Except GoPanic (State × Option GoValue)) (x : String) : Option GoValue :=
  match r with
  | .ok (st, _) => st.env.lookup x
  | .error _ => none

/-- Heap cell `c` after `evalStmts`. -/
def cellOf (r : Except GoPanic (State × Option GoValue)) (c : Nat) : Option GoValue :=
  match r with
  | .ok (st, _) => nth? st.heap c
  | .error _ => none

/-- The elements of the heap slice bound to `x` after `evalStmts`. -/
def elemsOf (r : Except GoPanic (State × Option GoValue)) (x : String) :
    Option (List GoValue) :=
  match r with
  | .ok (st, _) =>
      match st.env.lookup x with
      | some (.hslice c path off len _) => readRange st c path off len
      | _ => none
  | .error _ => none

/-- Did `evalStmts` stop with a refusal? -/
def refused (r : Except GoPanic (State × Option GoValue)) : Bool :=
  r matches .error .typeError

def bv (n : Nat) : GoExpr := .conv .byte (.lit n)
def uv (n : Nat) : GoExpr := .conv .uint64 (.lit n)
def u8s (ns : List Nat) : List GoValue := ns.map fun n => .u8 (UInt8.ofNat n)
def u64s (ns : List Nat) : List GoValue := ns.map fun n => .u64 (UInt64.ofNat n)
def sAt (s : String) (i : Nat) : GoPlace := .sliceIdx (.var s) (.lit i)
def pAt (p : String) (i : Nat) : GoPlace := .idx (.deref (.var p)) (.lit i)
def sl (s : String) (lo hi : Nat) : GoExpr := .slice (.var s) (.lit lo) (.lit hi)

/-- `a := new([8]byte)` holding `1, …, 8`: heap cell 0. -/
def bytes8 : List GoStmt :=
  .define "a" (.newObj (.array 8 .byte)) ::
    (List.range 8).map fun i => GoStmt.store (pAt "a" i) (bv (i + 1))

/-! ### Within capacity: in place, shared with the old slice -/

def appendIn : List GoStmt :=
  bytes8 ++ [ .define "s" (sl "a" 0 2), .appendTo (.var "t") (.var "s") [.lit 9, .lit 10] ]

-- probe: `appendIn t [1 2 9 10] 4 8 a [1 2 9 10 5 6 7 8] s [1 2] 2 8
-- s[0:4] [1 2 9 10]`. The constants 9 and 10 take the element type `byte`.
#guard elemsOf (evalStmts est appendIn) "t" = some (u8s [1, 2, 9, 10])
#guard varOf (evalStmts est appendIn) "t" = some (.hslice 0 [] 0 4 8)
#guard cellOf (evalStmts est appendIn) 0 = some (.arr (u8s [1, 2, 9, 10, 5, 6, 7, 8]))
#guard varOf (evalStmts est appendIn) "s" = some (.hslice 0 [] 0 2 8)
#guard elemsOf (evalStmts est appendIn) "s" = some (u8s [1, 2])
#guard elemsOf (evalStmts est (appendIn ++ [.define "u" (sl "s" 0 4)])) "u"
  = some (u8s [1, 2, 9, 10])
-- probe: `appendIn after t[0]=77 s[0] 77 a[0] 77`: one array.
#guard varOf (evalStmts est (appendIn ++
    [ .store (sAt "t" 0) (bv 77), .define "r" (.index (.var "s") (.lit 0))
    , .define "q" (.load (pAt "a" 0)) ])) "r" = some (.u8 77)
#guard varOf (evalStmts est (appendIn ++
    [ .store (sAt "t" 0) (bv 77), .define "r" (.index (.var "s") (.lit 0))
    , .define "q" (.load (pAt "a" 0)) ])) "q" = some (.u8 77)

/-! ### Beyond capacity: a fresh cell; the old slice and array unchanged -/

def appendOut : List GoStmt :=
  bytes8 ++ [ .define "s" (sl "a" 6 8), .appendTo (.var "t") (.var "s") [.lit 9] ]

-- probe: `appendOut t [7 8 9] 3 gc cap 8 a [1 2 3 4 5 6 7 8] s [7 8] 2 2`.
-- The result is all of the array in heap cell 1, held under the reserved
-- field `%grown`: its capacity is unknown, 3 a lower bound (gc's is 8).
#guard elemsOf (evalStmts est appendOut) "t" = some (u8s [7, 8, 9])
#guard varOf (evalStmts est appendOut) "t" = some (.hslice 1 [.fld "%grown"] 0 3 3)
#guard cellOf (evalStmts est appendOut) 0 = some (.arr (u8s [1, 2, 3, 4, 5, 6, 7, 8]))
#guard varOf (evalStmts est appendOut) "s" = some (.hslice 0 [] 6 2 2)
-- probe: `appendOut after t[0]=77 s[0] 7 a[6] 7`: two arrays.
#guard varOf (evalStmts est (appendOut ++
    [.store (sAt "t" 0) (bv 77), .define "r" (.index (.var "s") (.lit 0))])) "r"
  = some (.u8 7)
#guard cellOf (evalStmts est (appendOut ++ [.store (sAt "t" 0) (bv 77)])) 0
  = some (.arr (u8s [1, 2, 3, 4, 5, 6, 7, 8]))
#guard cellOf (evalStmts est (appendOut ++ [.store (sAt "t" 0) (bv 77)])) 1
  = some (.strct [("%grown", .arr (u8s [77, 8, 9]))])

/-! ### Spread append of a sub-slice of the same array

  Within capacity, `append(a[0:2], a[1:4]...)` writes `a[2:5]` from `a[1:4]`,
  which overlap: the source is read whole before any write, so the result
  is `1 2 2 3 4`, as gc's `memmove` gives, not `1 2 2 2 2`. -/

def spreadIn : List GoStmt :=
  bytes8 ++ [ .define "s" (sl "a" 0 2), .appendSpread (.var "t") (.var "s") (sl "a" 1 4) ]

-- probe: `spreadIn t [1 2 2 3 4] 5 8 a [1 2 2 3 4 6 7 8]`.
#guard elemsOf (evalStmts est spreadIn) "t" = some (u8s [1, 2, 2, 3, 4])
#guard varOf (evalStmts est spreadIn) "t" = some (.hslice 0 [] 0 5 8)
#guard cellOf (evalStmts est spreadIn) 0 = some (.arr (u8s [1, 2, 2, 3, 4, 6, 7, 8]))

def spreadOut : List GoStmt :=
  bytes8 ++ [ .define "s" (sl "a" 6 8), .appendSpread (.var "t") (.var "s") (sl "a" 0 3) ]

-- probe: `spreadOut t [7 8 1 2 3] 5 gc cap 8 a [1 2 3 4 5 6 7 8]`; the
-- model's capacity is unknown, 5 a lower bound.
#guard elemsOf (evalStmts est spreadOut) "t" = some (u8s [7, 8, 1, 2, 3])
#guard varOf (evalStmts est spreadOut) "t" = some (.hslice 1 [.fld "%grown"] 0 5 5)
#guard cellOf (evalStmts est spreadOut) 0 = some (.arr (u8s [1, 2, 3, 4, 5, 6, 7, 8]))

/-! ### Appending nothing gives the slice itself -/

def appendNone : List GoStmt :=
  bytes8 ++
  [ .define "s" (sl "a" 2 5), .appendSpread (.var "t") (.var "s") (sl "a" 0 0)
  , .store (sAt "t" 0) (bv 99), .define "r" (.index (.var "s") (.lit 0)) ]

-- probe: `appendNone t [99 4 5] 3 6 s[0] 99`.
#guard elemsOf (evalStmts est appendNone) "t" = some (u8s [99, 4, 5])
#guard varOf (evalStmts est appendNone) "t" = some (.hslice 0 [] 2 3 6)
#guard varOf (evalStmts est appendNone) "r" = some (.u8 99)
-- `append(s)`, with no values listed, means the same (not in the probe: `go
-- vet` flags that call).
#guard varOf (evalStmts est (bytes8 ++
    [.define "s" (sl "a" 2 5), .appendTo (.var "t") (.var "s") []])) "t"
  = some (.hslice 0 [] 2 3 6)

/-! ### A `[]uint64` -/

def appendU64 : List GoStmt :=
  [ .define "b" (.newObj (.array 3 .uint64))
  , .storeN [pAt "b" 0, pAt "b" 1, pAt "b" 2] [uv 5, uv 6, uv 7]
  , .define "s" (sl "b" 0 1)
  , .appendTo (.var "t") (.var "s") [.lit 100, .lit 200] ]

-- probe: `appendU64 t [5 100 200] 3 3 b [5 100 200]`.
#guard elemsOf (evalStmts est appendU64) "t" = some (u64s [5, 100, 200])
#guard varOf (evalStmts est appendU64) "t" = some (.hslice 0 [] 0 3 3)
#guard cellOf (evalStmts est appendU64) 0 = some (.arr (u64s [5, 100, 200]))

/-! ### A grown slice's capacity is unknown: depending on it is refused

  `g := append(s, 3)` grows. gc gives `g` capacity 8, from its growth
  policy; the model does not know `g`'s capacity, only that it is at least
  3. So `x := append(g, 4)`, which gc writes into `g`'s spare capacity in
  place, is refused: whether it fits in place depends on the capacity. So
  is `cap(g)`, and slicing `g` past the 3 elements the growth put there.
  What does not depend on the capacity still runs: the elements, `len`, a
  re-slice within the 3, an append onto `g[0:2]` that stays within them
  (in place in gc whatever the capacity, and in the model), `copy` into
  `g`, and spreading `g` into another append. -/

def grown : List GoStmt :=
  [ .define "a" (.newObj (.array 2 .byte))
  , .storeN [pAt "a" 0, pAt "a" 1] [bv 1, bv 2]
  , .define "s" (sl "a" 0 2)
  , .appendTo (.var "g") (.var "s") [.lit 3] ]

def afterGrowth : List GoStmt :=
  grown ++
  [ .appendTo (.var "x") (.var "g") [.lit 4]
  , .appendTo (.var "y") (.var "g") [.lit 5]
  , .define "x3" (.index (.var "x") (.lit 3))
  , .define "y3" (.index (.var "y") (.lit 3)) ]

-- probe: `afterGrowth g [1 2 3] 3 gc cap 8 x[3] y[3] 5 5`. The growth
-- itself agrees with gc; the first append past `g`'s length is refused.
#guard elemsOf (evalStmts est grown) "g" = some (u8s [1, 2, 3])
#guard varOf (evalStmts est grown) "g" = some (.hslice 1 [.fld "%grown"] 0 3 3)
#guard refused (evalStmts est afterGrowth)
#guard refused (evalStmts est (grown ++ [.appendTo (.var "x") (.var "g") [.lit 4]]))
#guard refused (evalStmts est (grown ++ [.appendSpread (.var "x") (.var "g") (.var "s")]))
-- `cap` of a grown slice, or of a re-slice of one, is refused; `len` is not.
#guard refused (evalStmts est (grown ++ [.define "c" (.cap (.var "g"))]))
#guard refused (evalStmts est (grown ++ [.define "h" (sl "g" 1 2), .define "c" (.cap (.var "h"))]))
#guard varOf (evalStmts est (grown ++ [.define "n" (.len (.var "g"))])) "n" = some (.i64 3)
-- `cap` of a slice that did not grow is still its capacity.
#guard varOf (evalStmts est (appendIn ++ [.define "c" (.cap (.var "t"))])) "c" = some (.i64 8)
-- Slicing past the elements the growth put there is refused; within them,
-- even past a re-slice's length, it is allowed.
#guard refused (evalStmts est (grown ++ [.define "h" (sl "g" 0 4)]))
#guard elemsOf (evalStmts est (grown ++ [.define "h" (sl "g" 0 1), .define "k" (sl "h" 0 3)])) "k"
  = some (u8s [1, 2, 3])
-- Appending nothing onto a grown slice always fits.
#guard elemsOf (evalStmts est (grown ++ [.appendSpread (.var "x") (.var "g") (sl "s" 0 0)])) "x"
  = some (u8s [1, 2, 3])
-- `copy` into a grown slice writes within its length only.
#guard elemsOf (evalStmts est (grown ++ [.copyTo none (.var "g") (sl "s" 0 2)])) "g"
  = some (u8s [1, 2, 3])
#guard elemsOf (evalStmts est (grown ++ [.copyTo none (sl "g" 1 3) (sl "s" 0 2)])) "g"
  = some (u8s [1, 1, 2])

def grownInLB : List GoStmt :=
  grown ++ [ .appendTo (.var "h") (sl "g" 0 2) [.lit 9] ]

-- probe: `grownInLB g [1 2 9] h [1 2 9] 3`: in place, within the elements
-- the growth put there, so in place whatever gc's capacity.
#guard elemsOf (evalStmts est grownInLB) "g" = some (u8s [1, 2, 9])
#guard elemsOf (evalStmts est grownInLB) "h" = some (u8s [1, 2, 9])
#guard varOf (evalStmts est grownInLB) "h" = some (.hslice 1 [.fld "%grown"] 0 3 3)

/-- What `Sum` does: `append(in, hash[:6]...)` onto an empty slice of
    capacity 0. -/
def sumLike : List GoStmt :=
  [ .define "in" (.makeSlice .byte 0) ] ++ bytes8 ++
  [ .appendSpread (.var "out") (.var "in") (sl "a" 0 6) ]

-- probe: `sumLike out [1 2 3 4 5 6] 6 gc cap 8 in 0 0`.
#guard elemsOf (evalStmts est sumLike) "out" = some (u8s [1, 2, 3, 4, 5, 6])
#guard varOf (evalStmts est (sumLike ++ [.define "n" (.len (.var "out"))])) "n" = some (.i64 6)
#guard varOf (evalStmts est sumLike) "in" = some (.hslice 0 [] 0 0 0)
#guard varOf (evalStmts est (sumLike ++ [.define "c" (.cap (.var "in"))])) "c" = some (.i64 0)
-- Its capacity is unknown, as gc's 8 comes from the growth policy.
#guard refused (evalStmts est (sumLike ++ [.define "c" (.cap (.var "out"))]))

/-! ### Eight targets at once: a rotation, and swaps

  `rot8`: `a, b, c, d, e, f, g, h = h, a, b, c, d, e, f, g` reads all eight
  old values before any write, as SHA-512's round does; written one at a
  time it would give all 8s. -/

def abcdefgh : List String := ["a", "b", "c", "d", "e", "f", "g", "h"]

def rot8 : List GoStmt :=
  [ .defineN abcdefgh ((List.range 8).map fun i => uv (i + 1))
  , .storeN (abcdefgh.map GoPlace.var)
      (["h", "a", "b", "c", "d", "e", "f", "g"].map GoExpr.var) ]

-- probe: `rot8 8 1 2 3 4 5 6 7`.
#guard (abcdefgh.map fun x => varOf (evalStmts est rot8) x)
  = (u64s [8, 1, 2, 3, 4, 5, 6, 7]).map some

/-- `mixed8`: four slice elements reversed (two swaps), two locals swapped,
    a sum of two old values, and an old element, all in one assignment. -/
def mixed8 : List GoStmt :=
  [ .define "arr" (.newObj (.array 4 .byte))
  , .define "s" (sl "arr" 0 4)
  , .storeN [sAt "s" 0, sAt "s" 1, sAt "s" 2, sAt "s" 3] [bv 1, bv 2, bv 3, bv 4]
  , .defineN ["x", "y"] [iv 10, iv 20]
  , .define "z" (iv 0)
  , .varDecl "w" .byte
  , .storeN [sAt "s" 0, sAt "s" 1, sAt "s" 2, sAt "s" 3, .var "x", .var "y", .var "z", .var "w"]
      [ .index (.var "s") (.lit 3), .index (.var "s") (.lit 2), .index (.var "s") (.lit 1)
      , .index (.var "s") (.lit 0), .var "y", .var "x", .bin .add (.var "x") (.var "y")
      , .index (.var "s") (.lit 0) ] ]

-- probe: `mixed8 s [4 3 2 1] x y z w 20 10 30 1`.
#guard elemsOf (evalStmts est mixed8) "s" = some (u8s [4, 3, 2, 1])
#guard (["x", "y", "z", "w"].map fun x => varOf (evalStmts est mixed8) x)
  = [some (.i64 20), some (.i64 10), some (.i64 30), some (.u8 1)]
-- probe: `mixed8 repeated x 2`: the writes are left to right, so the last
-- one to a location wins.
#guard varOf (evalStmts est (mixed8 ++ [.storeN [.var "x", .var "x"] [iv 1, iv 2]])) "x"
  = some (.i64 2)

-- `storeN` with two targets is `store2`: the same states.
#guard (evalStmts est (mixed8 ++ [.storeN [sAt "s" 0, .var "x"] [.var "w", iv 7]])
    matches .ok _)
#guard elemsOf (evalStmts est (mixed8 ++ [.storeN [sAt "s" 0, sAt "s" 3]
    [.index (.var "s") (.lit 3), .index (.var "s") (.lit 0)]])) "s"
  = elemsOf (evalStmts est (mixed8 ++ [.store2 (sAt "s" 0) (sAt "s" 3)
    (.index (.var "s") (.lit 3)) (.index (.var "s") (.lit 0))])) "s"
#guard sEnvOf (evalStmts est (mixed8 ++ [.storeN [.var "x", .var "y"] [.var "y", .var "x"]]))
  = sEnvOf (evalStmts est (mixed8 ++ [.store2 (.var "x") (.var "y") (.var "y") (.var "x")]))

/-! ### Eight names at once, and `a, b := y, x` -/

def def8 : List GoStmt :=
  GoStmt.define "dig" (.newObj (.array 8 .uint64)) ::
    ((List.range 8).map fun i => GoStmt.store (pAt "dig" i) (uv (10 * (i + 1)))) ++
  [ .defineN abcdefgh ((List.range 8).map fun i => GoExpr.load (pAt "dig" i)) ]

-- probe: `def8 10 20 30 40 50 60 70 80`.
#guard (abcdefgh.map fun x => varOf (evalStmts est def8) x)
  = (u64s [10, 20, 30, 40, 50, 60, 70, 80]).map some

/-- `defSwap()`: in a branch, `a, b := y, x` declares fresh `a` and `b` from
    `y` and `x`, crosswise; after the `if` they are gone. -/
def defSwap : List GoStmt :=
  [ .defineN ["x", "y"] [iv 1, iv 2]
  , .defineN ["rx", "ry"] [iv 0, iv 0]
  , .ifElse (.bin .eq (.var "x") (.lit 1))
      [ .defineN ["a", "b"] [.var "y", .var "x"]
      , .storeN [.var "rx", .var "ry"] [.var "a", .var "b"] ] [] ]

-- probe: `defSwap rx ry x y 2 1 1 2`.
#guard sEnvOf (evalStmts est defSwap)
  = some [("ry", .i64 1), ("rx", .i64 2), ("y", .i64 2), ("x", .i64 1)]

/-! ### An n-way definition of a name already bound is refused

  `redecl()`: `x, y := *b, 0` with `x` declared in the same block. Go's
  `:=` ASSIGNS `x` (only `y` is new), and `s`, a slice of `x`, sees it:
  `r` is 1. The model cannot tell a same-block name, which Go assigns, from
  an outer one, which Go shadows, so a definition naming any bound name is
  refused, never answered with a new binding that `s` would not see. -/

def redecl : List GoStmt :=
  [ .varDeclHeap "x" (.array 4 .byte)
  , .define "s" (sl "x" 0 4)
  , .define "b" (.newObj (.array 4 .byte))
  , .store (pAt "b" 0) (bv 1)
  , .defineN ["x", "y"] [.load (.deref (.var "b")), iv 0]
  , .define "r" (.index (.var "s") (.lit 0)) ]

-- probe: `redecl r 1`; the model refuses.
#guard refused (evalStmts est redecl)
-- So is shadowing an outer name, in a branch: `x, y := y, x` there.
#guard refused (evalStmts est
  [ .defineN ["x", "y"] [iv 1, iv 2]
  , .ifElse (.boolLit true) [.defineN ["x", "y"] [.var "y", .var "x"]] [] ])
-- With every name fresh the same definition runs.
#guard varOf (evalStmts est (redecl.take 4 ++
    [.defineN ["x2", "y"] [.load (.deref (.var "b")), iv 0]])) "x2"
  = some (.arr (u8s [1, 0, 0, 0]))

/-! ### A target whose index or pointer is an earlier target

  `idxTarget()`: `i, s[i] = 1, 9` writes `s` at the OLD `i`, 0.
  `ptrTarget()`: `p, *p = q, 5` writes 5 through the OLD `p`. Every place is
  resolved before any write, as Go's two phases do. -/

def idxTarget : List GoStmt :=
  [ .define "arr" (.newObj (.array 3 .byte))
  , .define "s" (sl "arr" 0 3)
  , .define "i" (iv 0)
  , .storeN [.var "i", .sliceIdx (.var "s") (.var "i")] [iv 1, bv 9] ]

-- probe: `idxTarget i s 1 [9 0 0]`.
#guard varOf (evalStmts est idxTarget) "i" = some (.i64 1)
#guard elemsOf (evalStmts est idxTarget) "s" = some (u8s [9, 0, 0])

def ptrTarget : List GoStmt :=
  [ .define "p" (.newObj .int), .define "q" (.newObj .int), .define "o" (.var "p")
  , .storeN [.var "p", .deref (.var "p")] [.var "q", iv 5]
  , .define "vo" (.load (.deref (.var "o"))), .define "vq" (.load (.deref (.var "q"))) ]

-- probe: `ptrTarget *o *q p==q 5 0 true`.
#guard varOf (evalStmts est ptrTarget) "vo" = some (.i64 5)
#guard varOf (evalStmts est ptrTarget) "vq" = some (.i64 0)
#guard varOf (evalStmts est ptrTarget) "p" = varOf (evalStmts est ptrTarget) "q"
#guard varOf (evalStmts est ptrTarget) "p" = some (.hptr 1 [])

/-! ### Refusals

  Out of the fragment, or ill-typed: refused, never approximated. -/

-- n-way assignment: lists of different lengths, no targets, an unbound
-- target, a value of the wrong type, a bare constant, a frame pointer.
#guard refused (evalStmts est (mixed8 ++ [.storeN [.var "x"] [iv 1, iv 2]]))
#guard refused (evalStmts est (mixed8 ++ [.storeN [.var "x", .var "y"] [iv 1]]))
#guard refused (evalStmts est [.storeN [] []])
#guard refused (evalStmts est (mixed8 ++ [.storeN [.var "x", .var "nope"] [iv 1, iv 2]]))
#guard refused (evalStmts est (mixed8 ++ [.storeN [.var "x", .var "w"] [iv 1, iv 2]]))
#guard refused (evalStmts est (mixed8 ++ [.storeN [.var "x", .var "y"] [.lit 1, iv 2]]))
#guard refused (evalStmts est (mixed8 ++ [.storeN [.var "x", .var "y"] [iv 1, .addr (.var "z")]]))
-- n-way definition: a repeated name (Go: "repeated on left side of :="),
-- lists of different lengths, no names, a bare constant, a frame pointer.
#guard refused (evalStmts est [.defineN ["x", "x"] [iv 1, iv 2]])
#guard refused (evalStmts est [.defineN ["x", "y"] [iv 1]])
#guard refused (evalStmts est [.defineN [] []])
#guard refused (evalStmts est [.defineN ["x", "y"] [.lit 1, iv 2]])
#guard refused (evalStmts est (mixed8 ++ [.defineN ["p", "q"] [.addr (.var "z"), iv 1]]))
-- `append` onto something that is not a heap slice, or spreading one.
#guard refused (evalStmts est [.define "n" (iv 1), .appendTo (.var "t") (.var "n") []])
#guard refused (evalStmts est (appendIn ++ [.appendSpread (.var "u") (.var "s") (.var "a")]))
#guard refused (evalStmts { est with env := [("s", .sl ⟨0, 0, 2⟩)] }
  [.appendTo (.var "t") (.var "s") [bv 1]])
-- A value of the wrong type, a constant out of the element type's range,
-- a frame pointer, a spread slice of another element type.
#guard refused (evalStmts est (appendIn ++ [.appendTo (.var "u") (.var "s") [uv 1]]))
#guard refused (evalStmts est (appendIn ++ [.appendTo (.var "u") (.var "s") [.lit 300]]))
#guard refused (evalStmts est (appendIn ++ [.define "k" (iv 1),
  .appendTo (.var "u") (.var "s") [.addr (.var "k")]]))
#guard refused (evalStmts est (appendIn ++
  [ .define "b" (.newObj (.array 3 .uint64)), .define "v" (sl "b" 0 3)
  , .appendSpread (.var "u") (.var "s") (.var "v") ]))
-- Over the empty array of `make([]byte, 0)` nothing ties a listed element
-- to the element type: a bare constant, a `byte` and a `uint64` are all
-- refused. Spreading a typed source there runs (`sumLike` above).
#guard refused (evalStmts est [.define "s" (.makeSlice .byte 0),
  .appendTo (.var "t") (.var "s") [.lit 1]])
#guard refused (evalStmts est [.define "s" (.makeSlice .byte 0),
  .appendTo (.var "t") (.var "s") [bv 1]])
#guard refused (evalStmts est [.define "s" (.makeSlice .byte 0),
  .appendTo (.var "t") (.var "s") [uv 1]])
-- Appending nothing listed there is the slice itself.
#guard varOf (evalStmts est [.define "s" (.makeSlice .byte 0),
  .appendTo (.var "t") (.var "s") []]) "t" = some (.hslice 0 [] 0 0 0)
-- The result written to a bound name of another type is refused.
#guard refused (evalStmts est (appendIn ++ [.define "m" (iv 0),
  .appendTo (.var "m") (.var "s") [bv 1]]))

/-! ### Syntax and analysis -/

#guard (GoStmt.appendTo (.var "t") (.var "s") [] == .appendSpread (.var "t") (.var "s") (.var "s"))
  = false
#guard (GoStmt.storeN [.var "a"] [.var "b"] == .storeN [.var "a"] [.var "b"]) = true
#guard (GoStmt.storeN [.var "a"] [.var "b"] == .defineN ["a"] [.var "b"]) = false
#guard GoStmt.assigned (.appendTo (.var "t") (.var "s") []) = ["t"]
#guard GoStmt.assigned (.storeN [.var "a", sAt "s" 0, .var "b"] [iv 1, iv 2, iv 3]) = ["a", "b"]
#guard GoStmt.assigned (.defineN ["a", "b"] [iv 1, iv 2]) = []
#guard GoStmt.declared (.defineN ["a", "b"] [iv 1, iv 2]) = ["a", "b"]
#guard GoStmt.declared (.appendSpread (.var "t") (.var "s") (.var "u")) = ["t"]
#guard GoStmt.writesStore (.appendTo (sAt "s" 0) (.var "s") []) = true
#guard GoStmt.writesIndirect (.storeN [.var "a", sAt "s" 0] [iv 1, iv 2]) = true
#guard GoStmt.writesIndirect (.storeN [.var "a", .var "b"] [iv 1, iv 2]) = false
-- A counted loop bounded by `len(s)` whose body appends to `s` is refused:
-- the append rebinds `s`, so `len(s)` could move.
#guard loopBoundSafe "i" (.len (.var "s")) [.appendTo (.var "s") (.var "s") [.lit 1]] = false
#guard loopBoundSafe "i" (.var "n") [.storeN [.var "a", .var "n"] [iv 1, iv 2]] = false
#guard GoStmt.isLoop (.storeN [] []) = false

end AppendN

/-! ## The nil pointer and an error of a declared integer type

  The Go side is tools/goprobe-nil, run on go1.24.7: its `f(5)` returns a
  nil pointer (`p == nil true`) and an error that is not nil (`err == nil
  false`) whose dynamic type is `E` and whose value is 5 (`err.(E) == E(5)
  true; value 5`), and reading a field through that pointer panics (`deref
  panics true`). A Go panic is a stopped run here (`.typeError`). -/

namespace NilErr

/-- A frame holding the nil pointer `p` and the error `E(5)` as `e`. -/
def stP : State :=
  { env := [("p", .nilPtr), ("e", .errVal "E" (.i64 5))], store := store0 }

/-- A frame holding a heap pointer `q` to a struct `{x: 1}`. -/
def stH : State :=
  { env := [("q", .hptr 0 [])], store := store0, heap := [.strct [("x", .i64 1)]] }

-- The two forms evaluate to the two values.
#guard evalExpr est .nilPtr = some .nilPtr
#guard evalExpr est (.errOf "E" (.conv .int (.lit 5))) = some (.errVal "E" (.i64 5))
#guard evalExpr est (.errOf "E" (.conv .uint32 (.lit 7))) = some (.errVal "E" (.u32 7))
-- `errOf` of anything but an integer is refused.
#guard evalExpr est (.errOf "E" (.boolLit true)) = none
#guard evalExpr est (.errOf "E" .errNil) = none
#guard evalExpr est (.errOf "E" .nilPtr) = none
-- probe: `err == nil false`. The typed error is not the nil error, either way
-- round.
#guard evalExpr est (.bin .eq (.errOf "E" (.conv .int (.lit 5))) .errNil) = some (.bool false)
#guard evalExpr est (.bin .ne (.errOf "E" (.conv .int (.lit 5))) .errNil) = some (.bool true)
#guard evalExpr est (.bin .eq .errNil (.errOf "E" (.conv .int (.lit 5)))) = some (.bool false)
#guard evalExpr stP (.bin .ne (.var "e") .errNil) = some (.bool true)
-- Compared with anything but `nil` it is refused, as an `errors.New` error is.
#guard evalExpr stP (.bin .eq (.var "e") (.var "e")) = none
#guard evalExpr stP (.bin .eq (.var "e") (.errNew "m")) = none
#guard evalExpr stP (.bin .lt (.var "e") .errNil) = none
-- probe: `isNil(5) true; notNil(5) false` and `isNil(1) false; notNil(1)
-- true`. Lowering writes `p == nil`, `p` a pointer, as `p == nilPtr`: the
-- nil pointer equals itself, and a pointer to a location never equals it.
#guard evalExpr est (.bin .eq .nilPtr .nilPtr) = some (.bool true)
#guard evalExpr est (.bin .ne .nilPtr .nilPtr) = some (.bool false)
#guard evalExpr stH (.bin .eq (.var "q") .nilPtr) = some (.bool false)
#guard evalExpr stH (.bin .ne .nilPtr (.var "q")) = some (.bool true)
-- The nil pointer is not the nil error: comparing them is refused.
#guard evalExpr est (.bin .eq .nilPtr .errNil) = none
-- probe: `deref panics true`. A read through the nil pointer names no
-- location, and stops a run; so does a store through it.
#guard (resolvePlace stP (.deref (.var "p"))).isNone
#guard evalExpr stP (.load (.fld (.deref (.var "p")) "x")) = none
#guard sPanOf (evalStmts stP [.ret (.load (.fld (.deref (.var "p")) "x"))]) = some GoPanic.typeError
#guard sPanOf (evalStmts stP [.store (.fld (.deref (.var "p")) "x") (.conv .int (.lit 1))])
  = some GoPanic.typeError
-- The same read through a heap pointer is the field.
#guard sRetOf (evalStmts stH [.ret (.load (.fld (.deref (.var "q")) "x"))]) = some (some (.i64 1))
-- Both may be returned.
#guard sRetOf (evalStmts est [.ret (.strctLit [("%r0", .nilPtr), ("%r1", .errOf "E" (.conv .int (.lit 5)))])])
  = some (some (.strct [("%r0", .nilPtr), ("%r1", .errVal "E" (.i64 5))]))
-- `ptrsBelow` looks inside an `errVal`'s payload, whatever it holds.
#guard GoValue.ptrsBelow 0 (.errVal "E" (.ptr ⟨0, "x", []⟩)) = false
#guard GoValue.ptrsBelow 1 (.errVal "E" (.ptr ⟨0, "x", []⟩)) = true
#guard GoValue.ptrsBelow 0 (.errVal "E" (.i64 5)) = true

end NilErr

/-! ## Nil slices are refused by the evaluator

Where lowering writes a construct that Go reads as a nil slice (assigning
`nil` to a slice local is refused earlier, by lowering; `s == nil` and
`new(T)` for a struct `T` with a slice field are not), the evaluator refuses
it: the nil error is not a slice, a slice is compared with nothing but a slice,
and `zeroVal` of a slice, or of a struct with a slice in it, is `none`.
Tests/Rejection.lean lists every source of a nil slice and where each is
refused. -/

namespace NilSliceEval
open Go
def stS : State :=
  { env := [("a", .hslice 0 [] 0 0 0), ("b", .sl ⟨0, 0, 4⟩)], store := store0, heap := [.arr []] }
#guard sPanOf (evalStmts stS [.assign "a" .errNil]) = some GoPanic.typeError
#guard sPanOf (evalStmts stS [.assign "b" .errNil]) = some GoPanic.typeError
#guard evalExpr stS (.bin .eq (.var "a") .errNil) = none
#guard evalExpr stS (.bin .ne (.var "a") .errNil) = none
#guard evalExpr stS (.bin .eq .errNil (.var "a")) = none
#guard evalExpr stS (.bin .eq (.var "b") .errNil) = none
#guard evalExpr stS (.bin .eq (.var "a") .nilPtr) = none
#guard sPanOf (evalStmts stS [.ifReturn (.bin .eq (.var "a") .errNil) (.conv .int (.lit 1))]) = some GoPanic.typeError
#guard sPanOf (evalStmts est [.define "p" (.newObj (.strct [("s", .slice .byte)]))]) = some GoPanic.typeError
#guard sPanOf (evalStmts est [.define "p" (.newObj (.slice .byte))]) = some GoPanic.typeError
#guard sPanOf (evalStmts est [.varDecl "z" (.strct [("s", .slice .byte)])]) = some GoPanic.typeError
#guard zeroVal (.slice .byte) = none
#guard zeroVal (.strct [("n", .int), ("s", .slice .byte)]) = none
end NilSliceEval
