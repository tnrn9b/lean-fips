import GoFips140Lean.Go.Program

/-! # Arrays, pointers, `math/bits` and calls

The evaluator's extension for the fiat files: arrays and one-field structs as
values, pointers (including pointers into a caller's frame), tuple assignment
from `bits.Mul64`/`Add64`/`Sub64`, and calls with fuel. Each `#guard` runs a
small hand-built program and inspects the decidable parts of the result. -/

open Go

namespace Tests.Program

/-! ## Fixtures and projections

  `State` holds a function-valued `Store`, so a result is compared through
  projections: the returned value, the panic, and the environment. -/

def store0 : Store := { arrays := fun _ => #[] }

def st0 : State := { env := [], store := store0 }

/-- A `uint64` constant, `uint64(n)`. -/
def u64 (n : Nat) : GoExpr := .conv .uint64 (.lit n)

/-- The environment after `evalStmts`, or `none` if it panicked. -/
def envOf (r : Except GoPanic (State × Option GoValue)) :
    Option (List (String × GoValue)) :=
  match r with
  | .ok (st, _) => some st.env
  | .error _ => none

/-- The variable `x` after `evalStmts`, or `none` if it panicked or `x` is
    unbound. -/
def varOf (r : Except GoPanic (State × Option GoValue)) (x : String) :
    Option GoValue :=
  match r with
  | .ok (st, _) => st.env.lookup x
  | .error _ => none

/-- The value a program returned, or `none` if it stopped abnormally. -/
def retOf (r : Except GoPanic (Option GoValue × State)) : Option (Option GoValue) :=
  match r with
  | .ok (v, _) => some v
  | .error _ => none

/-- The reason a program stopped abnormally, if it did. -/
def panOf (r : Except GoPanic (Option GoValue × State)) : Option GoPanic :=
  match r with
  | .ok _ => none
  | .error p => some p

/-! ## `ptr_write_caller_frame`

  `g(&x)` with body `x := 1; *out = 7`. The callee has a local of the same
  name, so a write that landed in the CURRENT frame rather than the frame the
  pointer names would change the callee's `x` and leave the caller's at 0. -/

def ptrWriteProg : Program :=
  [ ("g", { params := [("out", .ptr .uint64)]
          , body := [ .define "x" (u64 1)
                    , .store (.deref (.var "out")) (u64 7) ] })
  , ("main", { params := []
             , body := [ .varDecl "x" .uint64
                       , .call "g" [.addr (.var "x")]
                       , .ret (.var "x") ] }) ]

-- ptr_write_caller_frame
#guard retOf (runProg ptrWriteProg 5 "main" [] st0) = some (some (.u64 7))

-- The caller's environment and frame stack are restored after the call.
#guard (match runProg ptrWriteProg 5 "main" [] st0 with
        | .ok (_, st) => st.env.isEmpty && st.frames.isEmpty
        | .error _ => false)

/-! ## `array_assign_copies`

  `var a [2]uint64; a[0] = 1; a[1] = 2; b := a; a[0] = 9`, then a write
  through `&a`, `(*&a)[1] = 8` (a pointer cannot be stored in a variable). The fragment has no array literal, so `[1,2]` is built by
  element stores. Assignment copies the array, so `b` keeps `[1,2]`. -/

def arrayCopyBody : List GoStmt :=
  [ .varDecl "a" (.array 2 .uint64)
  , .store (.idx (.var "a") (.lit 0)) (u64 1)
  , .store (.idx (.var "a") (.lit 1)) (u64 2)
  , .define "b" (.var "a")
  , .store (.idx (.var "a") (.lit 0)) (u64 9)
  , .store (.idx (.deref (.addr (.var "a"))) (.lit 1)) (u64 8) ]

-- array_assign_copies
#guard varOf (evalStmts st0 arrayCopyBody) "b" = some (.arr [.u64 1, .u64 2])
#guard varOf (evalStmts st0 arrayCopyBody) "a" = some (.arr [.u64 9, .u64 8])

-- A zero-valued array of the declared length.
#guard varOf (evalStmts st0 [.varDecl "a" (.array 3 .uint64)]) "a"
  = some (.arr [.u64 0, .u64 0, .u64 0])

-- An index past the end is refused, not padded.
#guard (evalStmts st0 [ .varDecl "a" (.array 2 .uint64)
                      , .store (.idx (.var "a") (.lit 2)) (u64 1) ]
        matches .error .typeError)

-- A store must keep the element's type.
#guard (evalStmts st0 [ .varDecl "a" (.array 2 .uint64)
                      , .store (.idx (.var "a") (.lit 0)) (.conv .uint32 (.lit 1)) ]
        matches .error .typeError)

/-! ## Tuple assignment from `math/bits` -/

-- tuple_add64_carry: `s, c = bits.Add64(2^64-1, 1, 0)` gives `s = 0`, `c = 1`.
def add64Body : List GoStmt :=
  [ .varDecl "s" .uint64
  , .varDecl "c" .uint64
  , .tuple [some (.var "s"), some (.var "c")] .add64
      [u64 (2 ^ 64 - 1), u64 1, u64 0] ]

#guard varOf (evalStmts st0 add64Body) "s" = some (.u64 0)
#guard varOf (evalStmts st0 add64Body) "c" = some (.u64 1)

-- tuple_blank: `_, c = bits.Sub64(0, 1, 0)` gives `c = 1` and binds nothing
-- else.
#guard envOf (evalStmts st0
    [ .varDecl "c" .uint64
    , .tuple [none, some (.var "c")] .sub64 [u64 0, u64 1, u64 0] ])
  = some [("c", .u64 1)]

-- `bits.Mul64` returns `(hi, lo)`. An untyped constant argument takes the
-- parameter type `uint64`, as `bits.Mul64(x11, 0xffffffff00000001)` needs.
#guard envOf (evalStmts st0
    [ .varDecl "lo" .uint64
    , .varDecl "hi" .uint64
    , .tuple [some (.var "hi"), some (.var "lo")] .mul64
        [u64 (2 ^ 64 - 1), .lit 3] ])
  = some [("hi", .u64 2), ("lo", .u64 (UInt64.ofNat (2 ^ 64 - 3)))]

-- tuple_reads_before_writes: `x, c = bits.Add64(x, y, c)` uses the OLD `x`
-- and `c`: (2^64-1) + 1 + 1 = 2^64 + 1, so `x = 1` and `c = 1`.
def readsBeforeWritesBody : List GoStmt :=
  [ .define "x" (u64 (2 ^ 64 - 1))
  , .define "y" (u64 1)
  , .define "c" (u64 1)
  , .tuple [some (.var "x"), some (.var "c")] .add64
      [.var "x", .var "y", .var "c"] ]

#guard varOf (evalStmts st0 readsBeforeWritesBody) "x" = some (.u64 1)
#guard varOf (evalStmts st0 readsBeforeWritesBody) "c" = some (.u64 1)

-- The index operands on the left are also evaluated before any write, as Go
-- specifies: `i, a[i] = bits.Mul64(2^64-1, 3)` writes `a[0]`, the old `i`,
-- although `i` becomes 2.
def placesBeforeWritesBody : List GoStmt :=
  [ .varDecl "a" (.array 3 .uint64)
  , .varDecl "i" .uint64
  , .tuple [some (.var "i"), some (.idx (.var "a") (.var "i"))] .mul64
      [u64 (2 ^ 64 - 1), u64 3] ]

#guard varOf (evalStmts st0 placesBeforeWritesBody) "i" = some (.u64 2)
#guard varOf (evalStmts st0 placesBeforeWritesBody) "a"
  = some (.arr [.u64 (UInt64.ofNat (2 ^ 64 - 3)), .u64 0, .u64 0])

-- A wrong arity, and a non-`uint64` argument, are refused.
#guard (evalStmts st0 [ .varDecl "c" .uint64
                      , .tuple [none, some (.var "c")] .sub64 [u64 0, u64 1] ]
        matches .error .typeError)
#guard (evalStmts st0 [ .varDecl "c" .uint64
                      , .tuple [none, some (.var "c")] .sub64
                          [u64 0, .conv .uint32 (.lit 1), u64 0] ]
        matches .error .typeError)

/-! ## `fuel_exhaustion`

  A function that calls itself runs out of fuel at every fuel, and running
  out is `.outOfFuel`, never `.ok` with a partial state. -/

def loopProg : Program :=
  [ ("f", { params := [], body := [.call "f" []] }) ]

-- fuel_exhaustion
#guard (List.range 51).all fun k =>
  panOf (runProg loopProg k "f" [] st0) == some .outOfFuel

-- An unknown function is a refusal, not a fuel failure.
#guard panOf (runProg loopProg 5 "nope" [] st0) = some .typeError

-- A call outside a program (the default `Calls.none`) is refused.
#guard (evalStmts st0 [.call "f" []] matches .error .typeError)

-- Fuel bounds the call depth: `main` calls `g`, which needs fuel 2.
#guard panOf (runProg ptrWriteProg 1 "main" [] st0) = some .outOfFuel
#guard retOf (runProg ptrWriteProg 2 "main" [] st0) = some (some (.u64 7))

/-! ## `index_through_ptr`

  `x := (*p)[2]` in the callee reads element 2 of the caller's array. -/

def indexPtrProg : Program :=
  [ ("g", { params := [("p", .ptr (.array 3 .uint64)), ("out", .ptr .uint64)]
          , body := [ .define "x" (.load (.idx (.deref (.var "p")) (.lit 2)))
                    , .store (.deref (.var "out")) (.var "x") ] })
  , ("main", { params := []
             , body := [ .varDecl "arr" (.array 3 .uint64)
                       , .store (.idx (.var "arr") (.lit 2)) (u64 5)
                       , .varDecl "r" .uint64
                       , .call "g" [.addr (.var "arr"), .addr (.var "r")]
                       , .ret (.var "r") ] }) ]

-- index_through_ptr
#guard retOf (runProg indexPtrProg 5 "main" [] st0) = some (some (.u64 5))

/-! ## One-field structs

  `P256Element{x}` is a struct with one array field; `&e.x` points into it,
  and `(*&e.x)[1] = 4` writes through that pointer. -/

def structBody : List GoStmt :=
  [ .varDecl "e" (.strct [("x", .array 2 .uint64)])
  , .store (.idx (.deref (.addr (.fld (.var "e") "x"))) (.lit 1)) (u64 4)
  , .define "y" (.load (.idx (.fld (.var "e") "x") (.lit 1))) ]

#guard varOf (evalStmts st0 structBody) "e"
  = some (.strct [("x", .arr [.u64 0, .u64 4])])
#guard varOf (evalStmts st0 structBody) "y" = some (.u64 4)

/-! ## The restrictions that keep name-based pointers faithful

  A pointer names a variable by frame and name. These programs are the ones
  where that could diverge from Go's cell-based pointers, and each is
  refused. -/

/-- `g(&x)` where `g`'s body is `body`, with `out *uint64`. -/
def withBody (body : List GoStmt) : Program :=
  [ ("g", { params := [("out", .ptr .uint64)], body := body })
  , ("main", { params := []
             , body := [ .varDecl "x" .uint64
                       , .call "g" [.addr (.var "x")]
                       , .ret (.var "x") ] }) ]

-- No stored pointers: a pointer as the right-hand side of `define` ...
#guard panOf (runProg (withBody [.define "q" (.var "out")]) 5 "main" [] st0)
  = some .typeError
#guard (evalStmts st0 [ .varDecl "x" .uint64, .define "p" (.addr (.var "x")) ]
        matches .error .typeError)
-- ... of `assign` ...
#guard panOf (runProg (withBody [ .define "y" (u64 0), .assign "out" (.var "out") ])
    5 "main" [] st0) = some .typeError
-- ... and of `store`.
#guard panOf (runProg (withBody [ .define "y" (u64 0)
                                , .store (.deref (.var "out")) (.addr (.var "y")) ])
    5 "main" [] st0) = some .typeError
-- A tuple cannot write over a pointer: its results are `uint64`s.
#guard panOf (runProg (withBody [ .tuple [some (.var "out"), none] .mul64 [u64 1, u64 2] ])
    5 "main" [] st0) = some .typeError
-- Reading and writing through the pointer is still fine.
#guard retOf (runProg (withBody [ .store (.deref (.var "out")) (u64 3) ]) 5 "main" [] st0)
  = some (some (.u64 3))

-- No dangling return: a pointer to the function's own local is refused ...
def retOwnProg : Program :=
  [ ("f", { params := [], body := [ .varDecl "x" .uint64, .ret (.addr (.var "x")) ] }) ]
#guard panOf (runProg retOwnProg 5 "f" [] st0) = some .typeError
-- ... and returning a pointer into the caller's frame, as an Element method
-- returns its receiver, is allowed.
def retRecvProg : Program :=
  [ ("f", { params := [("e", .ptr .uint64)], body := [ .ret (.var "e") ] }) ]
#guard retOf (runProg retRecvProg 5 "f" [.ptr ⟨0, "v", []⟩] { st0 with env := [("v", .u64 1)] })
  = some (some (.ptr ⟨0, "v", []⟩))

-- No shadowing of an addressed name: a body that takes `&x` and declares `x`
-- twice is refused when it is entered ...
def shadowAddrProg : Program :=
  [ ("g", { params := [("out", .ptr .uint64)]
          , body := [.store (.deref (.var "out")) (u64 7)] })
  , ("main", { params := []
             , body := [ .varDecl "x" .uint64
                       , .define "x" (u64 5)
                       , .call "g" [.addr (.var "x")]
                       , .ret (.var "x") ] }) ]
#guard panOf (runProg shadowAddrProg 5 "main" [] st0) = some .typeError
-- ... and so is a parameter with the same name as an addressed local.
def shadowParamProg : Program :=
  [ ("g", { params := [("out", .ptr .uint64)]
          , body := [.store (.deref (.var "out")) (u64 7)] })
  , ("h", { params := [("x", .uint64)]
          , body := [ .define "x" (u64 5), .call "g" [.addr (.var "x")] ] }) ]
#guard panOf (runProg shadowParamProg 5 "h" [.u64 0] st0) = some .typeError
-- ... and so is a second declaration inside a loop body, and a loop counter
-- that reuses the addressed name. Without the entry check both programs
-- would run to completion, so these refusals are the check's.
def two : GoExpr := .conv .int (.lit 2)

/-- The value `body` returns when run directly with `prog`'s calls, i.e.
    WITHOUT the entry check `invoke` applies. -/
def bodyRet (prog : Program) (body : List GoStmt) : Option (Option GoValue) :=
  match evalStmts st0 body (callWith prog 4) with
  | .ok (_, v) => some v
  | .error _ => none

def loopBodyDeclBody : List GoStmt :=
  [ .varDecl "x" .uint64
  , .call "g" [.addr (.var "x")]
  , .forCount "i" two [.define "x" (u64 1)]
  , .ret (.var "x") ]
def loopBodyDeclProg : Program :=
  [ ("g", { params := [("out", .ptr .uint64)]
          , body := [.store (.deref (.var "out")) (u64 7)] })
  , ("main", { params := [], body := loopBodyDeclBody }) ]
#guard addrShadowFree [] loopBodyDeclBody = false
#guard panOf (runProg loopBodyDeclProg 5 "main" [] st0) = some .typeError
#guard bodyRet loopBodyDeclProg loopBodyDeclBody = some (some (.u64 7))

def loopCounterBody : List GoStmt :=
  [ .varDecl "x" .uint64
  , .call "g" [.addr (.var "x")]
  , .forCount "x" two []
  , .ret (.var "x") ]
def loopCounterProg : Program :=
  [ ("g", { params := [("out", .ptr .uint64)]
          , body := [.store (.deref (.var "out")) (u64 7)] })
  , ("main", { params := [], body := loopCounterBody }) ]
#guard addrShadowFree [] loopCounterBody = false
#guard panOf (runProg loopCounterProg 5 "main" [] st0) = some .typeError
#guard bodyRet loopCounterProg loopCounterBody = some (some (.u64 7))

-- An addressed name declared once, inside a loop body, is fine: each
-- iteration's binding is discarded before the next. (The loop reads through
-- `&x`; a loop body that WRITES through a pointer is refused by the loop
-- guard.)
def loopOnceBody : List GoStmt :=
  [ .varDecl "s" .uint64
  , .forCount "i" two
      [ .define "x" (u64 1)
      , .compound .add "s" (.load (.deref (.addr (.var "x")))) ]
  , .ret (.var "s") ]
#guard addrShadowFree [] loopOnceBody = true
#guard retOf (runProg [("main", { params := [], body := loopOnceBody })] 5 "main" [] st0)
  = some (some (.u64 2))

-- Shadowing a name whose address is not taken is still allowed.
#guard retOf (runProg [("f", { params := [], body :=
    [ .define "x" (u64 1), .define "x" (u64 2), .ret (.var "x") ] })] 5 "f" [] st0)
  = some (some (.u64 2))

end Tests.Program
