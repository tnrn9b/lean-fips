import GoFips140Lean.Go.Grammar
import GoFips140Lean.Go.Lower
import GoFips140Lean.Go.Program

/-! # The heap, package variables and calls that return values

`new(T)` allocates a heap cell that is never freed and gives an `hptr` to
it; an `hptr` may be stored, returned and passed. Package variables live in
heap cells allocated by `runProgWith` before the entry function runs, and
`global x` is the pointer to `x`'s cell. `callTo lhs f args` assigns the
value a call returns. Each `#guard` runs a small hand-built program and
inspects the decidable parts of the result. -/

open Go

namespace Tests.Heap

def st0 : State := { env := [], store := { arrays := fun _ => #[] } }

/-- A `uint64` constant, `uint64(n)`. -/
def u64 (n : Nat) : GoExpr := .conv .uint64 (.lit n)

/-- A struct with one `uint64` field `n`. -/
def boxT : GoType := .strct [("n", .uint64)]

/-- `(*p).n`, as a place. -/
def boxN (p : String) : GoPlace := .fld (.deref (.var p)) "n"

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

/-- The heap after a program, or `none` if it stopped abnormally. -/
def heapOf (r : Except GoPanic (Option GoValue × State)) : Option (List GoValue) :=
  match r with
  | .ok (_, st) => some st.heap
  | .error _ => none

/-- The variable `x` after `evalStmts`, or `none` if it panicked or `x` is
    unbound. -/
def varOf (r : Except GoPanic (State × Option GoValue)) (x : String) :
    Option GoValue :=
  match r with
  | .ok (st, _) => st.env.lookup x
  | .error _ => none

/-! ## Two `new` results are distinct cells

  `a := new(Box); b := new(Box); a.n = 1; b.n = 2`, then read both. A write
  through one pointer does not reach the other cell. -/

def twoNewBody : List GoStmt :=
  [ .define "a" (.newObj boxT)
  , .define "b" (.newObj boxT)
  , .store (boxN "a") (u64 1)
  , .store (boxN "b") (u64 2)
  , .define "x" (.load (boxN "a"))
  , .define "y" (.load (boxN "b")) ]

#guard varOf (evalStmts st0 twoNewBody) "a" = some (.hptr 0 [])
#guard varOf (evalStmts st0 twoNewBody) "b" = some (.hptr 1 [])
#guard varOf (evalStmts st0 twoNewBody) "x" = some (.u64 1)
#guard varOf (evalStmts st0 twoNewBody) "y" = some (.u64 2)
#guard (match evalStmts st0 twoNewBody with
        | .ok (st, _) => st.heap == [.strct [("n", .u64 1)], .strct [("n", .u64 2)]]
        | .error _ => false)

-- `new(T)` gives `T`'s zero value; a type with no zero value is refused.
#guard (match evalStmts st0 [.define "a" (.newObj (.array 2 .uint64))] with
        | .ok (st, _) => st.heap == [.arr [.u64 0, .u64 0]]
        | .error _ => false)
#guard (evalStmts st0 [.define "a" (.newObj (.ptr .uint64))] matches .error .typeError)

-- An `hptr` may be copied: `c := a` aliases the cell, so a write through `c`
-- is seen through `a`.
#guard varOf (evalStmts st0
    [ .define "a" (.newObj boxT)
    , .define "c" (.var "a")
    , .store (boxN "c") (u64 5)
    , .define "x" (.load (boxN "a")) ]) "x" = some (.u64 5)

-- `&a.n` through an `hptr` is a heap pointer into the cell, and may be stored.
#guard varOf (evalStmts st0
    [ .define "a" (.newObj boxT)
    , .define "p" (.addr (boxN "a"))
    , .store (.deref (.var "p")) (u64 9)
    , .define "x" (.load (boxN "a")) ]) "p" = some (.hptr 0 [.fld "n"])
#guard varOf (evalStmts st0
    [ .define "a" (.newObj boxT)
    , .define "p" (.addr (boxN "a"))
    , .store (.deref (.var "p")) (u64 9)
    , .define "x" (.load (boxN "a")) ]) "x" = some (.u64 9)

-- A write through an `hptr` keeps the location's type.
#guard (evalStmts st0
    [ .define "a" (.newObj boxT)
    , .store (boxN "a") (.conv .uint32 (.lit 1)) ] matches .error .typeError)

-- A field the cell's struct does not have is refused.
#guard (evalStmts st0 [ .define "a" (.newObj boxT)
                      , .define "x" (.load (.fld (.deref (.var "a")) "m")) ]
        matches .error .typeError)

-- A dangling cell number is refused: `a` points to cell 5 of an empty heap.
#guard (evalStmts { st0 with env := [("a", .hptr 5 [])] }
          [.define "x" (.load (.fld (.deref (.var "a")) "n"))]
        matches .error .typeError)
-- And so is a write to it.
#guard (evalStmts { st0 with env := [("a", .hptr 5 [])] }
          [.store (.fld (.deref (.var "a")) "n") (u64 1)]
        matches .error .typeError)

-- `new` and `global` are only whole right-hand sides: nested anywhere else,
-- `evalExpr` refuses them.
#guard evalExpr st0 (.newObj boxT) = none
#guard evalExpr st0 (.global "g") = none
#guard (evalStmts st0 [.define "x" (.load (.fld (.deref (.newObj boxT)) "n"))]
        matches .error .typeError)
#guard (evalStmts st0 [ .varDecl "x" .uint64
                      , .compound .add "x" (.load (.fld (.deref (.newObj boxT)) "n")) ]
        matches .error .typeError)

/-! ## Struct literals -/

#guard evalExpr st0 (.strctLit [("n", u64 3), ("m", .conv .uint32 (.lit 4))])
  = some (.strct [("n", .u64 3), ("m", .u32 4)])
-- A bare untyped constant has no type here either.
#guard evalExpr st0 (.strctLit [("n", .lit 3)]) = none
#guard varOf (evalStmts st0 [ .varDecl "b" boxT, .assign "b" (.strctLit [("n", u64 6)]) ])
  "b" = some (.strct [("n", .u64 6)])

/-! ## An `hptr` returned from a callee stays valid in the caller

  `mk()` allocates a box, sets it to 7 and returns the pointer; `main`
  stores it in a local, reads through it, and writes through it. -/

def mkProg : Program :=
  [ ("mk", { params := []
           , body := [ .define "p" (.newObj boxT)
                     , .store (boxN "p") (u64 7)
                     , .ret (.var "p") ] })
  , ("main", { params := []
             , body := [ .callTo (some (.var "q")) "mk" []
                       , .define "x" (.load (boxN "q"))
                       , .store (boxN "q") (.bin .add (.var "x") (u64 1))
                       , .ret (.load (boxN "q")) ] }) ]

#guard retOf (runProg mkProg 5 "mk" [] st0) = some (some (.hptr 0 []))
#guard retOf (runProg mkProg 5 "main" [] st0) = some (some (.u64 8))
-- The heap is not popped when `mk` returns.
#guard heapOf (runProg mkProg 5 "main" [] st0) = some [.strct [("n", .u64 8)]]

/-! ## A global written by one call is seen by the next

  `var counter = &Box{0}`; `bump()` adds one to it; `main` calls `bump`
  twice and returns `counter.n`. -/

def counterGlobals : List (String × GoExpr) := [("counter", .strctLit [("n", u64 0)])]

def counterProg : Program :=
  [ ("bump", { params := []
             , body := [ .define "c" (.global "counter")
                       , .store (boxN "c") (.bin .add (.load (boxN "c")) (u64 1)) ] })
  , ("main", { params := []
             , body := [ .call "bump" []
                       , .call "bump" []
                       , .define "c" (.global "counter")
                       , .ret (.load (boxN "c")) ] }) ]

#guard retOf (runProgWith counterGlobals counterProg 5 "main" [] st0) = some (some (.u64 2))
#guard heapOf (runProgWith counterGlobals counterProg 5 "main" [] st0)
  = some [.strct [("n", .u64 2)]]
-- Without the global, `global "counter"` is refused.
#guard panOf (runProg counterProg 5 "main" [] st0) = some .typeError
-- Globals are allocated in order: the second one is cell 1.
#guard retOf (runProgWith [("g0", .strctLit [("n", u64 0)]), ("g1", .strctLit [("n", u64 5)])]
    [("f", { params := [], body := [.define "c" (.global "g1"), .ret (.var "c")] })]
    5 "f" [] st0) = some (some (.hptr 1 []))
-- A duplicate global name, and an initialiser that does not evaluate, are refused.
#guard panOf (runProgWith [("g", .strctLit [("n", u64 0)]), ("g", .strctLit [("n", u64 0)])]
    counterProg 5 "main" [] st0) = some .typeError
#guard panOf (runProgWith [("g", .lit 0)] counterProg 5 "main" [] st0) = some .typeError
-- With no globals, `runProgWith` is `runProg`.
#guard retOf (runProgWith [] mkProg 5 "main" [] st0) = retOf (runProg mkProg 5 "main" [] st0)

/-! ## Storing a frame pointer is still refused

  A frame pointer names a variable of a call frame by name; it may be passed
  and returned into a lower frame, but never stored. Storing one into a heap
  cell is refused like any other store. -/

def ptrBoxT : GoType := .strct [("p", .ptr .uint64)]

#guard (evalStmts st0 [ .varDecl "x" .uint64, .define "p" (.addr (.var "x")) ]
        matches .error .typeError)
#guard (evalStmts st0 [ .varDecl "x" .uint64
                      , .define "a" (.newObj (.array 1 .uint64))
                      , .store (.idx (.deref (.var "a")) (.lit 0)) (.addr (.var "x")) ]
        matches .error .typeError)
-- `reqNoPtr` refuses a frame pointer and lets a heap pointer through.
#guard (reqNoPtr (.ptr ⟨0, "x", []⟩) matches .error .typeError)
#guard (reqNoPtr (.hptr 3 []) matches .ok _)
#guard (reqNoPtr (.strct [("p", .ptr ⟨0, "x", []⟩)]) matches .error .typeError)

/-! ## `callTo` assigns the value a call returns -/

def addProg : Program :=
  [ ("add", { params := [("a", .uint64), ("b", .uint64)]
            , body := [.ret (.bin .add (.var "a") (.var "b"))] })
  , ("main", { params := []
             , body := [ .varDecl "r" .uint64
                       , .callTo (some (.var "r")) "add" [u64 2, u64 3]
                       , .ret (.var "r") ] })
  , ("fresh", { params := []
              , body := [ .callTo (some (.var "%t0")) "add" [u64 4, u64 5]
                        , .ret (.var "%t0") ] })
  , ("place", { params := []
              , body := [ .varDecl "arr" (.array 2 .uint64)
                        , .callTo (some (.idx (.var "arr") (.lit 1))) "add" [u64 1, u64 1]
                        , .ret (.load (.idx (.var "arr") (.lit 1))) ] })
  , ("blank", { params := []
              , body := [ .varDecl "r" .uint64
                        , .callTo none "add" [u64 2, u64 3]
                        , .ret (.var "r") ] })
  , ("void", { params := [], body := [.retVoid] })
  , ("toVoid", { params := []
               , body := [ .varDecl "r" .uint64
                         , .callTo (some (.var "r")) "void" [] ] })
  , ("wrongType", { params := []
                  , body := [ .varDecl "r" .uint32
                            , .callTo (some (.var "r")) "add" [u64 2, u64 3] ] }) ]

-- callTo with a value-returning function assigns the value ...
#guard retOf (runProg addProg 5 "main" [] st0) = some (some (.u64 5))
-- ... to a fresh name, which it binds ...
#guard retOf (runProg addProg 5 "fresh" [] st0) = some (some (.u64 9))
-- ... and to any place.
#guard retOf (runProg addProg 5 "place" [] st0) = some (some (.u64 2))
-- callTo none discards the value.
#guard retOf (runProg addProg 5 "blank" [] st0) = some (some (.u64 0))
-- Assigning the result of a function that returns nothing is refused, and so
-- is a result of the wrong type.
#guard panOf (runProg addProg 5 "toVoid" [] st0) = some .typeError
#guard panOf (runProg addProg 5 "wrongType" [] st0) = some .typeError
-- `callTo none` runs a function that returns nothing.
def callVoidFn : GoFunc := { params := [], body := [.callTo none "void" [], .ret (u64 1)] }
#guard retOf (runProg (addProg ++ [("callVoid", callVoidFn)]) 5 "callVoid" [] st0)
  = some (some (.u64 1))
-- A plain call statement still discards any result.
def callAddFn : GoFunc := { params := [], body := [.call "add" [u64 1, u64 1], .ret (u64 1)] }
#guard retOf (runProg (addProg ++ [("callAdd", callAddFn)]) 5 "callAdd" [] st0)
  = some (some (.u64 1))

/-! ## `new` and `global` as `callTo` arguments, left to right -/

def setProg : Program :=
  [ ("set", { params := [("p", .ptr boxT), ("v", .uint64)]
            , body := [.store (boxN "p") (.var "v"), .ret (.var "p")] })
  , ("main", { params := []
             , body := [ .callTo (some (.var "%t0")) "set" [.newObj boxT, u64 4]
                       , .callTo (some (.var "%t1")) "set" [.newObj boxT, u64 6]
                       , .ret (.load (boxN "%t0")) ] }) ]

#guard retOf (runProg setProg 5 "main" [] st0) = some (some (.u64 4))
#guard heapOf (runProg setProg 5 "main" [] st0)
  = some [.strct [("n", .u64 4)], .strct [("n", .u64 6)]]
#guard retOf (runProgWith counterGlobals
    [("set", { params := [("p", .ptr boxT), ("v", .uint64)]
             , body := [.store (boxN "p") (.var "v")] })
    , ("main", { params := []
               , body := [ .callTo none "set" [.global "counter", u64 3]
                         , .define "c" (.global "counter")
                         , .ret (.load (boxN "c")) ] })] 5 "main" [] st0)
  = some (some (.u64 3))

/-! ## A returned receiver may be bound to a fresh name

  `e.M()` returns its receiver `e`, a pointer into the caller's frame. The
  method `outer` lowers `return e.M()` as `callTo (some %t) …; return %t`:
  `%t` is a fresh local holding a pointer into a frame below `outer`'s own,
  which it returns. A pointer into `outer`'s own frame is still refused. -/

def recvProg : Program :=
  [ ("M", { params := [("e", .ptr .uint64)]
          , body := [.store (.deref (.var "e")) (u64 7), .ret (.var "e")] })
  , ("outer", { params := [("e", .ptr .uint64)]
              , body := [ .callTo (some (.var "%t0")) "M" [.var "e"]
                        , .ret (.var "%t0") ] })
  , ("own", { params := []
            , body := [ .varDecl "x" .uint64
                      , .callTo (some (.var "%t0")) "M" [.addr (.var "x")]
                      , .ret (.var "%t0") ] })
  , ("stored", { params := [("e", .ptr .uint64), ("f", .ptr .uint64)]
               , body := [.callTo (some (.var "f")) "M" [.var "e"]] })
  , ("main", { params := []
             , body := [ .varDecl "x" .uint64
                       , .callTo none "outer" [.addr (.var "x")]
                       , .ret (.var "x") ] }) ]

#guard retOf (runProg recvProg 5 "outer" [.ptr ⟨0, "v", []⟩] { st0 with env := [("v", .u64 1)] })
  = some (some (.ptr ⟨0, "v", []⟩))
#guard retOf (runProg recvProg 5 "main" [] st0) = some (some (.u64 7))
#guard panOf (runProg recvProg 5 "own" [] st0) = some .typeError
-- Written to a variable that is already bound, the frame pointer is refused,
-- as any store is.
#guard panOf (runProg recvProg 5 "stored" [.ptr ⟨0, "v", []⟩, .ptr ⟨0, "w", []⟩]
    { st0 with env := [("v", .u64 1), ("w", .u64 2)] }) = some .typeError

/-! ### A frame pointer bound fresh goes no further

  The fresh binding is the one place a frame pointer is held in a local
  (spec Amendment 1). Copying it with `define`, and storing it into a heap
  cell, are refused, as every store of a frame pointer is. A heap pointer
  in the same positions is let through. `h` points to heap cell 0, which
  holds a pointer. -/

def freshProg : Program :=
  recvProg ++
  [ ("defined", { params := [("e", .ptr .uint64)]
                , body := [ .callTo (some (.var "%t0")) "M" [.var "e"]
                          , .define "y" (.var "%t0")
                          , .retVoid ] })
  , ("heapStored", { params := [("e", .ptr .uint64), ("h", .ptr (.ptr .uint64))]
                   , body := [ .callTo (some (.var "%t0")) "M" [.var "e"]
                             , .store (.deref (.var "h")) (.var "%t0")
                             , .retVoid ] })
  , ("heapStoredH", { params := [("h", .ptr (.ptr .uint64))]
                    , body := [ .define "n" (.newObj .uint64)
                              , .store (.deref (.var "h")) (.var "n")
                              , .retVoid ] }) ]

/-- The caller's frame holds `v`; heap cell 0 holds a pointer. -/
def freshSt : State := { st0 with env := [("v", .u64 1)], heap := [.hptr 0 []] }

#guard panOf (runProg freshProg 5 "defined" [.ptr ⟨0, "v", []⟩] freshSt) = some .typeError
#guard panOf (runProg freshProg 5 "heapStored" [.ptr ⟨0, "v", []⟩, .hptr 0 []] freshSt)
  = some .typeError
#guard heapOf (runProg freshProg 5 "heapStoredH" [.hptr 0 []] freshSt)
  = some [.hptr 1 [], .u64 0]

/-! ## Taking an address checks that the location exists

  Go panics on `&a[i]` with `i` out of range when the address is taken,
  whether or not the pointer is ever used. `&p` reads the location `p`
  names and gives no result if there is none; a pointer that is never
  dereferenced is still checked. -/

/-- `a` is a frame array of three `uint64`s. -/
def arrSt : State := { st0 with env := [("a", .arr [.u64 0, .u64 0, .u64 0])] }

-- addr/frame/len: `&a[3]`, one past the end, gives no result.
#guard evalExpr arrSt (.addr (.idx (.var "a") (.lit 3))) = none
-- addr/frame/len-1: `&a[2]`, the last element, is a pointer to it.
#guard evalExpr arrSt (.addr (.idx (.var "a") (.lit 2))) = some (.ptr ⟨0, "a", [.idx 2]⟩)
-- addr/frame/whole: `&a` itself.
#guard evalExpr arrSt (.addr (.var "a")) = some (.ptr ⟨0, "a", []⟩)
-- addr/frame/unbound: `&x` for a name the frame does not hold gives no result.
#guard evalExpr arrSt (.addr (.var "x")) = none

/-- `s` points to heap cell 0, a struct whose field `f` is an array of two
    `uint64`s. -/
def fSt : State :=
  { st0 with env := [("s", .hptr 0 [])],
             heap := [.strct [("f", .arr [.u64 0, .u64 0])]] }

/-- `&s.f[i]`, through the heap pointer `s`. -/
def sfAddr (i : Nat) : GoExpr := .addr (.idx (.fld (.deref (.var "s")) "f") (.lit i))

-- addr/heap/len: `&s.f[2]` gives no result.
#guard evalExpr fSt (sfAddr 2) = none
-- addr/heap/len-1: `&s.f[1]` is a heap pointer to the element.
#guard evalExpr fSt (sfAddr 1) = some (.hptr 0 [.fld "f", .idx 1])
-- addr/heap/field: a field the struct does not have gives no result.
#guard evalExpr fSt (.addr (.fld (.deref (.var "s")) "g")) = none
-- addr/heap/dangling: a cell past the end of the heap gives no result.
#guard evalExpr { fSt with env := [("s", .hptr 5 [])] } (sfAddr 0) = none

/-! ### An address passed to a callee that ignores it

  `ignore(p *uint64)` returns at once. `v := new(T)` with
  `T struct { points [2]uint64 }`, then `ignore(&v.points[i])`, then
  `return 1`. Out of range, the run stops where Go panics, though nothing
  reads through the pointer; the frame array `w` likewise. -/

def pointsT : GoType := .strct [("points", .array 2 .uint64)]

def ignoreProg (i : Nat) : Program :=
  [ ("ignore", { params := [("p", .ptr .uint64)], body := [.retVoid] })
  , ("heap", { params := []
             , body := [ .define "v" (.newObj pointsT)
                       , .call "ignore"
                           [.addr (.idx (.fld (.deref (.var "v")) "points") (.lit i))]
                       , .ret (u64 1) ] })
  , ("frame", { params := []
              , body := [ .varDecl "w" (.array 2 .uint64)
                        , .call "ignore" [.addr (.idx (.var "w") (.lit i))]
                        , .ret (u64 1) ] }) ]

-- addr/call/heap/len: `ignore(&v.points[2])` stops.
#guard panOf (runProg (ignoreProg 2) 5 "heap" [] st0) = some .typeError
-- addr/call/heap/len-1: `ignore(&v.points[1])` returns.
#guard retOf (runProg (ignoreProg 1) 5 "heap" [] st0) = some (some (.u64 1))
-- addr/call/frame/len: `ignore(&w[2])` stops.
#guard panOf (runProg (ignoreProg 2) 5 "frame" [] st0) = some .typeError
-- addr/call/frame/len-1: `ignore(&w[1])` returns.
#guard retOf (runProg (ignoreProg 1) 5 "frame" [] st0) = some (some (.u64 1))

/-! ## The nistec point shapes, lowered and run

  Small Go programs in the shapes the nistec point functions use, from Go
  text, translated by `Go.lowerProgFn` and run, so the guards pin what the
  lowering does with them and not a hand-built tree. `E` stands in for a
  field element, `PP` for a point whose coordinates are pointers
  (`P384Point`), `VP` for one whose coordinates are values (`P256Point`) and
  `AP` for `p256AffinePoint`.

  * `NewPP` is `NewP384Point`: `&PP{x: new(E), y: new(E).One(), z: new(E)}`
    gives three distinct cells, `y` one and `x`, `z` zero, and a write
    through `p.x` leaves `p.z` and `p.y` as they were.
  * `AP.Projective` is `p256AffinePoint.Projective`: the keyed literal
    `&VP{x: p.x, y: p.y}` leaves `z` out, which is zero, and its copied
    fields are copies: a write to the result's `x` leaves `p.x` unchanged.
  * `Two` builds `&PP{x: tick(c, 1), y: tick(c, 2), z: new(E)}`, two calls
    that write one shared cell, in a literal: they run left to right.
  * `check` has a named `bool` result and returns `true` and `false` on its
    two paths; `zeroOk` returns the named result's zero value, `false`.
  * `sq` is `p256Square`'s loop, `for i := 1; i < n; i++`, with the
    parameter `n` as bound, after one step before it: it steps once for
    `n ≤ 1`, the least `int` included, and `n` times otherwise. -/

namespace Lowered

open Go.Surface

def tys : List STypeDecl :=
  fromExternal go_typedecl "type E struct { v uint64 }; type PP struct { x *E; y *E; z *E }; type VP struct { x E; y E; z E }; type AP struct { x E; y E }"

set_option maxRecDepth 100000 in
#guard (Go.typeTable tys).isOk
def tt : TypeTable := typeTabled tys (by decide)

/-- Each function: its head and its body, from Go text. -/
def fns : List (SSig × List SStmt) :=
  [ (fromExternal go_sig "func (e *E) One() *E", fromExternal go "e.v = 1; return e")
  , (fromExternal go_sig "func (e *E) Put(k uint64)", fromExternal go "e.v = k")
  , (fromExternal go_sig "func (e *E) Inc()", fromExternal go "e.v = e.v + 1")
  , (fromExternal go_sig "func NewPP() *PP",
     fromExternal go "return &PP{x: new(E), y: new(E).One(), z: new(E)}")
  , (fromExternal go_sig "func WriteX() *PP",
     fromExternal go "p := NewPP(); p.x.Put(7); return p")
  , (fromExternal go_sig "func (p *AP) Projective() *VP",
     fromExternal go "return &VP{x: p.x, y: p.y}")
  , (fromExternal go_sig "func MkAP() *AP",
     fromExternal go "return &AP{x: E{v: 3}, y: E{v: 4}}")
  , (fromExternal go_sig "func Copied() uint64",
     fromExternal go "a := MkAP(); pp := a.Projective(); pp.x.Put(9); return a.x.v*100 + pp.x.v")
  , (fromExternal go_sig "func ProjZ() uint64",
     fromExternal go "a := MkAP(); pp := a.Projective(); return pp.z.v*100 + pp.y.v")
  , (fromExternal go_sig "func tick(c *E, k uint64) *E",
     fromExternal go "c.v = c.v*10 + k; r := new(E); r.v = c.v; return r")
  , (fromExternal go_sig "func Two(c *E) *PP",
     fromExternal go "return &PP{x: tick(c, 1), y: tick(c, 2), z: new(E)}")
  , (fromExternal go_sig "func RunTwo() uint64",
     fromExternal go "c := new(E); p := Two(c); return c.v*10000 + p.y.v*100 + p.x.v")
  , (fromExternal go_sig "func check(e *E) (ok bool)",
     fromExternal go "if e.v != 1 {\n    return false\n};\nreturn true")
  , (fromExternal go_sig "func zeroOk(e *E) (ok bool)", fromExternal go "return")
  , (fromExternal go_sig "func Z() bool", fromExternal go "e := new(E); return zeroOk(e)")
  , (fromExternal go_sig "func C(k uint64) bool",
     fromExternal go "e := new(E); e.Put(k); return check(e)")
  , (fromExternal go_sig "func sq(e *E, n int)",
     fromExternal go "e.Inc();\nfor i := 1; i < n; i++ {\n    e.Inc()\n}")
  , (fromExternal go_sig "func L(n int) uint64",
     fromExternal go "e := new(E); sq(e, n); return e.v") ]

def sigs : List SSig := fns.map Prod.fst

set_option maxRecDepth 100000 in
#guard (Go.sigTable tt sigs).isOk
def st : SigTable := sigTabled tt sigs (by decide)

set_option maxRecDepth 100000 in
#guard (Go.pkgOf tt sigs []).isOk
def pk : Pkg := ((pkgOfd tt sigs [] (by decide)).withTypes tys).withHeapStructs

/-- Each function's translation. -/
def lowered : List (SSig × Except Refusal GoFunc) :=
  fns.map fun (sig, body) => (sig, Go.lowerProgFn pk tt st sig body)

-- Every function lowers.
#guard lowered.all fun (_, r) => r.isOk

/-- The program: each function under its key. -/
def prog : Program :=
  lowered.filterMap fun (sig, r) =>
    match Go.Lower.sigKey sig, r with
    | .ok k, .ok f => some (k, f)
    | _, _ => none

#guard prog.length = fns.length

/-- Run `f` on `args`: the returned value and the heap after. -/
def run (f : String) (args : List GoValue) : Option (Option GoValue × List GoValue) :=
  match runProgWith [] prog 10 f args st0 with
  | .ok (v, st) => some (v, st.heap)
  | .error _ => none

/-- The value a heap pointer points to. -/
def at? (heap : List GoValue) : GoValue → Option GoValue
  | .hptr c path => do readPath (← heap[c]?) path
  | _ => none

/-- The three coordinates of the `PP` that `p` points to: each one's cell
    and the value there. -/
def coords (heap : List GoValue) (p : GoValue) : Option (List (Nat × GoValue)) := do
  match ← at? heap p with
  | .strct [("x", .hptr a []), ("y", .hptr b []), ("z", .hptr d [])] =>
      some [(a, ← heap[a]?), (b, ← heap[b]?), (d, ← heap[d]?)]
  | _ => none

def e (n : Nat) : GoValue := .strct [("v", .u64 (UInt64.ofNat n))]

-- `NewPP`: three distinct cells, `x` and `z` zero, `y` one.
#guard (match run "NewPP" [] with
  | some (some p, heap) =>
      match coords heap p with
      | some [(a, va), (b, vb), (d, vd)] =>
          a != b && b != d && a != d && va == e 0 && vb == e 1 && vd == e 0
      | _ => false
  | _ => false)

-- `WriteX`: a write through `p.x` reaches `x`'s cell and no other.
#guard (match run "WriteX" [] with
  | some (some p, heap) =>
      (coords heap p).map (·.map Prod.snd) == some [e 7, e 1, e 0]
  | _ => false)

-- `Projective`: the result's `x` is `p.x` copied (the write of 9 leaves `a.x`
-- at 3), `y` is `p.y`, and the field left out, `z`, is zero.
#guard (run "Copied" []).map Prod.fst = some (some (.u64 309))
#guard (run "ProjZ" []).map Prod.fst = some (some (.u64 4))

-- `Two`: `tick(c, 1)` runs before `tick(c, 2)`, so `c` ends at 12, `x` holds
-- 1 and `y` 12; right to left would give 21, 21 and 2.
#guard (run "RunTwo" []).map Prod.fst = some (some (.u64 121201))

-- A named `bool` result: `true` and `false` on the two paths, and `false`,
-- the zero value, from a bare `return`.
#guard (run "C" [.u64 1]).map Prod.fst = some (some (.bool true))
#guard (run "C" [.u64 2]).map Prod.fst = some (some (.bool false))
#guard (run "Z" []).map Prod.fst = some (some (.bool false))

-- `p256Square`'s loop with the bound `n`: one step before it, then `n - 1`
-- for `n ≥ 1` and none otherwise. `n` = 0, 1, 2, 5, -1 and the least `int`
-- (where `n - 1` wraps, and the lowered bound `min(n, n - 1)` is `n`).
#guard [0, 1, 2, 5, -1, -9223372036854775808].map
    (fun (n : Int) => (run "L" [.i64 (Int64.ofInt n)]).map Prod.fst)
  = [some (some (.u64 1)), some (some (.u64 1)), some (some (.u64 2)), some (some (.u64 5)),
     some (some (.u64 1)), some (some (.u64 1))]

end Lowered

end Tests.Heap
