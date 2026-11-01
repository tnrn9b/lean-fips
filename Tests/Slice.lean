import GoFips140Lean.Go.Program

/-! # Heap slices, errors, `range`, `break`, two-target assignment, `/` and
`%`, pointer conversions and programs made of several packages

Each `#guard` runs a small hand-built program in the evaluator and inspects
the decidable parts of the result. The programs are written directly as
evaluated trees. -/

open Go

namespace Tests.Slice

def st0 : State := { env := [], store := { arrays := fun _ => #[] } }

/-- A `uint64` constant, `uint64(n)`. -/
def u64 (n : Nat) : GoExpr := .conv .uint64 (.lit n)

/-- A `byte` constant, `byte(n)`. -/
def b8 (n : Nat) : GoExpr := .conv .byte (.lit n)

/-- An `int` constant, `int(n)`. -/
def int (n : Nat) : GoExpr := .conv .int (.lit n)

/-- `s[i]` as a place, for a heap slice `s`. -/
def sAt (s : String) (i : GoExpr) : GoPlace := .sliceIdx (.var s) i

/-- `(*p)[i]` as a place, for a pointer `p` to an array. -/
def pAt (p : String) (i : GoExpr) : GoPlace := .idx (.deref (.var p)) i

/-- The variable `x` after `evalStmts`, or `none` if it stopped abnormally
    or `x` is unbound. -/
def varOf (r : Except GoPanic (State × Option GoValue)) (x : String) :
    Option GoValue :=
  match r with
  | .ok (st, _) => st.env.lookup x
  | .error _ => none

/-- Heap cell `c` after `evalStmts`, or `none` if it stopped abnormally. -/
def cellOf (r : Except GoPanic (State × Option GoValue)) (c : Nat) : Option GoValue :=
  match r with
  | .ok (st, _) => nth? st.heap c
  | .error _ => none

/-- Did `evalStmts` stop with a refusal? -/
def refused (r : Except GoPanic (State × Option GoValue)) : Bool :=
  r matches .error .typeError

/-- A heap array `a` of four bytes holding `1, 2, 3, 4`, and `s := a[0:4]`. -/
def bytes1234 : List GoStmt :=
  [ .varDeclHeap "a" (.array 4 .byte)
  , .define "s" (.slice (.var "a") (.lit 0) (.lit 4))
  , .store (sAt "s" (.lit 0)) (b8 1)
  , .store (sAt "s" (.lit 1)) (b8 2)
  , .store (sAt "s" (.lit 2)) (b8 3)
  , .store (sAt "s" (.lit 3)) (b8 4) ]

def arrOf (ns : List Nat) : GoValue := .arr (ns.map fun n => .u8 (UInt8.ofNat n))

/-! ## Slicing a heap array, writing through the slice, reading the array -/

-- `var a [4]byte` on the heap binds `a` to a pointer to a fresh cell.
#guard varOf (evalStmts st0 [.varDeclHeap "a" (.array 4 .byte)]) "a"
  = some (.hptr 0 [])
#guard cellOf (evalStmts st0 [.varDeclHeap "a" (.array 4 .byte)]) 0
  = some (arrOf [0, 0, 0, 0])
-- `a[:]` is a heap slice over the whole cell.
#guard varOf (evalStmts st0 bytes1234) "s" = some (.hslice 0 [] 0 4 4)
-- Writes through `s` land in the array: read back through the pointer.
#guard cellOf (evalStmts st0 bytes1234) 0 = some (arrOf [1, 2, 3, 4])
#guard varOf (evalStmts st0 (bytes1234 ++
    [.define "x" (.load (pAt "a" (.lit 2)))])) "x" = some (.u8 3)
-- A write through a re-slice `t := s[1:3]` at `t[0]` is `a[1]`.
#guard cellOf (evalStmts st0 (bytes1234 ++
    [ .define "t" (.slice (.var "s") (.lit 1) (.lit 3))
    , .store (sAt "t" (.lit 0)) (b8 9) ])) 0 = some (arrOf [1, 9, 3, 4])
-- `len` and `cap` of a re-slice.
#guard varOf (evalStmts st0 (bytes1234 ++
    [ .define "t" (.slice (.var "s") (.lit 1) (.lit 3))
    , .define "n" (.len (.var "t")), .define "c" (.cap (.var "t")) ])) "n"
  = some (.i64 2)
#guard varOf (evalStmts st0 (bytes1234 ++
    [ .define "t" (.slice (.var "s") (.lit 1) (.lit 3))
    , .define "n" (.len (.var "t")), .define "c" (.cap (.var "t")) ])) "c"
  = some (.i64 3)
-- `&s[i]` is a heap pointer into the cell.
#guard varOf (evalStmts st0 (bytes1234 ++
    [.define "p" (.addr (sAt "s" (.lit 3)))])) "p" = some (.hptr 0 [.idx 3])

/-! ## Two slices of one cell see each other's writes -/

def twoViews : List GoStmt :=
  bytes1234 ++
  [ .define "t" (.slice (.var "a") (.lit 2) (.lit 4))
  , .store (sAt "t" (.lit 0)) (b8 50)
  , .define "x" (.index (.var "s") (.lit 2))
  , .store (sAt "s" (.lit 3)) (b8 60)
  , .define "y" (.index (.var "t") (.lit 1)) ]

#guard varOf (evalStmts st0 twoViews) "x" = some (.u8 50)
#guard varOf (evalStmts st0 twoViews) "y" = some (.u8 60)

/-! ## `copy` with overlapping operands, as Go gives

  `copy(s[1:], s)` on `[1,2,3,4]` gives `[1,1,2,3]`, and `copy(s, s[1:])`
  gives `[2,3,4,4]`. Both are what Go prints. -/

def tail1 : GoExpr := .slice (.var "s") (.lit 1) (.len (.var "s"))

#guard cellOf (evalStmts st0 (bytes1234 ++ [.copyTo none tail1 (.var "s")])) 0
  = some (arrOf [1, 1, 2, 3])
#guard cellOf (evalStmts st0 (bytes1234 ++ [.copyTo none (.var "s") tail1])) 0
  = some (arrOf [2, 3, 4, 4])

/-! ## `copy` returns `min` of the two lengths -/

#guard varOf (evalStmts st0 (bytes1234 ++
    [.copyTo (some (.var "n")) (.slice (.var "s") (.lit 0) (.lit 2)) tail1])) "n"
  = some (.i64 2)
#guard cellOf (evalStmts st0 (bytes1234 ++
    [.copyTo (some (.var "n")) (.slice (.var "s") (.lit 0) (.lit 2)) tail1])) 0
  = some (arrOf [2, 3, 3, 4])
#guard varOf (evalStmts st0 (bytes1234 ++
    [ .varDecl "n" .int
    , .copyTo (some (.var "n")) tail1 (.slice (.var "s") (.lit 0) (.lit 1)) ])) "n"
  = some (.i64 1)

/-! ## Out of range stops evaluation with no result -/

-- An index equal to `len`, read or written.
#guard refused (evalStmts st0 (bytes1234 ++ [.define "x" (.index (.var "s") (.lit 4))]))
#guard refused (evalStmts st0 (bytes1234 ++ [.store (sAt "s" (.lit 4)) (b8 0)]))
-- Within the array but past the slice's `len`: still refused.
#guard refused (evalStmts st0 (bytes1234 ++
    [ .define "t" (.slice (.var "s") (.lit 0) (.lit 2))
    , .define "x" (.index (.var "t") (.lit 2)) ]))
-- `s[a:b]` with `b > cap` is refused; `b = cap` past `len` is Go's rule and
-- is allowed.
#guard refused (evalStmts st0 (bytes1234 ++
    [ .define "t" (.slice (.var "s") (.lit 0) (.lit 2))
    , .define "u" (.slice (.var "t") (.lit 0) (.lit 5)) ]))
#guard varOf (evalStmts st0 (bytes1234 ++
    [ .define "t" (.slice (.var "s") (.lit 0) (.lit 2))
    , .define "u" (.slice (.var "t") (.lit 1) (.lit 4)) ])) "u"
  = some (.hslice 0 [] 1 3 3)
-- `lo > hi` is refused.
#guard refused (evalStmts st0 (bytes1234 ++
    [.define "u" (.slice (.var "s") (.lit 3) (.lit 2))]))
-- Slicing a pointer to an array past its length is refused.
#guard refused (evalStmts st0 (bytes1234 ++
    [.define "u" (.slice (.var "a") (.lit 0) (.lit 5))]))

/-! ## `make([]byte, 3)` is three zeros in a fresh cell -/

#guard varOf (evalStmts st0 [.define "s" (.makeSlice .byte 3)]) "s"
  = some (.hslice 0 [] 0 3 3)
#guard cellOf (evalStmts st0 [.define "s" (.makeSlice .byte 3)]) 0
  = some (arrOf [0, 0, 0])
#guard varOf (evalStmts st0 (bytes1234 ++ [.define "m" (.makeSlice .byte 3)])) "m"
  = some (.hslice 1 [] 0 3 3)
-- Only as a whole right-hand side, like `new`.
#guard evalExpr st0 (.makeSlice .byte 3) = none

/-! ## `range` over an array iterates over a copy

  `arr = [1, 2, 3]`; the body writes `arr[min(i+1, 2)] = 100` and adds `x` to
  `sum`. The values seen are the originals, so `sum` is 6, while `arr` ends
  as `[1, 100, 100]`. -/

def nextIdx : GoExpr := .min2 (.bin .add (.var "i") (int 1)) (int 2)

def rangeBody (target : GoPlace) : List GoStmt :=
  [ .store target (u64 100)
  , .compound .add "sum" (.var "x") ]

def rangeArr : List GoStmt :=
  [ .varDecl "arr" (.array 3 .uint64)
  , .store (.idx (.var "arr") (.lit 0)) (u64 1)
  , .store (.idx (.var "arr") (.lit 1)) (u64 2)
  , .store (.idx (.var "arr") (.lit 2)) (u64 3)
  , .varDecl "sum" .uint64
  , .forRange "i" (some "x") (.var "arr") (rangeBody (.idx (.var "arr") nextIdx)) ]

#guard varOf (evalStmts st0 rangeArr) "sum" = some (.u64 6)
#guard varOf (evalStmts st0 rangeArr) "arr" = some (.arr [.u64 1, .u64 100, .u64 100])
-- The loop variables do not outlive the loop.
#guard varOf (evalStmts st0 rangeArr) "x" = none
#guard varOf (evalStmts st0 rangeArr) "i" = none

/-! ## `range` over a heap slice sees writes to later elements

  The same body over a heap slice: `x` is read afresh each iteration, so it
  sees the `100`s, and `sum` is `1 + 100 + 100`. -/

def rangeSlice : List GoStmt :=
  [ .varDeclHeap "a" (.array 3 .uint64)
  , .define "s" (.slice (.var "a") (.lit 0) (.lit 3))
  , .store (sAt "s" (.lit 0)) (u64 1)
  , .store (sAt "s" (.lit 1)) (u64 2)
  , .store (sAt "s" (.lit 2)) (u64 3)
  , .varDecl "sum" .uint64
  , .forRange "i" (some "x") (.var "s") (rangeBody (sAt "s" nextIdx)) ]

#guard varOf (evalStmts st0 rangeSlice) "sum" = some (.u64 201)
-- The count is fixed at entry: `for i := range s` over a 3-element slice
-- runs three times.
#guard varOf (evalStmts st0 (rangeSlice ++
    [ .varDecl "c" .uint64
    , .forRange "i" none (.var "s") [.compound .add "c" (u64 1)] ])) "c"
  = some (.u64 3)
-- Ranging over anything else is refused.
#guard refused (evalStmts st0
    [.varDecl "c" .uint64, .forRange "i" none (.var "c") []])

/-! ## `break` leaves only the innermost loop

  The inner loop breaks after one increment each time, and the statement
  after its `break` never runs; the outer loop runs all three times. -/

#guard varOf (evalStmts st0
    [ .varDecl "c" .uint64
    , .forCount "i" (int 3)
        [ .forCount "j" (int 5) [.compound .add "c" (u64 1), .brk, .compound .add "c" (u64 100)]
        , .compound .add "c" (u64 10) ] ]) "c"
  = some (.u64 33)
-- The same with a `range` inner loop.
#guard varOf (evalStmts st0
    [ .varDecl "arr" (.array 4 .uint64)
    , .varDecl "c" .uint64
    , .forCount "i" (int 3)
        [ .forRange "j" none (.var "arr") [.compound .add "c" (u64 1), .brk]
        , .compound .add "c" (u64 10) ] ]) "c"
  = some (.u64 33)
-- A `break` in the outer body stops the outer loop too, and the statements
-- after the loop run.
#guard varOf (evalStmts st0
    [ .varDecl "c" .uint64
    , .forCount "i" (int 3) [.compound .add "c" (u64 1), .brk]
    , .compound .add "c" (u64 10) ]) "c"
  = some (.u64 11)
-- A `break` outside any loop is refused.
#guard refused (evalStmts st0 [.brk])
#guard refused (evalStmts st0 [.varDecl "c" .uint64, .brk, .compound .add "c" (u64 1)])

/-! ## `if c { break }`

  The inner `range` breaks once `j ≥ 2`, after two increments; the outer
  loop runs all three times. -/

#guard varOf (evalStmts st0
    [ .varDecl "arr" (.array 4 .uint64)
    , .varDecl "c" .uint64
    , .forCount "i" (int 3)
        [ .forRange "j" none (.var "arr")
            [.brkIf (.bin .ge (.var "j") (int 2)), .compound .add "c" (u64 1)]
        , .compound .add "c" (u64 10) ] ]) "c"
  = some (.u64 36)
-- A false condition carries on: all four iterations run.
#guard varOf (evalStmts st0
    [ .varDecl "arr" (.array 4 .uint64)
    , .varDecl "c" .uint64
    , .forRange "j" none (.var "arr")
        [.brkIf (.bin .eq (.var "j") (int 9)), .compound .add "c" (u64 1)] ]) "c"
  = some (.u64 4)
-- A true conditional `break` outside any loop is refused, as `break` is; a
-- false one carries on.
#guard refused (evalStmts st0 [.brkIf (.bin .eq (int 1) (int 1))])
#guard varOf (evalStmts st0
    [.varDecl "c" .uint64, .brkIf (.bin .eq (int 1) (int 2)), .compound .add "c" (u64 1)])
    "c" = some (.u64 1)
-- The condition must be a `bool`.
#guard refused (evalStmts st0
    [.varDecl "arr" (.array 2 .uint64), .forRange "j" none (.var "arr") [.brkIf (int 1)]])
-- The analysis: it reads its condition and writes nothing.
#guard GoStmt.assigned (.brkIf (.bin .ge (.var "j") (int 2))) = []
#guard !GoStmt.writesStore (.brkIf (.bin .ge (.var "j") (int 2)))
#guard !GoStmt.writesIndirect (.brkIf (.bin .ge (.var "j") (int 2)))

/-! ## A `break` in a callee does not reach the caller's loop

  `f`'s body is a bare `break`. Called inside the caller's loop it is a
  `break` outside any loop of `f`, and it is refused. -/

def brkProg : Program :=
  [ ("f", { params := [], body := [.brk] })
  , ("main", { params := []
               body := [ .varDecl "c" .uint64
                       , .forCount "i" (int 2) [.call "f" [], .compound .add "c" (u64 1)]
                       , .ret (.var "c") ] }) ]

#guard runProg brkProg 3 "main" [] st0 matches .error .typeError

/-! ## The `range` count is fixed even when the body re-slices -/

#guard varOf (evalStmts st0 (bytes1234 ++
    [ .varDecl "c" .uint64
    , .forRange "i" none (.var "s")
        [ .assign "s" (.slice (.var "s") (.lit 0) (.lit 1))
        , .compound .add "c" (u64 1) ] ])) "c"
  = some (.u64 4)

/-! ## Element types are kept -/

-- A `uint64` written into a `[]byte` element is refused.
#guard refused (evalStmts st0 (bytes1234 ++ [.store (sAt "s" (.lit 0)) (u64 1)]))
-- `copy` between a `[]uint64` and a `[]byte` is refused.
#guard refused (evalStmts st0 (bytes1234 ++
    [.define "w" (.makeSlice .uint64 2), .copyTo none (.var "s") (.var "w")]))

/-! ## Two-target assignment -/

def v12 : List GoStmt :=
  [ .varDecl "v" (.array 2 .uint64)
  , .store (.idx (.var "v") (.lit 0)) (u64 1)
  , .store (.idx (.var "v") (.lit 1)) (u64 2) ]

-- Both targets the same location: the writes are made left to right, so
-- the second wins, as in Go.
#guard varOf (evalStmts st0 (v12 ++
    [ .store2 (.idx (.var "v") (.lit 0)) (.idx (.var "v") (.lit 0)) (u64 5) (u64 6) ])) "v"
  = some (.arr [.u64 6, .u64 2])

-- `v[0], v[1] = v[1], v[0]` swaps.
#guard varOf (evalStmts st0 (v12 ++
    [ .store2 (.idx (.var "v") (.lit 0)) (.idx (.var "v") (.lit 1))
        (.load (.idx (.var "v") (.lit 1))) (.load (.idx (.var "v") (.lit 0))) ])) "v"
  = some (.arr [.u64 2, .u64 1])
-- `i, v[i] = 1, 9` with `i = 0`: the left index is evaluated before `i` is
-- written, so `v[0]` gets the 9.
#guard varOf (evalStmts st0 (v12 ++
    [ .define "i" (int 0)
    , .store2 (.var "i") (.idx (.var "v") (.var "i")) (int 1) (u64 9) ])) "v"
  = some (.arr [.u64 9, .u64 2])
-- The same swap through a heap slice.
#guard cellOf (evalStmts st0 (bytes1234 ++
    [ .store2 (sAt "s" (.lit 0)) (sAt "s" (.lit 3))
        (.index (.var "s") (.lit 3)) (.index (.var "s") (.lit 0)) ])) 0
  = some (arrOf [4, 2, 3, 1])

/-! ## Unsigned `/` and `%` -/

#guard evalExpr st0 (.bin .div (u64 7) (u64 2)) = some (.u64 3)
#guard evalExpr st0 (.bin .mod (u64 7) (u64 2)) = some (.u64 1)
#guard evalExpr st0 (.bin .div (b8 255) (.lit 16)) = some (.u8 15)
#guard evalExpr st0 (.bin .mod (.conv .uint32 (.lit 7)) (.lit 4)) = some (.u32 3)
-- Division by zero stops evaluation.
#guard evalExpr st0 (.bin .div (u64 7) (u64 0)) = none
#guard evalExpr st0 (.bin .mod (u64 7) (u64 0)) = none

/-! ## Signed `/` and `%`, as Go gives them

  The quotient truncates toward zero and the remainder has the dividend's
  sign. `MinInt / -1` is `MinInt` and `MinInt % -1` is 0. -/

/-- `-int(n)`. -/
def nint (n : Nat) : GoExpr := .neg (int n)

/-- `int32(n)` and `-int32(n)`. -/
def i32 (n : Nat) : GoExpr := .conv .int32 (.lit n)
def ni32 (n : Nat) : GoExpr := .neg (i32 n)

def i64v (z : Int) : GoValue := .i64 (Int64.ofInt z)
def i32v (z : Int) : GoValue := .i32 (Int32.ofInt z)

#guard evalExpr st0 (.bin .div (int 7) (int 2)) = some (i64v 3)
#guard evalExpr st0 (.bin .div (nint 7) (int 2)) = some (i64v (-3))
#guard evalExpr st0 (.bin .div (int 7) (nint 2)) = some (i64v (-3))
#guard evalExpr st0 (.bin .div (nint 7) (nint 2)) = some (i64v 3)
#guard evalExpr st0 (.bin .mod (int 7) (int 2)) = some (i64v 1)
#guard evalExpr st0 (.bin .mod (nint 7) (int 2)) = some (i64v (-1))
#guard evalExpr st0 (.bin .mod (int 7) (nint 2)) = some (i64v 1)
#guard evalExpr st0 (.bin .mod (nint 7) (nint 2)) = some (i64v (-1))
-- The same at `int32`, with a literal operand taking the other's type.
#guard evalExpr st0 (.bin .div (ni32 7) (.lit 2)) = some (i32v (-3))
#guard evalExpr st0 (.bin .mod (ni32 7) (.lit 2)) = some (i32v (-1))
#guard evalExpr st0 (.bin .mod (i32 7) (ni32 2)) = some (i32v 1)
-- `MinInt / -1 = MinInt` and `MinInt % -1 = 0`, for `int` (64-bit) and
-- `int32`, the signed widths the evaluator has. MinInt is written
-- `-MaxInt - 1`.
def minInt64 : GoExpr := .bin .sub (nint (2 ^ 63 - 1)) (int 1)
def minInt32 : GoExpr := .bin .sub (ni32 (2 ^ 31 - 1)) (i32 1)
#guard evalExpr st0 minInt64 = some (i64v (-2 ^ 63))
#guard evalExpr st0 (.bin .div minInt64 (nint 1)) = some (i64v (-2 ^ 63))
#guard evalExpr st0 (.bin .mod minInt64 (nint 1)) = some (i64v 0)
#guard evalExpr st0 minInt32 = some (i32v (-2 ^ 31))
#guard evalExpr st0 (.bin .div minInt32 (ni32 1)) = some (i32v (-2 ^ 31))
#guard evalExpr st0 (.bin .mod minInt32 (ni32 1)) = some (i32v 0)
-- Signed division or remainder by zero stops evaluation.
#guard evalExpr st0 (.bin .div (int 7) (int 0)) = none
#guard evalExpr st0 (.bin .mod (nint 7) (int 0)) = none
#guard evalExpr st0 (.bin .div (i32 7) (i32 0)) = none
#guard refused (evalStmts st0 [.define "x" (.bin .div (int 7) (int 0))])
-- `Element.bytes`'s offsets: `51*i/8` and `51*i%8` for `i = 0, …, 4`.
def off51 (op : GoBinOp) (i : Nat) : GoExpr :=
  .bin op (.bin .mul (int 51) (int i)) (int 8)
#guard [0, 1, 2, 3, 4].map (fun i => evalExpr st0 (off51 .div i))
  = [0, 6, 12, 19, 25].map (fun z => some (i64v z))
#guard [0, 1, 2, 3, 4].map (fun i => evalExpr st0 (off51 .mod i))
  = [0, 3, 6, 1, 4].map (fun z => some (i64v z))

/-! ## Errors, compared with `nil` -/

#guard evalExpr st0 (.bin .eq (.errNew "m") .errNil) = some (.bool false)
#guard evalExpr st0 (.bin .ne (.errNew "m") .errNil) = some (.bool true)
#guard evalExpr st0 (.bin .eq .errNil (.errNew "m")) = some (.bool false)
#guard evalExpr st0 (.bin .eq .errNil .errNil) = some (.bool true)
#guard evalExpr st0 (.bin .ne .errNil .errNil) = some (.bool false)
-- Two non-nil errors are not compared.
#guard evalExpr st0 (.bin .eq (.errNew "m") (.errNew "m")) = none
-- `var err error` is the nil error, and an error may be stored and returned.
#guard varOf (evalStmts st0 [.varDecl "e" .error]) "e" = some (.err none)
#guard varOf (evalStmts st0 [.varDecl "e" .error, .assign "e" (.errNew "bad")]) "e"
  = some (.err (some "bad"))
#guard (match evalStmts st0 [.ret (.errNew "bad")] with
        | .ok (_, v) => v == some (.err (some "bad"))
        | .error _ => false)

/-! ## Pointer conversions -/

#guard varOf (evalStmts st0 (bytes1234 ++
    [.define "q" (.convPtr (.ptr (.array 4 .byte)) (.var "a"))])) "q"
  = some (.hptr 0 [])
-- The pointee must have the target's type.
#guard refused (evalStmts st0 (bytes1234 ++
    [.define "q" (.convPtr (.ptr (.array 3 .byte)) (.var "a"))]))
#guard refused (evalStmts st0 (bytes1234 ++
    [.define "q" (.convPtr (.ptr (.array 4 .uint64)) (.var "a"))]))
-- Only pointers to arrays convert: a struct-pointer conversion is refused,
-- even to the struct's own type.
#guard refused (evalStmts st0
    [ .define "p" (.newObj (.strct [("n", .uint64)]))
    , .define "q" (.convPtr (.ptr (.strct [("n", .uint64)])) (.var "p")) ])

/-! ## Slicing through a frame pointer stops evaluation

  An array declared in the frame (`varDecl`) whose address reaches a slice
  expression is refused: the evaluator finds a frame pointer, never builds a
  slice of it. Directly, and in a callee given `&a`. -/

#guard refused (evalStmts st0
    [ .varDecl "a" (.array 4 .byte)
    , .define "s" (.slice (.addr (.var "a")) (.lit 0) (.lit 4)) ])

/-- `bytes(p)` slices the array `p` points to and returns the slice. -/
def bytesFn : GoFunc :=
  { params := [("p", .ptr (.array 4 .byte))]
    body := [ .define "s" (.slice (.var "p") (.lit 0) (.lit 4))
            , .store (sAt "s" (.lit 0)) (b8 7)
            , .ret (.var "s") ] }

/-- `var out [4]byte` in the frame, then `bytes(&out)`. -/
def frameMain : GoFunc :=
  { params := []
    body := [ .varDecl "out" (.array 4 .byte)
            , .callTo (some (.var "r")) "bytes" [.addr (.var "out")]
            , .ret (.var "r") ] }

/-- The same with `out` declared on the heap: `&out` is then the heap
    pointer `out` holds. -/
def heapMain : GoFunc :=
  { params := []
    body := [ .varDeclHeap "out" (.array 4 .byte)
            , .callTo (some (.var "r")) "bytes" [.var "out"]
            , .ret (.var "r") ] }

def sliceProg : Program := [("bytes", bytesFn), ("frameMain", frameMain), ("heapMain", heapMain)]

#guard runProg sliceProg 3 "frameMain" [] st0 matches .error .typeError
-- On the heap the slice is returned and stays valid after the callee returns.
#guard (match runProg sliceProg 3 "heapMain" [] st0 with
        | .ok (v, st) => v == some (.hslice 0 [] 0 4 4) && st.heap == [arrOf [7, 0, 0, 0]]
        | .error _ => false)

/-! ## A program made of two packages

  Package `b` has a function `Seven` and a package variable `g`; package `a`
  has its own `g` and a `Main` that calls `b.Seven` by its qualified name and
  reads both variables. -/

def pkgB : GoPackage :=
  { name := "b"
    funcs := [ ("Seven", { params := [], body := [.ret (u64 7)] })
             , ("G", { params := []
                       body := [ .define "p" (.global "b.g")
                               , .ret (.load (.deref (.var "p"))) ] }) ]
    globals := [("g", u64 2)] }

def pkgA : GoPackage :=
  { name := "a"
    funcs := [ ("Main", { params := []
                          body := [ .callTo (some (.var "r")) "b.Seven" []
                                  , .ret (.var "r") ] })
             , ("Unqualified", { params := []
                                 body := [ .callTo (some (.var "r")) "Seven" []
                                         , .ret (.var "r") ] })
             , ("Gs", { params := []
                        body := [ .define "p" (.global "a.g")
                                , .callTo (some (.var "q")) "b.G" []
                                , .ret (.bin .add (.load (.deref (.var "p"))) (.var "q")) ] }) ]
    globals := [("g", u64 1)] }

#guard (match runPkgs [pkgA, pkgB] 3 "a.Main" [] st0 with
        | .ok (v, _) => v == some (.u64 7)
        | .error _ => false)
-- An unqualified name finds nothing.
#guard runPkgs [pkgA, pkgB] 3 "a.Unqualified" [] st0 matches .error .typeError
-- Each package has its own `g`: 1 + 2.
#guard (match runPkgs [pkgA, pkgB] 3 "a.Gs" [] st0 with
        | .ok (v, _) => v == some (.u64 3)
        | .error _ => false)
#guard (linkFuncs [pkgA, pkgB]).map Prod.fst
  = ["a.Main", "a.Unqualified", "a.Gs", "b.Seven", "b.G"]
#guard (linkGlobals [pkgA, pkgB]).map Prod.fst = ["a.g", "b.g"]
-- Two packages with one name are refused.
#guard runPkgs [pkgA, pkgA] 3 "a.Main" [] st0 matches .error .typeError
-- So are names that meet across the dot: function `b.F` of package `a` and
-- function `F` of package `a.b` are both `a.b.F`.
#guard runPkgs
    [ { name := "a", funcs := [("b.F", { params := [], body := [.ret (u64 1)] })] }
    , { name := "a.b", funcs := [("F", { params := [], body := [.ret (u64 2)] })] } ]
    3 "a.b.F" [] st0 matches .error .typeError

/-! ## The static analysis sees the new forms -/

-- A range loop declares and assigns its variables; a heap declaration
-- declares its name.
#guard GoStmt.declared (.forRange "i" (some "x") (.var "s") [.varDeclHeap "y" .uint64])
  = ["i", "x", "y"]
#guard GoStmt.assigned (.forRange "i" (some "x") (.var "s") [.assign "z" (u64 0)])
  = ["i", "x", "z"]
-- A two-target assignment rebinds both rooted targets.
#guard GoStmt.assigned (.store2 (.var "i") (.idx (.var "v") (.lit 0)) (int 0) (u64 0))
  = ["i", "v"]
-- A write through a heap slice, a copy and a heap declaration are store
-- writes and indirect writes.
#guard GoStmt.writesStore (.store (sAt "s" (.lit 0)) (u64 0))
#guard GoStmt.writesIndirect (.store (sAt "s" (.lit 0)) (u64 0))
#guard GoStmt.writesIndirect (.copyTo none (.var "s") (.var "t"))
#guard GoStmt.writesStore (.copyTo none (.var "s") (.var "t"))
#guard GoStmt.writesIndirect (.varDeclHeap "a" (.array 4 .byte))
-- A loop bounded by `len(s)` whose body writes elements of `s` through the
-- slice runs: the write changes a heap cell, never the header the bound
-- reads.
#guard loopBoundSafe "i" (.len (.var "s")) [.store (sAt "s" (.var "i")) (u64 0)]
#guard cellOf (evalStmts st0 (bytes1234 ++
    [.forCount "i" (.len (.var "s")) [.store (sAt "s" (.var "i")) (b8 0)]])) 0
  = some (arrOf [0, 0, 0, 0])
-- A body that re-slices `s`, or passes its address to a call, is refused; a
-- call that receives `s` itself gets a copy of the header and is not.
#guard !loopBoundSafe "i" (.len (.var "s"))
    [.assign "s" (.slice (.var "s") (.lit 1) (.len (.var "s")))]
#guard !loopBoundSafe "i" (.len (.var "s")) [.call "g" [.addr (.var "s")]]
#guard loopBoundSafe "i" (.len (.var "s")) [.call "g" [.var "s"]]
-- A bound that reads a location stays refused beside an indirect write.
#guard !loopBoundSafe "i" (.index (.var "s") (.lit 0)) [.store (sAt "s" (.var "i")) (u64 0)]
-- With a constant bound it runs.
#guard cellOf (evalStmts st0 (bytes1234 ++
    [.forCount "i" (int 4) [.store (sAt "s" (.var "i")) (b8 0)]])) 0
  = some (arrOf [0, 0, 0, 0])
-- Slicing reads the store; `cap` reads only the header.
#guard (GoExpr.slice (.var "a") (.lit 0) (.lit 4)).readsStore
#guard !(GoExpr.cap (.var "s")).readsStore
#guard (GoExpr.slice (.var "s") (.var "lo") (.var "hi")).vars = ["s", "lo", "hi"]

end Tests.Slice
