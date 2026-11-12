import GoFips140Lean.Phase2.SHA512Prog
import GoFips140Lean.Gate.Sha512Deps

/-! # The lowering forms the SHA-512 hashing path needs

crypto/internal/fips140/sha512 at go1.24.7 needs four forms that lowering
(`Go.lowerProgFn`) refused, and one order question; the normalizer
(tools/normalize-go.py) takes two of the five. Each is translated here in a
miniature package `t`, from Go text, with its translation pinned
(`decide +kernel`, each after a `#guard` of the same claim), the refusals
around it guarded, and the linked program run.

1. **A package array, `var _K = [...]uint64{…}`** (sha512block.go). The
   normalizer writes `[...]` as the element count (`ellipsis_len`) and the
   declaration as `_K := [80]uint64{…}`, as for every package variable.
   Lowering then takes `var x = [N]T{…}` with `T` an integer type, exactly
   `N` constant elements and no key, as a package TABLE (`Go.Pkg.tables`,
   `pkgTable`): its cell holds the array (`Go.allocGlobals` stores the slice
   literal of its elements as the array). The one use lowered is the element
   read `x[i]` (`liftTable`): a temporary takes the table's cell and a second
   the element. A write, `&x[i]`, a slice of it, and `x` as a value are
   refused, so no translation writes a table or lets its address out.
2. **The element read after a call** (`t1 := h + (bits.RotateLeft64(e,
   -14) ^ …) + _K[i] + w[i]`). Go leaves unspecified whether `_K[i]` and
   `w[i]` are read before or after the calls. `w` is a local array whose
   address is never taken, which the order check (`Lower.stable`) already
   accepts. A table element is accepted too (`tabElemOk`): no call can change
   a table, since nothing writes it, so every order reads the same value. Its
   index is still checked.
3. **`for i := 16; i < 80; i++` with a body that reads `i`.** Counted from a
   fresh temporary `t` from 0, each iteration starting with `i := t + 16`
   (`fromLoop`). A body that assigns `i` is refused (in Go it would move the
   next iteration's start).
4. **`hash := d0.checkSum()` sliced as `hash[:d.size]`**: a `:=` local of
   array type in the function's own block whose slice is taken is
   declared `var hash [64]byte; hash = …` (`splitHeapDefs`), so it moves to
   the heap as a `var` array does.
5. **`var tmp [128 + 16]byte` and `[size512]byte`**: the normalizer writes
   an array length that is a constant expression, or a constant of the file
   (grouped constants included), as its value (`const-len`, `const_len`), as
   go/types reads it; `go-oracle asts` reads the pinned text the same way.
   Lowering is unchanged.
-/

namespace Go.Gate.Sha512Lower

open Go Go.Surface Go.Phase1.Bits

local instance : DecidableEq GoFunc := fun a b =>
  match a, b with
  | ⟨p, s⟩, ⟨p', s'⟩ =>
    if h : p = p' ∧ s = s' then isTrue (by obtain ⟨rfl, rfl⟩ := h; rfl)
    else isFalse (by intro e; injection e with e1 e2; exact h ⟨e1, e2⟩)

local instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun a b =>
    match a, b with
    | .ok x, .ok y =>
        if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; injection e with e1; exact h e1)
    | .error x, .error y =>
        if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; injection e with e1; exact h e1)
    | .ok _, .error _ => isFalse (by intro e; cases e)
    | .error _, .ok _ => isFalse (by intro e; cases e)

/-! ## The package `t` -/

def sigGet : SSig := fromExternal go_sig "func get(i int) uint64"
def sigMix : SSig := fromExternal go_sig "func mix(v uint64, i int) uint64"
def sigSumFrom : SSig := fromExternal go_sig "func sumFrom(a *[8]uint64) uint64"
def sigMk : SSig := fromExternal go_sig "func mk() [4]byte"
def sigUse : SSig := fromExternal go_sig "func use(in []byte) []byte"
def sigUseIn : SSig := fromExternal go_sig "func useIn(in []byte) []byte"

/-- `t`'s functions' heads. -/
def tSigs : List SSig := [sigGet, sigMix, sigSumFrom, sigMk, sigUse, sigUseIn]

/-- `t`'s package declarations: a constant and the table `_T`, as the
    normalizer writes `var _T = [...]uint64{1, 2, 1 << 63,}` (the trailing
    comma kept). -/
def tDecls : List SStmt :=
  fromExternal go "const n = 3; _T := [3]uint64{1, 2, 0x8000000000000000, }"

#guard (sigTable [] tSigs).isOk
#guard (pkgOf [] tSigs tDecls).isOk

set_option maxRecDepth 100000 in
#guard (Go.extTable mathBitsLinkTypeTable [bitsRotateLeft64Sig]).isOk
/-- `t`: its heads, its declarations, `bits` imported, named `t`. -/
def tPkg : Pkg :=
  ((pkgOfd [] tSigs tDecls (by decide)).withImports
    [("bits", extTabled mathBitsLinkTypeTable [bitsRotateLeft64Sig] (by decide))]).withName "t"

/-- `t`'s signature table. -/
def tSt : SigTable := sigTabled [] tSigs (by decide)

/-- `lowerProgFn` in `t`. -/
def lp (sig : SSig) (body : List SStmt) : Except Refusal GoFunc :=
  Go.lowerProgFn tPkg [] tSt sig body

/-- `lp sig body`'s refusal, as (construct, detail), or `none`. -/
def lpRefusal (sig : SSig) (body : List SStmt) : Option (String × String) :=
  match lp sig body with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

/-- The refusal of `t`'s package declarations with `ds` in place of its
    own. -/
def declRefusal (ds : List SStmt) : Option (String × String) :=
  match pkgOf [] tSigs ds with
  | .error r => some (r.construct, r.detail)
  | .ok _ => none

-- `_T` is a table of three `uint64`s, its initialiser the slice literal of
-- its elements, each typed; it is no pointer variable.
#guard tPkg.tables == [("_T", 3, .uint64)]
#guard tPkg.inits == [("_T", .sliceLit .uint64
  [.conv .uint64 (.lit 1), .conv .uint64 (.lit 2), .conv .uint64 (.lit 0x8000000000000000)])]
#guard tPkg.globals.isEmpty

/-! ## 1. The table and its element read -/

def getBody : List SStmt := fromExternal go "return _T[i]"

/-- What `get_lower_eq` pins: the table's cell into one temporary, the
    element into a second. -/
def getFn : GoFunc :=
  { params := [("i", .int)],
    body := [ .define "%t0" (.global "t._T")
            , .define "%t1" (.load (.idx (.deref (.var "%t0")) (.var "i")))
            , .ret (.var "%t1") ] }

#guard decide (lp sigGet getBody = .ok getFn)
theorem get_lower_eq : lp sigGet getBody = .ok getFn := by
  decide +kernel

-- Every other use of a table is refused.
#guard lpRefusal sigGet (fromExternal go "_T[i] = 1;\nreturn 0")
  = some ("assign", "element of _T (want a pointer to an array or an array)")
#guard lpRefusal sigGet (fromExternal go "p := &_T[i];\nreturn *p")
  = some ("addrOf", "the address of an element of a package table (only an element read is lowered)")
#guard lpRefusal sigUse (fromExternal go "s := _T[:];\nreturn in")
  = some ("sliceExpr", "slice of _T (want a slice, an array or a pointer to an array)")
#guard lpRefusal sigGet (fromExternal go "x := _T;\nreturn x[i]")
  = some ("ident", "_T is not a parameter or a local (a package-level name, such as a named constant, is not lowered)")
#guard lpRefusal sigGet (fromExternal go "return uint64(len(_T))")
  = some ("ident", "_T is not a parameter or a local (a package-level name, such as a named constant, is not lowered)")
-- A name may not shadow a table.
#guard lpRefusal sigGet (fromExternal go "_T := 1;\nreturn uint64(_T)")
  = some ("define", "a name, _T, that shadows a package-level constant or variable")
-- Ranging over a table, passing it, its address, assigning it, a compound
-- assignment to an element, a two-target assignment to it, and copying
-- into it: each refused, so no write or address of a table gets out.
#guard lpRefusal sigGet (fromExternal go "var y uint64;\nfor _, v := range _T {\n    y += v\n};\nreturn y")
  = some ("ident", "_T is not a parameter or a local (a package-level name, such as a named constant, is not lowered)")
#guard lpRefusal sigGet (fromExternal go "var y uint64;\nfor k := range _T {\n    y += uint64(k)\n};\nreturn y")
  = some ("ident", "_T is not a parameter or a local (a package-level name, such as a named constant, is not lowered)")
#guard lpRefusal sigGet (fromExternal go "return mix(_T, i)")
  = some ("ident", "_T is not a parameter or a local (a package-level name, such as a named constant, is not lowered)")
#guard lpRefusal sigGet (fromExternal go "p := &_T;\nreturn p[i]")
  = some ("addrOf", "address of _T, which is not a parameter or a local")
#guard lpRefusal sigGet (fromExternal go "_T = _T;\nreturn 0")
  = some ("ident", "_T is not a parameter or a local (a package-level name, such as a named constant, is not lowered)")
#guard lpRefusal sigGet (fromExternal go "_T[i] += 1;\nreturn 0")
  = some ("assign", "element of _T (want a pointer to an array or an array)")
#guard lpRefusal sigGet (fromExternal go "var y uint64;\ny, _T = 1, _T;\nreturn y")
  = some ("assign", "a call, new(T) or package variable in an assignment target's operand")
#guard lpRefusal sigUse (fromExternal go "copy(_T[:], in);\nreturn in")
  = some ("sliceExpr", "slice of _T (want a slice, an array or a pointer to an array)")

-- A table declaration other than `[N]T{…}` with `N` constants of an
-- integer type, none keyed, is refused.
#guard declRefusal (fromExternal go "_U := [3]uint64{1, 2}")
  = some ("varInit", "the package array _U (want exactly 3 elements, none keyed)")
#guard declRefusal (fromExternal go "_U := [1]uint64{1, 2}")
  = some ("varInit", "the package array _U (want exactly 1 elements, none keyed)")
-- An empty table (`var x = [...]T{}`, which the normalizer writes `[0]T{}`).
#guard declRefusal (fromExternal go "_U := [0]uint64{}")
  = some ("varInit", "the package array _U of length 0")
#guard declRefusal (fromExternal go "_U := [2]uint64{0: 1, 1: 2}")
  = some ("varInit", "the package array _U (want exactly 2 elements, none keyed)")
#guard declRefusal (fromExternal go "const c uint64 = 5; _U := [1]uint64{c}")
  = some ("varInit", "the package array _U with an element that is not a constant")
#guard declRefusal (fromExternal go "_U := [1]bool{true}")
  = some ("varInit", "the package array _U of an element type that is not an integer type")
#guard declRefusal (fromExternal go "_U := [1]uint8{256}")
  = some ("varInit", "the constant 256 is out of range for its type")

/-! ### The table's initialiser, as `allocGlobals` stores it (`initVal`)

`pkgTable` makes only a non-empty `sliceLit` of constants of the element
type; `initVal` refuses every other slice literal, so a program with one
does not start. -/

/-- Does `initVal` give the array `vs` for the initialiser `e`? -/
def initArr (e : GoExpr) : Option (List GoValue) :=
  match initVal (cellsStateEmpty) e with
  | .ok (.arr vs) => some vs
  | _ => none
where cellsStateEmpty : State := { env := [], store := { arrays := fun _ => #[] }, heap := [] }

/-- Does `initVal` refuse the initialiser `e`? -/
def initRefused (e : GoExpr) : Bool :=
  match initVal { env := [], store := { arrays := fun _ => #[] }, heap := [] } e with
  | .error _ => true
  | .ok _ => false

-- A good literal is the array of its values.
#guard initArr (.sliceLit .uint64 [.conv .uint64 (.lit 1), .conv .uint64 (.lit 2)])
  == some [.u64 1, .u64 2]
#guard initArr (tPkg.inits.head?.map Prod.snd |>.getD (.lit 0))
  == some [.u64 1, .u64 2, .u64 0x8000000000000000]
-- Empty, an element of another kind (first or later), and an element type
-- with no zero value: refused.
#guard initRefused (.sliceLit .uint64 [])
#guard initRefused (.sliceLit .uint64 [.conv .uint8 (.lit 1)])
#guard initRefused (.sliceLit .uint64 [.conv .uint64 (.lit 1), .conv .uint8 (.lit 2)])
#guard initRefused (.sliceLit (.ptr .uint64) [.conv .uint64 (.lit 1)])
-- An empty literal stops the program before it starts.
#guard (match allocGlobals { env := [], store := { arrays := fun _ => #[] }, heap := [] }
    [("_U", .sliceLit .uint64 [])] with
  | .error _ => true
  | .ok _ => false)

/-! ## 2. A table element and a local array element read after a call -/

def mixBody : List SStmt := fromExternal go "return bits.RotateLeft64(v, -1) + _T[i]"

/-- What `mix_lower_eq` pins: the call lifted first, as Go makes it first,
    then the element read; accepted by the order check. -/
def mixFn : GoFunc :=
  { params := [("v", .uint64), ("i", .int)],
    body := [ .callTo (some (.var "%t0")) "bits.RotateLeft64" [.var "v", .neg (.conv .int (.lit 1))]
            , .define "%t1" (.global "t._T")
            , .define "%t2" (.load (.idx (.deref (.var "%t1")) (.var "i")))
            , .ret (.bin .add (.var "%t0") (.var "%t2")) ] }

#guard decide (lp sigMix mixBody = .ok mixFn)
theorem mix_lower_eq : lp sigMix mixBody = .ok mixFn := by
  decide +kernel

-- A local array's element after a call, its address never taken: accepted,
-- as before.
#guard (lp sigMix (fromExternal go "var w [2]uint64;\nw[1] = v;\nreturn bits.RotateLeft64(v, -1) + w[1]")).isOk
-- The index of a table read is still checked: an index read through a
-- pointer after the call is refused.
#guard lpRefusal sigSumFrom (fromExternal go "return bits.RotateLeft64(a[0], 1) + _T[a[1]]")
  = some ("func", "an operand read next to a call in the same statement, which a call could change (Go leaves the order of the two unspecified)")
-- So is a read through a pointer after the call, as before.
#guard lpRefusal sigSumFrom (fromExternal go "return bits.RotateLeft64(a[0], 1) + a[1]")
  = some ("func", "an operand read next to a call in the same statement, which a call could change (Go leaves the order of the two unspecified)")

/-! ## 3. A counted loop from a constant other than 0 that reads its counter -/

def sumFromBody : List SStmt :=
  fromExternal go "var s uint64;\nfor i := 2; i < 8; i++ {\n    s += a[i] + uint64(i)\n};\nreturn s"

/-- What `sumFrom_lower_eq` pins: six iterations of a fresh counter, each
    starting with `i := %t0 + 2`. -/
def sumFromFn : GoFunc :=
  { params := [("a", .ptr (.array 8 .uint64))],
    body := [ .varDecl "s" .uint64
            , .forCount "%t0" (.conv .int (.lit 6))
                [ .define "i" (.bin .add (.var "%t0") (.conv .int (.lit 2)))
                , .compound .add "s" (.bin .add (.load (.idx (.deref (.var "a")) (.var "i")))
                                                (.conv .uint64 (.var "i"))) ]
            , .ret (.var "s") ] }

#guard decide (lp sigSumFrom sumFromBody = .ok sumFromFn)
theorem sumFrom_lower_eq : lp sigSumFrom sumFromBody = .ok sumFromFn := by
  decide +kernel

-- A body that assigns its counter is refused.
#guard lpRefusal sigSumFrom
    (fromExternal go "var s uint64;\nfor i := 2; i < 8; i++ {\n    s += a[i];\n    i = 9\n};\nreturn s")
  = some ("forFrom", "a loop body that assigns its counter or a variable its bound reads")
-- A body that does not use it counts from 0, as before.
#guard (match lp sigSumFrom (fromExternal go "var s uint64;\nfor i := 2; i < 8; i++ {\n    s += 1\n};\nreturn s") with
  | .ok f => f.body.head? == some (.varDecl "s" .uint64) && f.body[1]? == some
      (.forCount "i" (.conv .int (.lit 6)) [.compound .add "s" (.lit 1)])
  | .error _ => false)

/-! ## 4. A `:=` array that is sliced -/

def mkBody : List SStmt := fromExternal go "var x [4]byte;\nx[0] = 7;\nx[3] = 9;\nreturn x"
def useBody : List SStmt := fromExternal go "a := mk();\nreturn append(in, a[1:]...)"

/-- What `use_lower_eq` pins: `a` declared on the heap, then the call's
    result stored there, then the slice of the heap array. -/
def useFn : GoFunc :=
  { params := [("in", .slice .byte)],
    body := [ .callTo (some (.var "%t0")) "t.mk" []
            , .varDeclHeap "a" (.array 4 .byte)
            , .store (.deref (.var "a")) (.var "%t0")
            , .appendSpread (.var "%t1") (.var "in")
                (.slice (.addr (.deref (.var "a"))) (.lit 1) (.lit 4))
            , .ret (.var "%t1") ] }

#guard decide (lp sigUse useBody = .ok useFn)
theorem use_lower_eq : lp sigUse useBody = .ok useFn := by
  decide +kernel

-- A `:=` array that is not sliced stays a plain local, as before.
#guard (match lp sigUse (fromExternal go "a := mk();\nreturn append(in, a[1])") with
  | .ok f => f.body[1]? == some (.define "a" (.var "%t0"))
  | .error _ => false)
-- A `:=` array declared in a nested block is not moved: lowering keeps it
-- in the frame, and its slice stops the run (below), never a value.
def useInBody : List SStmt :=
  fromExternal go "if len(in) > 0 {\n    a := mk();\n    in = append(in, a[1:]...)\n};\nreturn in"
#guard (match lp sigUseIn useInBody with
  | .ok f => f.body == [ .ifElse (.bin .gt (.len (.var "in")) (.lit 0))
        [ .callTo (some (.var "%t0")) "t.mk" []
        , .define "a" (.var "%t0")
        , .appendSpread (.var "in") (.var "in") (.slice (.addr (.var "a")) (.lit 1) (.lit 4)) ]
        []
      , .ret (.var "in") ]
  | .error _ => false)
-- Declared twice with its address taken: refused, as for a `var` array.
#guard lpRefusal sigUse
    (fromExternal go "a := mk();\nif len(in) > 0 {\n    a := mk();\n    in = append(in, a[:1]...)\n};\nreturn append(in, a[:2]...)")
  = some ("func", "a name whose address is taken is declared more than once, or two parameters share a name")

/-! ## Linked and run -/

def mkFn : GoFunc :=
  match lp sigMk mkBody with
  | .ok f => f
  | .error _ => { params := [], body := [] }

#guard (lp sigMk mkBody).isOk

def useInFn : GoFunc :=
  match lp sigUseIn useInBody with
  | .ok f => f
  | .error _ => { params := [], body := [] }

/-- The program: `t` with its table, and `bits`. -/
def tPkgs : List GoPackage :=
  [ { name := "t",
      funcs := [("get", getFn), ("mix", mixFn), ("sumFrom", sumFromFn), ("mk", mkFn),
                ("use", useFn), ("useIn", useInFn)],
      globals := tPkg.inits }
  , Go.Phase2.SHA512.bitsPkg ]

/-- A state whose heap holds `cells` and nothing else. -/
def cellsState (cells : List GoValue) : State :=
  { env := [], store := { arrays := fun _ => #[] }, heap := cells }

/-- The value `f(args)` returns in `tPkgs`, from a heap holding `cells`. -/
def tRun (f : String) (cells : List GoValue) (args : List GoValue) : Option GoValue :=
  match runPkgs tPkgs 3 f args (cellsState cells) with
  | .ok (some v, _) => some v
  | _ => none

#guard tRun "t.get" [] [.i64 2] == some (.u64 0x8000000000000000)
-- An index out of range stops evaluation, as Go panics.
#guard tRun "t.get" [] [.i64 3] == none
#guard tRun "t.mix" [] [.u64 2, .i64 0]
  == some (.u64 (Go.Gate.Sha512Deps.rotateLeft64Go 2 (-1) + 1))
-- `a[2] + 2 + … + a[7] + 7` on `a[k] = 10 k`.
#guard tRun "t.sumFrom" [.arr ((List.range 8).map fun k => .u64 (UInt64.ofNat (10 * k)))]
    [.hptr 0 []] == some (.u64 (270 + 27))
-- `append(in, a[1:]...)` onto an empty `in`: the three bytes after `a[0]`.
#guard (match runPkgs tPkgs 3 "t.use" [.hslice 0 [] 0 0 0] (cellsState [.arr []]) with
  | .ok (some r, st) => Go.Phase2.SHA512.sliceBytes? st r == some [0, 0, 9]
  | _ => false)

-- `useIn` on a non-empty `in`: the slice of the frame array `a` stops the
-- run, with no result; on an empty `in` the block is skipped and `in` is
-- returned.
#guard (match runPkgs tPkgs 3 "t.useIn" [.hslice 0 [] 0 1 1] (cellsState [.arr [.u8 5]]) with
  | .ok (some _, _) => false
  | _ => true)
#guard (match runPkgs tPkgs 3 "t.useIn" [.hslice 0 [] 0 0 0] (cellsState [.arr []]) with
  | .ok (some r, st) => Go.Phase2.SHA512.sliceBytes? st r == some []
  | _ => false)

end Go.Gate.Sha512Lower
