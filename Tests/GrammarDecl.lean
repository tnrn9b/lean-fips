import GoFips140Lean.Go.Grammar

/-! # Declaration grammar: signatures, type declarations, the package clause

The three declaration categories of `Go/Grammar.lean`: `go_sig` parses a
function or method head (`func (e *P256Element) Add(t1, t2 *P256Element)
*P256Element`) into `Go.Surface.SSig`, `go_typedecl` parses `type`
declarations into `Go.Surface.STypeDecl`, and `go_package` parses the package
clause into the package name. Each `#guard` below gives the exact surface
tree.

**Grouping.** go/parser groups parameters that share a type: in
`Add(t1, t2 *P256Element)` the names `t1` and `t2` form ONE group with one
type. A misparse could reorder or mistype parameters silently, so the
grouping is pinned here on every shape the comma admits, and the generated
signatures are compared with go/parser by `tools/oracle-check.sh asts`. -/

open Go.Surface

/-- `*T` for a defined type `T`. -/
private def ptrN (n : String) : SType := .ptr (.named none n)

/-! ## Signatures -/

-- A method: the receiver, and one group holding two names.
#guard (fromExternal go_sig "func (e *P256Element) Add(t1, t2 *P256Element) *P256Element"
    : SSig) =
  { recv := some ("e", ptrN "P256Element"), name := "Add",
    params := [{ names := ["t1", "t2"], ty := ptrN "P256Element" }],
    results := [ptrN "P256Element"] }

-- A plain function: four groups of one name each, no result.
#guard (fromExternal go_sig
    "func p256CmovznzU64(out1 *uint64, arg1 p256Uint1, arg2 uint64, arg3 uint64)" : SSig) =
  { recv := none, name := "p256CmovznzU64",
    params := [{ names := ["out1"], ty := .ptr (.basic "uint64") },
               { names := ["arg1"], ty := .named none "p256Uint1" },
               { names := ["arg2"], ty := .basic "uint64" },
               { names := ["arg3"], ty := .basic "uint64" }],
    results := [] }

-- Grouping across groups: a leading run of names joins the next typed name.
#guard (fromExternal go_sig "func (v *P256Element) Select(a, b *P256Element, cond int) *P256Element"
    : SSig) =
  { recv := some ("v", ptrN "P256Element"), name := "Select",
    params := [{ names := ["a", "b"], ty := ptrN "P256Element" },
               { names := ["cond"], ty := .basic "int" }],
    results := [ptrN "P256Element"] }

#guard (fromExternal go_sig "func f(a, b, c uint64, d int, e, g []byte)" : SSig) =
  { recv := none, name := "f",
    params := [{ names := ["a", "b", "c"], ty := .basic "uint64" },
               { names := ["d"], ty := .basic "int" },
               { names := ["e", "g"], ty := .slice (.basic "byte") }],
    results := [] }

-- No parameters, with and without a result; pointers to arrays.
#guard (fromExternal go_sig "func (e *P256Element) One() *P256Element" : SSig) =
  { recv := some ("e", ptrN "P256Element"), name := "One", params := [],
    results := [ptrN "P256Element"] }

#guard (fromExternal go_sig "func f()" : SSig) =
  { recv := none, name := "f", params := [], results := [] }

#guard (fromExternal go_sig "func p256ToBytes(out1 *[32]uint8, arg1 *[4]uint64)" : SSig) =
  { recv := none, name := "p256ToBytes",
    params := [{ names := ["out1"], ty := .ptr (.array 32 (.basic "uint8")) },
               { names := ["arg1"], ty := .ptr (.array 4 (.basic "uint64")) }],
    results := [] }

-- Qualified types, through the category's own selector rule.
#guard (fromExternal go_sig "func f(x pkg.T) bits.U" : SSig) =
  { recv := none, name := "f", params := [{ names := ["x"], ty := .named (some "pkg") "T" }],
    results := [.named (some "bits") "U"] }

/-! ### Named results

  A parenthesized list of named results, as math/bits writes them. The
  groups go in `namedResults`, grouped as go/parser groups them, and
  `results` stays empty: it holds unnamed result types only. -/

#guard (fromExternal go_sig "func Add64(x, y, carry uint64) (sum, carryOut uint64)" : SSig) =
  { recv := none, name := "Add64",
    params := [{ names := ["x", "y", "carry"], ty := .basic "uint64" }],
    results := [],
    namedResults := [{ names := ["sum", "carryOut"], ty := .basic "uint64" }] }

#guard (fromExternal go_sig "func Sub64(x, y, borrow uint64) (diff, borrowOut uint64)" : SSig) =
  { recv := none, name := "Sub64",
    params := [{ names := ["x", "y", "borrow"], ty := .basic "uint64" }],
    results := [],
    namedResults := [{ names := ["diff", "borrowOut"], ty := .basic "uint64" }] }

#guard (fromExternal go_sig "func Mul64(x, y uint64) (hi, lo uint64)" : SSig) =
  { recv := none, name := "Mul64",
    params := [{ names := ["x", "y"], ty := .basic "uint64" }],
    results := [],
    namedResults := [{ names := ["hi", "lo"], ty := .basic "uint64" }] }

-- Several result groups, and a method.
#guard (fromExternal go_sig "func (e *P256Element) f(a int) (q uint64, s, t []byte)" : SSig) =
  { recv := some ("e", ptrN "P256Element"), name := "f",
    params := [{ names := ["a"], ty := .basic "int" }],
    results := [],
    namedResults := [{ names := ["q"], ty := .basic "uint64" },
                     { names := ["s", "t"], ty := .slice (.basic "byte") }] }

-- A head with one unnamed result has no named results.
#guard (fromExternal go_sig "func (e *P256Element) One() *P256Element" : SSig).namedResults = []

/-! ### Unnamed result lists

  A parenthesized list of unnamed results, as crypto/internal/fips140/aes
  writes `func New(key []byte) (*Block, error)`: the types go in `results`,
  in order, and `namedResults` stays empty. With and without parameters,
  for a function and a method; a bare name is a type here (`error`), as
  go/parser reads it. -/

#guard (fromExternal go_sig "func f() (*T, error)" : SSig) =
  { recv := none, name := "f", params := [],
    results := [ptrN "T", .named none "error"] }

#guard (fromExternal go_sig "func New(key []byte) (*Block, error)" : SSig) =
  { recv := none, name := "New", params := [{ names := ["key"], ty := .slice (.basic "byte") }],
    results := [ptrN "Block", .named none "error"] }

#guard (fromExternal go_sig "func newOutlined(b *Block, key []byte) (*Block, error)" : SSig) =
  { recv := none, name := "newOutlined",
    params := [{ names := ["b"], ty := ptrN "Block" }, { names := ["key"], ty := .slice (.basic "byte") }],
    results := [ptrN "Block", .named none "error"] }

#guard (fromExternal go_sig "func (c *Block) f() (int, []byte, pkg.T, [4]uint32)" : SSig) =
  { recv := some ("c", ptrN "Block"), name := "f", params := [],
    results := [.basic "int", .slice (.basic "byte"), .named (some "pkg") "T",
                .array 4 (.basic "uint32")] }

#guard (fromExternal go_sig "func (c *Block) f(a, b int) (*T, error)" : SSig) =
  { recv := some ("c", ptrN "Block"), name := "f",
    params := [{ names := ["a", "b"], ty := .basic "int" }],
    results := [ptrN "T", .named none "error"] }

-- Named results with no parameters, which had no rule before.
#guard (fromExternal go_sig "func f() (x int, err error)" : SSig) =
  { recv := none, name := "f", params := [], results := [],
    namedResults := [{ names := ["x"], ty := .basic "int" }, { names := ["err"], ty := .named none "error" }] }

/-! ### Refused heads

  Each is outside what the fiat files need, and each fails loudly. -/

-- Parameters with no names: a list that ends in a bare name.
-- RE-PINNED for unnamed result lists (the AES block cipher path). Before:
-- "Type mismatch when filling in blank 'ps': failed to synthesize
-- ParamRight SExpr ?_" (no right operand could be a bare name). Now the comma
-- builds `a, b` as a list of unnamed types (`UTypes`), which a result list
-- takes, and a parameter list has no instance for it: still refused.
/-- error: failed to synthesize
  ParamList UTypes

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go_sig "func f(a, b)" : SSig)

/-- error: failed to synthesize
  ParamList SExpr

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go_sig "func f(int)" : SSig)

-- A parenthesized list of unnamed results. RE-PINNED for the AES block
-- cipher path, whose `New` returns `(*Block, error)`. Before: "Syntax error
-- in input: unexpected trailing characters (int, int)" (no rule). Now the
-- list's types go in `results`, in order, as go/parser reads them.
#guard (fromExternal go_sig "func f() (int, int)" : SSig) =
  { recv := none, name := "f", params := [], results := [.basic "int", .basic "int"] }

-- A single type in parentheses, and a list that mixes a named result with a
-- bare type (which Go refuses), have no instance.
/-- error: failed to synthesize
  ResultList SExpr

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go_sig "func f() (int)" : SSig)

set_option pp.mvars false in
/-- error: Type mismatch when filling in blank 'rs': failed to synthesize
  ParamRight (SExpr.ident "error") ParamKind.named ?_

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go_sig "func f() (x int, error)" : SSig)

-- A keyword is not a type, here as in a `var` declaration.
/-- error: Type mismatch when filling in blank 'ps': failed to synthesize
  TypeOf (SExpr.ident "map") false

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs(error) in
#check (fromExternal go_sig "func f(m map)" : SSig)

/-! ## Type declarations -/

#guard (fromExternal go_typedecl "type p256Uint1 uint64" : STypeDecl) =
  .defn "p256Uint1" (.basic "uint64")

-- `=` makes an alias, which is a different declaration from a definition.
#guard (fromExternal go_typedecl "type p256UntypedFieldElement = [4]uint64" : STypeDecl) =
  .alias "p256UntypedFieldElement" (.array 4 (.basic "uint64"))

#guard (fromExternal go_typedecl "type p256UntypedFieldElement = [4]uint64" : STypeDecl) ≠
  .defn "p256UntypedFieldElement" (.array 4 (.basic "uint64"))

#guard (fromExternal go_typedecl "type P256Element struct { x p256MontgomeryDomainFieldElement }"
    : STypeDecl) =
  .defn "P256Element" (.strct [("x", .named none "p256MontgomeryDomainFieldElement")])

-- Several fields, separated by `;` as a struct written on one line is.
#guard (fromExternal go_typedecl "type S struct { x uint64; y *[4]uint64 }" : STypeDecl) =
  .defn "S" (.strct [("x", .basic "uint64"), ("y", .ptr (.array 4 (.basic "uint64")))])

-- A list of declarations, separated by `;`, in order.
#guard (fromExternal go_typedecl
    "type p256Uint1 uint64; type p256Int1 int64; type P256Element struct { x p256MontgomeryDomainFieldElement }; type p256UntypedFieldElement = [4]uint64"
    : List STypeDecl) =
  [ .defn "p256Uint1" (.basic "uint64"),
    .defn "p256Int1" (.basic "int64"),
    .defn "P256Element" (.strct [("x", .named none "p256MontgomeryDomainFieldElement")]),
    .alias "p256UntypedFieldElement" (.array 4 (.basic "uint64")) ]

#guard (fromExternal go_typedecl "type E struct {}" : STypeDecl) = .defn "E" (.strct [])

/-! ### Embedded fields

  An embedded field is the field named by its type (Go's specification),
  as crypto/internal/fips140/aes declares `type Block struct { block }` and
  `type block struct { blockExpanded }`; alone, first, last, or several in a
  list. -/

#guard (fromExternal go_typedecl "type A struct { B }" : STypeDecl) =
  .defn "A" (.strct [("B", .named none "B")])

#guard (fromExternal go_typedecl "type A struct { B; x int }" : STypeDecl) =
  .defn "A" (.strct [("B", .named none "B"), ("x", .basic "int")])

#guard (fromExternal go_typedecl "type A struct { x int; B; C }" : STypeDecl) =
  .defn "A" (.strct [("x", .basic "int"), ("B", .named none "B"), ("C", .named none "C")])

#guard (fromExternal go_typedecl
    "type Block struct { block }; type block struct { blockExpanded }; type blockExpanded struct { rounds int; enc [60]uint32; dec [60]uint32 }"
    : List STypeDecl) =
  [ .defn "Block" (.strct [("block", .named none "block")]),
    .defn "block" (.strct [("blockExpanded", .named none "blockExpanded")]),
    .defn "blockExpanded" (.strct [("rounds", .basic "int"), ("enc", .array 60 (.basic "uint32")),
      ("dec", .array 60 (.basic "uint32"))]) ]

-- The tree of `struct { B }` is the tree of `struct { B B }`: lowering takes
-- a field named by its own named type for an embedded one, and
-- `go-oracle asts` refuses the spelling `B B` in a pinned declaration.
#guard (fromExternal go_typedecl "type A struct { B }" : STypeDecl) =
  (fromExternal go_typedecl "type A struct { B B }" : STypeDecl)

-- An embedded pointer `*B` and a qualified `p.B` are not embedded fields
-- here: each becomes a field whose type no Go type has, which the type
-- table refuses (`Tests/Rejection.lean`).
#guard (fromExternal go_typedecl "type A struct { *B }" : STypeDecl) =
  .defn "A" (.strct [("", Go.Surface.notEmbeddable)])
#guard (fromExternal go_typedecl "type A struct { p.B; x int }" : STypeDecl) =
  .defn "A" (.strct [("", Go.Surface.notEmbeddable), ("x", .basic "int")])

/-! ### Refused struct forms -/

-- A field list of several names has no rule.
/-- error: Syntax error in input: some (expected '}') -/
#guard_msgs(error) in
#check (fromExternal go_typedecl "type A struct { a, b T }" : STypeDecl)

-- A separator is BETWEEN fields, never after the last, as between statements.
/-- error: Syntax error in input: some (expected '}') -/
#guard_msgs(error) in
#check (fromExternal go_typedecl "type A struct { x T; }" : STypeDecl)

/-! ## The package clause -/

#guard (fromExternal go_package "package fiat" : String) = "fiat"

/-- error: Type mismatch when filling in blank 'x': identifier 'a.b' contains '.', and its parts 'a . b' do not parse in this language -/
#guard_msgs(error) in
#check (fromExternal go_package "package a.b" : String)
