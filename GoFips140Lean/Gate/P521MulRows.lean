import GoFips140Lean.Go.KernelRfl
import GoFips140Lean.Compose.Seq
import GoFips140Lean.Phase1.NistecFiatProg
import GoFips140Lean.Gate.P521Rows

/-! # Row 1 of P-521's field multiply, through the evaluator

`p521Mul` (crypto/internal/fips140/nistec/fiat/p521_fiat64.go at go1.24.7)
lowers to 1510 statements: nine Montgomery rows and a final subtraction.
Checking the whole body in one `kernel_rfl` was refused on cost (NOTES, "The
P-521 field layer"). This file checks row 1 alone.

`p521MulRow1` is statements 142 to 305 of `p521MulFn`'s body, written out
(a `#guard` below compares it with the lowered body). It reads `x1` (`arg1[1]`),
the accumulator's ten words `x82`, `x84`, ..., `x98` and `x99`, and the nine
words of `arg2` through the pointer, and declares everything else it uses.

* `mulRow1_lit`: from a small state holding those reads as free `UInt64`
  variables, the run leaves in `x192`, `x194`, ..., `x208` and `x210` fiat's
  row, `p521MulRow` (GoFips140Lean/Phase1/P521Ref.lean).
* `mulRow1`: from ANY state in which the reads have those values and the
  row's names are unbound (any store, frames, heap and package variables),
  the run puts bindings in front of the environment and changes nothing
  else, and the bindings hold `montRow` at P-521 (`P521Rows.row_eq`). The
  step from the small state to any state is `Compose.straightLine_frame`.

Before the `kernel_rfl` a `#guard` runs the same equation on two concrete
operand sets, one with limbs near the top of the word and one with an
operand above p (`2^521`). -/

namespace Go.Gate.P521MulRows

open Go Go.Compose Go.Arith Go.Phase1.NistecFiat Go.Phase1.NistecFiat.Src
  Go.Phase1.P521Ref Go.Gate.P521Rows

/-! ## The statements of row 1 -/

/-- A local. -/
abbrev v (x : String) : GoExpr := .var x
/-- `uint64(p521Uint1(x))`, as lowered. -/
abbrev u1 (x : String) : GoExpr := .conv .uint64 (.conv .uint64 (.var x))
/-- `uint64(n)`. -/
abbrev c64 (n : Nat) : GoExpr := .conv .uint64 (.lit n)
/-- `arg2[k]`, as lowered: `(*arg2)[k]`. -/
abbrev a2 (k : Nat) : GoExpr := .load (.idx (.deref (.var "arg2")) (.lit k))
/-- `var x uint64`. -/
abbrev decl (x : String) : GoStmt := .varDecl x .uint64

/-- Row 1 of `p521Mul`: statements 142 to 305 of its lowered body, from
    `var x100 uint64` to `x210 := ...`. -/
def p521MulRow1 : List GoStmt := [
  decl "x100",
  decl "x101",
  .tuple [(some (.var "x101")), (some (.var "x100"))] .mul64 [(v "x1"), (a2 8)],
  decl "x102",
  decl "x103",
  .tuple [(some (.var "x103")), (some (.var "x102"))] .mul64 [(v "x1"), (a2 7)],
  decl "x104",
  decl "x105",
  .tuple [(some (.var "x105")), (some (.var "x104"))] .mul64 [(v "x1"), (a2 6)],
  decl "x106",
  decl "x107",
  .tuple [(some (.var "x107")), (some (.var "x106"))] .mul64 [(v "x1"), (a2 5)],
  decl "x108",
  decl "x109",
  .tuple [(some (.var "x109")), (some (.var "x108"))] .mul64 [(v "x1"), (a2 4)],
  decl "x110",
  decl "x111",
  .tuple [(some (.var "x111")), (some (.var "x110"))] .mul64 [(v "x1"), (a2 3)],
  decl "x112",
  decl "x113",
  .tuple [(some (.var "x113")), (some (.var "x112"))] .mul64 [(v "x1"), (a2 2)],
  decl "x114",
  decl "x115",
  .tuple [(some (.var "x115")), (some (.var "x114"))] .mul64 [(v "x1"), (a2 1)],
  decl "x116",
  decl "x117",
  .tuple [(some (.var "x117")), (some (.var "x116"))] .mul64 [(v "x1"), (a2 0)],
  decl "x118",
  decl "x119",
  .tuple [(some (.var "x118")), (some (.var "x119"))] .add64 [(v "x117"), (v "x114"), (c64 0)],
  decl "x120",
  decl "x121",
  .tuple [(some (.var "x120")), (some (.var "x121"))] .add64 [(v "x115"), (v "x112"), (u1 "x119")],
  decl "x122",
  decl "x123",
  .tuple [(some (.var "x122")), (some (.var "x123"))] .add64 [(v "x113"), (v "x110"), (u1 "x121")],
  decl "x124",
  decl "x125",
  .tuple [(some (.var "x124")), (some (.var "x125"))] .add64 [(v "x111"), (v "x108"), (u1 "x123")],
  decl "x126",
  decl "x127",
  .tuple [(some (.var "x126")), (some (.var "x127"))] .add64 [(v "x109"), (v "x106"), (u1 "x125")],
  decl "x128",
  decl "x129",
  .tuple [(some (.var "x128")), (some (.var "x129"))] .add64 [(v "x107"), (v "x104"), (u1 "x127")],
  decl "x130",
  decl "x131",
  .tuple [(some (.var "x130")), (some (.var "x131"))] .add64 [(v "x105"), (v "x102"), (u1 "x129")],
  decl "x132",
  decl "x133",
  .tuple [(some (.var "x132")), (some (.var "x133"))] .add64 [(v "x103"), (v "x100"), (u1 "x131")],
  .define "x134" (.bin .add (u1 "x133") (v "x101")),
  decl "x135",
  decl "x136",
  .tuple [(some (.var "x135")), (some (.var "x136"))] .add64 [(v "x82"), (v "x116"), (c64 0)],
  decl "x137",
  decl "x138",
  .tuple [(some (.var "x137")), (some (.var "x138"))] .add64 [(v "x84"), (v "x118"), (u1 "x136")],
  decl "x139",
  decl "x140",
  .tuple [(some (.var "x139")), (some (.var "x140"))] .add64 [(v "x86"), (v "x120"), (u1 "x138")],
  decl "x141",
  decl "x142",
  .tuple [(some (.var "x141")), (some (.var "x142"))] .add64 [(v "x88"), (v "x122"), (u1 "x140")],
  decl "x143",
  decl "x144",
  .tuple [(some (.var "x143")), (some (.var "x144"))] .add64 [(v "x90"), (v "x124"), (u1 "x142")],
  decl "x145",
  decl "x146",
  .tuple [(some (.var "x145")), (some (.var "x146"))] .add64 [(v "x92"), (v "x126"), (u1 "x144")],
  decl "x147",
  decl "x148",
  .tuple [(some (.var "x147")), (some (.var "x148"))] .add64 [(v "x94"), (v "x128"), (u1 "x146")],
  decl "x149",
  decl "x150",
  .tuple [(some (.var "x149")), (some (.var "x150"))] .add64 [(v "x96"), (v "x130"), (u1 "x148")],
  decl "x151",
  decl "x152",
  .tuple [(some (.var "x151")), (some (.var "x152"))] .add64 [(v "x98"), (v "x132"), (u1 "x150")],
  decl "x153",
  decl "x154",
  .tuple [(some (.var "x153")), (some (.var "x154"))] .add64 [(u1 "x99"), (v "x134"), (u1 "x152")],
  decl "x155",
  decl "x156",
  .tuple [(some (.var "x156")), (some (.var "x155"))] .mul64 [(v "x135"), (.lit 511)],
  decl "x157",
  decl "x158",
  .tuple [(some (.var "x158")), (some (.var "x157"))] .mul64 [(v "x135"), (.lit 18446744073709551615)],
  decl "x159",
  decl "x160",
  .tuple [(some (.var "x160")), (some (.var "x159"))] .mul64 [(v "x135"), (.lit 18446744073709551615)],
  decl "x161",
  decl "x162",
  .tuple [(some (.var "x162")), (some (.var "x161"))] .mul64 [(v "x135"), (.lit 18446744073709551615)],
  decl "x163",
  decl "x164",
  .tuple [(some (.var "x164")), (some (.var "x163"))] .mul64 [(v "x135"), (.lit 18446744073709551615)],
  decl "x165",
  decl "x166",
  .tuple [(some (.var "x166")), (some (.var "x165"))] .mul64 [(v "x135"), (.lit 18446744073709551615)],
  decl "x167",
  decl "x168",
  .tuple [(some (.var "x168")), (some (.var "x167"))] .mul64 [(v "x135"), (.lit 18446744073709551615)],
  decl "x169",
  decl "x170",
  .tuple [(some (.var "x170")), (some (.var "x169"))] .mul64 [(v "x135"), (.lit 18446744073709551615)],
  decl "x171",
  decl "x172",
  .tuple [(some (.var "x172")), (some (.var "x171"))] .mul64 [(v "x135"), (.lit 18446744073709551615)],
  decl "x173",
  decl "x174",
  .tuple [(some (.var "x173")), (some (.var "x174"))] .add64 [(v "x172"), (v "x169"), (c64 0)],
  decl "x175",
  decl "x176",
  .tuple [(some (.var "x175")), (some (.var "x176"))] .add64 [(v "x170"), (v "x167"), (u1 "x174")],
  decl "x177",
  decl "x178",
  .tuple [(some (.var "x177")), (some (.var "x178"))] .add64 [(v "x168"), (v "x165"), (u1 "x176")],
  decl "x179",
  decl "x180",
  .tuple [(some (.var "x179")), (some (.var "x180"))] .add64 [(v "x166"), (v "x163"), (u1 "x178")],
  decl "x181",
  decl "x182",
  .tuple [(some (.var "x181")), (some (.var "x182"))] .add64 [(v "x164"), (v "x161"), (u1 "x180")],
  decl "x183",
  decl "x184",
  .tuple [(some (.var "x183")), (some (.var "x184"))] .add64 [(v "x162"), (v "x159"), (u1 "x182")],
  decl "x185",
  decl "x186",
  .tuple [(some (.var "x185")), (some (.var "x186"))] .add64 [(v "x160"), (v "x157"), (u1 "x184")],
  decl "x187",
  decl "x188",
  .tuple [(some (.var "x187")), (some (.var "x188"))] .add64 [(v "x158"), (v "x155"), (u1 "x186")],
  .define "x189" (.bin .add (u1 "x188") (v "x156")),
  decl "x191",
  .tuple [none, (some (.var "x191"))] .add64 [(v "x135"), (v "x171"), (c64 0)],
  decl "x192",
  decl "x193",
  .tuple [(some (.var "x192")), (some (.var "x193"))] .add64 [(v "x137"), (v "x173"), (u1 "x191")],
  decl "x194",
  decl "x195",
  .tuple [(some (.var "x194")), (some (.var "x195"))] .add64 [(v "x139"), (v "x175"), (u1 "x193")],
  decl "x196",
  decl "x197",
  .tuple [(some (.var "x196")), (some (.var "x197"))] .add64 [(v "x141"), (v "x177"), (u1 "x195")],
  decl "x198",
  decl "x199",
  .tuple [(some (.var "x198")), (some (.var "x199"))] .add64 [(v "x143"), (v "x179"), (u1 "x197")],
  decl "x200",
  decl "x201",
  .tuple [(some (.var "x200")), (some (.var "x201"))] .add64 [(v "x145"), (v "x181"), (u1 "x199")],
  decl "x202",
  decl "x203",
  .tuple [(some (.var "x202")), (some (.var "x203"))] .add64 [(v "x147"), (v "x183"), (u1 "x201")],
  decl "x204",
  decl "x205",
  .tuple [(some (.var "x204")), (some (.var "x205"))] .add64 [(v "x149"), (v "x185"), (u1 "x203")],
  decl "x206",
  decl "x207",
  .tuple [(some (.var "x206")), (some (.var "x207"))] .add64 [(v "x151"), (v "x187"), (u1 "x205")],
  decl "x208",
  decl "x209",
  .tuple [(some (.var "x208")), (some (.var "x209"))] .add64 [(v "x153"), (v "x189"), (u1 "x207")],
  .define "x210" (.bin .add (u1 "x209") (u1 "x154"))
]

-- `p521MulRow1` is the slice of the lowered body it claims to be.
#guard p521MulRow1 == (p521MulFn.body.drop 142).take 164
#guard p521MulRow1.length == 164
#guard straightLine p521MulRow1

/-! ## Reads, names and result -/

/-- What row 1 reads from outside. -/
def row1ReadExprs : List GoExpr :=
  [v "x1", v "x82", v "x84", v "x86", v "x88", v "x90", v "x92", v "x94", v "x96", v "x98", v "x99",
   a2 0, a2 1, a2 2, a2 3, a2 4, a2 5, a2 6, a2 7, a2 8]

/-- Each read with its value: `arg1[1]`, the accumulator and the limbs of
    `arg2`. -/
def row1Reads (a1 : UInt64) (acc : Acc 9) (b : Vector UInt64 9) : List (GoExpr × GoValue) :=
  [(v "x1", .u64 a1),
   (v "x82", .u64 acc.lo[0]), (v "x84", .u64 acc.lo[1]), (v "x86", .u64 acc.lo[2]),
   (v "x88", .u64 acc.lo[3]), (v "x90", .u64 acc.lo[4]), (v "x92", .u64 acc.lo[5]),
   (v "x94", .u64 acc.lo[6]), (v "x96", .u64 acc.lo[7]), (v "x98", .u64 acc.lo[8]),
   (v "x99", .u64 acc.hi),
   (a2 0, .u64 b[0]), (a2 1, .u64 b[1]), (a2 2, .u64 b[2]), (a2 3, .u64 b[3]),
   (a2 4, .u64 b[4]), (a2 5, .u64 b[5]), (a2 6, .u64 b[6]), (a2 7, .u64 b[7]),
   (a2 8, .u64 b[8])]

theorem row1Reads_fst (a1 : UInt64) (acc : Acc 9) (b : Vector UInt64 9) :
    (row1Reads a1 acc b).map Prod.fst = row1ReadExprs := rfl

/-- The names row 1 declares. -/
def row1Decls : List String := declNames p521MulRow1

#guard row1Decls.length == 110
#guard blockOver row1ReadExprs row1Decls p521MulRow1

/-- A `uint64` local's value. -/
def u64At (env : List (String × GoValue)) (x : String) : Option UInt64 :=
  match env.lookup x with
  | some (.u64 w) => some w
  | _ => none

/-- The accumulator row 1 leaves: `x192`, `x194`, ..., `x208`, and `x210`. -/
def row1Out (env : List (String × GoValue)) : Option (Acc 9) := do
  let l0 ← u64At env "x192"
  let l1 ← u64At env "x194"
  let l2 ← u64At env "x196"
  let l3 ← u64At env "x198"
  let l4 ← u64At env "x200"
  let l5 ← u64At env "x202"
  let l6 ← u64At env "x204"
  let l7 ← u64At env "x206"
  let l8 ← u64At env "x208"
  let h ← u64At env "x210"
  some ⟨#v[l0, l1, l2, l3, l4, l5, l6, l7, l8], h⟩

/-- The accumulator after a run that fell through. -/
def runOut : Except GoPanic (State × Flow) → Option (Acc 9)
  | .ok (σ, .fallthrough) => row1Out σ.env
  | _ => none

/-! ## The small state -/

/-- The locals row 1 reads, and `arg2` pointing at frame 0's `b`. -/
def row1Env (a1 : UInt64) (acc : Acc 9) : List (String × GoValue) :=
  [("x1", .u64 a1),
   ("x82", .u64 acc.lo[0]), ("x84", .u64 acc.lo[1]), ("x86", .u64 acc.lo[2]),
   ("x88", .u64 acc.lo[3]), ("x90", .u64 acc.lo[4]), ("x92", .u64 acc.lo[5]),
   ("x94", .u64 acc.lo[6]), ("x96", .u64 acc.lo[7]), ("x98", .u64 acc.lo[8]),
   ("x99", .u64 acc.hi), ("arg2", .ptr ⟨0, "b", []⟩)]

/-- The names `row1Env` binds. -/
def row1EnvKeys : List String :=
  ["x1", "x82", "x84", "x86", "x88", "x90", "x92", "x94", "x96", "x98", "x99", "arg2"]

/-- A state at call depth 1 whose only frame holds `arg2`'s limbs. -/
def row1State (a1 : UInt64) (acc : Acc 9) (b : Vector UInt64 9) : State :=
  { env := row1Env a1 acc, store := { arrays := fun _ => #[] },
    frames := [[("b", .arr [.u64 b[0], .u64 b[1], .u64 b[2], .u64 b[3], .u64 b[4],
      .u64 b[5], .u64 b[6], .u64 b[7], .u64 b[8]])]] }

/-- Concrete operands: `g2` with limbs near the top of the word, `g3 = 2^521`,
    above p. -/
private def g2 : Vector UInt64 9 := #v[0xfffffffffffffff0, 0xffffffff00000001, 0x123456789abcdef0, 0xffffffffffffffff, 0x8000000000000000, 0xfedcba9876543210, 0xffffffffffffffff, 0x0123456789abcdef, 0x1fe]
private def g3 : Vector UInt64 9 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0x200]

private def accList (a : Acc 9) : List UInt64 := a.lo.toList ++ [a.hi]

-- The accumulator after row 0 of `g2 * g3`, then row 1 with `g2[1]` and `g3`;
-- and the same for `g3 * g2`.
#guard (runOut (evalStmtList (row1State g2[1] (p521MulRow0 g2 g3) g3) p521MulRow1)).map accList ==
  some (accList (p521MulRow (p521MulRow0 g2 g3) g2[1] g3))
#guard (runOut (evalStmtList (row1State g3[1] (p521MulRow0 g3 g2) g2) p521MulRow1)).map accList ==
  some (accList (p521MulRow (p521MulRow0 g3 g2) g3[1] g2))
-- An accumulator of all ones (top of the word in every word, `hi` too).
#guard (runOut (evalStmtList (row1State g2[1] ⟨Vector.replicate 9 0xffffffffffffffff, 0xffffffffffffffff⟩ g2) p521MulRow1)).map accList ==
  some (accList (p521MulRow ⟨Vector.replicate 9 0xffffffffffffffff, 0xffffffffffffffff⟩ g2[1] g2))

/-! ## Row 1 from the small state -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
kernel_rfl mulRow1_lit : ∀ a1 l0 l1 l2 l3 l4 l5 l6 l7 l8 h b0 b1 b2 b3 b4 b5 b6 b7 b8 : UInt64,
    runOut (evalStmtList (row1State a1 ⟨#v[l0, l1, l2, l3, l4, l5, l6, l7, l8], h⟩
        #v[b0, b1, b2, b3, b4, b5, b6, b7, b8]) p521MulRow1)
      = some (p521MulRow ⟨#v[l0, l1, l2, l3, l4, l5, l6, l7, l8], h⟩ a1
          #v[b0, b1, b2, b3, b4, b5, b6, b7, b8])

/-! ## Row 1 from any state -/

theorem row1_blockOver : blockOver row1ReadExprs row1Decls p521MulRow1 = true := by
  decide +kernel

#guard row1Decls.all (fun x => !row1EnvKeys.contains x)

theorem row1Decls_fresh_small : ∀ x ∈ row1Decls, x ∉ row1EnvKeys := by
  decide +kernel

#guard ["x192", "x194", "x196", "x198", "x200", "x202", "x204", "x206", "x208", "x210"].all
  row1Decls.contains

theorem row1Out_names : ∀ x ∈ ["x192", "x194", "x196", "x198", "x200", "x202", "x204", "x206",
    "x208", "x210"], x ∈ row1Decls := by
  decide +kernel

/-- The result read in front of an environment that binds none of its names
    is the result read in the bindings alone. -/
theorem row1Out_append (ext env : List (String × GoValue))
    (h : ∀ x ∈ row1Decls, env.lookup x = none) : row1Out (ext ++ env) = row1Out ext := by
  have hn := fun x hx => lookup_append_of_none_right ext env x (h x (row1Out_names x hx))
  simp only [row1Out, u64At, hn "x192" (by simp), hn "x194" (by simp), hn "x196" (by simp),
    hn "x198" (by simp), hn "x200" (by simp), hn "x202" (by simp), hn "x204" (by simp),
    hn "x206" (by simp), hn "x208" (by simp), hn "x210" (by simp)]

-- The names the reads go through are not row 1's: the `decide +kernel`
-- steps inside `row1State_reads` below check this for each one.
#guard ["x1", "x82", "x84", "x86", "x88", "x90", "x92", "x94", "x96", "x98", "x99", "arg2"].all
  (fun x => !row1Decls.contains x)

/-- The small state has the reads of `row1Reads`, whatever bindings of row 1's
    names stand in front. -/
theorem row1State_reads (a1 : UInt64) (acc : Acc 9) (b : Vector UInt64 9)
    (ext : List (String × GoValue)) (hext : KeysIn row1Decls ext) :
    ∀ p ∈ row1Reads a1 acc b, evalExpr (extEnv (row1State a1 acc b) ext) p.1 = some p.2 := by
  have hn : ∀ x, x ∉ row1Decls → ext.lookup x = none := fun x hx => lookup_none_of_keysIn hext hx
  have hp : ∀ q : Ptr, (row1State a1 acc b).env.lookup "arg2" = some (.ptr q) →
      q.frame = (row1State a1 acc b).frames.length → ext.lookup q.var = none := by
    intro q hq hf
    simp only [row1State, row1Env, List.lookup] at hq
    simp at hq
    subst hq
    simp [row1State] at hf
  intro p hp'
  simp only [row1Reads, List.mem_cons, List.mem_nil_iff, or_false] at hp'
  rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (rw [evalExpr_var_extEnv _ _ _ (hn _ (by decide +kernel))]
       simp [row1State, row1Env, evalExpr, List.lookup])
    | (rw [evalExpr_load_extEnv _ _ _ _ (hn _ (by decide +kernel)) hp]
       simp [row1State, row1Env, evalExpr, resolvePlace, natOperand, litLike, Loc.push, readLoc,
         readPtr, frameEnv, List.lookup, readPath, nth?])

/-- **Row 1 of `p521Mul` from any state.** From a state `st` in which `x1`
    holds `a1`, `x82`, ..., `x98`, `x99` hold the accumulator `acc`, the words
    read through `arg2` are `b` (whatever bindings of row 1's names stand in
    front), and none of row 1's names is bound, row 1 falls through having
    put bindings `ext` of its own names in front of `st`'s environment and
    changed nothing else; the accumulator they leave is `montRow` at P-521.
    The store, the frames, the heap and the package variables of `st` are
    arbitrary. -/
theorem mulRow1 (st : State) (calls : Calls) (a1 : UInt64) (acc : Acc 9) (b : Vector UInt64 9)
    (hfresh : ∀ x ∈ row1Decls, st.env.lookup x = none)
    (hR : ∀ ext, KeysIn row1Decls ext → ∀ p ∈ row1Reads a1 acc b,
      evalExpr (extEnv st ext) p.1 = some p.2) :
    ∃ ext, KeysIn row1Decls ext ∧
      evalStmtList st p521MulRow1 calls = .ok (extEnv st ext, .fallthrough) ∧
      row1Out ext = some (montRow Curves.p521.p Curves.p521.m' acc a1 b) := by
  obtain ⟨lo, hi⟩ := acc
  have hlit := mulRow1_lit a1 lo[0] lo[1] lo[2] lo[3] lo[4] lo[5] lo[6] lo[7] lo[8] hi
    b[0] b[1] b[2] b[3] b[4] b[5] b[6] b[7] b[8]
  rw [← vec9_eta lo, ← vec9_eta b] at hlit
  have h0 : ∀ x ∈ row1Decls, (row1State a1 ⟨lo, hi⟩ b).env.lookup x = none := fun x hx =>
    lookup_eq_none_of_not_mem (row1Decls_fresh_small x hx)
  have hRR : ∀ ext, KeysIn row1Decls ext → ∀ r ∈ row1ReadExprs,
      evalExpr (extEnv (row1State a1 ⟨lo, hi⟩ b) ext) r = evalExpr (extEnv st ext) r := by
    intro ext hk r hr
    rw [← row1Reads_fst a1 ⟨lo, hi⟩ b] at hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    rw [row1State_reads a1 ⟨lo, hi⟩ b ext hk p hp, hR ext hk p hp]
  cases hrun : evalStmtList (row1State a1 ⟨lo, hi⟩ b) p521MulRow1 Calls.none with
  | error e => rw [hrun] at hlit; simp [runOut] at hlit
  | ok r =>
    obtain ⟨σ, fl⟩ := r
    obtain ⟨ext, hk, hσ, hfl, hst⟩ := straightLine_frame row1ReadExprs row1Decls p521MulRow1
      row1_blockOver _ st Calls.none calls h0 hfresh hRR hrun
    subst hσ hfl
    rw [hrun] at hlit
    simp only [runOut, extEnv, row1Out_append ext _ h0] at hlit
    exact ⟨ext, hk, hst, hlit.trans (congrArg some (row_eq _ _ _))⟩

end Go.Gate.P521MulRows
