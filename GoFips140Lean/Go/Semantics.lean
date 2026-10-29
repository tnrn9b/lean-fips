/-
  Go/Semantics.lean — the meaning of the Go fragment's expressions.

  `evalExpr` is PARTIAL BY DESIGN, but it is a total Lean function returning
  `Option GoValue`. `none` always means one definite thing: the expression is
  outside the fragment, or it is ill-typed under the fragment's typing rule. It
  never means "not implemented yet" — every `GoExpr` constructor is handled
  below, and every one of them has at least one `none` case that is a decision
  rather than an omission.

  The Go-to-Lean correspondence for the operators and conversions themselves
  lives in Go/Prelude.lean, which is the trusted surface. THIS FILE ADDS NO NEW
  CORRESPONDENCE: `convVal` below is exactly Prelude's eight conversions plus
  the five identity conversions, and the per-width operator records name only
  the Lean operators that Prelude's assumptions (A2) and (A3) already cover.

  The three decisions that are genuinely this file's own are documented at the
  point they are made:
    * how an untyped constant acquires a type — `litLike`, and the `.bin` case
      of `evalExpr`;
    * what a shift does at or beyond the operand width, and what a negative
      count does — `shlVal`, `shrVal`, `countOf`;
    * when a binary operator's operands are compatible — `binVal`.
-/
import GoFips140Lean.Go.Prelude
import GoFips140Lean.Go.Syntax
import GoFips140Lean.Go.Value

namespace Go

/-! ## Per-width operator records

  The fragment has five integer types. Rather than repeat thirteen operator
  rules five times, the width-specific Lean operators are bundled once per
  width and the rules are written once against the bundle. A reviewer checking
  this file against the Go spec reads the five records below to see which Lean
  operator models which Go operator at which width, and then reads `binVal`
  once.

  Every operator named here is covered by Prelude's (A2) — signed overflow
  wraps two's-complement, matching Lean's `IntN` — so nothing new is being
  assumed. Shifts are deliberately NOT in this record; they do not agree with
  Lean's and are handled separately below. -/

/-- The width-specific operations the non-shift operators need. `lt` is
    `Bool`-valued so the comparison rules can be written without a `Decidable`
    detour; it is the signed order on `IntN` and the unsigned order on
    `UIntN`, which is what Go's `<` means at each type. -/
structure IntOps (α : Type) where
  xor : α → α → α
  and : α → α → α
  or  : α → α → α
  not : α → α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  lt  : α → α → Bool
  eq  : α → α → Bool

/-- Go `uint8` / `byte`. -/
def u8Ops : IntOps UInt8 :=
  { xor := (· ^^^ ·), and := (· &&& ·), or := (· ||| ·), not := (~~~ ·)
  , add := (· + ·), sub := (· - ·), mul := (· * ·)
  , lt := fun a b => decide (a < b), eq := (· == ·) }

/-- Go `uint32`. -/
def u32Ops : IntOps UInt32 :=
  { xor := (· ^^^ ·), and := (· &&& ·), or := (· ||| ·), not := (~~~ ·)
  , add := (· + ·), sub := (· - ·), mul := (· * ·)
  , lt := fun a b => decide (a < b), eq := (· == ·) }

/-- Go `uint64`. -/
def u64Ops : IntOps UInt64 :=
  { xor := (· ^^^ ·), and := (· &&& ·), or := (· ||| ·), not := (~~~ ·)
  , add := (· + ·), sub := (· - ·), mul := (· * ·)
  , lt := fun a b => decide (a < b), eq := (· == ·) }

/-- Go `int32`. -/
def i32Ops : IntOps Int32 :=
  { xor := (· ^^^ ·), and := (· &&& ·), or := (· ||| ·), not := (~~~ ·)
  , add := (· + ·), sub := (· - ·), mul := (· * ·)
  , lt := fun a b => decide (a < b), eq := (· == ·) }

/-- Go `int64`, and Go `int` on a 64-bit target (Prelude assumption A1). -/
def i64Ops : IntOps Int64 :=
  { xor := (· ^^^ ·), and := (· &&& ·), or := (· ||| ·), not := (~~~ ·)
  , add := (· + ·), sub := (· - ·), mul := (· * ·)
  , lt := fun a b => decide (a < b), eq := (· == ·) }

/-! ## Untyped constants

  `GoExpr.lit` carries a bare `Nat` and no type, mirroring Go's untyped
  constants. The fragment's typing rule is that every expression's type comes
  from its leaves and declared types: THERE IS NO INFERENCE AND NO DEFAULTING.
  Go itself defaults an untyped integer constant to `int` when nothing else
  fixes it; the fragment deliberately does not, because defaulting would let a
  transliteration silently acquire a 64-bit type where the Go source had a
  32-bit one.

  ### The literal-coercion rule

  A `.lit n` has a type only when a SIBLING OR PARENT IN THE SAME NODE supplies
  one. Concretely, exactly four positions give a literal a type:

  1. `conv t (.lit n)` — the conversion's target type `t`.
  2. `bin op l r` where exactly one of `l`, `r` is syntactically `.lit n` —
     the other operand's type, after that operand has itself evaluated.
  3. `min2 a b` where exactly one of `a`, `b` is syntactically `.lit n` — as
     for `bin`.
  4. A shift count or an index, where the literal is used as a `Nat` and needs
     no Go type at all (see `natOperand`).

  Everywhere else a `.lit` is `none`. In particular:

  * `evalExpr st (.lit 1) = none` — a bare literal has no type.
  * `bin .add (.lit 1) (.lit 1) = none` — neither operand can type the other.
    This is Review Focus item 3, and it falls out of rule 2 rather than needing
    a special case: the rule evaluates the non-literal operand first, and for
    two literals that operand is itself a literal, which is `none`.
  * `bnot (.lit 1)` and `neg (.lit 1)` are `none` — a unary operator has no
     sibling to take a type from. A negative constant of type `int32` is
     written `neg (conv .int32 (lit 1))`, not `conv .int32 (neg (lit 1))`.
  * The rule is SYNTACTIC and does not nest: in `bin .add (.var "x")
    (.bin .mul (.lit 2) (.lit 3))` the right operand is not a `.lit`, so no
    type flows into it and the whole expression is `none`. Constant folding
    over untyped constants is outside the fragment; the Go source this
    development embeds writes such subexpressions with an explicit conversion.

  A literal is also REJECTED when it is not representable in the type it is
  being given — `coerceLit 300` against a `uint8` is `none` — which is what
  Go's compiler does with `var x uint8 = 300`. -/

/-- Give the untyped constant `n` the type of `model`, or `none` if `n` is not
    representable there. The `ofNat` functions below all reduce modulo the
    width, so each is guarded by the exact representability bound; nothing is
    silently truncated. -/
def coerceLit (n : Nat) : GoValue → Option GoValue
  | .u8  _ => if n < 2 ^ 8  then some (.u8  (UInt8.ofNat n))  else none
  | .u32 _ => if n < 2 ^ 32 then some (.u32 (UInt32.ofNat n)) else none
  | .u64 _ => if n < 2 ^ 64 then some (.u64 (UInt64.ofNat n)) else none
  | .i32 _ => if n < 2 ^ 31 then some (.i32 (Int32.ofNat n))  else none
  | .i64 _ => if n < 2 ^ 63 then some (.i64 (Int64.ofNat n))  else none
  -- Go has no conversion from an integer constant to a slice or a bool.
  | .sl _ => none
  | .bool _ => none

/-- Give the untyped constant `n` the Go type `t`, as `conv t (.lit n)` does.
    `byte` and `uint8` are the same type, and `int` is `int64` on a 64-bit
    target (Prelude assumption A1). -/
def coerceLitToType (t : GoType) (n : Nat) : Option GoValue :=
  match t with
  | .byte | .uint8 => coerceLit n (.u8 0)
  | .uint32 => coerceLit n (.u32 0)
  | .uint64 => coerceLit n (.u64 0)
  | .int32 => coerceLit n (.i32 0)
  | .int64 | .int => coerceLit n (.i64 0)
  | .slice _ => none

/-! ## Shifts

  Go's shifts differ from Lean's `>>>` and `<<<` in two ways that matter, so
  this is the one place the fragment does NOT delegate to a Lean operator.

  ### Typing

  `x << n` and `x >> n` are the exception to the fragment's same-type rule for
  binary operators: the Go spec requires only that the count be an unsigned
  integer (or an untyped constant representable as one), and the result takes
  the type of the LEFT operand alone. So a count needs no Go type of its own
  and is read as a plain `Nat` by `natOperand`.

  ### Counts at or beyond the operand width

  The Go spec says: "There is no upper limit on the shift count. Shifts behave
  as if the left operand is shifted n times by 1." Taking that literally:

  * `x << n` for `n ≥ width` is 0, at every type, signed or unsigned.
  * `x >> n` for `n ≥ width`, x UNSIGNED, is 0 — shifting zeros in from the
    top eventually leaves nothing. This is Review Focus item 2, and it is the
    case Lean disagrees with: `(1 : UInt64) >>> 64` is 1 in Lean, because
    Lean's `UIntN.shiftRight` reduces the count modulo the width. Checked
    against the real toolchain: Go's `uint64(1) >> 64` is 0.
  * `x >> n` for `n ≥ width`, x SIGNED, SATURATES TO THE SIGN BIT, because
    Go's `>>` on a signed operand is an arithmetic shift (Prelude assumption
    A3) and an arithmetic shift replicates the sign bit. So the result is 0
    for a non-negative `x` and -1 (all ones) for a negative `x`. Lean
    disagrees here too, and in a more dangerous way: it reduces the count
    modulo the width, so `(-1 : Int64) >>> 64` is -1 by accident while
    `(1 : Int64) >>> 64` is 1 rather than 0.

  Below the width, Lean's operators agree with Go at every type in the
  fragment (Prelude A3), so they are used directly and the out-of-range case
  is split off by an explicit guard. The guard is on the count as a `Nat`
  BEFORE it is narrowed to the operand type, so the comparison cannot itself
  wrap.

  ### Negative counts

  Go requires the shift count to be unsigned; a signed count that is negative
  is a run-time panic ("negative shift amount"). A `GoExpr.lit` cannot be
  negative, but `GoExpr.neg` can produce a negative value, so the case is
  reachable in principle. THE FRAGMENT MODELS IT AS `none`, not as a panic
  value: `evalExpr` has no panic channel — it returns `Option GoValue` — and
  conflating "panics at run time" with "ill-typed" would be worse than
  refusing the expression outright, because a caller that sees `some` is
  entitled to assume the Go program ran to completion with that value. Making
  it `none` means any theorem proved over `evalExpr` is silent about programs
  with a negative shift count rather than wrong about them. The Go source this
  development embeds has only non-negative literal counts, so the case never
  arises in practice.

  The same reasoning covers an out-of-bounds index and a non-slice `len`:
  `none`, not a fabricated value. -/

/-- The shift count as a `Nat`, or `none` if it is not a usable Go shift
    count. A count is usable when it is a non-negative integer: an untyped
    constant, or an unsigned value, or a signed value that is `≥ 0`. A
    negative signed count is `none` — see the note above. -/
def countOf : GoValue → Option Nat
  | .u8 v => some v.toNat
  | .u32 v => some v.toNat
  | .u64 v => some v.toNat
  | .i32 v => if v.toInt < 0 then none else some v.toInt.toNat
  | .i64 v => if v.toInt < 0 then none else some v.toInt.toNat
  | .sl _ => none
  | .bool _ => none

/-- Go `x << k`. The result has the type of `x`; a count at or beyond the
    operand's width gives zero at every type. -/
def shlVal (x : GoValue) (k : Nat) : Option GoValue :=
  match x with
  | .u8 v  => some (.u8  (if k ≥ 8  then 0 else v <<< UInt8.ofNat k))
  | .u32 v => some (.u32 (if k ≥ 32 then 0 else v <<< UInt32.ofNat k))
  | .u64 v => some (.u64 (if k ≥ 64 then 0 else v <<< UInt64.ofNat k))
  | .i32 v => some (.i32 (if k ≥ 32 then 0 else v <<< Int32.ofNat k))
  | .i64 v => some (.i64 (if k ≥ 64 then 0 else v <<< Int64.ofNat k))
  -- Go has no shift on slices or bools.
  | .sl _ => none
  | .bool _ => none

/-- Go `x >> k`. Logical on an unsigned `x`, arithmetic on a signed one
    (Prelude A3). A count at or beyond the operand's width gives zero for an
    unsigned `x`, and saturates to the sign bit for a signed one: `0` when `v`
    is non-negative, `-1` when it is negative. -/
def shrVal (x : GoValue) (k : Nat) : Option GoValue :=
  match x with
  | .u8 v  => some (.u8  (if k ≥ 8  then 0 else v >>> UInt8.ofNat k))
  | .u32 v => some (.u32 (if k ≥ 32 then 0 else v >>> UInt32.ofNat k))
  | .u64 v => some (.u64 (if k ≥ 64 then 0 else v >>> UInt64.ofNat k))
  | .i32 v =>
      some (.i32 (if k ≥ 32 then (if v.toInt < 0 then -1 else 0)
                  else v >>> Int32.ofNat k))
  | .i64 v =>
      some (.i64 (if k ≥ 64 then (if v.toInt < 0 then -1 else 0)
                  else v >>> Int64.ofNat k))
  | .sl _ => none
  | .bool _ => none

/-! ## Conversions

  `convVal` is EXACTLY Prelude's eight conversion rules plus the five identity
  conversions `T(x)` where `x` already has type `T`. Every other
  source/target pair is `none`: the fragment admits only the conversions
  Prelude has pinned against the real toolchain, so an embedding that needs a
  new one must extend the trusted surface in Prelude.lean rather than acquire
  it by accident here. -/

/-- Go `t(v)`. `none` for any pair Prelude does not define. -/
def convVal (t : GoType) (v : GoValue) : Option GoValue :=
  match t, v with
  -- identities: byte/uint8 are one type, int/int64 are one type on a 64-bit
  -- target (Prelude A1)
  | .byte, .u8 x | .uint8, .u8 x => some (.u8 x)
  | .uint32, .u32 x => some (.u32 x)
  | .uint64, .u64 x => some (.u64 x)
  | .int32, .i32 x => some (.i32 x)
  | .int64, .i64 x | .int, .i64 x => some (.i64 x)
  -- Prelude's eight rules, each named for the Go conversion it models
  | .uint32, .u8 x => some (.u32 (u8_to_u32 x))
  | .uint32, .i32 x => some (.u32 (i32_to_u32 x))
  | .uint64, .u32 x => some (.u64 (u32_to_u64 x))
  | .int64, .u32 x | .int, .u32 x => some (.i64 (u32_to_int x))
  | .int64, .u64 x | .int, .u64 x => some (.i64 (u64_to_int x))
  | .int32, .i64 x => some (.i32 (int_to_i32 x))
  | .int64, .i32 x | .int, .i32 x => some (.i64 (i32_to_int x))
  | .byte, .i64 x | .uint8, .i64 x => some (.u8 (int_to_byte x))
  -- everything else is outside the trusted surface
  | _, _ => none

/-! ## Unary operators -/

/-- Go `^x`, unary bitwise NOT. Note Go spells this `^`, not `~`; the binary
    `^` is xor. `none` on a bare literal: a unary operator has no sibling to
    take a type from, so an untyped constant stays untyped. -/
def bnotVal : GoValue → Option GoValue
  | .u8 v => some (.u8 (u8Ops.not v))
  | .u32 v => some (.u32 (u32Ops.not v))
  | .u64 v => some (.u64 (u64Ops.not v))
  | .i32 v => some (.i32 (i32Ops.not v))
  | .i64 v => some (.i64 (i64Ops.not v))
  | .sl _ => none
  | .bool _ => none

/-- Go `-x`, unary minus, which the spec defines as `0 - x` and which
    therefore wraps two's-complement at every width (Prelude A2). -/
def negVal : GoValue → Option GoValue
  | .u8 v => some (.u8 (u8Ops.sub 0 v))
  | .u32 v => some (.u32 (u32Ops.sub 0 v))
  | .u64 v => some (.u64 (u64Ops.sub 0 v))
  | .i32 v => some (.i32 (i32Ops.sub 0 v))
  | .i64 v => some (.i64 (i64Ops.sub 0 v))
  | .sl _ => none
  | .bool _ => none

/-! ## Binary operators

  ### Operand typing

  Both operands must carry the SAME `GoValue` constructor after literal
  coercion, else `none`. There is no implicit widening in Go and there is none
  here: `u32 + u64` is `none`, as `go build` rejects it. Shifts are the
  exception and are routed away before this rule applies.

  ### Result typing

  The arithmetic and bitwise operators (`xor and or andNot add sub mul`)
  return the operands' own type. The comparisons (`eq ne lt le gt ge`) return
  `GoValue.bool`, NOT a numeric: Go's comparisons yield an untyped boolean,
  and a Go program that wants an integer from one writes an explicit `if`.
  Returning a numeric here would let `(x < y) + 1` evaluate, which Go rejects.

  `andNot` is Go's `&^`: `x &^ y` clears the bits of `x` that are set in `y`,
  i.e. `x & ^y`. Only `eq` and `lt` are primitive; the other four comparisons
  are derived from them, so a reviewer checks two orders per width rather than
  six. Equality is also defined on bools and on slice headers; ordering is
  not, which matches Go (`<` is not defined on `bool` or on a slice). -/

/-- Apply `op` to two values of the same width, given that width's operator
    bundle. Shifts are not handled here; `binVal` routes them to `shlVal` and
    `shrVal` before reaching this point. -/
def applyIntOp {α : Type} (ops : IntOps α) (wrap : α → GoValue)
    (op : GoBinOp) (a b : α) : Option GoValue :=
  match op with
  | .xor => some (wrap (ops.xor a b))
  | .and => some (wrap (ops.and a b))
  | .or => some (wrap (ops.or a b))
  | .andNot => some (wrap (ops.and a (ops.not b)))
  | .add => some (wrap (ops.add a b))
  | .sub => some (wrap (ops.sub a b))
  | .mul => some (wrap (ops.mul a b))
  | .eq => some (.bool (ops.eq a b))
  | .ne => some (.bool (!ops.eq a b))
  | .lt => some (.bool (ops.lt a b))
  | .gt => some (.bool (ops.lt b a))
  | .le => some (.bool (!ops.lt b a))
  | .ge => some (.bool (!ops.lt a b))
  -- unreachable from `binVal`, which routes shifts away first; `none` rather
  -- than a fabricated value keeps this function honest in isolation
  | .shl | .shr => none

/-- Go `l op r` on two already-evaluated, already-coerced values. -/
def binVal (op : GoBinOp) : GoValue → GoValue → Option GoValue
  | .u8 a, .u8 b => applyIntOp u8Ops .u8 op a b
  | .u32 a, .u32 b => applyIntOp u32Ops .u32 op a b
  | .u64 a, .u64 b => applyIntOp u64Ops .u64 op a b
  | .i32 a, .i32 b => applyIntOp i32Ops .i32 op a b
  | .i64 a, .i64 b => applyIntOp i64Ops .i64 op a b
  -- Go defines == and != on bools and on slice-to-nil only; slice headers are
  -- compared structurally here, which is stronger than Go allows and is used
  -- only by the fragment's own aliasing reasoning, never by embedded source.
  | .bool a, .bool b =>
      match op with
      | .eq => some (.bool (a == b))
      | .ne => some (.bool (a != b))
      | _ => none
  | .sl a, .sl b =>
      match op with
      | .eq => some (.bool (a == b))
      | .ne => some (.bool (a != b))
      | _ => none
  -- mismatched widths or kinds: Go has no implicit conversion, so this is a
  -- type error, not a widening
  | _, _ => none

/-! ## `min2`

  Go 1.21's builtin `min`, restricted to two arguments, which is how the
  embedded source uses it. Both arguments must have the same type, as for any
  other binary operator; the result is that type. -/

/-- Go `min(a, b)` on two already-coerced values of the same type. -/
def min2Val : GoValue → GoValue → Option GoValue
  | .u8 a, .u8 b => some (.u8 (if u8Ops.lt a b then a else b))
  | .u32 a, .u32 b => some (.u32 (if u32Ops.lt a b then a else b))
  | .u64 a, .u64 b => some (.u64 (if u64Ops.lt a b then a else b))
  | .i32 a, .i32 b => some (.i32 (if i32Ops.lt a b then a else b))
  | .i64 a, .i64 b => some (.i64 (if i64Ops.lt a b then a else b))
  -- Go's `min` is defined on ordered types only.
  | _, _ => none

/-! ## The evaluator -/

/-- Is this expression a bare untyped constant, and if so which one? Used to
    implement the literal-coercion rule syntactically: only a node that IS a
    `.lit` takes its type from a sibling. -/
def litLike : GoExpr → Option Nat
  | .lit n => some n
  | _ => none

/-- An expression used where Go needs a plain count rather than a typed value:
    a shift count or an index. An untyped constant is taken at face value,
    since neither position gives it a Go type; anything else must evaluate to
    a value `countOf` accepts, which refuses a negative one.

    An untyped constant is still bounded: Go requires a constant shift count
    to be representable by a value of type `uint`, so `1 << (1 << 100)` is a
    compile error rather than zero. The `< 2 ^ 64` guard below is that rule on
    a 64-bit target (Prelude A1). It never fires on an index, where the bound
    check refuses the same expression anyway.

    Takes the already-computed value of the non-literal case as `ev`, so that
    `evalExpr` stays singly recursive: the caller passes `evalExpr st e`,
    which is a structural subterm there. -/
def natOperand (e : GoExpr) (ev : Option GoValue) : Option Nat :=
  match litLike e with
  | some n => if n < 2 ^ 64 then some n else none
  | none => do countOf (← ev)

/-- Go expression evaluation. Total in Lean, partial as a model of Go:
    `none` means the expression is outside the fragment or ill-typed under the
    fragment's leaf-determined typing rule. Never means "unimplemented".

    The literal-coercion rule (see the note above `coerceLit`) is implemented
    in the `.bin` and `.min2` cases: when exactly one operand is syntactically
    a `.lit`, the other is evaluated first and its type is given to the
    literal. When both are literals, neither can type the other and the result
    is `none` — this is Review Focus item 3. -/
def evalExpr (st : State) : GoExpr → Option GoValue
  -- A bare untyped constant has no type, so it has no value. The fragment
  -- does not default to `int` the way Go does; see the note above `coerceLit`.
  | .lit _ => none
  | .var x => st.env.lookup x
  | .bnot e => do bnotVal (← evalExpr st e)
  | .neg e => do negVal (← evalExpr st e)
  | .conv t e =>
      -- A conversion's target type fixes a literal argument directly; that is
      -- the one place an untyped constant becomes typed without a sibling.
      match litLike e with
      | some n => coerceLitToType t n
      | none => do convVal t (← evalExpr st e)
  | .bin op l r =>
      match op with
      -- Shifts are the exception to same-type: the count carries no Go type of
      -- its own, the result takes the left operand's type, and the count is
      -- read as a Nat. A literal count therefore needs no coercion, and a
      -- literal LEFT operand is still untyped and still `none`.
      | .shl => do shlVal (← evalExpr st l) (← natOperand r (evalExpr st r))
      | .shr => do shrVal (← evalExpr st l) (← natOperand r (evalExpr st r))
      | _ =>
          match litLike l, litLike r with
          -- Review Focus 3: two untyped constants, neither can type the other.
          | some _, some _ => none
          | some n, none => do
              let rv ← evalExpr st r
              binVal op (← coerceLit n rv) rv
          | none, some n => do
              let lv ← evalExpr st l
              binVal op lv (← coerceLit n lv)
          | none, none => do binVal op (← evalExpr st l) (← evalExpr st r)
  | .index s i => do
      -- An index needs only a Nat, so a literal index needs no Go type.
      let sv ← evalExpr st s
      let n ← natOperand i (evalExpr st i)
      match sv with
      | .sl r =>
          -- Out of bounds is a Go run-time panic; `none` here, for the same
          -- reason a negative shift count is `none`.
          if n < r.len then (st.store.arrays r.base)[r.off + n]?.map .u8 else none
      | _ => none
  | .len s => do
      match ← evalExpr st s with
      -- Go's `len` has type `int`, which is `int64` on a 64-bit target (A1).
      | .sl r => some (.i64 (Int64.ofNat r.len))
      | _ => none
  | .min2 a b =>
      match litLike a, litLike b with
      | some _, some _ => none
      | some n, none => do
          let bv ← evalExpr st b
          min2Val (← coerceLit n bv) bv
      | none, some n => do
          let av ← evalExpr st a
          min2Val av (← coerceLit n av)
      | none, none => do min2Val (← evalExpr st a) (← evalExpr st b)

end Go
