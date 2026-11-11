/-
  Go/Semantics.lean — the meaning of the Go fragment's expressions.

  `evalExpr` is PARTIAL BY DESIGN, but it is a total Lean function returning
  `Option GoValue`. `none` always means one definite thing: the expression is
  outside the fragment, or it is ill-typed under the fragment's typing rule. It
  never means "not implemented yet" — every `GoExpr` constructor is handled
  below, and every one of them has at least one `none` case that is a decision
  rather than an omission.

  TRUSTED SURFACE: THIS FILE, Go/Prelude.lean, Go/Value.lean (values, the
  store and frames), Go/Bits.lean (the declared `math/bits` stand-ins),
  Go/Analysis.lean (the static checks the evaluator applies), Go/Program.lean
  (calls and fuel) and Go/Lower.lean (the translation from the surface tree
  to the evaluated tree), NOT PRELUDE ALONE. Each is pinned by sha256 in
  tools/check-axioms.sh. Prelude holds the types, the twenty-four conversions and
  assumptions (A1)-(A5); it declares no operator. (A2) is about overflow of
  `+ - * / <<` and (A3) about `>>`, so the following Go-to-Lean
  correspondences are made HERE, are not covered by any Prelude assumption,
  and are trusted exactly as Prelude is (validated empirically -- the KAT,
  and tools/goprobe-shift for the shifts -- and not proved):
    1. the bitwise operators `& | ^` and unary `^`, mapped to Lean's
       `&&& ||| ^^^ ~~~` in the six `IntOps` records;
    2. the comparison primitives `lt` and `eq` in the same records, including
       that Lean's `Int8 <`, `Int32 <` and `Int64 <` are the SIGNED order and `UInt32 <`
       (etc.) the UNSIGNED one, as Go's are;
    3. `andNot`, Go's `&^`, as `a &&& ~~~b` (in `applyIntOp`);
    4. `min2Val`, Go's builtin `min` on two operands;
    5. `convVal`'s six identity conversions `T(x)` for `x : T`. Prelude names
       twenty-four conversions; the six identities are this file's. ONE of them
       (`int`/`int64` as one type) re-encodes (A1); `byte`/`uint8` is not (A1)
       at all -- that pair is an abbrev in Prelude's own types, and (A1) is
       only about `int` being 64-bit;
    6. THE ENTIRE SHIFT MODEL, `shlVal` and `shrVal`. This is the place where
       Lean DISAGREES with Go -- Go gives zero (or the sign bit) for a count at
       or beyond the width, Lean reduces the count -- so it is the most
       load-bearing correspondence in the development, and (A2)/(A3) say
       nothing about it.
  What this file does take from Prelude is the arithmetic: `add sub mul` rest
  on (A2), an in-range `>>` on (A3), and `/` and `%` with a nonzero divisor
  on (A5), at every integer type, signed included: the quotient truncates
  toward zero, the remainder takes the dividend's sign, and `MinInt / -1`
  is `MinInt` with `MinInt % -1` zero, all as (A5) states. A zero divisor
  stops evaluation, as Go panics.

  The decisions that are genuinely this file's own are documented at the
  point they are made:
    * how an untyped constant acquires a type — `litLike`, and the `.bin` case
      of `evalExpr`;
    * what a shift does at or beyond the operand width, and what a negative
      count does — `shlVal`, `shrVal`, `countOf`;
    * when a binary operator's operands are compatible — `binVal`;
    * how locations, pointers and value-copying arrays and structs behave —
      the "Locations" section, which also gives the heap: cells that `new`
      and package variables allocate and that are never freed;
    * WHERE `new(T)` AND A PACKAGE VARIABLE MAY APPEAR. `newObj t` changes
      the state (it allocates a heap cell) and `global x` reads the package
      variable table, so neither is an expression `evalExpr` can evaluate:
      `evalExpr` refuses both. Each is allowed only as the WHOLE right-hand
      side of `define`, `assign` or `store`, or as a whole argument of
      `callTo`, where `evalRhs` evaluates it and threads the state on. Nested
      anywhere else, inside an operator, a conversion, an index, a place or
      a struct literal, the statement is refused;
    * how a tuple assignment from `math/bits` orders its reads and writes —
      `evalStmt`'s `tuple` case. The three `math/bits` functions themselves
      are declared stand-ins in Go/Bits.lean, counted by the axiom gate;
    * how heap slices behave: what may be sliced, the bound checks, and
      `copy` through a temporary — the "Heap slices" section. A slice is
      made only from a heap cell, never from a frame location;
    * what an `error` is (the nil error, an `errors.New` error, an error of
      a declared integer type) and the one comparison on it, with `nil` —
      `binVal`; the nil pointer, which is returned and compared and names no
      location — `evalExpr`, `resolvePlace`;
    * which values `==` compares, field by field and element by element,
      and which it refuses as not comparable — `eqComparable`; and `&&`
      and `||`, evaluated on both operands — `binVal`;
    * what `uint16` is: a value that is read and widened to `uint64`
      (`convVal`, Prelude's `u16_to_u64`) and nothing else. No operator,
      comparison or shift takes one, and no other conversion converts from
      or to it; a constant takes the type `uint16` when it fits
      (`coerceLit`), and its zero value is `0` (`zeroVal`);
    * what a slice literal builds, for a variadic call's trailing
      arguments — `evalRhs`;
    * how `break`, and the conditional `if c { break }`, leave exactly one
      loop — `Flow`;
    * how a general `if c { … } else { … }` scopes its branches, and how a
      condition loop `for c { … }` re-tests its condition and runs under
      LOOP FUEL, stopping with `GoPanic.outOfFuel` (never a value) when the
      fuel is spent; the fuel is a parameter of the statement evaluator
      with a default — `evalStmt`'s `ifElse` and `forCond` cases, `iterCond`,
      and "The condition loop and its loop fuel" under "Termination";
    * how `range` fixes its count and what its second variable sees, and
      the order of a two-target assignment — `evalStmt`'s `forRange` and
      `store2` cases;
    * what `append` does — "`append`" under "Heap slices", `appendVal`, and
      `evalStmt`'s `appendTo` and `appendSpread` cases. It is TWO
      statements, one per form of the Go call: `appendTo lhs s xs` is
      `lhs = append(s, x1, …, xn)` with the elements listed, and
      `appendSpread lhs s src` is `lhs = append(s, src...)`. Within
      capacity it writes in place and extends the length; beyond it, it
      takes a fresh heap cell holding the old elements and then the new.
      Go's spec leaves the grown capacity open and gc's growth policy
      picks one the model does not reproduce, so the capacity of a grown
      slice is UNKNOWN, and every operation whose result depends on it
      (`cap`, an `append` past the elements the growth put there, slicing
      past them) is refused — "A grown slice's capacity is UNKNOWN, and
      depending on it is refused" under "Heap slices";
    * the order of an n-way assignment `p1, …, pn = e1, …, en` and
      definition `x1, …, xn := e1, …, en`: every place resolved and every
      value evaluated before any write or binding, and a definition refused
      when any of its names is already bound, since Go's `:=` may assign
      it — `evalStmt`'s `storeN` and `defineN` cases;
    * what `bool` is: the constants `true` and `false` (`evalExpr`'s
      `boolLit` case) and its zero value `false` (`zeroVal`). No operator
      but `==`, `!=`, `&&` and `||` takes a `bool`, and no conversion does —
      `binVal`, `convVal`.
-/
import GoFips140Lean.Go.Analysis
import GoFips140Lean.Go.Bits
import GoFips140Lean.Go.Prelude
import GoFips140Lean.Go.Syntax
import GoFips140Lean.Go.Value

namespace Go

/-! ## Per-width operator records

  The fragment has six integer types. Rather than repeat thirteen operator
  rules six times, the width-specific Lean operators are bundled once per
  width and the rules are written once against the bundle. A reader checking
  this file against the Go spec reads the six records below to see which Lean
  operator models which Go operator at which width, and then reads `binVal`
  once.

  Every operator named here is covered by Prelude's (A2) — signed overflow
  wraps two's-complement, matching Lean's `IntN` — or, for `/` and `%` on a
  nonzero divisor, by (A5), so nothing new is being assumed. Every record
  refuses a zero divisor. Shifts are deliberately NOT in this
  record; they do not agree with Lean's and are handled separately below. -/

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
  /-- Go `/` and `%`: `none` for a zero divisor (a Go run-time panic).
      Otherwise Lean's `/` and `%`, which agree with Go's by (A5): truncation
      toward zero, the remainder with the dividend's sign, and
      `MinInt / -1 = MinInt`, `MinInt % -1 = 0` for the signed types. -/
  div : α → α → Option α
  mod : α → α → Option α

/-- Go `uint8` / `byte`. -/
def u8Ops : IntOps UInt8 :=
  { xor := (· ^^^ ·), and := (· &&& ·), or := (· ||| ·), not := (~~~ ·)
  , add := (· + ·), sub := (· - ·), mul := (· * ·)
  , lt := fun a b => decide (a < b), eq := (· == ·)
  , div := fun a b => if b == 0 then none else some (a / b)
  , mod := fun a b => if b == 0 then none else some (a % b) }

/-- Go `uint32`. -/
def u32Ops : IntOps UInt32 :=
  { xor := (· ^^^ ·), and := (· &&& ·), or := (· ||| ·), not := (~~~ ·)
  , add := (· + ·), sub := (· - ·), mul := (· * ·)
  , lt := fun a b => decide (a < b), eq := (· == ·)
  , div := fun a b => if b == 0 then none else some (a / b)
  , mod := fun a b => if b == 0 then none else some (a % b) }

/-- Go `uint64`. -/
def u64Ops : IntOps UInt64 :=
  { xor := (· ^^^ ·), and := (· &&& ·), or := (· ||| ·), not := (~~~ ·)
  , add := (· + ·), sub := (· - ·), mul := (· * ·)
  , lt := fun a b => decide (a < b), eq := (· == ·)
  , div := fun a b => if b == 0 then none else some (a / b)
  , mod := fun a b => if b == 0 then none else some (a % b) }

/-- Go `int8`. -/
def i8Ops : IntOps Int8 :=
  { xor := (· ^^^ ·), and := (· &&& ·), or := (· ||| ·), not := (~~~ ·)
  , add := (· + ·), sub := (· - ·), mul := (· * ·)
  , lt := fun a b => decide (a < b), eq := (· == ·)
  , div := fun a b => if b == 0 then none else some (a / b)
  , mod := fun a b => if b == 0 then none else some (a % b) }

/-- Go `int32`. -/
def i32Ops : IntOps Int32 :=
  { xor := (· ^^^ ·), and := (· &&& ·), or := (· ||| ·), not := (~~~ ·)
  , add := (· + ·), sub := (· - ·), mul := (· * ·)
  , lt := fun a b => decide (a < b), eq := (· == ·)
  , div := fun a b => if b == 0 then none else some (a / b)
  , mod := fun a b => if b == 0 then none else some (a % b) }

/-- Go `int64`, and Go `int` on a 64-bit target (Prelude assumption A1). -/
def i64Ops : IntOps Int64 :=
  { xor := (· ^^^ ·), and := (· &&& ·), or := (· ||| ·), not := (~~~ ·)
  , add := (· + ·), sub := (· - ·), mul := (· * ·)
  , lt := fun a b => decide (a < b), eq := (· == ·)
  , div := fun a b => if b == 0 then none else some (a / b)
  , mod := fun a b => if b == 0 then none else some (a % b) }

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
    This is leaf-determined typing, and it falls out of rule 2 rather than needing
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
  | .i8 _  => if n < 2 ^ 7  then some (.i8  (Int8.ofNat n))   else none
  | .i32 _ => if n < 2 ^ 31 then some (.i32 (Int32.ofNat n))  else none
  | .i64 _ => if n < 2 ^ 63 then some (.i64 (Int64.ofNat n))  else none
  -- Go has no conversion from an integer constant to a slice, a bool, an
  -- array, a struct or a pointer.
  | .sl _ => none
  | .bool _ => none
  | .arr _ => none
  | .strct _ => none
  | .ptr _ => none
  | .hptr _ _ => none
  -- nor to a heap slice or an error.
  | .hslice _ _ _ _ _ => none
  | .err _ => none
  | .nilPtr => none
  | .errVal _ _ => none
  | .u16 _ => if n < 2 ^ 16 then some (.u16 (UInt16.ofNat n)) else none

/-- Give the untyped constant `n` the Go type `t`, as `conv t (.lit n)` does.
    `byte` and `uint8` are the same type, and `int` is `int64` on a 64-bit
    target (Prelude assumption A1). -/
def coerceLitToType (t : GoType) (n : Nat) : Option GoValue :=
  match t with
  | .byte | .uint8 => coerceLit n (.u8 0)
  | .uint32 => coerceLit n (.u32 0)
  | .uint64 => coerceLit n (.u64 0)
  | .int8 => coerceLit n (.i8 0)
  | .int32 => coerceLit n (.i32 0)
  | .int64 | .int => coerceLit n (.i64 0)
  | .uint16 => coerceLit n (.u16 0)
  -- Go has no conversion from an integer constant to `bool` either.
  | .slice _ | .array _ _ | .strct _ | .ptr _ | .error | .bool => none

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
    top eventually leaves nothing. This is shift width, and it is the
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
  | .i8 v => if v.toInt < 0 then none else some v.toInt.toNat
  | .i32 v => if v.toInt < 0 then none else some v.toInt.toNat
  | .i64 v => if v.toInt < 0 then none else some v.toInt.toNat
  | .sl _ => none
  | .bool _ => none
  | .arr _ | .strct _ | .ptr _ | .hptr _ _ | .hslice _ _ _ _ _ | .err _
  | .nilPtr | .errVal _ _ => none
  -- A `uint16` is only read and widened (`convVal`): no shift, count or
  -- unary operator takes one.
  | .u16 _ => none

/-- Go `x << k`. The result has the type of `x`; a count at or beyond the
    operand's width gives zero at every type. -/
def shlVal (x : GoValue) (k : Nat) : Option GoValue :=
  match x with
  | .u8 v  => some (.u8  (if k ≥ 8  then 0 else v <<< UInt8.ofNat k))
  | .u32 v => some (.u32 (if k ≥ 32 then 0 else v <<< UInt32.ofNat k))
  | .u64 v => some (.u64 (if k ≥ 64 then 0 else v <<< UInt64.ofNat k))
  | .i8 v  => some (.i8  (if k ≥ 8  then 0 else v <<< Int8.ofNat k))
  | .i32 v => some (.i32 (if k ≥ 32 then 0 else v <<< Int32.ofNat k))
  | .i64 v => some (.i64 (if k ≥ 64 then 0 else v <<< Int64.ofNat k))
  -- Go has no shift on slices or bools.
  | .sl _ => none
  | .bool _ => none
  | .arr _ | .strct _ | .ptr _ | .hptr _ _ | .hslice _ _ _ _ _ | .err _
  | .nilPtr | .errVal _ _ => none
  -- A `uint16` is only read and widened (`convVal`): no shift, count or
  -- unary operator takes one.
  | .u16 _ => none

/-- Go `x >> k`. Logical on an unsigned `x`, arithmetic on a signed one
    (Prelude A3). A count at or beyond the operand's width gives zero for an
    unsigned `x`, and saturates to the sign bit for a signed one: `0` when `v`
    is non-negative, `-1` when it is negative. -/
def shrVal (x : GoValue) (k : Nat) : Option GoValue :=
  match x with
  | .u8 v  => some (.u8  (if k ≥ 8  then 0 else v >>> UInt8.ofNat k))
  | .u32 v => some (.u32 (if k ≥ 32 then 0 else v >>> UInt32.ofNat k))
  | .u64 v => some (.u64 (if k ≥ 64 then 0 else v >>> UInt64.ofNat k))
  | .i8 v =>
      some (.i8 (if k ≥ 8 then (if v.toInt < 0 then -1 else 0)
                 else v >>> Int8.ofNat k))
  | .i32 v =>
      some (.i32 (if k ≥ 32 then (if v.toInt < 0 then -1 else 0)
                  else v >>> Int32.ofNat k))
  | .i64 v =>
      some (.i64 (if k ≥ 64 then (if v.toInt < 0 then -1 else 0)
                  else v >>> Int64.ofNat k))
  | .sl _ => none
  | .bool _ => none
  | .arr _ | .strct _ | .ptr _ | .hptr _ _ | .hslice _ _ _ _ _ | .err _
  | .nilPtr | .errVal _ _ => none
  -- A `uint16` is only read and widened (`convVal`): no shift, count or
  -- unary operator takes one.
  | .u16 _ => none

/-! ## Conversions

  `convVal` is EXACTLY Prelude's twenty-four conversion rules plus the six identity
  conversions `T(x)` where `x` already has type `T` (the identities are this
  file's own correspondence; see the header, item 5). Every other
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
  | .int8, .i8 x => some (.i8 x)
  | .int32, .i32 x => some (.i32 x)
  | .int64, .i64 x | .int, .i64 x => some (.i64 x)
  -- Prelude's twenty-four rules, each named for the Go conversion it models
  | .uint32, .u8 x => some (.u32 (u8_to_u32 x))
  | .uint32, .i32 x => some (.u32 (i32_to_u32 x))
  | .uint64, .u32 x => some (.u64 (u32_to_u64 x))
  | .int64, .u32 x | .int, .u32 x => some (.i64 (u32_to_int x))
  | .int64, .u64 x | .int, .u64 x => some (.i64 (u64_to_int x))
  | .int32, .i64 x => some (.i32 (int_to_i32 x))
  | .int64, .i32 x | .int, .i32 x => some (.i64 (i32_to_int x))
  | .byte, .i64 x | .uint8, .i64 x => some (.u8 (int_to_byte x))
  | .uint64, .i64 x => some (.u64 (int_to_u64 x))
  | .byte, .u64 x | .uint8, .u64 x => some (.u8 (u64_to_u8 x))
  | .uint64, .u8 x => some (.u64 (u8_to_u64 x))
  | .int64, .u8 x | .int, .u8 x => some (.i64 (u8_to_int x))
  | .byte, .u32 x | .uint8, .u32 x => some (.u8 (u32_to_u8 x))
  | .byte, .i8 x | .uint8, .i8 x => some (.u8 (i8_to_u8 x))
  | .uint32, .i8 x => some (.u32 (i8_to_u32 x))
  | .uint64, .i8 x => some (.u64 (i8_to_u64 x))
  | .int32, .i8 x => some (.i32 (i8_to_i32 x))
  | .int64, .i8 x | .int, .i8 x => some (.i64 (i8_to_int x))
  | .int8, .u8 x => some (.i8 (u8_to_i8 x))
  | .int8, .u32 x => some (.i8 (u32_to_i8 x))
  | .int8, .u64 x => some (.i8 (u64_to_i8 x))
  | .int8, .i32 x => some (.i8 (i32_to_i8 x))
  | .int8, .i64 x => some (.i8 (int_to_i8 x))
  -- The one conversion of a `uint16`: `uint64(x)`, zero extension. None
  -- converts to `uint16`, not even the identity.
  | .uint64, .u16 x => some (.u64 (u16_to_u64 x))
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
  | .i8 v => some (.i8 (i8Ops.not v))
  | .i32 v => some (.i32 (i32Ops.not v))
  | .i64 v => some (.i64 (i64Ops.not v))
  | .sl _ => none
  | .bool _ => none
  | .arr _ | .strct _ | .ptr _ | .hptr _ _ | .hslice _ _ _ _ _ | .err _
  | .nilPtr | .errVal _ _ => none
  -- A `uint16` is only read and widened (`convVal`): no shift, count or
  -- unary operator takes one.
  | .u16 _ => none

/-- Go `-x`, unary minus, which the spec defines as `0 - x` and which
    therefore wraps two's-complement at every width (Prelude A2). -/
def negVal : GoValue → Option GoValue
  | .u8 v => some (.u8 (u8Ops.sub 0 v))
  | .u32 v => some (.u32 (u32Ops.sub 0 v))
  | .u64 v => some (.u64 (u64Ops.sub 0 v))
  | .i8 v => some (.i8 (i8Ops.sub 0 v))
  | .i32 v => some (.i32 (i32Ops.sub 0 v))
  | .i64 v => some (.i64 (i64Ops.sub 0 v))
  | .sl _ => none
  | .bool _ => none
  | .arr _ | .strct _ | .ptr _ | .hptr _ _ | .hslice _ _ _ _ _ | .err _
  | .nilPtr | .errVal _ _ => none
  -- A `uint16` is only read and widened (`convVal`): no shift, count or
  -- unary operator takes one.
  | .u16 _ => none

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
  are derived from them, so a reader checks two orders per width rather than
  six. Equality is also defined on bools and on slice headers; ordering is
  not. Ordering matches Go (`<` is not defined on `bool` or on a slice).
  Equality on bools matches Go too, but equality on slice headers is
  STRONGER than Go allows -- Go permits comparing a slice only against `nil`
  -- and is kept for the fragment's own aliasing reasoning (see `binVal`).

  Equality on arrays, structs and pointers is Go's (`eqComparable`): two
  arrays or structs are equal when their elements or fields are, and two
  pointers when they name the same location. A value that is not
  comparable in Go -- a slice, or an array or struct holding one -- is
  refused, never `false`. An error is comparable in Go, but here it is
  compared only with `nil` (`binVal`); comparing two errors, or an array or
  struct holding one, is refused, an over-refusal rather than a guess.

  `&&` on two bools is `.and`, the operator `&` names on integers (Go has
  no `&` on bools), and `||` is `.or`, the operator `|` names on integers
  (Go has no `|` on bools). Both operands are evaluated, which `evalExpr`
  can do because an expression changes nothing: the result is Go's whenever
  both evaluate, and where Go would skip a right operand that does not
  evaluate here (the right operand of `&&` when the left is false, of `||`
  when the left is true), the expression is refused rather than given a
  value.

  No binary operator takes a `uint16`: two of them fall to the last case
  of `binVal` and are refused, comparisons included (`eqComparable` refuses
  them too). -/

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
  | .div => (ops.div a b).map wrap
  | .mod => (ops.mod a b).map wrap
  | .eq => some (.bool (ops.eq a b))
  | .ne => some (.bool (!ops.eq a b))
  | .lt => some (.bool (ops.lt a b))
  | .gt => some (.bool (ops.lt b a))
  | .le => some (.bool (!ops.lt b a))
  | .ge => some (.bool (!ops.lt a b))
  -- unreachable from `binVal`, which routes shifts away first; `none` rather
  -- than a fabricated value keeps this function honest in isolation
  | .shl | .shr => none

mutual

/-- Go's `==` on two values of one comparable type: integers and bools by
    value, arrays element by element and structs field by field (the same
    field names in the same order), and pointers by the location they
    name. Two frame pointers name the same location exactly when they are
    equal (a frame, a name and a path; a name means one variable of its
    frame while a pointer to it lives), two heap pointers when they name
    the same cell and path, and a frame pointer and a heap pointer never
    do. `none` when the values are not of one comparable type: a slice (of
    either kind), an error, or an array or struct holding one, and values
    of different kinds or shapes. Every element and field is compared, so a
    component that is not comparable refuses the whole comparison.

    Go leaves open whether pointers to two distinct variables of size zero
    are equal; this gives `false`, which is one of the answers Go allows. -/
def eqComparable : GoValue → GoValue → Option Bool
  | .u8 a, .u8 b => some (a == b)
  | .u32 a, .u32 b => some (a == b)
  | .u64 a, .u64 b => some (a == b)
  | .i8 a, .i8 b => some (a == b)
  | .i32 a, .i32 b => some (a == b)
  | .i64 a, .i64 b => some (a == b)
  | .bool a, .bool b => some (a == b)
  | .ptr p, .ptr q => some (p == q)
  | .hptr c p, .hptr d q => some (c == d && p == q)
  | .ptr _, .hptr _ _ | .hptr _ _, .ptr _ => some false
  -- The nil pointer equals itself and no pointer to a location.
  | .nilPtr, .nilPtr => some true
  | .nilPtr, .ptr _ | .nilPtr, .hptr _ _ | .ptr _, .nilPtr | .hptr _ _, .nilPtr => some false
  | .arr xs, .arr ys => eqComparableList xs ys
  | .strct fs, .strct gs => eqComparableFields fs gs
  | _, _ => none

/-- `eqComparable` element by element, on lists of the same length. -/
def eqComparableList : List GoValue → List GoValue → Option Bool
  | [], [] => some true
  | x :: xs, y :: ys => do
      let a ← eqComparable x y
      let b ← eqComparableList xs ys
      some (a && b)
  | _, _ => none

/-- `eqComparable` field by field, with the same field names in the same
    order. -/
def eqComparableFields : List (String × GoValue) → List (String × GoValue) → Option Bool
  | [], [] => some true
  | (f, x) :: xs, (g, y) :: ys =>
      if f == g then do
        let a ← eqComparable x y
        let b ← eqComparableFields xs ys
        some (a && b)
      else none
  | _, _ => none

end

/-- `==` or `!=` from the answer of `eqComparable`; any other operator, and
    a refused comparison, is `none`. -/
def eqOp (op : GoBinOp) : Option Bool → Option GoValue
  | some b =>
      match op with
      | .eq => some (.bool b)
      | .ne => some (.bool !b)
      | _ => none
  | none => none

/-- Go `l op r` on two already-evaluated, already-coerced values. -/
def binVal (op : GoBinOp) : GoValue → GoValue → Option GoValue
  | .u8 a, .u8 b => applyIntOp u8Ops .u8 op a b
  | .u32 a, .u32 b => applyIntOp u32Ops .u32 op a b
  | .u64 a, .u64 b => applyIntOp u64Ops .u64 op a b
  | .i8 a, .i8 b => applyIntOp i8Ops .i8 op a b
  | .i32 a, .i32 b => applyIntOp i32Ops .i32 op a b
  | .i64 a, .i64 b => applyIntOp i64Ops .i64 op a b
  -- Go defines == and != on bools and on slice-to-nil only; slice headers are
  -- compared structurally here, which is stronger than Go allows and is used
  -- only by the fragment's own aliasing reasoning, never by embedded source.
  -- `.and` on bools is `&&` and `.or` is `||`, both operands evaluated (see
  -- the note above).
  | .bool a, .bool b =>
      match op with
      | .eq => some (.bool (a == b))
      | .ne => some (.bool (a != b))
      | .and => some (.bool (a && b))
      | .or => some (.bool (a || b))
      | _ => none
  | .sl a, .sl b =>
      match op with
      | .eq => some (.bool (a == b))
      | .ne => some (.bool (a != b))
      | _ => none
  -- An error may be compared with `nil` and with nothing else: two errors
  -- `errors.New` made are distinct values even with the same message, so
  -- comparing two non-nil errors is refused rather than decided by message.
  | .err a, .err b =>
      match op, a, b with
      | .eq, none, w | .eq, w, none => some (.bool w.isNone)
      | .ne, none, w | .ne, w, none => some (.bool w.isSome)
      | _, _, _ => none
  -- An error of a declared integer type is never the nil error (go1.24.7,
  -- tools/goprobe-nil: `err == nil` is false). Like an `errors.New` error
  -- it is compared with `nil` only; any other comparison is refused.
  | .errVal _ _, .err w | .err w, .errVal _ _ =>
      match op, w with
      | .eq, none => some (.bool false)
      | .ne, none => some (.bool true)
      | _, _ => none
  -- The nil pointer, against itself or a pointer (`eqComparable`).
  | .nilPtr, .nilPtr => eqOp op (eqComparable .nilPtr .nilPtr)
  | .nilPtr, .ptr q => eqOp op (eqComparable .nilPtr (.ptr q))
  | .nilPtr, .hptr d q => eqOp op (eqComparable .nilPtr (.hptr d q))
  | .ptr p, .nilPtr => eqOp op (eqComparable (.ptr p) .nilPtr)
  | .hptr c p, .nilPtr => eqOp op (eqComparable (.hptr c p) .nilPtr)
  -- Arrays, structs and pointers: `==` and `!=` only, and only on values of
  -- one comparable type (`eqComparable`).
  | .arr xs, .arr ys => eqOp op (eqComparableList xs ys)
  | .strct fs, .strct gs => eqOp op (eqComparableFields fs gs)
  | .ptr p, .ptr q => eqOp op (eqComparable (.ptr p) (.ptr q))
  | .ptr p, .hptr d q => eqOp op (eqComparable (.ptr p) (.hptr d q))
  | .hptr c p, .ptr q => eqOp op (eqComparable (.hptr c p) (.ptr q))
  | .hptr c p, .hptr d q => eqOp op (eqComparable (.hptr c p) (.hptr d q))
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
  | .i8 a, .i8 b => some (.i8 (if i8Ops.lt a b then a else b))
  | .i32 a, .i32 b => some (.i32 (if i32Ops.lt a b then a else b))
  | .i64 a, .i64 b => some (.i64 (if i64Ops.lt a b then a else b))
  -- Go's `min` is defined on ordered types only.
  | _, _ => none

/-! ## Locations

  A location is a variable of some call frame, followed by a path of array
  indices and struct field names into its value (`Ptr`). A pointer value IS a
  location. Frames are numbered from the bottom of the call stack and the
  current frame is number `st.frames.length` (see `State`), so a pointer a
  caller passes down keeps naming the caller's variable while the callee
  runs, and a write through it lands in the caller's frame.

  Arrays and structs are values, held whole in a variable. Reading `a` gives
  the whole array and `b := a` binds a copy; there is no sharing between
  variables. A write to `a[i]` or through `&a` rebuilds `a`'s value along the
  path and leaves every other variable alone. This differs from the slice
  model above, where writes go to a shared backing array.

  ### Where this agrees with Go, and the restrictions that make it agree

  A pointer names a variable by frame and NAME and is resolved when it is
  used, whereas a Go pointer names a memory cell. The two agree only while
  the name still means the cell it meant when the address was taken, so the
  fragment refuses every program in which that could fail:

  * NO STORED FRAME POINTERS. A value containing a frame pointer is refused
    as the right-hand side of `define`, `assign` and `store` and as a value
    `callTo` writes to a location (`reqNoPtr`), and a tuple writes only
    `uint64`s, which `sameKind` keeps out of a location that holds anything
    else. A frame pointer exists only as a call argument, the parameter it
    is bound to, a returned value, or a fresh local `callTo` binds to a
    returned pointer into a frame below its own (see `evalStmt`'s `callTo`
    case). So a frame pointer never outlives the call it was passed to, and
    while that call runs the frames below it change only through such
    pointers.
  * NO DANGLING RETURN. A function may return a pointer only into a frame
    below its own (`reqRet`): its receiver, for instance, which points into
    the caller. A pointer to its own locals is refused.
  * NO SHADOWING OF AN ADDRESSED NAME, a defensive check. A function whose
    body takes the address of a variable `x` (`&x`, `&x[i]`, `&x.f`) may
    declare `x` at most once, counting its parameters (`addrShadowFree`,
    checked when the function is entered by `invoke`). Given the two rules
    above it is redundant: a pointer to `x` lives only while the call it was
    passed to runs, and the caller declares nothing during that call, so a
    later declaration of `x` can never meet a live pointer to the earlier
    one. It is kept because it is cheap and makes "a name means one
    variable" hold syntactically, not because any evaluation depends on it.
    (The general rule, refusing every `define` that shadows a name of the
    current frame, would refuse Phase 0 bodies that the tests pin as
    shadowing on purpose.)

  ### The heap

  `new(T)` and the package variables allocate HEAP CELLS (`State.heap`), and
  an `hptr` names a cell and a path into its value, as a frame pointer names
  a variable and a path. A cell is never freed: the heap only grows, and a
  return does not pop it. So an `hptr` always names a live location, as Go
  guarantees for a value that escapes to its heap, and none of the three
  restrictions above applies to it: an `hptr` may be stored, returned and
  passed freely. A heap cell never holds a frame pointer, because every
  write into one goes through `reqNoPtr`.

  Within the restrictions, an index past the end of an array is a refusal
  (`.typeError`), not a Go run-time panic, as for slices above.

  A write keeps the location's type: the new value must have the same kind
  as the old one at the end of the path (`sameKind`), as `envSet` requires
  for a plain assignment. An index past the end, a field that is not there, a
  frame that does not exist and an unbound variable are all refusals.

  Every function here is structurally recursive on a `List`, so the kernel
  can evaluate them. -/

/-- Element `i` of a list, or `none` past the end. -/
def nth? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: as, n + 1 => nth? as n

/-- Replace element `i` of a list, or `none` past the end. -/
def setNth? {α : Type} : List α → Nat → α → Option (List α)
  | [], _, _ => none
  | _ :: as, 0, b => some (b :: as)
  | a :: as, n + 1, b => (setNth? as n b).map (a :: ·)

/-- Replace the first field named `f`, or `none` if there is none. -/
def setField? : List (String × GoValue) → String → GoValue →
    Option (List (String × GoValue))
  | [], _, _ => none
  | (g, w) :: rest, f, v =>
      if g == f then some ((g, v) :: rest)
      else (setField? rest f v).map ((g, w) :: ·)

mutual

/-- Do two values have the same Go type? Compares the `GoValue` constructor,
    and for arrays and structs the elements and fields too, so `[2]uint64`
    and `[3]uint64` differ. Two slice headers of different lengths are the
    same type, which is right, since `[]byte` is one Go type. Two heap slices
    are the same kind whatever their element type, since the value does not
    record it: this check does not stop a `[]uint64` being written where a
    `[]byte` was. Go's own typing of the source does, and lowering keeps the
    source's types. Two errors are the same kind.

    The `.ptr, .ptr` and `.hptr, .ptr` cases are unreachable from the
    evaluator: the NEW value of a write is never a frame pointer
    (`reqNoPtr`, and a tuple writes `uint64`s; see "Where this agrees with
    Go" above). The OLD value can be one, a pointer parameter, and then
    `sameKind (.ptr _) (.u64 _) = false` is what refuses a tuple that
    targets it. Pointers are compared by kind only, never by the type they
    point to: any two pointers, frame or heap, are the same kind, so an
    `hptr` may overwrite a pointer parameter, and so may a pointer to a
    value of another type. That is sound for well-typed Go input, where the
    source's typing (kept by lowering) already rules the second out. -/
def sameKind : GoValue → GoValue → Bool
  | .u8 _, .u8 _ | .u32 _, .u32 _ | .u64 _, .u64 _
  | .i8 _, .i8 _ | .i32 _, .i32 _ | .i64 _, .i64 _
  | .sl _, .sl _ | .bool _, .bool _ | .ptr _, .ptr _
  | .ptr _, .hptr _ _ | .hptr _ _, .ptr _ | .hptr _ _, .hptr _ _
  | .hslice _ _ _ _ _, .hslice _ _ _ _ _ | .err _, .err _
  | .u16 _, .u16 _ => true
  -- The nil pointer is a pointer, and an error of a declared integer type
  -- an error.
  | .nilPtr, .nilPtr | .nilPtr, .ptr _ | .nilPtr, .hptr _ _
  | .ptr _, .nilPtr | .hptr _ _, .nilPtr => true
  | .errVal _ _, .errVal _ _ | .errVal _ _, .err _ | .err _, .errVal _ _ => true
  | .arr xs, .arr ys => sameKindList xs ys
  | .strct fs, .strct gs => sameKindFields fs gs
  | _, _ => false

/-- `sameKind` elementwise, on lists of the same length. -/
def sameKindList : List GoValue → List GoValue → Bool
  | [], [] => true
  | x :: xs, y :: ys => sameKind x y && sameKindList xs ys
  | _, _ => false

/-- `sameKind` fieldwise, with the same field names in the same order. -/
def sameKindFields : List (String × GoValue) → List (String × GoValue) → Bool
  | [], [] => true
  | (f, x) :: xs, (g, y) :: ys => f == g && sameKind x y && sameKindFields xs ys
  | _, _ => false

end

mutual

/-- Does every frame pointer in `v` point into a frame numbered below `k`?
    `true` for a value with no frame pointers. A heap pointer points into no
    frame and is never freed, so it passes at every `k`. `hasPtr` is the
    `k = 0` case. -/
def GoValue.ptrsBelow (k : Nat) : GoValue → Bool
  | .ptr p => decide (p.frame < k)
  | .arr es => GoValue.ptrsBelowList k es
  | .strct fs => GoValue.ptrsBelowFields k fs
  | .u8 _ | .u32 _ | .u64 _ | .i8 _ | .i32 _ | .i64 _ | .sl _ | .bool _ | .hptr _ _
  | .hslice _ _ _ _ _ | .err _ | .u16 _ => true
  -- The nil pointer points into no frame. An error of a declared integer
  -- type is checked through its payload, so the answer does not rest on
  -- `evalExpr`'s `errOf` arm building it only around an integer.
  | .nilPtr => true
  | .errVal _ v => v.ptrsBelow k

/-- `GoValue.ptrsBelow` over a list of values. -/
def GoValue.ptrsBelowList (k : Nat) : List GoValue → Bool
  | [] => true
  | v :: vs => v.ptrsBelow k && GoValue.ptrsBelowList k vs

/-- `GoValue.ptrsBelow` over a list of fields. -/
def GoValue.ptrsBelowFields (k : Nat) : List (String × GoValue) → Bool
  | [] => true
  | (_, v) :: fs => v.ptrsBelow k && GoValue.ptrsBelowFields k fs

end

/-- Does `v` contain a frame pointer anywhere? Heap pointers do not count. -/
def GoValue.hasPtr (v : GoValue) : Bool := !v.ptrsBelow 0

/-- The value at `path` inside `v`. -/
def readPath : GoValue → List Step → Option GoValue
  | v, [] => some v
  | .arr es, .idx i :: rest => do readPath (← nth? es i) rest
  | .strct fs, .fld f :: rest => do readPath (← fs.lookup f) rest
  | _, _ :: _ => none

/-- `v` with the value at `path` replaced by `w`, which must have the same
    kind as the value it replaces. -/
def writePath : GoValue → List Step → GoValue → Option GoValue
  | old, [], w => if sameKind old w then some w else none
  | .arr es, .idx i :: rest, w => do
      let e ← writePath (← nth? es i) rest w
      return .arr (← setNth? es i e)
  | .strct fs, .fld f :: rest, w => do
      let e ← writePath (← fs.lookup f) rest w
      return .strct (← setField? fs f e)
  | _, _ :: _, _ => none

/-- Apply `f` to the first binding of `x`, or `none` if `x` is unbound or
    `f` refuses. Length-preserving, like `envSet`. -/
def updVar : List (String × GoValue) → String → (GoValue → Option GoValue) →
    Option (List (String × GoValue))
  | [], _, _ => none
  | (y, w) :: rest, x, f =>
      if y == x then (f w).map (fun w' => (y, w') :: rest)
      else (updVar rest x f).map ((y, w) :: ·)

/-- The environment of frame `k`: the current one when `k` is the current
    frame's number, a caller's otherwise. -/
def frameEnv (st : State) (k : Nat) : Option (List (String × GoValue)) :=
  if k = st.frames.length then some st.env else nth? st.frames k

/-- Read the location `p`. -/
def readPtr (st : State) (p : Ptr) : Option GoValue := do
  let env ← frameEnv st p.frame
  readPath (← env.lookup p.var) p.path

/-- Write `v` to the location `p`, in the frame `p` names. -/
def writePtr (st : State) (p : Ptr) (v : GoValue) : Option State :=
  if p.frame = st.frames.length then do
    let env ← updVar st.env p.var (fun w => writePath w p.path v)
    some { st with env := env }
  else do
    let fr ← nth? st.frames p.frame
    let fr' ← updVar fr p.var (fun w => writePath w p.path v)
    let frames ← setNth? st.frames p.frame fr'
    some { st with frames := frames }

/-- A location: a frame location (`Ptr`), or heap cell `cell` of
    `State.heap` and a path into its value. A place resolves to one, and a
    pointer value is one: `.ptr` for a frame location, `.hptr` for a heap
    one. -/
inductive Loc where
  | frame (p : Ptr)
  | heap (cell : Nat) (path : List Step)

/-- The location one step further along the path. -/
def Loc.push : Loc → Step → Loc
  | .frame p, s => .frame { p with path := p.path ++ [s] }
  | .heap c path, s => .heap c (path ++ [s])

/-- The pointer value of a location, `&p` in Go. -/
def Loc.toValue : Loc → GoValue
  | .frame p => .ptr p
  | .heap c path => .hptr c path

/-- Read the location `l`. A cell past the end of the heap is a refusal. -/
def readLoc (st : State) : Loc → Option GoValue
  | .frame p => readPtr st p
  | .heap c path => do readPath (← nth? st.heap c) path

/-- Write `v` to the location `l`, keeping its type (`writePath`). -/
def writeLoc (st : State) : Loc → GoValue → Option State
  | .frame p, v => writePtr st p v
  | .heap c path, v => do
      let w ← writePath (← nth? st.heap c) path v
      let heap ← setNth? st.heap c w
      some { st with heap := heap }

/-! ## Zero values -/

mutual

/-- The Go zero value of a declared type, as `var x T` produces.

    `slice` is REFUSED rather than given an empty slice header. Go's zero
    value for a slice is `nil`, and the fragment has no nil slice: the nearest
    representable thing, `SliceRef.mk 0 0 0`, is a genuine zero-length slice
    over backing array 0, which `binVal`'s structural slice equality would
    then report as equal to a real empty slice over that array. Refusing keeps
    the model from quietly inventing a value Go does not have. `var x []byte`
    does not appear in the Go source this development embeds. -/
def zeroVal : GoType → Option GoValue
  | .byte | .uint8 => some (.u8 0)
  | .uint32 => some (.u32 0)
  | .uint64 => some (.u64 0)
  | .int8 => some (.i8 0)
  | .int32 => some (.i32 0)
  | .int64 | .int => some (.i64 0)
  | .slice _ => none
  -- `[n]T`: `n` zero values of `T`.
  | .array n t => do some (.arr (List.replicate n (← zeroVal t)))
  -- A struct: each field's zero value, in declaration order.
  | .strct fs => do some (.strct (← zeroFields fs))
  -- A pointer's zero value is `nil`, which the fragment does not have, for
  -- the reason given above for slices.
  | .ptr _ => none
  -- An `error`'s zero value is the nil error.
  | .error => some (.err none)
  -- A `bool`'s zero value is `false`.
  | .bool => some (.bool false)
  -- A `uint16`'s zero value is `0`.
  | .uint16 => some (.u16 0)

/-- The zero values of a struct's fields. -/
def zeroFields : List (String × GoType) → Option (List (String × GoValue))
  | [] => some []
  | (f, t) :: rest => do some ((f, ← zeroVal t) :: (← zeroFields rest))

end

/-! ## Heap slices

  A heap slice `hslice cell path off len cap` is a view of the array held in
  heap cell `cell` at `path` (see `GoValue`). It is made only by slicing a
  heap pointer to an array, by re-slicing a heap slice, by `make`, by a
  slice literal, or by `append`, so it always names a heap cell, which is
  never freed.
  Slicing a frame pointer is refused: a frame array whose address reaches
  a slice is declared on the heap (`varDeclHeap`), so a frame pointer here
  means the program was not set up that way, and evaluation stops rather
  than build a slice that could outlive its frame.

  Every element access checks the index against `len` (`i < len`), and the
  array access behind it checks `off + i` against the array's length.
  Re-slicing checks `lo ≤ hi ≤ cap`, Go's rule (for a slice an `append`
  grew, `cap` is a lower bound on the unknown capacity, and the same check
  refuses what that capacity would decide). Only `append` grows a slice;
  see "`append`" below. An
  out-of-range index or bound is a Go run-time panic; here it stops
  evaluation with no result (`none`, then `.typeError`), as an out-of-range
  index on a byte slice does.

  `len` and `cap` have type `int`, which is `int64` (A1); a length that does
  not fit is refused, though no array in the fragment comes near it. -/

/-- A length as a Go `int`, or `none` if it does not fit. -/
def intOfLen (n : Nat) : Option GoValue :=
  if n < 2 ^ 63 then some (.i64 (Int64.ofNat n)) else none

/-- Go `s[a:b]` on an already-evaluated operand: a heap slice, or a heap
    pointer to an array (`p[a:b]` for `p : *[N]T`). Anything else, a frame
    pointer included, is refused. -/
def sliceVal (st : State) : GoValue → Nat → Nat → Option GoValue
  | .hslice c path off _ cap, a, b =>
      if a ≤ b ∧ b ≤ cap then some (.hslice c path (off + a) (b - a) (cap - a))
      else none
  | .hptr c path, a, b => do
      match ← readLoc st (.heap c path) with
      | .arr es =>
          if a ≤ b ∧ b ≤ es.length then
            some (.hslice c path a (b - a) (es.length - a))
          else none
      | _ => none
  | _, _, _ => none

/-- The heap location of element `i` of a heap slice, after checking
    `i < len`. -/
def sliceElemLoc : GoValue → Nat → Option Loc
  | .hslice c path off len _, i =>
      if i < len then some (.heap c (path ++ [.idx (off + i)])) else none
  | _, _ => none

/-- Go `t(v)` for a pointer type `t`. The pointer is unchanged; the
    conversion is allowed only between pointers to arrays, and only when the
    value it points to has the array type `t` points to: the
    identical-underlying-type rule for the array types the fragment converts
    between. Any other pointer conversion is refused. -/
def convPtrVal (st : State) (t : GoType) (v : GoValue) : Option GoValue :=
  match t with
  | .ptr (.array n et) => do
      let z ← zeroVal (.array n et)
      let l ← match v with
        | .ptr q => some (Loc.frame q)
        | .hptr c path => some (Loc.heap c path)
        | _ => none
      let w ← readLoc st l
      if sameKind z w then some v else none
  | _ => none

/-- Elements `off`, …, `off + n - 1` of the array at heap cell `c`, `path`,
    or `none` if they are not all there. -/
def readRange (st : State) (c : Nat) (path : List Step) (off n : Nat) :
    Option (List GoValue) := do
  match ← readLoc st (.heap c path) with
  | .arr es => if off + n ≤ es.length then some ((es.drop off).take n) else none
  | _ => none

/-- Write `vs` to elements `k`, `k + 1`, … of the array at heap cell `c`,
    `path`, in order, each keeping its location's type (`writeLoc`). -/
def writeRange (c : Nat) (path : List Step) : State → Nat → List GoValue → Option State
  | st, _, [] => some st
  | st, k, v :: vs => do
      let st' ← writeLoc st (.heap c (path ++ [.idx k])) v
      writeRange c path st' (k + 1) vs

/-- Go `copy(dst, src)` on two heap slices: `min(len dst, len src)` elements
    are read from `src`, ALL before any is written, and then written to
    `dst` in order. So overlapping slices behave as if the elements went
    through a temporary, as Go specifies. Returns the state and the count. -/
def copyVal (st : State) : GoValue → GoValue → Option (State × Nat)
  | .hslice dc dp doff dlen _, .hslice sc sp soff slen _ => do
      let n := min dlen slen
      let vs ← readRange st sc sp soff n
      let st' ← writeRange dc dp st doff vs
      some (st', n)
  | _, _ => none

/-! ### `append`

  Go's `append` is two statements here, one for each form of the call (a
  decision of this file, which lowering follows): `appendTo lhs s xs` is
  `lhs = append(s, x1, …, xn)`, the elements listed, and `appendSpread lhs
  s src` is `lhs = append(s, src...)`. They are statements and not
  expressions because an `append` may allocate, as `make` does, and writes
  the heap. The left-hand side is written as a call's result is
  (`writeResult`), so a plain local not yet bound is bound to the result.

  Go's meaning, from the spec: with `n` values appended to `s`, if
  `len(s) + n ≤ cap(s)` the values are written into `s`'s array after its
  first `len(s)` elements and the result is `s` with its length extended by
  `n`, sharing the array; otherwise a new array holds `s`'s elements and
  then the values, and the result is a slice of it. `appendVal` does
  exactly that, and the new array is a fresh heap cell, never freed.

  Every appended value is evaluated, or read, before any is written. For
  `appendSpread` the elements of `src` are all read first, so a `src` that
  overlaps the part of `s`'s array being written behaves as if copied
  through a temporary, as gc's `memmove` does. A value goes into a heap
  cell, so it must hold no frame pointer, and it must have the kind of the
  slice's elements (`sameKind` with an element of `s`'s array). A bare
  untyped constant among `appendTo`'s elements takes the element type, as
  Go gives it, from an element of the array. Over an empty array (from
  `make([]T, 0)`, an empty slice literal or a harness's empty cell) the
  array carries no element type, so nothing
  ties a listed element to it: `appendTo` with any element there is
  refused. `appendSpread` there is allowed, its values all of one kind,
  the kind of its source slice's elements (what `Sum` does: `append(in,
  hash[:n]...)` onto an empty `in`); it relies on the source and `s` having
  one element type, as Go's type checker guarantees. An `s` or `src` that
  is not a heap slice is refused.

  ### A grown slice's capacity is UNKNOWN, and depending on it is refused

  The spec says only that a grown array is "sufficiently large"; gc's
  runtime (`growslice`) chooses its capacity by a growth policy (double the
  old capacity up to 256 elements, then about 1.25 times, the result
  rounded up to an allocator size class). The model does not reproduce that
  policy. Instead it never gives a value that depends on it: the capacity
  of a slice an `append` grew is UNKNOWN to the model, and every operation
  whose result could depend on it is refused (no result, never a value).

  Representation (a decision of this file; `GoValue` is unchanged): a grown
  array is held in its fresh heap cell under the reserved struct field
  `grownField` (`"%grown"`, which no Go field name can be), and the result
  is `hslice cell [.fld grownField] 0 n n`. A heap slice whose path starts
  at that field (`grownPath`) is CAPACITY-UNKNOWN, and so is every slice
  re-sliced from it, since re-slicing keeps the path. For such a slice the
  `cap` field is not its capacity but a LOWER BOUND on it: gc's array holds
  at least the `n` elements the growth put there, and the model's cell
  holds exactly those `n`, with the same values. The slices that existed
  before keep their representation and their meaning: `cap` is the
  capacity.

  So, for a capacity-unknown slice:

  * `cap(s)` is refused (`evalExpr`'s `cap` case);
  * an `append` that fits within the lower bound (`len + k ≤ cap`) writes
    in place, as gc does whatever capacity it chose, since gc's capacity is
    at least the bound; an `append` that does not is refused, since gc
    might write in place or grow (`appendVal`). Appending nothing always
    fits;
  * slicing `s[a:b]` is allowed for `b` up to the lower bound, which every
    capacity gc could have chosen allows, and refused past it
    (`sliceVal`'s existing `b ≤ cap` check is exactly this);
  * reading elements, `len`, `range`, `copy` (which reads and writes only
    within `len`), spreading it into another `append`, and passing it on
    are unaffected.

  Every value the model then gives agrees with gc's: the elements and
  length of every `append` result, within capacity and beyond it, with the
  old slice and its array unchanged after a growth in both
  (tools/goprobe-append). A program that appends twice onto one grown slice
  past its length (the probe's `afterGrowth`, where gc's two results share
  spare capacity) is refused. -/

/-- The reserved struct field a grown array is held under: see "A grown
    slice's capacity is UNKNOWN". `%` cannot occur in a Go identifier. -/
def grownField : String := "%grown"

/-- Is this heap-slice path that of a grown array, whose capacity the model
    does not know? -/
def grownPath : List Step → Bool
  | .fld f :: _ => f == grownField
  | _ => false

/-- The array a heap slice's view is into: the elements at heap cell `c`,
    `path`. -/
def sliceArray (st : State) (c : Nat) (path : List Step) : Option (List GoValue) := do
  match ← readLoc st (.heap c path) with
  | .arr es => some es
  | _ => none

/-- Do the values to append fit the slice: none holds a frame pointer, and
    all have the kind of `ref`, an element of the slice's array, or when the
    array is empty (`ref = none`) one kind among themselves. The empty case
    is reached only by `appendSpread` (values of its source's one element
    type) and an empty `appendTo`: `evalStmt` refuses `appendTo` with any
    element over an empty array. -/
def appendKindOk (ref : Option GoValue) (vs : List GoValue) : Bool :=
  !vs.any GoValue.hasPtr &&
    match ref with
    | some r => vs.all (sameKind r)
    | none =>
        match vs with
        | [] => true
        | v :: rest => rest.all (sameKind v)

/-- An element of the array a heap slice views, to take the element kind
    from: its first, or `none` when the array is empty. `none` (the outer
    one) for a value that is not a heap slice. -/
def sliceElemRef (st : State) : GoValue → Option (Option GoValue)
  | .hslice c path _ _ _ => do some (← sliceArray st c path).head?
  | _ => none

/-- `append(s, vs…)`, with `s` an already-evaluated heap slice and `vs` the
    values to append, already evaluated and checked (`appendKindOk`): the
    result slice and the state after it. Within capacity the values are
    written after `s`'s elements in its own array (`writeRange`, each write
    keeping its location's type) and the result shares that array. Beyond
    it, a slice whose capacity is unknown is refused; otherwise a fresh cell
    holds `s`'s elements and then `vs` under `grownField`, and the result is
    all of it, capacity-unknown with lower bound its length. See "A grown
    slice's capacity is UNKNOWN". -/
def appendVal (st : State) : GoValue → List GoValue → Option (GoValue × State)
  | .hslice c path off len cap, vs =>
      if len + vs.length ≤ cap then do
        let st' ← writeRange c path st (off + len) vs
        some (.hslice c path off (len + vs.length) cap, st')
      else if grownPath path then none
      else do
        let old ← readRange st c path off len
        some (.hslice st.heap.length [.fld grownField] 0 (len + vs.length) (len + vs.length),
              { st with heap := st.heap ++ [.strct [(grownField, .arr (old ++ vs))]] })
  | _, _ => none

/-- The number of iterations of `range` over an already-evaluated operand:
    an array value or a heap slice. -/
def rangeLen : GoValue → Option Nat
  | .arr es => if es.length < 2 ^ 63 then some es.length else none
  | .hslice _ _ _ len _ => if len < 2 ^ 63 then some len else none
  | _ => none

/-- The value of `range`'s second variable at iteration `k`, in state `st`.
    For an array it is element `k` of the operand's value, taken before the
    loop: Go's `range` over an array iterates over a copy of it. For a heap
    slice it is element `k` read in the current state, so a write the body
    made to a later element is seen, as in Go. -/
def rangeElem (ev : GoValue) (k : Nat) (st : State) : Option GoValue :=
  match ev with
  | .arr es => nth? es k
  | .hslice c path off _ _ => readLoc st (.heap c (path ++ [.idx (off + k)]))
  | _ => none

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

mutual

/-- Go expression evaluation. Total in Lean, partial as a model of Go:
    `none` means the expression is outside the fragment or ill-typed under the
    fragment's leaf-determined typing rule. Never means "unimplemented".

    The literal-coercion rule (see the note above `coerceLit`) is implemented
    in the `.bin` and `.min2` cases: when exactly one operand is syntactically
    a `.lit`, the other is evaluated first and its type is given to the
    literal. When both are literals, neither can type the other and the result
    is `none` — this is leaf-determined typing.

    Mutual with `resolvePlace`, which turns an addressable place into the
    location it names; `addr` and `load` are the two expressions that use
    it. `newObj` and `global` are `none` here: see the header, and
    `evalRhs`. -/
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
          -- two untyped constants, neither can type the other.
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
      -- An element of a heap slice, checked against `len` (see "Heap
      -- slices").
      | .hslice _ _ _ _ _ => do readLoc st (← sliceElemLoc sv n)
      -- `p[i]` for `p : *[N]T`: element `i` of the array `p` points to,
      -- checked against the array's length when it is read.
      | .ptr q => readLoc st (Loc.push (.frame q) (.idx n))
      | .hptr c path => readLoc st (Loc.push (.heap c path) (.idx n))
      | _ => none
  | .len s => do
      match ← evalExpr st s with
      -- Go's `len` has type `int`, which is `int64` on a 64-bit target (A1).
      | .sl r => some (.i64 (Int64.ofNat r.len))
      | .hslice _ _ _ len _ => intOfLen len
      | _ => none
  | .cap s => do
      match ← evalExpr st s with
      -- A grown slice's capacity is unknown, and `cap` of it is refused
      -- (see "A grown slice's capacity is UNKNOWN").
      | .hslice _ path _ _ cap => if grownPath path then none else intOfLen cap
      | _ => none
  -- `s[lo:hi]`: both bounds are counts, like an index (see "Heap slices").
  | .slice s lo hi => do
      let sv ← evalExpr st s
      let a ← natOperand lo (evalExpr st lo)
      let b ← natOperand hi (evalExpr st hi)
      sliceVal st sv a b
  | .errNew m => some (.err (some m))
  | .errNil => some (.err none)
  -- `true` and `false`: Go's predeclared constants of type `bool`. Unlike an
  -- integer constant they need no sibling to type them, since `bool` is the
  -- only type they can have in the fragment.
  | .boolLit b => some (.bool b)
  -- The nil pointer: a value, which names no location, so `resolvePlace`
  -- gives none for a dereference of it (Go's nil-dereference panic).
  | .nilPtr => some .nilPtr
  -- `t(e)` as an `error`, `t` a declared type over an integer: the integer
  -- value of `e` (which lowering writes as a conversion to the underlying
  -- type) under the type's name. Anything but an integer is refused.
  | .errOf t e => do
      match ← evalExpr st e with
      | .u8 v => some (.errVal t (.u8 v))
      | .u32 v => some (.errVal t (.u32 v))
      | .u64 v => some (.errVal t (.u64 v))
      | .i8 v => some (.errVal t (.i8 v))
      | .i32 v => some (.errVal t (.i32 v))
      | .i64 v => some (.errVal t (.i64 v))
      | _ => none
  | .convPtr t e => do convPtrVal st t (← evalExpr st e)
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
  -- `&p`: the location `p` names, as a pointer value, once the location is
  -- known to exist. Go panics on `&a[i]` with `i` out of range when the
  -- address is taken, whether or not the pointer is ever used, so the
  -- location is read here and the value discarded; an index past the end, a
  -- missing field, an unbound variable or a cell past the end of the heap
  -- gives no result.
  | .addr p => do
      let q ← resolvePlace st p
      let _ ← readLoc st q
      some q.toValue
  -- The value at the location `p` names.
  | .load p => do readLoc st (← resolvePlace st p)
  -- `new(T)` allocates and `global x` reads the package variable table: each
  -- is allowed only as a whole right-hand side, where `evalRhs` evaluates
  -- it. Anywhere else it is refused.
  | .newObj _ => none
  | .global _ => none
  -- `make` allocates, like `new`, so it too is only a whole right-hand side;
  -- so does a slice literal.
  | .makeSlice _ _ => none
  | .sliceLit _ _ => none
  -- A struct literal: each field's value, in order. A bare untyped constant
  -- has no type here, as anywhere else without a sibling.
  | .strctLit fs => do some (.strct (← evalFields st fs))

/-- The location a place names, without reading it. `var x` is `x` in the
    CURRENT frame; `deref e` is wherever the pointer `e` evaluates to points,
    which may be a caller's frame or a heap cell. An index is read as a
    `Nat`, as for slices; it is not checked against the array's length here.
    It is checked when the location is read or written, and when its address
    is taken: `&p` (`evalExpr`'s `.addr` arm) reads the location and gives
    no result unless it exists. -/
def resolvePlace (st : State) : GoPlace → Option Loc
  | .var x => some (.frame ⟨st.frames.length, x, []⟩)
  | .idx p i => do
      let q ← resolvePlace st p
      let n ← natOperand i (evalExpr st i)
      some (q.push (.idx n))
  | .fld p f => do
      let q ← resolvePlace st p
      some (q.push (.fld f))
  | .deref e => do
      match ← evalExpr st e with
      | .ptr q => some (.frame q)
      | .hptr c path => some (.heap c path)
      -- A dereference of the nil pointer, to read or to store, names no
      -- location: the run stops, where Go panics.
      | .nilPtr => none
      | _ => none
  -- `s[i]` for a heap slice `s`: a heap location, after checking `i < len`.
  | .sliceIdx s i => do
      sliceElemLoc (← evalExpr st s) (← natOperand i (evalExpr st i))

/-- The fields of a struct literal, each evaluated in order. -/
def evalFields (st : State) : List (String × GoExpr) → Option (List (String × GoValue))
  | [] => some []
  | (f, e) :: fs => do
      let v ← evalExpr st e
      let vs ← evalFields st fs
      some ((f, v) :: vs)

end

/-! # Statements

  Everything below this point is statement execution, the counted
  loop, and `runFn`. The expression layer above is unchanged.

  ## Two channels, not one

  `evalExpr` returns `Option GoValue` and has no way to say "the Go program
  panicked" as distinct from "this expression is outside the fragment". The
  statement layer does have that distinction, because `ifPanic` models a
  literal `panic(...)` call in the Go source, and a panic is MODELLED
  BEHAVIOUR here rather than a precondition: `ConstantTimeCopy` of two
  slices of different lengths has a defined result, namely a panic, and the
  model says so.

  So `GoPanic` is used with a fixed reading:

  * `GoPanic.msg s` — the Go source executed `panic(s)`. This is the only
    thing that produces it, and it is produced by nothing else.
  * `GoPanic.typeError` — the fragment refuses the program. Either an
    expression returned `none` (ill-typed, or outside the fragment), or a
    statement rule below refused. It is deliberately NOT subdivided: an
    out-of-bounds index, for instance, is a genuine Go run-time panic, but
    `evalExpr` already collapses it to `none` when it appears in an
    expression, so reporting it as a message panic when it appears as an
    assignment target would make the same Go fault report two different ways
    depending on where it sat. One reading, consistently.

  A caller that sees `.ok` is therefore entitled to the same guarantee the expression evaluator
  established for `some`: the Go program ran to completion, and the value is
  what Go would have produced.

  ## Variable scoping

  `State.env` is an association list searched front-to-back, so a `define`
  prepends and shadows. Three rules follow, and each is a decision:

  * `define x e` (Go `x := e`) always prepends. It declares a new variable
    even when `x` is already bound, which is Go's block-scoping behaviour.
  * `assign x e` (Go `x = e`) updates the FIRST binding of `x` in place and
    FAILS if there is none. Go rejects an assignment to an undeclared
    variable at compile time, so refusing here catches a transliteration that
    dropped a declaration, rather than silently creating a variable.
  * `compound op x e` (Go `x op= e`) is defined as `assign x (bin op (var x)
    e)`. Desugaring rather than reimplementing means the literal-coercion
    rule applies to `v |= 1` exactly as it does to `v = v | 1`; there is no
    second copy of that rule to drift. Go evaluates the left operand once,
    which is automatic here because `var x` is a pure lookup. -/

/-- How control left a statement. `returned none` is a `return` with no
    value, which is NOT the same as `fallthrough`: it stops the statement
    list. `evalStmts` collapses the two, because at a function boundary both
    mean "no value was produced"; the distinction only matters while a
    statement list is still being walked, which is where `Flow` lives.

    `broke` is a `break`. It stops the statement list, like a return, until
    it reaches the list holding the innermost loop: a loop whose body broke
    stops iterating and reports `broke` itself, and `evalStmtList`, seeing
    `broke` from a LOOP statement, carries on with the next statement. So a
    `break` leaves exactly one loop. A `broke` that reaches a function
    boundary, a `break` outside any loop, is a refusal (`evalStmts`). -/
inductive Flow where
  | fallthrough
  | returned (v : Option GoValue)
  | broke
  deriving DecidableEq, Repr

/-- Lift `evalExpr`'s refusal into the statement layer's panic channel. See
    the note above on why every refusal is `typeError`. -/
def reqVal {α : Type} : Option α → Except GoPanic α
  | some a => .ok a
  | none => .error .typeError

/-- Refuse a value that contains a frame pointer, where it would be stored:
    no frame pointer is ever held in a variable or a location (see "Where
    this agrees with Go" in the Locations section). A heap pointer is let
    through: a heap cell is never freed, so storing a pointer to one is
    safe. -/
def reqNoPtr (v : GoValue) : Except GoPanic GoValue :=
  if v.hasPtr then .error .typeError else .ok v

/-- Refuse a returned value with a pointer into the returning function's own
    frame or above, which would dangle once it returns. A pointer into a
    caller's frame, such as a receiver, is returned. -/
def reqRet (st : State) (v : GoValue) : Except GoPanic GoValue :=
  if v.ptrsBelow st.frames.length then .ok v else .error .typeError


/-! ## Right-hand sides that change the state

  `newObj t` (`new(t)`) appends a new heap cell holding `t`'s zero value and
  evaluates to an `hptr` to it; the cell's number is the heap's length
  before the append, so two allocations are always two cells. `global x` is
  an `hptr` to package variable `x`'s cell, and `none` for a name that is
  not a package variable. Both are evaluated only here, as a whole
  right-hand side; `evalExpr` refuses them (see the header). Any other
  expression is `evalExpr`'s, with the state unchanged.

  `sliceLit t es` evaluates its elements left to right, in the state before
  it, and appends a new cell holding them as an array, with a heap slice of
  all of it as its value: so each evaluation is a new array, shared with
  nothing, as Go builds the slice of a variadic call's trailing arguments.
  The elements go into a heap cell, so an element holding a frame pointer
  is refused (as `reqNoPtr` refuses one); they must all be of one kind, and
  of `t`'s when `t` has a zero value. An empty literal is refused: Go
  passes `nil` for no trailing arguments, which no value models. -/

/-- The elements of a slice literal, each evaluated in order; `none` if one
    does not evaluate or holds a frame pointer. -/
def evalElems (st : State) : List GoExpr → Option (List GoValue)
  | [] => some []
  | e :: es => do
      let v ← evalExpr st e
      if v.hasPtr then none
      else do
        let vs ← evalElems st es
        some (v :: vs)

/-- A whole right-hand side: its value and the state after it. -/
def evalRhs (st : State) : GoExpr → Option (GoValue × State)
  | .newObj t => do
      let v ← zeroVal t
      some (.hptr st.heap.length [], { st with heap := st.heap ++ [v] })
  | .global x => do
      let c ← st.globals.lookup x
      some (.hptr c [], st)
  -- `make([]t, k)`: a fresh cell holding `k` zero values of `t`, and a heap
  -- slice over all of it.
  | .makeSlice t k => do
      let z ← zeroVal t
      some (.hslice st.heap.length [] 0 k k,
            { st with heap := st.heap ++ [.arr (List.replicate k z)] })
  -- A slice literal: a fresh cell holding its elements, and a heap slice
  -- over all of it (see the note above).
  | .sliceLit t es => do
      let vs ← evalElems st es
      match vs with
      | [] => none
      | v :: rest =>
          let ok := match zeroVal t with
            | some z => vs.all (sameKind z)
            | none => rest.all (sameKind v)
          if ok then
            some (.hslice st.heap.length [] 0 vs.length vs.length,
                  { st with heap := st.heap ++ [.arr vs] })
          else none
  | e => (evalExpr st e).map (fun v => (v, st))

/-- Update the first binding of `x` to `v`, or `none` if `x` is not bound or
    if `v` does not have the type `x` already has.

    **The type check is load-bearing.** Go's `x = e` requires `e` to have
    `x`'s type, and without the check a `compound` desugaring would fabricate
    a value of the wrong type into a declared variable: `v <= 1` evaluates to
    `GoValue.bool` (comparisons yield bools), so `compound .lt "v" e`
    on a `uint8` `v` would quietly rebind `v` to a bool. Go has no `<=`
    assignment operator, so that cannot arise from real source — but a
    grammar bug could emit it, and the model must refuse rather than change a
    variable's type mid-function.

    LENGTH-PRESERVING, which the loop's scope restoration below relies on. -/
def envSet : List (String × GoValue) → String → GoValue →
    Option (List (String × GoValue))
  | [], _, _ => none
  | (y, w) :: rest, x, v =>
      if y == x then (if sameKind w v then some ((y, v) :: rest) else none)
      else (envSet rest x v).map (fun rest' => (y, w) :: rest')

/-! ## The loop bound and its type

  **This is a hand-off from the expression evaluator, and it determines the loop's shape.**

  `len(x)` evaluates to `GoValue.i64`, because Go's `len` has type `int` and
  `int` is `int64` on a 64-bit target (Prelude A1). The Go source writes

      for i := 0; i < len(x); i++

  in which `i` is an untyped constant `0` taking its type from the comparison
  against `len(x)`, i.e. `int`. So Go's loop counter here IS an `int`, and
  `forCount` binds it as `GoValue.i64`. Binding it as `i32` would make
  `i < len(x)` ill-typed — `binVal` requires both operands to carry the same
  `GoValue` constructor — and the body's `x[i]` would still work, because an
  index is read as a bare `Nat`. The failure would therefore show up only in
  a comparison, which is exactly the kind of near-miss worth being explicit
  about rather than patching `evalExpr` to tolerate.

  The bound is accordingly required to be an `int` too. A `uint32` bound is
  refused, not coerced, because `i < bound` in Go requires `bound` to have
  `i`'s type. This is not pedantry: it is what stops a transliteration from
  acquiring a silently different counter type. -/

/-- The iteration count of `for i := 0; i < bound; i++`, from the bound's
    already-evaluated value.

    Requires an `int` (`GoValue.i64`): see the note above. A NEGATIVE bound
    gives zero iterations rather than a refusal, because that is what Go
    does — `i := 0` already fails `i < bound` on the first test. `len` is
    never negative, so this arm is reachable only from a hand-written bound. -/
def loopBound : GoValue → Option Nat
  | .i64 v => some (if v.toInt < 0 then 0 else v.toInt.toNat)
  | _ => none

/-! ### Static analysis

  `GoExpr.vars`, `GoStmt.assigned` and `GoStmt.assignedList` used to live
  here. They are not semantics — they inspect syntax without evaluating it —
  so they are in `Go/Analysis.lean`, which this file imports. -/


/-- Drop the bindings a loop iteration introduced, keeping the last
    `outerLen` entries. Correct because `define` only ever PREPENDS and
    `envSet` is length-preserving, so an iteration's env is exactly its
    new bindings in front of the outer env with any in-place updates
    applied. Updates to outer variables therefore survive the iteration
    and the iteration's own declarations do not. -/
def scopeOut (outerLen : Nat) (env : List (String × GoValue)) :
    List (String × GoValue) :=
  env.drop (env.length - outerLen)

/-! ## Termination

  **The loops are the only things in this file that are not obviously
  terminating, and they are made structural rather than well-founded.** The
  counted loop is described first; the condition loop, which is the one that
  needs fuel that can run out, after it.

  The naive shape — a mutual group of `evalStmt`, `evalStmtList` and a loop
  function recursing on `Nat` fuel — is not structurally recursive on any one
  argument: the loop function recurses on its fuel while also calling
  `evalStmtList` on the loop body, and no single argument decreases in both
  calls. That shape needs a lexicographic `termination_by (sizeOf body, fuel)`.

  It is avoided by lifting the `Nat` recursion OUT of the mutual group.
  `iterate` below is a plain structural recursion on its own `Nat`, is defined
  before the group, and knows nothing about statements: it is parameterised by
  the step to run. `evalStmt`'s `forCount` case then hands it a step that
  calls `evalStmtList body`, where `body` is a direct subterm of the
  `forCount` statement being matched. So the mutual group recurses
  structurally on `GoStmt`/`List GoStmt` alone, `iterate` recurses
  structurally on `Nat` alone, and neither needs `termination_by`, `partial`,
  or a fuel argument that could run out.

  For the counted loop the fuel is exactly the bound, so it never runs out:
  a `forCount` or `forRange` never gives an "out of fuel" result of its
  own (a `forCond` in its body may, from the loop fuel below).

  ### The condition loop and its loop fuel

  `forCond c body`, Go's `for c { body }`, has no bound to count: Go runs it
  until `c` is false, which may be never. It is made total the same way, by
  `iterCond` below, a structural recursion on a `Nat` defined before the
  mutual group and handed a step that calls `evalStmtList body`. That `Nat`
  is the LOOP FUEL, and here it can run out: each iteration spends one unit,
  and when the condition is still true with no unit left, evaluation stops
  with `GoPanic.outOfFuel` (Go/Value.lean), the outcome a call already gives
  when the call fuel is spent. It is an error, never a value: it says
  nothing about what the Go program does, only that more fuel is needed. A
  loop that runs `k` iterations succeeds with `k` units or more and stops
  with `.outOfFuel` with fewer; with enough fuel the result is Go's.

  WHERE THE LOOP FUEL COMES FROM (a decision of this file): it is a
  PARAMETER, `fuel`, of `evalStmt`, `evalStmtList` and `evalStmts`, placed
  after `calls` and defaulting to `defaultLoopFuel` (2^32). It is passed
  unchanged into every nested statement list of the same function body, so
  each `forCond` that runs there is given the whole `fuel` afresh, nested
  ones included: it bounds the iterations of each loop run, not a total
  over the run. It is not a field of `State`, so no state changes when a
  loop runs and every statement but `forCond` ignores it; and it is not the
  call fuel, which `Calls` (Go/Program.lean) keeps to itself. A caller that
  names no fuel gets the default, which is how `runFn` and the program
  runner of Go/Program.lean run: they pass none.

  A CALL DOES NOT PASS IT ON. `Calls` takes no loop fuel, and Go/Program.lean
  runs a callee's body with `evalStmts` naming none, so the condition loops
  inside a called function get the default loop fuel, `defaultLoopFuel`,
  whatever fuel the caller's statement list was given. -/

/-- Run `step` `n` times from state `st`, threading the state and passing the
    iteration index, which starts at `k`. Stops early on a `return`; a panic
    propagates through the `Except`. Stops early on a `break` too, and
    reports `broke`; see `Flow`.

    Structurally recursive on `n`. Deliberately generic in `step`, so that the
    statement evaluator below stays structurally recursive on syntax alone —
    see the note above. -/
def iterate (step : Nat → State → Except GoPanic (State × Flow))
    (k : Nat) : Nat → State → Except GoPanic (State × Flow)
  | 0, st => .ok (st, .fallthrough)
  | n + 1, st => do
      match ← step k st with
      | (st', .returned v) => .ok (st', .returned v)
      | (st', .fallthrough) => iterate step (k + 1) n st'
      | (st', .broke) => .ok (st', .broke)

/-- The loop fuel a condition loop is given when the caller names none:
    2^32 iterations. See "The condition loop and its loop fuel" above. -/
def defaultLoopFuel : Nat := 2 ^ 32

/-- Run a condition loop with `n` units of loop fuel from state `st`: test
    `cond`; when it is false the loop is done, with the state as it is; when
    it is true, run `step`, spending one unit, and go round again. Stops
    early on a `return` or a `break`, as `iterate` does; a panic, or a
    condition that is not a `bool`, propagates through the `Except`. With the
    condition true and no fuel left it gives `GoPanic.outOfFuel`, never a
    value.

    The condition is tested BEFORE the fuel is: a loop whose condition is
    false needs no fuel to finish, so a loop that runs `k` iterations needs
    exactly `k` units. Structurally recursive on `n`, and generic in `cond`
    and `step`, for the same reason as `iterate`. -/
def iterCond (cond : State → Except GoPanic Bool)
    (step : State → Except GoPanic (State × Flow)) :
    Nat → State → Except GoPanic (State × Flow)
  | 0, st => do
      if ← cond st then .error .outOfFuel else .ok (st, .fallthrough)
  | n + 1, st => do
      if ← cond st then
        match ← step st with
        | (st', .returned v) => .ok (st', .returned v)
        | (st', .fallthrough) => iterCond cond step n st'
        | (st', .broke) => .ok (st', .broke)
      else .ok (st, .fallthrough)

/-! ## The statement evaluator

  ### `forCount` evaluates its bound ONCE, before the loop

  `forCount i bound body` is Go's `for i := 0; i < bound; i++ { body }`. Go
  re-evaluates `i < bound` on every iteration; this model evaluates `bound`
  once and runs the body that many times. THE TWO AGREE ONLY WHEN THE BODY
  CANNOT CHANGE `bound`'s VALUE, and that is a real assumption, not a
  formality — for `for i := 0; i < len(x); i++`, re-slicing `x` inside the
  body would change `len(x)` mid-loop and Go would respect the change while
  this model would not.

  **The assumption is enforced, not just documented.** Before the bound is
  evaluated, `forCount` refuses the loop unless `loopBoundSafe i bound body`
  holds (`Go/Analysis.lean`). That predicate closes BOTH routes by which a
  body could move a bound:

  1. **By name** — the body rebinds, via `assign` or `compound`, a variable
     the bound reads (`bound.vars`), or rebinds the counter `i` itself, which
     would mean the loop is not the counted loop being modelled.
  2. **Through the store** — the bound reads a backing array and the body
     writes one.

  Route 1 alone is NOT sufficient, and it is worth being precise about why,
  because an earlier version of this guard checked only route 1 and was
  unsound. `GoStmt.assignedList` deliberately does not count an `assignIdx`,
  since a write through a slice changes the array's CONTENTS and not its
  header — so `len(x)` is untouched, which is what lets `ConstantTimeCopy`
  write `x[i]` inside a loop bounded by `len(x)`. But a bound of the form
  `int(uint32(x[0]))` READS the array, and then the same `assignIdx` does
  move it: with array 0 holding `#[3,2,3,4]` the model would run three
  iterations where Go runs one. Route 2 is exactly that case.

  The asymmetry that makes the pair usable is that `len` does not read the
  store — it reads the slice header out of the environment — so a `len` bound
  trips neither route and `ConstantTimeCopy` still passes. No embedded
  function has a store-reading bound, so route 2 is free in practice and is
  deliberately strict.

  Both routes over-approximate, so a refusal is the worst outcome; neither can
  wrongly accept. Within the current fragment the pair is exhaustive, because
  a bound's value is a function of the environment and the store alone and
  these are the only two ways a body can change either. That exhaustiveness is
  a claim about THIS fragment, not a general theorem: the fragment has no
  re-slicing and no `append`. If a later change adds either, this guard is
  where the assumption must be re-examined. `GoStmt.assigned` and
  `GoStmt.writesStore` are each written as a total match over every
  constructor so that adding one forces a decision at both.

  Pointers and calls were re-examined when they were added: a write through a
  pointer and a call can change a variable without naming it, so a body that
  contains one (`GoStmt.writesIndirectList`) is admitted only when no such
  write can reach the bound or the counter: the bound is a constant, or it
  reads no location and the body takes the address of none of its
  variables, and in either case the body never takes the counter's address
  (`loopBoundSafe`). A write to a place rooted at a local counts as
  rebinding that local, and any write to a location counts as a store write
  against a bound that loads from one.

  Heap slices were re-examined in the same way. Re-slicing is an expression,
  so a body can change a slice's `len` only by assigning the name that holds
  it, which route 1 sees. A write to a heap slice's element (a `sliceIdx`
  place, or `copy`) changes a heap cell and no variable, and is counted both
  as a store write and as an indirect write. `forRange` and `store2` are
  walked like the statements they generalise.

  `append` and the n-way forms were re-examined in the same way. An
  `append` changes a slice's `len` only through the name its result is
  written to, which route 1 sees (`appendTo` and `appendSpread` count their
  left-hand side's root as assigned); its writes into an array, in place,
  and its allocation change heap cells and no variable, and are counted as
  store writes and indirect writes. `storeN` is walked like `store2`, each
  target's root assigned, and `defineN`, like `define`, only declares.

  ### The counter's type is `int`

  `i` is bound to `GoValue.i64` at each iteration, because Go's `i := 0`
  against `i < len(x)` makes `i` an `int`, and `len` is `int`. See the note
  above `loopBound`.

  ### Scope

  `i` and anything the body `define`s are scoped to the iteration: the
  environment is cut back to its pre-iteration length after each one, so a
  `define` cannot leak out and `i` is not visible after the loop. Assignments
  to variables declared outside the loop DO survive — which is the whole point
  of `ConstantTimeCompare`'s accumulator `v`. -/

/-! ## Calls

  A call statement evaluates its arguments and hands them to a `Calls`
  function, which runs the callee and returns the value it returned, if any,
  with the caller's state after the call. `call` discards the value and
  `callTo` writes it to a location. The statement evaluator does not know
  how functions are looked up or how deep calls may go: `Go/Program.lean`
  supplies a `Calls` built from a program table and fuel. `Calls.none`
  refuses every call, so a statement list evaluated without a program
  behaves as it did before calls existed. -/

/-- How a call statement is run: callee name, argument values and the
    caller's state, to the value the callee returned (`none` for no value)
    and the caller's state after the call. -/
abbrev Calls := String → List GoValue → State → Except GoPanic (Option GoValue × State)

/-- No functions: every call is refused. -/
def Calls.none : Calls := fun _ _ _ => .error .typeError

/-- Evaluate call arguments left to right. A bare untyped constant has no
    type here, as anywhere else without a sibling, and is refused. -/
def evalArgs (st : State) : List GoExpr → Option (List GoValue)
  | [] => some []
  | e :: es => do
      let v ← evalExpr st e
      let vs ← evalArgs st es
      some (v :: vs)

/-- Evaluate `callTo` arguments left to right, each a whole right-hand side
    (`evalRhs`), so an argument may be `new(T)` or a package variable. The
    state is threaded through, so each allocation gets its own cell, in
    argument order. -/
def evalRhsArgs (st : State) : List GoExpr → Option (List GoValue × State)
  | [] => some ([], st)
  | e :: es => do
      let (v, st1) ← evalRhs st e
      let (vs, st2) ← evalRhsArgs st1 es
      some (v :: vs, st2)

/-! ## `math/bits`

  `bits.Mul64`, `Add64` and `Sub64` take `uint64` arguments and return two
  `uint64` results. An argument that is a bare untyped constant takes the
  parameter type `uint64`, as Go gives it (`bits.Mul64(x11,
  0xffffffff00000001)`); any other argument must evaluate to a `uint64`.
  The functions themselves are the declared stand-ins of Go/Bits.lean. -/

/-- One `uint64` argument of a `math/bits` call. -/
def u64Arg (st : State) (e : GoExpr) : Option UInt64 :=
  match litLike e with
  | some n =>
      match coerceLit n (.u64 0) with
      | some (.u64 v) => some v
      | _ => none
  | none =>
      match evalExpr st e with
      | some (.u64 v) => some v
      | _ => none

/-- The `uint64` arguments of a `math/bits` call, left to right. -/
def u64Args (st : State) : List GoExpr → Option (List UInt64)
  | [] => some []
  | e :: es => do
      let v ← u64Arg st e
      let vs ← u64Args st es
      some (v :: vs)

/-- Apply a `math/bits` function to its arguments; `none` on a wrong arity. -/
def applyBuiltin : Builtin → List UInt64 → Option (UInt64 × UInt64)
  | .mul64, [x, y] => some (bitsMul64 x y)
  | .add64, [x, y, c] => some (bitsAdd64 x y c)
  | .sub64, [x, y, b] => some (bitsSub64 x y b)
  | _, _ => none

/-- Resolve assignment targets to locations, left to right; `none` is `_`. -/
def resolveTargets (st : State) : List (Option GoPlace) → Option (List (Option Loc))
  | [] => some []
  | none :: ts => do some (none :: (← resolveTargets st ts))
  | some p :: ts => do
      let q ← resolvePlace st p
      let qs ← resolveTargets st ts
      some (some q :: qs)

/-- Write `v` to a target; `_` discards it. -/
def writeTarget (st : State) : Option Loc → GoValue → Option State
  | none, _ => some st
  | some p, v => writeLoc st p v

/-- Write the value a call returned to `callTo`'s left-hand side, resolved
    before the call: `none` discards whatever came back, including nothing.
    Otherwise there must be a value. A plain local not yet bound in the
    current frame is bound to it, as a fresh declaration; that is how a
    lifted call's temporary receives a result, including a pointer for
    which no zero value could have declared it. Such a binding is checked
    as a returned value is (`reqRet`): a pointer into a frame below the
    current one is allowed, as the temporary dies with the frame, and a
    pointer into the current frame is not. Every other target is a write to
    an existing location and refuses a frame pointer (`reqNoPtr`). -/
def writeResult (st : State) (lhs : Option GoPlace) (q : Option Loc)
    (r : Option GoValue) : Except GoPanic State :=
  match lhs, q with
  | none, _ => .ok st
  | some (.var x), some q =>
      match st.env.lookup x with
      | none => do
          let v ← reqRet st (← reqVal r)
          .ok { st with env := (x, v) :: st.env }
      | some _ => do
          let v ← reqNoPtr (← reqVal r)
          reqVal (writeLoc st q v)
  | some _, some q => do
      let v ← reqNoPtr (← reqVal r)
      reqVal (writeLoc st q v)
  | some _, none => .error .typeError

/-- One listed element of `append(s, x, …)`: a bare untyped constant takes
    the element type from `ref`, an element of `s`'s array, and is refused
    when there is none; anything else is evaluated. See "`append`". -/
def appendElem (st : State) (ref : Option GoValue) (e : GoExpr) : Option GoValue :=
  match litLike e with
  | some n => do coerceLit n (← ref)
  | none => evalExpr st e

/-- The listed elements of `append(s, x, …)`, left to right. -/
def appendElems (st : State) (ref : Option GoValue) : List GoExpr → Option (List GoValue)
  | [] => some []
  | e :: es => do
      let v ← appendElem st ref e
      let vs ← appendElems st ref es
      some (v :: vs)

/-- Resolve places to locations, left to right, without reading them. -/
def resolvePlaces (st : State) : List GoPlace → Option (List Loc)
  | [] => some []
  | p :: ps => do
      let q ← resolvePlace st p
      let qs ← resolvePlaces st ps
      some (q :: qs)

/-- Write each value to its location, left to right, each write keeping its
    location's type (`writeLoc`); `none` if the two lists differ in length
    or a write is refused. -/
def writeLocs : State → List Loc → List GoValue → Option State
  | st, [], [] => some st
  | st, q :: qs, v :: vs => do writeLocs (← writeLoc st q v) qs vs
  | _, _, _ => none

/-- Bind each name to its value, left to right, each binding prepended as
    `define` prepends one. The lists have the same length where it is
    used. -/
def bindNames : List String → List GoValue → List (String × GoValue) →
    List (String × GoValue)
  | x :: xs, v :: vs, env => bindNames xs vs ((x, v) :: env)
  | _, _, env => env

/-- Are these names pairwise distinct? Go refuses `a, a := …`. -/
def namesDistinct : List String → Bool
  | [] => true
  | x :: rest => !rest.contains x && namesDistinct rest

/-- Is this statement a loop, the statement a `break` leaves? -/
def GoStmt.isLoop : GoStmt → Bool
  | .forCount _ _ _ | .forRange _ _ _ _ | .forCond _ _ => true
  | _ => false

mutual

/-- Execute one Go statement. `Flow` says whether control fell through or
    returned; `Except GoPanic` carries a `panic(...)` from the Go source
    (`.msg`) and the fragment's refusals (`.typeError`) as described at the
    top of this section. `calls` runs call statements; see `Calls`. `fuel`
    is the loop fuel each condition loop (`forCond`) is given; see
    "Termination". -/
def evalStmt (st : State) : GoStmt → (calls : Calls := Calls.none) →
    (fuel : Nat := defaultLoopFuel) → Except GoPanic (State × Flow)
  -- `var x T`: Go's zero value for `T`. A slice type is refused; see `zeroVal`.
  | .varDecl x t, _, _ => do
      let v ← reqVal (zeroVal t)
      .ok ({ st with env := (x, v) :: st.env }, .fallthrough)
  -- `x := e`: a new binding, shadowing any existing `x`, as Go's `:=` does.
  -- `e` is a whole right-hand side, so it may be `new(T)` or a package
  -- variable (`evalRhs`).
  | .define x e, _, _ => do
      let (v, st) ← reqVal (evalRhs st e)
      let v ← reqNoPtr v
      .ok ({ st with env := (x, v) :: st.env }, .fallthrough)
  -- `x = e`: update in place; refused if `x` is not already bound, which Go
  -- rejects at compile time.
  | .assign x e, _, _ => do
      let (v, st) ← reqVal (evalRhs st e)
      let v ← reqNoPtr v
      let env ← reqVal (envSet st.env x v)
      .ok ({ st with env := env }, .fallthrough)
  -- `x op= e`, desugared to `x = x op e` AT THE EXPRESSION LEVEL rather than
  -- by re-entering `evalStmt`, so the literal-coercion rule applies exactly
  -- as it would to the spelled-out assignment and there is no second copy of
  -- it. Go evaluates the left operand once; `.var x` is a pure lookup, so
  -- that is automatic.
  | .compound op x e, _, _ => do
      let v ← reqVal (evalExpr st (.bin op (.var x) e))
      let env ← reqVal (envSet st.env x v)
      .ok ({ st with env := env }, .fallthrough)
  -- `s[i] = e`: a write THROUGH the slice into its backing array, so it is
  -- visible through every other slice over that array. This is what makes
  -- aliasing observable (aliasing). Only `byte` elements
  -- exist in the fragment. An out-of-range index is refused rather than
  -- fabricated, matching `evalExpr`'s treatment of a read.
  | .assignIdx s i e, _, _ => do
      let sv ← reqVal (evalExpr st s)
      let n ← reqVal (natOperand i (evalExpr st i))
      let v ← reqVal (evalExpr st e)
      match sv, v with
      | .sl r, .u8 b =>
          let arr := st.store.arrays r.base
          if n < r.len then
            if h : r.off + n < arr.size then
              let arr' := arr.set (r.off + n) b h
              .ok ({ st with
                     store := { arrays := fun j =>
                       if j = r.base then arr' else st.store.arrays j } },
                   .fallthrough)
            else .error .typeError
          else .error .typeError
      | _, _ => .error .typeError
  -- `if c { return e }`. The condition must be a `bool`: Go has no truthiness,
  -- and the comparisons already yield `GoValue.bool`. A numeric condition
  -- is an error, NOT a falsy value.
  | .ifReturn c e, _, _ => do
      match ← reqVal (evalExpr st c) with
      | .bool true => do
          let v ← reqRet st (← reqVal (evalExpr st e))
          .ok (st, .returned (some v))
      | .bool false => .ok (st, .fallthrough)
      | _ => .error .typeError
  -- `if c { panic(msg) }`. A true condition is `Except.error (.msg msg)` and
  -- never a return value: the panic is MODELLED behaviour, so a caller can
  -- prove what the Go function does on a length mismatch instead of having to
  -- assume it never happens.
  | .ifPanic c msg, _, _ => do
      match ← reqVal (evalExpr st c) with
      | .bool true => .error (.msg msg)
      | .bool false => .ok (st, .fallthrough)
      | _ => .error .typeError
  | .forCount i bound body, calls, fuel =>
      -- The bound-evaluated-once guard: refuses a body that could move the
      -- bound either by rebinding a name it reads or by writing a backing
      -- array it reads. Static, and checked BEFORE the bound is evaluated,
      -- so the refusal does not depend on the state. See the note above and
      -- `loopBoundSafe` in Go/Analysis.lean.
      if !loopBoundSafe i bound body then
        .error .typeError
      else do
        let bv ← reqVal (evalExpr st bound)
        let n ← reqVal (loopBound bv)
        iterate (fun k stk => do
            let stIn : State :=
              { stk with env := (i, GoValue.i64 (Int64.ofNat k)) :: stk.env }
            let (stOut, fl) ← evalStmtList stIn body calls fuel
            -- Cut the iteration's own bindings, `i` included, back off.
            .ok ({ stOut with env := scopeOut stk.env.length stOut.env }, fl))
          0 n st
  | .ret e, _, _ => do
      let v ← reqRet st (← reqVal (evalExpr st e))
      .ok (st, .returned (some v))
  | .retVoid, _, _ => .ok (st, .returned none)
  -- `p = e`: write to the location `p` names, which may be in a caller's
  -- frame or a heap cell when `p` goes through a pointer. The value keeps
  -- the location's type; see the "Locations" section. `e` is a whole
  -- right-hand side (`evalRhs`); an allocation changes only the heap, which
  -- no place's operands read, so `p` resolves the same before or after it.
  | .store p e, _, _ => do
      let (v, st) ← reqVal (evalRhs st e)
      let v ← reqNoPtr v
      let q ← reqVal (resolvePlace st p)
      let st' ← reqVal (writeLoc st q v)
      .ok (st', .fallthrough)
  -- `l1, l2 = bits.F(args)`. Go assigns in two phases: first the operands of
  -- index expressions and pointer indirections on the left and the
  -- expressions on the right are all evaluated, then the assignments are
  -- carried out left to right. So every argument is evaluated and every
  -- target resolved in the state BEFORE the statement, and only then are the
  -- two results written: `x, c = bits.Add64(x, y, c)` uses the old `x` and
  -- `c`, and `i, a[i] = ...` writes the old `a[i]`. Exactly two targets,
  -- since each of the three functions has two results.
  | .tuple lhs b args, _, _ => do
      let vs ← reqVal (u64Args st args)
      let r ← reqVal (applyBuiltin b vs)
      let qs ← reqVal (resolveTargets st lhs)
      match qs with
      | [q1, q2] => do
          let st1 ← reqVal (writeTarget st q1 (.u64 r.1))
          let st2 ← reqVal (writeTarget st1 q2 (.u64 r.2))
          .ok (st2, .fallthrough)
      | _ => .error .typeError
  -- `f(args)`: the arguments are evaluated in the caller's state and `calls`
  -- runs the callee; see `Calls`. Any value the callee returns is discarded.
  | .call f args, calls, _ => do
      let vs ← reqVal (evalArgs st args)
      let (_, st') ← calls f vs st
      .ok (st', .fallthrough)
  -- `lhs = f(args)`. Go's two phases, as for `tuple`: the arguments are
  -- evaluated left to right (each a whole right-hand side, so `new(T)` and
  -- package variables are allowed, `evalRhsArgs`) and the left-hand side's
  -- operands resolved, then the call runs and its result is written
  -- (`writeResult`). `none` on the left discards the result.
  | .callTo lhs f args, calls, _ => do
      let (vs, st1) ← reqVal (evalRhsArgs st args)
      let q ← reqVal (match lhs with
        | none => some none
        | some p => (resolvePlace st1 p).map some)
      let (r, st2) ← calls f vs st1
      let st3 ← writeResult st2 lhs q r
      .ok (st3, .fallthrough)
  -- `break`. See `Flow` on how it leaves exactly the innermost loop.
  | .brk, _, _ => .ok (st, .broke)
  -- `if c { break }`. The condition must be a `bool`, as for `ifReturn`.
  | .brkIf c, _, _ => do
      match ← reqVal (evalExpr st c) with
      | .bool true => .ok (st, .broke)
      | .bool false => .ok (st, .fallthrough)
      | _ => .error .typeError
  -- `for i, x := range e { body }`. The operand is evaluated ONCE, before
  -- the first iteration, and the iteration count is fixed then: the array's
  -- length, or the slice's `len`. Each iteration binds `i` (an `int`, as
  -- for `forCount`) and, when there is one, `x` (`rangeElem`: from the
  -- operand's value for an array, which Go copies, and read afresh for a
  -- heap slice), runs the body, and cuts those bindings back off. As in Go
  -- 1.22 and later, the loop variables are fresh in each iteration, so
  -- an assignment to one in the body does not change the iterations. No
  -- bound check is needed: the count cannot move once fixed.
  | .forRange i x e body, calls, fuel => do
      let ev ← reqVal (evalExpr st e)
      let n ← reqVal (rangeLen ev)
      iterate (fun k stk => do
          let ienv := (i, GoValue.i64 (Int64.ofNat k)) :: stk.env
          let env ← match x with
            | none => .ok ienv
            | some y => do
                let w ← reqNoPtr (← reqVal (rangeElem ev k stk))
                .ok ((y, w) :: ienv)
          let (stOut, fl) ← evalStmtList { stk with env := env } body calls fuel
          .ok ({ stOut with env := scopeOut stk.env.length stOut.env }, fl))
        0 n st
  -- `p1, p2 = e1, e2`. Go's two phases, as for `tuple`: both places are
  -- resolved and both values evaluated in the state BEFORE the statement,
  -- and only then are the two writes made, left to right. So
  -- `v[i], v[j] = v[j], v[i]` swaps, and `i, v[i] = …` writes the old
  -- `v[i]`. Each value is refused if it holds a frame pointer, as for
  -- `store`.
  | .store2 p1 p2 e1 e2, _, _ => do
      let q1 ← reqVal (resolvePlace st p1)
      let q2 ← reqVal (resolvePlace st p2)
      let v1 ← reqNoPtr (← reqVal (evalExpr st e1))
      let v2 ← reqNoPtr (← reqVal (evalExpr st e2))
      let st1 ← reqVal (writeLoc st q1 v1)
      let st2 ← reqVal (writeLoc st1 q2 v2)
      .ok (st2, .fallthrough)
  -- `lhs = copy(dst, src)`: the left-hand side's operands are resolved
  -- first, as for `callTo`, then the copy is made (`copyVal`, which reads
  -- every source element before writing any) and the count, an `int`, is
  -- written as a call's result is (`writeResult`).
  | .copyTo lhs d s, _, _ => do
      let q ← reqVal (match lhs with
        | none => some none
        | some p => (resolvePlace st p).map some)
      let dv ← reqVal (evalExpr st d)
      let sv ← reqVal (evalExpr st s)
      let (st1, n) ← reqVal (copyVal st dv sv)
      let st2 ← writeResult st1 lhs q (intOfLen n)
      .ok (st2, .fallthrough)
  -- `var x T` for a local declared on the heap: `T`'s zero value goes in a
  -- fresh cell, and `x` is bound to a pointer to it. So `&x` is that heap
  -- pointer, and a slice of `x` is a heap slice that outlives the frame.
  | .varDeclHeap x t, _, _ => do
      let v ← reqVal (zeroVal t)
      .ok ({ st with env := (x, .hptr st.heap.length []) :: st.env,
                     heap := st.heap ++ [v] }, .fallthrough)
  -- `if c { t } else { e }`. The condition must be a `bool`, as for
  -- `ifReturn`; it is evaluated once, and exactly one branch runs. A branch
  -- is a block: what it declares is cut back off after it (`scopeOut`), and
  -- what it assigns to outer names survives. A `return` or `break` in a
  -- branch leaves the `if` with it, and goes on to the enclosing list: an
  -- `if` is not a loop, so a `break` in it leaves the loop around it.
  | .ifElse c t e, calls, fuel => do
      match ← reqVal (evalExpr st c) with
      | .bool true => do
          let (stOut, fl) ← evalStmtList st t calls fuel
          .ok ({ stOut with env := scopeOut st.env.length stOut.env }, fl)
      | .bool false => do
          let (stOut, fl) ← evalStmtList st e calls fuel
          .ok ({ stOut with env := scopeOut st.env.length stOut.env }, fl)
      | _ => .error .typeError
  -- `for c { body }`. Unlike `forCount`, the condition is evaluated afresh
  -- before EVERY iteration, in the state the previous iteration left, as Go
  -- evaluates it, so no static check on the body is needed. It must be a
  -- `bool`. Each iteration is a block, cut back as `forCount`'s are, and
  -- spends one unit of loop fuel (`iterCond`); with none left and the
  -- condition still true, evaluation stops with `.outOfFuel`, never a
  -- value. A `break` leaves this loop (`GoStmt.isLoop`).
  | .forCond c body, calls, fuel =>
      iterCond
        (fun stk => do
          match ← reqVal (evalExpr stk c) with
          | .bool b => .ok b
          | _ => .error .typeError)
        (fun stk => do
          let (stOut, fl) ← evalStmtList stk body calls fuel
          .ok ({ stOut with env := scopeOut stk.env.length stOut.env }, fl))
        fuel st
  -- `lhs = append(s, x1, …, xn)`. Go's two phases: the left-hand side's
  -- operands are resolved and `s` and every element evaluated in the state
  -- BEFORE the statement (a bare constant element takes the slice's element
  -- type, `appendElem`); then the append is made (`appendVal`: in place
  -- within capacity, a fresh cell beyond it; see "`append`"), and the
  -- result is written as a call's result is (`writeResult`).
  | .appendTo lhs s xs, _, _ => do
      let q ← reqVal (resolvePlace st lhs)
      let sv ← reqVal (evalExpr st s)
      let ref ← reqVal (sliceElemRef st sv)
      let vs ← reqVal (appendElems st ref xs)
      -- Over an empty array nothing ties a listed element to the slice's
      -- element type, so a non-empty list is refused there.
      if (ref.isNone && !xs.isEmpty) || !appendKindOk ref vs then .error .typeError else do
        let (r, st1) ← reqVal (appendVal st sv vs)
        let st2 ← writeResult st1 (some lhs) (some q) (some r)
        .ok (st2, .fallthrough)
  -- `lhs = append(s, src...)`. As `appendTo`, with the values the elements
  -- of the heap slice `src`, ALL read before the append writes any, so an
  -- overlapping `src` behaves as through a temporary.
  | .appendSpread lhs s src, _, _ => do
      let q ← reqVal (resolvePlace st lhs)
      let sv ← reqVal (evalExpr st s)
      let ref ← reqVal (sliceElemRef st sv)
      let vs ← reqVal (match ← reqVal (evalExpr st src) with
        | .hslice c path off len _ => readRange st c path off len
        | _ => none)
      if !appendKindOk ref vs then .error .typeError else do
        let (r, st1) ← reqVal (appendVal st sv vs)
        let st2 ← writeResult st1 (some lhs) (some q) (some r)
        .ok (st2, .fallthrough)
  -- `p1, …, pn = e1, …, en`, generalising `store2`: every place is resolved
  -- and every value evaluated in the state BEFORE the statement, and only
  -- then are the writes made, left to right (so a later write to the same
  -- location wins, as in Go). The two lists must have the same, nonzero,
  -- length. A value holding a frame pointer is refused, as for `store`.
  | .storeN ps es, _, _ => do
      let qs ← reqVal (resolvePlaces st ps)
      let vs ← reqVal (evalArgs st es)
      if ps.isEmpty || ps.length != es.length || vs.any GoValue.hasPtr then
        .error .typeError
      else do
        let st' ← reqVal (writeLocs st qs vs)
        .ok (st', .fallthrough)
  -- `x1, …, xn := e1, …, en`: every value evaluated in the state BEFORE the
  -- statement, then each name bound, as `define` binds one. EVERY NAME MUST
  -- BE UNBOUND in the current environment, or the statement is refused:
  -- Go's `:=` ASSIGNS a name already declared in the same block and
  -- declares a new variable for one declared in an outer block, and the
  -- environment does not record blocks, so the model cannot tell the two
  -- apart. Binding anew where Go assigns would be wrong wherever the old
  -- variable is still reachable (through a slice of a heap-declared local,
  -- for one), so both are refused; lowering renames, or assigns with
  -- `storeN`. So `a, b := y, x`, with `a` and `b` fresh, binds the values
  -- of `y` and `x` crosswise. The names must be distinct, as Go requires, and
  -- as many as the values, at least one. Each value is a pure expression
  -- (`evalExpr`): unlike `define`, no allocation. A value holding a frame
  -- pointer is refused.
  | .defineN xs es, _, _ => do
      let vs ← reqVal (evalArgs st es)
      if xs.isEmpty || xs.length != es.length || !namesDistinct xs
          || xs.any (fun x => (st.env.lookup x).isSome)
          || vs.any GoValue.hasPtr then
        .error .typeError
      else
        .ok ({ st with env := bindNames xs vs st.env }, .fallthrough)

/-- Execute statements in order, stopping at the first `return`. A panic
    propagates and nothing after it runs. -/
def evalStmtList (st : State) : List GoStmt → (calls : Calls := Calls.none) →
    (fuel : Nat := defaultLoopFuel) → Except GoPanic (State × Flow)
  | [], _, _ => .ok (st, .fallthrough)
  | s :: rest, calls, fuel => do
      match ← evalStmt st s calls fuel with
      | (st', .returned v) => .ok (st', .returned v)
      | (st', .fallthrough) => evalStmtList st' rest calls fuel
      -- A loop that a `break` left: the list carries on after it. Any other
      -- statement reporting `broke` is the `break` itself, which leaves the
      -- list.
      | (st', .broke) =>
          if s.isLoop then evalStmtList st' rest calls fuel else .ok (st', .broke)

end

/-- Run a statement list and report the value it returned, if any.

    `none` means control reached the end of the list without returning, OR
    that it hit a bare `return`. Those are the same thing at a function
    boundary — neither produces a value — so `Flow`'s distinction between them
    is collapsed here and does not leak into the interface. -/
def evalStmts (st : State) (ss : List GoStmt) (calls : Calls := Calls.none)
    (fuel : Nat := defaultLoopFuel) :
    Except GoPanic (State × Option GoValue) := do
  match ← evalStmtList st ss calls fuel with
  | (st', .fallthrough) => .ok (st', none)
  | (st', .returned v) => .ok (st', v)
  -- A `break` outside any loop. Lowering never emits one; it is refused.
  | (_, .broke) => .error .typeError

/-! ## `runFn`

  ### Arity and type mismatches

  `runFn body params args store` binds `params` to `args` positionally and
  runs `body`.

  * **Arity mismatch** — `params` and `args` of different lengths — is
    `Except.error .typeError`. Go rejects a wrong-arity call at compile time,
    so there is no run-time behaviour to model and the honest result is a
    refusal. Padding with zero values or dropping extra arguments would both
    produce a `.ok` for a program Go does not accept, which is the one thing
    the fragment must never do.
  * **Duplicate parameter names** are also `.error .typeError`. Go rejects
    them; allowing them here would silently make the second binding
    unreachable, since the environment is searched front-to-back.
  * **A type mismatch has nothing to check against, and that is deliberate.**
    The interface takes `params : List String` — names only, no declared
    types — so `runFn` cannot compare an argument's type to a parameter's.
    Rather than invent a declared-types argument that the derivation would have to
    supply from the parsed signature, an argument is bound AT THE TYPE OF THE
    VALUE PASSED, and a mismatch surfaces where it becomes observable: the
    first operator applied to it refuses, and `reqVal` turns that into
    `.error .typeError`. For example `runFn compareBody ["x","y"] [i64 0, …]`
    fails at `len(x)` rather than at the call boundary. The failure is
    reported, just not localised — which is a real cost, so it is stated here
    rather than left for a reader to discover. If a later change wants the
    localised version, the fix is a `List (String × GoType)` parameter list
    checked against `zeroVal`'s type map, not a sentinel here. -/

/-- Bind parameter names to argument values positionally. `none` on an arity
    mismatch; see the note above. -/
def bindParams : List String → List GoValue → Option (List (String × GoValue))
  | [], [] => some []
  | p :: ps, a :: as => (bindParams ps as).map (fun rest => (p, a) :: rest)
  | _, _ => none

/-- Are all these names distinct? Used to refuse duplicate parameter names. -/
def allDistinct : List String → Bool
  | [] => true
  | x :: rest => !rest.contains x && allDistinct rest

/-- Apply a Go function body to arguments: bind the named parameters, run the
    body over `store`, and report the returned value and the final store.

    This is the entry point applied to parsed functions. The returned
    `Option GoValue` is `none` for a void function (`ConstantTimeCopy`), whose
    whole effect is in the store. -/
def runFn (body : List GoStmt) (params : List String) (args : List GoValue)
    (store : Store) : Except GoPanic (Option GoValue × Store) := do
  if !allDistinct params then .error .typeError
  else do
    let env ← reqVal (bindParams params args)
    let (st', v) ← evalStmts { env := env, store := store } body
    .ok (v, st'.store)

end Go
