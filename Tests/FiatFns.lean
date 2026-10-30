import GoFips140Lean.Go.Program
import GoFips140Lean.Phase1.NistecFiatSrc

/-! # The generated fiat functions run through the evaluator

`P256Element.Select`, `p256ToBytes` and `p256FromBytes` need the three
conversions Prelude names `int_to_u64`, `u64_to_u8` and `u8_to_u64`. Each is
run here once, from the translated `<prefix>Fn`, and must return `.ok` with the
value Go gives. Go-generated known answers for these functions are added with
the fiat programs; this pins only that the translation and the evaluator agree
to run these bodies at all. Each check is a `#guard`, evaluated by the
interpreter. -/

open Go Go.Phase1.NistecFiat.Src

namespace Tests.FiatFns

/-- The P-256 functions `Select`, `ToBytes` and `FromBytes` call. -/
def prog : Program :=
  [ ("P256Element.Select", p256ElementSelectFn)
  , ("p256Selectznz", p256SelectznzFn)
  , ("p256CmovznzU64", p256CmovznzU64Fn)
  , ("p256ToBytes", p256ToBytesFn)
  , ("p256FromBytes", p256FromBytesFn) ]

/-- A `P256Element` holding the four limbs. -/
def el (a b c d : UInt64) : GoValue := .strct [("x", .arr [.u64 a, .u64 b, .u64 c, .u64 d])]

/-- The caller's frame, number 0, holding the variable `x = v`, and `out`. -/
def frame (out v : GoValue) : State :=
  { env := [("out", out), ("x", v)], store := { arrays := fun _ => #[] } }

/-- The caller's `out` after `f(&out, &x, extra…)`, or `none` if the call
    did not return normally. -/
def outAfter (f : String) (out v : GoValue) (extra : List GoValue) : Option GoValue :=
  match runProg prog 4 f ([.ptr ⟨0, "out", []⟩, .ptr ⟨0, "x", []⟩] ++ extra) (frame out v) with
  | .ok (_, st) => st.env.lookup "out"
  | .error _ => none

/-- `n` bytes, the first `b` and the rest zero. -/
def bytes (n : Nat) (b : UInt8) : GoValue := .arr (.u8 b :: List.replicate (n - 1) (.u8 0))

-- `v.Select(a, b, 1)` is `a` and `v.Select(a, b, 0)` is `b` (`cond int`, so
-- `p256Uint1(cond)` is the conversion int to uint64).
#guard (match runProg prog 4 "P256Element.Select"
    [.ptr ⟨0, "out", []⟩, .ptr ⟨0, "x", []⟩, .ptr ⟨0, "b", []⟩, .i64 1]
    { env := [("out", el 0 0 0 0), ("x", el 1 2 3 4), ("b", el 5 6 7 8)],
      store := { arrays := fun _ => #[] } } with
  | .ok (_, st) => st.env.lookup "out" == some (el 1 2 3 4)
  | .error _ => false)
#guard (match runProg prog 4 "P256Element.Select"
    [.ptr ⟨0, "out", []⟩, .ptr ⟨0, "x", []⟩, .ptr ⟨0, "b", []⟩, .i64 0]
    { env := [("out", el 0 0 0 0), ("x", el 1 2 3 4), ("b", el 5 6 7 8)],
      store := { arrays := fun _ => #[] } } with
  | .ok (_, st) => st.env.lookup "out" == some (el 5 6 7 8)
  | .error _ => false)

-- `p256ToBytes` of the limbs `[0x1ff, 0, 0, 0]` is little-endian bytes
-- `ff 01 00 …` (each byte is `uint8(x)` of a `uint64`).
#guard outAfter "p256ToBytes" (bytes 32 0)
    (.arr [.u64 0x1ff, .u64 0, .u64 0, .u64 0]) []
  = some (.arr (.u8 0xff :: .u8 1 :: List.replicate 30 (.u8 0)))

-- `p256FromBytes` of the bytes `ff 00 …` is the limbs `[0xff, 0, 0, 0]` (each
-- byte is widened by `uint64(x)` of a `uint8`).
#guard outAfter "p256FromBytes" (.arr [.u64 0, .u64 0, .u64 0, .u64 0]) (bytes 32 0xff) []
  = some (.arr [.u64 0xff, .u64 0, .u64 0, .u64 0])

end Tests.FiatFns
