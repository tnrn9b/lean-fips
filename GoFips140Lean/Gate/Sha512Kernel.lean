/-
  Gate/Sha512Kernel.lean — `blockGeneric`'s message schedule and its eighty
  rounds over free words, checked by the kernel at the two call depths of the
  hashing path.

  * `rotStub`, the stub answering `bits.RotateLeft64` on `[.u64 x, .i64 k]`
    with `rotateLeft64Go x k` and the state unchanged, and declining every
    other shape of arguments; `rotStub_sound`: its answers are what running
    the lowered body gives, so `stubbed sha512Prog rotStubs n` is
    `callWith sha512Prog n` (`rotCalls_eq`).
  * Reference functions written as `blockGeneric` writes its loops:
    `roundRef` (one round, the rotations as `rotR`), `roundsRef` (the rounds
    over the zipped constants and words), `schedWordRef` and `schedFromRef`
    (the schedule, setting word `16 + n` at step `n`), `addRef` (the eight
    additions `h0 += a, …`) and `midRef` (schedule, rounds and additions).
  * The frame as `blockGeneric` holds it inside its condition loop:
    `envH` (`h7` first, then `w`, `dig` and `p`), `envAbc` (`h` first, the
    eight working variables pushed by `a := h0, …`), `envPost` (the frame
    after the defines, the rounds and the additions) and `blockSt`, a state
    with `_K`'s cell first in the heap and first in the globals.
  * Generated (tools/gen-sha512-kernel.py), for three and for five frames
    below `blockGeneric`'s: `sched_loop_d<n>`, the 64-step schedule loop from
    any eighty words, and `rounds_part_d<n>`, the eight defines, the eighty
    rounds and the eight additions over the words as they stand (so
    `midRef H w` is `rounds_part` after `sched_loop`), each first run on
    concrete words (`#guard`), then checked by the kernel (`kernel_rfl`),
    two checks rather than one for memory headroom. The frames are
    free environments of concrete number: a place in `blockGeneric`'s own
    frame (`w[i]`) is found by comparing its frame number with the number of
    frames, which the kernel decides only when that number is a literal.
  * The bridges to FIPS 180-4: `roundRef_eq`, `schedFromRef_eq_schedule`,
    `midRef_eq_compress`.
-/
import GoFips140Lean.Gate.Sha512Body
import GoFips140Lean.Gate.Sha512Words
import GoFips140Lean.Compose.Calls
import GoFips140Lean.Compose.Slices
import GoFips140Lean.Go.KernelRfl

namespace Go.Gate.Sha512Kernel

open Go Go.Compose Go.Phase2.SHA512 Go.Gate.Sha512Body Go.Gate.Sha512Deps Go.Gate.Sha512Words

/-! ## The rotation stub -/

/-- `bits.RotateLeft64` answered by Go's formula: on a `uint64` word and an
    `int` count, the rotated word and the caller's state unchanged; on any
    other arguments, decline (the call then runs the body). -/
def rotStub : Stub := fun _ args st =>
  match args with
  | [.u64 x, .i64 k] => some (.ok (some (.u64 (rotateLeft64Go x k)), st))
  | _ => none

/-- The stub list of the hashing path's kernel checks. -/
def rotStubs : List (String × Stub) := [("bits.RotateLeft64", rotStub)]

-- The stub declines a byte word, a missing count, a count of the wrong
-- kind, and an extra argument; it answers the one shape the block uses.
#guard rotStub 1 [.u8 1, .i64 1] canonSt |>.isNone
#guard rotStub 1 [.u64 1] canonSt |>.isNone
#guard rotStub 1 [.u64 1, .u64 1] canonSt |>.isNone
#guard rotStub 1 [.u64 1, .i64 1, .i64 1] canonSt |>.isNone
#guard rotStub 1 [] canonSt |>.isNone
#guard match rotStub 1 [.u64 5, .i64 (-19)] canonSt with
  | some (.ok (some (.u64 r), st)) =>
      r == rotateLeft64Go 5 (-19) && st.env == canonSt.env && st.frames == canonSt.frames
        && st.heap == canonSt.heap && st.globals == canonSt.globals
  | _ => false

/-- `bits.RotateLeft64`'s lowered body, as Gate/Sha512Deps.lean pins it. -/
def rotBody : List GoStmt :=
  [ .define "s" (.bin .and (.conv .uint64 (.var "k")) (.lit 63))
  , .ret (.bin .or (.bin .shl (.var "x") (.var "s"))
                   (.bin .shr (.var "x") (.bin .sub (.lit 64) (.var "s")))) ]

#guard Go.Phase1.Bits.bitsRotateLeft64Fn.params == [("x", .uint64), ("k", .int)]
#guard Go.Phase1.Bits.bitsRotateLeft64Fn.body == rotBody

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl rotFn_eq :
    Go.Phase1.Bits.bitsRotateLeft64Fn = { params := [("x", .uint64), ("k", .int)], body := rotBody }

#guard allDistinct ["x", "k"] && addrShadowFree ["x", "k"] rotBody
kernel_rfl rot_distinct : (allDistinct ["x", "k"] && addrShadowFree ["x", "k"] rotBody) = true

#guard match evalStmts (State.mk [("x", .u64 5), ("k", .i64 (-19))] ⟨fun _ => #[]⟩
    [[("y", .i64 3)]] [.u64 7] [("z", 1)]) rotBody Calls.none with
  | .ok (st, some (.u64 r)) =>
      r == rotateLeft64Go 5 (-19)
        && st.env == [("s", .u64 (int_to_u64 (-19) &&& UInt64.ofNat 63)), ("x", .u64 5),
                      ("k", .i64 (-19))]
        && st.frames == [[("y", .i64 3)]] && st.heap == [.u64 7]
        && st.globals == [("z", 1)]
  | _ => false

-- The body run from any state with `x` and `k` bound: it returns
-- `rotateLeft64Go x k`, having bound `s` and changed nothing else.
kernel_rfl rot_body : ∀ (x : UInt64) (k : Int64) (s : Store)
    (fs : List (List (String × GoValue))) (hp : List GoValue) (g : List (String × Nat))
    (calls : Calls),
    evalStmts (State.mk [("x", .u64 x), ("k", .i64 k)] s fs hp g) rotBody calls
    = .ok (State.mk [("s", .u64 (int_to_u64 k &&& UInt64.ofNat 63)), ("x", .u64 x), ("k", .i64 k)]
             s fs hp g,
           some (.u64 (rotateLeft64Go x k)))

/-- **The rotation stub is sound**: each answer it gives is the outcome of
    running `bits.RotateLeft64`'s body, at every fuel and from every state. -/
theorem rotStub_sound : StubSound sha512Prog rotStubs := by
  intro f s hs n args st r hr
  simp only [rotStubs, List.lookup] at hs
  split at hs
  · next hf =>
    cases hs
    have hf' : f = "bits.RotateLeft64" := beq_iff_eq.mp hf
    subst hf'
    simp only [rotStub] at hr
    split at hr
    · next x k =>
      cases hr
      have hl : sha512Prog.lookup "bits.RotateLeft64" =
          some { params := [("x", .uint64), ("k", .int)], body := rotBody } := by
        rw [lookup_rotateLeft64, rotFn_eq]
      rw [invoke_eq sha512Prog (callWith sha512Prog n) "bits.RotateLeft64" _ _ st _ _ _ hl
        rot_distinct rfl (rot_body x k st.store (st.frames ++ [st.env]) st.heap st.globals _) rfl]
    · cases hr
  · cases hs

/-- The real calls of the program are the stubbed ones, at every fuel. -/
theorem rotCalls_eq (n : Nat) : stubbed sha512Prog rotStubs n = callWith sha512Prog n :=
  stubbed_eq rotStub_sound n

/-! ## Reference functions, as `blockGeneric` writes them -/

/-- One round as `blockGeneric` writes it: `t1 := h + Σ₁(e) + Ch(e, f, g) +
    _K[i] + w[i]`, `t2 := Σ₀(a) + Maj(a, b, c)`, then the eight moves. -/
def roundRef (k w : UInt64) (v : Spec.SHA512.Vars) : Spec.SHA512.Vars :=
  let t1 := v.h + (rotR v.e 14 ^^^ rotR v.e 18 ^^^ rotR v.e 41) +
    ((v.e &&& v.f) ^^^ (~~~v.e &&& v.g)) + k + w
  let t2 := (rotR v.a 28 ^^^ rotR v.a 34 ^^^ rotR v.a 39) +
    ((v.a &&& v.b) ^^^ (v.a &&& v.c) ^^^ (v.b &&& v.c))
  { a := t1 + t2, b := v.a, c := v.b, d := v.c, e := v.d + t1, f := v.e, g := v.f, h := v.g }

/-- The rounds over the constants `ks` and the words `ws`, in order. -/
def roundsRef (ks ws : List UInt64) (v : Spec.SHA512.Vars) : Spec.SHA512.Vars :=
  (ks.zip ws).foldl (fun v kw => roundRef kw.1 kw.2 v) v

/-- Schedule word `i` as `blockGeneric` writes it, from the words `ws`:
    `t1 := σ₁(w[i-2])`, `t2 := σ₀(w[i-15])`, `t1 + w[i-7] + t2 + w[i-16]`. -/
def schedWordRef (ws : List UInt64) (i : Nat) : UInt64 :=
  let v1 := ws.getD (i - 2) 0
  let v2 := ws.getD (i - 15) 0
  (rotR v1 19 ^^^ rotR v1 61 ^^^ (v1 >>> UInt64.ofNat 6)) + ws.getD (i - 7) 0 +
    (rotR v2 1 ^^^ rotR v2 8 ^^^ (v2 >>> UInt64.ofNat 7)) + ws.getD (i - 16) 0

/-- The first `n` schedule steps from the words `ws`: step `j` sets word
    `16 + j`. -/
def schedFromRef (ws : List UInt64) : Nat → List UInt64
  | 0 => ws
  | n + 1 =>
      let ws' := schedFromRef ws n
      ws'.set (16 + n) (schedWordRef ws' (16 + n))

/-- The eight additions `h0 += a, …, h7 += h`, from the hash value `H` and the
    working variables `v`. -/
def addRef (H v : Spec.SHA512.Vars) : Spec.SHA512.Vars :=
  ⟨H.a + v.a, H.b + v.b, H.c + v.c, H.d + v.d, H.e + v.e, H.f + v.f, H.g + v.g, H.h + v.h⟩

/-- One block's words after the schedule, the rounds and the additions,
    from the hash value `H` and the eighty words `ws` before the schedule. -/
def midRef (H : Spec.SHA512.Vars) (ws : List UInt64) : Spec.SHA512.Vars :=
  addRef H (roundsRef Spec.SHA512.K (schedFromRef ws 64) H)

/-! ## The frame inside the condition loop -/

/-- `blockGeneric`'s frame after its eight defines `h0 := dig.h[0], …`:
    `h7` first, then `w`, `dig` and `p`. -/
def envH (h0 h1 h2 h3 h4 h5 h6 h7 : UInt64) (ws : List UInt64) (dv pv : GoValue) :
    List (String × GoValue) :=
  [ ("h7", .u64 h7), ("h6", .u64 h6), ("h5", .u64 h5), ("h4", .u64 h4)
  , ("h3", .u64 h3), ("h2", .u64 h2), ("h1", .u64 h1), ("h0", .u64 h0)
  , ("w", .arr (ws.map .u64)), ("dig", dv), ("p", pv) ]

/-- The eight working variables as `a := h0, …, h := h7` push them: `h`
    first. -/
def envAbc (v : Spec.SHA512.Vars) : List (String × GoValue) :=
  [ ("h", .u64 v.h), ("g", .u64 v.g), ("f", .u64 v.f), ("e", .u64 v.e)
  , ("d", .u64 v.d), ("c", .u64 v.c), ("b", .u64 v.b), ("a", .u64 v.a) ]

/-- The frame after the eight defines, the rounds and the additions, from the
    hash words `H` and the words `ws`: the working variables at
    `roundsRef K ws H`, then `envH` with the hash words at
    `addRef H (roundsRef K ws H)`. -/
def envPost (H : Spec.SHA512.Vars) (ws : List UInt64) (dv pv : GoValue) :
    List (String × GoValue) :=
  let v := roundsRef Spec.SHA512.K ws H
  let H' := addRef H v
  envAbc v ++ envH H'.a H'.b H'.c H'.d H'.e H'.f H'.g H'.h ws dv pv

/-- A state with frame `env`, store `s`, frames `fs`, `_K`'s cell first in
    the heap and `_K` first among the globals. -/
def blockSt (env : List (String × GoValue)) (s : Store) (fs : List (List (String × GoValue)))
    (hp : List GoValue) (g : List (String × Nat)) : State :=
  { env, store := s, frames := fs, heap := kCell :: hp, globals := ("_K", 0) :: g }

/-! ## Concrete words for the guards -/

/-- A hash value of distinct nonzero words. -/
def tv : Spec.SHA512.Vars :=
  ⟨0x0123456789abcdef, 0xfedcba9876543210, 0x0f1e2d3c4b5a6978, 0x8796a5b4c3d2e1f0,
   0x1122334455667788, 0x99aabbccddeeff00, 0xdeadbeefcafebabe, 0x0badf00d8badf00d⟩

/-- Eighty words, all nonzero: `w[16..79]` stand for a previous block's
    schedule, which the next block's schedule overwrites. -/
def tw : List UInt64 := (List.range 80).map fun i => UInt64.ofNat ((i + 1) * 0x9e3779b97f4a7c15)

#guard tw.length == 80 && tw.all (· != 0)

/-- `n` frames of distinct contents. -/
def tFrames (n : Nat) : List (List (String × GoValue)) :=
  (List.range n).map fun i => [("v" ++ toString i, .i64 (Int64.ofNat i))]

/-- Two statement outcomes compared on everything but the store, of which
    array 0's size is compared (`State` has no `BEq`: its store is a
    function). The `#guard`s therefore compare the store by size only; the
    kernel checks below state the whole store, the same free `s` on both
    sides, which the schedule and rounds never touch. -/
def sameRes : Except GoPanic (State × Flow) → Except GoPanic (State × Flow) → Bool
  | .ok (a, fa), .ok (b, fb) =>
      a.env == b.env && a.frames == b.frames && a.heap == b.heap && a.globals == b.globals &&
        (a.store.arrays 0).size == (b.store.arrays 0).size && fa == fb
  | _, _ => false

/-! ## The kernel checks

The binder order of the generated lemmas (`m fuel s`, the frames, `hp g dv
pv`, `h0 … h7`, `w0 … w79`) is repeated by hand in Gate/Sha512Block.lean's
`list80`, `sched_any` and `rounds_any`; a change to it in
tools/gen-sha512-kernel.py must be made there too.
-/

-- BEGIN GENERATED by tools/gen-sha512-kernel.py; do not edit by hand
-- The schedule loop with 3 frames below: from any eighty words `w`, the words
-- `schedFromRef w 64`; nothing else changes.
#guard sameRes
  (evalStmt (blockSt (envH tv.a tv.b tv.c tv.d tv.e tv.f tv.g tv.h tw
      (.hptr 1 []) (.hslice 2 [] 0 128 128))
      ⟨fun _ => #[]⟩ (tFrames 3) [.u64 9] [("z", 3)])
    schedStmt (stubbed sha512Prog rotStubs (2 + 1)) 7)
  (.ok (blockSt (envH tv.a tv.b tv.c tv.d tv.e tv.f tv.g tv.h (schedFromRef tw 64) (.hptr 1 [])
      (.hslice 2 [] 0 128 128)) ⟨fun _ => #[]⟩ (tFrames 3) [.u64 9] [("z", 3)],
    .fallthrough))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl sched_loop_d3 : ∀ (m fuel : Nat) (s : Store)
    (f1 f2 f3 : List (String × GoValue))
    (hp : List GoValue) (g : List (String × Nat)) (dv pv : GoValue)
    (h0 h1 h2 h3 h4 h5 h6 h7 : UInt64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24
    w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 w39 w40 w41 w42 w43 w44 w45 w46 w47
    w48 w49 w50 w51 w52 w53 w54 w55 w56 w57 w58 w59 w60 w61 w62 w63 w64 w65 w66 w67 w68 w69 w70
    w71 w72 w73 w74 w75 w76 w77 w78 w79 : UInt64),
    evalStmt (blockSt (envH h0 h1 h2 h3 h4 h5 h6 h7
        [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18,
        w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35,
        w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51, w52,
        w53, w54, w55, w56, w57, w58, w59, w60, w61, w62, w63, w64, w65, w66, w67, w68, w69,
        w70, w71, w72, w73, w74, w75, w76, w77, w78, w79]
      dv pv) s [f1, f2, f3] hp g)
      schedStmt (stubbed sha512Prog rotStubs (m + 1)) fuel
    = .ok (blockSt (envH h0 h1 h2 h3 h4 h5 h6 h7 (schedFromRef
        [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18,
        w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35,
        w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51, w52,
        w53, w54, w55, w56, w57, w58, w59, w60, w61, w62, w63, w64, w65, w66, w67, w68, w69,
        w70, w71, w72, w73, w74, w75, w76, w77, w78, w79] 64)
      dv pv) s [f1, f2, f3] hp g,
        .fallthrough)

-- The defines, the eighty rounds and the additions with 3 frames below, from
-- the hash words `H` and any eighty words `w`: `envPost H w` (the working
-- variables at `roundsRef K w H`, the hash words at `addRef H (roundsRef K w H)`);
-- nothing else changes.
#guard sameRes
  (evalStmtList (blockSt (envH tv.a tv.b tv.c tv.d tv.e tv.f tv.g tv.h tw
      (.hptr 1 []) (.hslice 2 [] 0 128 128))
      ⟨fun _ => #[]⟩ (tFrames 3) [.u64 9] [("z", 3)])
    roundsPart (stubbed sha512Prog rotStubs (2 + 1)) 7)
  (.ok (blockSt (envPost tv tw (.hptr 1 []) (.hslice 2 [] 0 128 128))
      ⟨fun _ => #[]⟩ (tFrames 3) [.u64 9] [("z", 3)],
    .fallthrough))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl rounds_part_d3 : ∀ (m fuel : Nat) (s : Store)
    (f1 f2 f3 : List (String × GoValue))
    (hp : List GoValue) (g : List (String × Nat)) (dv pv : GoValue)
    (h0 h1 h2 h3 h4 h5 h6 h7 : UInt64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24
    w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 w39 w40 w41 w42 w43 w44 w45 w46 w47
    w48 w49 w50 w51 w52 w53 w54 w55 w56 w57 w58 w59 w60 w61 w62 w63 w64 w65 w66 w67 w68 w69 w70
    w71 w72 w73 w74 w75 w76 w77 w78 w79 : UInt64),
    evalStmtList (blockSt (envH h0 h1 h2 h3 h4 h5 h6 h7
        [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18,
        w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35,
        w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51, w52,
        w53, w54, w55, w56, w57, w58, w59, w60, w61, w62, w63, w64, w65, w66, w67, w68, w69,
        w70, w71, w72, w73, w74, w75, w76, w77, w78, w79]
      dv pv) s [f1, f2, f3] hp g)
      roundsPart (stubbed sha512Prog rotStubs (m + 1)) fuel
    = .ok (blockSt (envPost ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
        [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18,
        w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35,
        w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51, w52,
        w53, w54, w55, w56, w57, w58, w59, w60, w61, w62, w63, w64, w65, w66, w67, w68, w69,
        w70, w71, w72, w73, w74, w75, w76, w77, w78, w79]
      dv pv) s [f1, f2, f3] hp g,
        .fallthrough)

-- The schedule loop with 5 frames below: from any eighty words `w`, the words
-- `schedFromRef w 64`; nothing else changes.
#guard sameRes
  (evalStmt (blockSt (envH tv.a tv.b tv.c tv.d tv.e tv.f tv.g tv.h tw
      (.hptr 1 []) (.hslice 2 [] 0 128 128))
      ⟨fun _ => #[]⟩ (tFrames 5) [.u64 9] [("z", 3)])
    schedStmt (stubbed sha512Prog rotStubs (2 + 1)) 7)
  (.ok (blockSt (envH tv.a tv.b tv.c tv.d tv.e tv.f tv.g tv.h (schedFromRef tw 64) (.hptr 1 [])
      (.hslice 2 [] 0 128 128)) ⟨fun _ => #[]⟩ (tFrames 5) [.u64 9] [("z", 3)],
    .fallthrough))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl sched_loop_d5 : ∀ (m fuel : Nat) (s : Store)
    (f1 f2 f3 f4 f5 : List (String × GoValue))
    (hp : List GoValue) (g : List (String × Nat)) (dv pv : GoValue)
    (h0 h1 h2 h3 h4 h5 h6 h7 : UInt64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24
    w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 w39 w40 w41 w42 w43 w44 w45 w46 w47
    w48 w49 w50 w51 w52 w53 w54 w55 w56 w57 w58 w59 w60 w61 w62 w63 w64 w65 w66 w67 w68 w69 w70
    w71 w72 w73 w74 w75 w76 w77 w78 w79 : UInt64),
    evalStmt (blockSt (envH h0 h1 h2 h3 h4 h5 h6 h7
        [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18,
        w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35,
        w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51, w52,
        w53, w54, w55, w56, w57, w58, w59, w60, w61, w62, w63, w64, w65, w66, w67, w68, w69,
        w70, w71, w72, w73, w74, w75, w76, w77, w78, w79]
      dv pv) s [f1, f2, f3, f4, f5] hp g)
      schedStmt (stubbed sha512Prog rotStubs (m + 1)) fuel
    = .ok (blockSt (envH h0 h1 h2 h3 h4 h5 h6 h7 (schedFromRef
        [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18,
        w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35,
        w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51, w52,
        w53, w54, w55, w56, w57, w58, w59, w60, w61, w62, w63, w64, w65, w66, w67, w68, w69,
        w70, w71, w72, w73, w74, w75, w76, w77, w78, w79] 64)
      dv pv) s [f1, f2, f3, f4, f5] hp g,
        .fallthrough)

-- The defines, the eighty rounds and the additions with 5 frames below, from
-- the hash words `H` and any eighty words `w`: `envPost H w` (the working
-- variables at `roundsRef K w H`, the hash words at `addRef H (roundsRef K w H)`);
-- nothing else changes.
#guard sameRes
  (evalStmtList (blockSt (envH tv.a tv.b tv.c tv.d tv.e tv.f tv.g tv.h tw
      (.hptr 1 []) (.hslice 2 [] 0 128 128))
      ⟨fun _ => #[]⟩ (tFrames 5) [.u64 9] [("z", 3)])
    roundsPart (stubbed sha512Prog rotStubs (2 + 1)) 7)
  (.ok (blockSt (envPost tv tw (.hptr 1 []) (.hslice 2 [] 0 128 128))
      ⟨fun _ => #[]⟩ (tFrames 5) [.u64 9] [("z", 3)],
    .fallthrough))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl rounds_part_d5 : ∀ (m fuel : Nat) (s : Store)
    (f1 f2 f3 f4 f5 : List (String × GoValue))
    (hp : List GoValue) (g : List (String × Nat)) (dv pv : GoValue)
    (h0 h1 h2 h3 h4 h5 h6 h7 : UInt64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24
    w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 w39 w40 w41 w42 w43 w44 w45 w46 w47
    w48 w49 w50 w51 w52 w53 w54 w55 w56 w57 w58 w59 w60 w61 w62 w63 w64 w65 w66 w67 w68 w69 w70
    w71 w72 w73 w74 w75 w76 w77 w78 w79 : UInt64),
    evalStmtList (blockSt (envH h0 h1 h2 h3 h4 h5 h6 h7
        [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18,
        w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35,
        w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51, w52,
        w53, w54, w55, w56, w57, w58, w59, w60, w61, w62, w63, w64, w65, w66, w67, w68, w69,
        w70, w71, w72, w73, w74, w75, w76, w77, w78, w79]
      dv pv) s [f1, f2, f3, f4, f5] hp g)
      roundsPart (stubbed sha512Prog rotStubs (m + 1)) fuel
    = .ok (blockSt (envPost ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
        [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18,
        w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35,
        w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51, w52,
        w53, w54, w55, w56, w57, w58, w59, w60, w61, w62, w63, w64, w65, w66, w67, w68, w69,
        w70, w71, w72, w73, w74, w75, w76, w77, w78, w79]
      dv pv) s [f1, f2, f3, f4, f5] hp g,
        .fallthrough)

-- END GENERATED

/-! ## The bridges to FIPS 180-4 -/

#guard roundRef 0x428a2f98d728ae22 0x0123456789abcdef tv ==
  Spec.SHA512.round 0x428a2f98d728ae22 0x0123456789abcdef tv

/-- A round as `blockGeneric` writes it is FIPS 180-4's. -/
theorem roundRef_eq (k w : UInt64) (v : Spec.SHA512.Vars) :
    roundRef k w v = Spec.SHA512.round k w v := by
  simp only [roundRef, Spec.SHA512.round, bigSigma1_go, bigSigma0_go, ch_go, maj_go]

/-- The schedule steps keep the number of words. -/
theorem schedFromRef_length (ws : List UInt64) (n : Nat) :
    (schedFromRef ws n).length = ws.length := by
  induction n with
  | zero => rfl
  | succ n ih => simp [schedFromRef, ih]

/-- The first `n` steps of FIPS 180-4's schedule (`Spec.SHA512.schedule` is
    `specSteps M 64`). -/
def specSteps (M : List UInt64) (n : Nat) : List UInt64 :=
  (List.range n).foldl (fun W i => Spec.SHA512.scheduleStep W (16 + i)) (M ++ List.replicate 64 0)

/-- One more step of the spec's schedule. -/
theorem specSteps_succ (M : List UInt64) (n : Nat) :
    specSteps M (n + 1) = Spec.SHA512.scheduleStep (specSteps M n) (16 + n) := by
  simp [specSteps, List.range_succ, List.foldl_append]

/-- The spec's schedule steps keep the number of words. -/
theorem specSteps_length (M : List UInt64) (n : Nat) :
    (specSteps M n).length = M.length + 64 := by
  induction n with
  | zero => simp [specSteps]
  | succ n ih => simp [specSteps_succ, Spec.SHA512.scheduleStep, ih]

/-- Below word `16 + n`, the first `n` steps of the two schedules agree, from any
    eighty words. -/
theorem sched_agree (ws : List UInt64) (h : ws.length = 80) (n : Nat) (hn : n ≤ 64) :
    ∀ i, i < 16 + n → (schedFromRef ws n)[i]? = (specSteps (ws.take 16) n)[i]? := by
  induction n with
  | zero =>
    intro i hi
    simp only [schedFromRef, specSteps, List.range_zero, List.foldl_nil]
    rw [List.getElem?_append_left (by simp [h]; omega), List.getElem?_take_of_lt (by omega)]
  | succ n ih =>
    intro i hi
    have ih' := ih (by omega)
    have hg : ∀ j, j < 16 + n →
        (schedFromRef ws n).getD j 0 = (specSteps (ws.take 16) n).getD j 0 := by
      intro j hj; simp only [List.getD_eq_getElem?_getD, ih' j hj]
    rw [specSteps_succ]
    simp only [schedFromRef, Spec.SHA512.scheduleStep, List.getElem?_set, schedFromRef_length,
      specSteps_length, h, List.length_take]
    by_cases hi' : 16 + n = i
    · subst hi'
      simp only [ite_true, show 16 + n < 80 by omega, show 16 + n < min 16 80 + 64 by omega]
      simp only [schedWordRef, hg (16 + n - 2) (by omega), hg (16 + n - 7) (by omega),
        hg (16 + n - 15) (by omega), hg (16 + n - 16) (by omega), sigma1_go, sigma0_go]
    · simp only [hi', ite_false]
      exact ih' i (by omega)

#guard schedFromRef tw 64 == Spec.SHA512.schedule (tw.take 16)

/-- The schedule as `blockGeneric` runs it, from any eighty words, is FIPS
    180-4's schedule of the first sixteen: words 16 to 79 are each set before
    they are read. -/
theorem schedFromRef_eq_schedule (ws : List UInt64) (h : ws.length = 80) :
    schedFromRef ws 64 = Spec.SHA512.schedule (ws.take 16) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 80
  · exact sched_agree ws h 64 (by omega) i (by omega)
  · rw [List.getElem?_eq_none (by rw [schedFromRef_length]; omega),
      List.getElem?_eq_none (by
        show (specSteps (ws.take 16) 64).length ≤ i
        rw [specSteps_length]; simp [h]; omega)]

/-- A fold over zipped lists is the fold over their indices. -/
theorem foldl_zip_range (F : UInt64 → UInt64 → Spec.SHA512.Vars → Spec.SHA512.Vars) :
    ∀ (ks ws : List UInt64) (v : Spec.SHA512.Vars), ks.length = ws.length →
      (ks.zip ws).foldl (fun v kw => F kw.1 kw.2 v) v =
        (List.range ks.length).foldl (fun v t => F (ks.getD t 0) (ws.getD t 0) v) v
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | k :: ks, w :: ws, v, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.zip_cons_cons, List.foldl_cons, List.length_cons, List.range_succ_eq_map,
      List.foldl_map, List.getD_cons_succ, List.getD_cons_zero]
    exact foldl_zip_range F ks ws _ h

#guard Spec.SHA512.K.length == 80
#guard midRef tv tw == Spec.SHA512.compress tv (tw.take 16)

/-- One block as `blockGeneric` runs it, from any eighty words, is FIPS
    180-4's compression of the first sixteen. -/
theorem midRef_eq_compress (H : Spec.SHA512.Vars) (ws : List UInt64) (h : ws.length = 80) :
    midRef H ws = Spec.SHA512.compress H (ws.take 16) := by
  have hK : Spec.SHA512.K.length = 80 := rfl
  have hW : (schedFromRef ws 64).length = Spec.SHA512.K.length := by
    rw [schedFromRef_length, h, hK]
  simp only [midRef, roundsRef, addRef, Spec.SHA512.compress]
  rw [foldl_zip_range _ _ _ _ hW.symm, hK, schedFromRef_eq_schedule ws h]
  simp only [roundRef_eq]
  simp only [UInt64.add_comm]

end Go.Gate.Sha512Kernel
