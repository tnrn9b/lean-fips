/-
  Gate/Sha512Body.lean — the lowered bodies of the SHA-384/512 hashing path,
  pinned as statement lists.

  The functions of the hashing path (Phase1/Sha512Src.lean) are computed by
  lowering their parsed Go text; a proof that reduced them would reduce the
  translation every time. Here each body is written out once as a literal
  statement list, compared with the translation (`#guard`), and the two are
  proved equal by the kernel (`kernel_rfl`), so every later lemma is stated
  over the literal and never unfolds the translation.

  * `blockGenericBody`, with its condition loop's body split as the proofs
    consume it: the message load (`loadStmt`), the schedule (`schedStmt`),
    the eight defines `a := h0, …`, the round loop (`roundStmt`), the eight
    additions `h0 += a, …` and the reslice `p = p[128:]`.
  * `blockBody`, `writeBody`, `checkSumBody`, `sumBody`, `resetBody` and
    `newBody size` (the four constructors differ only in the size stored).
  * The program finds each function, and `bits.RotateLeft64`, under its key
    (`lookup_*`). `byteorder.BEPutUint64` is pinned in Gate/Sha512Put.lean.
  * The harness's canonical start state is `canonSt`: an empty frame and the
    heap holding only `_K`, the 80 constants of FIPS 180-4 (`startState_eq`).
-/
import GoFips140Lean.Phase2.SHA512Prog
import GoFips140Lean.Spec.SHA512
import GoFips140Lean.Go.KernelRfl

namespace Go.Gate.Sha512Body

open Go Go.Phase2.SHA512

/-! ## Shared pieces -/

/-- The `Digest` struct: the state words, the buffer, its fill, the length
    and the output size. -/
def digestT : GoType :=
  .strct [("h", .array 8 .uint64), ("x", .array 128 .byte), ("nx", .int), ("len", .uint64),
    ("size", .int)]

/-- `dig.h[k]`, through `blockGeneric`'s digest pointer. -/
def digH (k : Nat) : GoPlace := .idx (.fld (.deref (.var "dig")) "h") (.lit k)

/-- `d.f`, through the methods' receiver `d`. -/
def dFld (f : String) : GoPlace := .fld (.deref (.var "d")) f

/-- `d.h[k]`, through the methods' receiver `d`. -/
def dH (k : Nat) : GoPlace := .idx (dFld "h") (.lit k)

/-- `blockGeneric` and `block`'s parameters. -/
def blockParams : List (String × GoType) := [("dig", .ptr digestT), ("p", .slice .byte)]

/-! ## `blockGeneric` -/

/-- The message load's body, at `w[i]` for `i < 16`: `j := i * 8`, then
    `w[i]` the big-endian word of `p[j..j+7]`. -/
def loadBody : List GoStmt :=
  [ .define "j" (.bin .mul (.var "i") (.lit 8))
  , .store (.idx (.var "w") (.var "i"))
      (.bin .or
        (.bin .or
          (.bin .or
            (.bin .or
              (.bin .or
                (.bin .or
                  (.bin .or
                    (.bin .shl (.conv .uint64 (.index (.var "p") (.var "j"))) (.lit 56))
                    (.bin .shl (.conv .uint64 (.index (.var "p") (.bin .add (.var "j") (.lit 1))))
                      (.lit 48)))
                  (.bin .shl (.conv .uint64 (.index (.var "p") (.bin .add (.var "j") (.lit 2))))
                    (.lit 40)))
                (.bin .shl (.conv .uint64 (.index (.var "p") (.bin .add (.var "j") (.lit 3))))
                  (.lit 32)))
              (.bin .shl (.conv .uint64 (.index (.var "p") (.bin .add (.var "j") (.lit 4))))
                (.lit 24)))
            (.bin .shl (.conv .uint64 (.index (.var "p") (.bin .add (.var "j") (.lit 5))))
              (.lit 16)))
          (.bin .shl (.conv .uint64 (.index (.var "p") (.bin .add (.var "j") (.lit 6))))
            (.lit 8)))
        (.conv .uint64 (.index (.var "p") (.bin .add (.var "j") (.lit 7))))) ]

/-- The schedule's body, at `w[i]` for `i = %t4 + 16`: the two σ functions
    through `bits.RotateLeft64`, then `w[i] = t1 + w[i-7] + t2 + w[i-16]`. -/
def schedBody : List GoStmt :=
  [ .define "i" (.bin .add (.var "%t4") (.conv .int (.lit 16)))
  , .define "v1" (.load (.idx (.var "w") (.bin .sub (.var "i") (.lit 2))))
  , .callTo (some (.var "%t0")) "bits.RotateLeft64" [.var "v1", .neg (.conv .int (.lit 19))]
  , .callTo (some (.var "%t1")) "bits.RotateLeft64" [.var "v1", .neg (.conv .int (.lit 61))]
  , .define "t1" (.bin .xor (.bin .xor (.var "%t0") (.var "%t1")) (.bin .shr (.var "v1") (.lit 6)))
  , .define "v2" (.load (.idx (.var "w") (.bin .sub (.var "i") (.lit 15))))
  , .callTo (some (.var "%t2")) "bits.RotateLeft64" [.var "v2", .neg (.conv .int (.lit 1))]
  , .callTo (some (.var "%t3")) "bits.RotateLeft64" [.var "v2", .neg (.conv .int (.lit 8))]
  , .define "t2" (.bin .xor (.bin .xor (.var "%t2") (.var "%t3")) (.bin .shr (.var "v2") (.lit 7)))
  , .store (.idx (.var "w") (.var "i"))
      (.bin .add
        (.bin .add
          (.bin .add (.var "t1") (.load (.idx (.var "w") (.bin .sub (.var "i") (.lit 7)))))
          (.var "t2"))
        (.load (.idx (.var "w") (.bin .sub (.var "i") (.lit 16))))) ]

/-- One round, at `i < 80`: the two Σ functions through
    `bits.RotateLeft64`, `_K[i]` read through the table's cell, `t1`, `t2`,
    and the eight variables moved down. -/
def roundBody : List GoStmt :=
  [ .callTo (some (.var "%t5")) "bits.RotateLeft64" [.var "e", .neg (.conv .int (.lit 14))]
  , .callTo (some (.var "%t6")) "bits.RotateLeft64" [.var "e", .neg (.conv .int (.lit 18))]
  , .callTo (some (.var "%t7")) "bits.RotateLeft64" [.var "e", .neg (.conv .int (.lit 41))]
  , .define "%t8" (.global "_K")
  , .define "%t9" (.load (.idx (.deref (.var "%t8")) (.var "i")))
  , .define "t1"
      (.bin .add
        (.bin .add
          (.bin .add
            (.bin .add (.var "h") (.bin .xor (.bin .xor (.var "%t5") (.var "%t6")) (.var "%t7")))
            (.bin .xor (.bin .and (.var "e") (.var "f")) (.bin .and (.bnot (.var "e")) (.var "g"))))
          (.var "%t9"))
        (.load (.idx (.var "w") (.var "i"))))
  , .callTo (some (.var "%t10")) "bits.RotateLeft64" [.var "a", .neg (.conv .int (.lit 28))]
  , .callTo (some (.var "%t11")) "bits.RotateLeft64" [.var "a", .neg (.conv .int (.lit 34))]
  , .callTo (some (.var "%t12")) "bits.RotateLeft64" [.var "a", .neg (.conv .int (.lit 39))]
  , .define "t2"
      (.bin .add
        (.bin .xor (.bin .xor (.var "%t10") (.var "%t11")) (.var "%t12"))
        (.bin .xor
          (.bin .xor (.bin .and (.var "a") (.var "b")) (.bin .and (.var "a") (.var "c")))
          (.bin .and (.var "b") (.var "c"))))
  , .assign "h" (.var "g")
  , .assign "g" (.var "f")
  , .assign "f" (.var "e")
  , .assign "e" (.bin .add (.var "d") (.var "t1"))
  , .assign "d" (.var "c")
  , .assign "c" (.var "b")
  , .assign "b" (.var "a")
  , .assign "a" (.bin .add (.var "t1") (.var "t2")) ]

/-- The message load: sixteen words. -/
def loadStmt : GoStmt := .forCount "i" (.conv .int (.lit 16)) loadBody

/-- The schedule: words 16 to 79, counted from the temporary `%t4`. -/
def schedStmt : GoStmt := .forCount "%t4" (.conv .int (.lit 64)) schedBody

/-- The eighty rounds. -/
def roundStmt : GoStmt := .forCount "i" (.conv .int (.lit 80)) roundBody

/-- `a := h0`, …, `h := h7`. -/
def abcDefines : List GoStmt :=
  [ .define "a" (.var "h0"), .define "b" (.var "h1"), .define "c" (.var "h2")
  , .define "d" (.var "h3"), .define "e" (.var "h4"), .define "f" (.var "h5")
  , .define "g" (.var "h6"), .define "h" (.var "h7") ]

/-- `h0 += a`, …, `h7 += h`. -/
def hAdds : List GoStmt :=
  [ .compound .add "h0" (.var "a"), .compound .add "h1" (.var "b")
  , .compound .add "h2" (.var "c"), .compound .add "h3" (.var "d")
  , .compound .add "h4" (.var "e"), .compound .add "h5" (.var "f")
  , .compound .add "h6" (.var "g"), .compound .add "h7" (.var "h") ]

/-- `p = p[128:]`. -/
def resliceStmt : GoStmt := .assign "p" (.slice (.var "p") (.lit 128) (.len (.var "p")))

/-- The defines, the round loop and the additions. -/
def roundsPart : List GoStmt := abcDefines ++ [roundStmt] ++ hAdds

/-- The condition loop's body: one block. -/
def blockIter : List GoStmt := [loadStmt, schedStmt] ++ roundsPart ++ [resliceStmt]

/-- `blockGeneric`: `var w [80]uint64`, `h0 := dig.h[0]`, …, the loop over
    the blocks while `len(p) >= 128`, and `dig.h[0], … = h0, …`. An
    eleven-element list literal, which the proofs split by cons: the
    `varDecl` of `w`, the eight defines, `forCond … blockIter`, the
    `storeN`. -/
def blockGenericBody : List GoStmt :=
  [ .varDecl "w" (.array 80 .uint64)
  , .define "h0" (.load (digH 0)), .define "h1" (.load (digH 1))
  , .define "h2" (.load (digH 2)), .define "h3" (.load (digH 3))
  , .define "h4" (.load (digH 4)), .define "h5" (.load (digH 5))
  , .define "h6" (.load (digH 6)), .define "h7" (.load (digH 7))
  , .forCond (.bin .ge (.len (.var "p")) (.lit 128)) blockIter
  , .storeN [digH 0, digH 1, digH 2, digH 3, digH 4, digH 5, digH 6, digH 7]
      [.var "h0", .var "h1", .var "h2", .var "h3", .var "h4", .var "h5", .var "h6", .var "h7"] ]

/-! ## `block`, `Write`, `checkSum`, `Sum` -/

/-- `block` calls `blockGeneric`. -/
def blockBody : List GoStmt := [.call "blockGeneric" [.var "dig", .var "p"]]

/-- `d.Write(p)`. -/
def writeBody : List GoStmt :=
  [ .varDecl "nn" .int
  , .varDecl "err" .error
  , .assign "nn" (.len (.var "p"))
  , .store (dFld "len") (.bin .add (.load (dFld "len")) (.conv .uint64 (.var "nn")))
  , .ifElse (.bin .gt (.load (dFld "nx")) (.lit 0))
      [ .copyTo (some (.var "%t0")) (.slice (.addr (dFld "x")) (.load (dFld "nx")) (.lit 128)) (.var "p")
      , .define "n" (.var "%t0")
      , .store (dFld "nx") (.bin .add (.load (dFld "nx")) (.var "n"))
      , .ifElse (.bin .eq (.load (dFld "nx")) (.lit 128))
          [ .call "block" [.var "d", .slice (.addr (dFld "x")) (.lit 0) (.lit 128)]
          , .store (dFld "nx") (.conv .int (.lit 0)) ]
          []
      , .assign "p" (.slice (.var "p") (.var "n") (.len (.var "p"))) ]
      []
  , .ifElse (.bin .ge (.len (.var "p")) (.lit 128))
      [ .define "n" (.bin .andNot (.len (.var "p")) (.lit 127))
      , .call "block" [.var "d", .slice (.var "p") (.lit 0) (.var "n")]
      , .assign "p" (.slice (.var "p") (.var "n") (.len (.var "p"))) ]
      []
  , .ifElse (.bin .gt (.len (.var "p")) (.lit 0))
      [.copyTo (some (dFld "nx")) (.slice (.addr (dFld "x")) (.lit 0) (.lit 128)) (.var "p")]
      []
  , .ret (.strctLit [("%r0", .var "nn"), ("%r1", .var "err")]) ]

/-- `digest[8k:]`'s state word `d.h[k]`, through `BEPutUint64`. -/
def putH (k : Nat) : GoStmt :=
  .call "byteorder.BEPutUint64"
    [.slice (.addr (.deref (.var "digest"))) (.lit (8 * k)) (.lit 64), .load (dH k)]

/-- `d.checkSum()`. -/
def checkSumBody : List GoStmt :=
  [ .define "len" (.load (dFld "len"))
  , .varDeclHeap "tmp" (.array 144 .byte)
  , .store (.idx (.deref (.var "tmp")) (.lit 0)) (.conv .byte (.lit 128))
  , .varDecl "t" .uint64
  , .ifElse (.bin .lt (.bin .mod (.var "len") (.lit 128)) (.lit 112))
      [.assign "t" (.bin .sub (.lit 112) (.bin .mod (.var "len") (.lit 128)))]
      [.assign "t" (.bin .sub (.lit 240) (.bin .mod (.var "len") (.lit 128)))]
  , .compound .shl "len" (.lit 3)
  , .define "padlen"
      (.slice (.addr (.deref (.var "tmp"))) (.lit 0) (.bin .add (.var "t") (.lit 16)))
  , .call "byteorder.BEPutUint64"
      [.slice (.var "padlen") (.bin .add (.var "t") (.lit 8)) (.len (.var "padlen")), .var "len"]
  , .call "Digest.Write" [.var "d", .var "padlen"]
  , .ifPanic (.bin .ne (.load (dFld "nx")) (.lit 0)) "d.nx != 0"
  , .varDeclHeap "digest" (.array 64 .byte)
  , putH 0, putH 1, putH 2, putH 3, putH 4, putH 5
  , .ifElse (.bin .ne (.load (dFld "size")) (.lit 48)) [putH 6, putH 7] []
  , .ret (.load (.deref (.var "digest"))) ]

/-- `d.Sum(in)`. -/
def sumBody : List GoStmt :=
  [ .call "fips140.RecordApproved" []
  , .define "d0" (.newObj digestT)
  , .store (.deref (.var "d0")) (.load (.deref (.var "d")))
  , .callTo (some (.var "%t0")) "Digest.checkSum" [.var "d0"]
  , .varDeclHeap "hash" (.array 64 .byte)
  , .store (.deref (.var "hash")) (.var "%t0")
  , .appendSpread (.var "%t1") (.var "in")
      (.slice (.addr (.deref (.var "hash"))) (.lit 0) (.load (dFld "size")))
  , .ret (.var "%t1") ]

/-! ## `Reset` and the constructors -/

/-- `d.h[0] = v0`, …, `d.h[7] = v7`. -/
def setH (v0 v1 v2 v3 v4 v5 v6 v7 : Nat) : List GoStmt :=
  [ .store (dH 0) (.conv .uint64 (.lit v0)), .store (dH 1) (.conv .uint64 (.lit v1))
  , .store (dH 2) (.conv .uint64 (.lit v2)), .store (dH 3) (.conv .uint64 (.lit v3))
  , .store (dH 4) (.conv .uint64 (.lit v4)), .store (dH 5) (.conv .uint64 (.lit v5))
  , .store (dH 6) (.conv .uint64 (.lit v6)), .store (dH 7) (.conv .uint64 (.lit v7)) ]

/-- `d.Reset()`: the initial hash value of the size (FIPS 180-4 §5.3.4,
    §5.3.6.1, §5.3.6.2, §5.3.5), else a panic; then `nx` and `len` zero. -/
def resetBody : List GoStmt :=
  [ .ifElse (.bin .eq (.load (dFld "size")) (.lit 48))
      (setH 0xcbbb9d5dc1059ed8 0x629a292a367cd507 0x9159015a3070dd17 0x152fecd8f70e5939
             0x67332667ffc00b31 0x8eb44a8768581511 0xdb0c2e0d64f98fa7 0x47b5481dbefa4fa4)
      [ .ifElse (.bin .eq (.load (dFld "size")) (.lit 28))
          (setH 0x8c3d37c819544da2 0x73e1996689dcd4d6 0x1dfab7ae32ff9c82 0x679dd514582f9fcf
                 0x0f6d2b697bd44da8 0x77e36f7304c48942 0x3f9d85a86a1d36c8 0x1112e6ad91d692a1)
          [ .ifElse (.bin .eq (.load (dFld "size")) (.lit 32))
              (setH 0x22312194fc2bf72c 0x9f555fa3c84c64c2 0x2393b86b6f53b151 0x963877195940eabd
                     0x96283ee2a88effe3 0xbe5e1e2553863992 0x2b0199fc2c85b8aa 0x0eb72ddc81c52ca2)
              [ .ifElse (.bin .eq (.load (dFld "size")) (.lit 64))
                  (setH 0x6a09e667f3bcc908 0xbb67ae8584caa73b 0x3c6ef372fe94f82b
                         0xa54ff53a5f1d36f1 0x510e527fade682d1 0x9b05688c2b3e6c1f
                         0x1f83d9abfb41bd6b 0x5be0cd19137e2179)
                  [.ifPanic (.boolLit true) "unknown size"] ] ] ]
  , .store (dFld "nx") (.conv .int (.lit 0))
  , .store (dFld "len") (.conv .uint64 (.lit 0)) ]

/-- A constructor of output size `size`: a fresh digest, its size stored,
    then `Reset`. -/
def newBody (size : Nat) : List GoStmt :=
  [ .define "%t0" (.newObj digestT)
  , .store (.fld (.deref (.var "%t0")) "size") (.conv .int (.lit size))
  , .define "d" (.var "%t0")
  , .call "Digest.Reset" [.var "d"]
  , .ret (.var "d") ]

/-- The methods' parameters: the receiver alone. -/
def recvParams : List (String × GoType) := [("d", .ptr digestT)]

/-! ## The translation is the literal

  Each claim is checked by evaluation (`#guard`), then proved by the kernel
  (`kernel_rfl`). -/

open Go.Phase1.Sha512.Src

#guard blockGenericFn.params == blockParams
#guard blockGenericFn.body == blockGenericBody
#guard blockGenericBody.length == 11
#guard loadBody.length == 2 && schedBody.length == 10 && roundBody.length == 18
#guard blockIter.length == 20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl blockGenericFn_eq : blockGenericFn = { params := blockParams, body := blockGenericBody }

#guard blockFn.params == blockParams
#guard blockFn.body == blockBody

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl blockFn_eq : blockFn = { params := blockParams, body := blockBody }

#guard digestWriteFn.params == [("d", .ptr digestT), ("p", .slice .byte)]
#guard digestWriteFn.body == writeBody

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl digestWriteFn_eq :
    digestWriteFn = { params := [("d", .ptr digestT), ("p", .slice .byte)], body := writeBody }

#guard digestCheckSumFn.params == recvParams
#guard digestCheckSumFn.body == checkSumBody

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl digestCheckSumFn_eq : digestCheckSumFn = { params := recvParams, body := checkSumBody }

#guard digestSumFn.params == [("d", .ptr digestT), ("in", .slice .byte)]
#guard digestSumFn.body == sumBody

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl digestSumFn_eq :
    digestSumFn = { params := [("d", .ptr digestT), ("in", .slice .byte)], body := sumBody }

#guard digestResetFn.params == recvParams
#guard digestResetFn.body == resetBody

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl digestResetFn_eq : digestResetFn = { params := recvParams, body := resetBody }

#guard newFn.params == [] && newFn.body == newBody 64
#guard new384Fn.params == [] && new384Fn.body == newBody 48
#guard new512_224Fn.params == [] && new512_224Fn.body == newBody 28
#guard new512_256Fn.params == [] && new512_256Fn.body == newBody 32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl newFn_eq : newFn = { params := [], body := newBody 64 }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl new384Fn_eq : new384Fn = { params := [], body := newBody 48 }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl new512_224Fn_eq : new512_224Fn = { params := [], body := newBody 28 }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl new512_256Fn_eq : new512_256Fn = { params := [], body := newBody 32 }

/-! ## The program's functions

  `sha512Prog.lookup` reaches each entry without unfolding the function it
  holds, so the kernel checks these by comparing names only. -/

/-- `GoFunc`s as the `#guard`s compare them: field by field (`GoFunc` has no
    `BEq`; its two fields are all of it). -/
def sameFn : Option GoFunc → Option GoFunc → Bool
  | some f, some g => f.params == g.params && f.body == g.body
  | none, none => true
  | _, _ => false

#guard sameFn (sha512Prog.lookup "blockGeneric") (some blockGenericFn)
kernel_rfl lookup_blockGeneric : sha512Prog.lookup "blockGeneric" = some blockGenericFn

#guard sameFn (sha512Prog.lookup "block") (some blockFn)
kernel_rfl lookup_block : sha512Prog.lookup "block" = some blockFn

#guard sameFn (sha512Prog.lookup "Digest.Write") (some digestWriteFn)
kernel_rfl lookup_write : sha512Prog.lookup "Digest.Write" = some digestWriteFn

#guard sameFn (sha512Prog.lookup "Digest.checkSum") (some digestCheckSumFn)
kernel_rfl lookup_checkSum : sha512Prog.lookup "Digest.checkSum" = some digestCheckSumFn

#guard sameFn (sha512Prog.lookup "Digest.Sum") (some digestSumFn)
kernel_rfl lookup_sum : sha512Prog.lookup "Digest.Sum" = some digestSumFn

#guard sameFn (sha512Prog.lookup "Digest.Reset") (some digestResetFn)
kernel_rfl lookup_reset : sha512Prog.lookup "Digest.Reset" = some digestResetFn

#guard sameFn (sha512Prog.lookup "New") (some newFn)
kernel_rfl lookup_new : sha512Prog.lookup "New" = some newFn

#guard sameFn (sha512Prog.lookup "New384") (some new384Fn)
kernel_rfl lookup_new384 : sha512Prog.lookup "New384" = some new384Fn

#guard sameFn (sha512Prog.lookup "New512_224") (some new512_224Fn)
kernel_rfl lookup_new512_224 : sha512Prog.lookup "New512_224" = some new512_224Fn

#guard sameFn (sha512Prog.lookup "New512_256") (some new512_256Fn)
kernel_rfl lookup_new512_256 : sha512Prog.lookup "New512_256" = some new512_256Fn

#guard sameFn (sha512Prog.lookup "bits.RotateLeft64") (some Go.Phase1.Bits.bitsRotateLeft64Fn)
kernel_rfl lookup_rotateLeft64 :
    sha512Prog.lookup "bits.RotateLeft64" = some Go.Phase1.Bits.bitsRotateLeft64Fn

/-! ## The canonical start state -/

/-- `_K`'s cell: the 80 constants of FIPS 180-4 §4.2.3. -/
def kCell : GoValue := .arr (Spec.SHA512.K.map .u64)

/-- The harness's start state: an empty frame, `_K` in heap cell 0, and
    nothing else. -/
def canonSt : State :=
  { env := [], store := ⟨fun _ => #[]⟩, frames := [], heap := [kCell], globals := [("_K", 0)] }

-- `startState = some canonSt`, field by field: `State` has no `BEq`, its
-- store being a function (both stores are `fun _ => #[]`). The guard
-- compares the store at index 0 only; the `kernel_rfl` below compares the
-- whole function.
#guard match startState with
  | some st => st.env == [] && st.frames == [] && st.heap == [kCell] && st.globals == [("_K", 0)]
      && (st.store.arrays 0).size == 0
  | none => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl startState_eq : startState = some canonSt

end Go.Gate.Sha512Body
